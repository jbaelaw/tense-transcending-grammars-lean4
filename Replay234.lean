import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Adapted from the AdelicRecords verifier for TTG. Standalone dependency and kernel audit. Nothing in the proof imports this file.
We use the complete private constant information. The dependency closure includes
inductive blocks and constructors, as required by the kernel replay API. -/
open Lean
namespace Audit

abbrev Table := Std.HashMap Name ConstantInfo

def deps (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo i => for n in i.all do s := s.insert n
  | .ctorInfo i => s := s.insert i.induct
  | .recInfo i => for n in i.all do s := s.insert n
  | .quotInfo _ => s := (s.insert "Quot".toName).insert "Eq".toName
  | _ => pure ()
  return s

def collect (env : Environment) (roots : List Name) : IO Table := do
  let mut out : Table := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if out.contains name then continue
    let some ci := env.find? name | throw <| IO.userError s!"Missing declaration {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unexpected unsafe or partial declaration {name}"
    out := out.insert name ci
    for n in deps ci do
      if !out.contains n then pending := n :: pending
  return out

def ban : List Name :=
  ["AdelicModel.nonempty", "GlobalLattices.exists_invariant_height", "sorryAx"].map String.toName

def assertAxioms (data : Table) : IO Unit := do
  let allow := ["propext","Classical.choice","Quot.sound"].map String.toName
  let mut found := #[]
  for (n,c) in data do
    if c.isAxiom then
      unless allow.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
      found := found.push n.toString
  IO.println s!"Axioms: {found.qsort (· < ·)}"

def need (data : Table) (names : List String) : IO Unit := do
  for n in names do
    unless data.contains n.toName do throw <| IO.userError s!"Unreached dependency {n}"
    IO.println s!"  reached {n}"

def replay (data : Table) (roots : List Name) : IO Unit := do
  IO.println s!"Replaying {data.size} reachable constants from an empty kernel environment."
  (← IO.getStdout).flush
  let generated := ["Quot.ind","Quot.mk","Quot.lift"].map String.toName
  let input := generated.foldl (fun t n => t.erase n) data
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay input
  for (n,old) in data do
    let some ci := fresh.find? n | throw <| IO.userError s!"Not replayed: {n}"
    unless old.type == ci.type && old.levelParams == ci.levelParams do
      throw <| IO.userError s!"Type changed for {n}"
  for n in roots do
    let some ci := fresh.find? n | throw <| IO.userError s!"Target missing after replay: {n}"
    unless ci.isTheorem do throw <| IO.userError s!"Expected theorem {n}"
    IO.println s!"  kernel accepted {n}"
  IO.println "Kernel replay passed."

end Audit

/-- Read a list of project module names and audit every theorem of those modules.
Only compiled Lean declarations are inspected. No source theorem is replaced. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path] := args | throw <| IO.userError "Supply verification/questions/modules.txt"
  let names := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)
  let imports := ["TTG","TTG.Adelic","InvariantPrices","AdelicRecords","Note",
                  "Note.Applications","Note.Statement","Note.Trace","Note.States","Note.Packing",
                  "Note.Asymptotic","Note.Addenda","Side.TraceBound","Side.Prices","Side.Budget","Side.Decision","Side.Uniform","Side.Tree","Side.PhaseCount","Side.PricePairs"]
  let env ← importModules (imports.toArray.map fun n => {module := n.toName}) {} (loadExts := false)
  let mut included : Std.HashSet ModuleIdx := {}
  for m in names do
    let some i := env.getModuleIdx? m.toName | throw <| IO.userError s!"Missing module {m}"
    included := included.insert i
  let roots := env.constants.fold (init := ([] : List Name)) fun ns n ci =>
    if ci.isTheorem && ((env.getModuleIdxFor? n).any (included.contains ·)) then n :: ns else ns
  IO.println s!"Source modules: {included.size}"
  IO.println s!"Theorem roots (including generated equations): {roots.length}"
  if roots.isEmpty then throw <| IO.userError "Expected local roots"
  let data ← Audit.collect env roots
  Audit.assertAxioms data
  let mainRoot := "Note.ProblemFive.problem_five".toName
  unless roots.contains mainRoot do throw <| IO.userError "Problem 5 missing from the Note umbrella"
  let newRoots := roots.filter (fun n => "Note.ProblemFive".toName.isPrefixOf n)
  IO.println s!"Note.ProblemFive theorem roots (including generated equations): {newRoots.length}"
  (← IO.getStdout).flush
  let principal :=
    ["Note.nine","Note.main_equiv","Note.Statement.builds","Note.Foundations.next_complete",
     "Note.StateSpace.incomparable","Note.Pricing.Trace.eliminate","Note.Rejection.rejected",
     "Note.Schmidt.integer_matrix","Note.Schmidt.classical_inequality",
     "Note.LocalIndex.information","Note.IntegralLine.truncated_card","Note.IntegralLine.local_depth",
     "Note.IntegralLine.lower","Note.Smith.smith_two","Note.Smith.index_equality",
     "Note.Revision.positive_all","Note.Revision.specified_level","Note.Revision.source_and_levels",
     "Note.Revision.no_arbitrary_mixture","Note.Revision.corrected_bounds",
     "Note.Revision.onePlus_fails","Note.Threshold.leading_coefficient",
     "Note.Packing.one_relation","Note.PointError.counterexample",
     "Side.PriceLaw.problem_two",
     "Side.PriceLaw.payment",
     "Side.PriceLaw.problem_three",
     "Side.Actual.budget",
     "Side.Actual.trace_bound",
     "Side.Decision.modulus",
     "Side.Decision.primitive",
     "Side.Decision.not_enumerable",
     "Side.Decision.fixed_block",
     "Side.Experiment.problem_four",
     "Side.Experiment.strict_tree",
     "Side.Experiment.simultaneous",
     "Side.Experiment.not_exact",
     "TTG.SideReview.builds_pair_test",
     "TTG.SideReview.Cube.count_rigidity"]
  for n in principal do
    unless roots.contains n.toName do throw <| IO.userError s!"Main target absent: {n}"
    let sub ← Audit.collect env [n.toName]
    IO.println s!"Root: {n} with {sub.size} declarations."
    Audit.assertAxioms sub
    if n == "Side.PriceLaw.problem_two" then
      Audit.need sub ["Side.PriceLaw.cheap_iff", "Side.PriceLaw.additivity", "Side.PriceLaw.lower", "Note.Arithmetic.minimum", "GlobalLattices.Builds", "Prices.maximum_difference"]
    if n == "Side.PriceLaw.payment" then
      Audit.need sub ["Side.Fold.one_certificate", "Side.Actual.absorb", "GlobalLattices.Builds"]
    if n == "Side.PriceLaw.problem_three" then
      Audit.need sub ["Side.Actual.no_penalty", "Side.Actual.transfer", "Side.Fold.below", "Side.Fresh.fixed", "Side.Fresh.onProfile", "Side.Fold.enlarge", "Note.Directed.rate_mono"]
    if n == "Side.Actual.budget" then
      Audit.need sub ["Side.Actual.normalize", "Side.Actual.absorb", "Side.Actual.tag_stack", "GlobalLattices.Builds"]
    if n == "Side.Actual.trace_bound" then
      Audit.need sub ["Side.Actual.budget", "Side.Actual.support_bound", "Note.Pricing.Trace.eliminate"]
    if n == "Side.Decision.primitive" then
      Audit.need sub ["Nat.Partrec.Code.primrec_evaln"]
    if n == "Side.Decision.not_enumerable" then
      Audit.need sub ["Side.Decision.answer", "Note.Statement.builds", "ComputablePred.halting_problem_not_re"]
    if n == "Side.Decision.fixed_block" then
      Audit.need sub ["Side.Decision.answer", "Note.Statement.builds", "ComputablePred.halting_problem"]
    if n == "Side.Experiment.problem_four" then
      Audit.need sub ["Side.Experiment.included", "Side.Experiment.Dense.unbounded", "Side.Experiment.Dense.broad", "Side.Experiment.excluded", "Side.Experiment.binding", "Side.Experiment.exists_device", "Side.Board.realize", "Side.Experiment.mix_word", "Side.Panels.fromWidth", "Side.counting", "Side.Cut.certify_iff", "Side.Bounded.holds"]
    if n == "Side.Experiment.strict_tree" then
      Audit.need sub ["Side.Decomposition.elimination", "Side.Experiment.Dense.unbounded"]
    if n == "Side.Experiment.simultaneous" then
      Audit.need sub ["TraceFO.cover_program", "TraceFO.pool_sound", "TraceFO.stages_correct", "TraceFO.run_correct", "Side.Experiment.same_pool", "Side.Experiment.covered_card", "Side.counting", "Side.Experiment.binding"]
    if n == "Side.Experiment.not_exact" then
      Audit.need sub ["Side.Experiment.excluded"]
    if n == "TTG.SideReview.builds_pair_test" then
      Audit.need sub ["TTG.SideReview.defect_iff_swap"]
    if n == "TTG.SideReview.Cube.count_rigidity" then
      Audit.need sub ["TTG.SideReview.Cube.quarter"]
    if n == "Note.nine" then
      Audit.need sub ["Note.print_unroll","Note.residual_unroll","Note.weak_reduction",
        "Note.reduce_np","Note.inNP","Note.Gen.fast","Note.action_time"]
    if n == "Note.nine" || n == "Note.main_equiv" then
      for name in ["Note.Statement.builds","Note.Candidate.Inputs","Note.RankTail.O3",
          "TTG.Front.nine","TTG.main_equiv","TTG.sat_iff","Note.Packing.one_relation"] do
        if sub.contains name.toName then throw <| IO.userError s!"Unexpected dependency {name}"
    if n == "Note.Statement.builds" then
      Audit.need sub ["Note.Panel.O1","Note.Pivots.O2","Note.RankTail.transfer","Note.RankTail.positive",
        "Note.Saturation.O4","Note.Table.O5","Note.Arithmetic.moves","Note.Conclusion.inputs",
        "Note.Threshold.sharpened_108"]
    if n == "Note.Rejection.rejected" then
      Audit.need sub ["Note.Rejection.rejectionCertificate","Note.Rejection.countCost"]
      if sub.contains "TTG.System.forced".toName then throw <| IO.userError "First proof used"
    if n == "Note.Schmidt.classical_inequality" then
      Audit.need sub ["Note.Schmidt.integer_matrix","Note.Schmidt.jac_nonzero_product",
        "Note.Schmidt.volume_factor","Note.Schmidt.grid_volume","Note.Schmidt.maximum_index",
        "Note.Schmidt.singular_size"]
    if n == "Note.LocalIndex.information" then
      Audit.need sub ["Note.LocalIndex.cokernelEquiv","Note.LocalIndex.length_card","Note.Information.abelian_mi"]
    if n == "Note.Packing.one_relation" then
      Audit.need sub ["Note.Packing.translate","Note.Packing.round","Note.Packing.uniqueTag"]
    if n == "Note.Revision.source_and_levels" then
      Audit.need sub ["Note.RankTail.O3","Note.Revision.positive_all","Note.Conclusion.at_level"]
  let mainProof ← Audit.collect env [mainRoot]
  IO.println s!"Main theorem closure: {mainProof.size}"
  Audit.assertAxioms mainProof
  Audit.need mainProof ["Note.ProblemFive.orders","TTG.System.record","TTG.System.greedy_minimal",
    "TTG.System.divergence_bundle","TTG.System.sim_equiv","Note.ProblemFive.grammars",
    "TTG.lfp_p","TTG.realizes_iff","Note.nine","Note.main_equiv","Note.X",
    "Note.ProblemFive.topology","Note.ProblemFive.unit","Note.ProblemFive.coefficient_eq",
    "TTG.Top.factor","TTG.Top.unit_det","TTG.Top.link_euler","TTG.Top.relative_reduced",
    "TTG.Top.rank_det","Note.ProblemFive.homology","Note.ProblemFive.reduceCoeff",
    "Note.ProblemFive.direct_sum","TTG.Boolean.return_error","Note.ProblemFive.error_identity",
    "Note.ProblemFive.second_order","Note.ProblemFive.listing_exists","Note.ProblemFive.test_spec",
    "Note.ProblemFive.Listing.product_test","Note.ProblemFive.Listing.finite_rows",
    "Note.ProblemFive.Listing.finite_rank","TTG.Staircase.rank_formula","TTG.Staircase.bounded_rank",
    "Note.ProblemFive.pass_maximality","Note.ProblemFive.universal","Note.ProblemFive.finite_agreement",
    "Note.Net","Note.query","Note.ProblemFive.Circuit","Note.ProblemFive.passSet"]
  for name in ["TTG.Front.Fixed","TTG.Front.encode","TTG.Front.fixed","TTG.passSet",
      "TTG.Listing.rank_theorem","TTG.Listing.finite_rank","TTG.pass_maximality",
      "TTG.Problem","TTG.Query","TTG.Circuit","sorryAx"] do
    if mainProof.contains name.toName then throw <| IO.userError s!"Unexpected dependency {name}"
    IO.println s!"  absent from the main proof: {name}"
  Audit.replay data roots

