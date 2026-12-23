module
public import Note.Arithmetic
public import Note.Mixing

@[expose] public section
noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  GlobalLattices MetricLattice GaussianModel.Definable Prices AdelicRecords Filter
open scoped NumberField.House
namespace Note.Graph
open Note.Arithmetic
attribute [local instance] AdelicRecords.priceZero AdelicRecords.priceAdd
variable (h : LocalLogVolumeFamily ℚ)

def graph (k : ℕ) (W : h.model.steps) : h.model.Definable :=
  ⟨_,(IsDefinableFrom.of_mem W.2).map (Matrix.of fun (i : Bool) (_ : Unit) =>
    if i then (k:ℚ) else 1)⟩

def pair (U V : h.model.steps) (k : ℕ) :=
  (graph h 2 U).directSum (graph h k V)

def testRow (x y : ℕ) : Matrix Unit (Bool ⊕ Bool) (𝓞 ℚ) :=
  Matrix.of fun _ => Sum.elim (fun i => if i then x else 0) (fun i => if i then y else 0)

theorem test_size (x y : ℕ) :
    (testRow x y).hadamardSize = Real.log (1+x+y) := by
  have m (n : ℕ) : house (n:ℚ) = (n:ℝ) := by
    have q : house (1:ℚ) = 1 := by simp [house]
    simpa [q] using house_nat_mul (1:ℚ) n
  have z : house (0:ℚ) = 0 := by simp [house]
  simp [hadamardSize,Tensor.mass,testRow,Fintype.sum_sum_type,m,z]
  ring_nf

abbrev Prime := HeightOneSpectrum (𝓞 ℚ)
abbrev ord (n : ℕ) (p : Prime) : ℝ := NumberField.divisor (n : 𝓞 ℚ) p

def count (U V : h.model.steps) (k x y : ℕ) (p : Prime) (n : ℕ) : ℝ :=
  ((h.localLattices p).lattice (pair h U V k).sub n).conditions
    ((testRow x y).mapAlgebraMap (𝓞 (AlgebraicClosure ℚ)))
    ((h.localLattices p).place.ball n Unit)

/-- The graph-lattice part of (O5), stated before summing over primes or
applying any height inequality. It is a hypothesis in the note. -/
structure LatticeTable (U V : h.model.steps) (k : ℕ) (d : ℝ) : Prop where
  dimU : dim U.val = 1-d
  dimV : dim V.val = d
  meet : dim (U.val ⊓ V.val) = 0
  full : U.val ⊔ V.val = ⊤
  image : ∀ x y : ℕ, 0 < x → 0 < y →
    dim ((pair h U V k).sub.map ((testRow x y).mapAlgebraMap ℚ)) = 1
  lengths : ∀ x y : ℕ, 0 < x → 0 < y → ∀ p : Prime, ∀ᶠ n : ℕ in atTop,
    count h U V k x y p n ≤ (n-ord (2*x) p)*(1-d)+(n-ord (k*y) p)*d

theorem lower_by_move {ι : Type} [Fintype ι] (X : h.model.Definable)
    (p : Matrix ι X.ι (𝓞 ℚ)) (s : Finset Prime) (n : ℕ) :
    GlobalLattices.index h.localLattices s n p X.sub - p.hadamardSize ≤ minimum h X := by
  let a := P h
  have ok : Safe a.relation := a.quotient_safe.mpr (fun {_} t => h.hadamardBound _ t)
  obtain ⟨f,v,e⟩ := (maximum_difference finiteSites a.rules ok (a.tag X) 0).1
  have t : a.relation (a.tag X) (a.tag (X.infKer p))
      (p.hadamardSize-GlobalLattices.index h.localLattices s n p X.sub) :=
    (a.represented _ _ _).mpr (Builds.infKer p s n)
  have z := v.pay t
  have b := v.nonneg a.rules (a.tag (X.infKer p))
  change GlobalLattices.index h.localLattices s n p X.sub - p.hadamardSize ≤
    -Prices.ceiling LocalPerm a.relation (a.tag X) 0
  rw [e,v.zero];linarith

theorem product (x : ℕ) {s : Finset Prime}
    (inc : (NumberField.divisor (x:𝓞 ℚ)).support ⊆ s) :
    (∑ p ∈ s, p.normalizedLogNorm * ord x p) = Real.log x := by
  simpa [ord] using (normalizedLogAbsNorm_eq_sum_of_subset inc).symm

theorem graph_lower {U V : h.model.steps} {k : ℕ} {d : ℝ}
    (tab : LatticeTable h U V k d) (dp : 0 < d) (dq : d < 1) (kp : 0 < k) :
    (1-d)*Real.log 2 + d*Real.log k - Threshold.ent d ≤ minimum h (pair h U V k) := by
  apply Threshold.lower_limit dp dq (Nat.cast_pos.mpr kp)
  intro x y xp yp
  classical
  let s := (NumberField.divisor (↑(2*x) : 𝓞 ℚ)).support ∪
    (NumberField.divisor (↑(k*y) : 𝓞 ℚ)).support
  have low : ∀ᶠ n : ℕ in atTop, ∀ p ∈ s,
      count h U V k x y p n ≤ (n-ord (2*x) p)*(1-d)+(n-ord (k*y) p)*d :=
    (Filter.eventually_all_finset s).mpr fun p _ => tab.lengths x y xp yp p
  obtain ⟨n,a⟩ := low.exists
  have price := lower_by_move h (pair h U V k) (testRow x y) s n
  apply le_trans _ price
  refine sub_le_sub ?_ (test_size x y).le
  have l := product (2*x) (s:=s) Finset.subset_union_left
  have r := product (k*y) (s:=s) Finset.subset_union_right
  push_cast at l r
  rw [←l,←r,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have b := a p hp
  unfold count at b
  have t := (h.localLattices p).conditions_lattice (testRow x y) (pair h U V k).sub n
  rw [tab.image x y xp yp] at t
  have aux {a b c u v w : ℝ} (h : a = b*1 - c) (g : a ≤ (b-u)*(1-d)+(b-v)*d) (z : 0 ≤ w) :
      (1-d)*(w*u)+d*(w*v) ≤ w*c := by
    have le : (1-d)*u+d*v ≤ c := by linarith only [h,g]
    linarith only [mul_le_mul_of_nonneg_left le z]
  exact aux t b p.normalizedLogNorm_pos.le

end Note.Graph
