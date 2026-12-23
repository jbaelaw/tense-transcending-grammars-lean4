# Attribution

## The release
This project is a rewriting of the public Lean proof in the release of Alpöge et al. (<https://math.mit.edu/~drew/alpoge-anon-claude/>). The definitions in `src/Definitions` and the statements of the stronger forms in `src/Theorems` are adapted, with changes, from the statement files of that release, and `lakefile.toml` is adapted from it. The other Lean files were written with that release's proofs as a guide. The material from the release is included under Apache 2.0.

## Other sources
Comments cite the literature; the citations were supplied by Claude and no person has checked them. Some proofs follow a text closely: the uniformisation theorem (Marshall's notes, Ahlfors), the Morse lemma (Stacks Project, 0CBY), Khovanskii's bound (order of proof after Lotz–Natarajan and Sottile), André–Oort from Zilber–Pink (Daw–Ren). The first outline of Landau's lemma (`Lib.Analysis.Mellin.Laplace`) followed the Lean proof of the Generalized Riemann Hypothesis for Dirichlet L-functions (<https://github.com/lsernau/grh-lean>) and Montgomery–Vaughan, Lemma 15.1.

## Mathlib
Each declaration below adapts or closely follows, in whole or in part and with changes, a definition, statement or proof from Mathlib (Apache License, Version 2.0). Names may omit a namespace. Mathlib names and files are those of commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

| file | declaration | Mathlib declaration | Mathlib file |
|---|---|---|---|
| `src/Lib/Abelian/LogGroup/CutOut.lean` | `Projectivization.IsCutOut.inter` | `IsGδ.inter` | `Mathlib/Topology/GDelta/Basic.lean` |
| `src/Lib/Abelian/Reduction/CongruentEmbedding.lean` | `adjoin_le_span_prod_pow` | `IsLocalRing.span_eq_top_of_tmul_eq_basis` | `Mathlib/RingTheory/LocalRing/Module.lean` |
| `src/Lib/Abelian/Semistable/Fibre.lean` | `AbelianVariety.SmoothModel.IsLaw.isCommMonObj` | `AlgebraicGeometry.ext_of_isDominant_of_isSeparated` | `Mathlib/AlgebraicGeometry/Morphisms/Separated.lean` |
| `src/Lib/Abelian/Theta/AppellHumbert.lean` | `SeveralVariables.exists_analyticAt_re_eq` | `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` | `Mathlib/Analysis/Complex/Harmonic/Analytic.lean` |
| `src/Lib/Abelian/Torus/Frame.lean` | `ContinuousLinearEquiv.volume_preimage_symm_cube` | `NumberField.mixedEmbedding.volume_fundamentalDomain_stdBasis` | `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean` |
| `src/Lib/Abelian/Variety/Projective.lean` | `AlgebraicGeometry.IsModel.exists_complexPoint_comp_eq` | `AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed` | `Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean` |
| `src/Lib/Analysis/Calculus/Matrix.lean` | `AnalyticAt.matrix_mul` | `Continuous.matrix_mul` | `Mathlib/Topology/Instances/Matrix.lean` |
| `src/Lib/Analysis/Calculus/Matrix.lean` | `AnalyticAt.matrix_transpose` | `Continuous.matrix_transpose` | `Mathlib/Topology/Instances/Matrix.lean` |
| `src/Lib/Analysis/Fourier/Torus.lean` | `TorusFourier.IsPeriodic.isCompact_range` | `Function.Periodic.compact_of_continuous` | `Mathlib/Topology/Instances/Real/Lemmas.lean` |
| `src/Lib/Analysis/Integral/AreaFormula.lean` | `MeasureTheory.lintegral_tsum_fiber` | `MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image₀` | `Mathlib/MeasureTheory/Function/Jacobian.lean` |
| `src/Lib/Analysis/Integral/Semicontinuous.lean` | `IsCompact.eventually_forall_mem` | `IsCompact.eventually_forall_of_forall_eventually` | `Mathlib/Topology/Compactness/Compact.lean` |
| `src/Lib/Analysis/Integral/Semicontinuous.lean` | `UpperSemicontinuousAt.eventually_lt_coe` | `ContinuousAt.eventually_lt` | `Mathlib/Topology/Order/OrderClosed.lean` |
| `src/Lib/Analysis/Integral/Tonelli.lean` | `ENNReal.tsum_pi_prod` | `MeasureTheory.integral_fintype_prod_eq_prod` | `Mathlib/MeasureTheory/Integral/Pi.lean` |
| `src/Lib/Analysis/Integral/Tonelli.lean` | `MeasureTheory.lintegral_fin_prod` | `MeasureTheory.integral_fin_nat_prod_eq_prod`, `MeasureTheory.Integrable.fin_nat_prod` | `Mathlib/MeasureTheory/Integral/Pi.lean` |
| `src/Lib/Analysis/Mellin/Laplace.lean` | `HasLaplace` | `HasMellin`, `MellinConvergent` | `Mathlib/Analysis/MellinTransform.lean` |
| `src/Lib/Analysis/Mellin/Laplace.lean` | `laplace_dilate` | `mellin_comp_mul_left` | `Mathlib/Analysis/MellinTransform.lean` |
| `src/Lib/Analysis/Mellin/Window.lean` | `Mellin.hasMellin_indicator_Ioc` | `hasMellin_one_Ioc` | `Mathlib/Analysis/MellinTransform.lean` |
| `src/Lib/Analysis/RealVariable/Supergradient.lean` | `integral_supergradient` | `AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub` | `Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean` |
| `src/Lib/Analysis/SumBounds.lean` | `norm_tsum_sub_sum_le` | `tendstoUniformlyOn_tsum` | `Mathlib/Analysis/Normed/Group/FunctionSeries.lean` |
| `src/Lib/Arithmetic/LandauBound.lean` | `Filter.coLandau` | `Filter.cofinite` | `Mathlib/Order/Filter/Cofinite.lean` |
| `src/Lib/Automorphic/Degree/Basis.lean` | `HermitianDatum.exists_isFormBasis_restrict_eq` | `Module.Basis.mkFinSnoc`, `Module.Basis.mkFinCons` | `Mathlib/LinearAlgebra/Basis/Fin.lean` |
| `src/Lib/Automorphic/Series/Petersson.lean` | `HermitianDatum.IsRealAut.measurePreserving` | the unnamed instance at line 88 | `Mathlib/Analysis/Complex/UpperHalfPlane/Measure.lean` |
| `src/Lib/Birational/BaseLocus.lean` | `FunctionField.onCoeffs_mem_polynomialsOfOrder` | `Derivation.mapCoeffs` | `Mathlib/RingTheory/Derivation/MapCoeffs.lean` |
| `src/Lib/Birational/Effective/Adjunction.lean` | `Cartier.Reduction.exists_tensorProduct` | `CommRingCat.pushoutCoconeIsColimit` | `Mathlib/Algebra/Category/Ring/Constructions.lean` |
| `src/Lib/CatZero/Basic.lean` | `CatZeroCone.ext_inner_right` | `ext_inner_right` | `Mathlib/Analysis/InnerProductSpace/Basic.lean` |
| `src/Lib/CatZero/Basic.lean` | `CatZeroCone.inner_zero_left` | `InnerProductSpace.Core.inner_zero_left`, `inner_zero_left` | `Mathlib/Analysis/InnerProductSpace/Defs.lean`, `Mathlib/Analysis/InnerProductSpace/Basic.lean` |
| `src/Lib/CatZero/Basic.lean` | `CatZeroCone.lipschitzWith_smul` | `lipschitzWith_smul` | `Mathlib/Analysis/Normed/MulAction.lean` |
| `src/Lib/CatZero/Basic.lean` | `Continuous.coneAdd` | `Real.hasLipschitzAdd` | `Mathlib/Topology/MetricSpace/Algebra.lean` |
| `src/Lib/CatZero/Basic.lean` | `Continuous.coneInner` | `Continuous.inner` | `Mathlib/Analysis/InnerProductSpace/Continuous.lean` |
| `src/Lib/CatZero/Basic.lean` | `Filter.Tendsto.coneInner` | `Filter.Tendsto.inner` | `Mathlib/Analysis/InnerProductSpace/Continuous.lean` |
| `src/Lib/CatZero/Projection.lean` | `CatZeroCone.IsConvex.exists_add_dist_sq_le` | `exists_norm_eq_iInf_of_complete_convex` | `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean` |
| `src/Lib/CatZero/Ultralimit.lean` | `CatZeroCone.Ultralimit.Represents.congr_dist` | `Filter.Tendsto.congr_dist` | `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean` |
| `src/Lib/Chevalley/Building/Contraction.lean` | `PadicInt.isOpen_generalLinear` | `Submonoid.isOpen_units` | `Mathlib/Topology/Algebra/Group/Units.lean` |
| `src/Lib/Chevalley/Group/Unipotent.lean` | `ChevalleyLattice.IsLargeCharacteristic.unipotentRadical_le_map` | `DFinsupp.mapRange_surjective` | `Mathlib/Data/DFinsupp/Defs.lean` |
| `src/Lib/Chevalley/RootSystem/Basic.lean` | `Finset.prod_zpow_eq_zpow_sum` | `Finset.prod_pow_eq_pow_sum` | `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` |
| `src/Lib/Chevalley/RootSystem/Minuscule.lean` | `ChevalleyLattice.exists_basis_h_eq_coroot` | `LieAlgebra.exists_basis_of_base` | `Mathlib/Algebra/Lie/Basis/Base.lean` |
| `src/Lib/Chevalley/RootSystem/Weyl.lean` | `ChevalleyLattice.weylGroup` | `RootPairing.weylGroup` | `Mathlib/LinearAlgebra/RootSystem/WeylGroup.lean` |
| `src/Lib/Circuit/Logic.lean` | `Circuit.HasCircuitOfLevel.optionElim` | `Computable.option_casesOn` | `Mathlib/Computability/Partrec.lean` |
| `src/Lib/ClassField/Cyclotomic.lean` | `ZMod.orderOf_natCast_pow_sub_one` | `Nat.probablePrime_iff_zmod_one` | `Mathlib/NumberTheory/FermatPsp.lean` |
| `src/Lib/CommAlg/Affine/IsolatedPoint.lean` | `Algebra.QuasiFiniteAt.of_isMin_of_isMax` | `Algebra.QuasiFiniteAt.isClopen_singleton`, `Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber` | `Mathlib/RingTheory/QuasiFinite/Basic.lean`, `Mathlib/RingTheory/ZariskisMainTheorem.lean` |
| `src/Lib/CommAlg/Affine/JacobianCriterion.lean` | `algebraicIndependent_of_aeval_pderiv_eq_zero` | `exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow` | `Mathlib/FieldTheory/SeparablyGenerated.lean` |
| `src/Lib/CommAlg/Affine/Nullstellensatz.lean` | `IsAlgClosed.exists_algHom_apply_ne_zero` | `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal` | `Mathlib/RingTheory/Nullstellensatz.lean` |
| `src/Lib/CommAlg/Augmentation.lean` | `Ideal.sup_pow_add_le_pow_sup_pow_succ` | `Ideal.sup_pow_add_le_pow_sup_pow`, `Ideal.exists_radical_pow_le_of_fg` | `Mathlib/RingTheory/Ideal/Operations.lean`, `Mathlib/RingTheory/Finiteness/Ideal.lean` |
| `src/Lib/CommAlg/Etale/Away.lean` | `Algebra.Etale.mem_map_of_forall_under_eq` | `Algebra.FormallyUnramified.quotient_map` | `Mathlib/RingTheory/Unramified/Basic.lean` |
| `src/Lib/CommAlg/Etale/Away.lean` | `IsLocalization.of_fractions` | `Algebra.essFiniteType_cond_iff` | `Mathlib/RingTheory/EssentialFiniteness.lean` |
| `src/Lib/CommAlg/Etale/Finite.lean` | `Algebra.isEtaleAt_bot` | `Algebra.isUnramifiedAt_bot`, `not_dvd_differentIdeal_iff` | `Mathlib/NumberTheory/RamificationInertia/Unramified.lean`, `Mathlib/RingTheory/DedekindDomain/Different.lean` |
| `src/Lib/CommAlg/Etale/Presentation.lean` | `AlgHom.exists_etale_lift` | the unnamed instance at line 567, `Algebra.IsStandardSmoothOfRelativeDimension.exists_subalgebra_fg` | `Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean`, `Mathlib/RingTheory/Smooth/NoetherianDescent.lean` |
| `src/Lib/CommAlg/Etale/UnramifiedNormal.lean` | `MvPolynomial.isIntegrallyClosed` | `MvPolynomial.isRegularRing_of_isRegularRing`, `MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`, `ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial` | `Mathlib/RingTheory/RegularLocalRing/Polynomial.lean`, `Mathlib/RingTheory/KrullDimension/Polynomial.lean`, `Mathlib/RingTheory/KrullDimension/NonZeroDivisors.lean` |
| `src/Lib/CommAlg/IntegralExtension/Basic.lean` | `isIntegral_adjoin_range_comp_iff` | `IsTranscendenceBasis.algebraMap_comp` | `Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean` |
| `src/Lib/CommAlg/IntegralExtension/Conjugate.lean` | `Algebra.IsInvariant.integralClosure` | `IsGaloisGroup.of_isFractionRing` | `Mathlib/RingTheory/IsGaloisGroup/Basic.lean` |
| `src/Lib/CommAlg/IntegralExtension/DualBases.lean` | `MulSemiringAction.finite_and_etale` | `finite_projective_of_one_mem_range_dualTensorHom` | `Mathlib/LinearAlgebra/Contraction.lean` |
| `src/Lib/CommAlg/Localization/HomOn.lean` | `IsAlgHomOn.map_aeval` | `MvPolynomial.comp_aeval_apply` | `Mathlib/Algebra/MvPolynomial/Eval.lean` |
| `src/Lib/CommAlg/Localization/Specialization.lean` | `RingHom.map_aeval` | `MvPolynomial.map_aeval` | `Mathlib/Algebra/MvPolynomial/Eval.lean` |
| `src/Lib/CommAlg/Localization/Specialization.lean` | `SpecializesOver.of_int` | `IsStronglyTranscendental.of_isLocalization_left` | `Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean` |
| `src/Lib/CommAlg/Submodule/Pow.lean` | `Submodule.map_homogeneousSubmodule_aeval` | `Ideal.span_eq_map_homogeneousSubmodule`, `Ideal.span_pow_eq_map_homogeneousSubmodule` | `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean` |
| `src/Lib/CommAlg/Submodule/Pow.lean` | `Submodule.mem_span_range_pow_iff` | `Ideal.span_pow_eq_map_homogeneousSubmodule` | `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean` |
| `src/Lib/Complex/Holomorphic/Division.lean` | `SeveralVariables.eq_add_meanFDeriv` | `intervalIntegral.integral_unitInterval_deriv_eq_sub` | `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean` |
| `src/Lib/Complex/Holomorphic/Division.lean` | `SeveralVariables.norm_meanFDeriv_le` | `norm_curveIntegral_segment_le` | `Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean` |
| `src/Lib/Complex/Holomorphic/ExponentialType.lean` | `Complex.norm_le_mul_exp_of_periodic` | `Function.Periodic.exp_decay_sub_of_bounded_at_inf` | `Mathlib/Analysis/Complex/Periodic.lean` |
| `src/Lib/Complex/Holomorphic/LeftInverse.lean` | `AnalyticAt.exists_leftInverse` | `AnalyticAt.analyticAt_localInverse` | `Mathlib/Analysis/Calculus/InverseFunctionTheorem/Analytic.lean` |
| `src/Lib/Complex/Holomorphic/Lift.lean` | `SeveralVariables.exists_analyticOnNhd_proportional` | `MeromorphicOn.extract_zeros_poles`, `MeromorphicOn.exists_canonicalDecomp` | `Mathlib/Analysis/Meromorphic/FactorizedRational.lean`, `Mathlib/Analysis/Complex/CanonicalDecomposition.lean` |
| `src/Lib/Complex/Holomorphic/LogDerivBound.lean` | `tendsto_sub_mul_logDeriv` | `meromorphicOrderAt_logDeriv_nonneg` | `Mathlib/Analysis/Meromorphic/Order.lean` |
| `src/Lib/Complex/Holomorphic/Montel.lean` | `SeveralVariables.analyticAt_tsum` | `Complex.hasSum_deriv_of_summable_norm` | `Mathlib/Analysis/Complex/LocallyUniformLimit.lean` |
| `src/Lib/Complex/Holomorphic/Osgood.lean` | `DifferentiableOn.analyticOnNhd_of_finiteDimensional` | `DifferentiableOn.analyticOnNhd` | `Mathlib/Analysis/Complex/CauchyIntegral.lean` |
| `src/Lib/Complex/Holomorphic/Osgood.lean` | `SeveralVariables.analyticAt_iff_eventually_differentiableAt` | `Complex.analyticAt_iff_eventually_differentiableAt` | `Mathlib/Analysis/Complex/CauchyIntegral.lean` |
| `src/Lib/Complex/Holomorphic/Periodic.lean` | `SeveralVariables.IsPeriodicOnTube.exists_comp_exp_eq` | `Function.Periodic.differentiableAt_cuspFunction_zero`, `UpperHalfPlane.differentiableAt_cuspFunction` | `Mathlib/Analysis/Complex/Periodic.lean`, `Mathlib/NumberTheory/ModularForms/QExpansion.lean` |
| `src/Lib/Complex/Holomorphic/VanishingConditions.lean` | `rank_map_le_of_vanishesToOrder` | `Nat.choose_add_le_add_one_pow` | `Mathlib/Data/Nat/Choose/Bounds.lean` |
| `src/Lib/Complex/Multivalued/Basic.lean` | `UniversalCover.isCoveringMap` | `IsCoveringMapOn.of_isCoveringMap_subtype` | `Mathlib/Topology/Covering/Basic.lean` |
| `src/Lib/Complex/Multivalued/FunctionField.lean` | `AlgHom.exists_monoidHom_apply_eq_smul` | `IntermediateField.restrictRestrictAlgEquivMapHom` | `Mathlib/FieldTheory/Galois/Basic.lean` |
| `src/Lib/Complex/Multivalued/FunctionField.lean` | `ComplexPoint.Cover.integralMap` | `galRestrict'` | `Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean` |
| `src/Lib/Complex/Multivalued/RiemannExistence.lean` | `Polynomial.exists_isRoot_apply_eq` | `Polynomial.Splits.mem_range_of_isRoot` | `Mathlib/Algebra/Polynomial/Splits.lean` |
| `src/Lib/Complex/Plurisubharmonic/MaximumPrinciple.lean` | `SeveralVariables.SuperharmonicAt` | `InnerProductSpace.HarmonicAt` | `Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean` |
| `src/Lib/Complex/Uniformization/Disc.lean` | `ContMDiff.exists_exp_eq` | `Complex.exists_continuousOn_eqOn_exp_comp` | `Mathlib/Analysis/Complex/BranchLogRoot.lean` |
| `src/Lib/Complex/Uniformization/Disc.lean` | `nhds_basis_chartAt_closedBall` | `ChartedSpace.locallyCompactSpace`, `ChartedSpace.locallyConnectedSpace` | `Mathlib/Geometry/Manifold/ChartedSpace.lean` |
| `src/Lib/Complex/Uniformization/HalfPlane.lean` | `UpperHalfPlane.exists_conj_apply_eq_zero` | `UpperHalfPlane.isElliptic_of_exists_smul_eq_self` | `Mathlib/Analysis/Complex/UpperHalfPlane/FixedPoints.lean` |
| `src/Lib/Complex/Uniformization/HalfPlane.lean` | `UpperHalfPlane.tendsto_nome` | `UpperHalfPlane.qParam_tendsto_atImInfty` | `Mathlib/NumberTheory/ModularForms/QExpansion.lean` |
| `src/Lib/Complex/Uniformization/Parametrization.lean` | `Curve.Place.IsParametrization.tendsto_apply_cocompact` | `tendsto_cobounded_of_meromorphicOrderAt_neg` | `Mathlib/Analysis/Meromorphic/Order.lean` |
| `src/Lib/Complex/Uniformization/Perron.lean` | `dirichlet_exists_isModulusOn` | `ChartedSpace.locallyCompactSpace`, `ChartedSpace.locallyConnectedSpace` | `Mathlib/Geometry/Manifold/ChartedSpace.lean` |
| `src/Lib/Complex/Uniformization/Surface.lean` | `IsLocalHomeomorph.exists_isManifold` | `IsLocalHomeomorph.chartedSpaceOfRightInverse` | `Mathlib/Geometry/Manifold/ChartedSpace.lean` |
| `src/Lib/Complex/Uniformization/Surface.lean` | `norm_le_of_frontier` | `MDifferentiableOn.norm_eqOn_of_isPreconnected_of_isMaxOn`, `Complex.norm_le_of_forall_mem_frontier_norm_le` | `Mathlib/Geometry/Manifold/Complex.lean`, `Mathlib/Analysis/Complex/AbsMax.lean` |
| `src/Lib/Computability/Arithmetic.lean` | `Primrec.int_list_sum` | `Primrec.list_sum` | `Mathlib/Computability/Primrec/List.lean` |
| `src/Lib/Convex/Alexandrov.lean` | `LocallyLipschitz.ae_differentiableAt` | `LipschitzWith.ae_differentiableAt` | `Mathlib/Analysis/Calculus/Rademacher.lean` |
| `src/Lib/Convex/Caratheodory.lean` | `PointedCone.exists_linearIndependent_of_mem_hull` | `Caratheodory.mem_convexHull_erase` | `Mathlib/Analysis/Convex/Caratheodory.lean` |
| `src/Lib/Curve/Pointed/Monic.lean` | `Curve.Place.IsMonic.exists_isWeierstrassPair` | `Valuation.exists_map_eq_of_map_sum_eq_zero` | `Mathlib/RingTheory/Valuation/Basic.lean` |
| `src/Lib/Curve/Reduction/AlmostAll.lean` | `AlgebraicGeometry.etale_of_smooth_of_etale_genericFibre` | `Algebra.FormallyUnramified.of_formallyUnramified_tensorProduct_of_faithfullyFlat` | `Mathlib/RingTheory/Etale/Descent.lean` |
| `src/Lib/Curve/Reduction/AlmostAll.lean` | `AlgebraicGeometry.isIso_stalkMap_genericFibre` | `AlgebraicGeometry.Flat.epi_of_flat_of_surjective` | `Mathlib/AlgebraicGeometry/Morphisms/Flat.lean` |
| `src/Lib/Curve/Reduction/AlmostAll.lean` | `AlgebraicGeometry.mem_smoothLocus_of_smooth_genericFibre` | `AlgebraicGeometry.Scheme.Hom.preimage_smoothLocus_eq` | `Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean` |
| `src/Lib/Curve/Scheme/Dictionary.lean` | `SmoothCurve.finite_residueField` | `AlgebraicGeometry.residueFieldIsoBase` | `Mathlib/AlgebraicGeometry/AlgClosed/Basic.lean` |
| `src/Lib/Derivation/AnalyticEmbedding.lean` | `Derivation.exists_algHom_germ` | the unnamed instance at line 137 | `Mathlib/RingTheory/Localization/AsSubring.lean` |
| `src/Lib/Derivation/Basic.lean` | `Derivation.logDeriv_div` | `Differential.logDeriv_div` | `Mathlib/FieldTheory/Differential/Basic.lean` |
| `src/Lib/Derivation/Basic.lean` | `Derivation.logDeriv_inv` | `logDeriv_inv` | `Mathlib/Analysis/Calculus/LogDeriv.lean` |
| `src/Lib/Derivation/Basic.lean` | `Derivation.map_aeval_eq_sum_pderiv` | `Derivation.map_aeval` | `Mathlib/RingTheory/Derivation/Basic.lean` |
| `src/Lib/Derivation/Basic.lean` | `Derivation.onCoeffs` | `Derivation.mapCoeffs` | `Mathlib/RingTheory/Derivation/MapCoeffs.lean` |
| `src/Lib/Derivation/Taylor.lean` | `Derivation.IsCommuting.taylorHom` | `Polynomial.taylorAlgHom` | `Mathlib/Algebra/Polynomial/Taylor.lean` |
| `src/Lib/Derivation/Unramified.lean` | `Algebra.FormallyEtale.of_bijective_mapBaseChange` | `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale` | `Mathlib/RingTheory/Etale/Kaehler.lean` |
| `src/Lib/Derivation/Unramified.lean` | `Algebra.FormallySmooth.exists_derivation_extension` | `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale` | `Mathlib/RingTheory/Etale/Kaehler.lean` |
| `src/Lib/Derivation/Wronskian.lean` | `Derivation.iterate_apply_mul` | `LieDerivation.iterate_apply_lie`, `LieAlgebra.ad_pow_lie`, `LieModule.toEnd_pow_lie` | `Mathlib/Algebra/Lie/Derivation/Basic.lean`, `Mathlib/Algebra/Lie/OfAssociative.lean` |
| `src/Lib/Elimination/Arithmetic/CommonHypersurface.lean` | `Size.exists_common_equation_of_absLogHeight₁_le` | `Polynomial.bUnion_roots_finite` | `Mathlib/Algebra/Polynomial/Roots.lean` |
| `src/Lib/Elimination/Arithmetic/Height.lean` | `Size.normal_and_finrank_le_adjoin_smallPolyRoots` | `IntermediateField.splits_of_mem_adjoin`, `IsNormalClosure.normal` | `Mathlib/FieldTheory/Normal/Basic.lean`, `Mathlib/FieldTheory/Normal/Closure.lean` |
| `src/Lib/Elimination/ComplexPoints/Discriminant.lean` | `Ramification.IsUnramified.finite_and_etale` | `IsGaloisGroup.of_isFractionRing`, `Algebra.isInvariant_of_isGalois` | `Mathlib/RingTheory/IsGaloisGroup/Basic.lean`, `Mathlib/RingTheory/Invariant/Galois.lean` |
| `src/Lib/Elimination/Ideal/Cramer.lean` | `MvPolynomial.aeval_pi_apply` | `Polynomial.aeval_pi_apply` | `Mathlib/Algebra/Polynomial/AlgebraMap.lean` |
| `src/Lib/Elimination/Ideal/Saturation.lean` | `MonomialOrder.LeadsWith.exists_sub_eq` | `MonomialOrder.degree_sPolynomial` | `Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean` |
| `src/Lib/Elimination/Integral/Denominator.lean` | `Size.isIntegralOfGrowth_mul_of_mem_insert_inv` | `Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top` | `Mathlib/RingTheory/Polynomial/Ideal.lean` |
| `src/Lib/Elimination/Integral/Growth.lean` | `Size.IntegrallyDominates.of_monic_of_isRoot` | `Polynomial.lifts_and_degree_eq_and_monic` | `Mathlib/Algebra/Polynomial/Lifts.lean` |
| `src/Lib/Elimination/Integral/Growth.lean` | `Size.IsIntegralOfGrowth.coeff_minpoly` | `Polynomial.coeff_le_of_roots_le` | `Mathlib/Topology/Algebra/Polynomial.lean` |
| `src/Lib/Elimination/Integral/Growth.lean` | `Size.IsIntegralOfGrowth.mem_smallPolyRoots` | `Polynomial.coeff_le_of_roots_le` | `Mathlib/Topology/Algebra/Polynomial.lean` |
| `src/Lib/Elimination/Polynomial/CauchyInequality.lean` | `Size.map_sum_le_pow_card_mul` | `Valuation.map_sum_le` | `Mathlib/RingTheory/Valuation/Basic.lean` |
| `src/Lib/Elimination/Root/Splitting.lean` | `Size.ContainsSmallPolyRoots.smallPolyRoots_image_subset` | `Polynomial.Splits.mem_range_of_isRoot` | `Mathlib/Algebra/Polynomial/Splits.lean` |
| `src/Lib/Elliptic/WeierstrassP.lean` | `PeriodPair.exists_weierstrassP_eq` | `PeriodPair.relation_eq_zero` | `Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` |
| `src/Lib/Field/Adjoin.lean` | `IsAlgebraic.adjoin_restrictScalars` | `AlgebraicIndependent.extendScalars` | `Mathlib/RingTheory/AlgebraicIndependent/AlgebraicClosure.lean` |
| `src/Lib/Field/Adjoin.lean` | `Module.Basis.adjoin_range_eq_top` | `Field.Emb.Cardinal.adjoin_basis_eq_top` | `Mathlib/FieldTheory/CardinalEmb.lean` |
| `src/Lib/Field/Adjoin.lean` | the unnamed instance at line 254 | the unnamed instance at line 61 | `Mathlib/FieldTheory/IntermediateField/Adjoin/Algebra.lean` |
| `src/Lib/Field/Automorphism/Galois.lean` | `IntermediateField.fixingSubgroup_fixedField_of_isOpen` | `InfiniteGalois.fixingSubgroup_fixedField` | `Mathlib/FieldTheory/Galois/Infinite.lean` |
| `src/Lib/Field/Automorphism/Steinitz.lean` | `IsAlgClosed.exists_algEquiv_apply_eq_of_trdeg_eq` | `IsAlgClosed.equivOfTranscendenceBasis` | `Mathlib/FieldTheory/IsAlgClosed/Classification.lean` |
| `src/Lib/Field/FiniteExtension/ReducedEtale.lean` | `Algebra.etale_of_isReduced` | `Algebra.FormallyEtale.iff_exists_algEquiv_prod`, `Algebra.FormallyEtale.of_formallyUnramified_of_field` | `Mathlib/RingTheory/Etale/Field.lean` |
| `src/Lib/Field/Hyperrat.lean` | `Hyperrat.mem_of_forall_valuationSubring` | `Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn`, `LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn` | `Mathlib/RingTheory/Valuation/LocalSubring.lean` |
| `src/Lib/Field/LinearDisjointness/Basic.lean` | `AlgHom.linearDisjoint_fieldRange` | `IntermediateField.LinearDisjoint.of_basis_right'` | `Mathlib/FieldTheory/LinearDisjoint.lean` |
| `src/Lib/Field/LinearDisjointness/RegularExtension.lean` | `IsAlgClosed.isIntegrallyClosedIn` | `Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed` | `Mathlib/FieldTheory/PurelyInseparable/Basic.lean` |
| `src/Lib/Field/Transcendence/Basis.lean` | `MvPolynomial.algebraicIndependent_X_algebraicClosure` | `Field.infinite_emb_of_transcendental` | `Mathlib/FieldTheory/SeparableDegree.lean` |
| `src/Lib/Field/Transcendence/Derivation.lean` | `IntermediateField.linearDisjoint_of_forall_derivation_extends` | `IntermediateField.linearDisjoint_of_isPurelyInseparable_of_isSeparable` | `Mathlib/FieldTheory/PurelyInseparable/Tower.lean` |
| `src/Lib/Field/Transcendence/Dimension.lean` | `IsTranscendenceBasis.exists_forall_mem` | `exists_isTranscendenceBasis_subset` | `Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean` |
| `src/Lib/Field/Transcendence/RelationDegree.lean` | `AlgebraicIndependent.natDegree_minpoly_eq_degreeOf` | `exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow` | `Mathlib/FieldTheory/SeparablyGenerated.lean` |
| `src/Lib/Field/Ultraproduct.lean` | `Ultrafilter.eventually_forall_iff_forall_pi_eventually` | `Filter.skolem` | `Mathlib/Order/Filter/Basic.lean` |
| `src/Lib/Field/Ultraproduct.lean` | the unnamed instance at line 141 | `Filter.Germ.instGroupWithZero` | `Mathlib/Order/Filter/FilterProduct.lean` |
| `src/Lib/GeometryOfNumbers/Minkowski.lean` | `Matrix.exists_ne_zero_norm_mulVec_lt` | `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt`, `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt'`, `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_of_norm_le` | `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ConvexBody.lean` |
| `src/Lib/GeometryOfNumbers/ReducedBasis.lean` | `Matrix.toLinearMap₂'_int_apply` | `Matrix.toLinearMap₂'_apply'` | `Mathlib/LinearAlgebra/Matrix/SesquilinearForm.lean` |
| `src/Lib/GeometryOfNumbers/SmallKernel.lean` | `Real.exists_forall_abs_mul_sub_round_le` | `AddCircle.exists_norm_nsmul_le` | `Mathlib/NumberTheory/WellApproximable.lean` |
| `src/Lib/Group/AbelianIndex.lean` | `AddSubgroup.index_range_nsmul_eq_mul` | `AddSubgroup.index_range_nsmul` | `Mathlib/GroupTheory/IndexNSmul.lean` |
| `src/Lib/Group/AbelianIndex.lean` | `AddSubgroup.index_range_nsmul_mem_Icc` | `AddSubgroup.index_range_nsmul` | `Mathlib/GroupTheory/IndexNSmul.lean` |
| `src/Lib/Group/IndexBound.lean` | `Subgroup.relIndex_mem_Icc_trans` | `Subgroup.relIndex_inf_le`, `Subgroup.relIndex_ne_zero_trans` | `Mathlib/GroupTheory/Index.lean` |
| `src/Lib/Group/Translation.lean` | `Matrix.SpecialLinearGroup.translation` | `Matrix.GeneralLinearGroup.upperRightHom` | `Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean` |
| `src/Lib/Height/GaloisDescent.lean` | `Field.IsDisjointCompositum.exists_descent_of_integral_span` | `linearIndependent_le_span'` | `Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean` |
| `src/Lib/Height/Roots.lean` | `NumberField.affineAbsLogHeight_coeff_minpoly_le` | `NumberField.Embeddings.coeff_bdd_of_norm_le` | `Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean` |
| `src/Lib/Hermitian/Bracket.lean` | `LieLattice.traceForm` | `LieModule.traceForm` | `Mathlib/Algebra/Lie/TraceForm.lean` |
| `src/Lib/Hermitian/Datum/Extension.lean` | `HermitianDatum.WeilRestriction.ratBasis` | `NumberField.integralBasis` | `Mathlib/NumberTheory/NumberField/Basic.lean` |
| `src/Lib/Hermitian/SpecialPoint/Basic.lean` | `LieLattice.centralizer_centralizer_centralizer` | `Set.centralizer_centralizer_centralizer` | `Mathlib/Algebra/Group/Center.lean` |
| `src/Lib/Hodge/LandauGinzburg/Residue.lean` | `temperate.exists_eventually_mul_eq_one` | `SmoothBumpFunction.contMDiff_smul` | `Mathlib/Geometry/Manifold/BumpFunction.lean` |
| `src/Lib/Khovanskii/Curve.lean` | `IsIntegralCurve.add_eq_add` | `IsMIntegralCurve.periodic_of_eq` | `Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean` |
| `src/Lib/LFunction/Artin/Completed.lean` | `NumberField.map_restrictHom_stabilizer` | `Ideal.map_stabilizer_of_surjective`, `IsGaloisGroup.restrictHom_smul_under` | `Mathlib/RingTheory/Invariant/Basic.lean`, `Mathlib/FieldTheory/Galois/IsGaloisGroup.lean` |
| `src/Lib/LFunction/Artin/Frobenius.lean` | `NumberField.ActsAsPow.mul_iff_mem_inertia` | `IsArithFrobAt.mul_inv_mem_inertia` | `Mathlib/RingTheory/Frobenius.lean` |
| `src/Lib/LFunction/Dedekind/VonMangoldt.lean` | `NumberField.finite_setOf_absNorm_pow_eq` | `Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le` | `Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean` |
| `src/Lib/LFunction/Dedekind/VonMangoldt.lean` | `NumberField.vonMangoldt_nonneg` | `ArithmeticFunction.vonMangoldt_nonneg` | `Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean` |
| `src/Lib/LFunction/Dedekind/VonMangoldt.lean` | `NumberField.vonMangoldt` | `ArithmeticFunction.vonMangoldt` | `Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean` |
| `src/Lib/LFunction/Dedekind/Zeros.lean` | `NumberField.RiemannHypothesis` | `RiemannHypothesis` | `Mathlib/NumberTheory/LSeries/RiemannZeta.lean` |
| `src/Lib/LFunction/Hecke/Series.lean` | `NumberField.hasProd_ofLogDeriv_weightedVonMangoldt` | `DirichletCharacter.eulerProduct_log_eq_LSeries` | `Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean` |
| `src/Lib/LFunction/Hecke/Theta.lean` | `NumberField.ArakelovClassGroup.exists_basis_discr_eq_absNorm_sq_mul_discr` | `NumberField.mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis`, `NumberField.mixedEmbedding.fractionalIdealLatticeBasis` | `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ConvexBody.lean`, `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean` |
| `src/Lib/LFunction/LogSeries.lean` | `LSeries.one_le_norm_ofLogDeriv_mul` | `DirichletCharacter.norm_LSeries_product_ge_one` | `Mathlib/NumberTheory/LSeries/Nonvanishing.lean` |
| `src/Lib/LFunction/LogSeries.lean` | `LSeriesSummable.div_log` | `LSeries.abscissaOfAbsConv_logMul` | `Mathlib/NumberTheory/LSeries/Deriv.lean` |
| `src/Lib/LaurentSeries/Basic.lean` | `LaurentSeries.derivative_coe` | `PowerSeries.derivative_coe` | `Mathlib/RingTheory/PowerSeries/Derivative.lean` |
| `src/Lib/LaurentSeries/Basic.lean` | `LaurentSeries.hasseDeriv_mul` | `Polynomial.hasseDeriv_mul` | `Mathlib/Algebra/Polynomial/HasseDeriv.lean` |
| `src/Lib/LaurentSeries/Basic.lean` | `LaurentSeries.twist` | `MvPowerSeries.rescale`, `PowerSeries.rescale` | `Mathlib/RingTheory/MvPowerSeries/Substitution.lean`, `Mathlib/RingTheory/PowerSeries/Basic.lean` |
| `src/Lib/LaurentSeries/Convergent.lean` | `LaurentSeries.hasSum_deriv_eval` | `Complex.hasSum_deriv_of_summable_norm` | `Mathlib/Analysis/Complex/LocallyUniformLimit.lean` |
| `src/Lib/LaurentSeries/Convergent.lean` | `LaurentSeries.norm_coeff_mul_le` | `fourierCoeff_eq_of_hasSum_of_summable_norm` | `Mathlib/Analysis/Fourier/AddCircle.lean` |
| `src/Lib/Lie/Automorphism/ElementaryGroup.lean` | `LieLattice.elementaryGroup_induction` | `Subgroup.iSup_induction` | `Mathlib/Algebra/Group/Subgroup/Pointwise.lean` |
| `src/Lib/Lie/Automorphism/ElementaryGroup.lean` | `LieLattice.expAdUnit_add` | `NormedSpace.exp_add_of_commute_of_mem_ball` | `Mathlib/Analysis/Normed/Algebra/Exponential.lean` |
| `src/Lib/Lie/Automorphism/ElementaryGroup.lean` | `LieLattice.val_expAdUnit` | `IsNilpotent.exp_eq_sum` | `Mathlib/RingTheory/Nilpotent/Exp.lean` |
| `src/Lib/Lie/Automorphism/ElementaryGroup.lean` | `Polynomial.aeval_add_truncatedExp` | `DividedPowers.OfInvertibleFactorial.dpow_add_of_lt`, `IsNilpotent.exp_add_of_commute`, `NormedSpace.exp_add_of_commute_of_mem_ball` | `Mathlib/RingTheory/DividedPowers/RatAlgebra.lean`, `Mathlib/RingTheory/Nilpotent/Exp.lean`, `Mathlib/Analysis/Normed/Algebra/Exponential.lean` |
| `src/Lib/Lie/Grading/Filtration.lean` | `LieLattice.degrees_inter` | `Finset.SupIndep.sup_inter` | `Mathlib/Order/SupIndep.lean` |
| `src/Lib/Lie/Root/ChevalleyBasis.lean` | `LieAlgebra.IsKilling.IsChevalleySystem.lie_lie_eq_smul` | `LieAlgebra.IsKilling.chainLength_aux`, `LieAlgebra.IsKilling.chainTopCoeff_zero_right`, `LieAlgebra.IsKilling.exists_mem_rootSpace_lie_ne_zero` | `Mathlib/Algebra/Lie/Weights/RootSystem.lean` |
| `src/Lib/Lie/Root/ChevalleyGenerators.lean` | `LieAlgebra.Basis.exists_lieHom_of_chevalley_relations` | `LieAlgebra.Basis.basisProd`, `LieAlgebra.Basis.basisProd_aux`, `LieAlgebra.Basis.prodEquivLeft` | `Mathlib/Algebra/Lie/Basis/Prod.lean` |
| `src/Lib/Lie/Semisimple/Jordan.lean` | `LieLattice.IsKilling.exists_eq_isSemisimple_add_isNilpotent` | `LieAlgebra.ad_mem_adjoin_of_isSemisimple` | `Mathlib/Algebra/Lie/AdjointAction/JordanChevalley.lean` |
| `src/Lib/Lie/Subalgebra/Semisimple.lean` | `LieLattice.eq_bot_of_le_killingPerp` | `LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero` | `Mathlib/Algebra/Lie/CartanCriterion.lean` |
| `src/Lib/Lie/Subspace.lean` | `Submodule.lie_le_iff` | `LieSubmodule.lie_le_iff` | `Mathlib/Algebra/Lie/IdealOperations.lean` |
| `src/Lib/Lie/Subspace.lean` | `Submodule.lie_mem_lie` | `LieSubmodule.lie_mem_lie` | `Mathlib/Algebra/Lie/IdealOperations.lean` |
| `src/Lib/LinearAlgebra/BaseChange/Basic.lean` | `Submodule.gc_piBaseChange` | `Submodule.baseChange_gc` | `Mathlib/LinearAlgebra/TensorProduct/Tower.lean` |
| `src/Lib/LinearAlgebra/Denominator/Basic.lean` | `Matrix.exists_mul_mul_eq_add_smul` | `CongruenceSubgroup.exists_Gamma_le_conj` | `Mathlib/NumberTheory/ModularForms/CongruenceSubgroups.lean` |
| `src/Lib/LinearAlgebra/Determinant/AlternatingMap.lean` | `AlternatingMap.apply_eq_det_smul` | `AlternatingMap.eq_smul_basis_det`, `Module.Basis.ext_alternating` | `Mathlib/LinearAlgebra/Determinant.lean`, `Mathlib/LinearAlgebra/Alternating/Basic.lean` |
| `src/Lib/LinearAlgebra/Determinant/AlternatingMap.lean` | `AlternatingMap.map_sum_smul_eq_det_smul` | `AlternatingMap.eq_smul_basis_det` | `Mathlib/LinearAlgebra/Determinant.lean` |
| `src/Lib/LinearAlgebra/Determinant/AlternatingMap.lean` | `Matrix.det_mul_eq_sum` | `Matrix.det_mul` | `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean` |
| `src/Lib/LinearAlgebra/Determinant/Bounds.lean` | `AbsoluteValue.apply_det_le` | `Matrix.det_le` | `Mathlib/LinearAlgebra/Matrix/AbsoluteValue.lean` |
| `src/Lib/LinearAlgebra/Integral/IntegerMatrix.lean` | `Matrix.isUnit_map_intCast` | `Matrix.IsFiniteCartan.isUnit_map` | `Mathlib/LinearAlgebra/Matrix/Cartan/Basic.lean` |
| `src/Lib/LinearAlgebra/MatrixOnTuples.lean` | `Matrix.onTuples_mul` | `Matrix.Module.matrixModule` | `Mathlib/LinearAlgebra/Matrix/Module.lean` |
| `src/Lib/LinearAlgebra/MatrixOnTuples.lean` | `Matrix.onTuples` | `Matrix.mulVecBilin` | `Mathlib/LinearAlgebra/Matrix/ToLin.lean` |
| `src/Lib/LinearAlgebra/Nilpotent/Basic.lean` | `Matrix.charpoly_eq_X_pow_of_isNilpotent` | `IsNilpotent.charpoly_eq_X_pow_finrank` | `Mathlib/LinearAlgebra/Eigenspace/Zero.lean` |
| `src/Lib/LinearAlgebra/Rank/Basic.lean` | `MultilinearMap.map_mem_of_mem_span` | `PiTensorProduct.submodule_span_eq_top` | `Mathlib/LinearAlgebra/PiTensorProduct/Generators.lean` |
| `src/Lib/LinearAlgebra/Rank/Sylvester.lean` | `SylvesterRank.rank_submatrix_le` | `Matrix.rank_submatrix_le` | `Mathlib/LinearAlgebra/Matrix/Rank.lean` |
| `src/Lib/LinearAlgebra/Small/Relations.lean` | `linearCombination_comp` | `Finsupp.linearCombination_linear_comp` | `Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean` |
| `src/Lib/LinearAlgebra/Spectrum/Diagonalizable.lean` | `Module.End.ker_aeval_prod_X_sub_C` | `LinearMap.ker_noncommProd_eq_of_supIndep_ker` | `Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean` |
| `src/Lib/LinearAlgebra/Subspace/Avoidance.lean` | `Module.Dual.exists_forall_apply_ne_zero` | `Module.Dual.exists_forall_ne_zero_of_forall_exists` | `Mathlib/Algebra/Module/Submodule/Union.lean` |
| `src/Lib/MixedDomain/Model/Degree.lean` | `PolarizedMixedDatum.ThetaTower.IsSmallSlice.exists_spanning_subfamily` | `Ideal.span_eq_map_homogeneousSubmodule` | `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean` |
| `src/Lib/Modular/Expansions/Holomorphic.lean` | `Modular.orderAt_comp_smul` | `UpperHalfPlane.meromorphicOrderAt_comp_smul` | `Mathlib/Analysis/Complex/UpperHalfPlane/Manifold.lean` |
| `src/Lib/Modular/Expansions/Holomorphic.lean` | `Modular.tendsto_qParam` | `UpperHalfPlane.qParam_tendsto_atImInfty` | `Mathlib/NumberTheory/ModularForms/QExpansion.lean` |
| `src/Lib/Modular/Expansions/JInvariant.lean` | `Modular.exists_three_div_four_le_im_smul` | `ModularGroup.exists_one_half_le_im_smul` | `Mathlib/NumberTheory/Modular.lean` |
| `src/Lib/Modular/Expansions/LaurentSeries.lean` | `LaurentSeries.substXPow` | `HahnSeries.embDomainAlgHom` | `Mathlib/RingTheory/HahnSeries/Multiplication.lean` |
| `src/Lib/Modular/Expansions/LevelOne.lean` | `Modular.qExpansion_E₄_coeff` | `ModularForm.E₄_qExpansion_coeff_one` | `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` |
| `src/Lib/Modular/Expansions/LevelOne.lean` | `Modular.qExpansion_E₆_coeff` | `ModularForm.E₆_qExpansion_coeff_one` | `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` |
| `src/Lib/Modular/Forms/Hecke.lean` | `Modular.slash_coe_eq_iff` | `ModularForm.slash_action_eq'_iff` | `Mathlib/NumberTheory/ModularForms/SlashActions.lean` |
| `src/Lib/Modular/Forms/Hecke.lean` | `Modular.slash_mul` | `ModularForm.slash_mul` | `Mathlib/NumberTheory/ModularForms/SlashActions.lean` |
| `src/Lib/Modular/Functions/Fricke.lean` | `Modular.exists_hasSum_twistedSigma` | `tsum_prod_pow_eq_tsum_sigma` | `Mathlib/NumberTheory/TsumDivisorsAntidiagonal.lean` |
| `src/Lib/Modular/Functions/InvariantDerivative.lean` | `Modular.norm_taylorCoeff_le` | `Derivative.norm_normalizedDerivOfComplex_le` | `Mathlib/NumberTheory/ModularForms/Derivative.lean` |
| `src/Lib/NodalModel/Fibre.lean` | `Curve.exists_isNodal_of_formallySmooth` | `AlgebraicGeometry.exists_smooth_of_formallySmooth_stalk` | `Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean` |
| `src/Lib/NodalModel/Fibre.lean` | `NodalModel.IsModel.of_isNodal` | `AlgebraicGeometry.IsReduced.of_openCover` | `Mathlib/AlgebraicGeometry/Properties.lean` |
| `src/Lib/NumberField/Galois/Complex.lean` | `IntermediateField.isGalois_fixedField_of_finiteIndex` | `IsGalois.of_fixedField_normal_subgroup` | `Mathlib/FieldTheory/Galois/Basic.lean` |
| `src/Lib/NumberField/Galois/Complex.lean` | `ProfiniteInt.map_eq_pow_cyclotomic` | `cyclotomicCharacter.spec` | `Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean` |
| `src/Lib/NumberField/Galois/ConjugatePrimes.lean` | `IsDedekindDomain.HeightOneSpectrum.instMulAction` | the unnamed instance at line 76 | `Mathlib/NumberTheory/RamificationInertia/Galois.lean` |
| `src/Lib/NumberField/Galois/ConjugatePrimes.lean` | `IsDedekindDomain.HeightOneSpectrum.valuation_smul` | `IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver` | `Mathlib/RingTheory/DedekindDomain/AdicValuation/Ramification.lean` |
| `src/Lib/NumberField/Galois/RootsOfUnity.lean` | `IsPrimitiveRoot.coe_autToPow_eq` | `IsPrimitiveRoot.autToPow_eq_modularCyclotomicCharacter` | `Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean` |
| `src/Lib/NumberField/Galois/RootsOfUnity.lean` | `NumberField.irreducible_cyclotomic_of_coprime_discr` | `IsCyclotomicExtension.Rat.adjoin_singleton_eq_top_aux` | `Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean` |
| `src/Lib/NumberField/House/MeanLogNorm.lean` | `NumberField.abs_norm_eq_prod_embeddings` | `NumberField.InfinitePlace.prod_eq_abs_norm` | `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean` |
| `src/Lib/NumberField/House/SmallGenerator.lean` | `NumberField.adjoin_pair_eq_top` | `NumberField.is_primitive_element_of_infinitePlace_lt` | `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean` |
| `src/Lib/NumberField/House/SmallGenerator.lean` | `NumberField.exists_isRelativeMinimum` | `NumberField.mixedEmbedding.exists_primitive_element_lt_of_isReal` | `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ConvexBody.lean` |
| `src/Lib/NumberField/House/SmallResidue.lean` | `NumberField.house_le_of_abs_repr_le` | `NumberField.house.house_le_bound` | `Mathlib/NumberTheory/NumberField/House.lean` |
| `src/Lib/NumberField/Ideal/Generators.lean` | `NumberField.exists_label_injOn_primesOver` | `Ideal.card_primesOverFinset_le_finrank` | `Mathlib/NumberTheory/RamificationInertia/Basic.lean` |
| `src/Lib/NumberField/Ideal/Kummer.lean` | `IntermediateField.cardLE_setOf_mem_of_pow_eq` | `AdjoinRootXPowSubCEquivToRootsOfUnity`, `gal_X_pow_sub_C_isSolvable_aux` | `Mathlib/FieldTheory/KummerExtension.lean`, `Mathlib/FieldTheory/AbelRuffini.lean` |
| `src/Lib/NumberField/Ideal/ModuleIndex.lean` | `IsDedekindDomain.exists_linearEquiv_pi_ideal` | `Module.equiv_free_prod_directSum` | `Mathlib/Algebra/Module/PID.lean` |
| `src/Lib/NumberField/Order.lean` | `IsDedekindDomain.HeightOneSpectrum.bijOn_asIdeal_primesOver` | `IsDedekindDomain.HeightOneSpectrum.equivPrimesOver` | `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean` |
| `src/Lib/NumberField/Order.lean` | `IsDedekindDomain.HeightOneSpectrum.ord_eq_padicValRat` | `Rat.HeightOneSpectrum.valuation_equiv_padicValuation` | `Mathlib/NumberTheory/Padics/HeightOneSpectrum.lean` |
| `src/Lib/NumberField/Order.lean` | `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_le_finrank` | `Ideal.ramificationIdx_le_finrank` | `Mathlib/NumberTheory/RamificationInertia/Basic.lean` |
| `src/Lib/NumberField/Place/Basic.lean` | `AbsoluteValue.det_le_exp` | `Matrix.det_le` | `Mathlib/LinearAlgebra/Matrix/AbsoluteValue.lean` |
| `src/Lib/NumberField/Place/ValuationRing.lean` | `NumberField.Place.under_under` | `AbsoluteValue.under_under`, `Ideal.under_under` | `Mathlib/Analysis/Normed/Ring/WithAbs.lean`, `Mathlib/RingTheory/Ideal/Over.lean` |
| `src/Lib/NumberField/Place/ValuationRing.lean` | `NumberField.exists_compositum` | `IntermediateField.LinearDisjoint.isField_of_forall` | `Mathlib/FieldTheory/LinearDisjoint.lean` |
| `src/Lib/NumberField/Prime/PadicPoint.lean` | `PadicInt.ringHom_eq_of_ker_eq` | `ZMod.ringHom_eq_of_ker_eq` | `Mathlib/RingTheory/ZMod.lean` |
| `src/Lib/NumberField/Prime/PrescribedCompletions.lean` | `Complex.totallyReal` | `NumberField.maximalRealSubfield` | `Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean` |
| `src/Lib/Optimal/ClosedSets/Zariski.lean` | `Zariski.IsNoetherian.sUnion` | `Topology.IsLocallyConstructible.sUnion` | `Mathlib/Topology/Constructible.lean` |
| `src/Lib/Padic/Dwork.lean` | `Subring.seriesBelow` | `MvPowerSeries.LinearTopology.basis` | `Mathlib/RingTheory/MvPowerSeries/LinearTopology.lean` |
| `src/Lib/Padic/Exponential/Logarithm.lean` | `Padic.exp_nsmul` | `NormedSpace.exp_nsmul` | `Mathlib/Analysis/Normed/Algebra/Exponential.lean` |
| `src/Lib/Padic/Exponential/Logarithm.lean` | `Padic.hasStrictFDerivAt_exp_zero` | `hasStrictFDerivAt_exp_zero` | `Mathlib/Analysis/SpecialFunctions/Exponential.lean` |
| `src/Lib/Padic/Period/Cris.lean` | `DeRhamPlus.theta` | `fontaineThetaInvertP` | `Mathlib/RingTheory/Perfectoid/BDeRham.lean` |
| `src/Lib/Padic/Period/Tilt.lean` | the unnamed instance at line 370 | `PreTilt.isDomain` | `Mathlib/RingTheory/Perfection.lean` |
| `src/Lib/Padic/Ramification/Witt.lean` | `PadicPlace.ringHom_ext_of_residue_eq` | `WittVector.factorPowSucc_comp_fontaineThetaModPPow` | `Mathlib/RingTheory/Perfectoid/FontaineTheta.lean` |
| `src/Lib/Padic/Ring/Polydisc.lean` | the unnamed instance at line 264 | `WittVector.isAdicCompleteIdealSpanP` | `Mathlib/RingTheory/WittVector/Complete.lean` |
| `src/Lib/Padic/Ring/WittVector.lean` | `WittVector.ringHom_ext` | `WittVector.eq_of_apply_teichmuller_eq` | `Mathlib/RingTheory/WittVector/TeichmullerSeries.lean` |
| `src/Lib/Polynomial/Derivative/Bivariate.lean` | `Polynomial.Bivariate.coeff_equivMvPolynomial` | `MvPolynomial.optionEquivLeft_coeff_some_coeff_none`, `MvPolynomial.finSuccEquiv_coeff_coeff` | `Mathlib/Algebra/MvPolynomial/Equiv.lean` |
| `src/Lib/Polynomial/Derivative/Directional.lean` | `MvPolynomial.hasFDerivAt_aeval` | `Polynomial.hasFDerivAt_aeval` | `Mathlib/Analysis/Calculus/Deriv/Polynomial.lean` |
| `src/Lib/Polynomial/Divisibility/Relations.lean` | `MvPolynomial.aeval_optionElim` | `MvPolynomial.optionEquivLeft_elim_eval` | `Mathlib/Algebra/MvPolynomial/Equiv.lean` |
| `src/Lib/Polynomial/Homogeneous/Basic.lean` | `MvPolynomial.IsWeightedHomogeneous.aeval_weightedSMul` | `MvPolynomial.IsHomogeneous.eval₂_smul` | `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean` |
| `src/Lib/Polynomial/Homogeneous/Homogenize.lean` | `MvPolynomial.dehomogenize_monomial` | `MvPolynomial.optionEquivLeft_monomial` | `Mathlib/Algebra/MvPolynomial/Equiv.lean` |
| `src/Lib/Polynomial/Homogeneous/Homogenize.lean` | `MvPolynomial.homogenize` | `Polynomial.homogenize` | `Mathlib/Algebra/Polynomial/Homogenize.lean` |
| `src/Lib/Polynomial/Homogeneous/Homogenize.lean` | `MvPolynomial.isHomogeneous_homogenize` | `Polynomial.isHomogeneous_homogenize` | `Mathlib/Algebra/Polynomial/Homogenize.lean` |
| `src/Lib/Polynomial/Multivariate/TotalDegree.lean` | `MvPolynomial.totalDegree_aeval_le_mul` | `MvPolynomial.aeval_natDegree_le` | `Mathlib/RingTheory/Polynomial/Basic.lean` |
| `src/Lib/Polynomial/Multivariate/TotalDegree.lean` | `MvPolynomial.totalDegree_pderiv_lt` | `MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le` | `Mathlib/Algebra/MvPolynomial/Equiv.lean` |
| `src/Lib/Polynomial/Norm/RootBound.lean` | `Polynomial.Monic.exists_isRoot_norm_sub_lt` | `Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt` | `Mathlib/Analysis/Normed/Field/Approximation.lean` |
| `src/Lib/PowerSeries/Adic.lean` | `MvPowerSeries.idealOfVars` | `MvPolynomial.idealOfVars` | `Mathlib/RingTheory/MvPolynomial/Ideal.lean` |
| `src/Lib/PowerSeries/Adic.lean` | `MvPowerSeries.isAdicComplete_comap_constantCoeff` | `WittVector.isAdicCompleteIdealSpanP` | `Mathlib/RingTheory/WittVector/Complete.lean` |
| `src/Lib/PowerSeries/Adic.lean` | `MvPowerSeries.mem_comap_constantCoeff_pow_iff` | `Polynomial.coeff_mem_pow_of_mem_adjoin_C_mul_X`, `Polynomial.coeff_prod_mem_ideal_pow_tsub` | `Mathlib/RingTheory/IntegralClosure/Algebra/Ideal.lean`, `Mathlib/RingTheory/Polynomial/Basic.lean` |
| `src/Lib/PowerSeries/Adic.lean` | `MvPowerSeries.mem_idealOfVars_pow_succ_iff_pderiv_mem` | `MvPowerSeries.pderiv.ext` | `Mathlib/RingTheory/MvPowerSeries/Derivative.lean` |
| `src/Lib/PowerSeries/Adic.lean` | `MvPowerSeries.pderiv_map` | `MvPolynomial.pderiv_map` | `Mathlib/Algebra/MvPolynomial/PDeriv.lean` |
| `src/Lib/PowerSeries/Adic.lean` | `MvPowerSeries.sub_truncTotal_mem_idealOfVars_pow` | `MvPowerSeries.toAdicCompletion_coe`, `MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars` | `Mathlib/RingTheory/MvPowerSeries/Equiv.lean` |
| `src/Lib/PowerSeries/Bounded.lean` | `Valuation.boundedSeries` | `reesAlgebra` | `Mathlib/RingTheory/ReesAlgebra.lean` |
| `src/Lib/Projective/FinitePoints.lean` | `Ideal.finite_zeroLocus_of_forall_isPrime` | `Ideal.finite_minimalPrimes_of_isNoetherianRing` | `Mathlib/RingTheory/Ideal/MinimalPrime/Noetherian.lean` |
| `src/Lib/Projective/Smooth/System.lean` | `FunctionField.map_jacobianMinor` | `Algebra.SubmersivePresentation.map_jacobianOfHasCoeffs` | `Mathlib/RingTheory/Extension/Presentation/Core.lean` |
| `src/Lib/Ramification/Log/Derivation.lean` | `MulAction.index_stabilizer_dvd_factorial` | `Subgroup.normal_of_index_eq_minFac_card` | `Mathlib/GroupTheory/IndexNormal.lean` |
| `src/Lib/Representation/Character.lean` | `Module.End.exists_toMatrix_eq_diagonal` | `LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero_aux` | `Mathlib/Algebra/Lie/CartanCriterion.lean` |
| `src/Lib/Representation/Character.lean` | `Representation.expect_character` | `Representation.card_inv_mul_sum_char_eq_finrank` | `Mathlib/RepresentationTheory/Character.lean` |
| `src/Lib/Representation/Character.lean` | `Representation.expect_trace_mul` | `Representation.card_inv_mul_sum_char_eq_finrank` | `Mathlib/RepresentationTheory/Character.lean` |
| `src/Lib/Scheme/AffineChart.lean` | `AlgebraicGeometry.IsIntegral.of_isSchemeTheoreticallyDominant` | the unnamed instance at line 352 | `Mathlib/AlgebraicGeometry/Normalization.lean` |
| `src/Lib/Scheme/AffineChart.lean` | `AlgebraicGeometry.exists_eq_specMap_comp` | `AlgebraicGeometry.pointsPi_surjective` | `Mathlib/AlgebraicGeometry/PointsPi.lean` |
| `src/Lib/Scheme/AffineChart.lean` | `Curve.AffineChart.formallySmooth_stalkMap_iff` | `AlgebraicGeometry.formallySmooth_stalkMap_iff` | `Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean` |
| `src/Lib/Scheme/Model.lean` | `AlgebraicGeometry.IsModel.IsAffineChart.range_fromSpec` | `AlgebraicGeometry.IsAffineOpen.range_fromSpec` | `Mathlib/AlgebraicGeometry/AffineScheme.lean` |
| `src/Lib/Scheme/ProjectiveClosure.lean` | `AlgebraicGeometry.awayEval_comp_awayMap` | `AlgebraicGeometry.Proj.homOfLE_toBasicOpenOfGlobalSections_ι` | `Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean` |
| `src/Lib/Scheme/ProjectiveClosure.lean` | `AlgebraicGeometry.isModel_toImage` | `AlgebraicGeometry.Scheme.Hom.ker_toNormalization` | `Mathlib/AlgebraicGeometry/Normalization.lean` |
| `src/Lib/Scheme/Value.lean` | `AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_specMap_constSection` | `AlgebraicGeometry.Spec.fromSpecStalk_eq` | `Mathlib/AlgebraicGeometry/Stalk.lean` |
| `src/Lib/Scheme/Value.lean` | `AlgebraicGeometry.Scheme.Hom.fromSpecStalk_comp` | `AlgebraicGeometry.Spec.fromSpecStalk_eq` | `Mathlib/AlgebraicGeometry/Stalk.lean` |
| `src/Lib/Scheme/Value.lean` | `AlgebraicGeometry.ext_of_isSchemeTheoreticallyDominant` | `AlgebraicGeometry.ext_of_isDominant_of_isSeparated` | `Mathlib/AlgebraicGeometry/Morphisms/Separated.lean` |
| `src/Lib/Scheme/Value.lean` | `AlgebraicGeometry.specMap_sectionValueHom_comp_fromSpec` | `AlgebraicGeometry.Scheme.Spec_stalkClosedPointTo_fromSpecStalk` | `Mathlib/AlgebraicGeometry/Stalk.lean` |
| `src/Lib/Theta/Basic.lean` | `Complex.imReBasis` | `Complex.basisOneI` | `Mathlib/LinearAlgebra/Complex/Module.lean` |
| `src/Lib/Theta/Basic.lean` | `Matrix.bilinForm_swap` | `Matrix.IsSymm.dotProduct_mulVec_comm` | `Mathlib/LinearAlgebra/Matrix/Symmetric.lean` |
| `src/Lib/Theta/LineBundle/Section.lean` | `Complex.differentiable_setIntegral` | `continuous_parametric_integral_of_continuous` | `Mathlib/MeasureTheory/Integral/Bochner/Set.lean` |
| `src/Lib/Topology/CompactMinimal.lean` | `IsCompact.exists_le_minimal` | `Set.IsPWO.exists_le_minimal` | `Mathlib/Order/WellFoundedSet.lean` |
| `src/Lib/Topology/ProperCovering.lean` | `IsCoveringMapOn.exists_continuousOn_lift` | `Complex.exists_continuousOn_eqOn_exp_comp` | `Mathlib/Analysis/Complex/BranchLogRoot.lean` |
| `src/Lib/Valuation/AbsoluteValue/Basic.lean` | `IsNonarchimedean.abs_add_le` | `Valuation.map_add_le` | `Mathlib/RingTheory/Valuation/Basic.lean` |
| `src/Lib/Valuation/AbsoluteValue/Basic.lean` | `IsNonarchimedean.abs_sub_le` | `Valuation.map_sub_le` | `Mathlib/RingTheory/Valuation/Basic.lean` |
| `src/Lib/Valuation/AbsoluteValue/Basic.lean` | `IsNonarchimedean.abs_sub_lt` | `Valuation.map_sub_lt` | `Mathlib/RingTheory/Valuation/Basic.lean` |
| `src/Lib/Valuation/AbsoluteValue/Basic.lean` | `IsNonarchimedean.abs_sum_le_of_forall_le` | `IsUltrametricDist.norm_prod_le_of_forall_le_of_nonneg` | `Mathlib/Analysis/Normed/Group/Ultra.lean` |
| `src/Lib/Valuation/AbsoluteValue/Basic.lean` | `Valuation.toAbsoluteValue` | `Valuation.absoluteValue` | `Mathlib/Topology/Algebra/Valued/NormedValued.lean` |
| `src/Lib/Valuation/Ball.lean` | `Valuation.ball` | `Valuation.leSubmodule` | `Mathlib/RingTheory/Valuation/Integers.lean` |
| `src/Lib/Valuation/Derivation/LogDual.lean` | `FunctionField.span_range_D_localAt` | `KaehlerDifferential.span_range_map_derivation_of_isLocalization` | `Mathlib/RingTheory/Etale/Kaehler.lean` |
| `src/Lib/Valuation/Discrete/Basic.lean` | `Valuation.ord_div` | `AlgebraicGeometry.Scheme.ord_div` | `Mathlib/AlgebraicGeometry/OrderOfVanishing/Basic.lean` |
| `src/Lib/Valuation/Discrete/Basic.lean` | `Valuation.ord_prod` | `AlgebraicGeometry.Scheme.ord_prod` | `Mathlib/AlgebraicGeometry/OrderOfVanishing/Basic.lean` |
| `src/Lib/Valuation/Discrete/Order.lean` | `Valuation.eventually_pow_mul_le_one` | `Valued.tendsto_zero_pow_of_v_lt_one` | `Mathlib/Topology/Algebra/Valued/WithZeroMulInt.lean` |
| `src/Lib/Valuation/Extension/Basic.lean` | `ValuationSubring.exists_isRoot_map_eq` | `Polynomial.Splits.mem_range_of_isRoot` | `Mathlib/Algebra/Polynomial/Splits.lean` |
| `src/Lib/Valuation/Gauss/Norm.lean` | `Valuation.supTerms_mul` | `Polynomial.mul_gaussNorm_le_gaussNorm_mul` | `Mathlib/RingTheory/Polynomial/GaussNorm.lean` |
| `src/Lib/Valuation/Inertia/Basic.lean` | `ValuationSubring.IsFrobenius.mem_stabilizer` | `IsArithFrobAt.mem_stabilizer` | `Mathlib/RingTheory/Frobenius.lean` |
| `src/Lib/Valuation/Inertia/Basic.lean` | `ValuationSubring.inertia_le_stabilizer` | `Ideal.inertia_le_stabilizer` | `Mathlib/RingTheory/Ideal/Pointwise.lean` |
| `src/Lib/Valuation/Inertia/Basic.lean` | `ValuationSubring.inertia` | `AddSubgroup.inertia` | `Mathlib/Algebra/Group/Subgroup/Basic.lean` |
| `src/Lib/Valuation/IntegralClosure/Basic.lean` | `isIntegral_iff_forall_mem_valuationSubring` | `Subring.eq_iInf_of_isIntegrallyClosedIn`, `iInf_valuationSubring_superset` | `Mathlib/RingTheory/Valuation/LocalSubring.lean` |
| `src/Lib/Valuation/IntegralClosure/HeightOne.lean` | `FunctionField.exists_coe_localAt_eq_and_notMem` | `maximalIdeal_isPrincipal_of_isDedekindDomain` | `Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean` |
| `src/Lib/Valuation/Polynomial/Basic.lean` | `Valuation.map_aeval_le_mul_pow` | `AbsoluteValue.eval_mvPolynomial_le`, `IsNonarchimedean.eval_mvPolynomial_le` | `Mathlib/NumberTheory/Height/MvPolynomial.lean` |
| `src/Lib/Valuation/Polynomial/Basic.lean` | `Valuation.map_leadingCoeff_mul_root_le` | `Valuation.Integers.isIntegral_iff_v_le_one` | `Mathlib/RingTheory/Valuation/Integral.lean` |
| `src/Lib/ValuedLattice/RealFiltration/Basic.lean` | `Antitone.tendsto_nhdsLT_iInf` | `Antitone.tendsto_nhdsLT` | `Mathlib/Topology/Order/Monotone.lean` |
| `src/Lib/WittJet/Weight.lean` | `MvPolynomial.IsWeightedHomogeneous.eval₂_mem` | `MvPolynomial.eval₂_mem` | `Mathlib/Algebra/MvPolynomial/Eval.lean` |
| `src/Lib/WittJet/Weight.lean` | `SetLike.reesRing` | `reesAlgebra` | `Mathlib/RingTheory/ReesAlgebra.lean` |
| `src/Lib/WittVector/UniversalProperty.lean` | `WittVector.exists_ringHom_teichmuller` | `WittVector.ghostComponentModPPow` | `Mathlib/RingTheory/Perfectoid/FontaineTheta.lean` |
| `src/New/Corollaries/IntegerValues/Rigid.lean` | `BinaryValues.normLEOn` | `Valuation.leSubmodule` | `Mathlib/RingTheory/Valuation/Integers.lean` |
| `src/New/Corollaries/IntegerValues/TermCancellation.lean` | `Valuation.map_eq_pow_natDegree` | `Polynomial.valuation_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X` | `Mathlib/FieldTheory/RatFunc/AsPolynomial.lean` |
| `src/New/Curves/SharpMordell/MilnorWood/AlgebraicTower.lean` | `FunctionField.AlgebraicMonodromyTower.nonempty_of_roots` | `IntermediateField.splits_of_mem_adjoin` | `Mathlib/FieldTheory/Normal/Basic.lean` |
| `src/New/Foundations/RankModule/Operations.lean` | `ValuedModule.Sub.mem_finset_inf` | `Finset.mem_inf` | `Mathlib/Data/Fintype/Lattice.lean` |
| `src/New/ModP/Family/Order.lean` | `ModP.CenteredFamily.isClosed_leAlong` | `isClosed_le` | `Mathlib/Topology/Order/OrderClosed.lean` |
| `src/New/ModP/SpectralMeasure/Orbit/Scalars.lean` | `ModP.SpectralMeasure.IsTeichmullerAction.smul_mem` | `WittVector.eq_of_apply_teichmuller_eq` | `Mathlib/RingTheory/WittVector/TeichmullerSeries.lean` |
| `src/New/Model/Gaussian/Model/Steps.lean` | `Gaussian.ConvexLogVolume.antitone_layers` | `StarConvex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone` | `Mathlib/Topology/Algebra/AsymptoticCone.lean` |
| `src/New/Period/Denominator/SmallEnvelope/SmallHull.lean` | `Nat.pow_le_choose_of_mul_le` | `Nat.pow_le_choose` | `Mathlib/Data/Nat/Choose/Bounds.lean` |
| `src/New/Period/ToralLift/SmallTorus.lean` | `ChevalleyLattice.exists_one_le_abs_discriminant_of_mem_torus` | `LinearMap.exists_isNilRegular_of_finrank_le_card` | `Mathlib/Algebra/Module/LinearMap/Polynomial.lean` |
| `src/New/Period/Translates/AuxiliaryForms/ChartRing.lean` | `HermitianDatum.IsChartOfLevel.ring` | `reesAlgebra` | `Mathlib/RingTheory/ReesAlgebra.lean` |
| `src/New/Period/Translates/FarFromCommuting/Minors.lean` | `LieLattice.IsSemisimpleSubalgebra.exists_nilpotent_generators` | `isIntegral_of_smul_mem_submodule` | `Mathlib/RingTheory/IntegralClosure/Algebra/Basic.lean` |
| `src/New/Seed/Tensor/Functional.lean` | `Tensor.Functional.gromovProduct` | `Metric.gromovProduct` | `Mathlib/Topology/MetricSpace/GromovProduct.lean` |
| `src/New/Shimura/GaloisOrbit/Families/NearlySuperharmonic.lean` | `UniversalCover.exists_abs_sub_translate_lt` | `ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO` | `Mathlib/NumberTheory/ModularForms/Bounds.lean` |
| `src/New/Shimura/SmallForms/Deformation/Family.lean` | `FreeGroup.induction_on_left` | `CoxeterSystem.simple_induction_left` | `Mathlib/GroupTheory/Coxeter/Basic.lean` |
| `src/New/Zeta/HeightUpperBound/MainTerm.lean` | `HeightUpperBound.HeightBoundParameters.HeightLEMainTerm.sum` | `Asymptotics.IsBigOWith.sum` | `Mathlib/Analysis/Asymptotics/Arith.lean` |
| `src/Theorems/Bridge/CyclotomicZeta.lean` | `Theorems.Bridge.eqOn_of_eq_of_one_lt_re` | `DirichletCharacter.LFunction_changeLevel_aux`, `riemannZeta_conj`, `ZMod.LFunction_stdAddChar_eq_expZeta` | `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean`, `Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean`, `Mathlib/NumberTheory/LSeries/ZMod.lean` |
| `src/Theorems/Bridge/Subspace.lean` | `Theorems.Bridge.exists_numberField_forall_mem_range` | `Normal.exists_isSplittingField` | `Mathlib/FieldTheory/Normal/Basic.lean` |
| `src/Theorems/Bridge/Subspace.lean` | `Theorems.Bridge.mulHeight_intCast_le` | `Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one` | `Mathlib/NumberTheory/Height/NumberField.lean` |

## Copyright and author lines of these Mathlib files

| Mathlib file | copyright | authors |
|---|---|---|
| `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl |
| `Mathlib/Algebra/Category/Ring/Constructions.lean` | Copyright (c) 2021 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/Algebra/Group/Center.lean` | Copyright (c) 2021 Eric Wieser. All rights reserved. | Authors: Eric Wieser, Jireh Loreaux |
| `Mathlib/Algebra/Group/Subgroup/Basic.lean` | Copyright (c) 2020 Kexing Ying. All rights reserved. | Authors: Kexing Ying |
| `Mathlib/Algebra/Group/Subgroup/Pointwise.lean` | Copyright (c) 2021 Eric Wieser. All rights reserved. | Authors: Eric Wieser |
| `Mathlib/Algebra/Lie/AdjointAction/JordanChevalley.lean` | Copyright (c) 2026 Janos Wolosz. All rights reserved. | Authors: Janos Wolosz |
| `Mathlib/Algebra/Lie/Basis/Base.lean` | Copyright (c) 2026 Oliver Nash. All rights reserved. | Authors: Oliver Nash |
| `Mathlib/Algebra/Lie/Basis/Prod.lean` | Copyright (c) 2026 Oliver Nash. All rights reserved. | Authors: Oliver Nash |
| `Mathlib/Algebra/Lie/CartanCriterion.lean` | Copyright (c) 2026 Janos Wolosz. All rights reserved. | Authors: Janos Wolosz |
| `Mathlib/Algebra/Lie/Derivation/Basic.lean` | Copyright (c) 2024 Frédéric Marbach. All rights reserved. | Authors: Frédéric Marbach |
| `Mathlib/Algebra/Lie/IdealOperations.lean` | Copyright (c) 2021 Oliver Nash. All rights reserved. | Authors: Oliver Nash |
| `Mathlib/Algebra/Lie/OfAssociative.lean` | Copyright (c) 2021 Oliver Nash. All rights reserved. | Authors: Oliver Nash |
| `Mathlib/Algebra/Lie/TraceForm.lean` | Copyright (c) 2023 Oliver Nash. All rights reserved. | Authors: Oliver Nash |
| `Mathlib/Algebra/Lie/Weights/RootSystem.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/Algebra/Module/LinearMap/Polynomial.lean` | Copyright (c) 2024 Johan Commelin. All rights reserved. | Authors: Johan Commelin |
| `Mathlib/Algebra/Module/PID.lean` | Copyright (c) 2022 Pierre-Alexandre Bazin. All rights reserved. | Authors: Pierre-Alexandre Bazin |
| `Mathlib/Algebra/Module/Submodule/Union.lean` | Copyright (c) 2025 Oliver Nash. All rights reserved. | Authors: Oliver Nash |
| `Mathlib/Algebra/MvPolynomial/Equiv.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Johan Commelin, Mario Carneiro, Elias Judin |
| `Mathlib/Algebra/MvPolynomial/Eval.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Johan Commelin, Mario Carneiro |
| `Mathlib/Algebra/MvPolynomial/PDeriv.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Shing Tak Lam, Yury Kudryashov |
| `Mathlib/Algebra/Polynomial/AlgebraMap.lean` | Copyright (c) 2018 Chris Hughes. All rights reserved. | Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker |
| `Mathlib/Algebra/Polynomial/HasseDeriv.lean` | Copyright (c) 2021 Johan Commelin. All rights reserved. | Authors: Johan Commelin |
| `Mathlib/Algebra/Polynomial/Homogenize.lean` | Copyright (c) 2025 Concordance Inc. dba Harmonic. All rights reserved. | Authors: Yury Kudryashov |
| `Mathlib/Algebra/Polynomial/Lifts.lean` | Copyright (c) 2020 Riccardo Brasca. All rights reserved. | Authors: Riccardo Brasca |
| `Mathlib/Algebra/Polynomial/Roots.lean` | Copyright (c) 2018 Chris Hughes. All rights reserved. | Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker, Johan Commelin |
| `Mathlib/Algebra/Polynomial/Splits.lean` | Copyright (c) 2018 Chris Hughes. All rights reserved. | Authors: Thomas Browning, Chris Hughes |
| `Mathlib/Algebra/Polynomial/Taylor.lean` | Copyright (c) 2021 Johan Commelin. All rights reserved. | Authors: Johan Commelin |
| `Mathlib/AlgebraicGeometry/AffineScheme.lean` | Copyright (c) 2022 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/AlgebraicGeometry/AlgClosed/Basic.lean` | Copyright (c) 2026 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/AlgebraicGeometry/Morphisms/Flat.lean` | Copyright (c) 2024 Christian Merten. All rights reserved. | Authors: Christian Merten, Andrew Yang |
| `Mathlib/AlgebraicGeometry/Morphisms/Separated.lean` | Copyright (c) 2024 Christian Merten. All rights reserved. | Authors: Christian Merten, Andrew Yang |
| `Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean` | Copyright (c) 2024 Christian Merten. All rights reserved. | Authors: Christian Merten |
| `Mathlib/AlgebraicGeometry/Normalization.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/AlgebraicGeometry/OrderOfVanishing/Basic.lean` | Copyright (c) 2025 Raphael Douglas Giles. All rights reserved. | Authors: Raphael Douglas Giles |
| `Mathlib/AlgebraicGeometry/PointsPi.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/AlgebraicGeometry/Properties.lean` | Copyright (c) 2021 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean` | Copyright (c) 2026 Joël Riou. All rights reserved. | Authors: Christian Merten, Joël Riou |
| `Mathlib/AlgebraicGeometry/Stalk.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang, Fangming Li |
| `Mathlib/Analysis/Asymptotics/Arith.lean` | Copyright (c) 2019 Jeremy Avigad. All rights reserved. | Authors: Jeremy Avigad, Yury Kudryashov |
| `Mathlib/Analysis/Calculus/Deriv/Polynomial.lean` | Copyright (c) 2019 Sébastien Gouëzel. All rights reserved. | Authors: Sébastien Gouëzel, Eric Wieser |
| `Mathlib/Analysis/Calculus/InverseFunctionTheorem/Analytic.lean` | Copyright (c) 2025 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/Analysis/Calculus/LogDeriv.lean` | Copyright (c) 2024 Chris Birkbeck. All rights reserved. | Authors: Chris Birkbeck |
| `Mathlib/Analysis/Calculus/Rademacher.lean` | Copyright (c) 2023 Sébastien Gouëzel. All rights reserved. | Authors: Sébastien Gouëzel |
| `Mathlib/Analysis/Complex/AbsMax.lean` | Copyright (c) 2022 Yury Kudryashov. All rights reserved. | Authors: Yury Kudryashov |
| `Mathlib/Analysis/Complex/BranchLogRoot.lean` | Copyright (c) 2026 Yury Kudryashov. All rights reserved. | Authors: Yury Kudryashov |
| `Mathlib/Analysis/Complex/CanonicalDecomposition.lean` | Copyright (c) 2026 Stefan Kebekus. All rights reserved. | Authors: Stefan Kebekus |
| `Mathlib/Analysis/Complex/CauchyIntegral.lean` | Copyright (c) 2021 Yury Kudryashov. All rights reserved. | Authors: Yury Kudryashov |
| `Mathlib/Analysis/Complex/Harmonic/Analytic.lean` | Copyright (c) 2025 Stefan Kebekus. All rights reserved. | Authors: Stefan Kebekus |
| `Mathlib/Analysis/Complex/LocallyUniformLimit.lean` | Copyright (c) 2022 Vincent Beffara. All rights reserved. | Authors: Vincent Beffara |
| `Mathlib/Analysis/Complex/Periodic.lean` | Copyright (c) 2024 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/Analysis/Complex/UpperHalfPlane/FixedPoints.lean` | Copyright (c) 2026 Yury G. Kudryashov. All rights reserved. | Authors: Yury G. Kudryashov |
| `Mathlib/Analysis/Complex/UpperHalfPlane/Manifold.lean` | Copyright (c) 2022 Chris Birkbeck. All rights reserved. | Authors: Chris Birkbeck, David Loeffler |
| `Mathlib/Analysis/Complex/UpperHalfPlane/Measure.lean` | Copyright (c) 2026 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/Analysis/Convex/Caratheodory.lean` | Copyright (c) 2020 Kim Morrison. All rights reserved. | Authors: Johan Commelin, Kim Morrison |
| `Mathlib/Analysis/Fourier/AddCircle.lean` | Copyright (c) 2021 Heather Macbeth. All rights reserved. | Authors: Heather Macbeth, David Loeffler |
| `Mathlib/Analysis/InnerProductSpace/Basic.lean` | Copyright (c) 2019 Zhouhang Zhou. All rights reserved. | Authors: Zhouhang Zhou, Sébastien Gouëzel, Frédéric Dupuis |
| `Mathlib/Analysis/InnerProductSpace/Continuous.lean` | Copyright (c) 2019 Zhouhang Zhou. All rights reserved. | Authors: Zhouhang Zhou, Sébastien Gouëzel, Frédéric Dupuis |
| `Mathlib/Analysis/InnerProductSpace/Defs.lean` | Copyright (c) 2019 Zhouhang Zhou. All rights reserved. | Authors: Zhouhang Zhou, Sébastien Gouëzel, Frédéric Dupuis |
| `Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean` | Copyright (c) 2025 Stefan Kebekus. All rights reserved. | Authors: Stefan Kebekus |
| `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean` | Copyright (c) 2019 Zhouhang Zhou. All rights reserved. | Authors: Zhouhang Zhou, Frédéric Dupuis, Heather Macbeth |
| `Mathlib/Analysis/MellinTransform.lean` | Copyright (c) 2023 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/Analysis/Meromorphic/FactorizedRational.lean` | Copyright (c) 2025 Stefan Kebekus. All rights reserved. | Authors: Stefan Kebekus |
| `Mathlib/Analysis/Meromorphic/Order.lean` | Copyright (c) 2024 David Loeffler. All rights reserved. | Authors: David Loeffler, Stefan Kebekus |
| `Mathlib/Analysis/Normed/Algebra/Exponential.lean` | Copyright (c) 2021 Anatole Dedecker. All rights reserved. | Authors: Anatole Dedecker, Eric Wieser, Yuyang Zhao |
| `Mathlib/Analysis/Normed/Field/Approximation.lean` | Copyright (c) 2026 Jiedong Jiang. All rights reserved. | Authors: Jiedong Jiang |
| `Mathlib/Analysis/Normed/Group/FunctionSeries.lean` | Copyright (c) 2022 Sébastien Gouëzel. All rights reserved. | Authors: Sébastien Gouëzel |
| `Mathlib/Analysis/Normed/Group/Ultra.lean` | Copyright (c) 2024 Yakov Pechersky. All rights reserved. | Authors: Yakov Pechersky, David Loeffler |
| `Mathlib/Analysis/Normed/MulAction.lean` | Copyright (c) 2023 Eric Wieser. All rights reserved. | Authors: Eric Wieser |
| `Mathlib/Analysis/Normed/Ring/WithAbs.lean` | Copyright (c) 2024 Salvatore Mercuri. All rights reserved. | Authors: Salvatore Mercuri |
| `Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/Analysis/SpecialFunctions/Exponential.lean` | Copyright (c) 2021 Anatole Dedecker. All rights reserved. | Authors: Anatole Dedecker, Eric Wieser |
| `Mathlib/Computability/Partrec.lean` | Copyright (c) 2018 Mario Carneiro. All rights reserved. | Authors: Mario Carneiro |
| `Mathlib/Computability/Primrec/List.lean` | Copyright (c) 2018 Mario Carneiro. All rights reserved. | Authors: Mario Carneiro |
| `Mathlib/Data/DFinsupp/Defs.lean` | Copyright (c) 2018 Kenny Lau. All rights reserved. | Authors: Johannes Hölzl, Kenny Lau |
| `Mathlib/Data/Fintype/Lattice.lean` | Copyright (c) 2017 Mario Carneiro. All rights reserved. | Authors: Mario Carneiro |
| `Mathlib/Data/Nat/Choose/Bounds.lean` | Copyright (c) 2021 Yaël Dillies. All rights reserved. | Authors: Yaël Dillies, Eric Rodriguez |
| `Mathlib/FieldTheory/AbelRuffini.lean` | Copyright (c) 2020 Thomas Browning and Patrick Lutz. All rights reserved. | Authors: Thomas Browning, Patrick Lutz |
| `Mathlib/FieldTheory/CardinalEmb.lean` | Copyright (c) 2024 Junyan Xu. All rights reserved. | Authors: Junyan Xu |
| `Mathlib/FieldTheory/Differential/Basic.lean` | Copyright (c) 2024 Daniel Weber. All rights reserved. | Authors: Daniel Weber |
| `Mathlib/FieldTheory/Galois/Basic.lean` | Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved. | Authors: Thomas Browning, Patrick Lutz, Yongle Hu, Jingting Wang |
| `Mathlib/FieldTheory/Galois/Infinite.lean` | Copyright (c) 2024 Nailin Guan. All rights reserved. | Authors: Nailin Guan |
| `Mathlib/FieldTheory/Galois/IsGaloisGroup.lean` | Copyright (c) 2025 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/FieldTheory/IntermediateField/Adjoin/Algebra.lean` | Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved. | Authors: Thomas Browning, Patrick Lutz |
| `Mathlib/FieldTheory/IsAlgClosed/Classification.lean` | Copyright (c) 2022 Chris Hughes. All rights reserved. | Authors: Chris Hughes |
| `Mathlib/FieldTheory/KummerExtension.lean` | Copyright (c) 2023 Andrew Yang, Patrick Lutz. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/FieldTheory/LinearDisjoint.lean` | Copyright (c) 2024 Jz Pan. All rights reserved. | Authors: Jz Pan |
| `Mathlib/FieldTheory/Normal/Basic.lean` | Copyright (c) 2020 Kenny Lau. All rights reserved. | Authors: Kenny Lau, Thomas Browning, Patrick Lutz |
| `Mathlib/FieldTheory/Normal/Closure.lean` | Copyright (c) 2023 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/FieldTheory/PurelyInseparable/Basic.lean` | Copyright (c) 2024 Jz Pan. All rights reserved. | Authors: Jz Pan |
| `Mathlib/FieldTheory/PurelyInseparable/Tower.lean` | Copyright (c) 2024 Jz Pan. All rights reserved. | Authors: Jz Pan |
| `Mathlib/FieldTheory/RatFunc/AsPolynomial.lean` | Copyright (c) 2021 Anne Baanen. All rights reserved. | Authors: Anne Baanen, María Inés de Frutos-Fernández, Filippo A. E. Nuccio |
| `Mathlib/FieldTheory/SeparableDegree.lean` | Copyright (c) 2023 Jz Pan. All rights reserved. | Authors: Jz Pan |
| `Mathlib/FieldTheory/SeparablyGenerated.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang, Christian Merten, Junyan Xu |
| `Mathlib/Geometry/Manifold/BumpFunction.lean` | Copyright (c) 2021 Yury Kudryashov. All rights reserved. | Authors: Yury Kudryashov |
| `Mathlib/Geometry/Manifold/ChartedSpace.lean` | Copyright (c) 2019 Sébastien Gouëzel. All rights reserved. | Authors: Sébastien Gouëzel |
| `Mathlib/Geometry/Manifold/Complex.lean` | Copyright (c) 2022 Heather Macbeth. All rights reserved. | Authors: Heather Macbeth |
| `Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean` | Copyright (c) 2023 Winston Yin. All rights reserved. | Authors: Winston Yin |
| `Mathlib/GroupTheory/Coxeter/Basic.lean` | Copyright (c) 2024 Newell Jensen. All rights reserved. | Authors: Newell Jensen, Mitchell Lee, Óscar Álvarez |
| `Mathlib/GroupTheory/Index.lean` | Copyright (c) 2021 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/GroupTheory/IndexNSmul.lean` | Copyright (c) 2026 Michael Stoll. All rights reserved. | Authors: Michael Stoll |
| `Mathlib/GroupTheory/IndexNormal.lean` | Copyright (c) 2025 Antoine Chambert-Loir. All rights reserved. | Authors: Antoine Chambert-Loir |
| `Mathlib/LinearAlgebra/Alternating/Basic.lean` | Copyright (c) 2020 Zhangir Azerbayev. All rights reserved. | Authors: Eric Wieser, Zhangir Azerbayev |
| `Mathlib/LinearAlgebra/Basis/Fin.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Mario Carneiro, Alexander Bentkamp, Kevin H. Wilson |
| `Mathlib/LinearAlgebra/Complex/Module.lean` | Copyright (c) 2020 Alexander Bentkamp, Sébastien Gouëzel. All rights reserved. | Authors: Alexander Bentkamp, Sébastien Gouëzel, Eric Wieser |
| `Mathlib/LinearAlgebra/Contraction.lean` | Copyright (c) 2020 Oliver Nash. All rights reserved. | Authors: Oliver Nash, Antoine Labelle |
| `Mathlib/LinearAlgebra/Determinant.lean` | Copyright (c) 2019 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen |
| `Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean` | Copyright (c) 2021 Kim Morrison. All rights reserved. | Authors: Kim Morrison |
| `Mathlib/LinearAlgebra/Eigenspace/Zero.lean` | Copyright (c) 2024 Johan Commelin. All rights reserved. | Authors: Johan Commelin |
| `Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean` | Copyright (c) 2019 Chris Hughes. All rights reserved. | Authors: Chris Hughes |
| `Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean` | Copyright (c) 2019 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl |
| `Mathlib/LinearAlgebra/Matrix/AbsoluteValue.lean` | Copyright (c) 2021 Anne Baanen. All rights reserved. | Authors: Anne Baanen |
| `Mathlib/LinearAlgebra/Matrix/Cartan/Basic.lean` | Copyright (c) 2021 Oliver Nash. All rights reserved. | Authors: Oliver Nash, Jonathan Reich |
| `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean` | Copyright (c) 2018 Kenny Lau. All rights reserved. | Authors: Kenny Lau, Chris Hughes, Anne Baanen |
| `Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean` | Copyright (c) 2025 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/LinearAlgebra/Matrix/Module.lean` | Copyright (c) 2025 Yunzhou Xie. All rights reserved. | Authors: Yunzhou Xie |
| `Mathlib/LinearAlgebra/Matrix/Rank.lean` | Copyright (c) 2021 Johan Commelin. All rights reserved. | Authors: Johan Commelin, Eric Wieser |
| `Mathlib/LinearAlgebra/Matrix/SesquilinearForm.lean` | Copyright (c) 2020 Anne Baanen. All rights reserved. | Authors: Anne Baanen, Kexing Ying, Moritz Doll |
| `Mathlib/LinearAlgebra/Matrix/Symmetric.lean` | Copyright (c) 2021 Lu-Ming Zhang. All rights reserved. | Authors: Lu-Ming Zhang |
| `Mathlib/LinearAlgebra/Matrix/ToLin.lean` | Copyright (c) 2019 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen |
| `Mathlib/LinearAlgebra/PiTensorProduct/Generators.lean` | Copyright (c) 2026 Joël Riou. All rights reserved. | Authors: Joël Riou |
| `Mathlib/LinearAlgebra/RootSystem/WeylGroup.lean` | Copyright (c) 2024 Scott Carnahan. All rights reserved. | Authors: Scott Carnahan |
| `Mathlib/LinearAlgebra/TensorProduct/Tower.lean` | Copyright (c) 2020 Kim Morrison. All rights reserved. | Authors: Kim Morrison, Johan Commelin, Eric Wieser |
| `Mathlib/MeasureTheory/Function/Jacobian.lean` | Copyright (c) 2022 Sébastien Gouëzel. All rights reserved. | Authors: Sébastien Gouëzel |
| `Mathlib/MeasureTheory/Integral/Bochner/Set.lean` | Copyright (c) 2020 Zhouhang Zhou. All rights reserved. | Authors: Zhouhang Zhou, Yury Kudryashov |
| `Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean` | Copyright (c) 2025 Yury Kudryashov. All rights reserved. | Authors: Yury Kudryashov |
| `Mathlib/MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean` | Copyright (c) 2025 Yizheng Zhu. All rights reserved. | Authors: Yizheng Zhu |
| `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean` | Copyright (c) 2020 Yury Kudryashov. All rights reserved. | Authors: Yury Kudryashov, Patrick Massot, Sébastien Gouëzel |
| `Mathlib/MeasureTheory/Integral/Pi.lean` | Copyright (c) 2023 Xavier Roblot. All rights reserved. | Authors: Xavier Roblot |
| `Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean` | Copyright (c) 2022 Bhavik Mehta. All rights reserved. | Authors: Bhavik Mehta |
| `Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean` | Copyright (c) 2023 Hanneke Wiersema. All rights reserved. | Authors: Kevin Buzzard, Hanneke Wiersema, Andrew Yang |
| `Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean` | Copyright (c) 2023 Michael Stoll. All rights reserved. | Authors: Michael Stoll |
| `Mathlib/NumberTheory/FermatPsp.lean` | Copyright (c) 2022 Niels Voss. All rights reserved. | Authors: Niels Voss |
| `Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean` | Copyright (c) 2024 David Loeffler. All rights reserved. | Authors: David Loeffler, Terence Tao |
| `Mathlib/NumberTheory/Height/MvPolynomial.lean` | Copyright (c) 2026 Michael Stoll. All rights reserved. | Authors: Michael Stoll |
| `Mathlib/NumberTheory/Height/NumberField.lean` | Copyright (c) 2025 Michael Stoll. All rights reserved. | Authors: Michael Stoll, Ralf Stephan |
| `Mathlib/NumberTheory/LSeries/Deriv.lean` | Copyright (c) 2024 Michael Stoll. All rights reserved. | Authors: Michael Stoll |
| `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean` | Copyright (c) 2024 David Loeffler. All rights reserved. | Authors: David Loeffler, Michael Stoll |
| `Mathlib/NumberTheory/LSeries/Nonvanishing.lean` | Copyright (c) 2024 Michael Stoll. All rights reserved. | Authors: Michael Stoll, David Loeffler, Terence Tao |
| `Mathlib/NumberTheory/LSeries/RiemannZeta.lean` | Copyright (c) 2023 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/NumberTheory/LSeries/ZMod.lean` | Copyright (c) 2024 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/NumberTheory/Modular.lean` | Copyright (c) 2021 Alex Kontorovich and Heather Macbeth and Marc Masdeu. All rights reserved. | Authors: Alex Kontorovich, Heather Macbeth, Marc Masdeu |
| `Mathlib/NumberTheory/ModularForms/Bounds.lean` | Copyright (c) 2025 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/NumberTheory/ModularForms/CongruenceSubgroups.lean` | Copyright (c) 2022 Chris Birkbeck. All rights reserved. | Authors: Chris Birkbeck |
| `Mathlib/NumberTheory/ModularForms/Derivative.lean` | Copyright (c) 2026 Seewoo Lee. All rights reserved. | Authors: Seewoo Lee |
| `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` | Copyright (c) 2026 Chris Birkbeck. All rights reserved. | Authors: Chris Birkbeck |
| `Mathlib/NumberTheory/ModularForms/QExpansion.lean` | Copyright (c) 2024 David Loeffler. All rights reserved. | Authors: David Loeffler |
| `Mathlib/NumberTheory/ModularForms/SlashActions.lean` | Copyright (c) 2022 Chris Birkbeck. All rights reserved. | Authors: Chris Birkbeck |
| `Mathlib/NumberTheory/NumberField/Basic.lean` | Copyright (c) 2021 Ashvni Narayanan. All rights reserved. | Authors: Ashvni Narayanan, Anne Baanen |
| `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean` | Copyright (c) 2022 Xavier Roblot. All rights reserved. | Authors: Xavier Roblot |
| `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ConvexBody.lean` | Copyright (c) 2022 Xavier Roblot. All rights reserved. | Authors: Xavier Roblot |
| `Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean` | Copyright (c) 2022 Riccardo Brasca. All rights reserved. | Authors: Riccardo Brasca |
| `Mathlib/NumberTheory/NumberField/House.lean` | Copyright (c) 2024 Michail Karatarakis. All rights reserved. | Authors: Michail Karatarakis |
| `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean` | Copyright (c) 2022 Xavier Roblot. All rights reserved. | Authors: Xavier Roblot |
| `Mathlib/NumberTheory/NumberField/InfinitePlace/Embeddings.lean` | Copyright (c) 2022 Xavier Roblot. All rights reserved. | Authors: Alex J. Best, Xavier Roblot |
| `Mathlib/NumberTheory/NumberField/InfinitePlace/TotallyRealComplex.lean` | Copyright (c) 2022 Xavier Roblot. All rights reserved. | Authors: Kevin Buzzard, Xavier Roblot |
| `Mathlib/NumberTheory/Padics/HeightOneSpectrum.lean` | Copyright (c) 2025 Salvatore Mercuri. All rights reserved. | Authors: Salvatore Mercuri |
| `Mathlib/NumberTheory/RamificationInertia/Basic.lean` | Copyright (c) 2022 Anne Baanen. All rights reserved. | Authors: Anne Baanen |
| `Mathlib/NumberTheory/RamificationInertia/Galois.lean` | Copyright (c) 2024 Yongle Hu. All rights reserved. | Authors: Yongle Hu, Jiedong Jiang |
| `Mathlib/NumberTheory/RamificationInertia/Unramified.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/NumberTheory/TsumDivisorsAntidiagonal.lean` | Copyright (c) 2025 Chris Birkbeck. All rights reserved. | Authors: Chris Birkbeck |
| `Mathlib/NumberTheory/WellApproximable.lean` | Copyright (c) 2022 Oliver Nash. All rights reserved. | Authors: Oliver Nash |
| `Mathlib/Order/Filter/Basic.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Jeremy Avigad |
| `Mathlib/Order/Filter/Cofinite.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Jeremy Avigad, Yury Kudryashov |
| `Mathlib/Order/Filter/FilterProduct.lean` | Copyright (c) 2019 Abhimanyu Pallavi Sudhir. All rights reserved. | Authors: Abhimanyu Pallavi Sudhir, Yury Kudryashov |
| `Mathlib/Order/SupIndep.lean` | Copyright (c) 2021 Aaron Anderson, Yaël Dillies. All rights reserved. | Authors: Aaron Anderson, Kevin Buzzard, Yaël Dillies, Eric Wieser |
| `Mathlib/Order/WellFoundedSet.lean` | Copyright (c) 2021 Aaron Anderson. All rights reserved. | Authors: Aaron Anderson |
| `Mathlib/RepresentationTheory/Character.lean` | Copyright (c) 2022 Antoine Labelle. All rights reserved. | Authors: Antoine Labelle |
| `Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/AlgebraicIndependent/AlgebraicClosure.lean` | Copyright (c) 2024 Junyan Xu. All rights reserved. | Authors: Junyan Xu |
| `Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean` | Copyright (c) 2021 Chris Hughes. All rights reserved. | Authors: Chris Hughes |
| `Mathlib/RingTheory/DedekindDomain/AdicValuation/Ramification.lean` | Copyright (c) 2026 Salvatore Mercuri. All rights reserved. | Authors: Salvatore Mercuri |
| `Mathlib/RingTheory/DedekindDomain/Different.lean` | Copyright (c) 2023 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean` | Copyright (c) 2020 Kenji Nakagawa. All rights reserved. | Authors: Kenji Nakagawa, Anne Baanen, Filippo A. E. Nuccio |
| `Mathlib/RingTheory/Derivation/Basic.lean` | Copyright (c) 2020 Nicolò Cavalleri. All rights reserved. | Authors: Nicolò Cavalleri, Andrew Yang |
| `Mathlib/RingTheory/Derivation/MapCoeffs.lean` | Copyright (c) 2024 Daniel Weber. All rights reserved. | Authors: Daniel Weber |
| `Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean` | Copyright (c) 2022 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/DividedPowers/RatAlgebra.lean` | Copyright (c) 2025 Antoine Chambert-Loir, María Inés de Frutos-Fernández. All rights reserved. | Authors: Antoine Chambert-Loir, María Inés de Frutos-Fernández |
| `Mathlib/RingTheory/EssentialFiniteness.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/Etale/Descent.lean` | Copyright (c) 2026 Christian Merten. All rights reserved. | Authors: Christian Merten |
| `Mathlib/RingTheory/Etale/Field.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/Etale/Kaehler.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/Extension/Presentation/Core.lean` | Copyright (c) 2025 Christian Merten. All rights reserved. | Authors: Christian Merten |
| `Mathlib/RingTheory/Finiteness/Ideal.lean` | Copyright (c) 2020 Johan Commelin. All rights reserved. | Authors: Johan Commelin |
| `Mathlib/RingTheory/Frobenius.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/HahnSeries/Multiplication.lean` | Copyright (c) 2021 Aaron Anderson. All rights reserved. | Authors: Aaron Anderson, Scott Carnahan |
| `Mathlib/RingTheory/Ideal/MinimalPrime/Noetherian.lean` | Copyright (c) 2026 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/RingTheory/Ideal/Norm/AbsNorm.lean` | Copyright (c) 2022 Anne Baanen. All rights reserved. | Authors: Anne Baanen, Alex J. Best |
| `Mathlib/RingTheory/Ideal/Operations.lean` | Copyright (c) 2018 Kenny Lau. All rights reserved. | Authors: Kenny Lau |
| `Mathlib/RingTheory/Ideal/Over.lean` | Copyright (c) 2020 Anne Baanen. All rights reserved. | Authors: Anne Baanen, Yongle Hu |
| `Mathlib/RingTheory/Ideal/Pointwise.lean` | Copyright (c) 2024 Eric Wieser. All rights reserved. | Authors: Eric Wieser |
| `Mathlib/RingTheory/IntegralClosure/Algebra/Basic.lean` | Copyright (c) 2019 Kenny Lau. All rights reserved. | Authors: Kenny Lau |
| `Mathlib/RingTheory/IntegralClosure/Algebra/Ideal.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean` | Copyright (c) 2023 Andrew Yang, Patrick Lutz. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/Invariant/Basic.lean` | Copyright (c) 2024 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/RingTheory/Invariant/Galois.lean` | Copyright (c) 2024 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/RingTheory/IsGaloisGroup/Basic.lean` | Copyright (c) 2025 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/RingTheory/KrullDimension/NonZeroDivisors.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/KrullDimension/Polynomial.lean` | Copyright (c) 2025 Jingting Wang. All rights reserved. | Authors: Jingting Wang, Sihan Su, Yi Song, Christian Merten |
| `Mathlib/RingTheory/LocalRing/Module.lean` | Copyright (c) 2024 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/Localization/AsSubring.lean` | Copyright (c) 2022 Adam Topaz. All rights reserved. | Authors: Adam Topaz, Junyan Xu |
| `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean` | Copyright (c) 2020 Johan Commelin. All rights reserved. | Authors: Johan Commelin, Eric Wieser |
| `Mathlib/RingTheory/MvPolynomial/Ideal.lean` | Copyright (c) 2023 Eric Wieser. All rights reserved. | Authors: Eric Wieser |
| `Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean` | Copyright (c) 2024 Antoine Chambert-Loir. All rights reserved. | Authors: Antoine Chambert-Loir |
| `Mathlib/RingTheory/MvPowerSeries/Derivative.lean` | Copyright (c) 2026 Justus Springer. All rights reserved. | Authors: Justus Springer |
| `Mathlib/RingTheory/MvPowerSeries/Equiv.lean` | Copyright (c) 2026 Bingyu Xia. All rights reserved. | Authors: Bingyu Xia, Wenrong Zou |
| `Mathlib/RingTheory/MvPowerSeries/LinearTopology.lean` | Copyright (c) 2024 Antoine Chambert-Loir, María Inés de Frutos-Fernández. All rights reserved. | Authors: Antoine Chambert-Loir, María Inés de Frutos-Fernández |
| `Mathlib/RingTheory/MvPowerSeries/Substitution.lean` | Copyright (c) 2024 Antoine Chambert-Loir, María Inés de Frutos Fernández. All rights reserved. | Authors: Antoine Chambert-Loir, María Inés de Frutos Fernández |
| `Mathlib/RingTheory/Nilpotent/Exp.lean` | Copyright (c) 2025 Janos Wolosz. All rights reserved. | Authors: Janos Wolosz |
| `Mathlib/RingTheory/Nullstellensatz.lean` | Copyright (c) 2021 Devon Tuma. All rights reserved. | Authors: Devon Tuma |
| `Mathlib/RingTheory/Perfection.lean` | Copyright (c) 2020 Kenny Lau. All rights reserved. | Authors: Kenny Lau |
| `Mathlib/RingTheory/Perfectoid/BDeRham.lean` | Copyright (c) 2025 Jiedong Jiang. All rights reserved. | Authors: Jiedong Jiang |
| `Mathlib/RingTheory/Perfectoid/FontaineTheta.lean` | Copyright (c) 2025 Jiedong Jiang. All rights reserved. | Authors: Jiedong Jiang |
| `Mathlib/RingTheory/Polynomial/Basic.lean` | Copyright (c) 2019 Kenny Lau. All rights reserved. | Authors: Kenny Lau |
| `Mathlib/RingTheory/Polynomial/GaussNorm.lean` | Copyright (c) 2025 Fabrizio Barroero. All rights reserved. | Authors: Fabrizio Barroero |
| `Mathlib/RingTheory/Polynomial/Ideal.lean` | Copyright (c) 2019 Kenny Lau. All rights reserved. | Authors: Kenny Lau |
| `Mathlib/RingTheory/Polynomial/UniversalFactorizationRing.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/PowerSeries/Basic.lean` | Copyright (c) 2019 Johan Commelin. All rights reserved. | Authors: Johan Commelin, Kenny Lau, Ralf Stephan |
| `Mathlib/RingTheory/PowerSeries/Derivative.lean` | Copyright (c) 2023 Richard M. Hill. All rights reserved. | Authors: Richard M. Hill, Ralf Stephan |
| `Mathlib/RingTheory/QuasiFinite/Basic.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/ReesAlgebra.lean` | Copyright (c) 2022 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/RegularLocalRing/Polynomial.lean` | Copyright (c) 2025 Nailin Guan. All rights reserved. | Authors: Nailin Guan |
| `Mathlib/RingTheory/Smooth/NoetherianDescent.lean` | Copyright (c) 2024 Christian Merten. All rights reserved. | Authors: Judith Ludwig, Christian Merten |
| `Mathlib/RingTheory/Unramified/Basic.lean` | Copyright (c) 2022 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/RingTheory/Valuation/Basic.lean` | Copyright (c) 2020 Johan Commelin. All rights reserved. | Authors: Kevin Buzzard, Johan Commelin, Patrick Massot, Filippo A. E. Nuccio |
| `Mathlib/RingTheory/Valuation/Integers.lean` | Copyright (c) 2020 Kenny Lau. All rights reserved. | Authors: Kenny Lau |
| `Mathlib/RingTheory/Valuation/Integral.lean` | Copyright (c) 2020 Kenny Lau. All rights reserved. | Authors: Kenny Lau, Yakov Pechersky |
| `Mathlib/RingTheory/Valuation/LocalSubring.lean` | Copyright (c) 2024 Andrew Yang, Yaël Dillies, Javier López-Contreras, Daniel Funck, Junyan Xu. All rights reserved. | Authors: Andrew Yang, Yaël Dillies, Javier López-Contreras, Daniel Funck, Junyan Xu |
| `Mathlib/RingTheory/WittVector/Complete.lean` | Copyright (c) 2025 Jiedong Jiang. All rights reserved. | Authors: Jiedong Jiang |
| `Mathlib/RingTheory/WittVector/TeichmullerSeries.lean` | Copyright (c) 2025 Jiedong Jiang. All rights reserved. | Authors: Jiedong Jiang |
| `Mathlib/RingTheory/ZMod.lean` | Copyright (c) 2022 Alex J. Best. All rights reserved. | Authors: Alex J. Best |
| `Mathlib/RingTheory/ZariskisMainTheorem.lean` | Copyright (c) 2025 Andrew Yang. All rights reserved. | Authors: Andrew Yang |
| `Mathlib/Topology/Algebra/AsymptoticCone.lean` | Copyright (c) 2025 Attila Gáspár. All rights reserved. | Authors: Attila Gáspár |
| `Mathlib/Topology/Algebra/Group/Units.lean` | Copyright (c) 2025 Ruben Van de Velde. All rights reserved. | Authors: Ruben Van de Velde, David Ledvinka |
| `Mathlib/Topology/Algebra/Polynomial.lean` | Copyright (c) 2018 Robert Y. Lewis. All rights reserved. | Authors: Robert Y. Lewis |
| `Mathlib/Topology/Algebra/Valued/NormedValued.lean` | Copyright (c) 2024 María Inés de Frutos-Fernández. All rights reserved. | Authors: María Inés de Frutos-Fernández, Filippo A. E. Nuccio |
| `Mathlib/Topology/Algebra/Valued/WithZeroMulInt.lean` | Copyright (c) 2025 Salvatore Mercuri. All rights reserved. | Authors: Salvatore Mercuri |
| `Mathlib/Topology/Compactness/Compact.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Mario Carneiro, Yury Kudryashov |
| `Mathlib/Topology/Constructible.lean` | Copyright (c) 2024 Yaël Dillies. All rights reserved. | Authors: Yaël Dillies |
| `Mathlib/Topology/Covering/Basic.lean` | Copyright (c) 2022 Thomas Browning. All rights reserved. | Authors: Thomas Browning |
| `Mathlib/Topology/GDelta/Basic.lean` | Copyright (c) 2019 Sébastien Gouëzel. All rights reserved. | Authors: Sébastien Gouëzel, Yury Kudryashov |
| `Mathlib/Topology/Instances/Matrix.lean` | Copyright (c) 2021 Oliver Nash. All rights reserved. | Authors: Oliver Nash, Eric Wieser |
| `Mathlib/Topology/Instances/Real/Lemmas.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Mario Carneiro |
| `Mathlib/Topology/MetricSpace/Algebra.lean` | Copyright (c) 2021 Heather Macbeth. All rights reserved. | Authors: Heather Macbeth |
| `Mathlib/Topology/MetricSpace/GromovProduct.lean` | Copyright (c) 2026 Hang Lu Su, Katerina Hristova. All rights reserved. | Authors: Hang Lu Su, Katerina Hristova |
| `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean` | Copyright (c) 2015 Jeremy Avigad. All rights reserved. | Authors: Jeremy Avigad, Robert Y. Lewis, Johannes Hölzl, Mario Carneiro, Sébastien Gouëzel |
| `Mathlib/Topology/Order/Monotone.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Mario Carneiro, Yury Kudryashov |
| `Mathlib/Topology/Order/OrderClosed.lean` | Copyright (c) 2017 Johannes Hölzl. All rights reserved. | Authors: Johannes Hölzl, Mario Carneiro, Yury Kudryashov |
