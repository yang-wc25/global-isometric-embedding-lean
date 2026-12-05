import CriticalEmbedding.NewBatch10.PublishedAll
import CriticalEmbedding.NewBatch10.BundleProductProjections
import CriticalEmbedding.NewBatch10.SectionZeroDerivative
import CriticalEmbedding.NewBatch10.SectionZeroNaturality

set_option pp.deepTerms true

/-! # Public B10 declarations and the ambient derivative of an actual normal section -/

#check @CriticalEmbedding.NewBatch10.Checks.oblique_gram_loss
#print axioms CriticalEmbedding.NewBatch10.Checks.oblique_gram_loss

#check @CriticalEmbedding.NewBatch10.Checks.twoNormalProjection_gram
#print axioms CriticalEmbedding.NewBatch10.Checks.twoNormalProjection_gram

#check @CriticalEmbedding.NewBatch10.Checks.oblique_stable_splitting_example
#print axioms CriticalEmbedding.NewBatch10.Checks.oblique_stable_splitting_example

#check @CriticalEmbedding.NewBatch10.unitNormalProjection
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_eq_starProjection
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_eq_starProjection

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_range
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_range

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_mem
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_mem

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_idempotent
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_idempotent

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_eq_self
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_eq_self

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_ker
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_ker

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_comp_injective
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_comp_injective

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_range_comp
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_range_comp

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_left_injective
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_left_injective

#check @CriticalEmbedding.NewBatch10.unitNormalProjection_left_range
#print axioms CriticalEmbedding.NewBatch10.unitNormalProjection_left_range

#check @CriticalEmbedding.NewBatch10.projectedStableEquiv
#print axioms CriticalEmbedding.NewBatch10.projectedStableEquiv

#check @CriticalEmbedding.NewBatch10.projectedStableEquiv_apply
#print axioms CriticalEmbedding.NewBatch10.projectedStableEquiv_apply

#check @CriticalEmbedding.NewBatch10.contMDiff_unitNormalProjection
#print axioms CriticalEmbedding.NewBatch10.contMDiff_unitNormalProjection

#check @CriticalEmbedding.NewBatch10.twoNormalProjection
#print axioms CriticalEmbedding.NewBatch10.twoNormalProjection

#check @CriticalEmbedding.NewBatch10.twoNormalProjection_apply
#print axioms CriticalEmbedding.NewBatch10.twoNormalProjection_apply

#check @CriticalEmbedding.NewBatch10.twoNormalProjection_range
#print axioms CriticalEmbedding.NewBatch10.twoNormalProjection_range

#check @CriticalEmbedding.NewBatch10.twoNormalProjection_ker
#print axioms CriticalEmbedding.NewBatch10.twoNormalProjection_ker

#check @CriticalEmbedding.NewBatch10.twoNormalProjection_comp_injective
#print axioms CriticalEmbedding.NewBatch10.twoNormalProjection_comp_injective

#check @CriticalEmbedding.NewBatch10.contMDiff_twoNormalProjection
#print axioms CriticalEmbedding.NewBatch10.contMDiff_twoNormalProjection

#check @CriticalEmbedding.NewBatch10.exists_smooth_orthonormal_twoFrame
#print axioms CriticalEmbedding.NewBatch10.exists_smooth_orthonormal_twoFrame

#check @CriticalEmbedding.NewBatch10.jointStableMap
#print axioms CriticalEmbedding.NewBatch10.jointStableMap

#check @CriticalEmbedding.NewBatch10.jointStableMap_left_injective
#print axioms CriticalEmbedding.NewBatch10.jointStableMap_left_injective

#check @CriticalEmbedding.NewBatch10.jointStableMap_columns_independent
#print axioms CriticalEmbedding.NewBatch10.jointStableMap_columns_independent

#check @CriticalEmbedding.NewBatch10.jointStableMap_transverse
#print axioms CriticalEmbedding.NewBatch10.jointStableMap_transverse

#check @CriticalEmbedding.NewBatch10.stableTangentPart
#print axioms CriticalEmbedding.NewBatch10.stableTangentPart

#check @CriticalEmbedding.NewBatch10.stableFirstColumn
#print axioms CriticalEmbedding.NewBatch10.stableFirstColumn

#check @CriticalEmbedding.NewBatch10.stableSecondColumn
#print axioms CriticalEmbedding.NewBatch10.stableSecondColumn

#check @CriticalEmbedding.NewBatch10.stable_jointStableMap_apply
#print axioms CriticalEmbedding.NewBatch10.stable_jointStableMap_apply

#check @CriticalEmbedding.NewBatch10.stable_jointStableMap_injective
#print axioms CriticalEmbedding.NewBatch10.stable_jointStableMap_injective

#check @CriticalEmbedding.NewBatch10.exists_smooth_transverse_tangent_data
#print axioms CriticalEmbedding.NewBatch10.exists_smooth_transverse_tangent_data

#check @CriticalEmbedding.NewBatch10.stableTangentRestriction
#print axioms CriticalEmbedding.NewBatch10.stableTangentRestriction

#check @CriticalEmbedding.NewBatch10.smooth_stable_columns_and_tangent
#print axioms CriticalEmbedding.NewBatch10.smooth_stable_columns_and_tangent

#check @CriticalEmbedding.NewBatch10.exists_orthogonal_tangent_data_of_stable_trivialization
#print axioms CriticalEmbedding.NewBatch10.exists_orthogonal_tangent_data_of_stable_trivialization

#check @CriticalEmbedding.NewBatch10.stableSummandInclusion
#print axioms CriticalEmbedding.NewBatch10.stableSummandInclusion

#check @CriticalEmbedding.NewBatch10.contMDiff_stableSummandInclusion
#print axioms CriticalEmbedding.NewBatch10.contMDiff_stableSummandInclusion

#check @CriticalEmbedding.NewBatch10.contMDiff_stableTangentRestriction_of_full
#print axioms CriticalEmbedding.NewBatch10.contMDiff_stableTangentRestriction_of_full

#check @CriticalEmbedding.NewBatch10.stableFst_projection
#print axioms CriticalEmbedding.NewBatch10.stableFst_projection

#check @CriticalEmbedding.NewBatch10.projectedStableEquiv_symm_apply
#print axioms CriticalEmbedding.NewBatch10.projectedStableEquiv_symm_apply

#check @CriticalEmbedding.NewBatch10.projectedStableContinuousEquiv
#print axioms CriticalEmbedding.NewBatch10.projectedStableContinuousEquiv

#check @CriticalEmbedding.NewBatch10.projectedStableContinuousEquiv_apply
#print axioms CriticalEmbedding.NewBatch10.projectedStableContinuousEquiv_apply

#check @CriticalEmbedding.NewBatch10.projectedStableContinuousEquiv_symm_apply
#print axioms CriticalEmbedding.NewBatch10.projectedStableContinuousEquiv_symm_apply

#check @CriticalEmbedding.NewBatch10.contMDiff_projectedStableInverse_eval
#print axioms CriticalEmbedding.NewBatch10.contMDiff_projectedStableInverse_eval

#check @CriticalEmbedding.NewBatch10.stableFst_twoNormalProjection
#print axioms CriticalEmbedding.NewBatch10.stableFst_twoNormalProjection

#check @CriticalEmbedding.NewBatch10.twoProjectedStableLinearEquiv
#print axioms CriticalEmbedding.NewBatch10.twoProjectedStableLinearEquiv

#check @CriticalEmbedding.NewBatch10.twoProjectedStableLinearEquiv_apply
#print axioms CriticalEmbedding.NewBatch10.twoProjectedStableLinearEquiv_apply

#check @CriticalEmbedding.NewBatch10.twoProjectedStableLinearEquiv_symm_apply
#print axioms CriticalEmbedding.NewBatch10.twoProjectedStableLinearEquiv_symm_apply

#check @CriticalEmbedding.NewBatch10.twoProjectedStableEquiv
#print axioms CriticalEmbedding.NewBatch10.twoProjectedStableEquiv

#check @CriticalEmbedding.NewBatch10.twoProjectedStableEquiv_apply
#print axioms CriticalEmbedding.NewBatch10.twoProjectedStableEquiv_apply

#check @CriticalEmbedding.NewBatch10.twoProjectedStableEquiv_symm_apply
#print axioms CriticalEmbedding.NewBatch10.twoProjectedStableEquiv_symm_apply

#check @CriticalEmbedding.NewBatch10.contMDiff_twoProjectedStableInverse_eval
#print axioms CriticalEmbedding.NewBatch10.contMDiff_twoProjectedStableInverse_eval

#check @CriticalEmbedding.NewBatch10.smoothBundleTrivialization
#print axioms CriticalEmbedding.NewBatch10.smoothBundleTrivialization

#check @CriticalEmbedding.NewBatch10.smoothBundleTrivialization_apply
#print axioms CriticalEmbedding.NewBatch10.smoothBundleTrivialization_apply

#check @CriticalEmbedding.NewBatch10.smoothBundleTrivialization_symm_apply
#print axioms CriticalEmbedding.NewBatch10.smoothBundleTrivialization_symm_apply

#check @CriticalEmbedding.NewBatch10.complementCoordinateEquiv
#print axioms CriticalEmbedding.NewBatch10.complementCoordinateEquiv

#check @CriticalEmbedding.NewBatch10.complementCoordinateEquiv_apply
#print axioms CriticalEmbedding.NewBatch10.complementCoordinateEquiv_apply

#check @CriticalEmbedding.NewBatch10.complementCoordinateEquiv_symm_apply
#print axioms CriticalEmbedding.NewBatch10.complementCoordinateEquiv_symm_apply

#check @CriticalEmbedding.NewBatch10.cancelledStableLinearEquiv
#print axioms CriticalEmbedding.NewBatch10.cancelledStableLinearEquiv

#check @CriticalEmbedding.NewBatch10.cancelledStableLinearEquiv_apply
#print axioms CriticalEmbedding.NewBatch10.cancelledStableLinearEquiv_apply

#check @CriticalEmbedding.NewBatch10.cancelledStableLinearEquiv_symm_apply
#print axioms CriticalEmbedding.NewBatch10.cancelledStableLinearEquiv_symm_apply

#check @CriticalEmbedding.NewBatch10.contMDiff_stableLeftInclusion
#print axioms CriticalEmbedding.NewBatch10.contMDiff_stableLeftInclusion

#check @CriticalEmbedding.NewBatch10.contMDiff_cancelledStableLinearEquiv
#print axioms CriticalEmbedding.NewBatch10.contMDiff_cancelledStableLinearEquiv

#check @CriticalEmbedding.NewBatch10.exists_critical_stable_bundle_trivialization
#print axioms CriticalEmbedding.NewBatch10.exists_critical_stable_bundle_trivialization

#check @CriticalEmbedding.NewBatch10.exists_critical_oblique_tangent_cancellation
#print axioms CriticalEmbedding.NewBatch10.exists_critical_oblique_tangent_cancellation

#check @CriticalEmbedding.NewBatch10.exists_critical_tangent_injection_of_stable_trivialization
#print axioms CriticalEmbedding.NewBatch10.exists_critical_tangent_injection_of_stable_trivialization

#check @CriticalEmbedding.NewBatch10.exists_critical_tangent_injection_of_full_stable_bundle
#print axioms CriticalEmbedding.NewBatch10.exists_critical_tangent_injection_of_full_stable_bundle

#check @CriticalEmbedding.NewBatch10.Checks.critical_injection_gram_from_stable_trivialization
#print axioms CriticalEmbedding.NewBatch10.Checks.critical_injection_gram_from_stable_trivialization

#check @CriticalEmbedding.NewBatch10.tangentAnalysis_eq_cancelledStable_comp_inl
#print axioms CriticalEmbedding.NewBatch10.tangentAnalysis_eq_cancelledStable_comp_inl

#check @CriticalEmbedding.NewBatch10.cancelledStable_symm_tangentAnalysis
#print axioms CriticalEmbedding.NewBatch10.cancelledStable_symm_tangentAnalysis

#check @CriticalEmbedding.NewBatch10.mem_tangentAnalysis_range_iff_aux_eq_zero
#print axioms CriticalEmbedding.NewBatch10.mem_tangentAnalysis_range_iff_aux_eq_zero

#check @CriticalEmbedding.NewBatch10.stableTrivialization_tangent_apply
#print axioms CriticalEmbedding.NewBatch10.stableTrivialization_tangent_apply

#check @CriticalEmbedding.NewBatch10.exists_critical_stable_trivialization_with_tangent_restriction
#print axioms CriticalEmbedding.NewBatch10.exists_critical_stable_trivialization_with_tangent_restriction

#check @CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap
#print axioms CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap

#check @CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap_apply
#print axioms CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap_apply

#check @CriticalEmbedding.NewBatch10.mem_normalSpace_graphLeft_iff
#print axioms CriticalEmbedding.NewBatch10.mem_normalSpace_graphLeft_iff

#check @CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap_injective
#print axioms CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap_injective

#check @CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap_range
#print axioms CriticalEmbedding.NewBatch10.stabilizedNormalFiberMap_range

#check @CriticalEmbedding.NewBatch10.contMDiff_stabilizedNormalFiberMap_eval
#print axioms CriticalEmbedding.NewBatch10.contMDiff_stabilizedNormalFiberMap_eval

#check @CriticalEmbedding.NewBatch10.continuous_stabilizedNormalColumns
#print axioms CriticalEmbedding.NewBatch10.continuous_stabilizedNormalColumns

#check @CriticalEmbedding.NewBatch10.contMDiff_stabilizedNormalSection
#print axioms CriticalEmbedding.NewBatch10.contMDiff_stabilizedNormalSection

#check @CriticalEmbedding.NewBatch10.hermiteWickEquiv
#print axioms CriticalEmbedding.NewBatch10.hermiteWickEquiv

#check @CriticalEmbedding.NewBatch10.hermiteWickEquiv_monomial
#print axioms CriticalEmbedding.NewBatch10.hermiteWickEquiv_monomial

#check @CriticalEmbedding.NewBatch10.hermiteWickEquiv_mem_restrictTotalDegree_iff
#print axioms CriticalEmbedding.NewBatch10.hermiteWickEquiv_mem_restrictTotalDegree_iff

#check @CriticalEmbedding.NewBatch10.hermiteWickEquiv_X_mul
#print axioms CriticalEmbedding.NewBatch10.hermiteWickEquiv_X_mul

#check @CriticalEmbedding.NewBatch10.pderiv_hermiteWickEquiv
#print axioms CriticalEmbedding.NewBatch10.pderiv_hermiteWickEquiv

#check @CriticalEmbedding.NewBatch10.pderiv_bind₁
#print axioms CriticalEmbedding.NewBatch10.pderiv_bind₁

#check @CriticalEmbedding.NewBatch10.factorialCoeffPairing_X_mul
#print axioms CriticalEmbedding.NewBatch10.factorialCoeffPairing_X_mul

#check @CriticalEmbedding.NewBatch10.totalDegree_bind₁_le
#print axioms CriticalEmbedding.NewBatch10.totalDegree_bind₁_le

#check @CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_fst
#print axioms CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_fst

#check @CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_snd
#print axioms CriticalEmbedding.NewBatch10.contMDiff_fiberwiseProd_snd

#check @CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq
#print axioms CriticalEmbedding.NewBatch10.sectionVerticalDerivativeAtZero_eq

#check @CriticalEmbedding.NewBatch10.mvfderiv_bundleMap_apply_at_section_zero
#print axioms CriticalEmbedding.NewBatch10.mvfderiv_bundleMap_apply_at_section_zero

#check @CriticalEmbedding.NewBatch10.contMDiff_normalTotalInclusion
#print axioms CriticalEmbedding.NewBatch10.contMDiff_normalTotalInclusion

open Bundle Manifold GlobalEmbedding.Paper CriticalEmbedding
open scoped ContDiff

example {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (i : M → E m)
    (hi : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ i)
    (hinj : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) i y))
    (s : (y : M) → ↥(normalSpace (I := 𝓘(ℝ, E n)) i y))
    (x : M) (h0 : s x = 0) :
    let I := 𝓘(ℝ, E n)
    let K := Phase1.KernelAtlasModel (E m) (StrongDual ℝ (E n))
    let ν := fun y : M ↦ ↥(normalSpace (I := I) i y)
    let p := Phase1.immersionNormalPrebundle (I := I) i hi hinj
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∀ (e : Trivialization K (TotalSpace.proj : TotalSpace K ν → M))
      [MemTrivializationAtlas e], x ∈ e.baseSet →
      MDifferentiableAt I (I.prod 𝓘(ℝ, K))
        (fun y ↦ TotalSpace.mk' K (E := ν) y (s y)) x →
      mvfderiv I (fun y ↦ (s y : E m)) x =
        (normalSpace (I := I) i x).subtypeL.comp ((e.symmL ℝ x).comp
          (mvfderiv I (fun y ↦ (e (TotalSpace.mk' K (E := ν) y (s y))).2) x)) := by
  intro I K ν p
  let _ := p.totalSpaceTopology
  let _ := p.toFiberBundle
  let _ := p.toVectorBundle
  let _ : p.IsContMDiff I ∞ := Phase1.immersionNormalPrebundle_isContMDiff (I := I) i hi hinj
  let _ := p.contMDiffVectorBundle (n := ∞) I
  intro e heAtlas he hs
  have ht : ContMDiff (I.prod 𝓘(ℝ, K)) (I.prod 𝓘(ℝ, E m)) ∞
      (fun z : TotalSpace K ν ↦ TotalSpace.mk' (E m) (E := Bundle.Trivial M (E m))
        z.proj (z.2 : E m)) :=
    NewBatch10.contMDiff_normalTotalInclusion (n := n) i hi hinj
  let z₀ : TotalSpace K ν := TotalSpace.mk' K x (0 : ν x)
  have hJ : MDifferentiableAt (I.prod 𝓘(ℝ, K)) 𝓘(ℝ, E m)
      (fun z : TotalSpace K ν ↦ (z.2 : E m)) z₀ :=
    (Bundle.contMDiffAt_totalSpace.mp (ht z₀)).2.mdifferentiableAt (by simp)
  exact NewBatch10.mvfderiv_bundleMap_apply_at_section_zero
    (I := I) (F := K) (E := ν) (Z := E m) e (fun y ↦ (normalSpace (I := I) i y).subtypeL)
    s he h0 hs hJ
