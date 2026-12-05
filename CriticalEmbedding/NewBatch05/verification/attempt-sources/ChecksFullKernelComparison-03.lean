import CriticalEmbedding.NewBatch05.HeldKernelComparison
import CriticalEmbedding.NewBatch05.MaterialRowPullback
import CriticalEmbedding.NewBatch05.MetricBundleSmoothing
import CriticalEmbedding.NewBatch05.SmoothHeldKernelComparison
import CriticalEmbedding.NewBatch05.MaterialKernelPullback

/-! Independent consumers for smoothing in a given metric and the fixed material kernel. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace CriticalEmbedding.NewBatch05.ChecksFullKernelComparison

section Smoothing

variable {G H B F K : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U W : B → Type*}
  [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [TopologicalSpace (TotalSpace K W)] [FiberBundle K W] [VectorBundle ℝ K W]
  [ContMDiffVectorBundle ∞ F U I] [ContMDiffVectorBundle ∞ K W I]

/-- Smoothing can be chosen so that the whole linear segment to the new
map is fiberwise invertible, using the supplied target metric. -/
theorem metric_smoothing_invertible_segment (g : ContinuousRiemannianMetric K W)
    (A : (x : B) → U x ≃L[ℝ] W x)
    (hA : Continuous (fun z : TotalSpace F U => TotalSpace.mk' K z.proj (A z.proj z.snd))) :
    ∃ S : (x : B) → U x ≃L[ℝ] W x,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] K)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] K) x (S x).toContinuousLinearMap) ∧
      ContMDiff I (I.prod 𝓘(ℝ, K →L[ℝ] F)) ∞
        (fun x => TotalSpace.mk' (K →L[ℝ] F) x (S x).symm.toContinuousLinearMap) ∧
      ∀ x (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        Function.Bijective ((1 - t) • (A x).toContinuousLinearMap + t • (S x).toContinuousLinearMap) := by
  obtain ⟨S, hS, hSi, hp⟩ := exists_smooth_bundle_isomorphism_of_metric (I := I) g A hA
  refine ⟨S, hS, hSi, ?_⟩
  intro x t ht
  let _ := VectorBundle.finiteDimensional ℝ F U x
  let _ := VectorBundle.finiteDimensional ℝ K W x
  let T := (1 - t) • (A x).toContinuousLinearMap + t • (S x).toContinuousLinearMap
  have hinj : Function.Injective T := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective T.toLinearMap)
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change (1 - t) • A x v + t • S x v = 0 at hv
    by_contra hn
    have ha : A x v ≠ 0 := fun h => hn ((A x).injective (h.trans (map_zero (A x)).symm))
    by_cases hz : t = 0
    · apply ha
      simpa only [hz, sub_zero, one_smul, zero_smul, add_zero] using hv
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have he := congrArg (g.inner x (A x v)) hv
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at he
    exact (ne_of_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2) (g.pos x (A x v) ha).le)
      (mul_pos htpos (hp x v hn)))) he
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (A x).toLinearEquiv.finrank_eq (f := T.toLinearMap)).mp hinj⟩

end Smoothing

section FixedMarks

private def markedRow (z : (ℝ × unitInterval) × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ((z.1.2 : ℝ) + z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem markedRow_apply (z : (ℝ × unitInterval) × ℝ) (x y : ℝ) :
    markedRow z (x, y) = x + ((z.1.2 : ℝ) + z.2) * y := rfl

/-- A single physical vector distinguishes the fixed material kernel from
the kernel obtained by moving either mark while fixing the other. -/
theorem fixed_kernel_detects_both_marks :
    (∀ a : ℝ × ℝ, Function.Surjective (markedRow ((a.1, 1), 2))) ∧
    (∀ b : (ℝ × ℝ) × unitInterval, Function.Surjective (markedRow ((b.1.1, b.2), b.1.2))) ∧
    ∀ m : ℝ, ((-3, 1) : ℝ × ℝ) ∈ (markedRow ((m, 1), 2)).ker ∧
      ((-3, 1) : ℝ × ℝ) ∉ (markedRow ((m, 0), 2)).ker ∧
      ((-3, 1) : ℝ × ℝ) ∉ (markedRow ((m, 1), 0)).ker := by
  have ho (z : (ℝ × unitInterval) × ℝ) : Function.Surjective (markedRow z) := by
    intro r
    exact ⟨(r, 0), by simp only [markedRow_apply, mul_zero, add_zero]⟩
  obtain ⟨_, ha, hb⟩ := material_fixed_mark_rows_surjective
    (V := fun _ : ℝ => ℝ × ℝ) (fun z => (markedRow z : ℝ × ℝ → ℝ)) ho 1 2
  refine ⟨ha, hb, fun m => ?_⟩
  change markedRow ((m, 1), 2) (-3, 1) = 0 ∧ markedRow ((m, 0), 2) (-3, 1) ≠ 0 ∧
    markedRow ((m, 1), 0) (-3, 1) ≠ 0
  norm_num [markedRow_apply]

end FixedMarks

section MaterialKernel

set_option backward.isDefEq.respectTransparency false

variable {EM HM M EX HX X EB HB B : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [TopologicalSpace M] [ChartedSpace HM M] {IM : ModelWithCorners ℝ EM HM}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [TopologicalSpace X] [ChartedSpace HX X] {IX : ModelWithCorners ℝ EX HX}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {IB : ModelWithCorners ℝ EB HB}
  (F W : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V : M → Type*) [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V IM]
  (L : (m : M) → V m →L[ℝ] W)
  (hL : ContMDiff IM (IM.prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun m =>
    TotalSpace.mk' (F →L[ℝ] W) (E := fun x => V x →L[ℝ] (Bundle.Trivial M W) x) m (L m)))
  (ho : ∀ m, Function.Surjective (L m))
  (p : ContMDiffMap IX IM X M ∞) (s : ContMDiffMap IB IX B X ∞)

local notation "c" => p.comp s
local notation "VC" => (c : B → M) *ᵖ V
local notation "K₂" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ W))
private abbrev checkedMaterialKernel (m : M) : Type _ := (L m).ker

local notation "K" => checkedMaterialKernel W V L
local notation "Kp" => (p : X → M) *ᵖ K
local notation "Kps" => (s : B → X) *ᵖ Kp

private local instance composedFiberNorm (b : B) : NormedAddCommGroup (VC b) :=
  inferInstanceAs (NormedAddCommGroup (V (p (s b))))

private local instance composedFiberSpace (b : B) : NormedSpace ℝ (VC b) :=
  inferInstanceAs (NormedSpace ℝ (V (p (s b))))

private local instance composedAmbientBundle : FiberBundle F VC :=
  FiberBundle.pullback (B' := B) (F := F) (E := V) c

private local instance composedAmbientVector : VectorBundle ℝ F VC :=
  VectorBundle.pullback (B' := B) (𝕜 := ℝ) (F := F) (E := V) c

private local instance composedAmbientSmooth : ContMDiffVectorBundle ∞ F VC IB :=
  ContMDiffVectorBundle.pullback F V IB c

private abbrev twicePulledRow (b : B) : VC b →L[ℝ] (Bundle.Trivial B W) b := L (p (s b))

local notation "LC" => twicePulledRow W V L p s

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V IM] in
include hL in
private theorem composedRowSmooth :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] W)) ∞ (fun b =>
      TotalSpace.mk' (F →L[ℝ] W) (E := fun x => VC x →L[ℝ] (Bundle.Trivial B W) x) b (LC b)) :=
  (contMDiff_pullback_row_iff_material_lift (F := F) (V := V) IB c id LC).mpr
    ⟨contMDiff_id, hL.comp (c).contMDiff⟩

local notation "AK" => Phase1.euclideanModelPrebundle
  (Phase1.bundleKernelPrebundle F W IM V (Bundle.Trivial M W) L hL ho)
local notation "AC" => Phase1.euclideanModelPrebundle
  (Phase1.bundleKernelPrebundle F W IB VC (Bundle.Trivial B W) LC
    (composedRowSmooth F W V L hL p s) (fun b => ho (p (s b))))
private abbrev checkedCompositeKernel (b : B) : Type _ := (LC b).ker

local notation "KC" => checkedCompositeKernel W V L p s

/-- The Euclidean-model kernel over the composite base map and the
twice-pulled original kernel are diffeomorphic over the final base.
Both directions return the original material vector. -/
theorem composite_material_kernel_matches_twice_pulled :
    letI := (AK).totalSpaceTopology
    letI := (AK).toFiberBundle
    letI := (AC).totalSpaceTopology
    letI := (AC).toFiberBundle
    letI : FiberBundle K₂ Kp := FiberBundle.pullback (B' := X) (F := K₂) (E := K) p
    letI : FiberBundle K₂ Kps := FiberBundle.pullback (B' := B) (F := K₂) (E := Kp) s
    ∃ e : Diffeomorph (IB.prod 𝓘(ℝ, K₂)) (IB.prod 𝓘(ℝ, K₂))
      (TotalSpace K₂ KC) (TotalSpace K₂ Kps) ∞,
      (∀ z, e z = TotalSpace.mk' K₂ (E := Kps) z.proj z.snd) ∧
      ∀ z, e.symm z = TotalSpace.mk' K₂ (E := KC) z.proj z.snd := by
  let _ : TopologicalSpace (TotalSpace K₂ K) := (AK).totalSpaceTopology
  let _ : FiberBundle K₂ K := (AK).toFiberBundle
  let _ : TopologicalSpace (TotalSpace K₂ KC) := (AC).totalSpaceTopology
  let _ : FiberBundle K₂ KC := (AC).toFiberBundle
  let _ : FiberBundle K₂ Kp := FiberBundle.pullback (B' := X) (F := K₂) (E := K) p
  let _ : FiberBundle K₂ Kps := FiberBundle.pullback (B' := B) (F := K₂) (E := Kp) s
  let _ : FiberBundle K₂ ((c : B → M) *ᵖ K) :=
    FiberBundle.pullback (B' := B) (F := K₂) (E := K) c
  let e : Diffeomorph (IB.prod 𝓘(ℝ, K₂)) (IB.prod 𝓘(ℝ, K₂))
      (TotalSpace K₂ KC) (TotalSpace K₂ ((c : B → M) *ᵖ K)) ∞ :=
    materialKernelPullbackDiffeomorph F W V L hL ho c
  let f : Diffeomorph (IB.prod 𝓘(ℝ, K₂)) (IB.prod 𝓘(ℝ, K₂))
      (TotalSpace K₂ Kps) (TotalSpace K₂ ((c : B → M) *ᵖ K)) ∞ :=
    pullbackCompositionDiffeomorph K₂ K p s
  exact ⟨e.trans f.symm, fun _ => rfl, fun _ => rfl⟩

end MaterialKernel

#print axioms exists_held_kernel_comparison
#print axioms contMDiff_pullback_row_iff_material_lift
#print axioms contMDiff_pullback_row_iff_pullback_hom
#print axioms contMDiff_material_fixed_mark_rows
#print axioms material_fixed_mark_rows_surjective
#print axioms exists_smooth_bundle_isomorphism_of_metric
#print axioms exists_smooth_bundle_diffeomorph_of_metric
#print axioms exists_smooth_held_kernel_comparison
#print axioms materialKernelPullback_param_contMDiff_iff
#print axioms materialKernelPullbackDiffeomorph
#print axioms materialKernelPullbackDiffeomorph_apply
#print axioms materialKernelPullbackDiffeomorph_symm_apply
#print axioms pullbackComposition_param_contMDiff_iff
#print axioms pullbackCompositionDiffeomorph
#print axioms pullbackCompositionDiffeomorph_apply
#print axioms pullbackCompositionDiffeomorph_symm_apply
#print axioms metric_smoothing_invertible_segment
#print axioms fixed_kernel_detects_both_marks
#print axioms composite_material_kernel_matches_twice_pulled

end CriticalEmbedding.NewBatch05.ChecksFullKernelComparison
