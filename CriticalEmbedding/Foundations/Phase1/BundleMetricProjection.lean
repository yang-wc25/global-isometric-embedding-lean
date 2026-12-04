import CriticalEmbedding.Foundations.Phase1.BundleMetricFlat
import CriticalEmbedding.Foundations.Phase1.PullbackMetric
import CriticalEmbedding.Foundations.Phase1.MetricProjection

/-! # Orthogonal projection for a metric bundle over an arbitrary parameter space

This construction uses the given source bundle over the parameter base. In
particular, a marked base can carry the pullback of the material stress
bundle. All source norms and bundle topologies are kept. A chart in the
possibly nontrivial row target suffices for the fiberwise Gram formula.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {E H M S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → Type*} [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℝ (F x)]
  [TopologicalSpace (TotalSpace S F)] [FiberBundle S F] [VectorBundle ℝ S F]
  (g : ContMDiffRiemannianMetric I ∞ S F)
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {D : M → Type*} [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)] [∀ x, TopologicalSpace (D x)]
  [∀ x, IsTopologicalAddGroup (D x)] [∀ x, ContinuousSMul ℝ (D x)]
  [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]
  (B : (x : M) → F x →L[ℝ] D x)

private def projectionTargetFrame (x : M) : D x ≃L[ℝ] W :=
  (trivializationAt W D x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt W D x)

private def bundleRowModel (x : M) : F x →L[ℝ] W :=
  (projectionTargetFrame (D := D) W x).toContinuousLinearMap.comp (B x)

/-- The metric projection to the kernel of the actual row in the original source fiber. -/
def bundleMetricProjection (x : M) : F x →L[ℝ] F x :=
  metricKernelProjection (bundleMetricFlat g x) (bundleRowModel W B x)

theorem bundleMetricProjection_mem (x : M) (hs : Function.Surjective (B x)) (v : F x) :
    bundleMetricProjection g W B x v ∈ (B x).ker := by
  change B x (bundleMetricProjection g W B x v) = 0
  apply (projectionTargetFrame (D := D) W x).injective
  rw [map_zero]
  exact metricKernelProjection_mem (bundleMetricFlat g x) (g.pos x) (bundleRowModel W B x)
    ((projectionTargetFrame (D := D) W x).surjective.comp hs) v

theorem bundleMetricProjection_orthogonal (x : M) (v q : F x) (hq : q ∈ (B x).ker) :
    g.inner x (v - bundleMetricProjection g W B x v) q = 0 := by
  apply metricKernelProjection_orthogonal (bundleMetricFlat g x) (bundleRowModel W B x) v q
  change (projectionTargetFrame (D := D) W x) ((B x) q) = 0
  rw [show B x q = 0 from hq, map_zero]

theorem bundleMetricProjection_of_mem (x : M) (q : F x) (hq : q ∈ (B x).ker) :
    bundleMetricProjection g W B x q = q := by
  apply metricKernelProjection_of_mem
  change (projectionTargetFrame (D := D) W x) ((B x) q) = 0
  rw [show B x q = 0 from hq, map_zero]

theorem bundleMetricProjection_range (x : M) (hs : Function.Surjective (B x)) :
    (bundleMetricProjection g W B x).range = (B x).ker := by
  ext v
  constructor
  · rintro ⟨q, rfl⟩
    exact bundleMetricProjection_mem g W B x hs q
  · intro hv
    exact ⟨v, bundleMetricProjection_of_mem g W B x v hv⟩

theorem bundleMetricProjection_comp_self (x : M) (hs : Function.Surjective (B x)) :
    (bundleMetricProjection g W B x).comp (bundleMetricProjection g W B x) = bundleMetricProjection g W B x := by
  ext v
  exact bundleMetricProjection_of_mem g W B x _ (bundleMetricProjection_mem g W B x hs v)

theorem row_comp_bundleMetricProjection (x : M) (hs : Function.Surjective (B x)) :
    (B x).comp (bundleMetricProjection g W B x) = 0 := by
  ext v
  exact bundleMetricProjection_mem g W B x hs v

/-- Characterization in the original source fiber. In particular, either side
of a pullback or a change of parameters can be compared using its kernel and
the transported metric pairing, independently of its target trivialization. -/
theorem bundleMetricProjection_unique (x : M) (hs : Function.Surjective (B x))
    (v p : F x) (hp : p ∈ (B x).ker) (ho : ∀ q ∈ (B x).ker, g.inner x (v - p) q = 0) :
    p = bundleMetricProjection g W B x v := by
  let d := projectionTargetFrame (D := D) W x
  apply metricKernelProjection_unique (bundleMetricFlat g x) (g.pos x) (bundleRowModel W B x)
    (d.surjective.comp hs) v p
  · change d (B x p) = 0
    rw [show B x p = 0 from hp, map_zero]
  · intro q hq
    change d (B x q) = 0 at hq
    exact ho q (d.map_eq_zero_iff.mp hq)

/-- The projection is self-adjoint for the given metric on the source bundle. -/
theorem bundleMetricProjection_selfAdjoint (x : M) (hs : Function.Surjective (B x))
    (q r : F x) :
    g.inner x (bundleMetricProjection g W B x q) r =
      g.inner x q (bundleMetricProjection g W B x r) := by
  let P := bundleMetricProjection g W B x
  have h (a b : F x) :
      g.inner x a (P b) = g.inner x (P a) (P b) := by
    apply sub_eq_zero.mp
    simpa only [map_sub (g.inner x), ContinuousLinearMap.sub_apply] using
      bundleMetricProjection_orthogonal g W B x a (P b) (bundleMetricProjection_mem g W B x hs b)
  calc
    _ = g.inner x r (P q) := g.symm x (P q) r
    _ = g.inner x (P r) (P q) := h r q
    _ = g.inner x (P q) (P r) := g.symm x (P r) (P q)
    _ = _ := (h q r).symm

/-- Riesz conjugates the metric projection to its transpose on continuous covectors. -/
theorem bundleMetricFlat_bundleMetricProjection (x : M) (hs : Function.Surjective (B x)) :
    (bundleMetricFlat g x).toContinuousLinearMap.comp (bundleMetricProjection g W B x) =
      (metricRowTranspose (bundleMetricProjection g W B x)).comp (bundleMetricFlat g x).toContinuousLinearMap := by
  ext q r
  exact bundleMetricProjection_selfAdjoint g W B x hs q r

/-- Every linear target frame gives exactly the same operator on the source fiber.
The frame may take values in a different finite-dimensional model space. -/
theorem bundleMetricProjection_eq_of_target_equiv {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] (x : M) (hB : Function.Surjective (B x))
    (d : D x ≃L[ℝ] W') :
    bundleMetricProjection g W B x =
      metricKernelProjection (bundleMetricFlat g x) (d.toContinuousLinearMap.comp (B x)) := by
  ext v
  apply metricKernelProjection_unique (bundleMetricFlat g x) (g.pos x) _
    (d.surjective.comp hB)
  · change d (B x (bundleMetricProjection g W B x v)) = 0
    rw [show B x (bundleMetricProjection g W B x v) = 0 from bundleMetricProjection_mem g W B x hB v, map_zero]
  · intro q hq
    change d (B x q) = 0 at hq
    exact bundleMetricProjection_orthogonal g W B x v q (d.map_eq_zero_iff.mp hq)


private def projectionSourceFrame (i x : M) : F x ≃L[ℝ] S := by
  classical
  exact if h : x ∈ (trivializationAt S F i).baseSet then
    (trivializationAt S F i).continuousLinearEquivAt ℝ x h
  else (trivializationAt S F x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt S F x)

private def projectionChartFlat (i x : M) : S ≃L[ℝ] StrongDual ℝ S :=
  let e := projectionSourceFrame (S := S) (F := F) i x
  (e.symm.trans (bundleMetricFlat g x)).trans (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

private theorem projectionChartFlat_eval (i x : M) (v w : F x) :
    projectionChartFlat g i x (projectionSourceFrame (S := S) (F := F) i x v) (projectionSourceFrame (S := S) (F := F) i x w) =
      bundleMetricFlat g x v w := by
  simp [projectionChartFlat]

private theorem projectionChartFlat_inCoordinates (i x : M) (hx : x ∈ (trivializationAt S F i).baseSet) :
    (projectionChartFlat g i x).toContinuousLinearMap = ContinuousLinearMap.inCoordinates S F
      (StrongDual ℝ S) (fun y => StrongDual ℝ (F y)) i x i x (bundleMetricFlat g x).toContinuousLinearMap := by
  ext v w
  calc
    _ = bundleMetricFlat g x ((trivializationAt S F i).symm x v) ((trivializationAt S F i).symm x w) := by
      simp [projectionChartFlat, projectionSourceFrame, hx]
    _ = _ := by
      symm
      simpa using (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
        (ϕ := (bundleMetricFlat g x).toContinuousLinearMap) (v := v) (w := w) hx hx (Set.mem_univ x))

private abbrev projectedChartRow (i x : M) : S →L[ℝ] W :=
  ContinuousLinearMap.inCoordinates S F W D i x i x (B x)

private theorem bundleMetricProjection_inCoordinates (i x : M) (he : x ∈ (trivializationAt S F i).baseSet)
    (hd : x ∈ (trivializationAt W D i).baseSet) (hs : Function.Surjective (B x)) :
    ContinuousLinearMap.inCoordinates S F S F i x i x (bundleMetricProjection g W B x) =
      metricKernelProjection (projectionChartFlat g i x) (projectedChartRow (S := S) W B i x) := by
  let e := (trivializationAt S F i).continuousLinearEquivAt ℝ x he
  let d := (trivializationAt W D i).continuousLinearEquivAt ℝ x hd
  let c := projectionTargetFrame (D := D) W x
  have hFrame : projectionSourceFrame (S := S) (F := F) i x = e := by simp [projectionSourceFrame, he, e]
  have hForm (v w : F x) : projectionChartFlat g i x (e v) (e w) = bundleMetricFlat g x v w := by
    simpa only [hFrame] using projectionChartFlat_eval g i x v w
  have hpos (v : S) (hv : v ≠ 0) : 0 < projectionChartFlat g i x v v := by
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [hForm]
    exact g.pos x w (e.map_ne_zero_iff.mp hv)
  have hrow (v : F x) : projectedChartRow (S := S) W B i x (e v) = d (B x v) := by
    rw [projectedChartRow, ContinuousLinearMap.inCoordinates_eq he hd]
    change d (B x (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hrowSurj : Function.Surjective (projectedChartRow (S := S) W B i x) := by
    intro y
    obtain ⟨z, rfl⟩ := d.surjective y
    obtain ⟨v, rfl⟩ := hs z
    exact ⟨e v, hrow v⟩
  rw [ContinuousLinearMap.inCoordinates_eq he he]
  ext v
  obtain ⟨q, rfl⟩ := e.surjective v
  change e (bundleMetricProjection g W B x (e.symm (e q))) = _
  rw [e.symm_apply_apply]
  refine metricKernelProjection_change (bundleMetricFlat g x) (projectionChartFlat g i x)
    (g.pos x) hpos (bundleRowModel W B x) (projectedChartRow (S := S) W B i x)
    (c.surjective.comp hs) hrowSurj e (c.symm.trans d) hForm ?_ q
  intro z
  rw [hrow]
  change d (B x z) = d (c.symm (c (B x z)))
  rw [c.symm_apply_apply]

/-- A smooth surjective row between the two actual bundles gives a smooth
endomorphism of its source, projecting orthogonally for the given metric. -/
theorem contMDiff_bundleMetricProjection [ContMDiffVectorBundle ∞ S F I] [ContMDiffVectorBundle ∞ W D I]
    (hB : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] W) x (B x))) (hs : ∀ x, Function.Surjective (B x)) :
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] S) x (bundleMetricProjection g W B x)) := by
  intro i
  let e := trivializationAt S F i
  let d := trivializationAt W D i
  let s := e.baseSet ∩ d.baseSet
  have hi : i ∈ s := ⟨mem_baseSet_trivializationAt S F i, mem_baseSet_trivializationAt W D i⟩
  have hOpen : IsOpen s := e.open_baseSet.inter d.open_baseSet
  let ah := trivializationAt (S →L[ℝ] StrongDual ℝ S) (fun x => F x →L[ℝ] StrongDual ℝ (F x)) i
  let bh := trivializationAt (S →L[ℝ] W) (fun x => F x →L[ℝ] D x) i
  have haDom : s ⊆ ah.baseSet := by
    intro x hx
    change x ∈ e.baseSet ∩ (e.baseSet ∩ Set.univ)
    exact ⟨hx.1, hx.1, Set.mem_univ x⟩
  have hA : ContMDiffOn I 𝓘(ℝ, S →L[ℝ] StrongDual ℝ S) ∞
      (fun x => (projectionChartFlat g i x).toContinuousLinearMap) s := by
    letI : ∀ y : M, ContinuousAdd (StrongDual ℝ (F y)) :=
      fun y => inferInstanceAs (ContinuousAdd (F y →L[ℝ] ℝ))
    letI : ∀ y : M, ContinuousSMul ℝ (StrongDual ℝ (F y)) :=
      fun y => inferInstanceAs (ContinuousSMul ℝ (F y →L[ℝ] ℝ))
    have h := (ah.contMDiffOn_section_iff ah.open_baseSet (Subset.rfl)).mp (contMDiff_bundleMetricFlat g).contMDiffOn
    apply (h.mono haDom).congr
    intro x hx
    exact projectionChartFlat_inCoordinates g i x hx.1
  have hr : ContMDiffOn I 𝓘(ℝ, S →L[ℝ] W) ∞ (projectedChartRow (S := S) W B i) s :=
    (bh.contMDiffOn_section_iff bh.open_baseSet (Subset.rfl)).mp hB.contMDiffOn
  have hp (x : M) (_ : x ∈ s) (v : S) (hv : v ≠ 0) : 0 < projectionChartFlat g i x v v := by
    let j := projectionSourceFrame (S := S) (F := F) i x
    obtain ⟨q, rfl⟩ := j.surjective v
    rw [show projectionChartFlat g i x (j q) (j q) = bundleMetricFlat g x q q from projectionChartFlat_eval g i x q q]
    exact g.pos x q (j.map_ne_zero_iff.mp hv)
  have hs' (x : M) (hx : x ∈ s) : Function.Surjective (projectedChartRow (S := S) W B i x) := by
    rw [projectedChartRow, ContinuousLinearMap.inCoordinates_eq hx.1 hx.2]
    exact (d.continuousLinearEquivAt ℝ x hx.2).surjective.comp ((hs x).comp (e.continuousLinearEquivAt ℝ x hx.1).symm.surjective)
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  letI : CompleteSpace S := FiniteDimensional.complete ℝ S
  have hP := contMDiffOn_metricKernelProjection (projectionChartFlat g i) (projectedChartRow (S := S) W B i) hA hr hp hs'
  apply (hP.contMDiffAt (hOpen.mem_nhds hi)).congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hi] with x hx
  exact bundleMetricProjection_inCoordinates g W B i x hx.1 hx.2 (hs x)

section Pullback

variable {X EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [ContMDiffVectorBundle ∞ S F I] (f : ContMDiffMap IX I X M ∞)

private local instance parameterSourceNormed (a : X → M) (x : X) :
    NormedAddCommGroup ((a *ᵖ F) x) := inferInstanceAs (NormedAddCommGroup (F (a x)))

private local instance parameterSourceSpace (a : X → M) (x : X) :
    NormedSpace ℝ ((a *ᵖ F) x) := inferInstanceAs (NormedSpace ℝ (F (a x)))

private local instance parameterTargetGroup (a : X → M) (x : X) :
    AddCommGroup ((a *ᵖ D) x) := inferInstanceAs (AddCommGroup (D (a x)))

private local instance parameterTargetAdd (a : X → M) (x : X) :
    IsTopologicalAddGroup ((a *ᵖ D) x) := inferInstanceAs (IsTopologicalAddGroup (D (a x)))

private local instance parameterTargetSMul (a : X → M) (x : X) :
    ContinuousSMul ℝ ((a *ᵖ D) x) := inferInstanceAs (ContinuousSMul ℝ (D (a x)))

private local instance parameterSourceBundle : FiberBundle S ((f : X → M) *ᵖ F) :=
  FiberBundle.pullback (B' := X) (F := S) (E := F) f

private local instance parameterSourceVectorBundle : VectorBundle ℝ S ((f : X → M) *ᵖ F) :=
  VectorBundle.pullback (B' := X) (𝕜 := ℝ) (F := S) (E := F) f

set_option backward.isDefEq.respectTransparency false in
/-- If the row is itself pulled back, its metric projection is the original
projection evaluated at the material point. Rows varying independently with
the new parameters are covered directly by `contMDiff_bundleMetricProjection`. -/
theorem bundleMetricProjection_pullback (x : X) (hs : Function.Surjective (B (f x))) :
    bundleMetricProjection (pullbackRiemannianMetric g f) W (D := (f : X → M) *ᵖ D)
      (fun y => B (f y)) x = bundleMetricProjection g W B (f x) := by
  ext v
  symm
  apply bundleMetricProjection_unique (pullbackRiemannianMetric g f) W (D := (f : X → M) *ᵖ D)
    (fun y => B (f y)) x hs v
  · exact bundleMetricProjection_mem g W B (f x) hs v
  · intro q hq
    exact bundleMetricProjection_orthogonal g W B (f x) v q hq

/-- Reparameterizing a smooth Hom section gives a smooth section of the Hom
between the actual pullback bundles, with identical fiberwise operators. -/
theorem contMDiff_pullback_bundle_row
    (hB : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
      (fun y => TotalSpace.mk' (S →L[ℝ] W) y (B y))) :
    ContMDiff IX (IX.prod 𝓘(ℝ, S →L[ℝ] W)) ∞ (fun x =>
      TotalSpace.mk' (S →L[ℝ] W)
        (E := fun y => ((f : X → M) *ᵖ F) y →L[ℝ] ((f : X → M) *ᵖ D) y) x (B (f x))) := by
  intro i
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  let e := trivializationAt S F (f i)
  let d := trivializationAt W D (f i)
  have he : f i ∈ e.baseSet := mem_baseSet_trivializationAt S F (f i)
  have hd : f i ∈ d.baseSet := mem_baseSet_trivializationAt W D (f i)
  have h := ((contMDiffAt_hom_bundle _).mp (hB (f i))).2
  apply (h.comp i (f.contMDiff i)).congr_of_eventuallyEq
  filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (d.open_baseSet.mem_nhds hd)] with x hx hy
  have hxe : x ∈ (trivializationAt S ((f : X → M) *ᵖ F) i).baseSet := hx
  have hxd : x ∈ (trivializationAt W ((f : X → M) *ᵖ D) i).baseSet := hy
  change ContinuousLinearMap.inCoordinates S ((f : X → M) *ᵖ F) W ((f : X → M) *ᵖ D) i x i x (B (f x)) =
    ContinuousLinearMap.inCoordinates S F W D (f i) (f x) (f i) (f x) (B (f x))
  let B' : (y : X) → ((f : X → M) *ᵖ F) y →L[ℝ] ((f : X → M) *ᵖ D) y := fun y => B (f y)
  erw [ContinuousLinearMap.inCoordinates_eq (ϕ := B' x) hxe hxd,
    ContinuousLinearMap.inCoordinates_eq (ϕ := B (f x)) hx hy]
  ext u
  change (d ⟨f x, B (f x) ((e.pullback f).symm x u)⟩).2 =
    (d ⟨f x, B (f x) (e.symm (f x) u)⟩).2
  rw [(e.pullback f).symm_apply hxe]
  rfl

end Pullback

end CriticalEmbedding.Phase1
