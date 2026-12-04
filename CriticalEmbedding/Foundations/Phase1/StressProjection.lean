import CriticalEmbedding.Foundations.Phase1.StressDual
import CriticalEmbedding.Foundations.Phase1.MetricProjection

/-! # Orthogonal projection for an actual row on the stress bundle

The target model of the row is used in a chart. Its fibers need only be
topological vector spaces. Orthogonality on stresses always uses the supplied
tangent metric via its induced Riesz map.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff TensorProduct Topology
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance stressProjRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance stressProjSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance projFiberNormed (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance projFiberSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance projFiberFinite (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

private local instance stressProjSmooth : (stressBundleCore I M).IsContMDiff I ∞ :=
  stressBundleCore_isContMDiff I M

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {D : M → Type*} [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)] [∀ x, TopologicalSpace (D x)]
  [∀ x, IsTopologicalAddGroup (D x)] [∀ x, ContinuousSMul ℝ (D x)]
  [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]
  (B : (x : M) → (stressBundleCore I M).Fiber x →L[ℝ] D x)

private def targetFrame (x : M) : D x ≃L[ℝ] W :=
  (trivializationAt W D x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt W D x)

private def stressRowModel (x : M) : (stressBundleCore I M).Fiber x →L[ℝ] W :=
  (targetFrame (D := D) W x).toContinuousLinearMap.comp (B x)

/-- The metric projection to the kernel of the actual row, represented on its original stress fiber. -/
def stressKernelProjection (x : M) : (stressBundleCore I M).Fiber x →L[ℝ] (stressBundleCore I M).Fiber x :=
  metricKernelProjection (stressMetricFlat g x) (stressRowModel W B x)

theorem stressKernelProjection_mem (x : M) (hs : Function.Surjective (B x)) (v : (stressBundleCore I M).Fiber x) :
    stressKernelProjection g W B x v ∈ (B x).ker := by
  change B x (stressKernelProjection g W B x v) = 0
  apply (targetFrame (D := D) W x).injective
  rw [map_zero]
  exact metricKernelProjection_mem (stressMetricFlat g x) (stressMetricForm_pos g x) (stressRowModel W B x)
    ((targetFrame (D := D) W x).surjective.comp hs) v

theorem stressKernelProjection_orthogonal (x : M) (v q : (stressBundleCore I M).Fiber x) (hq : q ∈ (B x).ker) :
    stressMetricForm g x (v - stressKernelProjection g W B x v) q = 0 := by
  apply metricKernelProjection_orthogonal (stressMetricFlat g x) (stressRowModel W B x) v q
  change (targetFrame (D := D) W x) ((B x) q) = 0
  rw [show B x q = 0 from hq, map_zero]

theorem stressKernelProjection_of_mem (x : M) (q : (stressBundleCore I M).Fiber x) (hq : q ∈ (B x).ker) :
    stressKernelProjection g W B x q = q := by
  apply metricKernelProjection_of_mem
  change (targetFrame (D := D) W x) ((B x) q) = 0
  rw [show B x q = 0 from hq, map_zero]

theorem stressKernelProjection_range (x : M) (hs : Function.Surjective (B x)) :
    (stressKernelProjection g W B x).range = (B x).ker := by
  ext v
  constructor
  · rintro ⟨q, rfl⟩
    exact stressKernelProjection_mem g W B x hs q
  · intro hv
    exact ⟨v, stressKernelProjection_of_mem g W B x v hv⟩

theorem stressKernelProjection_comp_self (x : M) (hs : Function.Surjective (B x)) :
    (stressKernelProjection g W B x).comp (stressKernelProjection g W B x) = stressKernelProjection g W B x := by
  ext v
  exact stressKernelProjection_of_mem g W B x _ (stressKernelProjection_mem g W B x hs v)

theorem row_comp_stressKernelProjection (x : M) (hs : Function.Surjective (B x)) :
    (B x).comp (stressKernelProjection g W B x) = 0 := by
  ext v
  exact stressKernelProjection_mem g W B x hs v

/-- The projection is self-adjoint for the actual stress form induced by the supplied metric. -/
theorem stressKernelProjection_selfAdjoint (x : M) (hs : Function.Surjective (B x))
    (q r : (stressBundleCore I M).Fiber x) :
    stressMetricForm g x (stressKernelProjection g W B x q) r =
      stressMetricForm g x q (stressKernelProjection g W B x r) := by
  let P := stressKernelProjection g W B x
  have h (a b : (stressBundleCore I M).Fiber x) :
      stressMetricForm g x a (P b) = stressMetricForm g x (P a) (P b) := by
    apply sub_eq_zero.mp
    simpa only [map_sub (stressMetricForm g x), LinearMap.sub_apply] using
      stressKernelProjection_orthogonal g W B x a (P b) (stressKernelProjection_mem g W B x hs b)
  calc
    _ = stressMetricForm g x r (P q) := stressMetricForm_symm g x (P q) r
    _ = stressMetricForm g x (P r) (P q) := h r q
    _ = stressMetricForm g x (P q) (P r) := stressMetricForm_symm g x (P r) (P q)
    _ = _ := (h q r).symm

/-- Riesz conjugates the stress projection to its transpose on continuous covectors. -/
theorem stressMetricFlat_stressKernelProjection (x : M) (hs : Function.Surjective (B x)) :
    (stressMetricFlat g x).toContinuousLinearMap.comp (stressKernelProjection g W B x) =
      (metricRowTranspose (stressKernelProjection g W B x)).comp (stressMetricFlat g x).toContinuousLinearMap := by
  ext q r
  exact stressKernelProjection_selfAdjoint g W B x hs q r

/-- Every linear target frame gives exactly the same operator on the stress fiber.
The frame may take values in a different finite-dimensional model space. -/
theorem stressKernelProjection_eq_of_target_equiv {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] (x : M) (hB : Function.Surjective (B x))
    (d : D x ≃L[ℝ] W') :
    stressKernelProjection g W B x =
      metricKernelProjection (stressMetricFlat g x) (d.toContinuousLinearMap.comp (B x)) := by
  ext v
  apply metricKernelProjection_unique (stressMetricFlat g x) (stressMetricForm_pos g x) _
    (d.surjective.comp hB)
  · change d (B x (stressKernelProjection g W B x v)) = 0
    rw [show B x (stressKernelProjection g W B x v) = 0 from stressKernelProjection_mem g W B x hB v, map_zero]
  · intro q hq
    change d (B x q) = 0 at hq
    exact stressKernelProjection_orthogonal g W B x v q (d.map_eq_zero_iff.mp hq)

local notation "S" => SymmetricSquare E
local notation "C" => VectorBundleCore.Fiber (stressBundleCore I M)

private def stressChartFrame (i x : M) : C x ≃L[ℝ] S := by
  classical
  exact if h : x ∈ (trivializationAt S C i).baseSet then
    (trivializationAt S C i).continuousLinearEquivAt ℝ x h
  else (trivializationAt S C x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt S C x)

private def stressChartFlat (i x : M) : S ≃L[ℝ] StrongDual ℝ S :=
  let e := stressChartFrame (I := I) i x
  (e.symm.trans (stressMetricFlat g x)).trans (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

private theorem stressChartFlat_eval (i x : M) (v w : C x) :
    stressChartFlat g i x (stressChartFrame (I := I) i x v) (stressChartFrame (I := I) i x w) =
      stressMetricFlat g x v w := by
  simp [stressChartFlat]

private theorem stressChartFlat_inCoordinates (i x : M) (hx : x ∈ (trivializationAt S C i).baseSet) :
    (stressChartFlat g i x).toContinuousLinearMap = ContinuousLinearMap.inCoordinates S C
      (StrongDual ℝ S) (fun y => StrongDual ℝ (C y)) i x i x (stressMetricFlat g x).toContinuousLinearMap := by
  ext v w
  calc
    _ = stressMetricFlat g x ((trivializationAt S C i).symm x v) ((trivializationAt S C i).symm x w) := by
      simp [stressChartFlat, stressChartFrame, hx]
    _ = _ := by
      symm
      simpa using (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
        (ϕ := (stressMetricFlat g x).toContinuousLinearMap) (v := v) (w := w) hx hx (Set.mem_univ x))

private abbrev projectedChartRow (i x : M) : S →L[ℝ] W :=
  ContinuousLinearMap.inCoordinates S C W D i x i x (B x)

private theorem stressProjection_chart (i x : M) (he : x ∈ (trivializationAt S C i).baseSet)
    (hd : x ∈ (trivializationAt W D i).baseSet) (hs : Function.Surjective (B x)) :
    ContinuousLinearMap.inCoordinates S C S C i x i x (stressKernelProjection g W B x) =
      metricKernelProjection (stressChartFlat g i x) (projectedChartRow W B i x) := by
  let e := (trivializationAt S C i).continuousLinearEquivAt ℝ x he
  let d := (trivializationAt W D i).continuousLinearEquivAt ℝ x hd
  let c := targetFrame (D := D) W x
  have hFrame : stressChartFrame (I := I) i x = e := by simp [stressChartFrame, he, e]
  have hForm (v w : C x) : stressChartFlat g i x (e v) (e w) = stressMetricFlat g x v w := by
    simpa only [hFrame] using stressChartFlat_eval g i x v w
  have hpos (v : S) (hv : v ≠ 0) : 0 < stressChartFlat g i x v v := by
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [hForm]
    exact stressMetricForm_pos g x w (e.map_ne_zero_iff.mp hv)
  have hrow (v : C x) : projectedChartRow W B i x (e v) = d (B x v) := by
    rw [projectedChartRow, ContinuousLinearMap.inCoordinates_eq he hd]
    change d (B x (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hrowSurj : Function.Surjective (projectedChartRow W B i x) := by
    intro y
    obtain ⟨z, rfl⟩ := d.surjective y
    obtain ⟨v, rfl⟩ := hs z
    exact ⟨e v, hrow v⟩
  rw [ContinuousLinearMap.inCoordinates_eq he he]
  ext v
  obtain ⟨q, rfl⟩ := e.surjective v
  change e (stressKernelProjection g W B x (e.symm (e q))) = _
  rw [e.symm_apply_apply]
  refine metricKernelProjection_change (stressMetricFlat g x) (stressChartFlat g i x)
    (stressMetricForm_pos g x) hpos (stressRowModel W B x) (projectedChartRow W B i x)
    (c.surjective.comp hs) hrowSurj e (c.symm.trans d) hForm ?_ q
  intro z
  rw [hrow]
  change d (B x z) = d (c.symm (c (B x z)))
  rw [c.symm_apply_apply]

/-- Arbitrary smooth surjective rows over the actual stress bundle have a smooth
kernel projection with respect to the original prescribed metric, also for a nontrivial row target. -/
theorem contMDiff_stressKernelProjection [ContMDiffVectorBundle ∞ W D I]
    (hB : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] W) x (B x))) (hs : ∀ x, Function.Surjective (B x)) :
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] S) x (stressKernelProjection g W B x)) := by
  intro i
  let e := trivializationAt S C i
  let d := trivializationAt W D i
  let s := e.baseSet ∩ d.baseSet
  have hi : i ∈ s := ⟨mem_baseSet_trivializationAt S C i, mem_baseSet_trivializationAt W D i⟩
  have hOpen : IsOpen s := e.open_baseSet.inter d.open_baseSet
  let ah := trivializationAt (S →L[ℝ] StrongDual ℝ S) (fun x => C x →L[ℝ] StrongDual ℝ (C x)) i
  let bh := trivializationAt (S →L[ℝ] W) (fun x => C x →L[ℝ] D x) i
  have haDom : s ⊆ ah.baseSet := by
    intro x hx
    change x ∈ e.baseSet ∩ (e.baseSet ∩ Set.univ)
    exact ⟨hx.1, hx.1, Set.mem_univ x⟩
  have hA : ContMDiffOn I 𝓘(ℝ, S →L[ℝ] StrongDual ℝ S) ∞
      (fun x => (stressChartFlat g i x).toContinuousLinearMap) s := by
    letI : ∀ y : M, ContinuousAdd (StrongDual ℝ (C y)) := fun _ =>
      inferInstanceAs (ContinuousAdd (StrongDual ℝ S))
    letI : ∀ y : M, ContinuousSMul ℝ (StrongDual ℝ (C y)) := fun _ =>
      inferInstanceAs (ContinuousSMul ℝ (StrongDual ℝ S))
    have h := (ah.contMDiffOn_section_iff ah.open_baseSet (Subset.rfl)).mp (contMDiff_stressMetricFlat g).contMDiffOn
    apply (h.mono haDom).congr
    intro x hx
    exact stressChartFlat_inCoordinates g i x hx.1
  have hr : ContMDiffOn I 𝓘(ℝ, S →L[ℝ] W) ∞ (projectedChartRow W B i) s :=
    (bh.contMDiffOn_section_iff bh.open_baseSet (Subset.rfl)).mp hB.contMDiffOn
  have hp (x : M) (_ : x ∈ s) (v : S) (hv : v ≠ 0) : 0 < stressChartFlat g i x v v := by
    let j := stressChartFrame (I := I) i x
    obtain ⟨q, rfl⟩ := j.surjective v
    rw [show stressChartFlat g i x (j q) (j q) = stressMetricFlat g x q q from stressChartFlat_eval g i x q q]
    exact stressMetricForm_pos g x q (j.map_ne_zero_iff.mp hv)
  have hs' (x : M) (hx : x ∈ s) : Function.Surjective (projectedChartRow W B i x) := by
    rw [projectedChartRow, ContinuousLinearMap.inCoordinates_eq hx.1 hx.2]
    exact (d.continuousLinearEquivAt ℝ x hx.2).surjective.comp ((hs x).comp (e.continuousLinearEquivAt ℝ x hx.1).symm.surjective)
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  have hP := contMDiffOn_metricKernelProjection (stressChartFlat g i) (projectedChartRow W B i) hA hr hp hs'
  apply (hP.contMDiffAt (hOpen.mem_nhds hi)).congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds hi] with x hx
  exact stressProjection_chart g W B i x hx.1 hx.2 (hs x)

end CriticalEmbedding.Phase1
