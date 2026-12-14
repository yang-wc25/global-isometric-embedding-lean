import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! Coordinates of the full stress and the actual tangent on a preferred
chart. Both bundles are transported over the same point of the overlap.
A single compact set pays for every one of the finitely many slots. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter Topology GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open Continuation Stress
open scoped Classical ContDiff BigOperators TensorProduct InnerProductSpace Bundle Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

local notation "SF₁" => SymmetricSquare Model
local notation:max "TrS" c:arg => trivializationAt SF₁ (fun x : M => Old x) c
local notation:max "TrV" c:arg => trivializationAt Model (TangentSpace IM) c

theorem spectral_stress_base {c x : M} (hx : x∈(extChartAt IM c).source) : x∈(TrS c).baseSet := by
  change x∈(chartAt Model c).source
  simpa only [extChartAt_source] using hx

private theorem spectral_tangent_base {c x : M} (hx : x∈(extChartAt IM c).source) : x∈(TrV c).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx

private theorem spectral_tangent_trivialization {c x : M} (hx : x∈(extChartAt IM c).source) (v : TangentSpace IM x) :
    (chart_tangent_equiv hx).choose v=(TrV c).continuousLinearEquivAt ℝ x (spectral_tangent_base hx) v := by
  let t := TrV c
  have ordinary : x∈(chartAt Model c).source := by simpa only [extChartAt_source] using hx
  have eq : t.continuousLinearMapAt ℝ x=mvfderiv IM (extChartAt IM c) x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (I:=IM) ordinary).trans
      (ContinuousLinearMap.ext fun _ => rfl)
  calc
    _ = mvfderiv IM (extChartAt IM c) x v := DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec v
    _ = t.continuousLinearMapAt ℝ x v := DFunLike.congr_fun eq.symm v
    _ = _ := DFunLike.congr_fun
      (t.coe_continuousLinearEquivAt_eq' (R:=ℝ) (spectral_tangent_base hx)).symm v

theorem spectral_tangent_change {a c x : M} (ha : x∈(extChartAt IM a).source) (hc : x∈(extChartAt IM c).source)
    (v : TangentSpace IM x) :
    (chart_tangent_equiv hc).choose v=(TrV a).coordChangeL ℝ (TrV c) x ((chart_tangent_equiv ha).choose v) := by
  let ta := (TrV a).continuousLinearEquivAt ℝ x (spectral_tangent_base ha)
  let tc := (TrV c).continuousLinearEquivAt ℝ x (spectral_tangent_base hc)
  have eq : (TrV a).coordChangeL ℝ (TrV c) x (ta v) = tc (ta.symm (ta v)) :=
    DFunLike.congr_fun (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrV a) (TrV c)
      ⟨spectral_tangent_base ha,spectral_tangent_base hc⟩).symm (ta v)
  rw [spectral_tangent_trivialization ha,spectral_tangent_trivialization hc]
  change tc v = (TrV a).coordChangeL ℝ (TrV c) x (ta v)
  rw [eq,ta.symm_apply_apply]

/-- Convert the original primitive array at the anchor to the actual
model of the stress trivialization, without choosing a frame at the point. -/
def spectralAnchorMap (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (a : M) : Primitives →L[ℝ] SF₁ :=
  let src : StressCoordinateModel n ≃L[ℝ] Primitives := modelPrimitiveCoordinates (I := IM) b a
  let dst : SF₁ ≃L[ℝ] StressCoordinateModel n := NativeStress.coordinateEquiv b
  dst.symm.toContinuousLinearMap.comp src.symm.toContinuousLinearMap

theorem spectralAnchorMap_original (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {a x : M} (ha : x∈(extChartAt IM a).source)
    (Q : Old x) : spectralAnchorMap b a (originalStressCoordinates (I := IM) b ha Q) =
      (TrS a).continuousLinearEquivAt ℝ x (spectral_stress_base ha) Q := by
  let src := (TrS a).continuousLinearEquivAt ℝ x (spectral_stress_base ha)
  let v := (modelPrimitiveCoordinates (I := IM) b a).symm (originalStressCoordinates (I := IM) b ha Q)
  have read := modelPrimitiveCoordinates_original (I := IM) b ha v
  have recovered : (modelPrimitiveCoordinates (I := IM) b a) v =
      originalStressCoordinates (I := IM) b ha Q :=
    (modelPrimitiveCoordinates (I := IM) b a).apply_symm_apply _
  change spectralAnchorMap b a (originalStressCoordinates (I := IM) b ha Q) = src Q
  apply src.symm.injective
  rw [src.symm_apply_apply]
  apply (originalStressCoordinates (I := IM) b ha).injective
  exact read.symm.trans recovered

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The recipient uses its own fixed material coordinates on its entire chart. -/
def spectralRecipientMap (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (j : H ≃ₗ[ℝ] SF₁) (c : M) : SF₁ →L[ℝ] H :=
  let src : SF₁ ≃L[ℝ] StressCoordinateModel n := NativeStress.coordinateEquiv b
  let dst : StressCoordinateModel n ≃ₗ[ℝ] H := chartMaterialStressFrame j b c
  dst.toContinuousLinearEquiv.toContinuousLinearMap.comp src.toContinuousLinearMap

theorem spectralRecipientMap_original (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (j : H ≃ₗ[ℝ] SF₁) {c x : M}
    (hc : x∈(extChartAt IM c).source) (Q : Old x) :
    originalChartTensorEquiv j hc Q =
      spectralRecipientMap b j c ((TrS c).continuousLinearEquivAt ℝ x (spectral_stress_base hc) Q) := by
  let dst := (TrS c).continuousLinearEquivAt ℝ x (spectral_stress_base hc)
  let e := NativeStress.coordinateEquiv b
  have eq : dst.symm (e.symm (e (dst Q))) = Q := by
    rw [e.symm_apply_apply,dst.symm_apply_apply]
  exact (congrArg (originalChartTensorEquiv j hc) eq.symm).trans
    (chartMaterialStressFrame_original j b hc (e (dst Q)))

theorem spectral_stress_change (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (j : H ≃ₗ[ℝ] SF₁) {a c x : M}
    (ha : x∈(extChartAt IM a).source) (hc : x∈(extChartAt IM c).source) (Q : Old x)
    {u : Primitives} (given : u = originalStressCoordinates (I := IM) b ha Q) :
    originalChartTensorEquiv j hc Q =
      spectralRecipientMap b j c ((TrS a).coordChangeL ℝ (TrS c) x (spectralAnchorMap b a u)) := by
  let src := (TrS a).continuousLinearEquivAt ℝ x (spectral_stress_base ha)
  let dst := (TrS c).continuousLinearEquivAt ℝ x (spectral_stress_base hc)
  have changeAt : (TrS a).coordChangeL ℝ (TrS c) x (src Q) = dst (src.symm (src Q)) :=
    DFunLike.congr_fun (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R := ℝ)
      (TrS a) (TrS c) ⟨spectral_stress_base ha,spectral_stress_base hc⟩).symm (src Q)
  rw [spectralRecipientMap_original b j hc,given,spectralAnchorMap_original b ha]
  exact congrArg (spectralRecipientMap b j c) (changeAt.trans
    (congrArg dst (src.symm_apply_apply Q))).symm

/-- The first sum includes both right slots. The second uses all left
slots. An empty overlap admits the same positive price convention. -/
private theorem compact_chart_cost {X V H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
    {m r : ℕ} {A : Set X} (ca : IsCompact A)
    (dv : X → V →L[ℝ] V) (cv : ContinuousOn dv A)
    (tv : Fin r → Fin m → X → V) (ctv : ∀ ν i, Continuous (tv ν i))
    (stress : Fin m → X → H) (cs : ∀ i, ContinuousOn (stress i) A) :
    ∃ G > 0, ∀ w ∈ A,
      (∑ ν, ∑ i, ‖dv w (tv ν i w)‖) * (∑ i, ‖stress i w‖) ≤ G := by
  let cost (w : X) := (∑ ν, ∑ i, ‖dv w (tv ν i w)‖) * (∑ i, ‖stress i w‖)
  have cont : ContinuousOn cost A :=
    (continuousOn_finsetSum _ (fun ν _ => continuousOn_finsetSum _ (fun i _ =>
      (cv.clm_apply (ctv ν i).continuousOn).norm))).mul
      (continuousOn_finsetSum _ (fun i _ => (cs i).norm))
  obtain ⟨G, paid⟩ := ca.bddAbove_image cont
  refine ⟨max G 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro w hw
  exact (paid ⟨w, hw, rfl⟩).trans (le_max_left _ _)

/-- On a compact parameter space only the transition operators and their
evaluations on the two continuous arrays enter the common overlap price. -/
theorem compact_chart_overlap (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m r : ℕ} (anchor c : M) (foot : X → M) (cf : Continuous foot)
    (inside : ∀ w,(foot w)∈(extChartAt IM anchor).source)
    (D₀ : Set M) (compactD : IsCompact D₀) (inChart : D₀⊆(extChartAt IM c).source)
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model)
    (tv : Fin r → Fin m → X → Model) (ctv : ∀ ν i, Continuous (tv ν i))
    (u : Fin m → X → Primitives) (cu : ∀ i, Continuous (u i)) :
    ∃ G > 0, ∀ w,foot w∈D₀ →
      (∑ ν, ∑ i, ‖(TrV anchor).coordChangeL ℝ (TrV c) (foot w) (tv ν i w)‖) *
        (∑ i, ‖spectralRecipientMap b tensor c
          ((TrS anchor).coordChangeL ℝ (TrS c) (foot w) (spectralAnchorMap b anchor (u i w)))‖) ≤ G := by
  let A₀ := foot ⁻¹' D₀
  have compA : IsCompact A₀ := (compactD.isClosed.preimage cf).isCompact
  let t₀ := trivializationAt Model (TangentSpace IM) anchor
  let t₁ := trivializationAt Model (TangentSpace IM) c
  let s₀ := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) anchor
  let s₁ := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let dv (w : X) : Model →L[ℝ] Model := t₀.coordChangeL ℝ t₁ (foot w)
  let dt (w : X) : SymmetricSquare Model →L[ℝ] SymmetricSquare Model := s₀.coordChangeL ℝ s₁ (foot w)
  have cv : ContinuousOn dv A₀ :=
    (continuousOn_coordChange (R:=ℝ) t₀ t₁).comp cf.continuousOn
      (fun w hw => ⟨spectral_tangent_base (inside w),spectral_tangent_base (inChart hw)⟩)
  have cs : ContinuousOn dt A₀ :=
    (continuousOn_coordChange (R:=ℝ) s₀ s₁).comp cf.continuousOn
      (fun w hw => ⟨spectral_stress_base (inside w),spectral_stress_base (inChart hw)⟩)
  let castStress := spectralRecipientMap b tensor c
  let read := spectralAnchorMap b anchor
  let stress (i : Fin m) (w : X) := castStress (dt w (read (u i w)))
  have cstress (i : Fin m) : ContinuousOn (stress i) A₀ :=
    castStress.continuous.comp_continuousOn (cs.clm_apply ((read.continuous.comp (cu i)).continuousOn))
  obtain ⟨G,hG,paid⟩ := compact_chart_cost compA dv cv tv ctv stress cstress
  exact ⟨G,hG,paid⟩

#print axioms spectral_stress_base
#print axioms spectral_tangent_change
#print axioms spectralAnchorMap_original
#print axioms spectralRecipientMap_original
#print axioms spectral_stress_change
#print axioms compact_chart_overlap

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
