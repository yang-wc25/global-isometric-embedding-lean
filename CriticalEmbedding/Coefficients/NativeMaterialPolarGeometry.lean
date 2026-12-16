import CriticalEmbedding.Coefficients.NativeNominalStressCoordinates
import CriticalEmbedding.Coefficients.NativeMovingCubicFrame
import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns

/-! # Polar contractions on a compact overlap of material charts

The source chart fixes both the primitive coordinates and the covectors.
The target chart measures the two resulting arrays. Its price depends on
these continuous coordinate data before choosing representatives in the
original stress fibers. -/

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

section PrimitiveTransport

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

theorem spectral_stress_change_from_primitives (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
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

end PrimitiveTransport

local notation "Cov" => (Model →L[ℝ] ℝ)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

/-- Polarizing the original stress after reading its primitive entries
amounts to pulling both covectors back through the same source chart. -/
theorem material_primitive_polar {a x : M} (ha : x∈(extChartAt IM a).source)
    (Q : Old x) {U : Primitives} (given : U = originalStressCoordinates (I:=IM) b ha Q)
    (u v : Cov) :
    let e := (chart_tangent_equiv ha).choose
    materialPencilRead b U u v =
      HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q
        (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) := by
  intro e
  have cov (t : Cov) : (materialCoframe (I:=IM) b ha).equivFun (t.comp e.toContinuousLinearMap) =
      (modelCotangentBasis b).equivFun t := by
    funext i
    rw [modelCotangentBasis_apply]
    change (materialCoframe (I:=IM) b ha).repr _ i = _
    rw [materialCoframe_repr]
    change t (e (e.symm (b i))) = _
    rw [e.apply_symm_apply]
  have h := originalStressCoordinates_mixed (I:=IM) b ha
    (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) U
  change HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x)
      ((originalStressCoordinates (I:=IM) b ha).symm U)
      (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) =
    materialStress n U ((materialCoframe (I:=IM) b ha).equivFun (u.comp e.toContinuousLinearMap))
      ((materialCoframe (I:=IM) b ha).equivFun (v.comp e.toContinuousLinearMap)) at h
  have original : (originalStressCoordinates (I:=IM) b ha).symm U = Q := by
    rw [given,LinearEquiv.symm_apply_apply]
  rw [original] at h
  simpa only [materialPencilRead_eval,cov] using h.symm

/-- Reconstruct a contracted tangent from the original source readings
and transport it to the chart where its norm is measured. -/
theorem material_polar_tangent_change {a c x : M} (ha : x∈(extChartAt IM a).source)
    (hc : x∈(extChartAt IM c).source) (Q : Old x)
    {U : Primitives} (given : U = originalStressCoordinates (I:=IM) b ha Q)
    (v : Cov) :
    let e := (chart_tangent_equiv ha).choose
    (chart_tangent_equiv hc).choose
      (originalStressTangent x Q (v.comp e.toContinuousLinearMap)) =
      (TrV a).coordChangeL ℝ (TrV c) x
        (∑ i,materialPencilRead b U (b.coord i).toContinuousLinearMap v • b i) := by
  intro e
  rw [spectral_tangent_change ha hc]
  apply congrArg ((TrV a).coordChangeL ℝ (TrV c) x)
  rw [←b.sum_repr (e (originalStressTangent x Q (v.comp e.toContinuousLinearMap)))]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun t : ℝ => t • b i)
  change ((b.coord i).toContinuousLinearMap.comp e.toContinuousLinearMap)
    (originalStressTangent x Q (v.comp e.toContinuousLinearMap)) = _
  rw [originalStressTangent_read]
  exact (material_primitive_polar b ha Q given (b.coord i).toContinuousLinearMap v).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- This price precedes the choice of the actual tensors at the point.
Only the primitive arrays and the right covectors require continuity. -/
theorem compact_material_polar_geometry {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {m r : ℕ} (anchor c : M) (foot : X → M) (cf : Continuous foot)
    (inside : ∀ w,foot w∈(extChartAt IM anchor).source)
    (D₀ : Set M) (compactD : IsCompact D₀) (inChart : D₀⊆(extChartAt IM c).source)
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model)
    (U : Fin m → X → Primitives) (cu : ∀ i, Continuous (U i))
    (R : Fin r → X → Cov) (cr : ∀ ν, Continuous (R ν)) :
    ∃ G>0,∀ (w : X) (base : foot w∈D₀) (Y : Fin m → Old (foot w)),
      (∀ i,U i w = originalStressCoordinates (I:=IM) b (inside w) (Y i)) →
        (∑ ν,∑ i,‖(chart_tangent_equiv (inChart base)).choose
          (originalStressTangent (foot w) (Y i)
            ((R ν w).comp (chart_tangent_equiv (inside w)).choose.toContinuousLinearMap))‖) *
        (∑ k,‖originalChartTensorEquiv tensor (inChart base) (Y k)‖) ≤ G := by
  let tv (ν : Fin r) (i : Fin m) (w : X) := ∑ h : Fin n,
    materialPencilRead b (U i w) (b.coord h).toContinuousLinearMap (R ν w) • b h
  have ctv (ν : Fin r) (i : Fin m) : Continuous (tv ν i) := by
    apply continuous_finsetSum
    intro h _
    exact ((((materialPencilRead b).continuous.comp (cu i)).clm_apply continuous_const).clm_apply
      (cr ν)).smul continuous_const
  obtain ⟨G,hG,paid⟩ :=
    compact_chart_overlap b anchor c foot cf inside D₀ compactD inChart tensor tv ctv U cu
  refine ⟨G,hG,?_⟩
  intro w base Y actual
  have tangent (ν : Fin r) (i : Fin m) :
      (chart_tangent_equiv (inChart base)).choose
        (originalStressTangent (foot w) (Y i)
          ((R ν w).comp (chart_tangent_equiv (inside w)).choose.toContinuousLinearMap)) =
      (TrV anchor).coordChangeL ℝ (TrV c) (foot w) (tv ν i w) :=
    material_polar_tangent_change b (inside w) (inChart base) (Y i) (actual i) (R ν w)
  have stress (i : Fin m) := spectral_stress_change_from_primitives b tensor (inside w) (inChart base) (Y i) (actual i)
  simp only [tangent,stress]
  exact paid w base

#print axioms spectralAnchorMap_original
#print axioms spectralRecipientMap_original
#print axioms spectral_stress_change_from_primitives
#print axioms compact_chart_overlap
#print axioms material_primitive_polar
#print axioms material_polar_tangent_change
#print axioms compact_material_polar_geometry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
