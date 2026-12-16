import CriticalEmbedding.Coefficients.NativeNominalStressCoordinates
import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport
import CriticalEmbedding.Coefficients.NativeFundedRecipeShapeInputs
import CriticalEmbedding.SignedPencils.P03.NativeCompactMarkAtlas
import CriticalEmbedding.Foundations.Phase1.StressGeometry
import CriticalEmbedding.Endpoint.MeanModeAssembly

/-!
# The prescribed stress form on a terminal room

The chart coordinate change is fixed for the entire room. Both the
nominal and updated row data are evaluated against the metric of the
same original tangent fiber. No inner product on the numerical model
is needed beyond the given linear equivalence with symmetric tensors.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter Bundle Manifold IsManifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle Manifold
open Stress NativeStress CriticalEmbedding.Endpoint CriticalEmbedding.Incidence Continuation

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

/-- The rank identity uses only the actual finite inventory and the
ordered frame. In particular it does not require a point of the manifold. -/
theorem native_euclidean_packet_stress_dim
    {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {qFrame : ℕ}
    (ord₀ : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    Module.finrank ℝ (StressCoordinateModel n) = criticalDim n ∧
    Module.finrank ℝ (StressCoordinateModel n) = qFrame+n := by
  have dim₀ : Module.finrank ℝ (StressCoordinateModel n) = (n+1).choose 2 :=
    finrank_euclideanSpace_fin
  have dim := dim₀.trans (CriticalEmbedding.Coefficients.stressCoordinateCount n)
  have count := (funded_frame_dimension pos ord₀).trans
    (inventory_target_size (M:=M) (n:=n) (pos:=pos) «D»)
  exact ⟨dim,dim.trans count.symm⟩

#print axioms native_euclidean_packet_stress_dim

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]

/-- One domain coordinate change represents the same stress throughout the chart. -/
theorem native_room_fixed_stress_coordinates
    (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (c : M) :
    ∃ J : Str ≃ₗ[ℝ] StressCoordinateModel n, ∀ (x : M)
      (hx : x∈(extChartAt IM c).source) (σ : Str),
      originalStressFrame b c x hx (J σ) = (originalChartTensorEquiv (M:=M) (n:=n) material hx).symm σ := by
  let hc := mem_extChartAt_source (I:=IM) c
  let e := (originalStressFrame b c c hc).toLinearEquiv.trans (originalChartTensorEquiv (M:=M) (n:=n) material hc)
  let J := e.symm
  refine ⟨J,?_⟩
  intro x hx σ
  let Q := J σ
  let v := modelPrimitiveCoordinates (I:=IM) b c Q
  have get {z : M} (hz : z∈(extChartAt IM c).source) :
      (originalStressCoordinates b hz).symm v = originalStressFrame b c z hz Q := by
    change (originalStressCoordinates b hz).symm (modelPrimitiveCoordinates (I:=IM) b c Q)=_
    rw [modelPrimitiveCoordinates_original b hz,(originalStressCoordinates b hz).symm_apply_apply]
  have eval {z : M} (hz : z∈(extChartAt IM c).source) :
      originalChartTensorEquiv (M:=M) (n:=n) material hz (originalStressFrame b c z hz Q) =
        ∑ i,∑ k,materialStressEntries n v i k • material.symm (symmetricSquareProduct Model (b i) (b k)) := by
    rw [←get hz,originalStressCoordinates_synthesis,originalStressSynthesis_apply]
    simp only [map_sum,map_smul,originalChartTensorEquiv_product]
  apply (originalChartTensorEquiv (M:=M) (n:=n) material hx).injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((eval hx).trans (eval hc).symm).trans (e.apply_symm_apply σ)

#print axioms native_room_fixed_stress_coordinates

include b in
/-- The prescribed metric in the fixed coordinates is smooth on precisely
the supplied open set and positive at every point of that set. -/
theorem native_room_prescribed_stress_metric
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (c : M) (foot : Model → M) (V : Set Model) (op : IsOpen V)
    (footReg : ContMDiffOn 𝓘(ℝ,Model) IM ∞ foot V)
    (inside : MapsTo foot V (extChartAt IM c).source) :
    ∃ met : Model → Str ≃L[ℝ] StrongDual ℝ Str,
      ContDiffOn ℝ ∞ (fun y => (met y).toContinuousLinearMap) V ∧
      (∀ y∈V,∀ σ : Str,σ≠0 → 0<met y σ σ) ∧
      ∀ y (hy : y∈V) (u v : Str), met y u v =
        stressMetricForm g (foot y)
          ((originalChartTensorEquiv (M:=M) (n:=n) material (inside hy)).symm u)
          ((originalChartTensorEquiv (M:=M) (n:=n) material (inside hy)).symm v) := by
  classical
  let _ : (stressBundleCore IM M).IsContMDiff IM ∞ := stressBundleCore_isContMDiff IM M
  let tr := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let inFiber (x : M) (hx : x∈(extChartAt IM c).source) :=
    (originalChartTensorEquiv (M:=M) (n:=n) material hx).symm.toContinuousLinearEquiv
  let atX (x : M) (hx : x∈(extChartAt IM c).source) : Str ≃L[ℝ] StrongDual ℝ Str :=
    ((inFiber x hx).trans (stressMetricFlat g x)).trans
      ((inFiber x hx).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  let met (y : Model) := if hx : foot y∈(extChartAt IM c).source then atX (foot y) hx
    else atX c (mem_extChartAt_source (I:=IM) c)
  have read (y : Model) (hy : y∈V) (u v : Str) :
      met y u v = stressMetricForm g (foot y) (inFiber (foot y) (inside hy) u)
        (inFiber (foot y) (inside hy) v) := by
    rw [show met y = atX (foot y) (inside hy) from dite_eq_left (inside hy)] <;> rfl
  obtain ⟨Jc,hJc⟩ := native_room_fixed_stress_coordinates (b:=b) material c
  let reference (u : Str) := (NativeStress.coordinateEquiv b).symm (Jc u)
  let sec (u : Str) (x : M) := tr.symmL ℝ x (reference u)
  have sectionAt (x : M) (hx : x∈(extChartAt IM c).source) (u : Str) :
      sec u x = inFiber x hx u := by
    exact (originalStressFrame_apply b c x hx (Jc u)).symm.trans (hJc x hx u)
  have smoothSection (x : M) (hx : x∈(extChartAt IM c).source) (u : Str) :
      ContMDiffAt IM ((IM).prod 𝓘(ℝ,SymmetricSquare Model)) ∞
        (fun p => TotalSpace.mk' (SymmetricSquare Model) p (sec u p)) x := by
    have mem : x∈tr.baseSet := spectral_stress_base hx
    exact contMDiffAt_inverse_frame_vector (IB:=IM) tr mem (reference u)
  refine ⟨met,?_,?_,read⟩
  · intro y hy
    apply contDiffWithinAt_clm_apply.mpr
    intro u
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    apply ContDiffAt.contDiffWithinAt
    have reg₀ : ContMDiffAt IM ((IM).prod 𝓘(ℝ)) ∞
        (fun p => TotalSpace.mk' ℝ (E:=Bundle.Trivial M ℝ) p
          (stressMetricCLM g p (sec u p) (sec v p))) (foot y) :=
      ((contMDiff_stressMetricCLM g).contMDiffAt (x:=foot y)).clm_bundle_apply₂
        (smoothSection _ (inside hy) u) (smoothSection _ (inside hy) v)
    have reg₁ : ContMDiffAt IM 𝓘(ℝ) ∞
        (fun x => stressMetricForm g x (sec u x) (sec v x)) (foot y) :=
      (contMDiffAt_totalSpace.mp reg₀).2
    apply ((reg₁.comp y ((footReg y hy).contMDiffAt (op.mem_nhds hy))).contDiffAt).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds hy] with y' hy'
    change met y' u v = stressMetricForm g (foot y') (sec u (foot y')) (sec v (foot y'))
    rw [read y' hy',sectionAt _ (inside hy') u,sectionAt _ (inside hy') v]
  · intro y hy u hu
    rw [read y hy]
    exact stressMetricForm_pos g _ _ ((inFiber _ (inside hy)).map_ne_zero_iff.mpr hu)

#print axioms native_room_prescribed_stress_metric

include b in
/-- The metric chosen before the update still reads the same bilinear form
at any decoded point with the given center and foot. -/
theorem native_updated_room_core_metric
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {atlas : FiniteJetAtlas IM M} {lo hi : ℝ}
    (T : CriticalEmbedding.SignedPencils.P03.NativeCompactMarkAtlas atlas n lo hi)
    (i : T.ids) (ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (V : Set Model)
    (openV : IsOpen V) (he : ep ∈ maximalAtlas IM ∞ M) (inTarget : V ⊆ ep.target)
    (src : MapsTo (ep.symm : Model → M) V (extChartAt IM (T.center i:M)).source) :
    ∃ met : Model → Str ≃L[ℝ] StrongDual ℝ Str,
      ContDiffOn ℝ ∞ (fun y => (met y).toContinuousLinearMap) V ∧
      (∀ y∈V,∀ σ : Str,σ≠0 → 0<met y σ σ) ∧
      ∀ {k : ℕ} {F₀ F₁ : M → CriticalEmbedding.E (criticalDim n)} {amp : ℝ},
      ∀ (old : NormalMeanChart (n:=n) Str k F₀ ep amp) (upd : NormalMeanChart (n:=n) Str k F₁ ep amp),
        old.stress=material → upd.stress=old.stress → old.metric=met → upd.metric=old.metric →
      ∀ (y : Model) (_ : y∈V) (j : T.ids) (key : HeldChartMark Model (n/20))
        (hk : key∈T.K j) (_ : (T.center j:M)=(T.center i:M)) (_ : (T.decode j key).1=ep.symm y)
        (u v : Str), upd.metric y u v = stressMetricForm g (T.decode j key).1
          ((originalChartTensorEquiv upd.stress (T.K_point j key hk).1).symm u)
          ((originalChartTensorEquiv upd.stress (T.K_point j key hk).1).symm v) := by
  obtain ⟨met,mreg,mpos,atMet⟩ := native_room_prescribed_stress_metric (b:=b) (g:=g)
    material (T.center i:M) (ep.symm : Model → M) V openV
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inTarget) src
  refine ⟨met,mreg,mpos,?_⟩
  intro k F₀ F₁ amp old upd oldStress updStress oldMet updMet y hy j key hk centerEq pointEq u v
  rw [updStress,oldStress]
  have transport {c₀ c₁ x₀ x₁ : M} (ce : c₀=c₁) (xe : x₀=x₁)
      (h₀ : x₀∈(extChartAt IM c₀).source) (h₁ : x₁∈(extChartAt IM c₁).source) :
      stressMetricForm g x₀ ((originalChartTensorEquiv (M:=M) (n:=n) material h₀).symm u)
        ((originalChartTensorEquiv (M:=M) (n:=n) material h₀).symm v) =
      stressMetricForm g x₁ ((originalChartTensorEquiv (M:=M) (n:=n) material h₁).symm u)
        ((originalChartTensorEquiv (M:=M) (n:=n) material h₁).symm v) := by
    cases ce
    cases xe
    rfl
  calc
    upd.metric y u v = met y u v := by rw [updMet,oldMet]
    _ = stressMetricForm g (ep.symm y) ((originalChartTensorEquiv (M:=M) (n:=n) material (src hy)).symm u)
        ((originalChartTensorEquiv (M:=M) (n:=n) material (src hy)).symm v) := atMet y hy u v
    _ = _ := transport centerEq.symm pointEq.symm (src hy) (T.K_point j key hk).1

#print axioms native_updated_room_core_metric

include b in
/-- The chart stresses carry the original prescribed metric energy. -/
theorem native_original_chart_energy_on
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    {X : Type*} [TopologicalSpace X] (c : M) (foot : X → M)
    (cf : Continuous foot) (source : ∀ x,foot x∈(extChartAt IM c).source) :
    let E := fun z : X×Str =>
      let Q := (originalChartTensorEquiv (M:=M) (n:=n) material (source z.1)).symm z.2
      stressMetricForm g (foot z.1) Q Q
    Continuous E ∧ (∀ x (v : Str),v≠0 → 0<E (x,v)) ∧
      ∀ x (v : Str) (r : ℝ), E (x,r • v)=r*r*E (x,v) := by
  intro E
  obtain ⟨J,read⟩ := native_room_fixed_stress_coordinates (b:=b) material c
  let T := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  have base (x : X) : foot x∈T.baseSet := spectral_stress_base (source x)
  let s := fun z : X×Str => TotalSpace.mk' (SymmetricSquare Model) (foot z.1)
    ((originalChartTensorEquiv (M:=M) (n:=n) material (source z.1)).symm z.2)
  let e := NativeStress.coordinateEquiv b
  let f := fun z : X×Str => (foot z.1,e.symm (J z.2))
  have reps (z : X×Str) : T (s z)=f z := by
    have src : s z∈T.source := T.mem_source.mpr (base z.1)
    apply Prod.ext (T.coe_fst src)
    let tr := T.continuousLinearEquivAt ℝ (foot z.1) (base z.1)
    change tr ((originalChartTensorEquiv (M:=M) (n:=n) material (source z.1)).symm z.2)=e.symm (J z.2)
    rw [←read (foot z.1) (source z.1) z.2]
    change tr (tr.symm (e.symm (J z.2)))=e.symm (J z.2)
    exact tr.apply_symm_apply _
  have back : T.toOpenPartialHomeomorph.symm ∘ f=s := by
    funext z
    change T.toOpenPartialHomeomorph.symm (f z)=s z
    rw [←reps]
    exact T.left_inv (T.mem_source.mpr (base z.1))
  have cont : Continuous s := by
    rw [←back]
    have cf' : Continuous f :=
      (cf.comp continuous_fst).prodMk
        (e.symm.continuous.comp (J.toContinuousLinearEquiv.continuous.comp continuous_snd))
    apply continuous_iff_continuousAt.mpr
    intro z
    have member : f z∈T.target := T.mem_target.mpr (base z.1)
    exact (T.toOpenPartialHomeomorph.symm.continuousOn.continuousAt
      (T.toOpenPartialHomeomorph.open_target.mem_nhds member)).comp cf'.continuousAt
  refine ⟨(originalStressEnergy_continuous g).comp cont,?_,?_⟩
  · intro x v hv
    apply stressMetricForm_pos
    exact fun h => hv ((originalChartTensorEquiv (M:=M) (n:=n) material (source x)).symm.injective (h.trans (map_zero _).symm))
  · intro x v r
    dsimp only [E]
    rw [map_smul]
    change stressMetricCLM g (foot x) (r • _) (r • _)=r*r*stressMetricCLM g (foot x) _ _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

#print axioms native_original_chart_energy_on

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
