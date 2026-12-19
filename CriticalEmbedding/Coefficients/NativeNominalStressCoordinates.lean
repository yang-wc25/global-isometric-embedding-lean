import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Coefficients.NativeCompactStressMarks

/-! Chart coordinate changes, nominal stress coordinates, nominal chart energy,
and the native output rank identity extracted along a clean dependency boundary
from `NativeOriginalMaterialSpectralRoom`. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter Bundle Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle Manifold

open Stress NativeStress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)

section CoordinateChanges

local notation "SF₁" => SymmetricSquare Model
local notation "TrS" c => trivializationAt SF₁ (fun x : M => Old x) c
local notation "TrV" c => trivializationAt Model (TangentSpace IM) c

theorem spectral_stress_base {c x : M} (hx : x∈(extChartAt IM c).source) : x∈(TrS c).baseSet := by
  change x∈(chartAt Model c).source
  simpa only [extChartAt_source] using hx

theorem spectral_tangent_base {c x : M} (hx : x∈(extChartAt IM c).source) : x∈(TrV c).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx

theorem spectral_tangent_trivialization {c x : M} (hx : x∈(extChartAt IM c).source) (v : TangentSpace IM x) :
    (chart_tangent_equiv hx).choose v=(TrV c).continuousLinearEquivAt ℝ x (spectral_tangent_base hx) v := by
  let t := TrV c
  have ordinary : x∈(chartAt Model c).source := by simpa only [extChartAt_source] using hx
  have eq : t.continuousLinearMapAt ℝ x=mvfderiv IM (extChartAt IM c) x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (I:=IM) ordinary).trans
      (ContinuousLinearMap.ext fun _ => rfl)
  calc
    _ = mvfderiv IM (extChartAt IM c) x v := DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec v
    _ = t.continuousLinearMapAt ℝ x v := DFunLike.congr_fun eq.symm v
    _ = _ := t.continuousLinearMapAt_apply_of_mem ℝ (spectral_tangent_base hx) v

theorem spectral_tangent_change {a c x : M} (ha : x∈(extChartAt IM a).source) (hc : x∈(extChartAt IM c).source)
    (v : TangentSpace IM x) :
    (chart_tangent_equiv hc).choose v=(TrV a).coordChangeL ℝ (TrV c) x ((chart_tangent_equiv ha).choose v) := by
  rw [spectral_tangent_trivialization ha,spectral_tangent_trivialization hc,
    ←Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrV a) (TrV c)
      ⟨spectral_tangent_base ha,spectral_tangent_base hc⟩]
  exact congrArg _ (((TrV a).continuousLinearEquivAt ℝ x (spectral_tangent_base ha)).symm_apply_apply v).symm

theorem spectral_stress_change {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (j : H ≃ₗ[ℝ] SF₁) {a c x : M} (ha : x∈(extChartAt IM a).source) (hc : x∈(extChartAt IM c).source)
    (v : StressCoordinateModel n) :
    originalChartTensorEquiv j hc (originalStressFrame b a x ha v)=
      chartMaterialStressFrame j b c ((NativeStress.coordinateEquiv b)
        ((TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v))) := by
  let ta := (TrS a).continuousLinearEquivAt ℝ x (spectral_stress_base ha)
  let tc := (TrS c).continuousLinearEquivAt ℝ x (spectral_stress_base hc)
  let e := NativeStress.coordinateEquiv b
  have eq : (TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v)=
      tc (ta.symm (e.symm v)) :=
    DFunLike.congr_fun (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrS a) (TrS c)
      ⟨spectral_stress_base ha,spectral_stress_base hc⟩).symm _
  rw [eq,←chartMaterialStressFrame_original j b hc]
  apply congrArg (originalChartTensorEquiv j hc)
  change ta.symm (e.symm v)=tc.symm (e.symm (e (tc (ta.symm (e.symm v)))))
  rw [e.symm_apply_apply,tc.symm_apply_apply]

end CoordinateChanges

section NominalStressCoordinates

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
variable (c : M) (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "TS₀" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)

/-- The chart coordinate of the actual tensor in the stress total space.
The chosen center determines the same primitive chart for all its fibers. -/
def nominalStressCoordinate (s : TS₀) : Fibre :=
  chartMaterialStressFrame j b c (NativeStress.coordinateEquiv b (((trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c) s).2))

theorem nominalStressCoordinate_at {x : M} (hx : x∈(extChartAt IM c).source) (Q : Old x) :
    nominalStressCoordinate b c j (TotalSpace.mk' (SymmetricSquare Model) x Q)=originalChartTensorEquiv j hx Q := by
  let e := NativeStress.coordinateEquiv b
  let T := (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).continuousLinearEquivAt ℝ x (spectral_stress_base hx)
  change chartMaterialStressFrame j b c (e (T Q))=_
  rw [←chartMaterialStressFrame_original j b hx]
  apply congrArg (originalChartTensorEquiv j hx)
  change T.symm (e.symm (e (T Q)))=Q
  rw [e.symm_apply_apply,T.symm_apply_apply]

theorem nominalStressCoordinate_continuousOn :
    ContinuousOn (nominalStressCoordinate b c j) (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).source :=
  (chartMaterialStressFrame j b c).toContinuousLinearEquiv.continuous.comp_continuousOn
    ((NativeStress.coordinateEquiv b).continuous.comp_continuousOn (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).continuousOn.snd)

def nominalChartTensor (p : Model×Fibre) : TS₀ :=
  (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).toOpenPartialHomeomorph.symm ((extChartAt IM c).symm p.1,
    (NativeStress.coordinateEquiv b).symm ((chartMaterialStressFrame j b c).symm p.2))

theorem nominalChartTensor_original (x : M) (hx : x∈(extChartAt IM c).source) (v : Fibre) :
    nominalChartTensor b c j ((extChartAt IM c) x,v)=
      TotalSpace.mk' (SymmetricSquare Model) x ((originalChartTensorEquiv j hx).symm v) := by
  let Q := (originalChartTensorEquiv j hx).symm v
  let s : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x Q
  let M₁ := chartMaterialStressFrame j b c
  let M₂ := NativeStress.coordinateEquiv b
  have src : s∈(trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).source := (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).mem_source.mpr (spectral_stress_base hx)
  have second : ((trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c) s).2=M₂.symm (M₁.symm v) := by
    apply M₂.injective
    apply M₁.injective
    change nominalStressCoordinate b c j s=M₁ (M₂ (M₂.symm (M₁.symm v)))
    rw [M₂.apply_symm_apply,M₁.apply_symm_apply]
    exact (nominalStressCoordinate_at b c j hx Q).trans ((originalChartTensorEquiv j hx).apply_symm_apply v)
  have rep : (x,M₂.symm (M₁.symm v))=(trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c) s := Prod.ext ((trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).coe_fst src).symm second.symm
  change (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).toOpenPartialHomeomorph.symm ((extChartAt IM c).symm ((extChartAt IM c) x),M₂.symm (M₁.symm v))=s
  rw [(extChartAt IM c).left_inv hx,rep]
  exact (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).left_inv src

/-- The prescribed quadratic form in the numerical stress chart.
This depends on the material coordinate even for a constant numerical
tensor, and may differ from the norm on the P04 stress model. -/
def nominalChartEnergy
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (p : Model×Fibre) : ℝ :=
  let s := nominalChartTensor b c j p
  stressMetricForm g s.proj s.snd s.snd

theorem nominalChartEnergy_original
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (x : M) (hx : x∈(extChartAt IM c).source) (v : Fibre) :
    nominalChartEnergy b c j g ((extChartAt IM c) x,v)=
      stressMetricForm g x ((originalChartTensorEquiv j hx).symm v) ((originalChartTensorEquiv j hx).symm v) := by
  unfold nominalChartEnergy
  rw [nominalChartTensor_original b c j x hx v]

theorem nominalChartEnergy_continuousOn
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    ContinuousOn (nominalChartEnergy b c j g) ((extChartAt IM c).target ×ˢ (univ:Set Fibre)) := by
  let T := (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).toOpenPartialHomeomorph
  let F := (chartMaterialStressFrame j b c).symm.toContinuousLinearEquiv
  let E := (NativeStress.coordinateEquiv b).symm
  let X := (extChartAt IM c).target ×ˢ (univ:Set Fibre)
  let α (w : Model×Fibre) := ((extChartAt IM c).symm w.1,E (F w.2))
  have ca : ContinuousOn α X :=
    ((continuousOn_extChartAt_symm (I:=IM) c).comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      ((E.continuous.comp (F.continuous.comp continuous_snd)).continuousOn)
  have src (w : Model×Fibre) (hw : w∈X) : α w∈T.target :=
    (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).mem_target.mpr (spectral_stress_base ((extChartAt IM c).map_target hw.1))
  have ct : ContinuousOn (nominalChartTensor b c j) X := T.symm.continuousOn.comp ca src
  exact (originalStressEnergy_continuous g).comp_continuousOn ct

theorem nominalChartEnergy_quadratic
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) {y : Model}
    (hy : y∈(extChartAt IM c).target) (v : Fibre) :
    (v≠0 → 0<nominalChartEnergy b c j g (y,v)) ∧
      ∀ r : ℝ,nominalChartEnergy b c j g (y,r • v)=r*r*nominalChartEnergy b c j g (y,v) := by
  let x := (extChartAt IM c).symm y
  have hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
  have atPoint (u : Fibre) : nominalChartEnergy b c j g (y,u)=
      stressMetricForm g x ((originalChartTensorEquiv j hx).symm u) ((originalChartTensorEquiv j hx).symm u) := by
    simpa only [x,(extChartAt IM c).right_inv hy] using nominalChartEnergy_original b c j g x hx u
  rw [atPoint]
  constructor
  · intro hv
    apply stressMetricForm_pos
    exact fun hz => hv ((originalChartTensorEquiv j hx).symm.injective (hz.trans (map_zero _).symm))
  · intro r
    rw [atPoint,map_smul]
    change stressMetricCLM g x (r • _) (r • _)=r*r*stressMetricCLM g x _ _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

include b j in
/-- The native row count and the actual material tangent chart determine
the full-shape rank identity. A terminal material point suffices, including
when the ambient source manifold is allowed to be empty. -/
theorem nominalNativeOutputDimension (x : M) {h : ℕ}
    (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    finrank ℝ Fibre=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ Model := by
  let hx := mem_extChartAt_source (I:=IM) x
  let eqv : Fibre ≃ₗ[ℝ] (Fin ((n+1).choose 2) → ℝ) :=
    (originalChartTensorEquiv j hx).symm.trans (originalStressCoordinates b hx)
  have rank : finrank ℝ Fibre=(n+1).choose 2 := eqv.finrank_eq.trans (by simp)
  have rows := Fintype.card_congr labels
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at rows
  have count := «D».heldCount
  have next (k : ℕ) : (k+1).choose 2=k.choose 2+k := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  have arithmetic (k m h' : ℕ) (positive : 0<k)
      (held : m+1=(k-1).choose 2) (row : h'=m+(1+((2*k-1)-k))) :
      (k+1).choose 2=h'+k := by
    cases k with
    | zero => omega
    | succ t =>
      have s₀ := next t
      have s₁ := next (t+1)
      simp only [Nat.succ_sub_one] at held
      omega
  have nn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  simpa only [nn,finrank_euclideanSpace_fin] using rank.trans (arithmetic n «D».beforePulse h pos count rows)

end NominalStressCoordinates

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
