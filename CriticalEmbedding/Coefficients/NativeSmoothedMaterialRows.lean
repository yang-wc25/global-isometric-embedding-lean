import CriticalEmbedding.Coefficients.NativeSmoothedShapeJets
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates

/-! # Native stress operators on the terminal and smoothed maps

The finite row readings assemble into the very operator used by a physical
material chart. This assembly is a single continuous linear map, so the
same norm pays the spatial derivative and the value, uniformly before
the smoothing state is selected. -/

noncomputable section

open Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace CriticalEmbedding.Coefficients.ReachedShape

open Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 Installation Installation.PolarGap
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget NewBatch09 Endpoint

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev materialRowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] materialRowDualSeminorm

private abbrev materialRowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev materialRowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] materialRowFormNorm materialRowFormSeminorm

private abbrev materialRowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] materialRowFormSpace

private abbrev materialRowFormAddCommMonoid (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    AddCommMonoid (V →L[ℝ] V →L[ℝ] ℝ) :=
  (materialRowFormNorm V).toAddCommGroup.toAddCommMonoid

attribute [local instance 2400] materialRowFormAddCommMonoid

variable {n q p : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

/-- Pack every scalar coefficient by the same original symmetric tensor
isomorphism that defines the physical material shape. -/
def assembleShapeRows (q : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    (Fin q → Form) →L[ℝ] (S →L[ℝ] E q) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun H => (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => integerFeedbackStressRead j (H i))
    map_add' := by
      intro F G
      ext t i
      change integerFeedbackStressRead j (F i+G i) t = integerFeedbackStressRead j (F i) t + integerFeedbackStressRead j (G i) t
      simp only [map_add,ContinuousLinearMap.add_apply]
    map_smul' := by
      intro r F
      ext t i
      change integerFeedbackStressRead j (r • F i) t = r • integerFeedbackStressRead j (F i) t
      simp only [map_smul,ContinuousLinearMap.smul_apply] }

theorem assembled_material_shape (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    (F : X → E p) (frame : X → E q →L[ℝ] E p) (strength : X → E q →L[ℝ] E q) (x : X) :
    physicalMaterialShapeRow j μ F frame strength x =
      assembleShapeRows q j (fun i => normalizedNormalShapeRow μ F (physicalShapeColumns frame strength i) x) := rfl

private theorem single_row (μ : ℝ) (F : X → E p) (U : Fin q → X → E p) (i : Fin q) (x : X) :
    normalRowSynthesis μ F U x (EuclideanSpace.basisFun (Fin q) ℝ i) = normalizedNormalShapeRow μ F (U i) x := by
  rw [normalRowSynthesis_apply,Finset.sum_eq_single i]
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) i * normalizedNormalShapeRow μ F (U i) x a b = _
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  · intro k _ hki
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (EuclideanSpace.basisFun (Fin q) ℝ i) k * normalizedNormalShapeRow μ F (U k) x a b = 0
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, hki]
  · simp

/-- Equality on an open reached chart descends directly to the actual
material shape, independently of choices of moving frame. -/
theorem translated_material_shape_jet (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (F W : X → E p)
    (offset : E p) (O : Set X) (opened : IsOpen O) (same : EqOn F (fun y => W y-offset) O)
    (frame : X → E q →L[ℝ] E p) (strength : X → E q →L[ℝ] E q) :
    EqOn (physicalShapeJetAt (physicalMaterialShapeRow j μ F frame strength))
      (physicalShapeJetAt (physicalMaterialShapeRow j μ W frame strength)) O := by
  have first : EqOn (fderiv ℝ F) (fderiv ℝ W) O := by
    intro y hy
    exact (same.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq.trans (fderiv_sub_const offset)
  have cols (i : Fin q) : EqOn (normalizedNormalShapeRow μ F (physicalShapeColumns frame strength i))
      (normalizedNormalShapeRow μ W (physicalShapeColumns frame strength i)) O := by
    intro y hy
    have second : fderiv ℝ (fderiv ℝ F) y = fderiv ℝ (fderiv ℝ W) y :=
      (first.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq
    simp only [normalizedNormalShapeRow, nativeSecondFormArray, first hy, second]
  have shape : EqOn (physicalMaterialShapeRow j μ F frame strength) (physicalMaterialShapeRow j μ W frame strength) O := by
    intro x hx
    rw [assembled_material_shape,assembled_material_shape]
    exact congrArg (assembleShapeRows q j) (funext fun i => cols i hx)
  exact fun x hx => Prod.ext (shape hx) ((shape.eventuallyEq_of_mem (opened.mem_nhds hx)).fderiv_eq)

private theorem pack_error (j : S ≃ₗ[ℝ] SymmetricSquare X) (Erow : Fin q → X → Form) (y : X)
    (price : ℝ) (nonneg : 0≤price) (h : ∀ i, DifferentiableAt ℝ (Erow i) y ∧
      ‖Erow i y‖≤price ∧ ‖fderiv ℝ (Erow i) y‖≤price) :
    let Eop := fun z => assembleShapeRows q j (fun i => Erow i z)
    ‖Eop y‖≤‖assembleShapeRows q j‖*price ∧ ‖fderiv ℝ Eop y‖≤‖assembleShapeRows q j‖*price := by
  intro Eop
  let A := assembleShapeRows q j
  letI : ContinuousAdd (StrongDual ℝ X) :=
    (ContinuousLinearMap.isTopologicalAddGroup (σ := RingHom.id ℝ) (E := X) (F := ℝ)).toContinuousAdd
  let packedDeriv : X →L[ℝ] (Fin q → Form) :=
    ContinuousLinearMap.pi (fun i : Fin q => fderiv ℝ (Erow i) y)
  have hd : HasFDerivAt (fun z i => Erow i z) packedDeriv y := hasFDerivAt_pi.mpr fun i => (h i).1.hasFDerivAt
  have he : fderiv ℝ Eop y=A.comp packedDeriv := (A.hasFDerivAt.comp y hd).fderiv
  have hD : ‖packedDeriv‖≤price := by
    apply ContinuousLinearMap.opNorm_le_bound _ nonneg
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg nonneg (norm_nonneg v))).mpr
    intro i
    exact ((fderiv ℝ (Erow i) y).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h i).2.2 (norm_nonneg v))
  refine ⟨(A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg nonneg).mpr fun i => (h i).2.1) (norm_nonneg A)),?_⟩
  rw [he]
  exact (A.opNorm_comp_le packedDeriv).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg A))

variable {M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- The actual reached material row, in the continued normal frame,
retains the purchased complete first-jet tolerance. The reference row
only requires differentiability on the observation where the derivative
is taken. -/
theorem smoothed_material_shape_jet_window (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (q : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X) (R η : ℝ) (positive : 0<η) :
    ∃ ρ>0, ρ≤1 ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ : ℝ), 0<μ → μ≤1 → ∀ (F W : M → Y) (hF : ContMDiff IM IY ∞ F) (hW : ContMDiff IM IY ∞ W),
      (∀ x v, |originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      ‖A.lowPosition c s W hW‖≤ρ → ∀ (m : ℕ) (b : ℝ), 0<b → 2*b≤A.radius →
      ∀ tensor : SymmetricTensorSection (I := IM) (M := M),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W tensor
      let current := installedPosition F pair.1 ((s:ℝ)*μ)
      ∀ (i : «ι») (O : Set X), IsOpen O → O⊆A.observationSet c s i →
      let chart := A.chart i
      let f := nativePosition (F ∘ (chart.symm : X → M)) (c i) s
      let fbar := nativePosition (current ∘ (chart.symm : X → M)) (c i) s
      (∀ y∈O,‖iteratedFDeriv ℝ 2 f y‖≤R ∧ ‖iteratedFDeriv ℝ 3 f y‖≤R) →
      ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
        let ν := physicalShapeColumns frame strength
        (∀ k y,y∈O → DifferentiableAt ℝ (ν k) y ∧ ν k y∈firstJetNormal (fderiv ℝ f y) ∧
          ‖ν k y‖≤R ∧ ‖fderiv ℝ (ν k) y‖≤R) →
        let old := physicalMaterialShapeRow j μ f frame strength
        let new := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
        ∀ y∈O, DifferentiableAt ℝ old y →
          dist (physicalShapeJetAt new y) (physicalShapeJetAt old y)<η := by
  let L := ‖assembleShapeRows q j‖
  let δ := η/(1+L)
  have hL : 0≤L := (assembleShapeRows q j).opNorm_nonneg
  have denom : 0<1+L := by positivity
  have hδ : 0<δ := div_pos positive denom
  have margin : L*δ<η := by
    have mul : δ*(1+L)=η := div_mul_cancel₀ _ denom.ne'
    nlinarith only [hδ,mul]
  obtain ⟨ρ,hρ,hρ1,price⟩ := smoothed_native_shape_jet_window g A q R δ hδ
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro c s hs μ hμ hμ1 F W hF hW residual small m b hb hbuf tensor pair current i O opened inside chart
    f fbar hjet frame strength ν columns old new y hy smooth
  let basis := EuclideanSpace.basisFun (Fin q) ℝ
  let N := comparisonNormalColumns chart (c i) s μ F current ν
  let row := fun k : Fin q => rowDifference μ f fbar ν N (basis k)
  have diff (k : Fin q) := price c s hs μ hμ hμ1 F W hF hW residual small m b hb hbuf tensor i O opened inside
    hjet ν columns (basis k) ((EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one k).le y hy
  have equal (z : X) : new z-old z=assembleShapeRows q j (fun i => row i z) := by
    have transported : N=physicalShapeColumns (carrierTransportedFrame f fbar frame) strength :=
      comparisonNormalColumns_eq_frame chart (c i) s hμ.ne' F current frame strength
    change physicalMaterialShapeRow j μ fbar _ strength z -physicalMaterialShapeRow j μ f frame strength z = _
    rw [assembled_material_shape,assembled_material_shape,←map_sub]
    apply congrArg (assembleShapeRows q j)
    funext k
    change normalizedNormalShapeRow μ fbar _ z - normalizedNormalShapeRow μ f _ z =
      normalRowSynthesis μ fbar N z (basis k)-normalRowSynthesis μ f ν z (basis k)
    rw [single_row,single_row,transported]
  have prices := pack_error j row y δ hδ.le (fun k => ⟨(diff k).1,(diff k).2.1.le,(diff k).2.2.le⟩)
  let err := fun z => new z-old z
  have exactErr : err = fun z => assembleShapeRows q j (fun i => row i z) := funext equal
  have smoothErr : DifferentiableAt ℝ err y := by
    rw [exactErr]
    exact (assembleShapeRows q j).differentiableAt.comp y (differentiableAt_pi.mpr fun k => (diff k).1)
  have eNew : new=fun z => err z+old z := by funext z; exact (sub_add_cancel _ _).symm
  have bound : ‖err y‖<η ∧ ‖fderiv ℝ err y‖<η := by
    rw [exactErr]
    exact ⟨prices.1.trans_lt margin,prices.2.trans_lt margin⟩
  letI valueSeminorm : SeminormedAddCommGroup (S →L[ℝ] E q) :=
    ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := S) (F := E q)
  letI jetSeminorm : SeminormedAddCommGroup (X →L[ℝ] S →L[ℝ] E q) :=
    ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := S →L[ℝ] E q)
  letI : AddGroup (X →L[ℝ] S →L[ℝ] E q) := jetSeminorm.toAddCommGroup.toAddGroup
  have der : fderiv ℝ new y-fderiv ℝ old y=fderiv ℝ err y := by
    have hnew : fderiv ℝ new y=fderiv ℝ err y+fderiv ℝ old y := by
      rw [eNew]
      exact (smoothErr.hasFDerivAt.add smooth.hasFDerivAt).fderiv
    rw [hnew,add_sub_cancel_right]
  change max (dist (new y) (old y)) (dist (fderiv ℝ new y) (fderiv ℝ old y))<η
  simpa only [max_lt_iff,dist_eq_norm,der] using bound

#print axioms smoothed_material_shape_jet_window
end CriticalEmbedding.Coefficients.ReachedShape
