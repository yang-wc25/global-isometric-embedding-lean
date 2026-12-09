import CriticalEmbedding.Endpoint.TerminalHeldStability
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Installation.TerminalShapeBudget
import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows

/-!
# The complete terminal shape in its physical stress coordinates

The reference model consists of every row of the transported old frame
and the main packet acceleration read by that frame. The physical
operator evaluates the true normalized normal rows through the original
symmetric-square isomorphism. A single linear map sends the terminal
tensor error to the difference of these complete operators.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Filter Module Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
open Installation Installation.PolarGap Installation.FirstJetClass Installation.NativeAccelerationJets
open Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open SignedPencils.P04
open scoped ContDiff BigOperators Classical Topology InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
abbrev HeldShapeTensor (n q : ℕ) := Eu n →L[ℝ] Eu n →L[ℝ] Eu q

private local instance tscEuMapNorm {n q : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] Eu q) := inferInstance
private local instance tscEuMapSpace {n q : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] Eu q) := inferInstance
private local instance tscHeldShapeNorm {n q : ℕ} : NormedAddCommGroup (HeldShapeTensor n q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance tscHeldShapeSpace {n q : ℕ} : NormedSpace ℝ (HeldShapeTensor n q) := inferInstance
private local instance tscStressMapNorm {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (S →L[ℝ] Eu q) := inferInstance
private local instance tscStressMapSpace {q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedSpace ℝ (S →L[ℝ] Eu q) := inferInstance
private local instance tscReadOpNorm {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] :
    NormedAddCommGroup (HeldShapeTensor n q →L[ℝ] S →L[ℝ] Eu q) :=
  ContinuousLinearMap.toNormedAddCommGroup

section Exact

variable {n q p d : ℕ} {Reg Lab Donor Copy S : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Pair with each actual output basis vector, then evaluate through the
material symmetric-square map used by the physical integer solver. -/
def terminalTensorStressRead (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    HeldShapeTensor n q →L[ℝ] (S →L[ℝ] Eu q) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        integerFeedbackStressRead j (normalHessianPair (EuclideanSpace.basisFun (Fin q) ℝ i) A))
    map_add' := by
      intro A B
      ext s i
      let v := EuclideanSpace.basisFun (Fin q) ℝ i
      change integerFeedbackStressRead j (normalHessianPair v (A+B)) s =
        integerFeedbackStressRead j (normalHessianPair v A) s + integerFeedbackStressRead j (normalHessianPair v B) s
      simp [map_add]
    map_smul' := by
      intro a A
      ext s i
      let v := EuclideanSpace.basisFun (Fin q) ℝ i
      change integerFeedbackStressRead j (normalHessianPair v (a • A)) s =
        a • integerFeedbackStressRead j (normalHessianPair v A) s
      simp [map_smul] }

theorem terminalTensorStressRead_coordinate (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (A : HeldShapeTensor n q)
    (s : S) (i : Fin q) :
    terminalTensorStressRead j A s i = integerFeedbackStressRead j
      (normalHessianPair (EuclideanSpace.basisFun (Fin q) ℝ i) A) s := rfl

/-- Native scalar row on the actual transported terminal column, including
its held gain. This is an equality on the complete old frame. -/
theorem terminalShapeCoordinate_identity (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (hμ : 0<w.μ) (y : Eu n) (absorb : (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) (i : Fin q) :
    normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i) y =
      normalHessianPair (EuclideanSpace.basisFun (Fin q) ℝ i) (shapeResidual w f y+terminalShapeModel w f y) := by
  let v := EuclideanSpace.basisFun (Fin q) ℝ i
  have hs := terminal_shape_synthesis_eq w f hμ y absorb v
  rw [normalRowSynthesis_apply,Finset.sum_eq_single i] at hs
  · simpa only [v,EuclideanSpace.basisFun_apply,PiLp.single_apply,if_pos rfl,ite_true,one_smul] using hs
  · intro k _ hki
    have hvk : v.ofLp k = 0 := by simp [v, EuclideanSpace.basisFun_apply, hki]
    rw [hvk]
    ext a b
    simp
  · simp

/-- The full actual material operator is TB09's original held operator,
in its own source and target coordinates. -/
def terminalPhysicalShape (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) : Eu n → S →L[ℝ] Eu q :=
  physicalMaterialShapeRow j w.μ (w.old+w.Z) (terminalCarrierFrame w f) (terminalHeldStrength f w.C)

def terminalModelShape (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) : Eu n → S →L[ℝ] Eu q :=
  fun z => terminalTensorStressRead j (terminalShapeModel w f z)

theorem terminalPhysicalShape_eq (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (hμ : 0<w.μ) (y : Eu n) (absorb : (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) :
    terminalPhysicalShape j w f y =
      terminalTensorStressRead j (shapeResidual w f y+terminalShapeModel w f y) := by
  ext s i
  change integerFeedbackStressRead j (normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i) y) s =
    integerFeedbackStressRead j (normalHessianPair (EuclideanSpace.basisFun (Fin q) ℝ i) _) s
  rw [terminalShapeCoordinate_identity w f hμ y absorb i]

theorem terminalPhysicalShape_difference (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (hμ : 0<w.μ)
    (absorb : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) :
    EqOn (fun y => terminalPhysicalShape j w f y-terminalModelShape j w f y)
      (fun y => terminalTensorStressRead j (shapeResidual w f y)) w.domain := by
  intro y hy
  dsimp only
  rw [terminalPhysicalShape_eq j w f hμ y (absorb y hy),map_add]
  exact add_sub_cancel_right _ _

/-- The main packet contribution is charged only once, next to the full
old frame, including ordinary, pulse and spare coordinates. -/
theorem terminalModelShape_components (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (y : Eu n) :
    terminalModelShape j w f y =
      (∑ i, terminalTensorStressRead j (f.rowModel w.C i w.point y)) +
        terminalTensorStressRead j (readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y)) := by
  simp only [terminalModelShape,terminalShapeModel,OldFrame.model,map_add,map_sum]

/-- Evaluate the model on the actual pair first, keeping the terminal
source point and the signed acceleration reader unchanged. -/
theorem terminalModelTensor_apply (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (y u v : Eu n) :
    terminalShapeModel w f y u v =
      (∑ i, ((fderiv ℝ (f.phase i) (w.point y) u*fderiv ℝ (f.phase i) (w.point y) v) *
        (f.gain w.C i y*f.modelWeight w.C i y)) • (EuclideanSpace.basisFun (Fin q) ℝ i)) +
      f.reader w.C y (packetAcceleration w.main w.center w.scale y u v) := by
  simp [terminalShapeModel,OldFrame.model,OldFrame.rowModel,readTensor,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,smul_smul,mul_assoc]

theorem terminalModelTensor_spare (f : OldFrame n p q) (C : ℝ) (i : Fin q) (hi : f.kind i = .spare)
    (point : Eu n → Eu n) (y : Eu n) : f.rowModel C i point y = 0 := by
  ext u v k
  simp [OldFrame.rowModel,OldFrame.modelWeight,hi]

/-- On an active donor's support there is an actual coordinate in this
same old frame. Its coefficient is one at positive terminal strength. -/
theorem terminalModelTensor_payer {J : ℕ} {K Ω : Set (Eu n)} {initial : MainPacket.Event Lab d → ℝ}
    {history : ShapePrices} (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (h : ShapeInputs J K Ω initial history w f) (j : Donor) (y : Eu n) (hy : y ∈ w.domain ∩ tsupport (w.b j))
    (hC : w.C ≠ 0) (u v : Eu n) :
    f.rowModel w.C (h.payerIndex j) w.point y u v =
      (w.donorFirst j (w.point y) u*w.donorFirst j (w.point y) v) •
        (EuclideanSpace.basisFun (Fin q) ℝ (h.payerIndex j)) := by
  obtain ⟨kind,cutoff,column⟩ := h.payerPlateau j y hy
  have first := h.payerFirst j y hy
  have gain : f.gain w.C (h.payerIndex j) y = w.C⁻¹ := by
    simp [OldFrame.gain,kind,cutoff,one_div]
  simp [OldFrame.rowModel,OldFrame.modelWeight,kind,gain,hC,first,smul_smul]

end Exact

section Budget

variable {n q p d J : ℕ} {Reg Lab Donor Copy S : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {K Ω : Set (Eu n)} {initial : MainPacket.Event Lab d → ℝ} {history : ShapePrices}

/-- All native derivatives of the complete operator error use the very
same order-zero linear change of tensor coordinates. No price for the
size of the reference model enters this estimate. -/
theorem terminalPhysicalShape_errorJets (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (hμ : 0<w.μ) (openO : IsOpen w.domain) (seen : w.observations ⊆ w.domain)
    (price : ℝ) (budget : JetBudget J nativeScale w.domain w.observations (shapeResidual w f) price)
    (absorb : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) :
    JetBudget J nativeScale w.domain w.observations (fun y => terminalPhysicalShape j w f y-terminalModelShape j w f y)
      (‖terminalTensorStressRead (q := q) j‖*price) := by
  let L := terminalTensorStressRead (q := q) j
  have same : EqOn (fun y => terminalPhysicalShape j w f y-terminalModelShape j w f y)
      (L ∘ shapeResidual w f) w.domain := terminalPhysicalShape_difference j w f hμ absorb
  refine ⟨(L.contDiff.comp_contDiffOn budget.1).congr same,mul_nonneg (norm_nonneg _) budget.2.1,?_⟩
  intro k hk y hy
  have smooth := budget.1.contDiffAt (openO.mem_nhds (seen hy))
  rw [((same.eventuallyEq_of_mem (openO.mem_nhds (seen hy))).iteratedFDeriv ℝ k).eq_of_nhds,
    L.iteratedFDeriv_comp_left smooth (by exact_mod_cast hk)]
  have bound : ‖iteratedFDeriv ℝ k (shapeResidual w f) y‖ ≤ price := by
    simpa only [nativeScale,one_pow,one_mul] using budget.2.2 k hk y hy
  simp only [nativeScale,one_pow,one_mul]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg L))

/-- Smoothness of the actual shape follows from the terminal reader and
the true Hessian. Individual old-row or reference-model smoothness need
not be passed a second time. -/
theorem terminalPhysicalShape_regular (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (hist : ShapeInputs J K Ω initial history w f)
    {R : ℝ} (reader : JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R)
    (absorb : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) :
    ContDiffOn ℝ J (terminalPhysicalShape j w f) w.domain := by
  let L := terminalCarrierReader w f
  have hμ := hist.valid.μ_pos
  have cancel : w.μ • (w.μ⁻¹ • w.Z) = w.Z := by rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  have hz : ContDiffOn ℝ ∞ w.Z w.domain := by
    rw [← cancel]
    exact hist.displacementSmooth.const_smul w.μ
  have full : ContDiffOn ℝ ∞ (w.old+w.Z) w.domain := hist.nativeOldSmooth.add hz
  have openO := hist.valid.openDomain
  have second : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (w.old+w.Z))) w.domain :=
    (full.fderiv_of_isOpen (m := ∞) openO (by simp)).fderiv_of_isOpen (m := ∞) openO (by simp)
  let E := fun y => readTensor (L y) (fderiv ℝ (fderiv ℝ (w.old+w.Z)) y)
  have hE : ContDiffOn ℝ J E w.domain :=
    ((ContinuousLinearMap.compL ℝ (Eu n) (Eu p) (Eu q)).contDiff.comp_contDiffOn reader.1).clm_comp
      (second.of_le (by simp))
  apply ((terminalTensorStressRead (q := q) j).contDiff.comp_contDiffOn (hE.const_smul w.μ⁻¹)).congr
  intro y hy
  rw [terminalPhysicalShape_eq j w f hμ y (absorb y hy)]
  change terminalTensorStressRead j ((_ - terminalShapeModel w f y) + terminalShapeModel w f y) = _
  rw [sub_add_cancel] <;> rfl

/-- Distance in the genuine product operator norm, with ordinary
Fréchet derivatives of both the installed and purchasing models. -/
theorem terminalPhysicalShape_jetDistance (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : Window Reg Lab Donor Copy n d p)
    (f : OldFrame n p q) (hist : ShapeInputs J K Ω initial history w f) (hJ : 1 ≤ J)
    {R price : ℝ} (reader : JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R)
    (budget : JetBudget J nativeScale w.domain w.observations (shapeResidual w f) price)
    (absorb : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y)
    (y : Eu n) (hy : y ∈ w.observations) :
    DifferentiableAt ℝ (terminalPhysicalShape j w f) y ∧ DifferentiableAt ℝ (terminalModelShape j w f) y ∧
    dist (physicalShapeJetAt (terminalPhysicalShape j w f) y) (physicalShapeJetAt (terminalModelShape j w f) y) ≤
      ‖terminalTensorStressRead (q := q) j‖ * price := by
  let real := terminalPhysicalShape j w f
  let model := terminalModelShape j w f
  let delta := fun x => real x-model x
  have paid := terminalPhysicalShape_errorJets j w f hist.valid.μ_pos hist.valid.openDomain hist.valid.observed price budget absorb
  have hone : (1 : ℕ∞ω) ≤ J := by exact_mod_cast hJ
  have obs := hist.valid.openDomain.mem_nhds (hist.valid.observed hy)
  have hr : DifferentiableAt ℝ real y :=
    (((terminalPhysicalShape_regular j w f hist reader absorb).of_le hone).contDiffAt obs).differentiableAt_one
  have hd : DifferentiableAt ℝ delta y := ((paid.1.of_le hone).contDiffAt obs).differentiableAt_one
  have hmodel : model = fun x => real x-delta x := by funext x; dsimp [delta]; abel
  have hm : DifferentiableAt ℝ model y := by
    rw [hmodel]
    exact hr.sub hd
  have sub : fderiv ℝ real y-fderiv ℝ model y = fderiv ℝ delta y := (hr.hasFDerivAt.sub hm.hasFDerivAt).fderiv.symm
  refine ⟨hr,hm,?_⟩
  change max (dist (real y) (model y)) (dist (fderiv ℝ real y) (fderiv ℝ model y)) ≤ _
  apply max_le
  · simpa only [dist_eq_norm,nativeScale,pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.2.2 0 (Nat.zero_le _) y hy
  · rw [dist_eq_norm,sub]
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one] using paid.2.2 1 hJ y hy

/-- The recentered terminal immersion in the atlas has the identical
complete stress operator on the open update domain. The finite frame
and the normalization are those of this same terminal packet. -/
theorem terminalPhysicalShape_nativePosition (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (hμ : 0<w.μ)
    (physicalOld physicalNew : Eu n → Eu p) {O : Set (Eu n)} (hO : IsOpen O)
    (old : EqOn w.old (nativePosition physicalOld w.center w.scale) O)
    (installed : ∀ y ∈ O, physicalNew =ᶠ[𝓝 (w.point y)]
      NativeShapePhysicalization.physicalUpdate physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) :
    let G := nativePosition physicalNew w.center w.scale
    let C := physicalMaterialShapeRow j w.μ G (terminalCarrierFrame w f) (terminalHeldStrength f w.C)
    ∀ y ∈ O, physicalShapeJetAt C y = physicalShapeJetAt (terminalPhysicalShape j w f) y := by
  intro G C
  obtain ⟨_,columns,_⟩ := terminal_native_shape_identity w f physicalOld physicalNew hO hμ old installed
  have eqn : EqOn C (terminalPhysicalShape j w f) O := by
    intro z hz
    ext s i
    change integerFeedbackStressRead j (normalizedNormalShapeRow w.μ G (terminalCarrierColumn w f i) z) s =
      integerFeedbackStressRead j (normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i) z) s
    rw [columns i hz]
  intro y hy
  exact Prod.ext (eqn hy) ((eqn.eventuallyEq_of_mem (hO.mem_nhds hy)).fderiv_eq)

end Budget

section FourPart

open Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.TerminalMetricBudget.InstalledPacket

variable {n q : ℕ} {Reg Ord Res Ax Mode Site κ G S : Type*}
  [Fintype Reg] [Fintype κ] [Fintype G] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)]
  [∀ x, CompleteSpace (Fib x)]

local notation "Dom" => Eu n

/-- The same four-part realization supplies the acceleration, the actual
projected terminal shape, its normal reader and the complete stress error.
The positive admissible size is chosen before late weights and ratios. -/
theorem exists_fourPart_terminalPhysicalShape_budget
    (J : ℕ) (hJ : 1 ≤ J) (j : S ≃ₗ[ℝ] SymmetricSquare Dom) (T : TerminalFourierData Reg Res Mode Dom Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site Dom)
    (initial : MainPacket.Event (Label base) (criticalDim n) → ℝ) (K Ω : Set Dom)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e) :
    ∃ K₀ > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ history : ShapePrices, ∃ η > (0:ℝ), ∃ K_C > (0:ℝ),
    ∀ (weight : Ord → Dom → ℝ) (pulseAmp pulseE : Dom → ℝ)
      (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
    let data : SlowDebit.FourPartData Ord Res Ax Mode Site Dom :=
      { base with
        ordinaryWeight := weight, pulseAmplitude := pulseAmp, pulseEnergy := pulseE,
        ordinaryRatio := rOrd, pulseRatio := rPulse, terminalRatio := rTerm }
    ∀ (w : Window Reg (Label data) κ G n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : Dom) → Fin 2 → Fib x) (Q : (x : Dom) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → Dom → E (criticalDim n)) (ρ : Ax → Dom → ℝ) (phase : Ax → Dom → ℝ),
    let Tact := {T with cosAccel := a, sinAccel := b}
    T.PreservesEnergy a b → w.main = packet Tact data Q axis →
    w.receiverSize = receivingScale data axis ρ →
    w.receiverFirst = receivingFirst data (fun i => fderiv ℝ (phase i)) →
    w.C = C → w.μ = A*data.terminalRatio → w.μ ≤ η →
    (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
    ∀ h : ShapeInputs J K Ω initial history w frame,
      let bill := ‖terminalTensorStressRead (q := q) j‖*(K₀ / C ^ 2 + K_C*(w.eOld+w.t+w.μ))
      JetBudget J nativeScale w.domain w.observations
        (fun y => terminalPhysicalShape j w frame y-terminalModelShape j w frame y) bill ∧
      (∀ y ∈ w.observations, DifferentiableAt ℝ (terminalPhysicalShape j w frame) y ∧
        DifferentiableAt ℝ (terminalModelShape j w frame) y ∧
        dist (physicalShapeJetAt (terminalPhysicalShape j w frame) y)
          (physicalShapeJetAt (terminalModelShape j w frame) y) ≤ bill) ∧
      (∀ y ∈ w.domain, ∀ u v : Dom, terminalShapeModel w frame y u v =
        frame.model C w.point y u v+frame.reader C y (installedAcceleration Tact data Q axis w.center w.scale y u v)) ∧
      ReadsTrueShape h.physicalOld w.old (w.μ⁻¹ • w.Z) w.center w.scale w.μ h.stageSlope (frame.reader C) w.domain := by
  obtain ⟨K₀,positive,shape⟩ := Installation.TerminalShapeBudget.InstalledPacket.exists_four_part_terminal_shape_budget_uniform_ratios
    (κ := κ) (G := G) (q := q) J T base initial K Ω hK hΩ hKΩ hφ hψ hi
  refine ⟨K₀,positive,?_⟩
  intro C hC history
  obtain ⟨η,hη,K_C,hKC,applyShape⟩ := shape C hC history
  obtain ⟨r,hr,Dcost,_,read⟩ := exists_reader_price (n := n) (N := criticalDim n) (q := q) J history.elliptic history.firsts
    history.reader history.elliptic_pos history.firsts.coe_nonneg history.reader.coe_nonneg
  refine ⟨min η r,lt_min hη hr,K_C,hKC,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w frame A a b Q axis ρ phase Tact
    energy actual size first sameC amplitude small unit h bill
  obtain ⟨residual,accel,projection,_,trueShape⟩ := applyShape weight pulseAmp pulseE rOrd rPulse rTerm
    w frame A a b Q axis ρ phase energy actual size first sameC amplitude (small.trans (min_le_left _ _)) unit h
  obtain ⟨_,reader,_⟩ := read w.μ h.valid.μ_pos (small.trans (min_le_right _ _))
    w.domain w.observations h.valid.openDomain h.valid.observed w.old (w.μ⁻¹ • w.Z) (frame.reader w.C)
    h.nativeOldSmooth h.displacementSmooth h.lower h.firstOld h.firstDisplacement h.oldReading h.normalReading
  have absorb (y : Dom) (hy : y ∈ w.domain) : (terminalCarrierReader w frame y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w frame y := by
    simpa only [terminalCarrierReader,sameC] using projection y hy
  refine ⟨terminalPhysicalShape_errorJets j w frame h.valid.μ_pos h.valid.openDomain h.valid.observed _ residual absorb,
    fun y hy => terminalPhysicalShape_jetDistance j w frame h hJ reader residual absorb y hy,?_,trueShape⟩
  intro y hy u v
  change frame.model w.C w.point y u v + frame.reader w.C y (packetAcceleration w.main w.center w.scale y u v) = _
  rw [sameC,accel y hy u v]

end FourPart

section Split

variable {n q : ℕ} {S N : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Apply the same fixed physical target coordinates to both complete
operators. This also covers a specified projection to the held and
complementary coordinate blocks. -/
def terminalTargetChange (T : Eu q →L[ℝ] N) : (S →L[ℝ] Eu q) →L[ℝ] (S →L[ℝ] N) :=
  ContinuousLinearMap.compL ℝ S (Eu q) N T

theorem terminalTargetChange_jet (T : Eu q →L[ℝ] N) (real model : Eu n → S →L[ℝ] Eu q) (y : Eu n)
    (hr : DifferentiableAt ℝ real y) (hm : DifferentiableAt ℝ model y) :
    dist (physicalShapeJetAt (fun z => T.comp (real z)) y) (physicalShapeJetAt (fun z => T.comp (model z)) y) ≤
      ‖terminalTargetChange (S := S) T‖*dist (physicalShapeJetAt real y) (physicalShapeJetAt model y) := by
  let L := terminalTargetChange (S := S) T
  have ar : fderiv ℝ (fun z => T.comp (real z)) y = L.comp (fderiv ℝ real y) :=
    (L.hasFDerivAt.comp y hr.hasFDerivAt).fderiv
  have am : fderiv ℝ (fun z => T.comp (model z)) y = L.comp (fderiv ℝ model y) :=
    (L.hasFDerivAt.comp y hm.hasFDerivAt).fderiv
  let cost := dist (physicalShapeJetAt real y) (physicalShapeJetAt model y)
  have hval : ‖real y-model y‖ ≤ cost := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have hder : ‖fderiv ℝ real y-fderiv ℝ model y‖ ≤ cost := by
    with_unfolding_all rw [← @dist_eq_norm (Eu n →L[ℝ] S →L[ℝ] Eu q) ContinuousLinearMap.toSeminormedAddCommGroup]
    exact le_max_right _ _
  change max (dist (L (real y)) (L (model y))) (dist (fderiv ℝ _ y) (fderiv ℝ _ y)) ≤ ‖L‖*cost
  apply max_le
  · rw [dist_eq_norm,← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hval (norm_nonneg L))
  · rw [ar,am]
    with_unfolding_all rw [@dist_eq_norm (Eu n →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup]
    rw [← ContinuousLinearMap.comp_sub]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hder (norm_nonneg L))

end Split

section ActualRows

variable {n q p d J : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  {K Ω : Set (Eu n)} {initial : MainPacket.Event Lab d → ℝ} {history : ShapePrices}

/-- Coefficient of each physical old position in the normalized terminal
model. The purchased gain cancels the ordinary diagonal strength exactly. -/
def oldFrameSquareScale (f : OldFrame n p q) (i : Fin q) (y : Eu n) : ℝ :=
  match f.kind i with
  | .ordinary => 1
  | .pulse => f.pulseAmplitude i y*‖f.pulseAcceleration i y‖
  | .spare => 0

theorem oldFrameSquareScale_eq (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (h : ShapeInputs J K Ω initial history w f) (i : Fin q) (y : Eu n) (hy : y ∈ w.domain) :
    f.gain w.C i y*f.modelWeight w.C i y = oldFrameSquareScale f i y := by
  cases hi : f.kind i with
  | ordinary =>
    obtain ⟨hlo,hhi⟩ := h.cutoff_range i y hy hi
    have hC : 0 < w.C := zero_lt_one.trans_le h.valid.C_ge
    have nonzero : f.gain w.C i y ≠ 0 := by
      have positive : 0 < 1-f.cutoff i y+f.cutoff i y/w.C := by
        by_cases one : f.cutoff i y = 1
        · rw [one,sub_self,zero_add]
          exact one_div_pos.mpr hC
        · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne hhi one)) (div_nonneg hlo hC.le)
      simpa only [OldFrame.gain,hi] using positive.ne'
    simp [OldFrame.modelWeight,oldFrameSquareScale,hi,nonzero]
  | pulse => simp [OldFrame.gain,OldFrame.modelWeight,oldFrameSquareScale,hi]
  | spare => simp [OldFrame.gain,OldFrame.modelWeight,oldFrameSquareScale,hi]

theorem terminalModelShape_actual_frame (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q)
    (h : ShapeInputs J K Ω initial history w f) (y : Eu n) (hy : y ∈ w.domain) (u v : Eu n) :
    terminalShapeModel w f y u v =
      (∑ i, ((fderiv ℝ (f.phase i) (w.point y) u*fderiv ℝ (f.phase i) (w.point y) v) *
        oldFrameSquareScale f i y) • (EuclideanSpace.basisFun (Fin q) ℝ i)) +
      f.reader w.C y (packetAcceleration w.main w.center w.scale y u v) := by
  rw [terminalModelTensor_apply]
  simp only [oldFrameSquareScale_eq w f h _ y hy]

end ActualRows

section Stable

open CriticalEmbedding.NewBatch07.Sublevel

variable {n q p d : ℕ} {Reg Lab Donor Copy S N P Z «ι» : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Fintype «ι»] [DecidableEq «ι»]

/-- The signed reference windows are chosen before any later terminal
row price. Their radius applies to the complete physical stress operator
in the fixed target coordinates, including its true first derivative.
The remaining comparison is with the explicit four-part model. -/
theorem terminalPhysicalShape_signed_floors (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ (Eu n)) (C₀ : S →L[ℝ] N)
    (d₀ : Eu n →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ (Eu n)) (direction : P →L[ℝ] StrongDual ℝ (Eu n))
    (σ : C₀.ker) (sign : ℝ) (frame : Fin 2 → StrongDual ℝ (Eu n)) (δ : ℝ) (guard : Set (StrongDual ℝ (Eu n)))
    (win : FullShapeSpectralWindow j metric e C₀ d₀ u direction σ sign frame δ guard)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ (Eu n)) (p₀ : P)
    (ψ : (S →L[ℝ] N) × Z → P) (z : Z) (rad : ℝ) (menu : Finset (ℕ × Z)) (order : ℕ) (floor : ℝ)
    (angular : MovingOrdinaryQuadraticFloorOn j C₀ chart σ sign p₀ ψ z rad menu order floor) :
    ∃ ρ k : ℝ, ∃ g : ℚ, 0<ρ ∧ 0<k ∧ 0<rad ∧ 0<floor ∧
      ∀ (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (target : Eu q →L[ℝ] N) (y : Eu n) (price : ℝ),
        let real := terminalPhysicalShape j w f
        let model := terminalModelShape j w f
        let C := fun x => target.comp (real x)
        let correctedModel := fun x => target.comp (model x)
        DifferentiableAt ℝ real y → DifferentiableAt ℝ model y →
        dist (physicalShapeJetAt real y) (physicalShapeJetAt model y) ≤ ‖terminalTensorStressRead (q := q) j‖*price →
        ‖terminalTargetChange (S := S) target‖*(‖terminalTensorStressRead (q := q) j‖*price)+
          dist (physicalShapeJetAt correctedModel y) (C₀,d₀) < ρ →
        HeldPhysicalSpectralMark j e C₀ (C y) σ sign guard g k ∧
          HeldMovingAngularTests j C₀ (C y) chart σ sign ψ z rad menu order floor := by
  obtain ⟨rs,k,g,hrs,hk,branch⟩ := heldSpectralMark_ball j metric e C₀ d₀ u direction σ sign frame δ guard win
  obtain ⟨hrad,hfloor,ra,hra,tests⟩ := heldMovingAngularTests_ball j C₀ chart σ sign p₀ ψ z rad menu order floor angular
  refine ⟨min rs ra,k,g,lt_min hrs hra,hk,hrad,hfloor,?_⟩
  intro w f target y price real model C correctedModel hd hm actual small
  let A := physicalShapeJetAt C y
  let F := physicalShapeJetAt correctedModel y
  have bridge : dist A F ≤ ‖terminalTargetChange (S := S) target‖*(‖terminalTensorStressRead (q := q) j‖*price) :=
    (terminalTargetChange_jet target real model y hd hm).trans
      (mul_le_mul_of_nonneg_left actual (ContinuousLinearMap.opNorm_nonneg _))
  have hnear : dist A (C₀,d₀) < min rs ra :=
    lt_of_le_of_lt ((dist_triangle A F (C₀,d₀)).trans (add_le_add bridge le_rfl)) small
  have fst : dist (C y) C₀ ≤ dist A (C₀,d₀) := le_max_left _ _
  exact ⟨branch A (hnear.le.trans (min_le_left _ _)),tests _ (lt_of_le_of_lt fst (lt_of_lt_of_le hnear (min_le_right _ _)))⟩

end Stable

section Reference

open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance tscRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance tscSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem terminalSquare_originalStress {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ : StrongDual ℝ V) (s : S) :
    integerFeedbackStressRead j (ξ.smulRight ξ) s = supportedRankCovectorSquare ξ.toLinearMap (j s) := by
  let L := (integerFeedbackStressRead j (ξ.smulRight ξ)).toLinearMap.comp j.symm.toLinearMap
  let R := supportedRankCovectorSquare ξ.toLinearMap
  have same : L.comp (symmetricSquareQuotient V) = R.comp (symmetricSquareQuotient V) := by
    apply TensorProduct.ext'
    intro a b
    change integerFeedbackStressRead j (ξ.smulRight ξ) (j.symm (symmetricSquareProduct V a b)) =
      supportedRankCovectorSquare ξ.toLinearMap (symmetricSquareProduct V a b)
    rw [integerFeedbackStressRead_product,supportedRankCovectorSquare_product]
    change (ξ a*ξ b+ξ b*ξ a)/2 = ξ a*ξ b
    ring
  have agree : L = R := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun same t
  have actual := DFunLike.congr_fun agree (j s)
  change integerFeedbackStressRead j (ξ.smulRight ξ) (j.symm (j s)) = _ at actual
  simpa only [j.symm_apply_apply] using actual

/-- In a chart the square read by the terminal reconstruction evaluates
the reference normal spray on the actual tensor in the stress fiber.
The spectral kernel stress is transported through its source map. -/
private local instance tscTangentNormed (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance tscTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance tscTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

theorem terminalSquare_referenceNormalSpray (x : M) (j : S ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x))
    (stress : (stressBundleCore I M).Fiber x) (ξ : StrongDual ℝ (TangentSpace I x)) :
    integerFeedbackStressRead j (ξ.smulRight ξ) (j.symm (stressFiberEquiv I M x stress)) =
      Stress.referenceNormalSprayStressQuadratic I M x stress ξ := by
  exact (terminalSquare_originalStress j ξ (j.symm (stressFiberEquiv I M x stress))).trans <| by
    rw [j.apply_symm_apply]
    exact ((Stress.referenceNormalSprayStressQuadratic_spec (I := I) x).2 stress ξ).symm

end Reference

/-- A single already elected positive radius buys the leading term before
history fixes its own subleading price. A reserved half-radius pays the
explicit model-to-reference gap, including a nonzero gap. -/
theorem exists_terminalShape_guard_prices {ρ gain K₀ : ℝ} (hρ : 0<ρ) (gainNonneg : 0≤gain) (leading : 0≤K₀) :
    ∃ Cmin : ℝ, 1 ≤ Cmin ∧ ∀ C ≥ Cmin, ∀ K_C ≥ (0:ℝ), ∃ δ : ℝ, 0<δ ∧
      ∀ late gap : ℝ, 0 ≤ late → late ≤ δ → gap ≤ ρ/2 →
        gain * (K₀ / C ^ 2 + K_C * late) + gap < ρ := by
  let Cmin := max (1:ℝ) (4*gain*K₀/ρ)
  refine ⟨Cmin,le_max_left _ _,?_⟩
  intro C hC K_C hKC
  have large : 1≤C := (le_max_left _ _).trans hC
  have cp : 0<C := zero_lt_one.trans_le large
  have buy : 4*gain*K₀ ≤ C*ρ := (div_le_iff₀ hρ).mp ((le_max_right _ _).trans hC)
  have sq : C ≤ C ^ 2 := by nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr large)]
  have old : gain * (K₀ / C ^ 2) ≤ ρ / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos cp)).mpr
    nlinarith only [buy,mul_le_mul_of_nonneg_right sq hρ.le]
  let L := gain*K_C
  have pos : 0<1+L := by dsimp [L]; positivity
  refine ⟨(ρ/4)/(1+L),div_pos (by linarith) pos,?_⟩
  intro late gap hp small model
  have available := (le_div_iff₀ pos).mp small
  have subleading : gain*(K_C*late) < ρ/4 := by
    by_cases hz : late=0
    · rw [hz,mul_zero,mul_zero]
      linarith
    · have hlt : 0<late := lt_of_le_of_ne hp (Ne.symm hz)
      dsimp [L] at available
      nlinarith only [available,hlt]
  linarith only [old,subleading,model,mul_add gain (K₀ / C ^ 2) (K_C * late)]

end CriticalEmbedding.Endpoint
