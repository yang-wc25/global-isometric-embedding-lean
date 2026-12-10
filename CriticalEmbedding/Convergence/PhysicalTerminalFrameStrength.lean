import CriticalEmbedding.Convergence.PhysicalSourceRowGeometry
import CriticalEmbedding.Installation.TerminalShapeBudget

/-! The unweighted frame and the diagonal have distinct inputs. The normal
isometry is assembled from its actual basis columns. Only ordinary cutoffs
enter the diagonal. The TB07 terminal transport is applied to the adjoint
of the unweighted frame and to the old reader as two separate operators. -/
noncomputable section
open Set Function Filter Manifold IsManifold GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology NNReal
namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.DonorGramJets (nativeScale)
open Smoothing NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance ptfsFirstNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E k) := inferInstance
private local instance ptfsFirstSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E k) := inferInstance
private local instance ptfsSecondNorm {n k : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E k) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ptfsSecondSpace {n k : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E k) := inferInstance

variable {n k q : ℕ}
local notation "X" => E n
local notation "Y" => E k
local notation "Q" => E q

/-- Raw material observations required separately in the operator price.
The reader and its row errors do not record derivatives of the unweighted
basis columns or smoothness of the individual scalar cutoffs. -/
structure TerminalOldOperatorMaterials (J : ℕ) (O Z : Set X) (f : OldFrame n k q)
    (basisCost cutoffCost : Fin q → ℝ≥0) : Prop where
  basisSmooth : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ f.frame x (EuclideanSpace.single i 1)) O
  basisJet : ∀ i, JetBudget J nativeScale O Z (fun x ↦ f.frame x (EuclideanSpace.single i 1)) (basisCost i)
  cutoffSmooth : ∀ i, f.kind i = .ordinary → ContDiffOn ℝ ∞ (f.cutoff i) O
  cutoffJet : ∀ i, f.kind i = .ordinary → JetBudget J nativeScale O Z (f.cutoff i) (cutoffCost i)

private theorem native_operator_material_at_width {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {K U O Z : Set X} (hO : IsOpen O) (hZ : Z ⊆ O) (c : X) (s : {r : ℝ // 0 < r})
    (previous : {r : ℝ // 0 < r}) (small : (s : ℝ) ≤ previous)
    (inside : ∀ x ∈ O, c+(s : ℝ) • x ∈ U) (sample : ∀ x ∈ Z, c+(s : ℝ) • x ∈ K)
    {f u : X → V} (smooth : ContDiffOn ℝ ∞ f U) {C : ℝ≥0}
    (raw : ∀ j ≤ J, ∀ y ∈ K, (previous : ℝ)^j*‖iteratedFDeriv ℝ j f y‖ ≤ C)
    (same : EqOn u (fun x ↦ f (c+(s : ℝ) • x)) O) :
    ContDiffOn ℝ ∞ u O ∧ JetBudget J nativeScale O Z u C := by
  let a := fun x : X ↦ c+(s : ℝ) • x
  have affine : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have regular : ContDiffOn ℝ ∞ u O := (smooth.comp affine.contDiffOn inside).congr same
  refine ⟨regular,regular.of_le (by simp),C.property,?_⟩
  intro j hj x hx
  have germ := ((same.eventuallyEq_of_mem (hO.mem_nhds (hZ hx))).iteratedFDeriv ℝ j).eq_of_nhds
  have scaling := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    f c (inv_ne_zero s.property.ne') j x
  simp only [inv_inv] at scaling
  rw [germ,scaling,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg s.property.le _)]
  simp only [nativeScale,one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le small j) (norm_nonneg _)).trans
    (raw j hj _ (sample x hx))

private theorem native_operator_material {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {K U O Z : Set X} (hO : IsOpen O) (hZ : Z ⊆ O) (c : X) (s : {r : ℝ // 0 < r})
    (small : (s : ℝ) ≤ 1) (inside : ∀ x ∈ O, c+(s : ℝ) • x ∈ U) (sample : ∀ x ∈ Z, c+(s : ℝ) • x ∈ K)
    {f u : X → V} (smooth : ContDiffOn ℝ ∞ f U) {C : ℝ≥0}
    (raw : ∀ j ≤ J, ∀ y ∈ K, ‖iteratedFDeriv ℝ j f y‖ ≤ C)
    (same : EqOn u (fun x ↦ f (c+(s : ℝ) • x)) O) :
    ContDiffOn ℝ ∞ u O ∧ JetBudget J nativeScale O Z u C := by
  refine native_operator_material_at_width hO hZ c s nativeScale small inside sample smooth (C := C) ?_ same
  intro j hj y hy
  simpa only [nativeScale,one_pow,one_mul] using raw j hj y hy

/-- A fixed finite menu of physical source columns and cutoffs admits prices
before the incoming window or its scale is realized. A later chart supplies
only its actual pointwise identifications with the chosen material columns.
The entire open chart controls smoothness and the compact observations control
the finite prices. -/
theorem exists_compact_oldOperatorMaterials {H : Type*} [Fintype H] (J : ℕ)
    (U K : H → Set X) (openU : ∀ a, IsOpen (U a)) (compact : ∀ a, IsCompact (K a))
    (body : ∀ a, K a ⊆ U a) (basis : H → Fin q → X → Y) (cutoff : H → Fin q → X → ℝ)
    (smoothB : ∀ a i, ContDiffOn ℝ ∞ (basis a i) (U a)) (smoothC : ∀ a i, ContDiffOn ℝ ∞ (cutoff a i) (U a)) :
    ∃ B C : ℝ≥0, ∀ (O Z : Set X), IsOpen O → Z ⊆ O → ∀ (f : OldFrame n k q) (src : Fin q → H)
      (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      (∀ i x, x ∈ O → c+(s : ℝ) • x ∈ U (src i)) → (∀ i x, x ∈ Z → c+(s : ℝ) • x ∈ K (src i)) →
      (∀ i, EqOn (fun x ↦ f.frame x (EuclideanSpace.single i (1 : ℝ))) (fun x ↦ basis (src i) i (c+(s : ℝ) • x)) O) →
      (∀ i, f.kind i = .ordinary → EqOn (f.cutoff i) (fun x ↦ cutoff (src i) i (c+(s : ℝ) • x)) O) →
      TerminalOldOperatorMaterials J O Z f (fun _ ↦ B) (fun _ ↦ C) := by
  have price {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : H → Fin q → X → V)
      (smooth : ∀ a i, ContDiffOn ℝ ∞ (g a i) (U a)) :
      ∃ P : ℝ≥0, ∀ a i j, j ≤ J → ∀ x ∈ K a, ‖iteratedFDeriv ℝ j (g a i) x‖ ≤ P := by
    obtain ⟨P,hP,cost⟩ := exists_compact_coefficient_jet_price (fun t : H × Fin q ↦ K t.1)
      (fun t ↦ compact t.1) (fun t ↦ g t.1 t.2) (fun t x hx ↦
        (smooth t.1 t.2).contDiffAt ((openU t.1).mem_nhds (body t.1 hx))) 0 J
    refine ⟨⟨P,hP⟩,?_⟩
    intro a i j hj x hx
    change ‖iteratedFDeriv ℝ j (g a i) x‖ ≤ P
    simpa only [Nat.add_zero] using cost (a,i) j hj x hx
  obtain ⟨B,basisPrice⟩ := price basis smoothB
  obtain ⟨C,cutoffPrice⟩ := price cutoff smoothC
  refine ⟨B,C,?_⟩
  intro O Z hO hZ f src c s small inside sample cols masks
  have cb := fun i ↦ native_operator_material hO hZ c s small (inside i) (sample i)
    (smoothB (src i) i) (C := B) (basisPrice (src i) i) (cols i)
  have ct := fun i ord ↦ native_operator_material hO hZ c s small (inside i) (sample i)
    (smoothC (src i) i) (C := C) (cutoffPrice (src i) i) (masks i ord)
  exact ⟨fun i ↦ (cb i).1,fun i ↦ (cb i).2,fun i hi ↦ (ct i hi).1,fun i hi ↦ (ct i hi).2⟩

private theorem operator_const_jet {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (J : ℕ) (O Z : Set X) (u : U) : JetBudget J nativeScale O Z (fun _ ↦ u) ‖u‖ := by
  refine ⟨contDiffOn_const,norm_nonneg _,?_⟩
  intro d _ x _
  cases d with
  | zero => simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,le_rfl]
  | succ d =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d) u,Pi.zero_apply,norm_zero,mul_zero]
    exact norm_nonneg _

private theorem operator_apply_jet {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℕ} {O Z : Set X} (ho : IsOpen O) (hz : Z ⊆ O)
    (L : U →L[ℝ] V) {f : X → U} {C : ℝ} (paid : JetBudget J nativeScale O Z f C) :
    JetBudget J nativeScale O Z (L ∘ f) (‖L‖*C) := by
  refine ⟨L.contDiff.comp_contDiffOn paid.1,mul_nonneg (norm_nonneg _) paid.2.1,?_⟩
  intro d hd x hx
  have reg := paid.1.contDiffAt (ho.mem_nhds (hz hx))
  rw [L.iteratedFDeriv_comp_left reg (by exact_mod_cast hd)]
  simp only [nativeScale,one_pow,one_mul]
  apply (L.norm_compContinuousMultilinearMap_le _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [nativeScale,one_pow,one_mul] using paid.2.2 d hd x hx

private theorem operator_jet_sum {U I : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {J : ℕ} {O Z : Set X} (ho : IsOpen O) (hz : Z ⊆ O) (t : Finset I) (f : I → X → U) (C : I → ℝ)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (f i) O) (raw : ∀ i, JetBudget J nativeScale O Z (f i) (C i)) :
    ContDiffOn ℝ ∞ (∑ i ∈ t, f i) O ∧ JetBudget J nativeScale O Z (∑ i ∈ t, f i) (∑ i ∈ t, C i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have z : (0 : X → U) = fun _ ↦ (0 : U) := funext fun _ ↦ rfl
    rw [z]
    exact ⟨contDiffOn_const,by simpa only [norm_zero] using operator_const_jet J O Z (0 : U)⟩
  | insert a t h ih =>
    simp only [Finset.sum_insert h]
    exact ⟨(smooth a).add ih.1,JetBudget.add ho hz (raw a) ih.2⟩

/-- Each material coordinate contributes a fixed rank-one operator. -/
def terminalColumnInsertion (k : ℕ) (i : Fin q) : E k →L[ℝ] (Q →L[ℝ] E k) :=
  ContinuousLinearMap.smulRightL ℝ Q (E k) (EuclideanSpace.proj i)

def terminalBasisOperatorPrice (k : ℕ) (basisCost : Fin q → ℝ≥0) : ℝ :=
  ∑ i, ‖terminalColumnInsertion k i‖*(basisCost i : ℝ)

def terminalDiagonalPrice (cutoffCost : Fin q → ℝ≥0) : ℝ :=
  ∑ i, ‖terminalColumnInsertion q i‖*
    (‖(ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ) : Q)‖*(1+(cutoffCost i : ℝ)))

private theorem operator_basis_sum (B : X → Q →L[ℝ] Y) :
    B = ∑ i : Fin q, (terminalColumnInsertion k i) ∘ (fun x ↦ B x (EuclideanSpace.single i 1)) := by
  classical
  funext x
  apply ContinuousLinearMap.ext
  intro v
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand : ∑ i, v i • e i = v := e.sum_repr v
  have h := congrArg (B x) expand
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [Finset.sum_apply,ContinuousLinearMap.sum_apply]
  change B x v = ∑ i : Fin q, v i • B x (EuclideanSpace.single i (1 : ℝ))
  simpa only [e,EuclideanSpace.basisFun_apply] using h.symm

theorem TerminalOldOperatorMaterials.unweighted {J : ℕ} {O Z : Set X} {f : OldFrame n k q}
    {basisCost cutoffCost : Fin q → ℝ≥0} (raw : TerminalOldOperatorMaterials J O Z f basisCost cutoffCost)
    (ho : IsOpen O) (hz : Z ⊆ O) :
    let B := fun y ↦ (f.frame y).toContinuousLinearMap
    ContDiffOn ℝ ∞ B O ∧ JetBudget J nativeScale O Z B (terminalBasisOperatorPrice k basisCost) := by
  intro B
  let U := fun (i : Fin q) x ↦ f.frame x (EuclideanSpace.single i (1 : ℝ))
  have paid := operator_jet_sum ho hz Finset.univ (fun i ↦ terminalColumnInsertion k i ∘ U i)
    (fun i ↦ ‖terminalColumnInsertion k i‖*(basisCost i : ℝ))
    (fun i ↦ (terminalColumnInsertion k i).contDiff.comp_contDiffOn (raw.basisSmooth i))
    (fun i ↦ operator_apply_jet ho hz _ (raw.basisJet i))
  have same : B = ∑ i : Fin q, terminalColumnInsertion k i ∘ U i := operator_basis_sum B
  rw [same]
  exact paid

/-- The ordinary gain equals 1+(1/C−1)χ. Its variable multiplier has
absolute value at most one on the full allowed interval C≥1. -/
private theorem gain_jet {J : ℕ} {O Z : Set X} {f : OldFrame n k q}
    {basisCost cutoffCost : Fin q → ℝ≥0} (raw : TerminalOldOperatorMaterials J O Z f basisCost cutoffCost)
    (ho : IsOpen O) (hz : Z ⊆ O) {C : ℝ} (hC : 1 ≤ C) (i : Fin q) :
    ContDiffOn ℝ ∞ (f.gain C i) O ∧ JetBudget J nativeScale O Z (f.gain C i) (1+(cutoffCost i : ℝ)) := by
  have one : JetBudget J nativeScale O Z (fun _ ↦ (1 : ℝ)) 1 := by
    simpa only [norm_one] using operator_const_jet J O Z (1 : ℝ)
  by_cases ord : f.kind i = .ordinary
  · let d := C⁻¹-1
    have hi : C⁻¹ ≤ 1 := by
      rw [inv_eq_one_div]
      exact (div_le_one (zero_lt_one.trans_le hC)).mpr hC
    have bound : |d| ≤ 1 := abs_le.mpr ⟨by dsimp [d]; linarith only [inv_nonneg.mpr (zero_le_one.trans hC)],
      by dsimp [d]; linarith only [hi]⟩
    have same : f.gain C i = (fun _ ↦ (1 : ℝ)) + d • f.cutoff i := by
      funext y
      simp only [OldFrame.gain,ord,Pi.add_apply,Pi.smul_apply,smul_eq_mul,d,div_eq_mul_inv]
      ring
    rw [same]
    refine ⟨contDiffOn_const.add ((raw.cutoffSmooth i ord).const_smul d),?_⟩
    exact (JetBudget.add ho hz one (JetBudget.const_smul ho hz d (raw.cutoffJet i ord))).le
      (add_le_add (le_refl 1) (mul_le_of_le_one_left (cutoffCost i).property bound))
  · have same : f.gain C i = fun _ ↦ (1 : ℝ) := by
      funext x
      cases h : f.kind i <;> simp_all [OldFrame.gain]
    rw [same]
    exact ⟨contDiffOn_const,one.le (by linarith only [(cutoffCost i).property])⟩

theorem TerminalOldOperatorMaterials.held {J : ℕ} {O Z : Set X} {f : OldFrame n k q}
    {basisCost cutoffCost : Fin q → ℝ≥0} (raw : TerminalOldOperatorMaterials J O Z f basisCost cutoffCost)
    (ho : IsOpen O) (hz : Z ⊆ O) {C : ℝ} (hC : 1 ≤ C) :
    ContDiffOn ℝ ∞ (terminalHeldStrength f C) O ∧
      JetBudget J nativeScale O Z (terminalHeldStrength f C) (terminalDiagonalPrice cutoffCost) := by
  let L := fun i : Fin q ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ) : Q)
  have col (i : Fin q) : (fun x ↦ terminalHeldStrength f C x (EuclideanSpace.single i (1 : ℝ))) =
      L i ∘ f.gain C i := by
    funext x
    simpa only [L,Function.comp_apply,EuclideanSpace.basisFun_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using terminalHeldStrength_basis f C x i
  have rep := operator_basis_sum (terminalHeldStrength f C)
  simp_rw [col] at rep
  rw [rep]
  exact operator_jet_sum ho hz Finset.univ (fun i ↦ terminalColumnInsertion q i ∘ (L i ∘ f.gain C i))
    (fun i ↦ ‖terminalColumnInsertion q i‖*(‖L i‖*(1+(cutoffCost i : ℝ))))
    (fun i ↦ (terminalColumnInsertion q i).contDiff.comp_contDiffOn
      ((L i).contDiff.comp_contDiffOn (gain_jet raw ho hz hC i).1))
    (fun i ↦ operator_apply_jet ho hz _ (operator_apply_jet ho hz _ (gain_jet raw ho hz hC i).2))

variable {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy] {d : ℕ}
local notation "Win" => Window Reg Id Donor Copy n d k

/-- A complete normal-tensor table on the open observed room prices the full
model. Regularity on the window domain follows from the installed raw
Hessian, the updated reader, and the residual on that domain. -/
theorem terminal_model_jet_of_full_normal {J : ℕ} {K U : Set X} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ} {w : Win} {f : OldFrame n k q}
    (history : ShapeInputs J K U initial p w f) (opened : IsOpen w.observations)
    (ref : X → Y) (same : EqOn (nativeSecondFormArray ref)
      (nativeSecondFormArray (w.old+w.Z)) w.observations)
    {readerFee normalFee residualFee : ℝ}
    (reader : JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerFee)
    (full : JetBudget J nativeScale w.observations w.observations
      (fun y ↦ w.μ⁻¹ • nativeSecondFormArray ref y) normalFee)
    (residual : JetBudget J nativeScale w.domain w.observations (shapeResidual w f) residualFee) :
    JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f)
      ((2:ℝ)^J*readerFee*normalFee+residualFee) := by
  let obs := w.observations
  have moved : EqOn (fun y ↦ w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y)
      (fun y ↦ w.μ⁻¹ • nativeSecondFormArray ref y) obs :=
    fun y hy ↦ congrArg (fun H ↦ w.μ⁻¹ • H) (same hy).symm
  have normal : JetBudget J nativeScale obs obs
      (fun y ↦ w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y) normalFee := by
    refine ⟨full.1.congr (fun _ hy ↦ moved hy),full.2.1,?_⟩
    intro j hj y hy
    rw [((moved.eventuallyEq_of_mem (opened.mem_nhds hy)).iteratedFDeriv ℝ j).eq_of_nhds]
    exact full.2.2 j hj y hy
  have localModel := terminal_shape_model_jet_of_updated_normal w f opened Subset.rfl history.valid.μ_pos
    (show JetBudget J nativeScale obs obs (terminalCarrierReader w f) readerFee from
      ⟨reader.1.mono history.valid.observed,reader.2⟩) normal
    (show JetBudget J nativeScale obs obs (shapeResidual w f) residualFee from
      ⟨residual.1.mono history.valid.observed,residual.2⟩)
  have disp : ContDiffOn ℝ ∞ w.Z w.domain := by
    have paid := history.displacementSmooth.const_smul w.μ
    change ContDiffOn ℝ ∞ (w.μ • (w.μ⁻¹ • w.Z)) w.domain at paid
    simpa only [smul_smul,mul_inv_cancel₀ history.valid.μ_pos.ne',one_smul] using paid
  have raw := ((history.nativeOldSmooth.add disp).fderiv_of_isOpen history.valid.openDomain
    (m := ∞) (by simp)).fderiv_of_isOpen history.valid.openDomain (m := ∞) (by simp)
  have regular : ContDiffOn ℝ J (fun y ↦ readTensor (terminalCarrierReader w f y)
      (fderiv ℝ (fderiv ℝ (w.old+w.Z)) y)) w.domain := by
    have raw' : ContDiffOn ℝ J (fderiv ℝ (fderiv ℝ (w.old + w.Z))) w.domain := raw.of_le (by simp)
    exact ((ContinuousLinearMap.compL ℝ X Y Q).contDiff.comp_contDiffOn reader.1).clm_comp raw'
  refine ⟨((regular.const_smul w.μ⁻¹).sub residual.1).congr ?_,localModel.2⟩
  intro y _
  change terminalShapeModel w f y = _ - (_ - terminalShapeModel w f y)
  ext a b
  exact (sub_sub_cancel _ _).symm

/-- Physical fields from the preceding stage, at its actual width and on the
physical images of the observed points. -/
abbrev PerformedTerminalField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (Ω : Set X) (w : Win) (previous : {r : ℝ // 0 < r})
    (value : X → V) (price : ℝ≥0) : Prop :=
  ∃ field : X → V, ContDiffOn ℝ ∞ field Ω ∧ EqOn value (field ∘ w.point) w.domain ∧
    JetBudget J previous Ω (w.point '' w.observations) field price

/-- Read the actual performed columns and ordinary cutoffs in the terminal
chart. The width ratio recorded in the same history pays every derivative. -/
theorem TerminalOldOperatorMaterials.of_performed_fields {J : ℕ} {K Ω : Set X} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ} {w : Win} {f : OldFrame n k q}
    (history : ShapeInputs J K Ω initial p w f) (basisCost cutoffCost : Fin q → ℝ≥0)
    (axes : ∀ i, PerformedTerminalField J Ω w history.previousWidth
      (fun x ↦ f.frame x (EuclideanSpace.single i 1)) (basisCost i))
    (cuts : ∀ i, f.kind i = .ordinary → PerformedTerminalField J Ω w history.previousWidth
      (f.cutoff i) (cutoffCost i)) :
    TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost := by
  have width : (w.scale : ℝ) ≤ history.previousWidth := (div_le_one history.previousWidth.property).mp (by
    rw [← history.ratio]
    exact history.valid.t_le)
  have pull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {value : X → V} {price : ℝ≥0}
      (receipt : PerformedTerminalField J Ω w history.previousWidth value price) :
      ContDiffOn ℝ ∞ value w.domain ∧ JetBudget J nativeScale w.domain w.observations value price := by
    obtain ⟨field,smooth,same,paid⟩ := receipt
    exact native_operator_material_at_width (K := w.point '' w.observations) (U := Ω)
      (f := field) (u := value) history.valid.openDomain history.valid.observed w.center w.scale
      history.previousWidth width (fun _ hy ↦ history.valid.material hy)
      (fun y hy ↦ ⟨y,hy,rfl⟩) smooth (C := price) paid.2.2 same
  exact ⟨fun i ↦ (pull (axes i)).1,fun i ↦ (pull (axes i)).2,
    fun i hi ↦ (pull (cuts i hi)).1,fun i hi ↦ (pull (cuts i hi)).2⟩

private theorem adjoint_jet {J : ℕ} {O Z : Set X} {Q₁ Q₂ : Type*}
    [NormedAddCommGroup Q₁] [InnerProductSpace ℝ Q₁] [FiniteDimensional ℝ Q₁]
    [NormedAddCommGroup Q₂] [InnerProductSpace ℝ Q₂] [FiniteDimensional ℝ Q₂]
    {B : X → Q₁ →L[ℝ] Q₂} {price : ℝ} (raw : JetBudget J nativeScale O Z B price) :
    JetBudget J nativeScale O Z (fun x ↦ (B x).adjoint) price := by
  let L : (Q₁ →L[ℝ] Q₂) ≃ₗᵢ[ℝ] (Q₂ →L[ℝ] Q₁) := ContinuousLinearMap.adjoint
  refine ⟨L.contDiff.comp_contDiffOn raw.1,raw.2.1,?_⟩
  intro t ht x hx
  change (nativeScale : ℝ)^t*‖iteratedFDeriv ℝ t (L ∘ B) x‖ ≤ price
  rw [L.norm_iteratedFDeriv_comp_left B x t]
  exact raw.2.2 t ht x hx

private theorem unweighted_frame_smooth {J : ℕ} {K Ω : Set X} {p : ShapePrices}
    {initial : MainPacket.Event Id d → ℝ} {w : Win} {f : OldFrame n k q}
    (h : ShapeInputs J K Ω initial p w f)
    (frame : ContDiffOn ℝ ∞ (fun y ↦ (f.frame y).toContinuousLinearMap) w.domain)
    (cap : w.μ*(p.firsts : ℝ) ≤ p.elliptic/6) :
    ContDiffOn ℝ ∞ (terminalCarrierFrame w f) w.domain := by
  let u := w.μ⁻¹ • w.Z
  let F := fderiv ℝ w.old
  let H := fderiv ℝ u
  let data := fun x ↦ (F x,w.μ • H x)
  let oldP := fun x ↦ (firstJetNormal (F x)).starProjection
  let rem := UniformPolar.transportRemainder ∘ data
  have ho := h.valid.openDomain
  have dF : ContDiffOn ℝ ∞ F w.domain := h.nativeOldSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have dH : ContDiffOn ℝ ∞ H w.domain := h.displacementSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have smoothP : ContDiffOn ℝ ∞ oldP w.domain := fun x hx ↦
    (UniformPolar.contDiffAt_normalProjection (F x) p.elliptic p.elliptic_pos (h.lower x hx)).comp_contDiffWithinAt x (dF x hx)
  have smoothR : ContDiffOn ℝ ∞ rem w.domain := by
    intro x hx
    have point : ‖H x‖ ≤ p.firsts := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h.firstDisplacement.2 0 (Nat.zero_le _) x hx
    have small : ‖w.μ • H x‖ ≤ p.elliptic/6 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.valid.μ_pos]
      exact (mul_le_mul_of_nonneg_left point h.valid.μ_pos.le).trans cap
    exact (UniformPolar.contDiffAt_transportRemainder _ _ p.elliptic p.elliptic_pos (h.lower x hx) small
      ).comp_contDiffWithinAt x ((dF.prodMk (dH.const_smul w.μ)) x hx)
  have update : w.old+w.μ • u = w.old+w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ h.valid.μ_pos.ne',one_smul]
  let L := fun y ↦ (f.frame y).toContinuousLinearMap
  apply ((smoothR.add smoothP).clm_comp frame).congr
  intro x hx
  have df := (h.nativeOldSmooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have du := (h.displacementSmooth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have eq : fderiv ℝ (w.old+w.Z) x = F x + w.μ • H x := by
    rw [← update]
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  change (actualPolarOperator (firstJetNormal (fderiv ℝ (w.old+w.Z) x)).starProjection
    (firstJetNormal (F x)).starProjection).comp (L x) =
    ((UniformPolar.transportRemainder (F x,w.μ • H x))+(firstJetNormal (F x)).starProjection).comp (L x)
  rw [eq]
  simp only [UniformPolar.transportRemainder,sub_add_cancel]

/-- Finite terminal operator data with one graph, one source domain and
three separately computed prices. -/
structure TerminalFrameStrengthBudget (w : Win) (f : OldFrame n k q) (J : ℕ) (F₀ E₀ R : ℝ) : Prop where
  frameReg : ContDiffOn ℝ ∞ (terminalCarrierFrame w f) w.domain
  frameTable : JetBudget J nativeScale w.domain w.observations (terminalCarrierFrame w f) F₀
  strengthReg : ContDiffOn ℝ ∞ (terminalHeldStrength f w.C) w.domain
  strengthTable : JetBudget J nativeScale w.domain w.observations (terminalHeldStrength f w.C) E₀
  reader : JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R
  absorbs : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
    (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y

/-- Fix the prices before the actual window, its amplitude, its held C and
its choice of old frame. The unweighted adjoint is a separate application
of the TB07 physical transport. -/
theorem exists_terminal_frame_strength_budget (J : ℕ) (p : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) :
    ∃ η F₀ E₀ R : ℝ, 0 < η ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ R ∧
    ∀ (K Ω : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Win) (f : OldFrame n k q),
      ShapeInputs J K Ω initial p w f → w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      TerminalFrameStrengthBudget w f J F₀ E₀ R := by
  let A := terminalBasisOperatorPrice k basisCost
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ ↦
    mul_nonneg (terminalColumnInsertion k i).opNorm_nonneg (basisCost i).property)
  have hE : 0 ≤ terminalDiagonalPrice cutoffCost := Finset.sum_nonneg (fun i _ ↦
    mul_nonneg (terminalColumnInsertion q i).opNorm_nonneg
      (mul_nonneg ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ) : Q)).opNorm_nonneg
        (add_nonneg zero_le_one (cutoffCost i).property)))
  obtain ⟨ηf,hηf,Df,hDf,readFrame⟩ := TerminalShapeBudget.exists_reader_price (n := n) (N := k) (q := q)
    J p.elliptic p.firsts A p.elliptic_pos p.firsts.property hA
  obtain ⟨ηr,hηr,Dr,hDr,readWeighted⟩ := TerminalShapeBudget.exists_reader_price (n := n) (N := k) (q := q)
    J p.elliptic p.firsts p.reader p.elliptic_pos p.firsts.property p.reader.property
  let den := 6*((p.firsts : ℝ)+1)
  have hd : 0 < den := by dsimp [den]; positivity
  let η := min (min ηf ηr) (p.elliptic/den)
  refine ⟨η,A+Df,terminalDiagonalPrice cutoffCost,(p.reader : ℝ)+Dr,lt_min (lt_min hηf hηr)
    (div_pos p.elliptic_pos hd),add_nonneg hA hDf.le,hE,add_nonneg p.reader.property hDr.le,?_⟩
  intro K Ω initial w f raw small mat
  let L := fun y ↦ (f.frame y).toContinuousLinearMap
  let u := w.μ⁻¹ • w.Z
  obtain ⟨regL,priceL⟩ := mat.unweighted raw.valid.openDomain raw.valid.observed
  have absL (y : X) (hy : y ∈ w.domain) : (L y).adjoint.comp
      (firstJetNormal (fderiv ℝ w.old y)).starProjection = (L y).adjoint := by
    let «D» := firstJetNormal (fderiv ℝ w.old y)
    have fixed : «D».starProjection.comp (L y) = L y := by
      apply ContinuousLinearMap.ext
      intro v
      apply Submodule.starProjection_eq_self_iff.mpr
      change L y v ∈ firstJetNormal (fderiv ℝ w.old y)
      rw [← raw.frameImage y hy]
      exact ⟨v,rfl⟩
    have self : «D».starProjection.adjoint = «D».starProjection :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection «D»)
    have eq := congrArg (fun B : Q →L[ℝ] Y ↦ B.adjoint) fixed
    simpa only [ContinuousLinearMap.adjoint_comp,self] using eq
  have hFrame := readFrame w.μ raw.valid.μ_pos (small.trans ((min_le_left ..).trans (min_le_left ..)))
    w.domain w.observations raw.valid.openDomain raw.valid.observed w.old u (fun y ↦ (L y).adjoint)
    raw.nativeOldSmooth raw.displacementSmooth raw.lower raw.firstOld raw.firstDisplacement (adjoint_jet priceL) absL
  have hReader := readWeighted w.μ raw.valid.μ_pos (small.trans ((min_le_left ..).trans (min_le_right ..)))
    w.domain w.observations raw.valid.openDomain raw.valid.observed w.old u (f.reader w.C)
    raw.nativeOldSmooth raw.displacementSmooth raw.lower raw.firstOld raw.firstDisplacement raw.oldReading raw.normalReading
  have scaled := (le_div_iff₀ hd).mp (small.trans (min_le_right ..) : w.μ ≤ p.elliptic/den)
  have diff : w.μ*(p.firsts : ℝ) ≤ p.elliptic/6 := by
    dsimp only [den] at scaled
    nlinarith only [scaled,raw.valid.μ_pos]
  have update : w.old+w.μ • u = w.old+w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ raw.valid.μ_pos.ne',one_smul]
  have project (y : X) :
      (firstJetNormal (fderiv ℝ (w.old+w.μ • u) y)).starProjection =
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection :=
    congrArg (fun G : X → Y ↦ (firstJetNormal (fderiv ℝ G y)).starProjection) update
  have same : (fun y ↦ (terminalReader w.old u w.μ (fun z ↦ (L z).adjoint) y).adjoint) =
      terminalCarrierFrame w f := by
    funext y
    unfold terminalReader
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint_adjoint,project y] <;> rfl
  have paid := adjoint_jet hFrame.2.1
  rw [same] at paid
  obtain ⟨sr,st⟩ := mat.held raw.valid.openDomain raw.valid.observed raw.valid.C_ge
  refine ⟨unweighted_frame_smooth raw regL diff,paid,sr,st,hReader.2.1,?_⟩
  intro y hy
  let read : Y →L[ℝ] Q := terminalCarrierReader w f y
  have previous : read.comp (firstJetNormal (fderiv ℝ (w.old+w.μ • u) y)).starProjection = read :=
    hReader.2.2 y hy
  have moved := congrArg (fun B : Y →L[ℝ] Y ↦ read.comp B) (project y)
  exact moved.symm.trans previous

/-- The same early frame and strength prices apply to the columns read from
the performed preceding stage, including the ordinary cutoff prices. -/
theorem exists_terminal_frame_strength_budget_of_performed_fields (J : ℕ) (p : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) :
    ∃ η F₀ E₀ R : ℝ, 0 < η ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ R ∧
    ∀ (K Ω : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Win) (f : OldFrame n k q),
      ∀ history : ShapeInputs J K Ω initial p w f, w.μ ≤ η →
      (∀ i, PerformedTerminalField J Ω w history.previousWidth
        (fun x ↦ f.frame x (EuclideanSpace.single i 1)) (basisCost i)) →
      (∀ i, f.kind i = .ordinary → PerformedTerminalField J Ω w history.previousWidth
        (f.cutoff i) (cutoffCost i)) →
      TerminalFrameStrengthBudget w f J F₀ E₀ R := by
  obtain ⟨η,F₀,E₀,R,hη,hF,hE,hR,buy⟩ := exists_terminal_frame_strength_budget (Reg := Reg)
    (Id := Id) (Donor := Donor) (Copy := Copy) (d := d) (n := n) (k := k) J p basisCost cutoffCost
  refine ⟨η,F₀,E₀,R,hη,hF,hE,hR,?_⟩
  intro K Ω initial w f history small axes cuts
  exact buy K Ω initial w f history small
    (TerminalOldOperatorMaterials.of_performed_fields history basisCost cutoffCost axes cuts)

section Source

variable {«ι» M : Type*} [Fintype «ι»] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Target" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Target)
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "Window₀" => Window Reg Id Donor Copy n d (criticalDim n)
local notation "Model" => X →L[ℝ] X →L[ℝ] Q

/-- Prices for the single actual row geometry, selected before the realized
terminal operation. The old graph is the physical reference recorded in its
own shape history. The derivative prices of the separate old material
columns and ordinary cutoffs are the two primitive inputs. The same
transported rows retain their common value bound and synthesis lower bound
on the entire solving domain. -/
theorem exists_terminal_material_sourceRowGeometry_with_values (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (L a R Hf Smodel Emax : ℝ) (ha : 0 < a)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun uv : X × X ↦ T uv.1 uv.2)) = ⊤) :
    ∃ η α radius R₀ framePrice strengthPrice Czero : ℝ, 0 < η ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Window₀) (f : OldFrame n (criticalDim n) q)
        (history : ShapeInputs J K U initial hist w f), w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      ∀ K₀ KC : ℝ, let fee := K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i →
      ∀ F : M → Target, ContMDiff IM IY ∞ F →
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate history.physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → ∀ (ell : {t : ℝ // 0 < t}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      (∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) w.scale)) x‖ ≤ Hf) →
      let Fbar := physicalSourceComparison A w.scale (blocks r) g F w.μ p
      let G := nativeReferenceMap A c w.scale Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      PhysicalSourceRowGeometry j w.μ G frame (terminalHeldStrength f w.C) Ω Z ell Δ N (a^2) (max L 1)
        R₀ (physicalShapeRieszPrice j/(α/4)) framePrice strengthPrice ∧
      (∀ l : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow w.μ G
        (physicalShapeColumns frame (terminalHeldStrength f w.C) l) x‖ ≤ Czero) ∧
      (∀ x ∈ Ω, ∀ z : Q, (α/4)*‖z‖ ≤ ‖normalRowSynthesis w.μ G
        (physicalShapeColumns frame (terminalHeldStrength f w.C)) x z‖) := by
  obtain ⟨η,F₀,E₀,«D»,hη,hF₀,hE₀,_,ops⟩ := exists_terminal_frame_strength_budget (n := n) (k := criticalDim n)
    (Reg := Reg) (Id := Id) (Donor := Donor) (Copy := Copy) (d := d) J hist basisCost cutoffCost
  let B := max R «D»
  obtain ⟨α,radius,R₀,P,Czero,hα,hr,h1,hR₀,hP,hzero,make⟩ := exists_terminal_sourceRowGeometry_with_values
    (Reg := Reg) (Label := Id) (Donor := Donor) (Copy := Copy) (d₀ := d)
    A g m N L a B Hf F₀ E₀ Smodel Emax ha hF₀ hE₀ models compact span
  refine ⟨min η 1,α,radius,R₀,P,E₀,Czero,lt_min hη zero_lt_one,hα,hr,h1,hR₀,hP,hE₀,hzero,?_⟩
  intro K U initial w f history small material K₀ KC fee half bound residual model belongs i c center
    Ω Z hopen sampled inside body F hF installed relative low blocks r p ρ grade source close b buf
    ell Δ eb ed hess Fbar G frame S _ _ _ j
  have actual := ops K U initial w f history (small.trans (min_le_left ..)) material
  have lower : NativeReferenceSecondThird A c w.scale B F := by
    intro i y hy
    obtain ⟨h₂,h₃⟩ := low i y hy
    exact ⟨h₂.trans (le_max_left ..),h₃.trans (le_max_left ..)⟩
  have sub := inside.trans history.valid.observed
  exact make w f J hJ order history.valid.openDomain history.valid.observed history.valid.scale_le
    history.valid.μ_pos (small.trans (min_le_right ..)) K₀ KC half bound residual model
    (actual.reader.le (le_max_right ..)) (fun y _ ↦ terminalCarrierReader_absorbs w f history.valid.μ_pos y)
    belongs i c center Ω Z hopen sampled inside body
    history.physicalOld (history.oldNative.mono sub) F hF installed relative lower (actual.frameReg.mono sub)
    (actual.strengthReg.mono sub) actual.frameTable actual.strengthTable blocks r p ρ grade source close
    buf ell Δ eb ed hess j

/-- Project the material geometry from the same terminal purchase. -/
theorem exists_terminal_material_sourceRowGeometry (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (L a R Hf Smodel Emax : ℝ) (ha : 0 < a)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun uv : X × X ↦ T uv.1 uv.2)) = ⊤) :
    ∃ η α radius R₀ framePrice strengthPrice : ℝ, 0 < η ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Window₀) (f : OldFrame n (criticalDim n) q)
        (history : ShapeInputs J K U initial hist w f), w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      ∀ K₀ KC : ℝ, let fee := K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i →
      ∀ F : M → Target, ContMDiff IM IY ∞ F →
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate history.physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → ∀ (ell : {t : ℝ // 0 < t}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      (∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) w.scale)) x‖ ≤ Hf) →
      let Fbar := physicalSourceComparison A w.scale (blocks r) g F w.μ p
      let G := nativeReferenceMap A c w.scale Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      PhysicalSourceRowGeometry j w.μ G frame (terminalHeldStrength f w.C) Ω Z ell Δ N (a^2) (max L 1)
        R₀ (physicalShapeRieszPrice j/(α/4)) framePrice strengthPrice := by
  obtain ⟨η,α,radius,R₀,P,E₀,_,hη,hα,hr,h1,hR₀,hP,hE₀,_,buy⟩ :=
    exists_terminal_material_sourceRowGeometry_with_values (Reg := Reg) (Id := Id)
      (Donor := Donor) (Copy := Copy) (d := d) A g m N J hJ order hist basisCost cutoffCost
      L a R Hf Smodel Emax ha models compact span
  refine ⟨η,α,radius,R₀,P,E₀,hη,hα,hr,h1,hR₀,hP,hE₀,?_⟩
  intro K U initial w f history small material K₀ KC fee half bound residual model belongs i c center
    Ω Z hopen sampled inside body F hF installed relative low blocks r p ρ grade source close b buf
    ell Δ eb ed hess Fbar G frame S _ _ _ j
  exact (buy K U initial w f history small material K₀ KC half bound residual model belongs i c center
    Ω Z hopen sampled inside body F hF installed relative low blocks r p ρ grade source close buf
    ell Δ eb ed hess j).1

/-- The installed graph inherits its Hessian table from the two first-derivative
tables paid by this window, on the same germ and at every width at most one. -/
theorem terminal_installed_hessian_of_history {J : ℕ} {hist : ShapePrices} {K U : Set X}
    {initial : MainPacket.Event Id d → ℝ} {w : Window₀} {f : OldFrame n (criticalDim n) q}
    (history : ShapeInputs J K U initial hist w f) {Ω : Set X} (hopen : IsOpen Ω)
    (inside : Ω ⊆ w.domain) (F : X → Target)
    (installed : ∀ y ∈ Ω, F =ᶠ[𝓝 (w.point y)] NativeShapePhysicalization.physicalUpdate
      history.physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ)
    {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    ∀ k ≤ J, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
      (nativePosition F w.center w.scale)) x‖ ≤ 2*(hist.firsts : ℝ) := by
  have paid := terminal_installed_first_jets_of_history history hopen inside F installed
  intro k hk x hx
  have bound := paid.2.2 (k+1) (Nat.succ_le_succ hk) x hx
  simp only [nativeScale,one_pow,one_mul] at bound
  rw [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb hb₁)).trans bound

/-- The two first-derivative tables of the actual terminal history pay for the
installed Hessian while retaining the value bounds and the common synthesis
lower bound for the transported rows. -/
theorem exists_terminal_material_sourceRowGeometry_of_history (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (L a R Smodel Emax : ℝ) (ha : 0 < a)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun uv : X × X ↦ T uv.1 uv.2)) = ⊤) :
    ∃ η α radius R₀ framePrice strengthPrice Czero : ℝ, 0 < η ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Window₀) (f : OldFrame n (criticalDim n) q)
        (history : ShapeInputs J K U initial hist w f), w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      ∀ K₀ KC : ℝ, let fee := K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i →
      ∀ F : M → Target, ContMDiff IM IY ∞ F →
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate history.physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → ∀ (ell : {t : ℝ // 0 < t}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      let Fbar := physicalSourceComparison A w.scale (blocks r) g F w.μ p
      let G := nativeReferenceMap A c w.scale Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      PhysicalSourceRowGeometry j w.μ G frame (terminalHeldStrength f w.C) Ω Z ell Δ N (a^2) (max L 1)
        R₀ (physicalShapeRieszPrice j/(α/4)) framePrice strengthPrice ∧
      (∀ l : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow w.μ G
        (physicalShapeColumns frame (terminalHeldStrength f w.C) l) x‖ ≤ Czero) ∧
      (∀ x ∈ Ω, ∀ z : Q, (α/4)*‖z‖ ≤ ‖normalRowSynthesis w.μ G
        (physicalShapeColumns frame (terminalHeldStrength f w.C)) x z‖) := by
  obtain ⟨η,α,radius,R₀,P,E₀,Czero,hη,hα,hr,h1,hR₀,hP,hE₀,hzero,buy⟩ :=
    exists_terminal_material_sourceRowGeometry_with_values (Reg := Reg) (Id := Id)
      (Donor := Donor) (Copy := Copy) (d := d) A g m N J hJ order hist basisCost cutoffCost
      L a R (2*(hist.firsts : ℝ)) Smodel Emax ha models compact span
  refine ⟨η,α,radius,R₀,P,E₀,Czero,hη,hα,hr,h1,hR₀,hP,hE₀,hzero,?_⟩
  intro K U initial w f history small material K₀ KC fee half bound residual model belongs i c center
    Ω Z hopen sampled inside body F hF installed relative low blocks r p ρ grade source close b buf
    ell Δ eb ed Fbar G frame S _ _ _ j
  have hb : 0 ≤ b := mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)
  have hb₁ : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (blocks r).ε_pos.le)
  have hess := terminal_installed_hessian_of_history history hopen (inside.trans history.valid.observed)
    (F ∘ ((A.chart i).symm : X → M)) installed hb hb₁
  exact buy K U initial w f history small material K₀ KC half bound residual model belongs i c center
    Ω Z hopen sampled inside body F hF installed relative low blocks r p ρ grade source close buf ell Δ
    eb ed (fun k hk x hx ↦ by simpa only [center] using hess k (hk.trans order) x hx) j

/-- Geometry, pointwise row values and the common synthesis lower bound
for one installed physical history and its succeeding physical comparison. -/
abbrev TerminalSourceRowGeometryObservation
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N : ℕ) (L a α radius R₀ framePrice strengthPrice Czero : ℝ)
    (w : Window₀) (f : OldFrame n (criticalDim n) q) (physicalOld : X → Target) : Prop :=
  ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
  Ω ⊆ w.observations → Ω ⊆ atlas.observationSet c w.scale i →
  ∀ F : M → Target, ContMDiff IM IY ∞ F →
  (∀ y ∈ Ω, F ∘ ((atlas.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
    NativeShapePhysicalization.physicalUpdate physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
  (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
  ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
  PhysicalCorrectionOrderAt atlas c w.scale blocks g F w.μ L a ρ r N p → ‖p.low atlas c w.scale‖ ≤ radius →
  let b := p.width*p.amplitude^(blocks r).ε
  2*b ≤ atlas.radius → ∀ (ell : {t : ℝ // 0 < t}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
  let Fbar := physicalSourceComparison atlas w.scale (blocks r) g F w.μ p
  let G := nativeReferenceMap atlas c w.scale Fbar i
  let frame := carrierTransportedFrame (nativeReferenceMap atlas c w.scale F i) G (terminalCarrierFrame w f)
  ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X),
  PhysicalSourceRowGeometry j w.μ G frame (terminalHeldStrength f w.C) Ω Z ell Δ N (a^2) (max L 1)
    R₀ (physicalShapeRieszPrice j/(α/4)) framePrice strengthPrice ∧
  (∀ l : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow w.μ G
    (physicalShapeColumns frame (terminalHeldStrength f w.C) l) x‖ ≤ Czero) ∧
  (∀ x ∈ Ω, ∀ z : Q, (α/4)*‖z‖ ≤ ‖normalRowSynthesis w.μ G
    (physicalShapeColumns frame (terminalHeldStrength f w.C)) x z‖)

private theorem exists_source_geometry_of_smoothed_rows
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (order : N ≤ J) (L a : ℝ) (ha : 0 < a) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (C K₀ KC δ Smodel V α rs : ℝ)
    (hKC : 0 < KC) (hα : 0 < α) (hrs : 0 < rs) :
    ∃ cap radius R₀ P E₀ Czero : ℝ, 0 < cap ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ P ∧ 0 ≤ E₀ ∧ 0 ≤ Czero ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Window₀) (f : OldFrame n (criticalDim n) q)
        (history : ShapeInputs J K U initial hist w f), w.μ ≤ cap → w.C = C → w.eOld+w.t+w.μ ≤ δ →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) V →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+KC*(w.eOld+w.t+w.μ)) →
      (∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ Ω : Set X, IsOpen Ω → Ω ⊆ w.observations →
        Ω ⊆ atlas.observationSet c w.scale i →
        TerminalHistorySmoothedRowObservation atlas g w f α rs i c Ω history.physicalOld) →
      TerminalSourceRowGeometryObservation atlas g m N L a α radius R₀ P E₀ Czero w f history.physicalOld := by
  obtain ⟨cap,F₀,E₀,_,hcap,hF₀,hE₀,_,ops⟩ := exists_terminal_frame_strength_budget
    (Reg := Reg) (Id := Id) (Donor := Donor)
    (Copy := Copy) (d := d) (n := n) (k := criticalDim n) J hist basisCost cutoffCost
  let Hf := 2*(hist.firsts : ℝ)
  let Rold := K₀/C ^ 2+KC*δ+Smodel
  obtain ⟨rm,R₀,P,Czero,hrm,hr1,hR₀,hP,hzero,build⟩ := exists_physicalSourceRow_prices_with_values
    (q := q) atlas m N L a Hf F₀ E₀ V Rold ha hF₀ hE₀
  refine ⟨cap,min rm rs,R₀,P,E₀,Czero,hcap,lt_min hrm hrs,(min_le_left ..).trans hr1,hR₀,hP,hE₀,hzero,?_⟩
  intro K U initial w f history small sameC budget material model reader residual guard i c center Ω Z
    hopen sampled inside body F hF installed relative blocks r p ρ grade source close b buf
    ell Δ eb ed Fbar G frame S _ _ _ j
  have op := ops K U initial w f history small material
  have sub := inside.trans history.valid.observed
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hb₁ : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (blocks r).ε_pos.le)
  let σ := (w.scale : ℝ)*w.μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have compared := guard i c center Ω hopen inside body F p.position hF p.smooth installed relative
    (close.trans (min_le_right ..)) (blocks r).grade b hb buf «D»
  let strength := terminalHeldStrength f w.C
  let native := fun (H : M → Target) ↦ nativePosition (H ∘ ((atlas.chart i).symm : X → M)) (c i) w.scale
  let columns := comparisonNormalColumns (atlas.chart i) (c i) w.scale w.μ F Fbar (terminalCarrierColumn w f)
  have transported : columns = physicalShapeColumns
      (carrierTransportedFrame (native F) (native Fbar) (terminalCarrierFrame w f)) strength :=
    comparisonNormalColumns_eq_frame (atlas.chart i) (c i) w.scale history.valid.μ_pos.ne' F Fbar
      (terminalCarrierFrame w f) strength
  have rows := carrier_native_rows_eq_global atlas c w.scale F Fbar i w.μ (terminalCarrierFrame w f) strength
  have smooth : ContMDiff IM IY ∞ Fbar :=
    physicalComparison_contMDiff atlas w.scale w.μ (blocks r).grade b F p.position hF p.smooth «D»
  have shape : PhysicalShapeRowSource w.μ (α/4) G frame strength Ω := by
    refine ⟨by linarith only [hα],fun x hx ↦ nativeReferenceMap_smooth atlas c w.scale Fbar smooth i x (body hx),?_⟩
    intro x hx v
    have floor : (α/4)*‖v‖ ≤ ‖normalRowSynthesis w.μ (native Fbar) columns x v‖ := (compared.2 x hx).1 v
    rw [transported] at floor
    apply floor.trans_eq
    apply congrArg norm
    simp only [normalRowSynthesis_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun H : X →L[ℝ] X →L[ℝ] ℝ ↦ v l • H) (congrFun (rows.2 l) x)
  have hess := terminal_installed_hessian_of_history history hopen sub (F ∘ ((atlas.chart i).symm : X → M))
    installed hb.le hb₁
  have base := terminalReferenceRowMaterials w f J N order hopen inside history.valid.openDomain
    history.valid.observed history.valid.μ_pos hb.le hb₁ history.physicalOld (F ∘ ((atlas.chart i).symm : X → M))
    (history.oldNative.mono sub) installed K₀ KC Smodel V F₀ E₀ Hf
    (by simpa only [sameC] using residual) model reader (frameReg := op.frameReg.mono sub)
    (strengthReg := op.strengthReg.mono sub) (frameTable := op.frameTable) (strengthTable := op.strengthTable)
    (hessian := fun k hk x hx ↦ hess k (hk.trans order) x hx)
  have fits : (K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ))+Smodel ≤ Rold := by
    rw [sameC]
    dsimp only [Rold]
    linarith [mul_le_mul_of_nonneg_left budget hKC.le]
  have inputs : PhysicalReferenceRowMaterials b w.μ (native F) (terminalCarrierFrame w f) strength Ω N
      Hf F₀ E₀ V Rold := by
    dsimp only [native]
    rw [center]
    exact {base with columns := fun l k hk x hx ↦
      ⟨(base.columns l k hk x hx).1,((base.columns l k hk x hx).2).trans fits⟩}
  exact build c w.scale history.valid.scale_le blocks g F hF w.μ ρ history.valid.μ_pos history.valid.μ_le
    r p grade source (close.trans (min_le_left ..)) buf ell Δ eb ed i Ω Z hopen body sampled
    (terminalCarrierFrame w f) strength inputs (α/4) shape j

section FourPartSource

open Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.NativeCircleJets Installation.DonorGramJets Installation.TerminalMetricBudget.InstalledPacket

set_option maxHeartbeats 2600000
variable {Ord Res Ax Mode Site : Type*} [Fintype Reg]
  {Fib : E n → Type*} [∀ y, NormedAddCommGroup (Fib y)] [∀ y, InnerProductSpace ℝ (Fib y)]
  [∀ y, CompleteSpace (Fib y)]

/-- One four-part purchase supplies the residual, reader and smoothed synthesis
floor used in the source geometry. The old material supplies its model derivatives.
All row and operator prices precede the window and the correction state. -/
theorem exists_four_part_terminal_sourceRowGeometry_of_history
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (L a : ℝ) (ha : 0 < a)
    (T : TerminalFourierData Reg Res Mode X Fib) (data : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label data) (criticalDim n) → ℝ)
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) U)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T data e) U) (hi : ∀ e, 0 ≤ initial e)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ H t.1 t.2)) = ⊤) :
    ∃ α > (0 : ℝ), ∃ Cmin ≥ (1 : ℝ), ∀ C ≥ Cmin, ∀ (hist : ShapePrices)
      (basisCost cutoffCost : Fin q → ℝ≥0) (Smodel : ℝ),
    ∃ η δ radius R₀ framePrice strengthPrice Czero : ℝ, 0 < η ∧ 0 < δ ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (ar ai : Res → (x : X) → Fin 2 → Fib x) (read : (x : X) → Fib x →ₗᵢ[ℝ] Target)
      (axis : Ax → X → Target) (ratio phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := ar, sinAccel := ai}
      T.PreservesEnergy ar ai → w.main = packet Tact data read axis → w.receiverSize = receivingScale data axis ratio →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → w.μ ≤ η → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ history : ShapeInputs J K U initial hist w f, w.eOld+w.t+w.μ ≤ δ →
      (∀ y ∈ w.observations, f.model C w.point y + readTensor (f.reader C y)
        (terminalInstalledAcceleration Tact data read axis w.center w.scale y) ∈ models) →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      TerminalSourceRowGeometryObservation atlas g m N L a α radius R₀ framePrice strengthPrice Czero
        w f history.physicalOld := by
  refine Exists.elim (exists_four_part_terminal_smoothed_shape_floor_of_history
    (q := q) (Donor := Donor) (Copy := Copy) atlas g J hJ T data initial K U hK hU hKU hφ hψ hi models compact span) ?_
  rintro α ⟨hα,_,K₀,_,Cmin,hmin,buy⟩
  refine ⟨α,hα,Cmin,hmin,?_⟩
  intro C hC hist basisCost cutoffCost Smodel
  obtain ⟨η,hη,KC,hKC,δ,hδ,V,_,rs,hrs,_,actual⟩ := buy C hC hist
  obtain ⟨cap,radius,R₀,P,E₀,Czero,hcap,hr,hr1,hR₀,hP,hE₀,hzero,source⟩ :=
    exists_source_geometry_of_smoothed_rows (Reg := Reg) (Id := Installation.TerminalMetricBudget.InstalledPacket.Label data)
      (Donor := Donor) (Copy := Copy) (d := criticalDim n)
      atlas g m N J order L a ha hist basisCost cutoffCost C K₀ KC δ Smodel V α rs hKC hα hrs
  refine ⟨min η cap,δ,radius,R₀,P,E₀,Czero,lt_min hη hcap,hδ,hr,hr1,hR₀,hP,hE₀,hzero,?_⟩
  intro w f A ar ai read axis ratio phase Tact energy realized sizes first sameC amplitude small unit
    history budget modeled material model
  obtain ⟨reader,residual,guard⟩ := actual w f A ar ai read axis ratio phase energy realized sizes first sameC
    amplitude (small.trans (min_le_left ..)) unit history budget modeled
  exact source K U initial w f history (small.trans (min_le_right ..)) sameC budget material model reader residual guard

/-- The original finite menu buys both operator tables and all model derivatives
before the slow fields, ratios and terminal window. The physical material germs
identify the selected sheets on the entire open domain. -/
theorem exists_four_part_terminal_sourceRowGeometry_of_compact_materials
    {H : Type*} [Fintype H] (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (L a : ℝ) (ha : 0 < a)
    (T : TerminalFourierData Reg Res Mode X Fib) (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ)
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) U)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) U) (hi : ∀ e, 0 ≤ initial e)
    (patch core : H → Set X) (opened : ∀ h, IsOpen (patch h)) (compact : ∀ h, IsCompact (core h))
    (buffered : ∀ h, core h ⊆ patch h)
    (basis : H → Fin q → X → Target) (cutoff : H → Fin q → X → ℝ) (tensor : H → X → Model)
    (basisSmooth : ∀ h l, ContDiffOn ℝ ∞ (basis h l) (patch h))
    (cutoffSmooth : ∀ h l, ContDiffOn ℝ ∞ (cutoff h l) (patch h))
    (modelSmooth : ∀ h, ContDiffOn ℝ ∞ (tensor h) (patch h))
    (spans : ∀ h y, y ∈ core h → Submodule.span ℝ (Set.range (fun t : X×X ↦ tensor h y t.1 t.2)) = ⊤) :
    ∃ α > (0 : ℝ), ∃ Cmin ≥ (1 : ℝ), ∀ C ≥ Cmin, ∀ hist : ShapePrices,
    ∃ δ radius R₀ framePrice strengthPrice Czero : ℝ, 0 < δ ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (ar ai : Res → (x : X) → Fin 2 → Fib x) (read : (x : X) → Fib x →ₗᵢ[ℝ] Target)
      (axis : Ax → X → Target) (ratio phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := ar, sinAccel := ai}
      T.PreservesEnergy ar ai → w.main = packet Tact data read axis → w.receiverSize = receivingScale data axis ratio →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ history : ShapeInputs J K U initial hist w f, w.eOld+w.t+w.μ ≤ δ →
      ∀ (leaf : Fin q → H) (modelLeaf : H),
      (∀ l, MapsTo w.point w.domain (patch (leaf l))) →
      (∀ l, MapsTo w.point w.observations (core (leaf l))) →
      (∀ l, EqOn (fun y ↦ f.frame y (EuclideanSpace.single l (1 : ℝ))) (basis (leaf l) l ∘ w.point) w.domain) →
      (∀ l, f.kind l = .ordinary → EqOn (f.cutoff l) (cutoff (leaf l) l ∘ w.point) w.domain) →
      MapsTo w.point w.domain (patch modelLeaf) → MapsTo w.point w.observations (core modelLeaf) →
      EqOn (terminalShapeModel w f) (tensor modelLeaf ∘ w.point) w.domain →
      TerminalSourceRowGeometryObservation atlas g m N L a α radius R₀ framePrice strengthPrice Czero
        w f history.physicalOld := by
  classical
  let models : Set Model := ⋃ h, tensor h '' core h
  have compactModels : IsCompact models := isCompact_iUnion (fun h ↦ (compact h).image_of_continuousOn
    ((modelSmooth h).continuousOn.mono (buffered h)))
  have rank : ∀ B ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ B t.1 t.2)) = ⊤ := by
    intro B hB
    obtain ⟨h,y,hy,rfl⟩ := mem_iUnion.mp hB
    exact spans h y hy
  obtain ⟨B,Cut,operators⟩ := exists_compact_oldOperatorMaterials J patch core opened compact buffered
    basis cutoff basisSmooth cutoffSmooth
  obtain ⟨Smodel,hSm,modelPrice⟩ := exists_compact_coefficient_jet_price core compact tensor
    (fun h y hy ↦ (modelSmooth h).contDiffAt ((opened h).mem_nhds (buffered h hy))) 0 J
  refine Exists.elim (exists_four_part_terminal_smoothed_shape_floor_uniform_ratios
    (q := q) (Donor := Donor) (Copy := Copy) atlas g J hJ T base initial K U
    hK hU hKU hφ hψ hi models compactModels rank) ?_
  rintro α ⟨hα,_,K₀,_,Cmin,hmin,purchase⟩
  refine ⟨α,hα,Cmin,hmin,?_⟩
  intro C hC hist
  obtain ⟨KC,hKC,δ,hδ,V,_,rs,hrs,_,actual⟩ := purchase C hC hist
  obtain ⟨cap,radius,R₀,P,E₀,Czero,hcap,hr,hr1,hR₀,hP,hE₀,hzero,geometry⟩ :=
    exists_source_geometry_of_smoothed_rows (Reg := Reg) (Id := Installation.TerminalMetricBudget.InstalledPacket.Label base)
      (Donor := Donor) (Copy := Copy) (d := criticalDim n) atlas g m N J order L a ha hist
      (fun _ ↦ B) (fun _ ↦ Cut) C K₀ KC δ Smodel V α rs hKC hα hrs
  refine ⟨min δ cap,radius,R₀,P,E₀,Czero,lt_min hδ hcap,hr,hr1,hR₀,hP,hE₀,hzero,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w f A ar ai read axis ratio phase Tact energy realized
    sizes first sameC amplitude unit history budget leaf modelLeaf domain sample cols masks modelDomain modelSample sameModel
  have valid := history.valid
  have oldMaterials := operators w.domain w.observations valid.openDomain valid.observed f leaf w.center w.scale
    valid.scale_le (fun l y hy ↦ domain l hy) (fun l y hy ↦ sample l hy) cols masks
  have modelBound : ∀ j ≤ J, ∀ y ∈ core modelLeaf, ‖iteratedFDeriv ℝ j (tensor modelLeaf) y‖ ≤ Smodel := by
    intro j hj y hy
    simpa only [Nat.add_zero] using modelPrice modelLeaf j hj y hy
  have modelTable := native_operator_material valid.openDomain valid.observed w.center w.scale valid.scale_le
    (fun y hy ↦ modelDomain hy) (fun y hy ↦ modelSample hy) (modelSmooth modelLeaf)
    (C := ⟨Smodel,hSm⟩) modelBound sameModel
  have small : w.μ ≤ cap := (le_add_of_nonneg_left (add_nonneg valid.oldError_nonneg valid.t_nonneg)).trans
    (budget.trans (min_le_right ..))
  have paid := actual weight pulseAmp pulseE rOrd rPulse rTerm w f A ar ai read axis ratio phase energy realized sizes first
    sameC amplitude unit history (budget.trans (min_le_left ..))
  obtain ⟨reader,residual,guard⟩ := paid (by
    intro accel y hy
    have member : terminalShapeModel w f y ∈ models :=
      mem_iUnion.mpr ⟨modelLeaf,w.point y,modelSample hy,(sameModel (valid.observed hy)).symm⟩
    simpa only [terminalShapeModel,sameC,accel y (valid.observed hy)] using member)
  exact geometry K U initial w f history small sameC (budget.trans (min_le_left ..)) oldMaterials
    modelTable.2 reader residual guard

/-- The actual position recorded by the terminal installation determines its
normal tensor on the open room. Both target constants disappear upon
differentiating the position identity. -/
theorem terminal_native_normal_eq_of_installed_position (atlas : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (F : M → Target) (i : «ι») (u : X → Target)
    {O : Set X} (opened : IsOpen O) (offset : Target)
    (installed : EqOn (nativePosition (F ∘ ((atlas.chart i).symm : X → M)) (c i) s)
      (fun y ↦ u y-offset) O) :
    EqOn (nativeSecondFormArray (nativeReferenceMap atlas c s F i)) (nativeSecondFormArray u) O := by
  let ref := nativeReferenceMap atlas c s F i
  let fc := nativePosition (F ∘ ((atlas.chart i).symm : X → M)) (c i) s
  have centered : fc = fun y ↦ ref y - (s:ℝ)⁻¹ • F ((atlas.chart i).symm (c i)) := by
    funext y
    exact smul_sub (s:ℝ)⁻¹ _ _
  have df : fderiv ℝ fc = fderiv ℝ ref := by funext y; rw [centered,fderiv_sub_const]
  have du : fderiv ℝ (fun y ↦ u y-offset) = fderiv ℝ u := by funext y; rw [fderiv_sub_const]
  intro y hy
  have germ : fc =ᶠ[𝓝 y] (fun t ↦ u t-offset) := installed.eventuallyEq_of_mem (opened.mem_nhds hy)
  have d₁ : fderiv ℝ ref y = fderiv ℝ u y := by
    have h := germ.fderiv_eq (𝕜 := ℝ)
    simpa only [df,du] using h
  have d₂ : fderiv ℝ (fderiv ℝ ref) y = fderiv ℝ (fderiv ℝ u) y := by
    have h := (germ.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    simpa only [df,du] using h
  change nativeSecondFormArray ref y = nativeSecondFormArray u y
  simp only [nativeSecondFormArray,d₁,d₂]

/-- The same four-part purchase uses either the observed updated normal tensor
or the preterminal row table. Its selected price precedes the applied window. -/
theorem exists_four_part_terminal_sourceRowGeometry_of_model_floor_and_room_jets
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (L a : ℝ) (ha : 0 < a)
    (T : TerminalFourierData Reg Res Mode X Fib) (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ)
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) U)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) U) (hi : ∀ e, 0 ≤ initial e)
    (α : ℝ) (hα : 0 < α) :
    ∃ Cmin ≥ (1 : ℝ), ∀ C ≥ Cmin, ∀ (hist : ShapePrices)
      (basisCost cutoffCost : Fin q → ℝ≥0) (useFullNormal : Bool) (roomPrice : ℝ),
    ∃ δ radius R₀ framePrice strengthPrice Czero : ℝ, 0 < δ ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (ar ai : Res → (x : X) → Fin 2 → Fib x) (read : (x : X) → Fib x →ₗᵢ[ℝ] Target)
      (axis : Ax → X → Target) (ratio phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := ar, sinAccel := ai}
      T.PreservesEnergy ar ai → w.main = packet Tact data read axis → w.receiverSize = receivingScale data axis ratio →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ history : ShapeInputs J K U initial hist w f, w.eOld+w.t+w.μ ≤ δ →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      (if useFullNormal = true then
        IsOpen w.observations ∧ ∃ (c : «ι» → X) (i : «ι») (F : M → Target) (offset : Target),
          EqOn (nativePosition (F ∘ ((atlas.chart i).symm : X → M)) (c i) w.scale)
            (fun y ↦ (w.old+w.Z) y-offset) w.observations ∧
          JetBudget J nativeScale w.observations w.observations
            (fun y ↦ w.μ⁻¹ • nativeSecondFormArray (nativeReferenceMap atlas c w.scale F i) y) roomPrice
       else JetBudget J nativeScale w.domain w.observations (f.model w.C w.point) roomPrice) →
      (∀ y ∈ w.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w f y)‖) →
      TerminalSourceRowGeometryObservation atlas g m N L a α radius R₀ framePrice strengthPrice Czero
        w f history.physicalOld := by
  let admissible := fun H : Model ↦ ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v H‖
  refine Exists.elim (exists_four_part_terminal_smoothed_shape_floor_of_model_floor
    (q := q) (Donor := Donor) (Copy := Copy) atlas g J hJ T base initial K U
    hK hU hKU hφ hψ hi α hα admissible (fun _ h ↦ h)) ?_
  rintro K₀ ⟨_,Cmin,hmin,purchase⟩
  refine ⟨Cmin,hmin,?_⟩
  intro C hC hist basisCost cutoffCost useFullNormal roomPrice
  obtain ⟨packetFee,_,modelOfHistory⟩ := exists_terminal_packet_model_jet_price
    (Reg := Reg) (Donor := Donor) (Copy := Copy) (d := criticalDim n) (p := criticalDim n) (q := q)
    J (materialPhase T base) K U hK hU hKU hφ hist
  obtain ⟨KC,hKC,δ,hδ,V,_,rs,hrs,_,actual⟩ := purchase C hC hist
  let modelPrice := if useFullNormal = true then (2:ℝ)^J*V*roomPrice+(K₀/C ^ 2+KC*δ)
    else roomPrice+packetFee
  obtain ⟨cap,radius,R₀,P,E₀,Czero,hcap,hr,hr1,hR₀,hP,hE₀,hzero,geometry⟩ :=
    exists_source_geometry_of_smoothed_rows (Reg := Reg) (Id := Installation.TerminalMetricBudget.InstalledPacket.Label base)
      (Donor := Donor) (Copy := Copy) (d := criticalDim n) atlas g m N J order L a ha hist
      basisCost cutoffCost C K₀ KC δ modelPrice V α rs hKC hα hrs
  refine ⟨min δ cap,radius,R₀,P,E₀,Czero,lt_min hδ hcap,hr,hr1,hR₀,hP,hE₀,hzero,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w f A ar ai read axis ratio phase Tact energy realized
    sizes first sameC amplitude unit history budget material roomJets floor
  have packetPhase : w.main.phase = materialPhase T base := by
    rw [realized]
    funext l x
    cases l <;> rfl
  have small : w.μ ≤ cap := (le_add_of_nonneg_left (add_nonneg history.valid.oldError_nonneg history.valid.t_nonneg)).trans
    (budget.trans (min_le_right ..))
  obtain ⟨reader,residual,guard⟩ := actual weight pulseAmp pulseE rOrd rPulse rTerm w f A ar ai read axis ratio phase
    energy realized sizes first sameC amplitude unit history (budget.trans (min_le_left ..)) (by
      intro accel y hy
      simpa only [admissible,terminalShapeModel,sameC,accel y (history.valid.observed hy)] using floor y hy)
  have modelTable : JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) modelPrice := by
    by_cases use : useFullNormal = true
    · rw [if_pos use] at roomJets
      obtain ⟨openV,c,i,F,offset,installed,full⟩ := roomJets
      have same := terminal_native_normal_eq_of_installed_position atlas c w.scale F i (w.old+w.Z)
        openV offset installed
      have table := terminal_model_jet_of_full_normal history openV _ same reader full residual
      have reserve : w.eOld+w.t+w.μ ≤ δ := budget.trans (min_le_left ..)
      have fee : K₀/C ^ 2+KC*(w.eOld+w.t+w.μ) ≤ K₀/C ^ 2+KC*δ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left reserve hKC.le)
      simpa only [modelPrice,if_pos use] using
        table.le (add_le_add (le_refl ((2:ℝ)^J*V*roomPrice)) fee)
    · rw [if_neg use] at roomJets
      simpa only [modelPrice,if_neg use] using modelOfHistory initial w f history packetPhase roomPrice roomJets
  exact geometry K U initial w f history small sameC (budget.trans (min_le_left ..)) material
    modelTable reader residual guard

/-- Purchase the source-row geometry for an installed model whose old rows
have a paid jet table and whose complete tensor has the specified normal
lower bound. The four-part packet pays for the remaining derivatives. -/
theorem exists_four_part_terminal_sourceRowGeometry_of_model_floor_and_old_jets
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (L a : ℝ) (ha : 0 < a)
    (T : TerminalFourierData Reg Res Mode X Fib) (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ)
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) U)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) U) (hi : ∀ e, 0 ≤ initial e)
    (α : ℝ) (hα : 0 < α) :
    ∃ Cmin ≥ (1 : ℝ), ∀ C ≥ Cmin, ∀ (hist : ShapePrices)
      (basisCost cutoffCost : Fin q → ℝ≥0) (Sold : ℝ),
    ∃ δ radius R₀ framePrice strengthPrice Czero : ℝ, 0 < δ ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (ar ai : Res → (x : X) → Fin 2 → Fib x) (read : (x : X) → Fib x →ₗᵢ[ℝ] Target)
      (axis : Ax → X → Target) (ratio phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := ar, sinAccel := ai}
      T.PreservesEnergy ar ai → w.main = packet Tact data read axis → w.receiverSize = receivingScale data axis ratio →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ history : ShapeInputs J K U initial hist w f, w.eOld+w.t+w.μ ≤ δ →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      JetBudget J nativeScale w.domain w.observations (f.model w.C w.point) Sold →
      (∀ y ∈ w.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w f y)‖) →
      TerminalSourceRowGeometryObservation atlas g m N L a α radius R₀ framePrice strengthPrice Czero
        w f history.physicalOld := by
  refine Exists.elim (exists_four_part_terminal_sourceRowGeometry_of_model_floor_and_room_jets
    (q := q) (Donor := Donor) (Copy := Copy) atlas g m N J hJ order L a ha T base initial K U
    hK hU hKU hφ hψ hi α hα) ?_
  rintro Cmin ⟨hmin,buy⟩
  exact ⟨Cmin,hmin,fun C hC hist basisCost cutoffCost Sold ↦
    buy C hC hist basisCost cutoffCost false Sold⟩

/-- Buy the old jet table from its physical sheets and the model floor from the compact spanning family. -/
theorem exists_four_part_terminal_sourceRowGeometry_of_old_model_sheets
    {H : Type*} [Fintype H] (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (L a : ℝ) (ha : 0 < a)
    (T : TerminalFourierData Reg Res Mode X Fib) (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ)
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) U)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) U) (hi : ∀ e, 0 ≤ initial e)
    (patch core : H → Set X) (opened : ∀ h, IsOpen (patch h)) (compact : ∀ h, IsCompact (core h))
    (buffered : ∀ h, core h ⊆ patch h)
    (basis : H → Fin q → X → Target) (cutoff : H → Fin q → X → ℝ)
    (basisSmooth : ∀ h l, ContDiffOn ℝ ∞ (basis h l) (patch h))
    (cutoffSmooth : ∀ h l, ContDiffOn ℝ ∞ (cutoff h l) (patch h))
    (models : Set Model) (compactModels : IsCompact models)
    (rank : ∀ B ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ B t.1 t.2)) = ⊤) :
    ∃ α > (0 : ℝ), ∃ Cmin ≥ (1 : ℝ), ∀ C ≥ Cmin, ∀ (hist : ShapePrices) (oldSheet : H → X → Model),
    (∀ h, ContDiffOn ℝ ∞ (oldSheet h) (patch h)) →
    ∃ δ radius R₀ framePrice strengthPrice Czero : ℝ, 0 < δ ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (ar ai : Res → (x : X) → Fin 2 → Fib x) (read : (x : X) → Fib x →ₗᵢ[ℝ] Target)
      (axis : Ax → X → Target) (ratio phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := ar, sinAccel := ai}
      T.PreservesEnergy ar ai → w.main = packet Tact data read axis → w.receiverSize = receivingScale data axis ratio →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ history : ShapeInputs J K U initial hist w f, w.eOld+w.t+w.μ ≤ δ →
      ∀ (leaf : Fin q → H) (modelLeaf : H),
      (∀ l, MapsTo w.point w.domain (patch (leaf l))) →
      (∀ l, MapsTo w.point w.observations (core (leaf l))) →
      (∀ l, EqOn (fun y ↦ f.frame y (EuclideanSpace.single l (1 : ℝ))) (basis (leaf l) l ∘ w.point) w.domain) →
      (∀ l, f.kind l = .ordinary → EqOn (f.cutoff l) (cutoff (leaf l) l ∘ w.point) w.domain) →
      MapsTo w.point w.domain (patch modelLeaf) → MapsTo w.point w.observations (core modelLeaf) →
      EqOn (f.model C w.point) (oldSheet modelLeaf ∘ w.point) w.domain →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      TerminalSourceRowGeometryObservation atlas g m N L a α radius R₀ framePrice strengthPrice Czero
        w f history.physicalOld := by
  classical
  obtain ⟨B,Cut,operators⟩ := exists_compact_oldOperatorMaterials J patch core opened compact buffered
    basis cutoff basisSmooth cutoffSmooth
  obtain ⟨α,hα,lower⟩ := exists_shape_model_family_floor models compactModels rank
  refine Exists.elim (exists_four_part_terminal_sourceRowGeometry_of_model_floor_and_old_jets
    (q := q) (Donor := Donor) (Copy := Copy) atlas g m N J hJ order L a ha T base initial K U
    hK hU hKU hφ hψ hi α hα) ?_
  rintro Cmin ⟨hmin,purchase⟩
  refine ⟨α,hα,Cmin,hmin,?_⟩
  intro C hC hist oldSheet modelSmooth
  obtain ⟨Sold,hOld,modelPrice⟩ := exists_compact_coefficient_jet_price core compact oldSheet
    (fun h y hy ↦ (modelSmooth h).contDiffAt ((opened h).mem_nhds (buffered h hy))) 0 J
  obtain ⟨δ,radius,R₀,P,E₀,Czero,hδ,hr,hr1,hR₀,hP,hE₀,hzero,geometry⟩ :=
    purchase C hC hist (fun _ ↦ B) (fun _ ↦ Cut) Sold
  refine ⟨δ,radius,R₀,P,E₀,Czero,hδ,hr,hr1,hR₀,hP,hE₀,hzero,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w f A ar ai read axis ratio phase Tact energy realized
    sizes first sameC amplitude unit history budget leaf modelLeaf domain sample cols masks modelDomain modelSample sameOld member
  have valid := history.valid
  have oldMaterials := operators w.domain w.observations valid.openDomain valid.observed f leaf w.center w.scale
    valid.scale_le (fun l y hy ↦ domain l hy) (fun l y hy ↦ sample l hy) cols masks
  have modelBound : ∀ j ≤ J, ∀ y ∈ core modelLeaf, ‖iteratedFDeriv ℝ j (oldSheet modelLeaf) y‖ ≤ Sold := by
    intro j hj y hy
    simpa only [Nat.add_zero] using modelPrice modelLeaf j hj y hy
  have oldTable := native_operator_material valid.openDomain valid.observed w.center w.scale valid.scale_le
    (fun y hy ↦ modelDomain hy) (fun y hy ↦ modelSample hy) (modelSmooth modelLeaf)
    (C := ⟨Sold,hOld⟩) modelBound sameOld
  have oldJet : JetBudget J nativeScale w.domain w.observations (f.model w.C w.point) Sold := by
    rw [sameC]
    exact oldTable.2
  exact geometry weight pulseAmp pulseE rOrd rPulse rTerm w f A ar ai read axis ratio phase energy realized
    sizes first sameC amplitude unit history budget oldMaterials oldJet (fun y hy ↦ lower _ (member y hy))

end FourPartSource

end Source

#print axioms exists_four_part_terminal_sourceRowGeometry_of_history
#print axioms exists_four_part_terminal_sourceRowGeometry_of_compact_materials
#print axioms exists_four_part_terminal_sourceRowGeometry_of_old_model_sheets
#print axioms exists_four_part_terminal_sourceRowGeometry_of_model_floor_and_old_jets
#print axioms exists_four_part_terminal_sourceRowGeometry_of_model_floor_and_room_jets
#print axioms terminal_model_jet_of_full_normal
#print axioms terminal_native_normal_eq_of_installed_position

#print axioms TerminalOldOperatorMaterials.of_performed_fields
#print axioms exists_terminal_frame_strength_budget_of_performed_fields
#print axioms terminal_installed_hessian_of_history
#print axioms exists_terminal_material_sourceRowGeometry_of_history

#print axioms exists_terminal_material_sourceRowGeometry
#print axioms exists_terminal_material_sourceRowGeometry_with_values

end CriticalEmbedding.Convergence
end
