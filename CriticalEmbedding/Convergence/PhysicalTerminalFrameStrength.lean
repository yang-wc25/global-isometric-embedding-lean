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
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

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

private theorem native_operator_material {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {K U O Z : Set X} (hO : IsOpen O) (hZ : Z ⊆ O) (c : X) (s : {r : ℝ // 0 < r})
    (small : (s : ℝ) ≤ 1) (inside : ∀ x ∈ O, c+(s : ℝ) • x ∈ U) (sample : ∀ x ∈ Z, c+(s : ℝ) • x ∈ K)
    {f u : X → V} (smooth : ContDiffOn ℝ ∞ f U) {C : ℝ≥0}
    (raw : ∀ j ≤ J, ∀ y ∈ K, ‖iteratedFDeriv ℝ j f y‖ ≤ C)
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
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le small)).trans
    (raw j hj _ (sample x hx))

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
    let D := firstJetNormal (fderiv ℝ w.old y)
    have fixed : D.starProjection.comp (L y) = L y := by
      apply ContinuousLinearMap.ext
      intro v
      apply Submodule.starProjection_eq_self_iff.mpr
      change L y v ∈ firstJetNormal (fderiv ℝ w.old y)
      rw [← raw.frameImage y hy]
      exact ⟨v,rfl⟩
    have self : D.starProjection.adjoint = D.starProjection :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection D)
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

section Source

variable {ι M : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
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
theorem exists_terminal_material_sourceRowGeometry_with_values (A : BufferedScalarAtlas ι n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (L a R Hf Smodel Emax : ℝ) (ha : 0 < a)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun uv : X × X ↦ T uv.1 uv.2)) = ⊤) :
    ∃ η α radius R₀ framePrice strengthPrice Czero : ℝ, 0 < η ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Window₀) (f : OldFrame n (criticalDim n) q)
        (history : ShapeInputs J K U initial hist w f), w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      ∀ K₀ KC : ℝ, let fee := K₀/w.C^2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : ι) (c : ι → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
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
  obtain ⟨η,F₀,E₀,D,hη,hF₀,hE₀,_,ops⟩ := exists_terminal_frame_strength_budget (n := n) (k := criticalDim n)
    (Reg := Reg) (Id := Id) (Donor := Donor) (Copy := Copy) (d := d) J hist basisCost cutoffCost
  let B := max R D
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
theorem exists_terminal_material_sourceRowGeometry (A : BufferedScalarAtlas ι n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (L a R Hf Smodel Emax : ℝ) (ha : 0 < a)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun uv : X × X ↦ T uv.1 uv.2)) = ⊤) :
    ∃ η α radius R₀ framePrice strengthPrice : ℝ, 0 < η ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Window₀) (f : OldFrame n (criticalDim n) q)
        (history : ShapeInputs J K U initial hist w f), w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      ∀ K₀ KC : ℝ, let fee := K₀/w.C^2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : ι) (c : ι → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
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
  let u := w.μ⁻¹ • w.Z
  have ho := history.valid.openDomain
  have oldSmooth : ContDiffOn ℝ ∞ (fderiv ℝ w.old) w.domain :=
    history.nativeOldSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have dispSmooth : ContDiffOn ℝ ∞ (fderiv ℝ u) w.domain :=
    history.displacementSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have old : JetBudget (J+1) nativeScale w.domain w.domain (fderiv ℝ w.old) hist.firsts :=
    ⟨oldSmooth.of_le (by simp),history.firstOld⟩
  have disp : JetBudget (J+1) nativeScale w.domain w.domain (fderiv ℝ u) hist.firsts :=
    ⟨dispSmooth.of_le (by simp),history.firstDisplacement⟩
  have joined := JetBudget.add ho Set.Subset.rfl old (JetBudget.const_smul ho Set.Subset.rfl w.μ disp)
  have update : w.old+w.μ • u = w.old+w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ history.valid.μ_pos.ne',one_smul]
  have native := terminal_native_shape_identity w f history.physicalOld F hopen
    history.valid.μ_pos (history.oldNative.mono inside) installed
  have same : EqOn (fderiv ℝ (nativePosition F w.center w.scale))
      (fderiv ℝ w.old + w.μ • fderiv ℝ u) Ω := by
    intro x hx
    rw [native.1 x hx,←update]
    have df := (history.nativeOldSmooth.contDiffAt (ho.mem_nhds (inside hx))).differentiableAt (by simp)
    have du := (history.displacementSmooth.contDiffAt (ho.mem_nhds (inside hx))).differentiableAt (by simp)
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  intro k hk x hx
  have bound := joined.2.2 (k+1) (Nat.succ_le_succ hk) x (inside hx)
  simp only [nativeScale,one_pow,one_mul,abs_of_pos history.valid.μ_pos] at bound
  have cost := mul_le_of_le_one_left hist.firsts.property history.valid.μ_le
  rw [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv,
    ((same.eventuallyEq_of_mem (hopen.mem_nhds hx)).iteratedFDeriv ℝ (k+1)).eq_of_nhds]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb hb₁)).trans
    (bound.trans (by linarith only [cost]))

/-- The two first-derivative tables of the actual terminal history pay for the
installed Hessian while retaining the value bounds and the common synthesis
lower bound for the transported rows. -/
theorem exists_terminal_material_sourceRowGeometry_of_history (A : BufferedScalarAtlas ι n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (L a R Smodel Emax : ℝ) (ha : 0 < a)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun uv : X × X ↦ T uv.1 uv.2)) = ⊤) :
    ∃ η α radius R₀ framePrice strengthPrice Czero : ℝ, 0 < η ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Id d → ℝ) (w : Window₀) (f : OldFrame n (criticalDim n) q)
        (history : ShapeInputs J K U initial hist w f), w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      ∀ K₀ KC : ℝ, let fee := K₀/w.C^2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : ι) (c : ι → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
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

end Source

#print axioms terminal_installed_hessian_of_history
#print axioms exists_terminal_material_sourceRowGeometry_of_history

#print axioms exists_terminal_material_sourceRowGeometry
#print axioms exists_terminal_material_sourceRowGeometry_with_values

end CriticalEmbedding.Convergence
end
