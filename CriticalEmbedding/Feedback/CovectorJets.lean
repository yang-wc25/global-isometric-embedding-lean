import CriticalEmbedding.Feedback.HarmonicRotation

/-! Prices for the actual shifted Schwartz profiles and both
ordinary covectors at the registered width. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



variable {h : ℕ}


open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem registeredSlotNarrow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {N : ℕ} {b w : Pos} {Ω Z : Set X} {C : ℝ}
    (le : (w : ℝ) ≤ b) (jet : ForcingJet N b Ω Z f C) :
    ForcingJet N w Ω Z f C := by
  simpa only [max_eq_left ((div_le_one b.property).2 le),one_pow,one_mul] using
    jet.change_width (v := w) (le_refl N) (Subset.refl Ω) (Subset.refl Z)

#print axioms registeredSlotNarrow

/-- Pull the full jet back by the inverse physical translation and
dilation. The width in the jet cancels each inverse derivative power. -/
theorem registered_fine_terminal_shift {J : ℕ} {value : ℝ} {g : X → V}
    (jet : ForcingJet J ⟨1,one_pos⟩ univ univ g value) (c : X) (d : Pos) :
    ForcingJet J d univ univ (fun x => g ((d:ℝ)⁻¹ • (x-c))) value := by
  let f := fun x : X => g ((d:ℝ)⁻¹ • (x-c))
  have sm : ContDiff ℝ ∞ f :=
    (contDiffOn_univ.mp jet.smooth).comp ((contDiff_id.sub contDiff_const).const_smul _)
  have same : (fun y : X => f (c+(d:ℝ) • y)) = g := by
    funext y
    simp only [f,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ d.property.ne',one_smul]
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),jet.budget.2.1,?_⟩
  intro i hi x _
  let y := (d:ℝ)⁻¹ • (x-c)
  have back : c+(d:ℝ) • y = x := by
    unfold y
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have b : (1:ℝ)^i * ‖iteratedFDeriv ℝ i g y‖ ≤ value := jet.budget.2.2 i hi y (mem_univ _)
  rw [one_pow,one_mul,← same,registered_affine_jet_norm,back] at b
  exact b

#print axioms registered_fine_terminal_shift

/-- Read one of the purchased profiles on any set of exterior samples.
The physical derivative weight is cancelled exactly at every order. -/
theorem registered_fine_far_profile {D₁ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    {J p : ℕ} {U Z : Set X} (c : X) (d : Pos) {R value : ℝ} (rp : 0 < R)
    (far : ∀ x ∈ Z, R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖)
    (h : SchwartzMap X D₁) (bound : ∀ l ≤ J, SchwartzMap.seminorm ℝ p l h ≤ value) :
    ForcingJet J d U Z (fun x => h ((d:ℝ)⁻¹ • (x-c))) (value/R^p) := by
  let f := fun x : X => h ((d:ℝ)⁻¹ • (x-c))
  have sm : ContDiff ℝ ∞ f := h.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have same : (fun y => f (c+(d:ℝ) • y)) = (h : X → D₁) := by
    funext y
    simp only [f,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ d.property.ne',one_smul]
  have nn : 0 ≤ value := (apply_nonneg _ _).trans (bound 0 (Nat.zero_le _))
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),div_nonneg nn (pow_nonneg rp.le p),?_⟩
  intro k hk x hx
  let y := (d:ℝ)⁻¹ • (x-c)
  have back : c+(d:ℝ) • y = x := by
    unfold y
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have cost : (d:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ = ‖iteratedFDeriv ℝ k (h : X → D₁) y‖ := by
    rw [← same,registered_affine_jet_norm,back]
  apply (le_div_iff₀ (pow_pos rp p)).mpr
  change (d:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ * R^p ≤ value
  rw [cost,mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp.le (far x hx) p)
    (norm_nonneg _)).trans ((SchwartzMap.le_seminorm ℝ p k h y).trans (bound k hk))

#print axioms registered_fine_far_profile

/-- A common scalar for the two physical covectors before inserting the
physical width, the spatial moment and the actual four-profile bill. -/
def registeredFineCovectorPrice (J : ℕ) (G B₀ : ℝ) : ℝ :=
  let Q := (2:ℝ)^(J+1)
  let H := max ‖Complex.reCLM‖ ‖Complex.imCLM‖
  (Q*B₀*(H*(Q*G*(1+1))) + Q*B₀*(H*(Q*(Q*G*‖Complex.I‖)*(1+1)))) +
    (Q*(H*G)+Q*(H*G))

private theorem registered_fine_profile_samples {D₁ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    {J p : ℕ} {U Z : Set X} (c : X) {d δ : Pos} (fit : (δ:ℝ) ≤ d)
    {R value : ℝ} (rp : 0 < R)
    (far : p = 0 ∨ ∀ x ∈ Z, R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖)
    (h : SchwartzMap X D₁) (bound : ∀ l ≤ J, SchwartzMap.seminorm ℝ p l h ≤ value) :
    ForcingJet J δ U Z (fun x => h ((d:ℝ)⁻¹ • (x-c))) (value/R^p) := by
  apply registeredSlotNarrow fit
  rcases far with eq | outside
  · subst p
    rw [pow_zero,div_one]
    have sm : ContDiff ℝ ∞ (h : X → D₁) := h.smooth'
    have unit : ForcingJet J ⟨1,one_pos⟩ univ univ (h : X → D₁) value := by
      refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),
        (apply_nonneg _ _).trans (bound 0 (Nat.zero_le _)),?_⟩
      intro k hk y _
      change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (h : X → D₁) y‖ ≤ value
      rw [one_pow,one_mul]
      apply le_trans _ (bound k hk)
      simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℝ 0 k h y
    simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using
      (registered_fine_terminal_shift unit c d).change_width (v:=d) (le_refl J)
        (subset_univ U) (subset_univ Z)
  exact registered_fine_far_profile c d rp outside h bound

private theorem registered_fine_smul_dual {J : ℕ} {δ : Pos} {U Z : Set X}
    (op : IsOpen U) (sub : Z ⊆ U) {f : X → ℝ} {g : X → StrongDual ℝ X} {C T : ℝ}
    (left : ForcingJet J δ U Z f C) (right : ForcingJet J δ U Z g T) :
    ForcingJet J δ U Z (fun x => f x • g x) ((2:ℝ)^J*T*C) := by
  rw [mul_right_comm]
  exact ForcingJet.product op sub left right

/-- Form the two actual dual fields, with the physical factors d and d².
The same bound works at zero moment and at every exterior moment. -/
theorem registered_fine_covector_jets
    (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade p : ℕ} {δ : Pos} {U Z : Set X} {G B₀ bill R : ℝ}
    (op : IsOpen U) (sub : Z ⊆ U) (order : J ≤ grade)
    (fit : (δ:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (right : ‖β‖ ≤ B₀)
    (phase : ForcingJet (J+1) δ U Z carrier G)
    (cost : RegisteredProfileCosts grade p A B a b bill)
    (rp : 0 < R) (far : p = 0 ∨ ∀ x ∈ Z, R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖) :
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let dual := InnerProductSpace.toDual ℝ X
    let price := (d:ℝ)*registeredFineCovectorPrice J G B₀*(bill/R^p)
    ForcingJet (J+1) δ U Z (fun x => dual (cov x).1) price ∧
    ForcingJet (J+1) δ U Z (fun x => dual (cov x).2) price := by
  intro cov dual price
  let Q := (2:ℝ)^(J+1)
  let H := max ‖Complex.reCLM‖ ‖Complex.imCLM‖
  let S₀ := bill/R^p
  let y := fun x : X => (d:ℝ)⁻¹ • (x-c)
  have bound (l : ℕ) (hl : l ≤ J+1) := cost.2 l (hl.trans (Nat.succ_le_succ order))
  have aj := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far A
    (fun l hl => (bound l hl).2.1)
  have bj := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far B
    (fun l hl => (bound l hl).2.2.1)
  have ar := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far a
    (fun l hl => (bound l hl).2.2.2.1)
  have br := registered_fine_profile_samples (U:=U) (J:=J+1) c fit rp far b
    (fun l hl => (bound l hl).2.2.2.2)
  have mul {f g : X → ℂ} {s t : ℝ}
      (hf : ForcingJet (J+1) δ U Z f s) (hg : ForcingJet (J+1) δ U Z g t) :
      ForcingJet (J+1) δ U Z (fun x => f x*g x) (Q*s*t) :=
    ForcingJet.bilinear op sub (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) hf hg
  have part (L : ℂ →L[ℝ] ℝ) (le : ‖L‖ ≤ H) {f : X → ℂ} {s : ℝ}
      (h : ForcingJet (J+1) δ U Z f s) :
      ForcingJet (J+1) δ U Z (fun x => L (f x)) (H*s) :=
    (ForcingJet.linear op sub L h).increase (mul_le_mul_of_nonneg_right le h.budget.2.1)
  have beta (i : Fin 2) : ForcingJet (J+1) δ U Z (fun _ => β i) B₀ :=
    (ForcingJet.const _).increase ((norm_le_pi_norm β i).trans right)
  let z := fun x => carrier x*(A (y x)+B (y x))
  let w := fun x => carrier x*Complex.I*(A (y x)-B (y x))
  let lead := Q*B₀*(H*(Q*G*(S₀+S₀))) + Q*B₀*(H*(Q*(Q*G*‖Complex.I‖)*(S₀+S₀)))
  let tail := Q*S₀*(H*G)+Q*S₀*(H*G)
  have primary (L : ℂ →L[ℝ] ℝ) (le : ‖L‖ ≤ H) :
      ForcingJet (J+1) δ U Z (fun x => L (z x) • β 0 + L (w x) • β 1) lead :=
    ForcingJet.add op sub
      (registered_fine_smul_dual op sub (part L le (mul phase (ForcingJet.add op sub aj bj))) (beta 0))
      (registered_fine_smul_dual op sub (part L le
        (mul (mul phase (ForcingJet.const Complex.I)) (ForcingJet.sub op sub aj bj))) (beta 1))
  have re := part Complex.reCLM (le_max_left _ _) phase
  have im := part Complex.imCLM (le_max_right _ _) phase
  have realPart := ForcingJet.sub op sub
    (registered_fine_smul_dual op sub re ar) (registered_fine_smul_dual op sub im br)
  have imagPart := ForcingJet.add op sub
    (registered_fine_smul_dual op sub re br) (registered_fine_smul_dual op sub im ar)
  have joint {f g : X → StrongDual ℝ X}
      (main : ForcingJet (J+1) δ U Z f lead) (other : ForcingJet (J+1) δ U Z g tail) :
      ForcingJet (J+1) δ U Z (fun x => (d:ℝ) • f x + (d:ℝ)^2 • g x) price := by
    apply (ForcingJet.add op sub (ForcingJet.scale op sub (d:ℝ) main)
      (ForcingJet.scale op sub ((d:ℝ)^2) other)).increase
    rw [abs_of_pos d.property,abs_of_nonneg (sq_nonneg _)]
    have sq : (d:ℝ)^2 ≤ d := by
      rw [pow_two]
      exact mul_le_of_le_one_right d.property.le small
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right sq other.budget.2.1)).trans_eq ?_
    unfold price registeredFineCovectorPrice lead tail S₀ Q H
    ring
  constructor
  · apply ForcingJet.congr op sub (joint (primary Complex.reCLM (le_max_left _ _)) realPart)
    intro x _
    change dual ((d:ℝ) • ((z x).re • dual.symm (β 0) + (w x).re • dual.symm (β 1)) +
      (d:ℝ)^2 • dual.symm ((carrier x).re • a (y x) - (carrier x).im • b (y x))) = _
    simp only [map_add,map_smul,LinearIsometryEquiv.apply_symm_apply] <;> rfl
  · apply ForcingJet.congr op sub (joint (primary Complex.imCLM (le_max_right _ _)) imagPart)
    intro x _
    change dual ((d:ℝ) • ((z x).im • dual.symm (β 0) + (w x).im • dual.symm (β 1)) +
      (d:ℝ)^2 • dual.symm ((carrier x).re • b (y x) + (carrier x).im • a (y x))) = _
    simp only [map_add,map_smul,LinearIsometryEquiv.apply_symm_apply] <;> rfl

#print axioms registered_fine_covector_jets

/-- The cutoff and the two carrier projections are charged before the
choice of scale and profiles. -/
def registeredFineGatedPrice (J : ℕ) (Cχ D₀ Bβ : ℝ) : ℝ :=
  (2:ℝ)^(J+1)*Cχ*registeredFineCovectorPrice J D₀ Bβ

/-- The actual representatives use vectors, while the coordinate
estimate prices their Riesz images. The inverse is a contraction even
in dimension zero. -/
theorem registered_fine_covector_vector
    {J : ℕ} {δₚ : Pos} {U : Set X} (op : IsOpen U) (v : X → X) {B : ℝ}
    (jet : ForcingJet J δₚ U U (fun x => InnerProductSpace.toDual ℝ X (v x)) B) :
    ForcingJet J δₚ U U v B := by
  let dual := InnerProductSpace.toDual ℝ X
  let sharp := dual.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have bound : ‖sharp‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (dual.symm.norm_map x).le
  refine ForcingJet.congr op Subset.rfl
    ((ForcingJet.linear op Subset.rfl sharp jet).increase
      (mul_le_of_le_one_left jet.budget.2.1 bound)) ?_
  intro x _
  exact (dual.symm_apply_apply (v x)).symm

#print axioms registered_fine_covector_vector

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
