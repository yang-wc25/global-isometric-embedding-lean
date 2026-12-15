import CriticalEmbedding.Convergence.PhysicalAxialContact
import CriticalEmbedding.Correction.Phase1.AffineMaterialJets

/-! Weighted Schwartz rectangles for the actual projected primary
second harmonic. No fixed cutoff radius is charged: one polynomial
weight is spent on the movement of the identical projection. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff Topology Classical

namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "FRow" => (Key →₀ ℤ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false


open scoped TensorProduct
open CriticalEmbedding.Phase1


local notation "UnitWidth" => (⟨1,one_pos⟩ : Pos)


attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- A price of the first derivative itself gives a factor d rather than
d/w. In particular there is no loss of 1/w in this estimate. -/
theorem shift_at_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {Ω K : Set X} {d w : Pos} {A : ℝ} {c y : X} {P : X → V}
    (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ w) (hit : c+(d:ℝ) • y ∈ K)
    (smooth : ContDiffOn ℝ ∞ P Ω) (jet : ForcingJet N w Ω K (fderiv ℝ P) A) :
    ForcingJet N d Ω {c+(d:ℝ) • y} (P - fun _ ↦ P c) (A*(1+‖y‖)*(d:ℝ)) := by
  have sm := smooth.sub (contDiffOn_const (c:=P c))
  have ha := jet.budget.2.1
  have hd := d.property
  refine ⟨sm,sm.of_le (by simp),by positivity,?_⟩
  intro i hi z hz
  rw [mem_singleton_iff] at hz
  subst z
  cases i with
  | zero =>
    have diff (x) (hx : x ∈ K) := (smooth.contDiffAt (op.mem_nhds (inside hx))).differentiableAt
      (by simp)
    have bound (x) (hx : x ∈ K) : ‖fderiv ℝ P x‖ ≤ A := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using jet.budget.2.2 0 (Nat.zero_le _) x hx
    have mv := cvx.norm_image_sub_le_of_norm_fderiv_le diff bound center hit
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.sub_apply]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd] at mv
    exact mv.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd.le) ha).trans_eq (by ring))
  | succ k =>
    let x := c+(d:ℝ) • y
    have atZ := (smooth.contDiffAt (op.mem_nhds (inside hit))).of_le
      (by simp : ((k+1:ℕ) : ℕ∞ω) ≤ ∞)
    rw [iteratedFDeriv_sub_apply (f:=P) (g:=fun _ : X ↦ P c) atZ contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (P c),Pi.zero_apply,sub_zero]
    have cell := jet.budget.2.2 k (by omega) x hit
    have lower := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le width k)
      (norm_nonneg _)).trans cell
    rw [norm_iteratedFDeriv_fderiv] at lower
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left lower hd.le).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha
        (le_add_of_nonneg_right (norm_nonneg _))) hd.le)
#print axioms shift_at_point

section Projection

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The unprojected stress has a squared gain. Movement costs only
the first derivative of the actual projection and the true full source. -/
theorem projection_at_point {N : ℕ} {Ω K : Set X} {d w : Pos} {A B feePoint : ℝ}
    {c y : X} {P : X → S →L[ℝ] S} (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ w) (hit : c+(d:ℝ) • y ∈ K)
    (smooth : ContDiffOn ℝ ∞ P Ω) (jet : ForcingJet N w Ω K (fderiv ℝ P) A)
    (s : S) (plane : P c s = s) (H : X → StrongDual ℝ S)
    (full : ForcingJet N d Ω {c+(d:ℝ) • y} H B)
    (plain : ForcingJet N d Ω {c+(d:ℝ) • y} (fun z ↦ H z s/2) feePoint) :
    ForcingJet N d Ω {c+(d:ℝ) • y} (fun z ↦ H z (P z s)/2)
      (feePoint+(2:ℝ)^N*B*‖s‖*A*(1+‖y‖)*(d:ℝ)/2) := by
  have sub : {c+(d:ℝ) • y} ⊆ Ω := singleton_subset_iff.mpr (inside hit)
  have delta := shift_at_point op inside cvx center width hit smooth jet
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S s
  have evNorm : ‖ev‖ ≤ ‖s‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun T ↦ (T.le_opNorm s).trans_eq (mul_comm _ _))
  have shift := (ForcingJet.linear op sub ev delta).increase
    (mul_le_mul_of_nonneg_right evNorm delta.budget.2.1)
  let read := ContinuousLinearMap.id ℝ (StrongDual ℝ S)
  have paid := ForcingJet.bilinear op sub read ContinuousLinearMap.norm_id_le full shift
  have sum := ForcingJet.add op sub plain (ForcingJet.scale op sub (1/2:ℝ) paid)
  refine (ForcingJet.congr (g:=fun z ↦ H z (P z s)/2) op sub sum ?_).increase ?_
  · intro z _
    change H z (P z s)/2 = H z s/2 + (1/2:ℝ)*H z (P z s-P c s)
    rw [plane,map_sub (H z)]
    ring
  · apply le_of_eq
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
#print axioms projection_at_point

private theorem complex_half {N : ℕ} {Ω Z : Set X} {d : Pos} {f g : X → ℝ} {feePoint : ℝ}
    (op : IsOpen Ω) (sub : Z ⊆ Ω)
    (re : ForcingJet N d Ω Z (fun z ↦ f z/2) feePoint)
    (im : ForcingJet N d Ω Z (fun z ↦ g z/2) feePoint) :
    ForcingJet N d Ω Z (fun z ↦ ((f z:ℂ)+Complex.I*(g z:ℂ))/2) (feePoint+feePoint) := by
  let l := Complex.ofRealCLM
  let r := Complex.I • Complex.ofRealCLM
  have nl : ‖l‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x
    change ‖(x:ℂ)‖ ≤ 1*‖x‖
    simp
  have nr : ‖r‖ ≤ 1 := by simpa only [r,norm_smul,Complex.norm_I,one_mul] using nl
  have p := (ForcingJet.linear op sub l re).increase (mul_le_of_le_one_left re.budget.2.1 nl)
  have q := (ForcingJet.linear op sub r im).increase (mul_le_of_le_one_left im.budget.2.1 nr)
  refine ForcingJet.congr op sub (ForcingJet.add op sub p q) ?_
  intro z _
  change ((f z:ℂ)+Complex.I*(g z:ℂ))/2 = ((f z/2:ℝ):ℂ)+Complex.I*((g z/2:ℝ):ℂ)
  push_cast
  ring

end Projection

/-- The precise handoff from the two uncut Schwartz profiles and the
measured cutoff. Arbitrary finite weighted rectangles use only the
fixed profile seminorms, never a bound on the expanding support radius. -/
theorem cutoff_schwartz_pair (N p : ℕ) {χ : X → ℝ} {μ : ℝ}
    (cut : ForcingJet (N+1) UnitWidth univ univ χ μ)
    (P Q : SchwartzMap X Y) (a b : X → Y)
    (same : ∀ y : X, GaussianPrimary.envelope y • a y = χ y • P y ∧
      GaussianPrimary.envelope y • b y = χ y • Q y) :
    let cost := fun f : SchwartzMap X Y ↦ (2:ℝ)^(p+1)*
      ((Finset.Iic (p+1,N+1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)) f
    let Cstar := ((2:ℝ)^(N+1)*μ*(max (cost P) (cost Q)))^2
    ∀ y : X, ∃ feePoint : ℝ, (1+‖y‖)^(p+1)*feePoint^2 ≤ Cstar ∧
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • a z) feePoint ∧
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • b z) feePoint := by
  intro cost Cstar y
  let H := max (cost P) (cost Q)
  let u := (1+‖y‖)^(p+1)
  have h : 1 ≤ u := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
  have pos : 0 < u := zero_lt_one.trans_le h
  have bound (f : SchwartzMap X Y) (hf : cost f ≤ H) (l : ℕ) (hl : l ≤ N+1) :
      ‖iteratedFDeriv ℝ l (f : X → Y) y‖ ≤ H/u := by
    rw [le_div_iff₀ pos,mul_comm]
    exact (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(p+1,N+1)) (k:=p+1)
      (n:=l) le_rfl hl f y).trans hf
  have price : ForcingJet (N+1) UnitWidth univ {y} χ μ :=
    ⟨cut.smooth,cut.budget.1,cut.budget.2.1,fun l hl z _ ↦ cut.budget.2.2 l hl z (mem_univ _)⟩
  have atPoint (f : SchwartzMap X Y) (hf : cost f ≤ H) (q : X → Y)
      (eq : ∀ z, GaussianPrimary.envelope z • q z = χ z • f z) :
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • q z)
        ((2:ℝ)^(N+1)*μ*(H/u)) := by
    have field : ForcingJet (N+1) UnitWidth univ {y} (f : X → Y) (H/u) := by
      refine ⟨f.smooth'.contDiffOn,f.smooth'.contDiffOn.of_le (by simp),
        (norm_nonneg _).trans (bound f hf 0 (Nat.zero_le _)),?_⟩
      intro l hl z hz
      rw [mem_singleton_iff] at hz
      subst z
      change (1:ℝ)^l*‖iteratedFDeriv ℝ l (f : X → Y) y‖ ≤ _
      rw [one_pow,one_mul]
      exact bound f hf l hl
    exact ForcingJet.congr isOpen_univ (subset_univ _)
      (ForcingJet.product isOpen_univ (subset_univ _) price field) (fun z _ ↦ eq z)
  refine ⟨(2:ℝ)^(N+1)*μ*(H/u),?_,atPoint P (le_max_left _ _) a (fun z ↦ (same z).1),
    atPoint Q (le_max_right _ _) b (fun z ↦ (same z).2)⟩
  let m := (2:ℝ)^(N+1)*μ*(H/u)
  have e : u*m = (2:ℝ)^(N+1)*μ*H := by
    dsimp only [m]
    field_simp
  change u*m^2 ≤ ((2:ℝ)^(N+1)*μ*H)^2
  rw [←e,mul_pow u m 2]
  have upper : u ≤ u^2 := by rw [pow_two]; exact le_mul_of_one_le_left pos.le h
  exact mul_le_mul_of_nonneg_right upper (sq_nonneg (m:ℝ))
#print axioms cutoff_schwartz_pair

/-- Estimate the true complex Schwartz reading on a complete finite
rectangle. The tail is treated by the original cutoff germ. Only the
square of the profile price times one extra polynomial weight enters. -/
theorem projected_rectangle {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {N k : ℕ} {Ω K : Set X} {d w : Pos} {A B a Cstar : ℝ} {c : X}
    {P : X → S →L[ℝ] S} (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ w) (smooth : ContDiffOn ℝ ∞ P Ω)
    (jet : ForcingJet N w Ω K (fderiv ℝ P) A)
    (s : S) (plane : P c s = s) {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    {mask : X → ℝ} (body : tsupport mask ⊆ K)
    (off : ∀ x, mask x = 0 → T.1 x = 0 ∧ T.2 x = 0)
    (nn : 0 ≤ B) (ha : 0 ≤ a) (hC : 0 ≤ Cstar)
    (localPay : ∀ y : X, let x := c+(d:ℝ) • y
      x ∈ tsupport mask → ∃ feePoint : ℝ, (1+‖y‖)^(k+1)*feePoint^2 ≤ Cstar ∧
        ForcingJet N d Ω {x} T.1 (B*feePoint^2) ∧ ForcingJet N d Ω {x} T.2 (B*feePoint^2) ∧
        ForcingJet N d Ω {x} (fun z ↦ T.1 z s/2) (a*feePoint^2*(d:ℝ)^2) ∧
        ForcingJet N d Ω {x} (fun z ↦ T.2 z s/2) (a*feePoint^2*(d:ℝ)^2))
    (g : X → ℂ) (read : ∀ y : X, let x := c+(d:ℝ) • y
      g y = ((T.1 x (P x s):ℂ)+Complex.I*(T.2 x (P x s):ℂ))/2) :
    ∀ i ≤ k, ∀ l ≤ N, ∀ y : X,
    ‖y‖^i * ‖iteratedFDeriv ℝ l g y‖ ≤
      ((2:ℝ)^N*B*‖s‖*A*Cstar)*(d:ℝ)+(2*a*Cstar)*(d:ℝ)^2 := by
  intro i hi l hl y
  let x := c+(d:ℝ) • y
  let H := fun z ↦ ((T.1 z (P z s):ℂ)+Complex.I*(T.2 z (P z s):ℂ))/2
  have eq : g = fun z ↦ H (c+(d:ℝ) • z) := funext read
  have hA := jet.budget.2.1
  have hd := d.property
  by_cases hit : x ∈ tsupport mask
  · have inK := body hit
    have sub : {x} ⊆ Ω := singleton_subset_iff.mpr (inside inK)
    obtain ⟨feePoint,cap,fr,fi,pr,pi₀⟩ := localPay y hit
    have left := projection_at_point (y:=y) op inside cvx center width inK smooth jet s plane T.1 fr pr
    have right := projection_at_point (y:=y) op inside cvx center width inK smooth jet s plane T.2 fi pi₀
    have both := complex_half (f:=fun z ↦ T.1 z (P z s)) (g:=fun z ↦ T.2 z (P z s)) op sub left right
    have aff := affine_material_source_jet op (f:=H) l (both.smooth.of_le (by simp)) c (d:ℝ) y (inside inK)
    rw [eq,aff,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hd _)]
    have point := both.budget.2.2 l hl x (mem_singleton x)
    apply (mul_le_mul_of_nonneg_left point (pow_nonneg (norm_nonneg y) i)).trans
    have s₁ : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have sm : ‖y‖^i ≤ (1+‖y‖)^k :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
        (pow_le_pow_right₀ s₁ hi)
    have hi₁ : ‖y‖^i*(1+‖y‖)*feePoint^2 ≤ Cstar := by
      rw [pow_succ] at cap
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right sm (zero_le_one.trans s₁)) (sq_nonneg feePoint)).trans cap
    have hi₀ : ‖y‖^i*feePoint^2 ≤ Cstar :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (pow_nonneg (norm_nonneg y) i) s₁) (sq_nonneg feePoint)).trans hi₁
    have h₁ := mul_le_mul_of_nonneg_left hi₁
      (show 0 ≤ (2:ℝ)^N*B*‖s‖*A*(d:ℝ) by positivity)
    have h₀ := mul_le_mul_of_nonneg_left hi₀ (show 0 ≤ 2*a*(d:ℝ)^2 by positivity)
    exact le_trans (le_of_eq (by ring)) ((add_le_add h₁ h₀).trans_eq (by ring))
  · have germ : g =ᶠ[𝓝 y] (0 : X → ℂ) := by
      have cont : Continuous (fun u : X ↦ c+(d:ℝ) • u) := by fun_prop
      have v : ∀ᶠ z in 𝓝 y, c+(d:ℝ) • z ∉ tsupport mask :=
        (cont.continuousAt (x:=y)).eventually ((isClosed_tsupport mask).isOpen_compl.eventually_mem hit)
      filter_upwards [v] with z hz
      have vanish : mask (c+(d:ℝ) • z) = 0 := by
        by_contra h
        exact hz (subset_tsupport mask h)
      obtain ⟨hr,hi'⟩ := off _ vanish
      simp [eq,H,hr,hi']
    rw [(germ.iteratedFDeriv ℝ l).eq_of_nhds]
    have zero := (show ForcingJet N UnitWidth Ω {y} (0 : X → ℂ) 0 from ForcingJet.zero).budget.2.2
      l hl y (mem_singleton y)
    change (1:ℝ)^l*‖iteratedFDeriv ℝ l (0 : X → ℂ) y‖ ≤ 0 at zero
    rw [one_pow,one_mul] at zero
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) zero).trans (by positivity)
#print axioms projected_rectangle

private theorem contracted_variation {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ} {d : Pos} {Ω Z : Set X}
    {P : X → S →L[ℝ] S} {A : ℝ} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    (embed : W →L[ℝ] S) (bound : ‖embed‖ ≤ 1) (delta : ForcingJet N d Ω Z P A) :
    ForcingJet N d Ω Z (fun z ↦ (P z).comp embed) A := by
  let L₁ : (S →L[ℝ] S) →L[ℝ] W →L[ℝ] S := (ContinuousLinearMap.compL ℝ W S S).flip embed
  letI : Norm ((S →L[ℝ] S) →L[ℝ] W →L[ℝ] S) :=
    ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := S →L[ℝ] S) (F := W →L[ℝ] S)
  have short : ‖L₁‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro U
    exact (U.opNorm_comp_le embed).trans (by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) bound)
  exact (ForcingJet.linear op sub L₁ delta).increase (mul_le_of_le_one_left delta.budget.2.1 short)

private theorem contracted_half {S W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ} {d : Pos} {Ω Z : Set X}
    {T : X → StrongDual ℝ S} {P : X → W →L[ℝ] S} {A B : ℝ}
    (op : IsOpen Ω) (sub : Z ⊆ Ω)
    (jT : ForcingJet N d Ω Z T A) (jP : ForcingJet N d Ω Z P B) :
    ForcingJet N d Ω Z (fun z ↦ (1/2:ℝ) • (T z).comp (P z))
        (|(1/2:ℝ)| * ((2:ℝ)^N*A*B)) := by
  exact ForcingJet.scale op sub (1/2:ℝ)
    (ForcingJet.bilinear (V := S →L[ℝ] ℝ) (P := W →L[ℝ] S) (Q := W →L[ℝ] ℝ)
      op sub (ContinuousLinearMap.compL ℝ W S ℝ)
      (ContinuousLinearMap.norm_compL_le ℝ W S ℝ) jT jP)

private theorem homogeneous_jet_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : X → V) (l : ℕ) (z : X) (t : ℝ) (ht : 0 < t) :
    ‖t • iteratedFDeriv ℝ l g z‖ = t * ‖iteratedFDeriv ℝ l g z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]

/-- Weighted price on the entire frozen kernel (without a missing-row
assumption), suitable for each real output of quartic_full_kernel_source.
The ambient projection is never charged at order zero. -/
theorem kernel_rectangle {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {N k : ℕ} {Ω K : Set X} {d w : Pos} {A B Cstar : ℝ} {c : X}
    {P : X → S →L[ℝ] S} (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ w) (small : (d:ℝ) ≤ 1)
    (smooth : ContDiffOn ℝ ∞ P Ω) (jet : ForcingJet N w Ω K (fderiv ℝ P) A)
    (R : Submodule ℝ S) (plane : ∀ s : R, P c s = s.val)
    {T : X → StrongDual ℝ S} {mask : X → ℝ} (body : tsupport mask ⊆ K)
    (off : ∀ x, mask x = 0 → T x = 0) (nn : 0 ≤ B) (hC : 0 ≤ Cstar)
    (localPay : ∀ y : X, let x := c+(d:ℝ) • y
      x ∈ tsupport mask → ∃ feePoint : ℝ, (1+‖y‖)^(k+1)*feePoint^2 ≤ Cstar ∧
        ForcingJet N d Ω {x} T (B*feePoint^2))
    (g : X → StrongDual ℝ R) (read : ∀ y : X, ∀ s : R, let x := c+(d:ℝ) • y
      g y s = T x (P x s)/2) :
    ∀ i ≤ k, ∀ l ≤ N, ∀ y : X,
    ‖y‖^i * ‖iteratedFDeriv ℝ l g y‖ ≤ (2:ℝ)^N * B * (1+A) * Cstar / 2 := by
  intro i hi l hl y
  let x := c+(d:ℝ) • y
  let embed := R.subtypeL
  let H := fun z ↦ (1/2:ℝ) • (T z).comp ((P z).comp embed)
  have eq : g = fun z ↦ H (c+(d:ℝ) • z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro s
    rw [read]
    change T (c+(d:ℝ) • z) (P (c+(d:ℝ) • z) s) / 2 = (1/2:ℝ)*T (c+(d:ℝ) • z) (P (c+(d:ℝ) • z) s)
    ring
  have hA := jet.budget.2.1
  have hd := d.property
  by_cases hit : x ∈ tsupport mask
  · have inK := body hit
    have sub : {x} ⊆ Ω := singleton_subset_iff.mpr (inside inK)
    obtain ⟨feePoint,cap,fr⟩ := localPay y hit
    have bound : ‖embed‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun s ↦ by rw [one_mul]; exact le_rfl)
    have delta := shift_at_point (y:=y) op inside cvx center width inK smooth jet
    have variation := contracted_variation op sub embed bound delta
    have add := ForcingJet.add op sub ((ForcingJet.const (U:=Ω) (Z:={x}) (ell:=d) (N:=N) embed).increase bound) variation
    have sections : ForcingJet N d Ω {x} (fun z ↦ (P z).comp embed) ((1+A)*(1+‖y‖)) := by
      refine (ForcingJet.congr (g:=fun z ↦ (P z).comp embed) op sub add ?_).increase ?_
      · intro z _
        apply ContinuousLinearMap.ext; intro s
        change P z s = s.val+(P z s-P c s)
        rw [plane]; abel
      · have low := mul_le_of_le_one_right (show 0 ≤ A*(1+‖y‖) by positivity) small
        nlinarith only [low,norm_nonneg y]
    have both := contracted_half (W:=↥R) (S:=S) op sub fr sections
    have aff := affine_material_source_jet op (f:=H) l (both.smooth.of_le (by simp)) c (d:ℝ) y (inside inK)
    rw [eq,aff]
    erw [homogeneous_jet_norm (V:=↥R →L[ℝ] ℝ) H l (c + (d:ℝ) • y) _ (pow_pos hd l)]
    have point := both.budget.2.2 l hl x (mem_singleton x)
    apply (mul_le_mul_of_nonneg_left point (pow_nonneg (norm_nonneg y) i)).trans
    have s₁ : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have sm : ‖y‖^i ≤ (1+‖y‖)^k :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
        (pow_le_pow_right₀ s₁ hi)
    have hi₁ : ‖y‖^i*(1+‖y‖)*feePoint^2 ≤ Cstar := by
      rw [pow_succ] at cap
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right sm (zero_le_one.trans s₁)) (sq_nonneg feePoint)).trans cap
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h₁ := mul_le_mul_of_nonneg_left hi₁
      (show 0 ≤ (2:ℝ)^N * B * (1+A) /2 by positivity)
    convert h₁ using 1 <;> ring
  · have germ : g =ᶠ[𝓝 y] (0 : X → StrongDual ℝ R) := by
      have cont : Continuous (fun u : X ↦ c+(d:ℝ) • u) := by fun_prop
      have v : ∀ᶠ z in 𝓝 y, c+(d:ℝ) • z ∉ tsupport mask :=
        (cont.continuousAt (x:=y)).eventually ((isClosed_tsupport mask).isOpen_compl.eventually_mem hit)
      filter_upwards [v] with z hz
      have vanish : mask (c+(d:ℝ) • z) = 0 := by
        by_contra h
        exact hz (subset_tsupport mask h)
      apply ContinuousLinearMap.ext; intro s
      rw [read]
      simp [off _ vanish]
    rw [(germ.iteratedFDeriv ℝ l).eq_of_nhds]
    have zero := (show ForcingJet N UnitWidth Ω {y} (0 : X → StrongDual ℝ R) 0 from ForcingJet.zero).budget.2.2
      l hl y (mem_singleton y)
    change (1:ℝ)^l*‖iteratedFDeriv ℝ l (0 : X → StrongDual ℝ R) y‖ ≤ 0 at zero
    rw [one_pow,one_mul] at zero
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) zero).trans (by positivity)
#print axioms kernel_rectangle

/-- The prescribed ordinary pair and both real full-kernel sources of the
very same folded doubled word share a single front-loaded rectangle.
Constants are fixed before choosing a slot, trial width or test stress. -/
theorem primary_schwartz_rectangles {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {M₀ L₀' F : Type*} {q : ℕ} [TopologicalSpace M₀] [ChartedSpace X M₀]
        [IsManifold IM ∞ M₀] [NormedAddCommGroup F] [NormedSpace ℝ F]
        (site : MixedPhysicalSite Key L₀' n M₀) (U : MixedPhysicalWeight Key n M₀)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L₀' S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N p : ℕ) (d w : Pos) (Ω Q buffer : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : buffer ⊆ Ω) (cvx : Convex ℝ buffer)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ A Cstar : ℝ) (hC : 0 ≤ Cstar)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (start : center ∈ buffer) (width : (d:ℝ) ≤ w) (upper : (w:ℝ) ≤ 1),
    ∀ (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω (tsupport mask) mask μ)
    (body : tsupport mask ⊆ buffer)
    (envelopes : ∀ y : X, center+(d:ℝ) • y ∈ tsupport mask → ∃ feePoint : ℝ,
      (1+‖y‖)^(p+1)*feePoint^2 ≤ Cstar ∧
      ForcingJet (N+1) UnitWidth Q {y} (fun z ↦ GaussianPrimary.envelope z • a z) feePoint ∧
      ForcingJet (N+1) UnitWidth Q {y} (fun z ↦ GaussianPrimary.envelope z • b z) feePoint),
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let fee := (2:ℝ)^N * |ρ|
    let cap := (2:ℝ)^N*μ*((2:ℝ)^N*fee*fee)/2
    let P : X → S →L[ℝ] S := fun z ↦ metricKernelProjection (met z) (row z)
    e ∈ maximalAtlas IM ∞ M₀ → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M₀)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M₀)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    ContMDiff IM IY ∞ (U.weight.imagField slot) →
    let raw := |ρ| * (1+(2:ℝ)^N*‖ξ‖)
    let L₀ := (2:ℝ)^N*μ*(registeredDualPrice j*((2:ℝ)^N*raw*raw))
    ContDiffOn ℝ ∞ P Ω → ForcingJet N w Ω buffer (fderiv ℝ P) A →
    let R := (row center).ker
    let Full := fun (H : X → StrongDual ℝ S) ↦
      ∀ r : X → StrongDual ℝ R, (∀ y : X, ∀ s : R, let x := center+(d:ℝ) • y
        r y s = H x (P x s)/2) →
      ∀ i ≤ p, ∀ l ≤ N, ∀ y : X,
        ‖y‖^i * ‖iteratedFDeriv ℝ l r y‖ ≤ (2:ℝ)^N*L₀*(1+A)*Cstar/2
    Full W.forcing.1 ∧ Full W.forcing.2 ∧
      ∀ s ∈ R, (∀ β, mixedStressCovector j ξ β s = 0) →
      ∀ g : X → ℂ, (∀ y : X, let x := center+(d:ℝ) • y
        g y = ((W.forcing.1 x (P x s):ℂ)+Complex.I*(W.forcing.2 x (P x s):ℂ))/2) →
      ∀ i ≤ p, ∀ l ≤ N, ∀ y : X,
      ‖y‖^i * ‖iteratedFDeriv ℝ l g y‖ ≤
        ((2:ℝ)^N*L₀*‖s‖*A*Cstar)*(d:ℝ)+(2*(K*‖s‖*cap)*Cstar)*(d:ℝ)^2 := by
  obtain ⟨K,hK,paid⟩ := all_missing_price j
  refine ⟨K,hK,?_⟩
  intro M₀ L₀' F q _ _ _ _ _ site U named slot «D» dbl N p d w Ω Q buffer op openQ inside cvx center ξ a b ρ A Cstar hC
    met row start width upper maps mask μ mprice body envelopes o e k W fee cap P he target wave
    letter realPos imagPos hI raw L₀ smooth jet R Full
  have plane (s : R) : P center s = s.val := metricKernelProjection_of_mem _ _ _ s.property
  have cut := mprice.budget.2.1
  have dual := registeredDualPrice_nonneg j
  have nn : 0 ≤ L₀ := by unfold L₀ raw; positivity
  have off (x) (hx : mask x = 0) : W.forcing.1 x = 0 ∧ W.forcing.2 x = 0 := by
    simp [W,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,hx]
  have pay (y : X) (hit : center+(d:ℝ) • y ∈ tsupport mask) :
      let x := center+(d:ℝ) • y
      ∃ feePoint : ℝ, (1+‖y‖)^(p+1)*feePoint^2 ≤ Cstar ∧
        ForcingJet N d Ω {x} W.forcing.1 (L₀*feePoint^2) ∧
        ForcingJet N d Ω {x} W.forcing.2 (L₀*feePoint^2) ∧
        ∀ s ∈ R, (∀ β, mixedStressCovector j ξ β s = 0) →
          ForcingJet N d Ω {x} (fun z ↦ W.forcing.1 z s/2) (K*‖s‖*cap*feePoint^2*(d:ℝ)^2) ∧
          ForcingJet N d Ω {x} (fun z ↦ W.forcing.2 z s/2) (K*‖s‖*cap*feePoint^2*(d:ℝ)^2) := by
    intro x
    obtain ⟨feePoint,good,re,im⟩ := envelopes y hit
    have inΩ : {x} ⊆ Ω := singleton_subset_iff.mpr (inside (body hit))
    have maskjet : ForcingJet N d Ω {x} mask μ :=
      ⟨mprice.smooth,mprice.budget.1,cut,fun i hi z hz ↦
        mprice.budget.2.2 i hi z ((singleton_subset_iff.mpr hit) hz)⟩
    have image : GaussianPrimary.offset center d '' ({x} : Set X) = {y} := by
      rw [image_singleton]
      exact congrArg (fun z : X ↦ ({z} : Set X)) (GaussianPrimary.offset_centered d.property.ne' center y)
    rw [←image] at re im
    have full := sampled_ambient j site U named slot «D» dbl N d Ω Q {x} op openQ inΩ center ξ a b ρ feePoint
      maps re im mask maskjet (width.trans upper) hI ((body.trans inside).trans target) he target
      wave letter realPos imagPos
    let big := |ρ| * feePoint*(1+(2:ℝ)^N*‖ξ‖)
    have price : (2:ℝ)^N*μ*(registeredDualPrice j*((2:ℝ)^N*big*big)) = L₀*feePoint^2 := by
      unfold L₀ raw big; ring
    refine ⟨feePoint,good,⟨full.2.1,full.2.1.of_le (by simp),by positivity,?_⟩,
      ⟨full.2.2.1,full.2.2.1.of_le (by simp),by positivity,?_⟩,?_⟩
    · intro i hi z hz
      exact (full.2.2.2.2 i hi z hz).1.trans_eq price
    · intro i hi z hz
      exact (full.2.2.2.2 i hi z hz).2.trans_eq price
    intro s live miss
    have nil : s ∈ (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip.ker := by
      change (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip s = 0
      exact ContinuousLinearMap.ext (fun β ↦ miss β)
    let f := (2:ℝ)^N*((d:ℝ)*(|ρ| *feePoint))
    let amp := (2:ℝ)^N*μ*((2:ℝ)^N*f*f)/2
    have posAmp : 0 ≤ amp := by
      dsimp [amp]
      rw [mul_assoc ((2:ℝ)^N) f f,←pow_two]
      positivity
    have two (u v : X) (hu : ξ u = 0) (hv : ξ v = 0) :=
      primary_transverse_price j site U named slot «D» dbl N d Ω Q {x} op openQ inΩ
        center ξ a b ρ feePoint maps re im mask maskjet
        (fun _ ↦ u) (fun _ ↦ v) (fun _ _ ↦ hu) (fun _ _ ↦ hv)
        (ForcingJet.const u) (ForcingJet.const v) he target wave letter realPos imagPos
    have point (u v : X) :
        amp*‖u‖*‖v‖ = (2:ℝ)^N*μ*((2:ℝ)^N*(f*‖u‖)*(f*‖v‖))/2 := by
      dsimp [amp]; ring
    have payHalf (H : X → StrongDual ℝ S)
        (pairs : ∀ u v : X, ξ u = 0 → ξ v = 0 →
          ForcingJet N d Ω {x} (fun z ↦ H z (j.symm (symmetricSquareProduct X u v))/2)
            ((2:ℝ)^N*μ*((2:ℝ)^N*(f*‖u‖)*(f*‖v‖))/2)) :
        ForcingJet N d Ω {x} (fun z ↦ H z s/2) (K*‖s‖*amp) := by
      let half := fun z ↦ (1/2:ℝ) • H z
      have read (z a') : half z a' = H z a'/2 := by
        simp only [half,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
      refine ForcingJet.congr op inΩ (paid op inΩ posAmp ξ half ?_ s nil) (fun z _ ↦ (read z s).symm)
      intro u v hu hv
      rw [point]
      simp only [read]
      exact pairs u v hu hv
    have bill : K*‖s‖*((2:ℝ)^N*μ*((2:ℝ)^N*f*f)/2) = K*‖s‖*cap*feePoint^2*(d:ℝ)^2 := by
      unfold cap fee f; ring
    exact ⟨(payHalf W.forcing.1 (fun u v hu hv ↦ (two u v hu hv).1)).increase bill.le,
      (payHalf W.forcing.2 (fun u v hu hv ↦ (two u v hu hv).2)).increase bill.le⟩
  constructor
  · intro r read
    refine kernel_rectangle (T:=W.forcing.1) op inside cvx start width (width.trans upper) smooth jet R
      plane body (fun z hz ↦ (off z hz).1) nn hC ?_ r read
    intro y x hit
    obtain ⟨feePoint,good,fr,_⟩ := pay y hit
    exact ⟨feePoint,good,fr⟩
  constructor
  · intro r read
    refine kernel_rectangle (T:=W.forcing.2) op inside cvx start width (width.trans upper) smooth jet R
      plane body (fun z hz ↦ (off z hz).2) nn hC ?_ r read
    intro y x hit
    obtain ⟨feePoint,good,_,fi,_⟩ := pay y hit
    exact ⟨feePoint,good,fi⟩
  intro s live miss g read
  have price : 0 ≤ K*‖s‖*cap := by unfold cap fee; positivity
  refine projected_rectangle (T:=W.forcing) op inside cvx start width smooth jet s
    (plane ⟨s,live⟩) body off nn price hC ?_ g read
  intro y x hit
  obtain ⟨feePoint,good,fr,fi,low⟩ := pay y hit
  exact ⟨feePoint,good,fr,fi,low s live miss⟩
#print axioms primary_schwartz_rectangles

/-- Same two physical sources after the ordinary row coefficient
has been extracted, now with the full quadratic gain in each weighted
Schwartz rectangle. The shear depends only on the frequency. -/
theorem ordinary_axis_remainder {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K K₁ : ℝ, 0 ≤ K ∧ 0 ≤ K₁ ∧ ∀ (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N p : ℕ) (d w : Pos) (Ω Q buffer : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : buffer ⊆ Ω) (cvx : Convex ℝ buffer)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ A Cstar : ℝ) (hC : 0 ≤ Cstar)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (start : center ∈ buffer) (width : (d:ℝ) ≤ w) (upper : (w:ℝ) ≤ 1),
    ∀ (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω (tsupport mask) mask μ)
    (body : tsupport mask ⊆ buffer)
    (envelopes : ∀ y : X, center+(d:ℝ) • y ∈ tsupport mask → ∃ feePoint : ℝ,
      (1+‖y‖)^(p+2)*feePoint^2 ≤ Cstar ∧
      ForcingJet (N+1) UnitWidth Q {y} (fun z ↦ GaussianPrimary.envelope z • a z) feePoint ∧
      ForcingJet (N+1) UnitWidth Q {y} (fun z ↦ GaussianPrimary.envelope z • b z) feePoint),
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let fee := (2:ℝ)^N * |ρ|
    let cap := (2:ℝ)^N*μ*((2:ℝ)^N*fee*fee)/2
    let P : X → S →L[ℝ] S := fun z ↦ metricKernelProjection (met z) (row z)
    e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    ContMDiff IM IY ∞ (U.weight.imagField slot) →
    let raw := |ρ| * (1+(2:ℝ)^N*‖ξ‖)
    let L₀ := (2:ℝ)^N*μ*(registeredDualPrice j*((2:ℝ)^N*raw*raw))
    ContDiffOn ℝ ∞ P Ω → ForcingJet (N+1) w Ω buffer (fderiv ℝ P) A →
    ContDiffOn ℝ 1 (fun z ↦ (met z).toContinuousLinearMap) Ω → ContDiffOn ℝ 1 row Ω →
    (∀ z ∈ Ω, ∀ v, v ≠ 0 → 0 < met z v v) → (∀ z ∈ Ω, Surjective (row z)) →
    let t := (contractive_shear ξ).choose
    let rate := (2:ℝ)^N*μ*((2:ℝ)^N*fee*raw)/2
    let unit := K*cap+(2:ℝ)^N*L₀*A/2+(2:ℝ)^N*driftPrice n*A*(K₁*rate)
    ∀ s ∈ (row center).ker, (∀ β, mixedStressCovector j ξ β s = 0) →
    let paid := fun (H : X → StrongDual ℝ S) (v : X) ↦
      let z := center+(d:ℝ) • v
      H z (P z s)/2 + H z (j.symm (symmetricSquareProduct X t t))/2 *
        metricRowCoefficient (met center) (row center) (mixedStressCovector j ξ ξ)
          (fderiv ℝ row center (z-center) s)
    ∀ i ≤ p, ∀ l ≤ N, ∀ y : X,
      let price := unit*‖s‖*Cstar*((d:ℝ)^2/(w:ℝ))
      ‖y‖^i*‖iteratedFDeriv ℝ l (paid W.forcing.1) y‖ ≤ price ∧
      ‖y‖^i*‖iteratedFDeriv ℝ l (paid W.forcing.2) y‖ ≤ price := by
  obtain ⟨K,K₁,hK,hK₁,paid⟩ := primary_axial_contact (M:=M) (L:=L) (F:=F) (q:=q) j
  refine ⟨K,K₁,hK,hK₁,?_⟩
  intro site U named slot «D» dbl N p d w Ω Q buffer op openQ inside cvx center ξ a b ρ A Cstar hC
    met row start width upper maps mask μ mprice body envelopes o e k W fee cap P he target wave
    letter realPos imagPos hI raw L₀ smooth jet hM hB pos onto t rate unit s live miss charge
    i hi l hl y price
  let x := center+(d:ℝ) • y
  let R := fun (H : X → StrongDual ℝ S) z ↦
    H z (P z s)/2 - alignedRead j ξ t ((1/2:ℝ) • H z) (fderiv ℝ P center (z-center) s)
  have eq (H : X → StrongDual ℝ S) : charge H = fun z ↦ R H (center+(d:ℝ) • z) := by
    funext z
    dsimp only [charge,R]
    rw [axial_physical_drift op j ξ t _ met row hM hB pos onto (inside start) _ s live]
    ring
  have hunit : 0 ≤ unit := by
    have hA := jet.budget.2.1
    have hμ := mprice.budget.2.1
    have hp := driftPrice_nonneg n
    have dual := registeredDualPrice_nonneg j
    dsimp only [unit,cap,rate,fee,L₀,raw]
    positivity
  by_cases hit : x ∈ tsupport mask
  · obtain ⟨feePoint,good,re,im⟩ := envelopes y hit
    have maskjet : ForcingJet N d Ω {x} mask μ :=
      ⟨mprice.smooth,mprice.budget.1,mprice.budget.2.1,fun k₀ hk z hz ↦
        mprice.budget.2.2 k₀ hk z ((singleton_subset_iff.mpr hit) hz)⟩
    have image : GaussianPrimary.offset center d '' ({x} : Set X) = {y} := by
      rw [image_singleton]
      exact congrArg (fun z : X ↦ ({z} : Set X)) (GaussianPrimary.offset_centered d.property.ne' center y)
    rw [←image] at re im
    have both := paid site U named slot «D» dbl N d w Ω Q buffer op openQ inside cvx center y ξ a b ρ
      feePoint A met row start width upper (body hit) maps re im mask maskjet he target wave letter realPos
      imagPos hI ((body.trans inside).trans target) smooth jet s live miss
    have factor : (1+‖y‖)^p*((1+‖y‖)^2*feePoint^2) ≤ Cstar := by
      rw [←mul_assoc,←pow_add]; exact good
    have lower : ‖y‖^i ≤ (1+‖y‖)^p :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hi)
    have small := (mul_le_mul_of_nonneg_right lower
      (show 0 ≤ (1+‖y‖)^2*feePoint^2 by positivity)).trans factor
    have main := mul_le_mul_of_nonneg_left small
      (show 0 ≤ unit*‖s‖*((d:ℝ)^2/(w:ℝ)) from
        mul_nonneg (mul_nonneg hunit (norm_nonneg _)) (div_nonneg (sq_nonneg _) w.property.le))
    have read (H : X → StrongDual ℝ S) {b₁ : ℝ} (Hj : ForcingJet N d Ω {x} (R H) b₁)
        (id₁ : b₁ = unit*feePoint^2*‖s‖*(1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))) :
        ‖y‖^i * ‖iteratedFDeriv ℝ l (charge H) y‖ ≤ price := by
      rw [eq,affine_material_source_jet op l (Hj.smooth.of_le (by simp))
        center (d:ℝ) y (inside (body hit)),norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _)]
      apply (mul_le_mul_of_nonneg_left (Hj.budget.2.2 l hl x (mem_singleton x)) (pow_nonneg (norm_nonneg y) i)).trans
      rw [id₁]
      unfold price
      convert main using 1 <;> ring
    refine ⟨read W.forcing.1 both.1 ?_,read W.forcing.2 both.2 ?_⟩ <;>
      dsimp only [unit,cap,rate,fee,L₀,raw] <;> ring
  · have gone : ∀ᶠ z in 𝓝 y, mask (center+(d:ℝ) • z) = 0 := by
      have cont : Continuous (fun u : X ↦ center+(d:ℝ) • u) :=
        by fun_prop
      have v : ∀ᶠ z in 𝓝 y, center+(d:ℝ) • z ∉ tsupport mask :=
        (cont.continuousAt (x:=y)).eventually ((isClosed_tsupport mask).isOpen_compl.eventually_mem hit)
      filter_upwards [v] with z hz
      by_contra h
      exact hz (subset_tsupport mask h)
    have small (f : X → ℝ) (h : f =ᶠ[𝓝 y] (0 : X → ℝ)) :
        ‖y‖^i*‖iteratedFDeriv ℝ l f y‖ ≤ price := by
      have zero := (show ForcingJet N UnitWidth Ω {y} (0 : X → ℝ) 0 from ForcingJet.zero).budget.2.2
        l hl y (mem_singleton y)
      change (1:ℝ)^l*‖iteratedFDeriv ℝ l (0 : X → ℝ) y‖ ≤ 0 at zero
      rw [one_pow,one_mul] at zero
      rw [(h.iteratedFDeriv ℝ l).eq_of_nhds]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) zero).trans
        (mul_nonneg (mul_nonneg (mul_nonneg hunit (norm_nonneg _)) hC) (div_nonneg (sq_nonneg _) w.property.le))
    constructor <;> apply small <;> filter_upwards [gone] with z hz <;>
      simp [charge,W,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,hz]
#print axioms ordinary_axis_remainder
end CriticalEmbedding.Convergence.FreshRegister
end
