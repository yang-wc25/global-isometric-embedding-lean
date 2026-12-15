import CriticalEmbedding.Convergence.PhysicalProjectionTaylor
import CriticalEmbedding.Convergence.PhysicalMissingStress

/-! The actual projected secondary row, after removing its entire
linear moving-kernel piece.  The weight is pointwise, not truncated to
any prespecified normal-coordinate radius. -/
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
set_option backward.isDefEq.respectTransparency false


open scoped TensorProduct
open CriticalEmbedding.Phase1


local notation "UnitWidth" => (⟨1,one_pos⟩ : Pos)


set_option synthInstance.maxSize 1200
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev chargedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] chargedDualSeminorm

private abbrev chargedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev chargedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] chargedFormNorm chargedFormSeminorm

private abbrev chargedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] chargedFormSpace

private abbrev chargedReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] chargedReaderNorm


/-- Use the exact dual-operator norm, not a new pointwise price. -/
def registeredDualPrice {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) : ℝ := ‖integerFeedbackStressRead j‖

theorem registeredDualPrice_nonneg {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) : 0 ≤ registeredDualPrice j :=
  norm_nonneg (integerFeedbackStressRead j)

section Ambient

local notation "Op" => (X →L[ℝ] Y)

private theorem slot_price {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {d : Pos} {Ω Z : Set X} {A : X → X →L[ℝ] V} {C : ℝ}
    (op : IsOpen Ω) (inside : Z ⊆ Ω) (jA : ForcingJet N d Ω Z A C) (u : X) :
    ForcingJet N d Ω Z (fun z ↦ A z u) (C*‖u‖) := by
  let ev : (X →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V u
  have bound : ‖ev‖ ≤ ‖u‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun T ↦ (T.le_opNorm u).trans_eq (mul_comm _ _))
  exact (ForcingJet.linear op inside ev jA).increase
    ((mul_le_mul_of_nonneg_right bound jA.budget.2.1).trans_eq (mul_comm _ _))

/-- Recover the full norm by testing both variables.  In particular no
equivalence constant between component norms and operator norms is used. -/
private theorem gram_tensor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : ℕ} {d : Pos} {Ω Z : Set X} {A B : X → X →L[ℝ] V}
    {a b : ℝ} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (left : ForcingJet N d Ω Z A a) (right : ForcingJet N d Ω Z B b) :
    ForcingJet N d Ω Z (fun z ↦ (innerSL ℝ (E:=V)).bilinearComp (A z) (B z))
      ((2:ℝ)^N*b*a) := by
  let T := fun z ↦ (innerSL ℝ (E:=V)).bilinearComp (A z) (B z)
  let g : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have short : ‖g‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u ↦ norm_inner_le_norm v u)
  have coeff (u v : X) : ForcingJet N d Ω Z (fun z ↦ T z u v)
      ((2:ℝ)^N*(a*‖u‖)*(b*‖v‖)) :=
    ForcingJet.bilinear op inside g short (slot_price op inside left u) (slot_price op inside right v)
  have smooth : ContDiffOn ℝ ∞ T Ω := contDiffOn_clm_apply.mpr fun u ↦
    contDiffOn_clm_apply.mpr fun v ↦ (coeff u v).smooth
  have pos : 0 ≤ (2:ℝ)^N*b*a := mul_nonneg (mul_nonneg (by positivity) right.budget.2.1) left.budget.2.1
  refine ⟨smooth,smooth.of_le (by simp),pos,?_⟩
  intro k hk z hz
  have reg : ContDiffAt ℝ k T z := (smooth.contDiffAt (op.mem_nhds (inside hz))).of_le (by simp)
  apply weighted_bilinear_jet_norm_le reg d.property pos
  intro u v
  exact ((coeff u v).budget.2.2 k hk z hz).trans_eq (by ring)

theorem gram_price {N : ℕ} {d : Pos} {Ω Z : Set X} {A B : X → Op}
    {feePoint B₀ : ℝ} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (left : ForcingJet N d Ω Z A feePoint) (right : ForcingJet N d Ω Z B B₀) :
    ForcingJet N d Ω Z (fun z ↦ (innerSL ℝ (E:=Y)).bilinearComp (A z) (B z))
      ((2:ℝ)^N*B₀*feePoint) := by
  exact gram_tensor op inside left right

variable {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pay the actual two stress-valued source quadratures, not tests on
a finite collection of tangential directions. -/
theorem doubled_dual_price (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (site : Site) (U : Weight) (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (slot : Fin U.weight.count) («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N : ℕ) (d : Pos) {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (mask : X → ℝ) {μ : ℝ} (cost : ForcingJet N d Ω Z mask μ)
    (body : tsupport mask ⊆ (site.chart «D».source).target) {feePoint : ℝ} :
    let o := «D».source
    let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
    let A := fun z ↦ fullIntegerVelocityOperators tab (site.chart o) z (some slot)
    let W := «D».withFoldedSource j site U U U 0 mask
    let price := (2:ℝ)^N*μ*(registeredDualPrice j*((2:ℝ)^N*feePoint*feePoint))
    ForcingJet N d Ω Z (fun z ↦ (A z).1) feePoint →
    ForcingJet N d Ω Z (fun z ↦ (A z).2) feePoint →
    ForcingJet N d Ω Z W.forcing.1 price ∧ ForcingJet N d Ω Z W.forcing.2 price := by
  intro o tab A W price re im
  let L₀ := integerFeedbackStressRead j
  let p := (2:ℝ)^N*feePoint*feePoint
  let g := fun (a b : X →L[ℝ] Y) ↦ (innerSL ℝ (E:=Y)).bilinearComp a b
  let G := fun z ↦ g (A z).1 (A z).1 - g (A z).2 (A z).2
  let H := fun z ↦ g (A z).2 (A z).1 + g (A z).1 (A z).2
  have ζ : |(1/2:ℝ)| *(p+p) = p := by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring
  have r := ForcingJet.neg op inside (ForcingJet.scale op inside (1/2:ℝ)
    (ForcingJet.sub op inside (gram_price op inside re re) (gram_price op inside im im)))
  have i := ForcingJet.scale op inside (1/2:ℝ)
    (ForcingJet.add op inside (gram_price op inside im re) (gram_price op inside re im))
  have rp := ForcingJet.product op inside cost (ForcingJet.linear op inside L₀ (r.increase ζ.le))
  have ip := ForcingJet.product op inside cost (ForcingJet.linear op inside L₀ (i.increase ζ.le))
  have joint (z : X) (s : S) :
      (W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ) = (mask z:ℂ)*squareStress j (A z) s := by
    have h := congrArg (fun z : ℂ ↦ z*2) (primary_half_pulled j site U named slot «D» dbl mask body z s)
    simpa only [div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] using h
  constructor
  · refine ForcingJet.congr op inside rp ?_
    intro z _
    apply ContinuousLinearMap.ext; intro s
    change W.forcing.1 z s = (mask z • L₀ (-((1/2:ℝ) • G z))) s
    rw [map_neg,map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    have h := congrArg Complex.re (joint z s)
    change ((W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ)).re =
      ((mask z:ℂ)*(-((L₀ (G z) s:ℝ):ℂ)/2 + Complex.I*((L₀ (H z) s:ℝ):ℂ)/2)).re at h
    simp [Complex.mul_re,Complex.mul_im] at h
    linarith
  · refine ForcingJet.congr op inside ip ?_
    intro z _
    apply ContinuousLinearMap.ext; intro s
    change W.forcing.2 z s = (mask z • L₀ ((1/2:ℝ) • H z)) s
    rw [map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    have h := congrArg Complex.im (joint z s)
    change ((W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ)).im =
      ((mask z:ℂ)*(-((L₀ (G z) s:ℝ):ℂ)/2 + Complex.I*((L₀ (H z) s:ℝ):ℂ)/2)).im at h
    simp [Complex.mul_re,Complex.mul_im] at h
    linarith

#print axioms gram_price
#print axioms doubled_dual_price
end Ambient

/-- Pay the full unhalved folded source directly from the selected
Gaussian profiles. No charge for other rows is needed here. -/
theorem sampled_ambient {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N : ℕ) (d : Pos) (Ω Q Z : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : Z ⊆ Ω)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ feePoint : ℝ)
    (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (re : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) feePoint)
    (im : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) feePoint)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω Z mask μ)
    (small : (d:ℝ) ≤ 1) (smooth : ContMDiff IM IY ∞ (U.weight.imagField slot))
    (body : tsupport mask ⊆ (site.chart «D».source).target) :
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let fee := |ρ| * feePoint*(1+(2:ℝ)^N*‖ξ‖)
    let price := (2:ℝ)^N*μ*(registeredDualPrice j*((2:ℝ)^N*fee*fee))
    e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    0 ≤ price ∧ IntegerReturnInput Ω Z (tsupport mask) d N price W.forcing := by
  intro o e k W fee price he target wave letter realPos imagPos
  let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
  have same : tab.phase slot = materialIntegerPhase (Finsupp.single k 1) (site.phase o) (site.wavelength o) := by
    change materialIntegerPhase (U.label slot) _ _ = _
    rw [named]
  have v := sampled_gaussian_native_velocity slot k tab (site.phase o) (site.wavelength o)
    same e he smooth N d small wave Ω Q Z op openQ inside target center ξ a b ρ feePoint maps letter
    realPos imagPos re im
  have st := doubled_dual_price j site U named slot «D» dbl N d op inside mask mprice body v.1 v.2
  refine ⟨st.1.budget.2.1,st.1.smooth,st.2.smooth,?_,fun p hp z hz ↦
    ⟨st.1.budget.2.2 p hp z hz,st.2.budget.2.2 p hp z hz⟩⟩
  intro z _ off
  have eq : mask z = 0 := by
    by_contra h
    exact off (subset_tsupport mask h)
  simp [W,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,eq]

#print axioms sampled_ambient


private theorem shifted_summation {N : ℕ} {d : Pos} {Ω Z : Set X}
    {f g : X → ℝ} {a b : ℝ} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (plain : ForcingJet N d Ω Z f a)
    (extra : ForcingJet N d Ω Z (fun x ↦ g x - f x) b) :
    ForcingJet N d Ω Z g (a+b) := by
  refine ForcingJet.congr op inside (ForcingJet.add op inside plain extra) ?_
  intro x _
  change g x = f x + (g x - f x)
  ring



/-- The Riesz identification is the original spatially varying one. Its
first derivative is not paid separately on the kernel. -/
theorem residual_after_linear {S : Type*} {q N : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    {Ω K body : Set X} {d w : Pos} {A L a : ℝ} {c y : X}
    (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ w) (upper : (w:ℝ) ≤ 1)
    (s : S) (live : s ∈ (row c).ker) :
    let x := c+(d:ℝ) • y
    let P : X → S →L[ℝ] S := fun z ↦ metricKernelProjection (met z) (row z)
    let diff := fun (H : X → StrongDual ℝ S) (z : X) ↦
      H z (P z s)/2 - H z (fderiv ℝ P c (z-c) s)/2
    let price := (a+(2:ℝ)^N*L*A/2)*‖s‖*(1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))
    x ∈ K → IntegerReturnInput Ω {x} body d N L T → 0 ≤ L →
    ContDiffOn ℝ ∞ P Ω → ForcingJet (N+1) w Ω K (fderiv ℝ P) A →
    ForcingJet N d Ω {x} (fun z ↦ T.1 z s/2) (a*‖s‖*(d:ℝ)^2) →
    ForcingJet N d Ω {x} (fun z ↦ T.2 z s/2) (a*‖s‖*(d:ℝ)^2) →
    ForcingJet N d Ω {x} (diff T.1) price ∧ ForcingJet N d Ω {x} (diff T.2) price := by
  intro x P diff price hx ambient hl smooth jet re im
  have point : {x} ⊆ K := singleton_subset_iff.mpr hx
  have sub := point.trans inside
  have radius : ∀ z ∈ ({x} : Set X), ‖z-c‖ ≤ (1+‖y‖)*(d:ℝ) := by
    intro z hz
    rw [mem_singleton_iff] at hz
    subst z
    rw [show x - c = (d:ℝ) • y from add_sub_cancel_left _ _,norm_smul,Real.norm_eq_abs,
      abs_of_pos d.property,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) d.property.le
  have unit : 1 ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have delta := first_contact op inside cvx point center width radius smooth jet
  rw [max_eq_right unit] at delta
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S s
  have evNorm : ‖ev‖ ≤ ‖s‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun T ↦ (T.le_opNorm s).trans_eq (mul_comm _ _))
  have shift := (ForcingJet.linear op sub ev delta).increase
    (mul_le_mul_of_nonneg_right evNorm delta.budget.2.1)
  have plane : P c s = s := metricKernelProjection_of_mem (met c) (row c) s live
  let read := ContinuousLinearMap.id ℝ (StrongDual ℝ S)
  let b := (2:ℝ)^N*L*(‖s‖*((1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))*A))/2
  have small : a*‖s‖*(d:ℝ)^2+b ≤ price := by
    have nonneg : 0 ≤ a*‖s‖ := nonneg_of_mul_nonneg_left re.budget.2.1 (sq_pos_of_pos d.property)
    have term : (d:ℝ)^2 ≤ (1+‖y‖)^2*((d:ℝ)^2/(w:ℝ)) := calc
      _ ≤ (d:ℝ)^2/(w:ℝ) := (le_div_iff₀ w.property).mpr (mul_le_of_le_one_right (sq_nonneg _) upper)
      _ ≤ _ := le_mul_of_one_le_left (div_nonneg (sq_nonneg _) w.property.le) (one_le_pow₀ unit)
    exact (add_le_add (mul_le_mul_of_nonneg_left term nonneg) (le_refl b)).trans_eq (by unfold price b; ring)
  have cost (G : X → StrongDual ℝ S)
      (p : ForcingJet N d Ω {x} (fun z ↦ G z s/2) (a*‖s‖*(d:ℝ)^2))
      (gm : ContDiffOn ℝ ∞ G Ω)
      (bp : ∀ i ≤ N, ∀ z ∈ ({x} : Set X), (d:ℝ)^i*‖iteratedFDeriv ℝ i G z‖ ≤ L) :
      ForcingJet N d Ω {x} (diff G) price := by
    have full : ForcingJet N d Ω {x} G L := ⟨gm,gm.of_le (by simp),hl,bp⟩
    have paid := ForcingJet.bilinear op sub read ContinuousLinearMap.norm_id_le full shift
    refine (shifted_summation (g:=diff G) (b:=b) op sub p ?_).increase small
    refine (ForcingJet.congr (g:=fun z ↦ diff G z - G z s/2) op sub
      (ForcingJet.scale op sub (1/2:ℝ) paid) ?_).increase ?_
    · intro z _
      change G z (P z s)/2 - G z (fderiv ℝ P c (z-c) s)/2 - G z s/2 =
        (1/2:ℝ)*G z (P z s - P c s - fderiv ℝ P c (z-c) s)
      rw [plane,map_sub (G z),map_sub (G z)]
      ring
    · apply le_of_eq
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      unfold b; ring
  exact ⟨cost T.1 re ambient.1 (fun p hp z hz ↦ (ambient.2.2.2 p hp z hz).1),
    cost T.2 im ambient.2.1 (fun p hp z hz ↦ (ambient.2.2.2 p hp z hz).2)⟩
#print axioms residual_after_linear

/-- For the true sampled doubled word, a transverse stress in the
central kernel only sees the linear variation of the moving kernel at
leading order. The remaining price has an explicit global quadratic
weight in the normalized variable, including both real quadratures. -/
theorem primary_after_linear {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N : ℕ) (d w : Pos) (Ω Q buffer : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : buffer ⊆ Ω) (cvx : Convex ℝ buffer)
    (center y : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ feePoint A : ℝ)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (start : center ∈ buffer) (width : (d:ℝ) ≤ w) (upper : (w:ℝ) ≤ 1),
    let x := center+(d:ℝ) • y
    let Z : Set X := {x}
    ∀ (hit : x ∈ buffer)
    (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (re : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) feePoint)
    (im : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) feePoint)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω Z mask μ),
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let fee := (2:ℝ)^N*(|ρ| *feePoint)
    let cap := (2:ℝ)^N*μ*((2:ℝ)^N*fee*fee)/2
    let P : X → S →L[ℝ] S := fun z ↦ metricKernelProjection (met z) (row z)
    e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    ContMDiff IM IY ∞ (U.weight.imagField slot) → tsupport mask ⊆ e.target →
    let raw := |ρ| * feePoint*(1+(2:ℝ)^N*‖ξ‖)
    let L₀ := (2:ℝ)^N*μ*(registeredDualPrice j*((2:ℝ)^N*raw*raw))
    ContDiffOn ℝ ∞ P Ω → ForcingJet (N+1) w Ω buffer (fderiv ℝ P) A →
    ∀ s ∈ (row center).ker, (∀ β, mixedStressCovector j ξ β s = 0) →
    let diff := fun (H : X → StrongDual ℝ S) (z : X) ↦
      H z (P z s)/2 - H z (fderiv ℝ P center (z-center) s)/2
    let price := (K*cap+(2:ℝ)^N*L₀*A/2)*‖s‖*(1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))
    ForcingJet N d Ω Z (diff W.forcing.1) price ∧ ForcingJet N d Ω Z (diff W.forcing.2) price := by
  obtain ⟨K,hK,paid⟩ := primary_all_missing (M:=M) (L:=L) (F:=F) (q:=q) j
  refine ⟨K,hK,?_⟩
  intro site U named slot «D» dbl N d w Ω Q buffer op openQ inside cvx center y ξ a b ρ feePoint A
    met row start width upper x Z hit maps re im mask μ mprice o e k W fee cap P he target wave
    letter realPos imagPos hI cover raw L₀ smooth jet s live miss diff price
  have sub : Z ⊆ Ω := singleton_subset_iff.mpr (inside hit)
  have full := sampled_ambient j site U named slot «D» dbl N d Ω Q Z op openQ sub center ξ a b ρ feePoint
    maps re im mask mprice (width.trans upper) hI cover he target wave letter realPos imagPos
  have nil : s ∈ (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip.ker := by
    change (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip s = 0
    exact ContinuousLinearMap.ext (fun β ↦ miss β)
  have half := paid site U named slot «D» dbl N d Ω Q Z op openQ sub center ξ a b ρ feePoint maps
    re im mask mprice he target wave letter realPos imagPos s nil
  have bill :
      K*‖s‖*((2:ℝ)^N*μ*((2:ℝ)^N*((2:ℝ)^N*((d:ℝ)*(|ρ| *feePoint)))*((2:ℝ)^N*((d:ℝ)*(|ρ| *feePoint))))/2) =
      K*cap*‖s‖*(d:ℝ)^2 := by
    unfold cap fee; ring
  refine residual_after_linear (a:=K*cap) (y:=y) met row W.forcing op inside cvx start width
    upper s live hit full.2 full.1 smooth jet ?_ ?_
  · exact half.1.increase bill.le
  · exact half.2.increase bill.le

#print axioms primary_after_linear
end CriticalEmbedding.Convergence.FreshRegister
end
