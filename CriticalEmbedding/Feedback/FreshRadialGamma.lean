import CriticalEmbedding.Feedback.FreshRadialLiveInput

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ


variable {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "DF" => (X →L[ℝ] Y)
local notation "DDF" => (X →L[ℝ] DF)
local notation "Pair" => (DF × DDF)
local notation "en" => EuclideanSpace.basisFun (Fin n) ℝ

/-- The ordinary coframe connection, in a scale-invariant first
derivative chart. The second entry carries exactly one length factor. -/
def freshRadial_gamma (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin n) (p : Pair) : StrongDual ℝ S :=
  let A := p.1
  let R := (A.adjoint.comp A).inverse.comp A.adjoint
  let L := (InnerProductSpace.toDual ℝ X (en i)).comp R
  let B := (ContinuousLinearMap.compL ℝ X Y ℝ L).comp p.2
  (-(integerFeedbackStressRead j B))

theorem freshRadial_gram_homogeneous (L : DF)
    (imm : Function.Injective L) (u b : ℝ) (nu : u ≠ 0) (h : Y) :
    let R := u • L
    (R.adjoint.comp R).inverse (R.adjoint ((u*b) • h)) =
      b • (L.adjoint.comp L).inverse (L.adjoint h) := by
  intro R
  have inj : Function.Injective R := by
    intro x y eq
    apply imm
    change u • L x = u • L y at eq
    simpa only [inv_smul_smul₀ nu] using congrArg (fun t : Y => u⁻¹ • t) eq
  let V := (L.adjoint.comp L).inverse (L.adjoint h)
  let V' := (R.adjoint.comp R).inverse (R.adjoint ((u*b) • h))
  have ih := (frame_gram_positive_invertible L imm).2.2
  have ih' := (frame_gram_positive_invertible R inj).2.2
  have same : (R.adjoint.comp R) (b • V) = R.adjoint ((u*b) • h) := by
    apply ext_inner_left ℝ
    intro w
    change inner ℝ w (R.adjoint (R (b • V))) = inner ℝ w (R.adjoint ((u*b) • h))
    rw [R.adjoint_inner_right,R.adjoint_inner_right]
    have original : inner ℝ (L w) (L V) = inner ℝ (L w) h := by
      rw [←L.adjoint_inner_right,←L.adjoint_inner_right]
      exact congrArg (fun x => inner ℝ w x) (ih.self_apply_inverse _)
    change inner ℝ (u • L w) (u • L (b • V)) = inner ℝ (u • L w) ((u*b) • h)
    rw [map_smul,smul_smul,real_inner_smul_left,real_inner_smul_left,
       real_inner_smul_right,real_inner_smul_right,original]
  change V' = b • V
  exact (congrArg (R.adjoint.comp R).inverse same.symm).trans (ih'.inverse_apply_self _)

theorem freshRadial_connection_identity (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin n)
    (G : X → Y) (z : X) (imm : Function.Injective (fderiv ℝ G z))
    (c b : ℝ) (live : c ≠ 0) :
    freshRadial_gamma j i (c • fderiv ℝ G z,(c*b) • fderiv ℝ (fderiv ℝ G) z) =
      b • homogeneousStress j G (fun _ => en i) z := by
  let A := fderiv ℝ G z
  let H := fderiv ℝ (fderiv ℝ G) z
  let R := c • A
  let L := (InnerProductSpace.toDual ℝ X (en i)).comp ((R.adjoint.comp R).inverse.comp R.adjoint)
  let B := (ContinuousLinearMap.compL ℝ X Y ℝ L).comp ((c*b) • H)
  let Q := packetLeviCivitaForm G (fun _ => en i) z
  have eq : B = (-(b/2)) • Q := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    change inner ℝ (en i) ((R.adjoint.comp R).inverse (R.adjoint ((c*b) • H x y))) =
      (-(b/2))*(inner ℝ (fderiv ℝ (fun _ : X => en i) z x) y +
        inner ℝ (fderiv ℝ (fun _ : X => en i) z y) x -
        2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint (H x y))) (en i))
    have scale := freshRadial_gram_homogeneous A imm c b live (H x y)
    dsimp only at scale
    rw [scale,real_inner_smul_right,real_inner_comm (en i)]
    simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,inner_zero_left]
    ring
  change -integerFeedbackStressRead j B = b • ((1/2:ℝ) • integerFeedbackStressRead j Q)
  rw [eq,map_smul,smul_smul]
  apply ContinuousLinearMap.ext
  intro w
  change -((-(b/2))*integerFeedbackStressRead j Q w) = b*(1/2)*integerFeedbackStressRead j Q w
  ring

private theorem freshRadial_post (U V : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ContDiff ℝ ∞ (ContinuousLinearMap.compL ℝ U V ℝ) :=
  ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=∞) (E:=V →L[ℝ] ℝ)
    (F:=(U →L[ℝ] V) →L[ℝ] (U →L[ℝ] ℝ)) (ContinuousLinearMap.compL ℝ U V ℝ)

/-- Smoothness is checked at every full-rank first derivative. No bound on
the unscaled second derivative is required. -/
theorem freshRadial_gamma_smooth (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin n)
    (p : Pair) (imm : Injective p.1) : ContDiffAt ℝ ∞ (freshRadial_gamma j i) p := by
  let adj : DF →ₗ[ℝ] (Y →L[ℝ] X) := {
    toFun := fun A => A.adjoint
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro y
      apply ext_inner_left ℝ
      intro x
      change inner ℝ x ((A+B).adjoint y) = inner ℝ x (A.adjoint y + B.adjoint y)
      rw [inner_add_right,(A+B).adjoint_inner_right,A.adjoint_inner_right,B.adjoint_inner_right,
        ContinuousLinearMap.add_apply,inner_add_left]
    map_smul' := by
      intro a A
      apply ContinuousLinearMap.ext
      intro y
      apply ext_inner_left ℝ
      intro x
      change inner ℝ x ((a • A).adjoint y) = inner ℝ x (a • A.adjoint y)
      rw [real_inner_smul_right,(a • A).adjoint_inner_right,A.adjoint_inner_right,
        ContinuousLinearMap.smul_apply,real_inner_smul_left] }
  have first : ContDiffAt ℝ ∞ (fun q : Pair => q.1) p := contDiffAt_fst
  have Ad : ContDiffAt ℝ ∞ (fun q : Pair => q.1.adjoint) p :=
    adj.toContinuousLinearMap.contDiff.contDiffAt.comp p first
  have smoothInv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (p.1.adjoint.comp p.1) :=
    (frame_gram_positive_invertible p.1 imm).2.2.contDiffAt_map_inverse (n := ∞)
  have inv := smoothInv.comp p (Ad.clm_comp first)
  let g := fun q : Pair => (InnerProductSpace.toDual ℝ X (en i)).comp
    ((q.1.adjoint.comp q.1).inverse.comp q.1.adjoint)
  have rg : ContDiffAt ℝ ∞ g p := contDiffAt_const.clm_comp (inv.clm_comp Ad)
  have h := ((freshRadial_post X Y).contDiffAt.comp p rg).clm_comp
    (show ContDiffAt ℝ ∞ (fun q : Pair => q.2) p from contDiffAt_snd)
  have fee := ((integerFeedbackStressRead j).contDiff.contDiffAt.comp p h).neg
  exact fee

private theorem freshRadial_finite_box (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (R:ℝ) : IsCompact {z : Z | ‖z‖ ≤ R} := by
  letI := FiniteDimensional.proper ℝ Z
  have eq : {z : Z | ‖z‖ ≤ R} = Metric.closedBall (0:Z) R := by
    ext x; rw [Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right]
  rw [eq]
  exact isCompact_closedBall _ _

open Metric in
theorem freshRadial_compact_connection (j : S ≃ₗ[ℝ] SymmetricSquare X) (i : Fin n)
    (J : ℕ) (P R ρ : ℝ) (rp : 0 < ρ) :
    ∃ A ≥ (0:ℝ), ∀ b : Pos, ∀ (Ω U : Set X) (row : X → Pair),
    IsOpen Ω → U ⊆ Ω → ContDiffOn ℝ ∞ row Ω →
    (∀ z ∈ Ω, Injective (row z).1) →
    (∀ z ∈ U, ‖row z‖ ≤ R ∧ ∀ w : X, ρ*‖w‖ ≤ ‖(row z).1 w‖) →
    (∀ l, 1 ≤ l → l ≤ J → ∀ z ∈ U, (b:ℝ)^l*‖iteratedFDeriv ℝ l row z‖ ≤ P) →
    ForcingJet J b Ω U (freshRadial_gamma j i ∘ row) A := by
  let K : Set Pair := {p : Pair | ‖p‖ ≤ R} ∩ ⋂ w : X, {p : Pair | ρ*‖w‖ ≤ ‖p.1 w‖}
  have ck : IsCompact K := by
    refine (freshRadial_finite_box Pair R).inter_right ?_
    apply isClosed_iInter
    intro w
    exact isClosed_le continuous_const (continuous_fst.clm_apply continuous_const).norm
  have smooth : ∀ p ∈ K, ContDiffAt ℝ ∞ (freshRadial_gamma j i) p := by
    intro p hp
    apply freshRadial_gamma_smooth
    apply (injective_iff_map_eq_zero p.1).mpr
    intro x hx
    have h₁ : ρ*‖x‖ ≤ ‖p.1 x‖ := mem_iInter.mp hp.2 x
    rw [hx,norm_zero] at h₁
    by_contra neq
    exact (not_lt_of_ge h₁) (mul_pos rp (norm_pos_iff.mpr neq))
  obtain ⟨B,hB,price⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => K)
    (fun _ => ck) (fun _ => freshRadial_gamma j i) (fun _ p hp => smooth p hp) 0 J
  obtain ⟨A,ha,buy⟩ := ForcingJet.exists_weighted_composition_price (n:=n)
    (freshRadial_gamma j i) J B P hB
  refine ⟨A,ha,?_⟩
  intro b Ω U row op sub reg imm live jets
  have read : ContDiffOn ℝ ∞ (freshRadial_gamma j i ∘ row) Ω :=
    fun z hz => (freshRadial_gamma_smooth j i (row z) (imm z hz)).comp_contDiffWithinAt z (reg z hz)
  apply buy b Ω U row op sub reg read jets
  intro z hz
  have active : row z ∈ K := ⟨(live z hz).1,mem_iInter.mpr (live z hz).2⟩
  exact ⟨smooth _ active,fun l hl => by simpa only [Nat.add_zero] using price () l hl _ active⟩

private def jointFee (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (P : ℝ) :=
  ‖ContinuousLinearMap.inl ℝ U V‖*P + ‖ContinuousLinearMap.inr ℝ U V‖*P

private theorem jointFee_price {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℕ} {b : Pos} {Ω B : Set X}
    {A : X → U} {H : X → V} {P : ℝ} (op : IsOpen Ω) (sub : B ⊆ Ω)
    (a : ForcingJet J b Ω B A P) (h : ForcingJet J b Ω B H P) :
    ForcingJet J b Ω B (fun z => (A z,H z)) (jointFee U V P) := by
  refine ForcingJet.congr op sub (ForcingJet.add op sub
    (ForcingJet.linear op sub (ContinuousLinearMap.inl ℝ U V) a)
    (ForcingJet.linear op sub (ContinuousLinearMap.inr ℝ U V) h)) ?_
  intro z _
  change (A z,H z)=(A z,0)+(0,H z)
  simp

private theorem freshRadial_charge_next {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {J : ℕ} {b : Pos} {Ω B : Set X} {A : X → U} {P : ℝ}
    (op : IsOpen Ω) (sub : B ⊆ Ω) (base : ForcingJet (J+1) b Ω B A P) :
    ForcingJet J b Ω B ((b:ℝ) • fderiv ℝ A) P := by
  have reg := base.smooth.fderiv_of_isOpen op (m:=∞) (by simp)
  have scaled := reg.const_smul (b:ℝ)
  refine ⟨scaled,scaled.of_le (by simp),base.budget.2.1,?_⟩
  intro l hl z hz
  have smooth : ContDiffAt ℝ l (fderiv ℝ A) z :=
    (reg.contDiffAt (op.mem_nhds (sub hz))).of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply smooth,norm_smul,Real.norm_eq_abs,
    abs_of_pos b.property,norm_iteratedFDeriv_fderiv,←mul_assoc,←pow_succ]
  exact base.budget.2.2 (l+1) (by omega) z hz

/-- Uniform constant-covector charges with *only* the scale-adjusted
immersed derivative and its next weighted jet supplied by the installer. -/
theorem freshRadial_gamma_sector (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (P ρ : ℝ) (rp : 0 < ρ) :
    ∃ A ≥ (0:ℝ), ∀ (b : Pos) (Ω U : Set X) (G : X → Y) (c : ℝ), c ≠ 0 →
      IsOpen Ω → U ⊆ Ω →
      (∀ z ∈ Ω, Injective (fderiv ℝ G z)) →
      (∀ z ∈ U, ∀ w : X, ρ*‖w‖ ≤ ‖c • fderiv ℝ G z w‖) →
      ForcingJet (J+1) b Ω U (c • fderiv ℝ G) P →
      ∀ i, ForcingJet J b Ω U ((b:ℝ) • homogeneousStress j G (fun _ => en i)) A := by
  let price := jointFee DF DDF P
  choose C nn buy using fun i : Fin n => freshRadial_compact_connection j i J price price ρ rp
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => nn i),?_⟩
  intro b Ω U G c live op sub imm floor base i
  let A := c • fderiv ℝ G
  let H := (b:ℝ) • fderiv ℝ A
  let pair := fun z => (A z,H z)
  have jet₁ : ForcingJet J b Ω U A P :=
    ⟨base.smooth,base.smooth.of_le (by simp),base.budget.2.1,
      fun l hl => base.budget.2.2 l (by omega)⟩
  have jet₂ : ForcingJet J b Ω U H P := freshRadial_charge_next op sub base
  have joint : ForcingJet J b Ω U pair price := jointFee_price op sub jet₁ jet₂
  have injection (z : X) (hz : z ∈ Ω) : Injective (pair z).1 :=
    by
      intro x y eq
      apply imm z hz
      change c • (fderiv ℝ G z x) = c • (fderiv ℝ G z y) at eq
      simpa only [inv_smul_smul₀ live] using congrArg (fun t : Y => c⁻¹ • t) eq
  have samples (z : X) (hz : z ∈ U) : ‖pair z‖ ≤ price ∧ ∀ w : X, ρ*‖w‖ ≤ ‖(pair z).1 w‖ := by
    refine ⟨?_,floor z hz⟩
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      joint.budget.2.2 0 (Nat.zero_le _) z hz
  have estimate := buy i b Ω U pair op sub joint.smooth injection samples
    (fun l _ hl => joint.budget.2.2 l hl)
  refine ForcingJet.congr op sub (estimate.increase
    (Finset.single_le_sum (f:=C) (fun i _ => nn i) (Finset.mem_univ i))) ?_
  intro z hz
  have raw : DifferentiableAt ℝ (fderiv ℝ G) z := by
    have d := (jet₁.smooth.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    have u := (d.hasFDerivAt.const_smul c⁻¹).differentiableAt
    simpa only [A,inv_smul_smul₀ live] using u
  have eq : H z = (c*(b:ℝ)) • fderiv ℝ (fderiv ℝ G) z := by
    change (b:ℝ) • fderiv ℝ (c • fderiv ℝ G) z = _
    rw [(raw.hasFDerivAt.const_smul c).fderiv,smul_smul,mul_comm]
  change (b:ℝ) • homogeneousStress j G (fun _ => en i) z = freshRadial_gamma j i (A z,H z)
  rw [eq]
  exact (freshRadial_connection_identity j i G z (imm z hz) c b live).symm

#print axioms freshRadial_gamma_sector
#print axioms freshRadial_connection_identity
#print axioms freshRadial_compact_connection
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
