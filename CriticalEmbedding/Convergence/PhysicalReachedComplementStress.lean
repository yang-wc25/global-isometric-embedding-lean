import CriticalEmbedding.Convergence.PhysicalReachedDrift

/-! Localized stress of the sharp complementary field, including the
physical derivative of the envelope and the connection part. -/
noncomputable section
namespace CriticalEmbedding.Convergence.ReachedNormal
open Set Function GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff Topology
open CriticalEmbedding.NewBatch08 CriticalEmbedding.Phase1 Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open ReachedTaylor Endpoint Endpoint.PrimaryGaussianTransport Smoothing Installation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {n N : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0<t}

open GlobalEmbedding.Offline GlobalEmbedding.Continuation
open Endpoint.GaussianPrimary Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets

private abbrev ordinaryShiftedDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] ordinaryShiftedDualSeminorm

private abbrev ordinaryShiftedFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev ordinaryShiftedFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ordinaryShiftedFormNorm ordinaryShiftedFormSeminorm

private abbrev ordinaryShiftedFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ordinaryShiftedFormSpace

private abbrev ordinaryShiftedReadNorm (W V : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Norm (ChartForm W →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm W) (F := StrongDual ℝ V)

attribute [local instance 2450] ordinaryShiftedReadNorm

variable {q:ℕ}
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

def chargedProfile (d : ℝ) (c : X) (h:SchwartzMap X (StrongDual ℝ X)) (x:X) :=
  (InnerProductSpace.toDual ℝ X).symm (h (d⁻¹ • (x-c)))

def chargedProfilePrice (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (cG G₀:ℝ) :=
  let lift := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  preclosedStressPrice N j cG G₀ ⟨1,one_pos⟩ ⟨1,one_pos⟩ ‖lift‖

theorem charged_profile_stress {j:S≃ₗ[ℝ]SymmetricSquare X} {G:X→Y}
    {frame:X→E q→L[ℝ]Y} {strength:X→E q→L[ℝ]E q}
    {μ cG G₀ R₀ R_B F₀ E₀ Δ : ℝ} {Ω K : Set X} {b d:Pos}
    (geo:PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ (N+1) cG G₀ R₀ R_B F₀ E₀)
    (op:IsOpen Ω) (inside:K⊆Ω) (hc:0<cG) (hg:0≤G₀) (narrow:(d:ℝ)≤b)
    (h:SchwartzMap X (StrongDual ℝ X)) (c z:X) (hz:z∈K) :
    let W := 1+‖(d:ℝ)⁻¹ • (z-c)‖
    let H := chargedProfilePrice j N cG G₀
    let P := schwartzPacketPrice (N+2) (N+2) h
    ForcingJet N d Ω {z} (homogeneousStress j G (chargedProfile d c h)) (H*(P/W^2/(d:ℝ))) := by
  intro W H P
  have hd:=d.property
  have wp:0<W:=by unfold W;positivity
  have np:0≤P:=mul_nonneg (by positivity) (apply_nonneg _ _)
  let lift := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have atZ:({z}:Set X)⊆K:=singleton_subset_iff.mpr hz
  have sub:=atZ.trans inside
  have profile:=centered_paid_profile h d Ω c z (N+1) (N+2) (N+2) (by omega) (by omega)
  have value:=ForcingJet.linear op sub lift profile
  have raw:=geo.harmonic_connection op inside hc hg narrow
  let R:=(2:ℝ)^N*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let axis := EuclideanSpace.basisFun (Fin n) ℝ
  let conn:=fun i:Fin n ↦ ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*(G₀/(b:ℝ)))*‖axis i‖
  have pay (i:Fin n):ForcingJet N d Ω {z} (homogeneousStress j G (fun _ ↦ axis i)) (conn i) :=
    ⟨(raw (axis i)).smooth,(raw (axis i)).budget.1,(raw (axis i)).budget.2.1,
      fun k hk x hx ↦ (raw (axis i)).budget.2.2 k hk x (atZ hx)⟩
  have full:ForcingJet N d Ω {z} (homogeneousStress j G (chargedProfile d c h))
      (preclosedStressPrice N j cG G₀ b d (‖lift‖*(P/W^2))) :=
    ForcingJet.harmonic_covector_stress (H:=conn) j G op sub value pay
  exact full.increase (preclosedStressPrice_le_unit N j hc hg b d narrow
    (m:=P/W^2/(d:ℝ)) (move:=‖lift‖) (by positivity) (norm_nonneg _)
      (le_of_eq (by rw [mul_assoc,div_mul_cancel₀ _ hd.ne'])))

theorem charged_profile_terms {j:S≃ₗ[ℝ]SymmetricSquare X} {G:X→Y}
    {frame:X→E q→L[ℝ]Y} {strength:X→E q→L[ℝ]E q}
    {μ cG G₀ R₀ R_B F₀ E₀ Δ A : ℝ} {Ω K : Set X} {b d:Pos}
    (geo:PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ (N+1) cG G₀ R₀ R_B F₀ E₀)
    (op:IsOpen Ω) (inside:K⊆Ω) (hc:0<cG) (hg:0≤G₀) (narrow:(d:ℝ)≤b)
    (h:SchwartzMap X (StrongDual ℝ X)) (c:X) (center:c∈K) (cvx:Convex ℝ K)
    (P:X→S→L[ℝ]S) (u:S) (p:ForcingJet N b Ω K P A)
    (dp:ForcingJet N b Ω K (fderiv ℝ P) A) :
    let F:=homogeneousStress j G (chargedProfile d c h)
    let amount:=schwartzPacketPrice (N+2) (N+2) h
    let H:=chargedProfilePrice j N cG G₀
    let cost:=(2:ℝ)^N*H*(‖u‖*A)*amount
    ForcingJet N d Ω K (fun z ↦ F z (P z u)) (cost/(d:ℝ)) ∧
    ForcingJet N d Ω K (fun z ↦ F z (P z u-P c u)) cost := by
  intro F amount H cost
  have hd:=d.property
  have np:0≤amount:=mul_nonneg (by positivity) (apply_nonneg _ _)
  have ha:=p.budget.2.1
  have both (z:X) (hz:z∈K):
      ForcingJet N d Ω {z} (fun x ↦ F x (P x u)) (cost/(d:ℝ)) ∧
      ForcingJet N d Ω {z} (fun x ↦ F x (P x u-P c u)) cost := by
    let W:=1+‖(d:ℝ)⁻¹ • (z-c)‖
    have one:1≤W:=le_add_of_nonneg_right (norm_nonneg _)
    have wp:=zero_lt_one.trans_le one
    have atZ:({z}:Set X)⊆K:=singleton_subset_iff.mpr hz
    have sub:=atZ.trans inside
    have rate:=charged_profile_stress geo op inside hc hg narrow h c z hz
    let δ := ContinuousLinearMap.id ℝ (StrongDual ℝ S)
    have direct:ForcingJet N b Ω {z} P A :=
      ⟨p.smooth,p.budget.1,p.budget.2.1,fun k hk x hx ↦ p.budget.2.2 k hk x (atZ hx)⟩
    have normal:=fixed_evaluation op sub (smaller_width_order narrow le_rfl direct) u
    have diff:=fixed_evaluation op sub (material_increment op inside cvx center hz narrow p.smooth dp) u
    have p₁:=ForcingJet.bilinear op sub δ ContinuousLinearMap.norm_id_le rate normal
    have p₂:=ForcingJet.bilinear op sub δ ContinuousLinearMap.norm_id_le rate diff
    constructor
    · refine p₁.increase ?_
      calc
        _ ≤ (2:ℝ)^N*(H*(amount/W^2/(d:ℝ)))*(‖u‖*A)*(W^2) :=
          le_mul_of_one_le_right p₁.budget.2.1 (one_le_pow₀ one)
        _ = _ := by unfold cost;field_simp <;> ring
    · exact p₂.increase (le_of_eq (by unfold cost; change (2:ℝ)^N*(H*(amount/W^2/(d:ℝ)))*
        (‖u‖*(W^2*((d:ℝ)*A))) = _; field_simp <;> ring))
  have all:=both c center
  exact ⟨⟨all.1.smooth,all.1.budget.1,all.1.budget.2.1,fun k hk z hz ↦
    (both z hz).1.budget.2.2 k hk z (mem_singleton z)⟩,
    ⟨all.2.smooth,all.2.budget.1,all.2.budget.2.1,fun k hk z hz ↦
    (both z hz).2.budget.2.2 k hk z (mem_singleton z)⟩⟩

#print axioms charged_profile_stress
#print axioms charged_profile_terms
end CriticalEmbedding.Convergence.ReachedNormal
end
