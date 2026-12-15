import CriticalEmbedding.Convergence.PhysicalReachedComplement

/-! Full two-sign, four-envelope remainder before and after reserving
the true first variation for the next material Hermite correction. -/
noncomputable section
namespace CriticalEmbedding.Convergence.ReachedNormal
open Set Function GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff Topology
open CriticalEmbedding.NewBatch08 CriticalEmbedding.Phase1 Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open GlobalEmbedding.Paper.SymmetricSquareNorms
open ReachedTaylor Endpoint Endpoint.PrimaryGaussianTransport Smoothing Installation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2450] triplePriceNorm
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
private abbrev ordinaryWholeDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] ordinaryWholeDualSeminorm

private abbrev ordinaryWholeFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev ordinaryWholeFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ordinaryWholeFormNorm ordinaryWholeFormSeminorm

private abbrev ordinaryWholeFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] ordinaryWholeFormSpace

private abbrev ordinaryWholeReadNorm (W V : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Norm (ChartForm W →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm W) (F := StrongDual ℝ V)

attribute [local instance 2450] ordinaryWholeReadNorm

variable {n N : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0<t}

open GlobalEmbedding.Offline GlobalEmbedding.Continuation
open Endpoint.GaussianPrimary Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets


variable {q:ℕ}
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]


def fullOrdinaryError (j:S≃ₗ[ℝ]SymmetricSquare X) (G:X→Y)
    (P:X→S→L[ℝ]S) (u:S) (χ:X→ℝ) (d:ℝ) (c:X)
    (ξ:StrongDual ℝ X) (β:Fin 2→StrongDual ℝ X)
    (A B:SchwartzMap X ℂ) (a b:SchwartzMap X (StrongDual ℝ X)) :=
  let conn:=fun i ↦ homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ X).symm (β i))
  signedPrimary j 1 β ξ P u χ conn c d A+
  signedPrimary j (-1) β ξ P u χ conn c d B+
  trueComplement j G d c ξ a χ P u + Complex.I • trueComplement j G d c ξ b χ P u

def firstOrdinaryError (j:S≃ₗ[ℝ]SymmetricSquare X) (G:X→Y)
    (P:X→S→L[ℝ]S) (u:S) (χ:X→ℝ) (d:ℝ) (c:X) (ξ:StrongDual ℝ X)
    (a b:SchwartzMap X (StrongDual ℝ X)) :=
  firstComplement j G d c ξ a χ P u + Complex.I • firstComplement j G d c ξ b χ P u

private theorem imaginary_charge {Ω K:Set X} {d:Pos} {F:X→ℂ} {R:ℝ}
    (op:IsOpen Ω) (inside:K⊆Ω) (a:ForcingJet N d Ω K F R) :
    ForcingJet N d Ω K (Complex.I • F) ((2:ℝ)^N*R) := by
  have total:=charged_complex_product op inside (ForcingJet.const Complex.I) a
  rw [Complex.norm_I,mul_one] at total
  exact total

theorem full_signed_transport_scale (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ)
    (V A C cG G₀ a₀ b₀:ℝ) (hv:0≤V) (ha:0≤A) (hc:0≤C) (hG:0<cG)
    (hg:0≤G₀) (hp:0≤a₀) (ht:0≤b₀) :
    ∃ rate:ℝ,0≤rate ∧
    ∀ {q:ℕ} {G:X→Y} {frame:X→E q→L[ℝ]Y} {strength:X→E q→L[ℝ]E q}
      {μ R₀ R_B F₀ E₀ Δ : ℝ} {Ω K : Set X} {w d:Pos},
      PhysicalSourceRowGeometry j μ G frame strength Ω K w Δ (N+1) cG G₀ R₀ R_B F₀ E₀ →
      IsOpen Ω → K⊆Ω → Convex ℝ K → (d:ℝ)≤w → (w:ℝ)≤1 →
      ∀ (c:X) (P:X→S→L[ℝ]S) (u:S) (χ:X→ℝ)
        (ξ:StrongDual ℝ X) (β:Fin 2→StrongDual ℝ X)
        (F B:SchwartzMap X ℂ) (a b:SchwartzMap X (StrongDual ℝ X)) (m θ:ℝ), (d:ℝ)≤θ →
      c∈K → ‖ξ‖≤V → ‖β‖≤V →
      ForcingJet (N+1) w Ω K P A → ForcingJet (N+1) w Ω K (fderiv ℝ P) A →
      ForcingJet (N+1) w Ω K χ C → 0≤m →
      schwartzPacketPrice (N+2) (N+1) F + schwartzPacketPrice (N+2) (N+1) B ≤ a₀*m*θ →
      schwartzPacketPrice (N+2) (N+2) a ≤ b₀*m → schwartzPacketPrice (N+2) (N+2) b ≤ b₀*m →
      let R:=fullOrdinaryError j G P u χ d c ξ β F B a b
      let L:=firstOrdinaryError j G P u χ d c ξ a b
      ForcingJet N d Ω K R (rate*m*‖u‖*max (d:ℝ) ((d:ℝ)/w*θ)) ∧
      ForcingJet N d Ω K (R-L) (rate*m*‖u‖*((d:ℝ)/w*θ)) := by
  let t:=(2:ℝ)^N
  let R:=t*G₀*slowInverseMajorant cG⁻¹ (t*G₀^2) N
  let H:=‖integerFeedbackStressRead j‖*(t*R*G₀)*V
  have nn:0≤t:=by unfold t;positivity
  have hr:0≤R:=mul_nonneg (mul_nonneg nn hg) (slowInverseMajorant_nonneg
    (inv_nonneg.mpr hG.le) (mul_nonneg nn (sq_nonneg _)) N)
  have nr : 0≤‖integerFeedbackStressRead j‖ := (integerFeedbackStressRead j).opNorm_nonneg
  have hH:0≤H:=mul_nonneg (mul_nonneg nr (mul_nonneg (mul_nonneg nn hr) hg)) hv
  obtain ⟨U,hU,primary⟩:=signed_primary_price j N V A H C hv ha hH hc
  let L:=complementTotalCost j N A V C cG G₀
  have tensorNN:0≤chargeTensorFee j:=chargeTensorFee_nonneg j
  have hL:0≤L:=by dsimp only [L,complementTotalCost,driftFee,complementCutCost]; positivity
  let rate:=U*a₀ + (1+t)*L*b₀
  refine ⟨rate,by unfold rate;positivity,?_⟩
  intro q₁ G frame strength μ R₀ R_B F₀ E₀ Δ Ω K w d geo op inside cvx width unit
    c P u χ ξ β F B a b m θ scale center freq right jet djet gate hm fprice aPrice bPrice E₀' L₀'
  have hd:=d.property
  have hw:=w.property
  let conn:=fun i ↦ homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ X).symm (β i))
  have link (i:Fin 2):ForcingJet N w Ω K (conn i) (H/(w:ℝ)) := by
    have source:=geo.harmonic_connection op inside hG hg (le_refl (w:ℝ))
      ((InnerProductSpace.toDual ℝ X).symm (β i))
    refine source.increase ?_
    rw [LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm β i).trans right)
      (mul_nonneg nr (mul_nonneg (mul_nonneg nn hr) (div_nonneg hg hw.le)))).trans_eq ?_
    unfold H
    ring
  have f:=primary w d Ω K c P u ξ β 1 conn χ F op inside cvx center width freq right
    (by norm_num) jet djet gate link
  have g:=primary w d Ω K c P u ξ β (-1) conn χ B op inside cvx center width freq right
    (by norm_num) jet djet gate link
  have scalar:=ForcingJet.add op inside f g
  let W:=(d:ℝ)/(w:ℝ)*θ
  have shift:(d:ℝ)^2/(w:ℝ)≤W := by
    exact (le_of_eq (show (d:ℝ)^2/(w:ℝ)=(d:ℝ)/w*d by ring)).trans
      (mul_le_mul_of_nonneg_left scale (div_nonneg hd.le hw.le))
  let lead:=U*a₀*m*‖u‖
  have pair:=scalar.increase (calc
    _ = (d:ℝ)/(w:ℝ)*U*‖u‖*(schwartzPacketPrice (N+2) (N+1) F +
        schwartzPacketPrice (N+2) (N+1) B) := by ring
    _ ≤ (d:ℝ)/(w:ℝ)*U*‖u‖*(a₀*m*θ) := mul_le_mul_of_nonneg_left fprice (by positivity)
    _ = lead*W := by unfold lead W;ring)
  have other (h:SchwartzMap X (StrongDual ℝ X)) (h₀:schwartzPacketPrice (N+2) (N+2) h ≤ b₀*m):
      let actual:=trueComplement j G d c ξ h χ P u
      let base:=firstComplement j G d c ξ h χ P u
      ForcingJet N d Ω K actual (L*b₀*m*‖u‖*(d:ℝ)) ∧
      ForcingJet N d Ω K (actual-base) (L*b₀*m*‖u‖*W) := by
    obtain ⟨motion,delta⟩:=paid_complement geo op inside hG hg width unit h c center cvx
      gate ξ freq P u (smaller_width_order le_rfl (Nat.le_succ N) jet) djet
    have bound:=mul_le_mul_of_nonneg_left h₀ (show 0≤L*‖u‖ by positivity)
    have shift':=mul_le_mul_of_nonneg_left shift (show 0≤L*b₀*m*‖u‖ from by positivity)
    exact ⟨motion.increase ((mul_le_mul_of_nonneg_left bound hd.le).trans_eq (by ring)),
      delta.increase (((mul_le_mul_of_nonneg_left bound
        (show 0≤(d:ℝ)^2/(w:ℝ) from by positivity)).trans_eq (by ring)).trans shift')⟩
  obtain ⟨ar,asub⟩:=other a aPrice
  obtain ⟨br,bsub⟩:=other b bPrice
  constructor
  · have soft:=mul_le_mul_of_nonneg_left (le_max_left (d:ℝ) W)
      (show 0≤L*b₀*m*‖u‖ by positivity)
    have pay:=ForcingJet.add op inside (ForcingJet.add op inside
      (pair.increase (mul_le_mul_of_nonneg_left (le_max_right (d:ℝ) W)
        (show 0≤lead by unfold lead;positivity))) (ar.increase soft))
      (imaginary_charge op inside (br.increase soft))
    exact pay.increase (le_of_eq (by unfold lead rate t W;ring))
  · have pay:=ForcingJet.add op inside (ForcingJet.add op inside pair asub)
      (imaginary_charge op inside bsub)
    refine ForcingJet.congr op inside (pay.increase (le_of_eq
      (by unfold lead rate t W;ring))) ?_
    intro x _
    simp only [E₀',L₀',fullOrdinaryError,firstOrdinaryError,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,smul_sub]
    abel

theorem full_signed_remainder (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ)
    (V A C cG G₀ a₀ b₀:ℝ) (hv:0≤V) (ha:0≤A) (hc:0≤C) (hG:0<cG)
    (hg:0≤G₀) (hp:0≤a₀) (ht:0≤b₀) :
    ∃ rate:ℝ,0≤rate ∧
    ∀ {q:ℕ} {G:X→Y} {frame:X→E q→L[ℝ]Y} {strength:X→E q→L[ℝ]E q}
      {μ R₀ R_B F₀ E₀ Δ : ℝ} {Ω K : Set X} {w d:Pos},
      PhysicalSourceRowGeometry j μ G frame strength Ω K w Δ (N+1) cG G₀ R₀ R_B F₀ E₀ →
      IsOpen Ω → K⊆Ω → Convex ℝ K → (d:ℝ)≤w → (w:ℝ)≤1 →
      ∀ (c:X) (P:X→S→L[ℝ]S) (u:S) (χ:X→ℝ)
        (ξ:StrongDual ℝ X) (β:Fin 2→StrongDual ℝ X)
        (F B:SchwartzMap X ℂ) (a b:SchwartzMap X (StrongDual ℝ X)) (m:ℝ),
      c∈K → ‖ξ‖≤V → ‖β‖≤V →
      ForcingJet (N+1) w Ω K P A → ForcingJet (N+1) w Ω K (fderiv ℝ P) A →
      ForcingJet (N+1) w Ω K χ C → 0≤m →
      schwartzPacketPrice (N+2) (N+1) F + schwartzPacketPrice (N+2) (N+1) B ≤ a₀*m*(d:ℝ) →
      schwartzPacketPrice (N+2) (N+2) a ≤ b₀*m → schwartzPacketPrice (N+2) (N+2) b ≤ b₀*m →
      let R:=fullOrdinaryError j G P u χ d c ξ β F B a b
      let L:=firstOrdinaryError j G P u χ d c ξ a b
      ForcingJet N d Ω K R (rate*m*‖u‖*(d:ℝ)) ∧
      ForcingJet N d Ω K (R-L) (rate*m*‖u‖*((d:ℝ)^2/w)) := by
  obtain ⟨rate,pos,all⟩:=full_signed_transport_scale j N V A C cG G₀ a₀ b₀ hv ha hc hG hg hp ht
  refine ⟨rate,pos,?_⟩
  intro q₁ G frame strength μ R₀ R_B F₀ E₀ Δ Ω K w d geo op inside cvx width unit
    c P u χ ξ β F B a b m center freq right jet djet gate hm fprice aPrice bPrice
  have out := all geo op inside cvx width unit c P u χ ξ β F B a b m d le_rfl center freq right
    jet djet gate hm fprice aPrice bPrice
  have h₁:(d:ℝ)/w*(d:ℝ)=(d:ℝ)^2/w := by ring
  have h₂:(d:ℝ)^2/w≤d:=(div_le_iff₀ w.property).mpr (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left width d.property.le)
  simp only [h₁,max_eq_left h₂] at out
  exact out

#print axioms full_signed_transport_scale

#print axioms full_signed_remainder
end CriticalEmbedding.Convergence.ReachedNormal
end
