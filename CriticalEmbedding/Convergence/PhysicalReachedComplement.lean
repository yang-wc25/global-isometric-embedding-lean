import CriticalEmbedding.Convergence.PhysicalReachedComplementStress

/-! The sole surviving linear part of the two complementary fields,
without incorrectly assigning a quadratic gain to either original field. -/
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
variable {n N : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0<t}

open GlobalEmbedding.Offline GlobalEmbedding.Continuation
open Endpoint.GaussianPrimary Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets


variable {q:ℕ}
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

def complementTrace (j:S≃ₗ[ℝ]SymmetricSquare X) (G:X→Y)
    (d:ℝ) (c:X) (h:SchwartzMap X (StrongDual ℝ X))
    (χ:X→ℝ) (T:X→S) (x:X) : ℂ :=
  (d:ℂ)^2*((χ x:ℂ)*(homogeneousStress j G (chargedProfile d c h) x (T x):ℂ))

def complementCut (j:S≃ₗ[ℝ]SymmetricSquare X) (d:ℝ) (c:X)
    (h:SchwartzMap X (StrongDual ℝ X)) (χ:X→ℝ) (T:X→S) (x:X) : ℂ :=
  (d:ℂ)^2*(mixedStressCovector j (fderiv ℝ χ x) (h (d⁻¹ • (x-c))) (T x):ℂ)

def trueComplement (j:S≃ₗ[ℝ]SymmetricSquare X) (G:X→Y)
    (d:ℝ) (c:X) (ξ:StrongDual ℝ X) (h:SchwartzMap X (StrongDual ℝ X))
    (χ:X→ℝ) (P:X→S→L[ℝ]S) (u:S) :=
  signedDrift j c d ξ h (P - fun _ ↦ P c) u χ +
  complementTrace j G d c h χ (fun x ↦ P x u) + complementCut j d c h χ (fun x ↦ P x u)

def firstComplement (j:S≃ₗ[ℝ]SymmetricSquare X) (G:X→Y)
    (d:ℝ) (c:X) (ξ:StrongDual ℝ X) (h:SchwartzMap X (StrongDual ℝ X))
    (χ:X→ℝ) (P:X→S→L[ℝ]S) (u:S) :=
  signedDrift j c d ξ h (fun x ↦ fderiv ℝ P c (x-c)) u χ +
  complementTrace j G d c h χ (fun _ ↦ P c u)

def complementCutCost (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (A C:ℝ) :=
  let t:=(2:ℝ)^N
  ‖Complex.ofRealCLM‖*(t*(t*(‖chargeTensor j‖*C))*A)

def complementStressCost (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (A C cG G₀:ℝ) :=
  let t:=(2:ℝ)^N
  t*C*(‖Complex.ofRealCLM‖*(t*chargedProfilePrice j N cG G₀*A))

theorem paid_complement_cut {Ω K:Set X} {b d:Pos} {A C:ℝ}
    (j:S≃ₗ[ℝ]SymmetricSquare X) (c:X) (u:S)
    (op:IsOpen Ω) (inside:K⊆Ω) (width:(d:ℝ)≤b)
    {χ:X→ℝ} (gate:ForcingJet (N+1) b Ω K χ C)
    (h:SchwartzMap X (StrongDual ℝ X)) (P:X→S→L[ℝ]S)
    (p:ForcingJet N b Ω K P A) :
    ForcingJet N d Ω K (complementCut j d c h χ (fun x ↦ P x u))
      (((d:ℝ)^2/b)*(complementCutCost j N A C*‖u‖*schwartzPacketPrice (N+2) (N+2) h)) := by
  have cut:=smaller_width_order width le_rfl (cutoff_differential op gate)
  have shape:=paid_centered_global h d Ω K c N (N+2) (N+2) (by omega) (by omega)
  have test:=fixed_evaluation op inside (smaller_width_order width le_rfl p) u
  have part:=charged_mixed j op inside cut shape test
  have total:=ForcingJet.scale op inside ((d:ℝ)^2) (ForcingJet.linear op inside Complex.ofRealCLM part)
  rw [abs_of_nonneg (sq_nonneg _)] at total
  refine ForcingJet.congr op inside (total.increase (le_of_eq (by dsimp only [complementCutCost];ring))) ?_
  intro x _
  simp only [complementCut,Pi.smul_apply,Function.comp_apply,Complex.real_smul,
    Complex.ofReal_pow,Complex.ofRealCLM_apply,centeredProfile]

private theorem mask_charge {Ω K:Set X} {d:Pos} {C R:ℝ}
    (op:IsOpen Ω) (inside:K⊆Ω) {χ F:X→ℝ} (gate:ForcingJet N d Ω K χ C)
    (jet:ForcingJet N d Ω K F R) :
    ForcingJet N d Ω K (fun x ↦ (d:ℂ)^2*((χ x:ℂ)*(F x:ℂ)))
      ((d:ℝ)^2*((2:ℝ)^N*C*(‖Complex.ofRealCLM‖*R))) := by
  have proof:=ForcingJet.scale op inside ((d:ℝ)^2) (ForcingJet.product op inside gate
    (ForcingJet.linear op inside Complex.ofRealCLM jet))
  rw [abs_of_nonneg (sq_nonneg _)] at proof
  refine ForcingJet.congr op inside proof ?_
  intro x _
  simp only [Pi.smul_apply,Function.comp_apply,Complex.real_smul,Complex.ofReal_pow,Complex.ofRealCLM_apply]

theorem paid_complement_trace {j:S≃ₗ[ℝ]SymmetricSquare X} {G:X→Y}
    {frame:X→E q→L[ℝ]Y} {strength:X→E q→L[ℝ]E q}
    {μ cG G₀ R₀ R_B F₀ E₀ Δ A C : ℝ} {Ω K : Set X} {b d:Pos}
    (geo:PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ (N+1) cG G₀ R₀ R_B F₀ E₀)
    (op:IsOpen Ω) (inside:K⊆Ω) (hc:0<cG) (hg:0≤G₀) (narrow:(d:ℝ)≤b)
    (h:SchwartzMap X (StrongDual ℝ X)) (c:X) (center:c∈K) (cvx:Convex ℝ K)
    {χ:X→ℝ} (gate:ForcingJet N b Ω K χ C)
    (P:X→S→L[ℝ]S) (u:S) (p:ForcingJet N b Ω K P A)
    (dp:ForcingJet N b Ω K (fderiv ℝ P) A) :
    let amount:=complementStressCost j N A C cG G₀*‖u‖*schwartzPacketPrice (N+2) (N+2) h
    let T:=complementTrace j G d c h χ (fun x ↦ P x u)
    ForcingJet N d Ω K T ((d:ℝ)*amount) ∧
    ForcingJet N d Ω K (T-complementTrace j G d c h χ (fun _ ↦ P c u)) ((d:ℝ)^2*amount) := by
  intro amount T
  obtain ⟨direct,change₁⟩:=charged_profile_terms geo op inside hc hg narrow h c center cvx P u p dp
  have cut:=smaller_width_order narrow le_rfl gate
  constructor
  · have hd:=d.property
    exact (mask_charge op inside cut direct).increase (le_of_eq
      (by dsimp only [amount,complementStressCost];field_simp <;> ring))
  · refine ForcingJet.congr op inside ((mask_charge op inside cut change₁).increase
      (le_of_eq (by dsimp only [amount,complementStressCost];ring))) ?_
    intro x _
    simp only [T,complementTrace,Pi.sub_apply,map_sub,Complex.ofReal_sub,mul_sub]

def complementTotalCost (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (A V C cG G₀:ℝ) :=
  driftFee j N V A C + |complementStressCost j N A C cG G₀| + complementCutCost j N A C

theorem paid_complement {j:S≃ₗ[ℝ]SymmetricSquare X} {G:X→Y}
    {frame:X→E q→L[ℝ]Y} {strength:X→E q→L[ℝ]E q}
    {μ cG G₀ R₀ R_B F₀ E₀ Δ A C V : ℝ} {Ω K : Set X} {b d:Pos}
    (geo:PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ (N+1) cG G₀ R₀ R_B F₀ E₀)
    (op:IsOpen Ω) (inside:K⊆Ω) (hc:0<cG) (hg:0≤G₀) (narrow:(d:ℝ)≤b) (unit:(b:ℝ)≤1)
    (h:SchwartzMap X (StrongDual ℝ X)) (c:X) (center:c∈K) (cvx:Convex ℝ K)
    {χ:X→ℝ} (gate:ForcingJet (N+1) b Ω K χ C) (ξ:StrongDual ℝ X) (freq:‖ξ‖≤V)
    (P:X→S→L[ℝ]S) (u:S) (p:ForcingJet N b Ω K P A)
    (dp:ForcingJet (N+1) b Ω K (fderiv ℝ P) A) :
    let rate:=complementTotalCost j N A V C cG G₀*‖u‖*schwartzPacketPrice (N+2) (N+2) h
    let R:=trueComplement j G d c ξ h χ P u
    let L:=firstComplement j G d c ξ h χ P u
    ForcingJet N d Ω K R ((d:ℝ)*rate) ∧
    ForcingJet N d Ω K (R-L) (((d:ℝ)^2/b)*rate) := by
  intro rate R L
  obtain ⟨moving,drift⟩:=paid_signed_drift j c ξ u op inside narrow center cvx
    (smaller_width_order le_rfl (Nat.le_succ N) gate) freq h P p.smooth dp
  obtain ⟨actual,delta⟩:=paid_complement_trace geo op inside hc hg narrow h c center cvx
    (smaller_width_order le_rfl (Nat.le_succ N) gate) P u p
    (smaller_width_order le_rfl (Nat.le_succ N) dp)
  have cut:=paid_complement_cut j c u op inside narrow gate h P p
  have ha:=p.budget.2.1
  have hC:=gate.budget.2.1
  have hd:=d.property
  have hb:=b.property
  let amount:=schwartzPacketPrice (N+2) (N+2) h
  let raw:=complementStressCost j N A C cG G₀
  let extra:=complementCutCost j N A C
  have pos:0≤amount:=mul_nonneg (by positivity) (apply_nonneg _ _)
  have tensorNN:0≤‖chargeTensor j‖:=(chargeTensor j).opNorm_nonneg
  have nonneg:0≤extra:=by dsimp only [extra,complementCutCost];positivity
  have cap:raw*‖u‖*amount ≤ |raw|*‖u‖*amount :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) pos
  have small:(d:ℝ)^2/b ≤ d := (div_le_iff₀ hb).mpr (by rw [sq];gcongr)
  have gain:(d:ℝ)^2 ≤ (d:ℝ)^2/b := (le_div_iff₀ hb).mpr
    (mul_le_of_le_one_right (sq_nonneg _) unit)
  constructor
  · have paid:=ForcingJet.add op inside
      (ForcingJet.add op inside moving (actual.increase (mul_le_mul_of_nonneg_left cap hd.le)))
      (cut.increase (mul_le_mul_of_nonneg_right small
        (show 0≤extra*‖u‖*amount by positivity)))
    exact paid.increase (le_of_eq (by dsimp only [rate,complementTotalCost,raw,amount,extra];ring))
  · have shift:=(mul_le_mul_of_nonneg_left cap (sq_nonneg (d:ℝ))).trans
      (mul_le_mul_of_nonneg_right gain (show 0≤|raw|*‖u‖*amount by positivity))
    have paid:=ForcingJet.add op inside (ForcingJet.add op inside drift (delta.increase shift)) cut
    refine ForcingJet.congr op inside (paid.increase (le_of_eq
      (by dsimp only [rate,complementTotalCost,raw,amount];ring))) ?_
    intro x _
    simp only [R,L,trueComplement,firstComplement,Pi.add_apply,Pi.sub_apply]
    abel

#print axioms paid_complement
end CriticalEmbedding.Convergence.ReachedNormal
end
