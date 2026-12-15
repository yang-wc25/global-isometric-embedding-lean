import CriticalEmbedding.Convergence.PhysicalReachedSignedOffset

/-! The localization error is charged by the *outer* cutoff jets, not
by differentiating a cutoff at the much shorter carrier wavelength. -/
noncomputable section
namespace CriticalEmbedding.Convergence.ReachedNormal
open Set Function GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff Topology
open CriticalEmbedding.NewBatch08 CriticalEmbedding.Phase1 Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Endpoint Endpoint.PrimaryGaussianTransport Smoothing Installation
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
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

def chargeTensor (j:S≃ₗ[ℝ]SymmetricSquare X) :
    (X→L[ℝ]ℝ)→L[ℝ](X→L[ℝ]ℝ)→L[ℝ](S→L[ℝ]ℝ) := ambientMixedAngularPencil j

/-- Specialize only after the two operator slots have been paid. The
norm is the original operator norm, with the spaces kept abstract. -/
def bilinearRowFee {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T:V→L[ℝ]V→L[ℝ]W) : ℝ := ‖T‖

private theorem bilinearRowFee_nonneg {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T:V→L[ℝ]V→L[ℝ]W) :
    0≤bilinearRowFee T := T.opNorm_nonneg

def chargeTensorFee (j:S≃ₗ[ℝ]SymmetricSquare X) : ℝ :=
  bilinearRowFee (V:=StrongDual ℝ X) (W:=StrongDual ℝ S) (chargeTensor j)

theorem chargeTensorFee_nonneg (j:S≃ₗ[ℝ]SymmetricSquare X) : 0≤chargeTensorFee j :=
  bilinearRowFee_nonneg (V:=StrongDual ℝ X) (W:=StrongDual ℝ S) (chargeTensor j)

private theorem paid_bilinear_row {V W:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω K:Set X} {b:Pos} (op:IsOpen Ω) (sub:K⊆Ω)
    (T:V→L[ℝ]V→L[ℝ]W) {u v:X→V} {A B:ℝ}
    (u₀:ForcingJet N b Ω K u A) (v₀:ForcingJet N b Ω K v B) :
    ForcingJet N b Ω K (fun z ↦ T (u z) (v z)) ((2:ℝ)^N*(bilinearRowFee T*A)*B) := by
  let R := ContinuousLinearMap.id ℝ (V→L[ℝ]W)
  have one:‖R‖≤1 := ContinuousLinearMap.norm_id_le
  exact ForcingJet.bilinear op sub R one (ForcingJet.linear op sub T u₀) v₀

theorem charged_mixed (j:S≃ₗ[ℝ]SymmetricSquare X)
    {Ω K:Set X} {b:Pos} (op:IsOpen Ω) (sub:K⊆Ω)
    {u v : X→StrongDual ℝ X} {k : X→S} {U V A:ℝ}
    (u₀:ForcingJet N b Ω K u U) (v₀:ForcingJet N b Ω K v V) (k₀:ForcingJet N b Ω K k A) :
    let t := (2:ℝ)^N
    ForcingJet N b Ω K (fun z ↦ mixedStressCovector j (u z) (v z) (k z))
      (t*(t*(chargeTensorFee j*U)*V)*A) := by
  intro t
  have row:=paid_bilinear_row (V:=StrongDual ℝ X) (W:=StrongDual ℝ S) op sub
    (chargeTensor j) u₀ v₀
  let read:=ContinuousLinearMap.id ℝ (S→L[ℝ]ℝ)
  have one:‖read‖≤1 := ContinuousLinearMap.norm_id_le
  exact ForcingJet.bilinear op sub read one row k₀

theorem cutoff_differential {Ω K:Set X} {b:Pos} (op:IsOpen Ω)
    {χ:X→ℝ} {C:ℝ} (paid:ForcingJet (N+1) b Ω K χ C) :
    ForcingJet N b Ω K (fderiv ℝ χ) (C/(b:ℝ)) := by
  apply ForcingJet.derivative (f:=χ) op paid.smooth (div_nonneg paid.budget.2.1 b.property.le)
  intro i hi z hz
  rw [le_div_iff₀ b.property]
  simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
    paid.budget.2.2 (i+1) (Nat.succ_le_succ hi) z hz

theorem paid_centered_global {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f:SchwartzMap X V) (d:Pos) (Ω K:Set X) (c:X) (N k l:ℕ) (grade:N≤l) (moment:2≤k) :
    ForcingJet N d Ω K (centeredProfile d c f) (schwartzPacketPrice k l f) := by
  have reg:ContDiff ℝ ∞ (centeredProfile (d:ℝ) c f) :=
    f.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹)
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),mul_nonneg (by positivity)
    (apply_nonneg _ _),?_⟩
  intro i hi z _
  have price:=centered_paid_profile f d Ω c z N k l grade moment
  have w1:1≤1+‖(d:ℝ)⁻¹ • (z-c)‖:=le_add_of_nonneg_right (norm_nonneg _)
  exact (price.budget.2.2 i hi z (mem_singleton z)).trans
    (div_le_self (mul_nonneg (by positivity) (apply_nonneg _ _)) (one_le_pow₀ w1))

def orientedCut (j:S≃ₗ[ℝ]SymmetricSquare X) (s:ℝ)
    (β:Fin 2→StrongDual ℝ X) (χ:X→ℝ) (P:X→S→L[ℝ]S) (q:S) (x:X) :=
  (mixedStressCovector j (fderiv ℝ χ x) (β 0) (P x q):ℂ) +
    Complex.I*(s:ℂ)*(mixedStressCovector j (fderiv ℝ χ x) (β 1) (P x q):ℂ)

def cutPrice (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (V A C:ℝ) :=
  let t:=(2:ℝ)^N
  t*(signsCost N*(t*(t*(chargeTensorFee j*C)*V)*A))

theorem signed_cut_price (j:S≃ₗ[ℝ]SymmetricSquare X)
    {Ω K:Set X} {b d:Pos} (op:IsOpen Ω) (sub:K⊆Ω) (narrow:(d:ℝ)≤b)
    {s:ℝ} (sign:|s|=1) (β:Fin 2→StrongDual ℝ X)
    {P:X→S→L[ℝ]S} {V A C:ℝ} {χ:X→ℝ}
    (right:‖β‖≤V) (opP:ForcingJet N b Ω K P A) (gate:ForcingJet (N+1) b Ω K χ C)
    (c:X) (q:S) (f:SchwartzMap X ℂ) :
    ForcingJet N d Ω K (fun x ↦ (d:ℂ)*(f ((d:ℝ)⁻¹ • (x-c))*orientedCut j s β χ P q x))
      (((d:ℝ)/b)*cutPrice j N V A C*‖q‖*schwartzPacketPrice (N+2) (N+1) f) := by
  have deriv:=cutoff_differential op gate
  have test:=fixed_evaluation op sub opP q
  let part:=fun i x ↦ mixedStressCovector j (fderiv ℝ χ x) (β i) (P x q)
  let t:=(2:ℝ)^N
  have letters (i:Fin 2) : ForcingJet N b Ω K (part i)
      (t*(t*(chargeTensorFee j*(C/(b:ℝ)))*V)*(‖q‖*A)) :=
    charged_mixed j op sub deriv ((ForcingJet.const (β i)).increase
      ((norm_le_pi_norm β i).trans right)) test
  have signed:=smaller_width_order narrow le_rfl (charged_signs (F:=part) op sub sign letters)
  have profile:=paid_centered_global f d Ω K c N (N+2) (N+1) (by omega) (by omega)
  have raw:=ForcingJet.scale op sub (d:ℝ) (charged_complex_product op sub profile signed)
  refine ForcingJet.congr op sub (raw.increase ?_) ?_
  · rw [abs_of_pos d.property]
    dsimp only [cutPrice,t]
    exact le_of_eq (by ring)
  · intro x _
    simp only [orientedCut,part,centeredProfile,Pi.smul_apply,Complex.real_smul]

def signedPrimary (j:S≃ₗ[ℝ]SymmetricSquare X) (s:ℝ)
    (β:Fin 2→StrongDual ℝ X) (ξ:StrongDual ℝ X) (P:X→S→L[ℝ]S) (q:S)
    (χ:X→ℝ) (conn:Fin 2→X→StrongDual ℝ S) (c:X) (d:ℝ) (f:SchwartzMap X ℂ) (x:X) :=
  let read:=fun ζ ↦ signedSymbol j s β ζ P q
  let G:=fun z ↦ (conn 0 z (P z q):ℂ)+Complex.I*(s:ℂ)*(conn 1 z (P z q):ℂ)
  (χ x:ℂ)*localOffset d 2 c (read ξ) (fun i ↦ read (EuclideanSpace.proj i)) G f x +
    (d:ℂ)*(f (d⁻¹ • (x-c))*orientedCut j s β χ P q x)

theorem signed_primary_price (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ)
    (V A H C:ℝ) (hv:0≤V) (ha:0≤A) (hh:0≤H) (hc:0≤C) :
    ∃ R:ℝ,0≤R ∧ ∀ (b d:Pos) (Ω K:Set X) (c:X) (P:X→S→L[ℝ]S) (q:S)
      (ξ:StrongDual ℝ X) (β:Fin 2→StrongDual ℝ X) (s:ℝ) (conn:Fin 2→X→StrongDual ℝ S)
      (χ:X→ℝ) (f:SchwartzMap X ℂ),
      IsOpen Ω → K⊆Ω → Convex ℝ K → c∈K → (d:ℝ)≤b → ‖ξ‖≤V → ‖β‖≤V → |s|=1 →
      ForcingJet (N+1) b Ω K P A → ForcingJet (N+1) b Ω K (fderiv ℝ P) A →
      ForcingJet (N+1) b Ω K χ C →
      (∀i,ForcingJet N b Ω K (conn i) (H/(b:ℝ))) →
      ForcingJet N d Ω K (signedPrimary j s β ξ P q χ conn c d f)
        (((d:ℝ)/b)*R*‖q‖*schwartzPacketPrice (N+2) (N+1) f) := by
  obtain ⟨R,hR,run⟩:=signed_offset_price j N V A H hv ha hh
  have tensorNN:0≤chargeTensorFee j:=chargeTensorFee_nonneg j
  refine ⟨(2:ℝ)^N*C*R + cutPrice j N V A C,by dsimp only [cutPrice,signsCost];positivity,?_⟩
  intro b d Ω K c P q ξ β s conn χ f op sub cvx center width freq right sign opP opDP gate link
  have offset:=run b d Ω K c P q ξ β s conn f op sub cvx center width freq right sign opP opDP link
  have mask:=smaller_width_order width (Nat.le_succ N) gate
  have cut:=signed_cut_price j op sub width sign β right
    (smaller_width_order le_rfl (Nat.le_succ N) opP) gate c q f
  have total:=ForcingJet.add op sub (ForcingJet.product op sub mask offset) cut
  refine ForcingJet.congr op sub (total.increase (le_of_eq (by ring))) ?_
  intro x _
  simp only [signedPrimary,Pi.add_apply,Complex.real_smul]

#print axioms signed_cut_price
#print axioms signed_primary_price
end CriticalEmbedding.Convergence.ReachedNormal
end
