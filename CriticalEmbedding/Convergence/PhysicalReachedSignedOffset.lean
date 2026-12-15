import CriticalEmbedding.Convergence.PhysicalReachedLocalOffset

/-! The projected carrier and the two signed transport rows on the
paid ball. The coefficient of the quadratic Taylor error uses the
unscaled derivative of the actual material projection. -/
noncomputable section

open Set Function GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.NewBatch08 CriticalEmbedding.Phase1 Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Endpoint Endpoint.PrimaryGaussianTransport Smoothing Installation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
abbrev triplePriceNorm (U : Type*) (W : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Norm ((U→L[ℝ]ℝ)→L[ℝ](U→L[ℝ]ℝ)→L[ℝ](W→L[ℝ]ℝ)) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂:=RingHom.id ℝ)
    (E:=StrongDual ℝ U) (F:=StrongDual ℝ U →L[ℝ] StrongDual ℝ W)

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

theorem smaller_width_order {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b d:Pos} {Ω K:Set X} {f:X→V} {C:ℝ} {J:ℕ}
    (narrow:(d:ℝ)≤b) (low:J≤N) (paid:ForcingJet N b Ω K f C) : ForcingJet J d Ω K f C :=
  ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,fun k hk x hx ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le narrow k) (norm_nonneg _)).trans
      (paid.budget.2.2 k (hk.trans low) x hx)⟩

theorem fixed_evaluation {b:Pos} {Ω K:Set X} (op:IsOpen Ω) (sub:K⊆Ω)
    {P:X→S→L[ℝ]S} {A:ℝ} (paid:ForcingJet N b Ω K P A) (q:S) :
    ForcingJet N b Ω K (fun x ↦ P x q) (‖q‖*A) := by
  let test : (S→L[ℝ]S)→L[ℝ]S := ContinuousLinearMap.apply ℝ S q
  have bound:‖test‖≤‖q‖:=ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q)
    (fun T ↦ (T.le_opNorm _).trans_eq (mul_comm _ _))
  exact (ForcingJet.linear op sub test paid).increase
    (mul_le_mul_of_nonneg_right bound paid.budget.2.1)

def signedRead (s:ℝ) (F:Fin 2→StrongDual ℝ S) : S→L[ℝ]ℂ :=
  Complex.ofRealCLM.comp (F 0) + (Complex.I*(s:ℂ)) • Complex.ofRealCLM.comp (F 1)

theorem signedRead_price {s:ℝ} (sign:|s|=1) (F:Fin 2→StrongDual ℝ S)
    {C:ℝ} (cap:∀i,‖F i‖≤C) :
    ‖signedRead s F‖≤2*‖Complex.ofRealCLM‖*C := by
  have paid (i:Fin 2): ‖Complex.ofRealCLM.comp (F i)‖ ≤ ‖Complex.ofRealCLM‖*C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (cap i) (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sign,one_mul]
  exact (add_le_add (paid 0) (paid 1)).trans_eq (by ring)

def signedSymbol (j:S≃ₗ[ℝ]SymmetricSquare X) (s:ℝ)
    (β:Fin 2→StrongDual ℝ X) (ξ:StrongDual ℝ X) (P:X→S→L[ℝ]S) (q:S) (x:X) :=
  signedRead s (fun i ↦ mixedStressCovector j ξ (β i)) (P x q)

def signsCost (N:ℕ) := (1+(2:ℝ)^N)*‖Complex.ofRealCLM‖

theorem charged_signs {Ω K:Set X} {b:Pos} {s:ℝ} (op:IsOpen Ω) (sub:K⊆Ω)
    (sign:|s|=1) {F:Fin 2→X→ℝ} {C:ℝ} (paid:∀i,ForcingJet N b Ω K (F i) C) :
    ForcingJet N b Ω K (fun x ↦ (F 0 x:ℂ)+Complex.I*(s:ℂ)*(F 1 x:ℂ)) (signsCost N*C) := by
  have both (i:Fin 2):=ForcingJet.linear op sub Complex.ofRealCLM (paid i)
  have total:=ForcingJet.add op sub (both 0)
    (charged_complex_product op sub (ForcingJet.const (Complex.I*(s:ℂ))) (both 1))
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sign] at total
  exact total.increase (le_of_eq (by unfold signsCost;ring))

theorem linear_derivative_jet {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K:Set X} {b:Pos} (op:IsOpen Ω) (sub:K⊆Ω) {F:X→V} {A:ℝ}
    (smooth:ContDiffOn ℝ ∞ F Ω) (jet:ForcingJet N b Ω K (fderiv ℝ F) A)
    (L:V→L[ℝ]ℂ) :
    ForcingJet N b Ω K (fderiv ℝ (L ∘ F)) (‖L‖*A) := by
  let compose:=ContinuousLinearMap.compL ℝ X V ℂ
  have small:‖compose L‖≤‖L‖:=by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) ?_
    intro T
    exact ContinuousLinearMap.opNorm_comp_le L T
  apply ForcingJet.congr op sub ((ForcingJet.linear op sub (compose L) jet).increase
    (mul_le_mul_of_nonneg_right small jet.budget.2.1))
  intro x hx
  exact (L.hasFDerivAt.comp x
    ((smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv

private theorem signed_bilinear_price {V U:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (F : V →L[ℝ] V →L[ℝ] U) :
    ∃ price:ℝ, 0≤price ∧ ∀ (x y:V) (a b:ℝ),
      ‖x‖≤a → ‖y‖≤b → ‖F x y‖≤price*a*b := by
  refine ⟨‖F‖,F.opNorm_nonneg,?_⟩
  intro x y a b hx hy
  exact ((F x).le_opNorm y).trans (mul_le_mul
    ((F.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx F.opNorm_nonneg))
    hy (norm_nonneg _) (mul_nonneg F.opNorm_nonneg ((norm_nonneg _).trans hx)))

/-- Use the same material right pair in both the motion and residue.
The raw connection enters with exactly one power of the buffer. -/
theorem signed_offset_price (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ)
    (V A H:ℝ) (hv:0≤V) (ha:0≤A) (hh:0≤H) :
    ∃ R:ℝ,0≤R ∧ ∀ (b d:Pos) (Ω K:Set X) (c:X) (P:X→S→L[ℝ]S) (q:S)
      (ξ:StrongDual ℝ X) (β:Fin 2→StrongDual ℝ X) (s:ℝ) (conn:Fin 2→X→StrongDual ℝ S)
      (f:SchwartzMap X ℂ),
      IsOpen Ω → K⊆Ω → Convex ℝ K → c∈K → (d:ℝ)≤b → ‖ξ‖≤V → ‖β‖≤V → |s|=1 →
      ForcingJet (N+1) b Ω K P A → ForcingJet (N+1) b Ω K (fderiv ℝ P) A →
      (∀i,ForcingJet N b Ω K (conn i) (H/(b:ℝ))) →
      let read:=fun ζ ↦ signedSymbol j s β ζ P q
      let G:=fun x ↦ (conn 0 x (P x q):ℂ)+Complex.I*(s:ℂ)*(conn 1 x (P x q):ℂ)
      ForcingJet N d Ω K
        (localOffset d 2 c (read ξ) (fun i ↦ read (EuclideanSpace.proj i)) G f)
        (((d:ℝ)/b)*R*‖q‖*schwartzPacketPrice (N+2) (N+1) f) := by
  let bill : (X→L[ℝ]ℝ)→L[ℝ](X→L[ℝ]ℝ)→L[ℝ](S→L[ℝ]ℝ):=ambientMixedAngularPencil j
  obtain ⟨billPrice,billNN,billCap⟩:=signed_bilinear_price bill
  let range := V + ∑ i : Fin n, ‖(EuclideanSpace.proj i : X→L[ℝ]ℝ)‖
  let L:=2*‖Complex.ofRealCLM‖*(billPrice*range*V)
  let B:=L*A+signsCost N*((2:ℝ)^N*H*A)
  have big : V≤range := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have nonnegL : 0≤L:=by
    have hn:=hv.trans big
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg billNN hn) hv)
  have nn : 0≤signsCost N:=by unfold signsCost;positivity
  have nb : 0≤B:=by unfold B;positivity
  refine ⟨offsetLocalPrice n N 2*B,mul_nonneg (by unfold offsetLocalPrice;positivity) nb,?_⟩
  intro b d Ω K c P q ξ β s conn f op inside cvx center width freq right sign opP opDP link read G
  let S₀ := B*‖q‖
  have hb:=b.property
  have evaluation (ζ:StrongDual ℝ X) (cap:‖ζ‖≤range) :
      let F := signedRead s (fun i ↦ mixedStressCovector j ζ (β i))
      let ℓ : (S→L[ℝ]S)→L[ℝ]ℂ := F.comp (ContinuousLinearMap.apply ℝ S q)
      ‖ℓ‖≤L*‖q‖ := by
    intro F ℓ
    have fprice : ‖F‖≤L := by
      refine signedRead_price sign _ ?_
      intro i
      exact billCap ζ (β i) range V cap ((norm_le_pi_norm β i).trans right)
    have ev : ‖(ContinuousLinearMap.apply ℝ S q : (S→L[ℝ]S)→L[ℝ]S)‖ ≤ ‖q‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) fun T ↦ (T.le_opNorm _).trans_eq (mul_comm _ _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul fprice ev (norm_nonneg _) nonnegL)
  have coeff (ζ:StrongDual ℝ X) (cap:‖ζ‖≤range) :
      ForcingJet (N+1) b Ω K (read ζ) S₀ ∧ ForcingJet (N+1) b Ω K (fderiv ℝ (read ζ)) S₀ := by
    let F:=signedRead s (fun i ↦ mixedStressCovector j ζ (β i))
    let ℓ : (S→L[ℝ]S)→L[ℝ]ℂ := F.comp (ContinuousLinearMap.apply ℝ S q)
    have c₀ : ‖ℓ‖*A≤S₀ := (mul_le_mul_of_nonneg_right (evaluation ζ cap) ha).trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
    exact ⟨(ForcingJet.linear op inside ℓ opP).increase c₀,
      (linear_derivative_jet op inside opP.smooth opDP ℓ).increase c₀⟩
  have guide (i:Fin n): ‖(EuclideanSpace.proj i:X→L[ℝ]ℝ)‖≤range :=
    (Finset.single_le_sum (f:=fun j:Fin n ↦ ‖(EuclideanSpace.proj j:X→L[ℝ]ℝ)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hv)
  have A₀:=coeff ξ (freq.trans big)
  have one := fixed_evaluation op inside (smaller_width_order le_rfl (Nat.le_succ N) opP) q
  have realRows (i:Fin 2): ForcingJet N b Ω K (fun z ↦ conn i z (P z q))
      ((2:ℝ)^N*(H/(b:ℝ))*(‖q‖*A)) :=
    ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
      ContinuousLinearMap.norm_id_le (link i) one
  have joined : ForcingJet N b Ω K G (S₀/(b:ℝ)) := by
    refine (charged_signs (F:=fun i z ↦ conn i z (P z q)) op inside sign realRows).increase ?_
    calc
      _ = signsCost N*((2:ℝ)^N*H*A)*‖q‖/(b:ℝ) := by ring
      _ ≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (mul_nonneg nonnegL ha)) (norm_nonneg _)) hb.le
  exact (local_offset_jet op inside cvx center width 2 (read ξ)
      (fun i ↦ read (EuclideanSpace.proj i)) G A₀.1.smooth A₀.2
      (fun i ↦ (coeff _ (guide i)).1) joined f).increase (le_of_eq (by unfold S₀;ring))

#print axioms signed_offset_price
end CriticalEmbedding.Convergence.ReachedNormal
end
