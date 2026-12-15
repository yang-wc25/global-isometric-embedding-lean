import CriticalEmbedding.Feedback.FreshRadialGamma
import CriticalEmbedding.Feedback.FreshRadialCarrier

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
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
variable {σ : ℝ}

/-- The actual signed coframe, with weight on the raw derivative before
pullback. Costs involve the inverse coframe norm only once per derivative.
The exponent of b need not equal the order of the differentiated entry. -/
private theorem freshRadial_pulled_entry (W : X ≃L[ℝ] X)
    (M₁ : X → Matrix κ (Fin n) ℂ) (a : κ) (i : Fin n) (y : X)
    {P back b : ℝ} {h J : ℕ} (β : ℕ) (pn : 0 ≤ P) (bw : ‖W.symm.toContinuousLinearMap‖ ≤ back)
    (bn : 0 ≤ b) (order : h ≤ J)
    (actual : b^β*‖iteratedFDeriv ℝ h (fun t => M₁ t a i) (W.symm y)‖ ≤ P) :
    b^β*‖iteratedFDeriv ℝ h (fun t => sourceCoordinates W M₁ t a i) y‖ ≤ P*(max 1 back)^J := by
  have obs := inverse_coframe_entry_jet W M₁ (W.symm y) h a i
  rw [W.apply_symm_apply] at obs
  have cap := pow_le_pow_left₀ (norm_nonneg _) (bw.trans (le_max_right 1 back)) h
  have move := mul_le_mul_of_nonneg_left obs (pow_nonneg bn β)
  rw [←mul_assoc] at move
  exact move.trans (mul_le_mul actual (cap.trans (pow_le_pow_right₀ (le_max_left _ _) order))
    (by positivity) pn)

/-- Signed physical graph transport from weighted raw rows on one segment.
In the connection contribution the required power is exactly j+q if j>0
and q+1 otherwise, i.e. the derivative order plus one in both cases. -/
theorem freshRadial_weighted_segment
    (N : NormalMeanChart S k F e σ) {o : X}
    (c : KernelAtlasChart N.row (N.row o).ker o) (basis : Module.Basis κ ℝ (N.row o).ker)
    (G : X → Y) (J s : ℕ) (z x : X)
    (ξ : StrongDual ℝ X) (B : Matrix (Fin n) (Fin n) ℝ)
    (W : X ≃L[ℝ] X) {P back : ℝ} (bw : ‖W.symm.toContinuousLinearMap‖ ≤ back)
    (pn : 0 ≤ P) (d b : Pos) :
    let p := ((z, ξ), (fun i j => B i j))
    let test := nativeGraphRawMatrix N c basis G p
    let T₀ := (physicalStressArrays N.stress G (nativeGraphRows N c basis z) ξ).inCoframe W B
    let Y₀ := primaryNormalized 1 (W z) d (W x)
    (∀ τ ∈ Icc (0:ℝ) 1, ∀ (a : κ) (i : Fin n) (h : ℕ), h ≤ J+s →
      let y := z+τ • (x-z)
      (b:ℝ)^h*‖iteratedFDeriv ℝ (h+1) (fun u => test (.inl ()) u a i) y‖ ≤ P ∧
      (∀ l, (b:ℝ)^h*‖iteratedFDeriv ℝ h (fun u => test (.inr (.inr l)) u a i) y‖ ≤ P) ∧
      (b:ℝ)^(h+1)*‖iteratedFDeriv ℝ h (fun u => test (.inr (.inl ())) u a i) y‖ ≤ P) →
    T₀.Segment J s 1 (W z) Y₀ d b (P*(max 1 back)^(J+s+1)) := by
  intro p test T₀ Y₀ rows
  let y := fun t : ℝ => W z+(t*(d:ℝ)*(Real.sqrt (2*1))⁻¹) • Y₀
  have eq (t : ℝ) : W.symm (y t) = z+t • (x-z) := inverse_coframe_ray W z x d t
  refine ⟨?_,?_,?_⟩
  · intro j hj a i τ hτ q hq
    refine freshRadial_pulled_entry W (test (.inl ())) a i (y τ) (h:=j+1+q)
      (j+q) pn bw b.property.le (by omega) ?_
    rw [eq,show j+1+q=j+q+1 by omega]
    exact (rows τ hτ a i (j+q) (by omega)).1
  · intro j hj l a i τ hτ q hq
    refine freshRadial_pulled_entry W (test (.inr (.inr l))) a i (y τ) (h:=j+q)
      (j+q) pn bw b.property.le (by omega) ?_
    rw [eq]
    exact (rows τ hτ a i (j+q) (by omega)).2.1 l
  · intro j hj a i τ hτ q hq
    refine freshRadial_pulled_entry W (test (.inr (.inl ()))) a i (y τ) (h:=j-1+q)
      (max 1 j+q) pn bw b.property.le (by omega) ?_
    rw [eq,show max 1 j+q=j-1+q+1 by omega]
    exact (rows τ hτ a i (j-1+q) (by omega)).2.2


local notation "en" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "χn" => InnerProductSpace.toDual ℝ X

private theorem freshRadial_indexed
    (N : NormalMeanChart S k F e σ) (J : ℕ) (b : Pos) (U : Set X)
    {P : ℝ} (jet : WeightedJetBound J b U (fderiv ℝ (graphMaterialProjection N)) P)
    (h : ℕ) (hl : h ≤ J) (y : X) (hy : y ∈ U) (safe : y ∈ N.domain)
    (L₀ : (S →L[ℝ] S) →L[ℝ] ℂ) :
    (b:ℝ)^h * ‖iteratedFDeriv ℝ (h+1) (L₀ ∘ graphMaterialProjection N) y‖ ≤ ‖L₀‖ * P := by
  have smooth : ContDiffAt ℝ (h+1 : ℕ) (graphMaterialProjection N) y :=
    ((nativeKernelProjector_smooth N).contDiffAt (N.openDomain.mem_nhds safe)).of_le (by simp)
  have hjet := jet.2 h hl y hy
  rw [norm_iteratedFDeriv_fderiv] at hjet
  rw [L₀.iteratedFDeriv_comp_left smooth le_rfl]
  calc
    _ ≤ (b:ℝ)^h * (‖L₀‖ * ‖iteratedFDeriv ℝ (h+1) (graphMaterialProjection N) y‖) :=
      mul_le_mul_of_nonneg_left (L₀.norm_compContinuousMultilinearMap_le _)
        (pow_nonneg b.property.le _)
    _ = ‖L₀‖*((b:ℝ)^h * ‖iteratedFDeriv ℝ (h+1) (graphMaterialProjection N) y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hjet (norm_nonneg L₀)

private theorem freshRadial_weighted_actions
    (N : NormalMeanChart S k F e σ) (G : X → Y) (J : ℕ) (b : Pos) (U : Set X)
    (sub : U ⊆ N.domain) (A P H : ℝ)
    (proj : WeightedJetBound J b U (graphMaterialProjection N) P)
    (diff : WeightedJetBound J b U (fderiv ℝ (graphMaterialProjection N)) P)
    (conn : ∀ i, ForcingJet J b N.domain U
      ((b:ℝ) • homogeneousStress N.stress G (fun _ => en i)) H)
    (u : S) (ua : ‖u‖ ≤ A) (h : ℕ) (hl : h ≤ J) (y : X) (hy : y ∈ U) :
    let row := fun z => graphMaterialProjection N z u
    (∀ L₀ : S →L[ℝ] ℂ,
      (b:ℝ)^h*‖iteratedFDeriv ℝ (h+1) (L₀ ∘ row) y‖ ≤ ‖L₀‖*(A*P) ∧
      (b:ℝ)^h*‖iteratedFDeriv ℝ h (L₀ ∘ row) y‖ ≤ ‖L₀‖*(A*P)) ∧
    ∀ i, (b:ℝ)^(h+1)*‖iteratedFDeriv ℝ h
      (fun z => (homogeneousStress N.stress G (fun _ => en i) z (row z):ℂ)) y‖ ≤
      (2:ℝ)^J*H*(A*P) := by
  intro row
  let read : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S u
  have hread : ‖read‖ ≤ A :=
    (read.opNorm_le_bound (norm_nonneg u) (fun g => (g.le_opNorm u).trans_eq (mul_comm _ _))).trans ua
  have smooth := nativeKernelProjector_smooth N
  have operator : ForcingJet J b N.domain U (graphMaterialProjection N) P :=
    ⟨smooth,smooth.of_le (by simp),proj⟩
  have point : ForcingJet J b N.domain U row (A*P) :=
    (ForcingJet.linear N.openDomain sub read operator).increase
      (mul_le_mul_of_nonneg_right hread proj.1)
  constructor
  · intro L₀
    constructor
    · refine (freshRadial_indexed N J b U diff h hl y hy (sub hy) (L₀.comp read)).trans ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((L₀.opNorm_comp_le read).trans (mul_le_mul_of_nonneg_left hread (norm_nonneg _))) proj.1
    · exact (ForcingJet.linear N.openDomain sub L₀ point).budget.2.2 h hl y hy
  · intro i
    have real := ForcingJet.bilinear N.openDomain sub
      (ContinuousLinearMap.id ℝ (StrongDual ℝ S)) ContinuousLinearMap.norm_id_le (conn i) point
    have emb : ‖Complex.ofRealCLM‖ ≤ 1 :=
      Complex.ofRealCLM.opNorm_le_bound zero_le_one (fun u => by
        change ‖(u:ℂ)‖ ≤ (1:ℝ)*‖u‖
        rw [Complex.norm_real,one_mul])
    let f := fun z => (homogeneousStress N.stress G (fun _ => en i) z (row z):ℂ)
    have cost : ForcingJet J b N.domain U ((b:ℝ) • f) ((2:ℝ)^J*H*(A*P)) := by
      refine ForcingJet.congr N.openDomain sub
        ((ForcingJet.linear N.openDomain sub Complex.ofRealCLM real).increase
          (mul_le_of_le_one_left real.budget.2.1 emb)) ?_
      intro z _
      change (b:ℝ) • ((homogeneousStress N.stress G (fun _ => en i) z (row z):ℝ):ℂ) =
        (((b:ℝ) * homogeneousStress N.stress G (fun _ => en i) z (row z):ℝ):ℂ)
      rw [Complex.real_smul,Complex.ofReal_mul]
    have seen := cost.budget.2.2 h hl y hy
    have raw : ContDiffOn ℝ ∞ f N.domain := by
      have g := cost.smooth.const_smul ((b:ℝ)⁻¹)
      simpa only [Pi.smul_apply,inv_smul_smul₀ b.property.ne'] using g
    have smoothF : ContDiffAt ℝ h f y := (raw.contDiffAt (N.openDomain.mem_nhds (sub hy))).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply smoothF,norm_smul,Real.norm_eq_abs,abs_of_pos b.property,
      ←mul_assoc,←pow_succ] at seen
    exact seen

/-- One chart, one ray.  In the principal variation the width buys all
but the first derivative.  The connection is allowed the reciprocal-width
loss already offset by the transport grade. -/
theorem freshRadial_transport
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (freq : Set (StrongDual ℝ X)) (mat : Set (Fin n → Fin n → ℝ))
    (cf : IsCompact freq) (cm : IsCompact mat) (back P H A : ℝ)
    (pn : 0 ≤ P) (hn : 0 ≤ H) (an : 0 ≤ A) (J s : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ), N.stress=j →
      ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o)
        (basis : Module.Basis κ ℝ (N.row o).ker) (G : X → Y)
        (z x : X) (U : Set X), U ⊆ N.domain →
      (∀ τ ∈ Icc (0:ℝ) 1, z+τ • (x-z) ∈ U) →
      (∀ a, ‖c.inclusion z (basis a)‖ ≤ A) →
      ∀ ξ ∈ freq, ∀ (B : Matrix (Fin n) (Fin n) ℝ), (fun l t => B l t) ∈ mat →
      ∀ W : X ≃L[ℝ] X, ‖W.symm.toContinuousLinearMap‖ ≤ back →
      ∀ (d b : Pos),
      WeightedJetBound (J+s) b U (graphMaterialProjection N) P →
      WeightedJetBound (J+s) b U (fderiv ℝ (graphMaterialProjection N)) P →
      (∀ i, ForcingJet (J+s) b N.domain U
        ((b:ℝ) • homogeneousStress N.stress G (fun _ => en i)) H) →
      let T₀ := (physicalStressArrays N.stress G (nativeGraphRows N c basis z) ξ).inCoframe W B
      T₀.Segment J s 1 (W z) (primaryNormalized 1 (W z) d (W x)) d b C := by
  obtain ⟨L₀,lp,principal⟩ := freshRadial_symbol_prices j freq mat cf cm back
  let C₀ := (L₀+(2:ℝ)^(J+s)*H)*(A*P)
  have cn : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨C₀*(max 1 back)^(J+s+1),by positivity,?_⟩
  intro F e σ N stress o c basis G z x U sub seg inc ξ hξ B hb W bw d b proj diff conn T₀
  subst j
  obtain ⟨core,dirs⟩ := principal ξ hξ B hb W bw
  refine freshRadial_weighted_segment N c basis G J s z x ξ B W bw cn d b ?_
  intro τ ht a i h hl y
  let u := c.inclusion z (basis a)
  let row := fun v => graphMaterialProjection N v u
  obtain ⟨read,connection⟩ := freshRadial_weighted_actions N G (J+s) b U sub
    A P H proj diff conn u (inc a) h hl y (seg τ ht)
  have absorb (q : ℝ) (h : q ≤ L₀) : q*(A*P) ≤ C₀ :=
    mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_right (by positivity)))
      (mul_nonneg an pn)
  refine ⟨?_,?_,?_⟩
  · let R := Complex.I • freshRadial_entry N.stress ξ i
    have paid : ‖R‖ ≤ L₀ := (le_mul_of_one_le_right (norm_nonneg R)
      (le_max_left (1:ℝ) ‖W.symm.toContinuousLinearMap‖)).trans (core i)
    exact (read R).1.trans (absorb _ paid)
  · intro l
    let Lr := fun t => freshRadial_entry N.stress (χn (en t)) i
    let R := ∑ t, (B l t:ℂ) • Lr t
    have price : ‖R‖ ≤ L₀ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun t =>
        |B l t| * ‖Lr t‖) (fun t _ => ?_)).trans (dirs l i))
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    change (b:ℝ)^h * ‖iteratedFDeriv ℝ h
      (fun v => ∑ t, (B l t:ℂ) * Lr t (row v)) y‖ ≤ C₀
    have eq : (fun v => ∑ t, (B l t:ℂ) * Lr t (row v)) = R ∘ row := by
      funext v
      simp only [Function.comp_apply,R,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [eq]
    exact (read R).2.trans (absorb _ price)
  · exact (connection i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left lp) (mul_nonneg an pn))

/-- The material carrier pays no reciprocal installation slope: a
lower bound on the normalized tangent and a weighted jet on the same
tangent suffice for the connection. The column history is not assumed
here. -/
theorem freshRadial_transport_of_derivative
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (freq : Set (StrongDual ℝ X)) (mat : Set (Fin n → Fin n → ℝ))
    (cf : IsCompact freq) (cm : IsCompact mat) (back P A L₁ ρ : ℝ)
    (pn : 0 ≤ P) (an : 0 ≤ A) (rp : 0 < ρ) (J s : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
      (N : NormalMeanChart S k F e σ), N.stress=j →
      ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o)
        (basis : Module.Basis κ ℝ (N.row o).ker)
        (z x : X) (U : Set X), U ⊆ N.domain →
      (∀ τ ∈ Icc (0:ℝ) 1, z+τ • (x-z) ∈ U) →
      (∀ a, ‖c.inclusion z (basis a)‖ ≤ A) →
      ∀ ξ ∈ freq, ∀ (B : Matrix (Fin n) (Fin n) ℝ), (fun l t => B l t) ∈ mat →
      ∀ W : X ≃L[ℝ] X, ‖W.symm.toContinuousLinearMap‖ ≤ back →
      ∀ (d b : Pos),
      WeightedJetBound (J+s) b U (graphMaterialProjection N) P →
      WeightedJetBound (J+s) b U (fderiv ℝ (graphMaterialProjection N)) P →
      let G := F ∘ (e.symm : X → M)
      ∀ scale : ℝ, scale ≠ 0 →
      (∀ y ∈ N.domain, Injective (fderiv ℝ G y)) →
      (∀ y ∈ U, ∀ v : X, ρ*‖v‖ ≤ ‖scale • fderiv ℝ G y v‖) →
      ForcingJet (J+s+1) b N.domain U (scale • fderiv ℝ G) L₁ →
      let T₀ := (physicalStressArrays N.stress G (nativeGraphRows N c basis z) ξ).inCoframe W B
      T₀.Segment J s 1 (W z) (primaryNormalized 1 (W z) d (W x)) d b C := by
  obtain ⟨H,hn,charge⟩ := freshRadial_gamma_sector j (J+s) L₁ ρ rp
  obtain ⟨C,cn,move⟩ := freshRadial_transport (M:=M) (k:=k) (κ:=κ) j freq mat cf cm
    back P H A pn hn an J s
  refine ⟨C,cn,?_⟩
  intro F e σ N eq o c basis z x U sub seg inc ξ hξ B mat' W bw d b proj diff G scale live
    imm floor price
  subst j
  exact move N rfl c basis G z x U sub seg inc ξ hξ B mat' W bw d b proj diff
    (charge b N.domain U G scale live N.openDomain sub imm floor price)

#print axioms freshRadial_transport_of_derivative
#print axioms freshRadial_weighted_segment
#print axioms freshRadial_transport
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
