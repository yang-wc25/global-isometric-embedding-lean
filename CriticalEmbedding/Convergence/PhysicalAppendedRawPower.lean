import CriticalEmbedding.Convergence.PhysicalAppendedRadialPair

/-! Count the unnormalized Haar costs *before* normalizing two
different selected-node windows. All four factors of the chosen bank's
local degree are charged upstream of the actual joint draw. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch07.Sublevel
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] mixedMarkHaar
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
namespace MeasuredCluster
open CriticalEmbedding.Convergence.FreshRegister

/-- Dimension and directional order must be paid for when choosing K.
This is a debit of the *second* actual raw pencil. -/
theorem joint_angular_power (n stage dim order : ℕ) (np : 0 < n) (K : ℝ) (hk : 0 ≤ K)
    (ho : 0 < order) (purchased : (12*(n:ℝ)+1+dim)*order ≤ K) :
    let par := physicalSamplingParameters n stage K hk
    (12*(n:ℝ)+1)*par.β ≤ par.η/2*(order:ℝ)⁻¹ - (dim:ℝ)*par.β := by
  intro par
  have npos : (0:ℝ) < n := by exact_mod_cast np
  have pos : 0 < feedbackSamplingDenominator n K := by
    unfold feedbackSamplingDenominator
    positivity
  have eq : feedbackSamplingDenominator n K*par.β = par.η := mul_div_cancel₀ _ pos.ne'
  have step : 2*K ≤ feedbackSamplingDenominator n K := by
    have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
    have big : (32+32*K)*(4*(n:ℝ)) ≤ feedbackSamplingDenominator n K := by
      unfold feedbackSamplingDenominator
      nlinarith only [hk]
    exact (show 2*K ≤ (32+32*K)*(4*(n:ℝ)) by nlinarith only [hk,nn]).trans big
  have op : (0:ℝ) < order := by exact_mod_cast ho
  rw [le_sub_iff_add_le,← div_eq_mul_inv,le_div_iff₀ op,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = (2*((12*(n:ℝ)+1+dim)*order))*par.β := by ring
    _ ≤ feedbackSamplingDenominator n K*par.β :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left purchased zero_le_two).trans step)
        par.beta_pos.le
    _ = _ := eq

theorem joint_angular_invoice {R h β η C power : ℝ} (dim order : ℕ) (rp : 0 < R)
    (hp : 0 < h) (small : h ≤ 1) (pos : 0 ≤ C)
    (enough : power ≤ η/2*(order:ℝ)⁻¹ - (dim:ℝ)*β) :
    ((R*h^β)^dim)⁻¹ * (C*(h^(η/2))^((order:ℝ)⁻¹)) ≤
      (R^dim)⁻¹*C*h^power := by
  calc
    _ = (R^dim)⁻¹*C*h^(η/2*(order:ℝ)⁻¹ - (dim:ℝ)*β) := by
      rw [Real.rpow_sub hp, mul_comm (dim:ℝ) β, Real.rpow_mul_natCast hp.le,
        ← Real.rpow_mul hp.le, mul_pow, _root_.mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small enough)
      (by positivity)

/-- The two angular masses really are measures on the selected unit
balls. Their complementary sheet products stay outside both summands. -/
private theorem joint_pair_invoice (μ ν : ℝ≥0∞) (hm : μ ≠ ⊤) (hn : ν ≠ ⊤)
    (A B F P : ℝ) (a : 0 ≤ A) (b : 0 ≤ B) (f : 0 ≤ F) (p : A*B ≤ P) :
    μ*(ENNReal.ofReal A * ENNReal.ofReal B)+(μ*ν)*ENNReal.ofReal F ≤
      ENNReal.ofReal (μ.toReal*P+μ.toReal*ν.toReal*F) := by
  have pp := (mul_nonneg a b).trans p
  rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg pp) (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm,
    ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm, ENNReal.ofReal_toReal hn,
    ←ENNReal.ofReal_mul a]
  exact add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal p) (bot_le : (0:ℝ≥0∞)≤μ)) le_rfl

variable (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)

theorem mixed_registered_power {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p₁ p₂ : ℕ} (arity : Fin p₁ → ℕ) (other : Fin p₂ → ℕ) (i₁ : Fin p₁) (i₂ : Fin p₂)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 (arity i₁)→StrongDual ℝ V) (v:NativeMarkSource 96 (other i₂)→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    {stage : ℕ} (cap : ℝ) (hk : 0 ≤ cap)
    (c₁ c₂ : ℝ) {h R κ gain : ℝ} (hp : 0<h) (small : h≤1)
    (radius : 0<R) (floor : 0<κ) (nonneg : 0≤gain)
    (first : 1≤|c₁|) (second : h^(2*fourthExitSlope stage)≤|c₂|)
    {C ε : ℝ} {order : ℕ} (pos : 0 ≤ C) (ho : 0 < order)
    (paid : (12*(Fintype.card I:ℝ)+1+finrank ℝ (NativeMarkSource 96 (other i₂)))*order ≤ cap) :
    let par := physicalSamplingParameters (Fintype.card I) stage cap hk
    h^(par.η/2)<ε →
    let k := arity i₁
    let l := other i₂
    let μ : Measure (NativeMarkSource 96 k) := volume
    let ν : Measure (NativeMarkSource 96 l) := volume
    let K := nativeSamplingUnitBall k
    let L₁ := nativeSamplingUnitBall l
    let p := fun ξ => (nativeRegisteredPencilMatrix j basis rows ξ).det
    let a := R*h^par.β
    let α := fun t:ℝ => 1+a*(t+1/2)
    let law₁ := compactMaterialHaar (mixedSheetBody drawing K) (mixedSheetLaw drawing μ)
    let law₂ := compactMaterialHaar (mixedSheetBody drawing L₁) (mixedSheetLaw drawing ν)
    let freq₁ := fun x : mixedSheetBody drawing K =>
      α (drawing k x.val).2 • u (drawing k x.val).1
    let freq₂ := fun y : mixedSheetBody drawing L₁ =>
      α (drawing l y.val).2 • v (drawing l y.val).1
    let C₀ := bivariateCoefficientLengthConstant (Fintype.card I) (1+R) (1+R)
    (∀Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀t:ℝ, 0<t → t<ε → ν {y∈L₁ | |Q (v y)| ≤ t} ≤
        ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 (other i₂)))⁻¹)*ENNReal.ofReal (C*t^((order:ℝ)⁻¹))) →
    (∀x∈K, 2*κ ≤ homogeneousCoefficientNorm
      ((LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) (u x)).toLinearMap₁₂).comp chart.toLinearMap)) →
    let dim := finrank ℝ (NativeMarkSource 96 l)
    let rest := (mixedClusterRest drawing arity i₁).toReal * (mixedClusterRest drawing other i₂).toReal
    let angleFee := rest * (μ.real K * ((R^dim)⁻¹*C))
    let radiusFee := rest * (μ.real K*ν.real L₁ *
      (R⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)))
    let u₀ := freq₁ ∘ mixedClusterSheet drawing arity i₁
    let v₀ := freq₂ ∘ mixedClusterSheet drawing other i₂
    Measurable u₀ ∧ Measurable v₀ ∧ ∀ shift : StrongDual ℝ V,
    ((mixedClusterHaar drawing arity).prod (mixedClusterHaar drawing other)).real
      {z | |p (shift+c₁ • u₀ z.1+c₂ • v₀ z.2)| ≤ gain*h^(par.η+4*fourthExitSlope stage)} ≤
      angleFee*h^((12*(Fintype.card I:ℝ)+1)*par.β) +
        radiusFee*h^(par.η/(4*(Fintype.card I:ℝ))-2*par.β) := by
  intro par tested k l μ ν K L₁ p a α law₁ law₂ freq₁ freq₂ C₀ quadratics normed
    dim rest angleFee radiusFee u₀ v₀
  have np : 0 < Fintype.card I := lt_of_lt_of_le (by decide : 0 < 2) two
  have ang := joint_angular_invoice dim order radius hp small pos
    (joint_angular_power (Fintype.card I) stage dim order np cap hk ho paid)
  let pow₁ := (12*(Fintype.card I:ℝ)+1)*par.β
  let pow₂ := par.η/(4*(Fintype.card I:ℝ))-2*par.β
  let H := (R^dim)⁻¹*C*h^pow₁
  let G := R⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)*h^pow₂
  have cp : 0 < C₀ := bivariateCoefficientLengthConstant_pos (Fintype.card I)
    (by linarith : 0 < 1+R) (by linarith : 0 < 1+R)
  have ap : 0 < a := mul_pos radius (Real.rpow_pos_of_pos hp _)
  have gn : 0 ≤ G := by unfold G; positivity
  have pn : 0 ≤ H := by unfold H; positivity
  have restn : 0 ≤ rest := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let fee : ℝ≥0 := ⟨μ.real K*H + μ.real K*ν.real L₁*G,
    add_nonneg (mul_nonneg measureReal_nonneg pn)
      (mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) gn)⟩
  let pair : ℝ≥0 := ⟨rest*(fee:ℝ),mul_nonneg restn fee.property⟩
  have bill := joint_pair_invoice (μ K) (ν L₁)
    (nativeSamplingUnitBall_compact k).measure_lt_top.ne
    (nativeSamplingUnitBall_compact l).measure_lt_top.ne
    ((a^dim)⁻¹) (C*(h^(par.η/2))^((order:ℝ)⁻¹)) G H (by positivity) (by positivity) gn ang
  have asFee : ENNReal.ofReal (μ.real K*H + μ.real K*ν.real L₁*G) = ↑fee :=
    @ENNReal.ofReal_coe_nnreal fee
  obtain ⟨h₁,h₂,bound⟩ := mixed_registered_radial_pair drawing arity other i₁ i₂
    j basis rows two u v hu hv chart par c₁ c₂ hp small radius floor nonneg first second tested
    fee pair quadratics normed (bill.trans_eq asFee) le_rfl
  refine ⟨h₁,h₂,fun shift => (bound shift).trans_eq ?_⟩
  change rest*(μ.real K*H+μ.real K*ν.real L₁*G) = angleFee*h^pow₁+radiusFee*h^pow₂
  dsimp only [angleFee,radiusFee,H,G]
  ring

#print axioms joint_angular_power
#print axioms joint_angular_invoice
#print axioms mixed_registered_power
end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
