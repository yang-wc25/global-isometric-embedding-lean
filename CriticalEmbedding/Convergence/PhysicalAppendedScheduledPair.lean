import CriticalEmbedding.Convergence.PhysicalAppendedRawPower

/-! Simultaneous two-schedule events use the same h, R, and original
cluster laws. Normalize BOTH nonzero coefficients by the common band
floor, including the arbitrary shift. The degree of the actual matrix
determinant pays for this normalization exactly once. -/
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

/-- The original early cap buys both powers. No geometric thickness
is used up by changing the reference of the frozen pencil. -/
theorem scheduled_power (n stage dim order : ℕ) (np : 0 < n) (K : ℝ) (hk : 0 ≤ K)
    (ho : 0 < order) (purchased : (12*(n:ℝ)+1+dim)*order ≤ K) :
    let par := physicalSamplingParameters n stage K hk
    0 < par.η-4*par.β ∧
    (12*(n:ℝ)+1)*par.β ≤ par.η/2*(order:ℝ)⁻¹ - (dim:ℝ)*par.β ∧
    (12*(n:ℝ)+1)*par.β ≤ par.η/(4*(n:ℝ)) - 2*par.β := by
  intro par
  have rad := mixed_radial_reserve n stage np K hk
  change (30+32*K)*par.β ≤ par.η/(4*(n:ℝ))-2*par.β at rad
  have one : (1:ℝ) ≤ order := by exact_mod_cast (show 1 ≤ order from ho)
  have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
  have bet := par.beta_pos
  have big : 12*(n:ℝ)+1 ≤ K := by
    apply le_trans _ purchased
    exact (le_add_of_nonneg_right (Nat.cast_nonneg dim)).trans
      (le_mul_of_one_le_right (by positivity) one)
  have enough : (12*(n:ℝ)+1)*par.β ≤ par.η/(4*(n:ℝ)) - 2*par.β :=
    (mul_le_mul_of_nonneg_right (by linarith : 12*(n:ℝ)+1 ≤ 30+32*K) bet.le).trans rad
  refine ⟨?_,joint_angular_power n stage dim order np K hk ho purchased,enough⟩
  have two : 2*par.β ≤ par.η/(4*(n:ℝ)) := by
    have positive : 0 < (12*(n:ℝ)+1)*par.β := by positivity
    linarith
  have pin := (le_div_iff₀ (by positivity : (0:ℝ) < 4*n)).mp two
  nlinarith only [pin,nn,bet,mul_le_mul_of_nonneg_right nn bet.le]
#print axioms scheduled_power

private theorem scheduled_ratio {h e β wave : ℝ} {m : ℤ} (hp : 0<h)
    (used : m ≠ 0) (lower : h^(e+2*β) ≤ wave) (upper : wave ≤ h^e) :
    1 ≤ |(h^(2*β))⁻¹ * ((m:ℝ)*(h^(e+2*β)/wave))| := by
  have coeff : 1 ≤ |(m:ℝ)| := by
    rcases lt_or_gt_of_ne used with neg | pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      exact_mod_cast (show 1 ≤ -m by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show 1 ≤ m by omega)
  have scale := Real.rpow_pos_of_pos hp (2*β)
  have rp := Real.rpow_pos_of_pos hp (e+2*β)
  have wp := rp.trans_le lower
  have fraction := div_pos rp wp
  rw [abs_mul,abs_of_pos (inv_pos.mpr scale),abs_mul,abs_of_pos fraction,
    le_inv_mul_iff₀ scale,mul_one]
  apply le_trans _ (le_mul_of_one_le_left fraction.le coeff)
  rw [le_div_iff₀ wp,Real.rpow_add hp,mul_comm]
  exact mul_le_mul_of_nonneg_right upper scale.le

theorem scheduled_floor {V S I : Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S)
    {stage : ℕ} (par : PhysicalFeedbackParameters (Fintype.card I) stage)
    {h : ℝ} (hp : 0<h) (gain : ℝ) (ξ : StrongDual ℝ V) :
    let p := fun u => (nativeRegisteredPencilMatrix j basis rows u).det
    |p ξ| ≤ gain*h^par.detLoss ↔ |p ((h^(2*par.β))⁻¹ • ξ)| ≤ gain*h^par.η := by
  intro p
  let s := h^(2*par.β)
  have sp : 0 < s := Real.rpow_pos_of_pos hp _
  have law (u : StrongDual ℝ V) : p (s • u) = s^(Fintype.card I) * p u := by
    have linear : nativeRegisteredPencilMatrix j basis rows (s • u) =
        s • nativeRegisteredPencilMatrix j basis rows u := by
      apply Matrix.ext
      intro i k
      rfl
    dsimp only [p]
    rw [linear,Matrix.det_smul]
  have value := law (s⁻¹ • ξ)
  rw [smul_smul,mul_inv_cancel₀ sp.ne',one_smul] at value
  have thresh : gain*h^par.detLoss = s^(Fintype.card I)*(gain*h^par.η) := by
    unfold PhysicalFeedbackParameters.detLoss
    dsimp only [s]
    rw [Real.rpow_add hp,←Real.rpow_mul_natCast hp.le,
      show 2*(Fintype.card I:ℝ)*par.β = (2*par.β)*(Fintype.card I:ℝ) by ring]
    ring
  rw [value,abs_mul,abs_of_pos (pow_pos sp _),thresh,mul_le_mul_iff_right₀ (pow_pos sp _)]
#print axioms scheduled_floor

private theorem scheduled_invoice (μ ν : ℝ≥0∞) (hm : μ ≠ ⊤) (hn : ν ≠ ⊤)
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

/-- One event on two different retained factors. Both clocks are
read at the reference of the two original band schedules; no count
or independence assertion about different words is needed here. -/
theorem scheduled_reference_pair {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p₁ p₂ : ℕ} (arity : Fin p₁ → ℕ) (other : Fin p₂ → ℕ) (i₁ : Fin p₁) (i₂ : Fin p₂)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 (arity i₁)→StrongDual ℝ V) (v:NativeMarkSource 96 (other i₂)→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    {stage : ℕ} (cap : ℝ) (hk : 0 ≤ cap)
    (wave₁ wave₂ : ℝ) (m₁ m₂ : ℤ) (nz₁ : m₁ ≠ 0) (nz₂ : m₂ ≠ 0)
    {h R κ gain : ℝ} (hp : 0<h) (small : h≤1)
    (radius : 0<R) (floor : 0<κ) (nonneg : 0≤gain)
    {C ε : ℝ} {order : ℕ} (pos : 0 ≤ C) (ho : 0 < order)
    (paid : (12*(Fintype.card I:ℝ)+1+finrank ℝ (NativeMarkSource 96 (other i₂)))*order ≤ cap) :
    let par := physicalSamplingParameters (Fintype.card I) stage cap hk
    let ref := h^(blockExponent stage+2*par.β)
    ref ≤ wave₁ → wave₁ ≤ h^(blockExponent stage) →
    ref ≤ wave₂ → wave₂ ≤ h^(blockExponent stage) →
    let c₁ := (m₁:ℝ)*(ref / wave₁)
    let c₂ := (m₂:ℝ)*(ref / wave₂)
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
      {z | |p (shift+c₁ • u₀ z.1+c₂ • v₀ z.2)| ≤ gain*h^par.detLoss} ≤
      angleFee*h^((12*(Fintype.card I:ℝ)+1)*par.β) +
        radiusFee*h^(par.η/(4*(Fintype.card I:ℝ))-2*par.β) := by
  intro par ref low₁ high₁ low₂ high₂ c₁ c₂ tested k l μ ν K L₁ p a α law₁ law₂ freq₁ freq₂ C₀ quadratics normed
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
  have bill := scheduled_invoice (μ K) (ν L₁)
    (nativeSamplingUnitBall_compact k).measure_lt_top.ne
    (nativeSamplingUnitBall_compact l).measure_lt_top.ne
    ((a^dim)⁻¹) (C*(h^(par.η/2))^((order:ℝ)⁻¹)) G H (by positivity) (by positivity) gn ang
  have asFee : ENNReal.ofReal (μ.real K*H + μ.real K*ν.real L₁*G) = ↑fee :=
    @ENNReal.ofReal_coe_nnreal fee
  have mf : Measurable freq₁ := by
    have coord : Measurable (fun x : mixedSheetBody drawing K => drawing k x.val) :=
      (drawing k).continuous.measurable.comp measurable_subtype_coe
    exact ((show Measurable α by dsimp only [α]; fun_prop).comp
      (measurable_snd.comp coord)).smul (hu.comp (measurable_fst.comp coord))
  have mg : Measurable freq₂ := by
    have coord : Measurable (fun x : mixedSheetBody drawing L₁ => drawing l x.val) :=
      (drawing l).continuous.measurable.comp measurable_subtype_coe
    exact ((show Measurable α by dsimp only [α]; fun_prop).comp
      (measurable_snd.comp coord)).smul (hv.comp (measurable_fst.comp coord))
  refine ⟨mf.comp (mixedClusterSheet_continuous drawing arity i₁).measurable,
    mg.comp (mixedClusterSheet_continuous drawing other i₂).measurable,?_⟩
  intro shift
  let b := (h^(2*par.β))⁻¹
  have first : 1 ≤ |b*c₁| := scheduled_ratio (e:=blockExponent stage) (β:=par.β) hp nz₁ low₁ high₁
  have second : 1 ≤ |b*c₂| := scheduled_ratio (e:=blockExponent stage) (β:=par.β) hp nz₂ low₂ high₂
  have top : a ≤ R := mul_le_of_le_one_right radius.le
    (Real.rpow_le_one hp.le small par.beta_pos.le)
  have bound := mixed_sheet_haar_bound drawing μ ν K L₁
    (nativeSamplingUnitBall_compact k) (nativeSamplingUnitBall_compact l)
    j basis rows two u v hu hv chart (b • shift) (b*c₁) (b*c₂) hp
    one_pos ap top floor nonneg first second tested quadratics normed
  have settle : G =
      a⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)*h^(par.η/(4*(Fintype.card I:ℝ))) := by
    dsimp only [a,G,pow₂]
    rw [Real.rpow_sub hp, show 2*par.β = par.β*(2:ℕ) by push_cast; ring,
      Real.rpow_mul_natCast hp.le]
    simp only [_root_.mul_inv_rev, mul_pow, ← inv_pow, div_eq_mul_inv]
    ring
  have invoice := bill.trans_eq asFee
  rw [settle] at invoice
  let E₀ : Set (mixedSheetBody drawing K × mixedSheetBody drawing L₁) :=
    {z | |p (shift+c₁ • freq₁ z.1+c₂ • freq₂ z.2)| ≤ gain*h^par.detLoss}
  have eq : E₀ = {z : mixedSheetBody drawing K × mixedSheetBody drawing L₁ |
        let x := drawing k z.1.val
        let y := drawing l z.2.val
        |p (b • shift+(α x.2*(b*c₁)) • u x.1+(α y.2*(b*c₂)) • v y.1)| ≤
          gain*(1:ℝ)^2*h^par.η} := by
    have rotate (c t : ℝ) (ξ : StrongDual ℝ V) : b • c • t • ξ = (t*(b*c)) • ξ := by
      rw [smul_smul,smul_smul,show b*c*t = t*(b*c) by ring]
    ext z
    simp only [E₀,Set.mem_setOf_eq,one_pow,mul_one]
    refine (scheduled_floor j basis rows par hp gain (shift+c₁ • freq₁ z.1+c₂ • freq₂ z.2)).trans ?_
    change |p (b • (shift + c₁ • freq₁ z.1 + c₂ • freq₂ z.2))| ≤ gain*h^par.η ↔ _
    simp only [smul_add,freq₁,freq₂,rotate]
  have raw : (law₁.prod law₂).real E₀ ≤ (fee:ℝ) := by
    rw [eq]
    simpa only [measureReal_def,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (bound.trans invoice)
  refine (mixed_cluster_pair_price drawing arity other i₁ i₂ E₀).trans
    ((mul_le_mul_of_nonneg_left raw restn).trans_eq ?_)
  change rest*(μ.real K*H+μ.real K*ν.real L₁*G) = angleFee*h^pow₁+radiusFee*h^pow₂
  dsimp only [angleFee,radiusFee,H,G]
  ring
#print axioms scheduled_reference_pair

/-- 'extra' is prepaid in the directional inequality only. The measured raw space,
pencil dimension and law still have their original size. -/
theorem scheduled_power_extra (n stage dim order extra : ℕ)
    (np:0<n) (K:ℝ) (hk:0≤K) (ho:0<order)
    (purchased:(12*(n:ℝ)+1+extra+dim)*order≤K) :
    let par:=physicalSamplingParameters n stage K hk
    0<par.η-4*par.β ∧
    (12*(n:ℝ)+1+extra)*par.β ≤ par.η/2*(order:ℝ)⁻¹-(dim:ℝ)*par.β ∧
    (12*(n:ℝ)+1+extra)*par.β ≤ par.η/(4*(n:ℝ))-2*par.β := by
  intro par
  have paid : (12*(n:ℝ)+1+↑(extra+dim:ℕ))*order≤K := by
    simpa only [Nat.cast_add,add_assoc] using purchased
  obtain ⟨spacing,ang,_⟩ := scheduled_power n stage (extra+dim) order np K hk ho paid
  have rad := mixed_radial_reserve n stage np K hk
  change (30+32*K)*par.β ≤ par.η/(4*(n:ℝ))-2*par.β at rad
  have one : (1:ℝ)≤order := by exact_mod_cast (show 1 ≤ order from ho)
  have enough : 12*(n:ℝ)+1+extra ≤ K :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) dim)).trans
      ((le_mul_of_one_le_right (by positivity) one).trans purchased)
  refine ⟨spacing,?_,?_⟩
  · rw [Nat.cast_add] at ang
    linarith only [ang]
  · exact (mul_le_mul_of_nonneg_right
      (show 12*(n:ℝ)+1+extra≤30+32*K by linarith only [enough,hk]) par.beta_pos.le).trans rad
#print axioms scheduled_power_extra

/-- Width affects visibility only. The witness is not used as the paid sampler. -/
theorem scheduled_extra_geometry {n stage : ℕ} (np : 0<n)
    (par:PhysicalFeedbackParameters n stage) (A:ℕ) (ha:1≤A)
    (pitch:128*(A:ℝ)*par.β≤par.η)
    (full:128*(12*(n:ℝ)+1+↑(4*n*(A-1):ℕ))*par.β≤par.η) :
    let N:=4*n*(A-1)
    let γ:=(A:ℝ)*par.β
    (12*(n:ℝ)+1+N)*par.β<par.η-par.β ∧
    γ≤blockExponent stage/8192 ∧ 2*(n:ℝ)*γ<par.η ∧
    ∃geo:PhysicalFeedbackParameters n stage,
      geo.β=γ ∧ geo.η=par.η-2*(n:ℝ)*(γ-par.β) ∧ geo.detLoss=par.detLoss := by
  intro N γ
  have ap : (1:ℝ)≤A := by exact_mod_cast ha
  have bp := par.beta_pos
  have γp : 0<γ := mul_pos (zero_lt_one.trans_le ap) bp
  have γb : par.β≤γ := le_mul_of_one_le_left bp.le ap
  have γsmall : γ≤blockExponent stage/8192 := by
    have cap := par.determinant_loss
    unfold physicalFeedbackMargin at cap
    dsimp only [γ]
    have po : 0<2*(n:ℝ)*par.β := by positivity
    linarith only [cap,pitch,po,blockExponent_pos stage]
  have coarse : 128*(12*(n:ℝ)+1+N)*par.β≤par.η := full
  have lower : par.β ≤ (12*(n:ℝ)+1+N)*par.β :=
    le_mul_of_one_le_left bp.le (by linarith only [Nat.cast_nonneg (α:=ℝ) N, Nat.cast_nonneg (α:=ℝ) n])
  have wide : (12*(n:ℝ)+1+N)*par.β<par.η-par.β := by linarith only [coarse,lower,bp]
  have diff : 2*(n:ℝ)*γ < par.η := by
    have key : 2*(n:ℝ)*A ≤ 12*(n:ℝ)+1+N := by
      dsimp only [N]
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub ha,Nat.cast_one]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) n,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) A)]
    dsimp only [γ]
    linarith only [mul_le_mul_of_nonneg_right key bp.le,wide,bp]
  have cost : par.η-2*(n:ℝ)*(γ-par.β)+2*n*γ=par.detLoss := by
    unfold PhysicalFeedbackParameters.detLoss
    ring
  have ep : 0<par.η-2*(n:ℝ)*(γ-par.β) := by
    linarith only [diff,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) bp.le]
  exact ⟨wide,γsmall,diff,
    ⟨γ,par.η-2*(n:ℝ)*(γ-par.β),γp,ep,by linarith only [γsmall],
      cost.le.trans par.determinant_loss⟩,rfl,rfl,cost⟩
#print axioms scheduled_extra_geometry

/-- The same raw pair at an expanded visibility budget. For G >= 1, prepay
extra = 4*n*(G-1) and (12*n+1+extra+dim)*order before choosing the sampler.
Only the overlap exponent uses G*par.β. Both waves, the beam radius, the
normalizing reference and the two original compact Haar laws stay unchanged. -/
theorem scheduled_reference_pair_extra {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p₁ p₂ : ℕ} (arity : Fin p₁ → ℕ) (other : Fin p₂ → ℕ) (i₁ : Fin p₁) (i₂ : Fin p₂)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 (arity i₁)→StrongDual ℝ V) (v:NativeMarkSource 96 (other i₂)→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    {stage : ℕ} (extra:ℕ) (cap : ℝ) (hk : 0 ≤ cap)
    (wave₁ wave₂ : ℝ) (m₁ m₂ : ℤ) (nz₁ : m₁ ≠ 0) (nz₂ : m₂ ≠ 0)
    {h R κ gain : ℝ} (hp : 0<h) (small : h≤1)
    (radius : 0<R) (floor : 0<κ) (nonneg : 0≤gain)
    {C ε : ℝ} {order : ℕ} (pos : 0 ≤ C) (ho : 0 < order)
    (paid : (12*(Fintype.card I:ℝ)+1+extra+finrank ℝ (NativeMarkSource 96 (other i₂)))*order ≤ cap) :
    let par := physicalSamplingParameters (Fintype.card I) stage cap hk
    let ref := h^(blockExponent stage+2*par.β)
    ref ≤ wave₁ → wave₁ ≤ h^(blockExponent stage) →
    ref ≤ wave₂ → wave₂ ≤ h^(blockExponent stage) →
    let c₁ := (m₁:ℝ)*(ref / wave₁)
    let c₂ := (m₂:ℝ)*(ref / wave₂)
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
      {z | |p (shift+c₁ • u₀ z.1+c₂ • v₀ z.2)| ≤ gain*h^par.detLoss} ≤
      angleFee*h^((12*(Fintype.card I:ℝ)+1+extra)*par.β) +
        radiusFee*h^(par.η/(4*(Fintype.card I:ℝ))-2*par.β) := by
  intro par ref low₁ high₁ low₂ high₂ c₁ c₂ tested k l μ ν K L₁ p a α law₁ law₂ freq₁ freq₂ C₀ quadratics normed
    dim rest angleFee radiusFee u₀ v₀
  have np : 0 < Fintype.card I := lt_of_lt_of_le (by decide : 0 < 2) two
  have ang := joint_angular_invoice dim order radius hp small pos
    (scheduled_power_extra (Fintype.card I) stage dim order extra np cap hk ho paid).2.1
  let pow₁ := (12*(Fintype.card I:ℝ)+1+extra)*par.β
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
  have bill := scheduled_invoice (μ K) (ν L₁)
    (nativeSamplingUnitBall_compact k).measure_lt_top.ne
    (nativeSamplingUnitBall_compact l).measure_lt_top.ne
    ((a^dim)⁻¹) (C*(h^(par.η/2))^((order:ℝ)⁻¹)) G H (by positivity) (by positivity) gn ang
  have asFee : ENNReal.ofReal (μ.real K*H + μ.real K*ν.real L₁*G) = ↑fee :=
    @ENNReal.ofReal_coe_nnreal fee
  have mf : Measurable freq₁ := by
    have coord : Measurable (fun x : mixedSheetBody drawing K => drawing k x.val) :=
      (drawing k).continuous.measurable.comp measurable_subtype_coe
    exact ((show Measurable α by dsimp only [α]; fun_prop).comp
      (measurable_snd.comp coord)).smul (hu.comp (measurable_fst.comp coord))
  have mg : Measurable freq₂ := by
    have coord : Measurable (fun x : mixedSheetBody drawing L₁ => drawing l x.val) :=
      (drawing l).continuous.measurable.comp measurable_subtype_coe
    exact ((show Measurable α by dsimp only [α]; fun_prop).comp
      (measurable_snd.comp coord)).smul (hv.comp (measurable_fst.comp coord))
  refine ⟨mf.comp (mixedClusterSheet_continuous drawing arity i₁).measurable,
    mg.comp (mixedClusterSheet_continuous drawing other i₂).measurable,?_⟩
  intro shift
  let b := (h^(2*par.β))⁻¹
  have first : 1 ≤ |b*c₁| := scheduled_ratio (e:=blockExponent stage) (β:=par.β) hp nz₁ low₁ high₁
  have second : 1 ≤ |b*c₂| := scheduled_ratio (e:=blockExponent stage) (β:=par.β) hp nz₂ low₂ high₂
  have top : a ≤ R := mul_le_of_le_one_right radius.le
    (Real.rpow_le_one hp.le small par.beta_pos.le)
  have bound := mixed_sheet_haar_bound drawing μ ν K L₁
    (nativeSamplingUnitBall_compact k) (nativeSamplingUnitBall_compact l)
    j basis rows two u v hu hv chart (b • shift) (b*c₁) (b*c₂) hp
    one_pos ap top floor nonneg first second tested quadratics normed
  have settle : G =
      a⁻¹^2*(C₀*gain/κ)^(((2*Fintype.card I:ℕ):ℝ)⁻¹)*h^(par.η/(4*(Fintype.card I:ℝ))) := by
    dsimp only [a,G,pow₂]
    rw [Real.rpow_sub hp, show 2*par.β = par.β*(2:ℕ) by push_cast; ring,
      Real.rpow_mul_natCast hp.le]
    simp only [_root_.mul_inv_rev, mul_pow, ← inv_pow, div_eq_mul_inv]
    ring
  have invoice := bill.trans_eq asFee
  rw [settle] at invoice
  let E₀ : Set (mixedSheetBody drawing K × mixedSheetBody drawing L₁) :=
    {z | |p (shift+c₁ • freq₁ z.1+c₂ • freq₂ z.2)| ≤ gain*h^par.detLoss}
  have eq : E₀ = {z : mixedSheetBody drawing K × mixedSheetBody drawing L₁ |
        let x := drawing k z.1.val
        let y := drawing l z.2.val
        |p (b • shift+(α x.2*(b*c₁)) • u x.1+(α y.2*(b*c₂)) • v y.1)| ≤
          gain*(1:ℝ)^2*h^par.η} := by
    have rotate (c t : ℝ) (ξ : StrongDual ℝ V) : b • c • t • ξ = (t*(b*c)) • ξ := by
      rw [smul_smul,smul_smul,show b*c*t = t*(b*c) by ring]
    ext z
    simp only [E₀,Set.mem_setOf_eq,one_pow,mul_one]
    refine (scheduled_floor j basis rows par hp gain (shift+c₁ • freq₁ z.1+c₂ • freq₂ z.2)).trans ?_
    change |p (b • (shift + c₁ • freq₁ z.1 + c₂ • freq₂ z.2))| ≤ gain*h^par.η ↔ _
    simp only [smul_add,freq₁,freq₂,rotate]
  have raw : (law₁.prod law₂).real E₀ ≤ (fee:ℝ) := by
    rw [eq]
    simpa only [measureReal_def,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (bound.trans invoice)
  refine (mixed_cluster_pair_price drawing arity other i₁ i₂ E₀).trans
    ((mul_le_mul_of_nonneg_left raw restn).trans_eq ?_)
  change rest*(μ.real K*H+μ.real K*ν.real L₁*G) = angleFee*h^pow₁+radiusFee*h^pow₂
  dsimp only [angleFee,radiusFee,H,G]
  ring
#print axioms scheduled_reference_pair_extra

/-- The short pulse uses the same old drawing and Haar law. Only the
angular power is enlarged to cover the expanded incidence count; the
Hessian and radial dimension, threshold and arbitrary shift are unchanged. -/
theorem mixed_registered_power_extra {V W S I:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p₁ p₂ : ℕ} (arity : Fin p₁ → ℕ) (other : Fin p₂ → ℕ) (i₁ : Fin p₁) (i₂ : Fin p₂)
    (j:S≃ₗ[ℝ]SymmetricSquare V) (basis:I→StrongDual ℝ V) (rows:I→S) (two:2≤Fintype.card I)
    (u:NativeMarkSource 96 (arity i₁)→StrongDual ℝ V) (v:NativeMarkSource 96 (other i₂)→StrongDual ℝ V)
    (hu:Measurable u) (hv:Measurable v) (chart:(ℝ×W)≃L[ℝ]StrongDual ℝ V)
    {stage : ℕ} (extra:ℕ) (cap : ℝ) (hk : 0 ≤ cap)
    (c₁ c₂ : ℝ) {h R κ gain : ℝ} (hp : 0<h) (small : h≤1)
    (radius : 0<R) (floor : 0<κ) (nonneg : 0≤gain)
    (first : 1≤|c₁|) (second : h^(2*fourthExitSlope stage)≤|c₂|)
    {C ε : ℝ} {order : ℕ} (pos : 0 ≤ C) (ho : 0 < order)
    (paid : (12*(Fintype.card I:ℝ)+1+extra+finrank ℝ (NativeMarkSource 96 (other i₂)))*order ≤ cap) :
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
      angleFee*h^((12*(Fintype.card I:ℝ)+1+extra)*par.β) +
        radiusFee*h^(par.η/(4*(Fintype.card I:ℝ))-2*par.β) := by
  intro par tested k l μ ν K L₁ p a α law₁ law₂ freq₁ freq₂ C₀ quadratics normed
    dim rest angleFee radiusFee u₀ v₀
  have np : 0 < Fintype.card I := lt_of_lt_of_le (by decide : 0 < 2) two
  have ang := joint_angular_invoice dim order radius hp small pos
    (scheduled_power_extra (Fintype.card I) stage dim order extra np cap hk ho paid).2.1
  let pow₁ := (12*(Fintype.card I:ℝ)+1+extra)*par.β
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
  have bill := scheduled_invoice (μ K) (ν L₁)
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
#print axioms mixed_registered_power_extra

end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
