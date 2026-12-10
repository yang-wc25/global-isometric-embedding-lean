import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain
import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder

/-! Prices of the original two folded stress-dual rows before the mixed
solve. The normalized slow velocity of a returned mode costs one power
of the inverse physical wavelength and one inverse determinant. The
band supplies both at delta to the power minus three halves. A separate
loss pays changes of slow observation width and local multiplicities. -/

noncomputable section
set_option quotPrecheck false
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1
variable {κ M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Label" => κ →₀ ℤ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance pfsbDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pfsbDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance pfsbChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pfsbChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

/-- Both numbers are selected before the block amplitude. The actual
height loss is this coefficient multiplied by the sum of beta and eta. The separate
integer degree counts the previous mixed velocity factors. -/
structure ForcingSeedRate where
  coefficient : ℝ≥0
  loss : ℝ≥0

namespace ForcingSeedRate

def fixed (C : ℝ≥0) : ForcingSeedRate := ⟨C,0⟩
def times (A B : ForcingSeedRate) : ForcingSeedRate := ⟨A.coefficient*B.coefficient,A.loss+B.loss⟩
def plus (A B : ForcingSeedRate) : ForcingSeedRate := ⟨A.coefficient+B.coefficient,max A.loss B.loss⟩
def value (A : ForcingSeedRate) (h δ τ : ℝ) (d : ℕ) : ℝ :=
  (A.coefficient:ℝ)*h^(-(A.loss:ℝ)*τ)*δ^(-3*(d:ℝ)/2)

structure Pays (A : ForcingSeedRate) (h δ τ : ℝ) (d : ℕ) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  bound : x ≤ A.value h δ τ d

theorem value_nonneg (A : ForcingSeedRate) {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (τ : ℝ) (d : ℕ) :
    0 ≤ A.value h δ τ d := mul_nonneg (mul_nonneg A.coefficient.2 (Real.rpow_nonneg hh _)) (Real.rpow_nonneg hδ _)

theorem fixed_pays {C : ℝ≥0} {h δ τ x : ℝ} (hx : 0 ≤ x) (cap : x ≤ C) :
    (fixed C).Pays h δ τ 0 x :=
  ⟨hx,by simpa [value,fixed] using cap⟩

theorem Pays.down {A : ForcingSeedRate} {h δ τ x y : ℝ} {d : ℕ}
    (paid : A.Pays h δ τ d x) (hy : 0 ≤ y) (bound : y ≤ x) : A.Pays h δ τ d y :=
  ⟨hy,bound.trans paid.bound⟩

theorem value_times (A B : ForcingSeedRate) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (τ : ℝ) (a b : ℕ) :
    (A.times B).value h δ τ (a+b) = A.value h δ τ a * B.value h δ τ b := by
  simp only [value,times,NNReal.coe_mul,NNReal.coe_add,Nat.cast_add]
  rw [show -((A.loss:ℝ)+(B.loss:ℝ))*τ = -(A.loss:ℝ)*τ + -(B.loss:ℝ)*τ by ring,Real.rpow_add hh,
    show -3*((a:ℝ)+(b:ℝ))/2 = -3*(a:ℝ)/2 + -3*(b:ℝ)/2 by ring,Real.rpow_add hδ]
  ring

theorem Pays.mul {A B : ForcingSeedRate} {h δ τ x y : ℝ} {a b : ℕ} (hh : 0 < h) (hδ : 0 < δ)
    (p : A.Pays h δ τ a x) (q : B.Pays h δ τ b y) : (A.times B).Pays h δ τ (a+b) (x*y) := by
  refine ⟨mul_nonneg p.nonneg q.nonneg,?_⟩
  rw [value_times A B hh hδ]
  exact mul_le_mul p.bound q.bound q.nonneg (A.value_nonneg hh.le hδ.le _ _)

theorem Pays.mul_slot {A slot : ForcingSeedRate} {h δ τ seed fee : ℝ} {d : ℕ}
    (p : A.Pays h δ τ d seed) (hh : 0 < h) (hδ : 0 < δ) (fee0 : 0 ≤ fee)
    (proportional : fee ≤ seed*slot.value h δ τ 1) :
    (A.times slot).Pays h δ τ (d+1) fee := by
  have unit : slot.Pays h δ τ 1 (slot.value h δ τ 1) :=
    ⟨slot.value_nonneg hh.le hδ.le _ _,le_rfl⟩
  exact (p.mul hh hδ unit).down fee0 proportional

theorem Pays.add {A B : ForcingSeedRate} {h δ τ x y : ℝ} {d : ℕ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (p : A.Pays h δ τ d x) (q : B.Pays h δ τ d y) : (A.plus B).Pays h δ τ d (x+y) := by
  let e := (max A.loss B.loss : ℝ≥0)
  have up (C : ForcingSeedRate) (side : C.loss ≤ e) :
      C.value h δ τ d ≤ (C.coefficient:ℝ)*h^(-(e:ℝ)*τ)*δ^(-3*(d:ℝ)/2) := by
    have le : (C.loss:ℝ) ≤ e := side
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh small (by nlinarith [mul_le_mul_of_nonneg_right le hτ])) C.coefficient.2)
      (Real.rpow_nonneg hδ.le _)
  refine ⟨add_nonneg p.nonneg q.nonneg,(add_le_add (p.bound.trans (up A (le_max_left _ _)))
    (q.bound.trans (up B (le_max_right _ _)))).trans_eq ?_⟩
  change _ = (((A.coefficient+B.coefficient:ℝ≥0):ℝ)*h^(-(e:ℝ)*τ))*δ^(-3*(d:ℝ)/2)
  rw [NNReal.coe_add]
  ring

end ForcingSeedRate

/-- Selecting one integer label in the actual full velocity expansion
never costs more than both ordered branches of all the physical pairs.
The bound uses sums over original slots, not the number of net labels. -/
theorem integerGramSourcePrice_le_slot_mass {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label) (N : ℕ)
    (p : Option (Fin A.count) → ℝ) (q : Option (Fin B.count) → ℝ)
    (pp : ∀ i, 0 ≤ p i) (pq : ∀ j, 0 ≤ q j) (m : Label) :
    0 ≤ integerGramSourcePrice ka kb N p q m ∧
      integerGramSourcePrice ka kb N p q m ≤ (2*(2:ℝ)^N)*(∑ i,p i)*(∑ j,q j) := by
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let P : I → ℝ := Sum.elim p (fun _ ↦ 0)
  let Q : I → ℝ := Sum.elim (fun _ ↦ 0) q
  let label := jointVelocityLabels ka kb
  have p0 (i : I) : 0 ≤ P i := by cases i with | inl l => exact pp l | inr _ => exact le_rfl
  have q0 (i : I) : 0 ≤ Q i := by cases i with | inl _ => exact le_rfl | inr l => exact pq l
  have one (i j : I) : let t := (2:ℝ)^N*P i*Q j
      let x := (if label i-label j=m then t else 0)+(if label i+label j=m then t else 0)
      0 ≤ x ∧ x ≤ (2*(2:ℝ)^N*P i)*Q j := by
    intro t x
    have pos : 0 ≤ t := mul_nonneg (mul_nonneg (by positivity) (p0 _)) (q0 _)
    have clip (b : Prop) [Decidable b] : 0 ≤ (if b then t else 0) ∧ (if b then t else 0) ≤ t := by
      by_cases hb : b <;> simp [hb,pos]
    exact ⟨add_nonneg (clip _).1 (clip _).1, (add_le_add (clip _).2 (clip _).2).trans_eq (by dsimp [t]; ring)⟩
  have lsum : ∑ i, P i = ∑ i, p i := by rw [Fintype.sum_sum_type]; simp [P]
  have rsum : ∑ i, Q i = ∑ i, q i := by rw [Fintype.sum_sum_type]; simp [Q]
  unfold integerGramSourcePrice
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (one i j).1
  · calc
      _ ≤ ∑ i, ∑ j, (2*(2:ℝ)^N*P i)*Q j :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (one i j).2
      _ = (∑ i, 2*(2:ℝ)^N*P i)*(∑ j,Q j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = _ := by rw [← Finset.mul_sum,lsum,rsum]

def seedGramRate (N : ℕ) (A B : ForcingSeedRate) : ForcingSeedRate :=
  ((ForcingSeedRate.fixed (2*(2:ℝ≥0)^N)).times A).times B

private theorem integerGramSourcePrice_pays {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (N : ℕ) (m : Label)
    (p : Option (Fin A.count) → ℝ) (q : Option (Fin B.count) → ℝ)
    (p0 : ∀ l, 0 ≤ p l) (q0 : ∀ l, 0 ≤ q l) {h δ τ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {R T : ForcingSeedRate} {a b : ℕ} (u : R.Pays h δ τ a (∑ i,p i)) (v : T.Pays h δ τ b (∑ j,q j)) :
    (seedGramRate N R T).Pays h δ τ (a+b) (integerGramSourcePrice ka kb N p q m) := by
  let two : ℝ≥0 := 2*(2:ℝ≥0)^N
  have c : (ForcingSeedRate.fixed two).Pays h δ τ 0 (2*(2:ℝ)^N) :=
    ForcingSeedRate.fixed_pays (by positivity) (by simp [two])
  have acc := ((c.mul hh hδ u).mul hh hδ v)
  have raw := integerGramSourcePrice_le_slot_mass ka kb N p q p0 q0 m
  simpa only [Nat.zero_add,seedGramRate,two] using acc.down raw.1 raw.2

/-- Only the earlier weights entering the original Fourier table contribute
to the rate. A uses degree zero, B degree one and C degree two. -/
def quarticGramSeedRate (N : ℕ) (A B C : ForcingSeedRate) : Fin 3 → ForcingSeedRate
  | 0 => seedGramRate N A A
  | 1 => (seedGramRate N A B).plus (seedGramRate N B A)
  | 2 => ((seedGramRate N A C).plus (seedGramRate N C A)).plus (seedGramRate N B B)

theorem quarticSourcePrice_pays {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label) (N : ℕ) (i : Fin 3) (m : Label)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    {U V W : ForcingSeedRate} (ua : (∀ l, 0 ≤ a l) ∧ U.Pays h δ τ 0 (∑ l,a l))
    (vb : 1 ≤ i.val → (∀ l, 0 ≤ b l) ∧ V.Pays h δ τ 1 (∑ l,b l))
    (wc : 2 ≤ i.val → (∀ l, 0 ≤ c l) ∧ W.Pays h δ τ 2 (∑ l,c l)) :
    (quarticGramSeedRate N U V W i).Pays h δ τ i.val (quarticSourcePrice ka kb kc N a b c m i) := by
  fin_cases i
  · exact integerGramSourcePrice_pays ka ka N m a a ua.1 ua.1 hh hδ ua.2 ua.2
  · have b' := vb (by decide)
    exact (integerGramSourcePrice_pays ka kb N m a b ua.1 b'.1 hh hδ ua.2 b'.2).add hh small hδ hτ
      (integerGramSourcePrice_pays kb ka N m b a b'.1 ua.1 hh hδ b'.2 ua.2)
  · have b' := vb (by decide)
    have c' := wc (by decide)
    have hac : (seedGramRate N U W).Pays h δ τ 2 (integerGramSourcePrice ka kc N a c m) :=
      integerGramSourcePrice_pays ka kc N m a c ua.1 c'.1 hh hδ ua.2 c'.2
    have hca : (seedGramRate N W U).Pays h δ τ 2 (integerGramSourcePrice kc ka N c a m) :=
      integerGramSourcePrice_pays kc ka N m c a c'.1 ua.1 hh hδ c'.2 ua.2
    have hbb : (seedGramRate N V V).Pays h δ τ 2 (integerGramSourcePrice kb kb N b b m) :=
      integerGramSourcePrice_pays kb kb N m b b b'.1 b'.1 hh hδ b'.2 b'.2
    exact (hac.add hh small hδ hτ hca).add hh small hδ hτ hbb

private theorem normalize_fourth_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {ell : {s : ℝ // 0 < s}} {U Z : Set X}
    {f : X → V} {price : ℝ} (fee : ForcingSeedRate) {h e x τ : ℝ}
    (hh : 0 < h) (ho : IsOpen U) (hz : Z ⊆ U) (jet : ForcingJet N ell U Z f price)
    (paid : price ≤ fee.value h (h^x) τ 2) :
    let A₀ := (h^e)^(-3:ℝ)*h^(-(e/32))
    ForcingJet N ell U Z (A₀⁻¹ • f)
      ((fee.coefficient:ℝ)*h^(e/32-(fee.loss:ℝ)*τ-3*(x-e))) := by
  intro A₀
  have amp : A₀ = h^(e*(-3:ℝ)+(-(e/32))) := by
    change (h^e)^(-3:ℝ)*h^(-(e/32)) = _
    rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  have ampPos : 0 < A₀ := by
    rw [amp]
    exact Real.rpow_pos_of_pos hh _
  have inverse : A₀⁻¹ = h^(-(e*(-3:ℝ)+(-(e/32)))) :=
    (congrArg Inv.inv amp).trans (Real.rpow_neg hh.le _).symm
  have width : (h^x)^(-3*(2:ℝ)/2) = h^(x*(-3:ℝ)) := by
    rw [show (-3*(2:ℝ)/2) = -3 by norm_num, ← Real.rpow_mul hh.le]
  apply (ForcingJet.scale ho hz A₀⁻¹ jet).increase
  rw [abs_of_pos (inv_pos.mpr ampPos)]
  apply (mul_le_mul_of_nonneg_left paid (inv_nonneg.mpr ampPos.le)).trans_eq
  change A₀⁻¹*((fee.coefficient:ℝ)*h^(-(fee.loss:ℝ)*τ)*(h^x)^(-3*(2:ℝ)/2)) = _
  calc
    _ = (fee.coefficient:ℝ) *
          ((h^(-(e*(-3:ℝ)+(-(e/32)))) * h^(-(fee.loss:ℝ)*τ)) * h^(x*(-3:ℝ))) := by
          rw [inverse,width]
          ring
    _ = _ := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh]
      apply congrArg (fun t : ℝ ↦ (fee.coefficient:ℝ)*h^t)
      ring

/-- The normalized fourth-order zero Fourier coefficient of the original
three velocity tables. The real component includes the negative of the
two ordered first–third Grams and the second self-Gram. -/
theorem normalized_fourth_seed_fee
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (ob : OpenPartialHomeomorph M X)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (U Z : Set X) (ho : IsOpen U) (hz : Z ⊆ U)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (P₁ P₂ P₃ : ForcingSeedRate) {h e x τ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hτ : 0 ≤ τ)
    (ja : FullVelocityJetTable pa ob N ell U Z a) (jb : FullVelocityJetTable pb ob N ell U Z b)
    (jc : FullVelocityJetTable pc ob N ell U Z c)
    (ma : P₁.Pays h (h^x) τ 0 (∑ l,a l)) (mb : P₂.Pays h (h^x) τ 1 (∑ l,b l))
    (mc : P₃.Pays h (h^x) τ 2 (∑ l,c l)) :
    let fee := quarticGramSeedRate N P₁ P₂ P₃ 2
    let A₀ := (h^e)^(-3:ℝ)*h^(-(e/32))
    ForcingJet N ell U Z (A₀⁻¹ • fun z ↦ (quarticIntegerBinary ka kb kc ob z 0 2).1)
      ((fee.coefficient:ℝ)*h^(e/32-(fee.loss:ℝ)*τ-3*(x-e))) := by
  intro fee A₀
  let price := quarticSourcePrice ka kb kc N a b c 0 2
  have jet := (quarticIntegerBinary_jet ka kb kc ob N ell U Z ho hz a b c 0 2
    ja (fun _ ↦ jb) (fun _ ↦ jc)).1
  have paid : price ≤ fee.value h (h^x) τ 2 :=
    (quarticSourcePrice_pays ka kb kc N 2 0 a b c hh h1 (Real.rpow_pos_of_pos hh x) hτ
      ⟨fun l ↦ (ja l).1.budget.2.1,ma⟩ (fun _ ↦ ⟨fun l ↦ (jb l).1.budget.2.1,mb⟩)
      (fun _ ↦ ⟨fun l ↦ (jc l).1.budget.2.1,mc⟩)).bound
  exact normalize_fourth_jet (e := e) fee hh ho hz jet paid

section PrimaryFourth
variable {«ι» : Type*} [Fintype «ι»] (L : MixedPhysicalSite κ «ι» n M)
  (A B C : MixedPhysicalWeight κ n M) (o : «ι»)
local notation "primaryLift" => A.carriers (L.phase o) (L.wavelength o)
local notation "secondLift" => B.carriers (L.phase o) (L.wavelength o)
local notation "thirdLift" => C.carriers (L.phase o) (L.wavelength o)
local notation "velocityTable" W => WeightCarrierTable.integer
  (MixedPhysicalWeight.weight W) (MixedPhysicalWeight.label W) (L.phase o) (L.wavelength o)

/-- On the actual primary cover, the third weight pays only its installed
modes in the normalized fourth zero row. The second mean retains its full cost. -/
theorem normalized_fourth_seed_fee_of_modes (cover : MixedPrimaryCover L A)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (U Z : Set X) (ho : IsOpen U) (hz : Z ⊆ U) (inside : U ⊆ (L.chart o).target)
    (primaryMean : A.weight.mean = 0)
    (a : Option (Fin A.weight.count) → ℝ) (b : Option (Fin B.weight.count) → ℝ) (c : Fin C.weight.count → ℝ)
    (P₁ P₂ P₃ : ForcingSeedRate) {h e x τ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hτ : 0 ≤ τ)
    (ja : FullVelocityJetTable (velocityTable A) (L.chart o) N ell U Z a) (jb : FullVelocityJetTable (velocityTable B) (L.chart o) N ell U Z b)
    (modes : ∀ i, ForcingJet N ell U Z (fun z ↦ (fullIntegerVelocityOperators (velocityTable C) (L.chart o) z (some i)).1) (c i) ∧
      ForcingJet N ell U Z (fun z ↦ (fullIntegerVelocityOperators (velocityTable C) (L.chart o) z (some i)).2) (c i))
    (ma : P₁.Pays h (h^x) τ 0 (∑ l,a l)) (mb : P₂.Pays h (h^x) τ 1 (∑ l,b l))
    (mc : P₃.Pays h (h^x) τ 2 (∑ l,c l)) :
    let fee := quarticGramSeedRate N P₁ P₂ P₃ 2
    let A₀ := (h^e)^(-3:ℝ)*h^(-(e/32))
    ForcingJet N ell U Z (A₀⁻¹ • fun z ↦ (quarticIntegerBinary primaryLift secondLift thirdLift (L.chart o) z 0 2).1)
      ((fee.coefficient:ℝ)*h^(e/32-(fee.loss:ℝ)*τ-3*(x-e))) := by
  intro fee A₀
  let costs := Option.elim' (0:ℝ) c
  have nonneg (i) : 0 ≤ costs i := by
    cases i with
    | none => exact le_rfl
    | some i => exact (modes i).1.budget.2.1
  have mass : P₃.Pays h (h^x) τ 2 (∑ l,costs l) := by
    simpa only [Fintype.sum_option,costs,Option.elim',zero_add,add_zero] using mc
  have nonzero (i : Fin A.weight.count) : A.label i ≠ 0 := by
    intro zero
    have read := DFunLike.congr_fun zero (cover.primary i)
    rcases cover.label i with plus | minus
    · simpa only [plus,Finsupp.single_eq_same,Finsupp.zero_apply,one_ne_zero] using read
    · simpa [minus] using read
  have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart o) (L.center o) L.scale
  have jet := quarticFourth_zero_mode_jet primaryLift secondLift thirdLift (L.chart o) he N ell U Z ho hz inside
    primaryMean nonzero a b c ja jb modes
  have paid := quarticSourcePrice_pays primaryLift secondLift thirdLift N 2 0 a b costs hh h1 (Real.rpow_pos_of_pos hh x) hτ
    ⟨fun i ↦ (ja i).1.budget.2.1,ma⟩ (fun _ ↦ ⟨fun i ↦ (jb i).1.budget.2.1,mb⟩)
    (fun _ ↦ ⟨nonneg,mass⟩)
  exact normalize_fourth_jet (e := e) fee hh ho hz jet paid.bound

end PrimaryFourth

/-- Rates of the two-chart tensor reader, the cutoff product, both signs
of the selected character and each actual ordered lower-weight Gram. -/
def foldedPhysicalSeedRate {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (T : ℝ≥0) (mask U V W : ForcingSeedRate) (i : Fin 3) :
    ForcingSeedRate :=
  let Q := quarticGramSeedRate N U V W i
  let C := (2:ℝ)^N*‖integerFeedbackStressRead j‖*forcingTransitionPrice (T:ℝ) N
  ((ForcingSeedRate.fixed C.toNNReal).times mask).times (Q.plus Q)

/-- Compute the seed of the two actual StrongDual fields and at the
same time prove the mixed-stage upper bound on that seed. Future
weight slots need no estimates before their first use. -/
theorem quarticFoldedSourceRows_prepaid_seed
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (e ob : OpenPartialHomeomorph M X) (m : Label) (i : Fin 3) (mask : X → ℝ)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (one : (ell:ℝ) ≤ 1) (U Ω Z K : Set X)
    (openU : IsOpen U) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (T : ℝ≥0) (P : ℝ) (cutoff : ForcingJet N ell Ω Z mask P) (off : ∀ y ∈ Ω, y ∉ K → mask y = 0)
    (cut R₁ R₂ R₃ : ForcingSeedRate) {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (maskPaid : cut.Pays h δ τ 0 P) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let Q := quarticSourcePrice ka kb kc N a b c
    let seed := (2:ℝ)^N*P*(‖integerFeedbackStressRead j‖*
      (forcingTransitionPrice (T:ℝ) N*(Q m i+Q (-m) i)))
    let rate := foldedPhysicalSeedRate j N T cut R₁ R₂ R₃ i
    ContDiffOn ℝ ∞ R Ω → MapsTo R Ω U →
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k) →
    FullVelocityJetTable pa ob N ell U (R '' Z) a → R₁.Pays h δ τ 0 (∑ l,a l) →
    (1 ≤ i.val → FullVelocityJetTable pb ob N ell U (R '' Z) b ∧ R₂.Pays h δ τ 1 (∑ l,b l)) →
    (2 ≤ i.val → FullVelocityJetTable pc ob N ell U (R '' Z) c ∧ R₃.Pays h δ τ 2 (∑ l,c l)) →
    IntegerReturnInput Ω Z K ell N seed (quarticFoldedSourceRows j ka kb kc e ob m i mask) ∧
      rate.Pays h δ τ i.val seed := by
  intro R Q seed rate reg maps transition first aMass second third
  have input := quarticFoldedSourceRows_input j ka kb kc e ob m i mask N ell one U Ω Z K openU openΩ inside
    a b c (T:ℝ) P T.2 cutoff off reg maps transition first (fun ord ↦ (second ord).1) (fun ord ↦ (third ord).1)
  have price (m' : Label) := quarticSourcePrice_pays ka kb kc N i m' a b c hh small hδ hτ
    ⟨fun l ↦ (first l).1.budget.2.1,aMass⟩
    (fun hi ↦ ⟨fun l ↦ ((second hi).1 l).1.budget.2.1,(second hi).2⟩)
    (fun hi ↦ ⟨fun l ↦ ((third hi).1 l).1.budget.2.1,(third hi).2⟩)
  let Cst := (2:ℝ)^N*‖integerFeedbackStressRead j‖*forcingTransitionPrice (T:ℝ) N
  have t0 : 0 ≤ forcingTransitionPrice (T:ℝ) N := by unfold forcingTransitionPrice packetTransportPrice; positivity
  have c0 : 0 ≤ Cst := mul_nonneg (mul_nonneg (by positivity) (ContinuousLinearMap.opNorm_nonneg _)) t0
  have fixed : (ForcingSeedRate.fixed Cst.toNNReal).Pays h δ τ 0 Cst :=
    ForcingSeedRate.fixed_pays c0 (by rw [Real.coe_toNNReal _ c0])
  have both := (price m).add hh small hδ hτ (price (-m))
  have all := (fixed.mul hh hδ maskPaid).mul hh hδ both
  have eq : Cst*P*(Q m i+Q (-m) i) = seed := by dsimp [Cst,Q,seed]; ring
  rw [eq] at all
  refine ⟨input, ?_⟩
  dsimp only [rate, foldedPhysicalSeedRate]
  simpa only [Cst, Nat.zero_add] using all

/-- The ratio between any two allowed slow widths is at most h to
minus beta. Taking all N derivatives costs at most N times beta,
even when a fast primary cancels in the new word. -/
theorem forcingSeed_width_ratio {h a β η x y : ℝ} (hh : 0 < h) (small : h ≤ 1)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (old : x = a ∨ x = a+2*β) (next : y = a ∨ y = a+2*β) (N : ℕ) :
    (max 1 (Real.sqrt (h^y)/Real.sqrt (h^x)))^N ≤ h^(-(N:ℝ)*(β+η)) := by
  have sqrtEq (z : ℝ) : Real.sqrt (h^z) = h^(z/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le]; congr 1 <;> ring
  have exps : -β ≤ y/2-x/2 := by rcases old with rfl | rfl <;> rcases next with rfl | rfl <;> linarith
  have ratio : Real.sqrt (h^y)/Real.sqrt (h^x) ≤ h^(-β) := by
    rw [sqrtEq,sqrtEq,← Real.rpow_sub hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh small exps
  have one : 1 ≤ h^(-β) := by
    rw [← Real.rpow_zero h]
    exact Real.rpow_le_rpow_of_exponent_ge hh small (by linarith)
  calc
    _ ≤ (h^(-β))^N := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le one ratio) N
    _ = h^((-β)*(N:ℝ)) := by rw [Real.rpow_mul hh.le,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh small (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hη])

/-- There are at most four normalized material derivatives in the
one-word logarithmic derivative, including repeated primary indices.
All wavelength ratios are retained until their individual fast bound. -/
theorem forcingSeed_phase_sum (m : Label) («λ₀» : κ → ℝ) {w P : ℝ} (hw : 0 < w) (hP : 0 ≤ P)
    (fast : ∀ l ∈ m.support, w ≤ «λ₀» l) (mass : (∑ l ∈ m.support, |(m l:ℝ)|) ≤ 4) :
    ∑ l ∈ m.support, |(m l:ℝ)*(w/«λ₀» l)| *P ≤ 4*P := by
  calc
    _ ≤ ∑ l ∈ m.support, |(m l:ℝ)| *P := by
      apply Finset.sum_le_sum
      intro l hl
      have hp := hw.trans_le (fast l hl)
      rw [abs_mul,abs_of_nonneg (div_nonneg hw.le hp.le)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hp).2 (fast l hl))) hP
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right mass hP

/-- The sharp slow velocity fee of the returned P and Q. Each feedback
uses its own decaying source size. The determinant and wavelength are
paid using the actual two window inequalities. -/
theorem forcingSeed_return_velocity_sum
    (N L : ℕ) {w δ Δ C Ct Cn phase μ seed : ℝ}
    (hδ : 0 < δ) (dw : δ ≤ w) (w1 : w ≤ 1) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (floor : δ^(1/2:ℝ) ≤ C*Δ) (hCt : 0 ≤ Ct) (hCn : 0 ≤ Cn) (hμ : |μ| ≤ 1)
    (hphase : 0 ≤ phase) (hs : 0 ≤ seed) (gain : ℝ) (hg : 0 ≤ gain) (small : gain ≤ 1) :
    let p := fun d : Fin (L+1) ↦ gain^d.val*seed*((|μ| *w*Ct+Cn)/Δ)
    let amp := ∑ d, w⁻¹*p d
    let der := ∑ d, (Real.sqrt w)⁻¹*p d
    der+(2:ℝ)^N*phase*amp ≤
      ((1+(2:ℝ)^N*phase)*((L+1:ℕ):ℝ)*((Ct+Cn)*C))*δ^(-3/2:ℝ)*seed := by
  intro p amp der
  have hw := hδ.trans_le dw
  have sqpos := Real.sqrt_pos.2 hw
  have sq := Real.sq_sqrt hw.le
  have ws : w ≤ Real.sqrt w := by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr w1),Real.sqrt_nonneg w]
  have positive (d : Fin (L+1)) : 0 ≤ p d :=
    mul_nonneg (mul_nonneg (pow_nonneg hg _) hs)
      (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hw.le) hCt) hCn) hΔ.le)
  have each (d : Fin (L+1)) : w⁻¹*p d ≤ (Ct+Cn)*C*δ^(-3/2:ℝ)*seed := by
    let u := gain^d.val*seed
    have hu : 0 ≤ u := mul_nonneg (pow_nonneg hg _) hs
    have size : u ≤ seed := by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hg small) hs
    have b := integerReturn_raw_velocity_bound (μ := μ) (fast := 1) hδ dw w1 hΔ hC floor zero_le_one hCt hCn hu
    have bound : (|μ| *Ct+Cn)*C ≤ (Ct+Cn)*C := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_of_le_one_left hCt hμ) le_rfl) hC
    calc
      _ = integerReturnRawVelocity μ w Δ 1 Ct Cn u := by
          dsimp [integerReturnRawVelocity,p,u]; field_simp [hw.ne',hΔ.ne'] <;> ring
      _ ≤ (1*(|μ| *Ct+Cn)*C)*δ^(-3/2:ℝ)*u := b
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg hδ.le _)) size hu
          (mul_nonneg (mul_nonneg (add_nonneg hCt hCn) hC) (Real.rpow_nonneg hδ.le _))
  have all : amp ≤ ((L+1:ℕ):ℝ)*((Ct+Cn)*C*δ^(-3/2:ℝ)*seed) := by
    apply (Finset.sum_le_sum fun d _ ↦ each d).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have d' : der ≤ amp := Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right
    (inv_anti₀ hw ws) (positive d)
  exact (add_le_add (d'.trans all) (mul_le_mul_of_nonneg_left all (mul_nonneg (by positivity) hphase))).trans_eq (by ring)

/-- Count the localized primary pieces with their full multiplicity.
The real mean has its own price, including when no nonzero slot is active. -/
theorem forcingSeed_primary_mass {I : Type*} [Fintype I] (s : Finset I) (f : I → ℝ)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (cut mode mean : ForcingSeedRate) (meanFee : ℝ)
    (count : cut.Pays h δ τ 0 (s.card:ℝ)) (piece : ∀ i ∈ s, mode.Pays h δ τ 0 (f i))
    (meanReal : mean.Pays h δ τ 0 meanFee) :
    (mean.plus (cut.times mode)).Pays h δ τ 0 (meanFee + ∑ i ∈ s,f i) := by
  have z : 0 ≤ ∑ i ∈ s,f i := Finset.sum_nonneg fun i hi ↦ (piece i hi).nonneg
  have capped : (∑ i ∈ s,f i) ≤ (s.card:ℝ)*mode.value h δ τ 0 := by
    apply (Finset.sum_le_sum fun i hi ↦ (piece i hi).bound).trans_eq
    simp only [Finset.sum_const,nsmul_eq_mul]
  have self : mode.Pays h δ τ 0 (mode.value h δ τ 0) :=
    ⟨mode.value_nonneg hh.le hδ.le _ _,le_rfl⟩
  exact meanReal.add hh small hδ hτ ((count.mul hh hδ self).down z capped)


/-- Rate of a single mixed velocity at the new label's slow width.
The coefficient contains the length of the original feedback word, the
four material derivatives and the measured determinant rate. -/
def mixedVelocitySeedRate (N depth : ℕ) (phase Ct Cn det : ℝ≥0) : ForcingSeedRate :=
  ⟨(1+(2:ℝ≥0)^N*(4*phase))*((depth+1:ℕ):ℝ≥0)*((Ct+Cn)*det), N⟩

private theorem returned_native_fee_seed_bound (N depth : ℕ) (phase Ct Cn det : ℝ≥0)
    {w δ μ Δ seed gain phaseSum : ℝ} (hδ : 0 < δ)
    (dw : δ ≤ w) (w1 : w ≤ 1) (hΔ : 0 < Δ) (floor : δ^(1/2:ℝ) ≤ (det:ℝ)*Δ)
    (hμ : |μ| ≤ 1) (phase0 : 0 ≤ phaseSum) (phasePaid : phaseSum ≤ 4*(phase:ℝ))
    (gain0 : 0 ≤ gain) (gain1 : gain ≤ 1) (seed0 : 0 ≤ seed) :
    let p := fun d : Fin (depth+1) ↦ gain^d.val*seed*((|μ| *w*(Ct:ℝ)+(Cn:ℝ))/Δ)
    let fee := (∑ d, (Real.sqrt w)⁻¹*p d)+(2:ℝ)^N*phaseSum*(∑ d, w⁻¹*p d)
    fee ≤ ((mixedVelocitySeedRate N depth phase Ct Cn det).coefficient:ℝ)*δ^(-3/2:ℝ)*seed := by
  intro p fee
  have base := forcingSeed_return_velocity_sum N depth hδ dw w1 hΔ det.2 floor Ct.2 Cn.2 hμ phase0
    seed0 gain gain0 gain1
  let step := mixedVelocitySeedRate N depth phase Ct Cn det
  have coeff : (1+(2:ℝ)^N*phaseSum)*((depth+1:ℕ):ℝ)*(((Ct:ℝ)+(Cn:ℝ))*(det:ℝ)) ≤ step.coefficient := by
    change _ ≤ (((1+(2:ℝ≥0)^N*(4*phase))*((depth+1:ℕ):ℝ≥0)*((Ct+Cn)*det):ℝ≥0):ℝ)
    push_cast
    gcongr <;> first | exact phasePaid | positivity
  exact base.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (Real.rpow_nonneg hδ.le _)) seed0)

section Returned
open CriticalEmbedding.Phase1 Filter
variable {«ι» J S V : Type*} {q : ℕ} [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Word" => MixedIntegerWord κ «ι» S V n q
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

/-- Price the original feedback envelopes once from the word's raw input.
Every installed mode with their position germ on the solving chart
then uses the same fee for its two velocity quadratures. -/
theorem exists_rawWord_native_velocity_price_of_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ slot : ForcingSeedRate, 1 ≤ gain ∧ slot.loss = (m+2:ℕ) ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      let geo := «D».geometry j e G μ h
      let A := fun d : Fin (L+1) ↦ (geo.envelopes «D».forcing d.val).1
      let B := fun d : Fin (L+1) ↦ (geo.envelopes «D».forcing d.val).2
      ∃ fee : ℝ, 0 ≤ fee ∧ fee ≤ (slot.coefficient:ℝ)*δ^(-3/2:ℝ)*«D».seed ∧
        ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
        tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
        (∀ y ∈ «D».domain, ∀ c : Fin (criticalDim n),
          (fun z ↦ (W.realField i (e.symm z) c:ℂ)+Complex.I*(W.imagField i (e.symm z) c:ℂ))
            =ᶠ[𝓝 y] fun z ↦ tab.phase i z*integerComplexEnvelope (∑ d,A d) (∑ d,B d) c z) →
        ForcingJet (m+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
        ForcingJet (m+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee := by
  obtain ⟨gain,Ct,Cn,hgain,hCt,hCn,select⟩ := exists_mixedWord_feedback_forcing_envelopes
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis m L R.phase R.phaseJet R.shapeJet R.kernel
    R.rightInverse R.frame R.strength R.immersion R.position R.phase.2 R.phaseJet.2 R.shapeJet.2
    R.kernel.2 R.rightInverse.2 R.frame.2 R.strength.2 R.immersion.2 R.position.2
  let P := max R.phase R.phaseJet
  let t : ℝ≥0 := ⟨Ct,hCt⟩
  let c : ℝ≥0 := ⟨Cn,hCn⟩
  refine ⟨gain,mixedVelocitySeedRate (m+2) L P t c det,hgain,rfl,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small raw ell geo A B
  have hΔ : 0 < «D».determinant := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos det.2 bad))
      ((Real.rpow_pos_of_pos hδ (1/2:ℝ)).trans_le floor)
  let ratio := gain*(w/((ell:ℝ)*«D».determinant))
  let ep := (|μ| *w*Ct+Cn)/«D».determinant
  let p (d : Fin (L+1)) := ratio^d.val*«D».seed*ep
  let amp (d : Fin (L+1)) := w⁻¹*p d
  let der (d : Fin (L+1)) := (ell:ℝ)⁻¹*p d
  let N := m+2
  have hw := hδ.trans_le dw
  have phase (l : κ) (hl : l ∈ «D».label.support) : ForcingJet N ell «D».domain «D».samples (fderiv ℝ («D».phase l)) P := by
    apply ForcingJet.derivative raw.openDomain (raw.phaseSmooth l hl) P.2
    intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero, one_mul, zero_add, norm_iteratedFDeriv_one]
      exact (raw.phaseValue z hz l hl).trans (le_max_left _ _)
    | succ k =>
      have result := raw.phaseJet (k+1) (by omega) (by dsimp [N] at hk; omega) z hz l hl
      exact result.trans ((mul_le_of_le_one_right R.phaseJet.2 raw.determinant_le_one).trans (le_max_right _ _))
  have env := select «D» e he G smooth μ h hh hΔ w1 raw
  let phaseSum := ∑ l ∈ «D».label.support, |(«D».label l:ℝ)*(w/«D».wavelength l)| *(P:ℝ)
  let fee := (∑ d,der d)+(2:ℝ)^N*phaseSum*(∑ d,amp d)
  have zero : 0 ≤ phaseSum := Finset.sum_nonneg fun l _ ↦ mul_nonneg (abs_nonneg _) P.2
  have pBound := forcingSeed_phase_sum «D».label «D».wavelength hw P.2 raw.fastest raw.mass
  have gain0 : 0 ≤ ratio := mul_nonneg (zero_le_one.trans hgain) (div_nonneg hw.le (mul_nonneg ell.property.le hΔ.le))
  have summed : ForcingEnvelopePrices N ell «D».domain «D».samples w (∑ d,A d) (∑ d,B d)
      (∑ d,amp d) (∑ d,der d) :=
    ForcingEnvelopePrices.sum raw.openDomain raw.sample w Finset.univ A B amp der (fun d _ ↦ env d)
  have amp0 : 0 ≤ ∑ d, amp d := summed.amplitudeReal.budget.2.1
  refine ⟨fee,add_nonneg summed.derivative_nonneg (mul_nonneg (mul_nonneg (by positivity) zero) amp0),
    returned_native_fee_seed_bound N L P t c det hδ dw w1 hΔ floor hμ zero pBound gain0 small raw.seed_pos.le,?_⟩
  intro W tab i same placed
  exact fullIntegerVelocityOperators_of_envelope_germ tab e he i «D».label «D».phase «D».wavelength w hw same
    raw.fastest N ell «D».domain «D».samples raw.openDomain raw.sample raw.inChart (∑ d,A d) (∑ d,B d)
    (fun _ ↦ (P:ℝ)) _ _ summed raw.phaseSmooth phase placed

/-- The raw velocity quote also applies when the installed imaginary field
comes with a global smoothness certificate. -/
theorem exists_rawWord_native_velocity_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ slot : ForcingSeedRate, 1 ≤ gain ∧ slot.loss = (m+2:ℕ) ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      let geo := «D».geometry j e G μ h
      let A := fun d : Fin (L+1) ↦ (geo.envelopes «D».forcing d.val).1
      let B := fun d : Fin (L+1) ↦ (geo.envelopes «D».forcing d.val).2
      ∃ fee : ℝ, 0 ≤ fee ∧ fee ≤ (slot.coefficient:ℝ)*δ^(-3/2:ℝ)*«D».seed ∧
        ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
        ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField i) →
        tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
        (∀ y ∈ «D».domain, ∀ c : Fin (criticalDim n),
          (fun z ↦ (W.realField i (e.symm z) c:ℂ)+Complex.I*(W.imagField i (e.symm z) c:ℂ))
            =ᶠ[𝓝 y] fun z ↦ tab.phase i z*integerComplexEnvelope (∑ d,A d) (∑ d,B d) c z) →
        ForcingJet (m+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
        ForcingJet (m+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee := by
  obtain ⟨gain,slot,hgain,loss,buy⟩ := exists_rawWord_native_velocity_price_of_germ
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis R m L det
  refine ⟨gain,slot,hgain,loss,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small raw ell geo A B
  obtain ⟨fee,hfee,bound,read⟩ := buy «D» e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
  exact ⟨fee,hfee,bound,fun W tab i _ same placed ↦ read W tab i same placed⟩

/-- One native fee serves every placement of the purchased word. For each
receiving grade the two quadratures use its actual width ratio, and the
incoming seed receipt pays exactly one additional determinant degree. -/
theorem exists_purchasedWord_velocity_prices_by_order
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ coefficient : ℝ≥0, 1 ≤ gain ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ∃ nativeFee : ℝ, 0 ≤ nativeFee ∧ nativeFee ≤ (coefficient:ℝ)*δ^(-3/2:ℝ)*«D».seed ∧
        ∀ C K (paid : «D».sourcePlaced j e G m L μ h C K),
        let piece := «D».purchasedPiece j e G m L μ h C K raw.openDomain raw.inChart paid
        ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
        W.realField i = piece.paid.mode.realField → W.imagField i = piece.paid.mode.imagField →
        tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
        let re := fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1
        let im := fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2
        ForcingJet (m+2) ell «D».domain «D».samples re nativeFee ∧
        ForcingJet (m+2) ell «D».domain «D».samples im nativeFee ∧
        ∀ N ≤ m+2, ∀ a β η y : ℝ, h ≤ 1 → 0 ≤ β → 0 ≤ η →
          («D».exponent = a ∨ «D».exponent = a+2*β) → (y = a ∨ y = a+2*β) →
          let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (h^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
          let fee := (max 1 ((v:ℝ)/(ell:ℝ)))^N*nativeFee
          let slot : ForcingSeedRate := ⟨coefficient,N⟩
          ForcingJet N v «D».domain «D».samples re fee ∧ ForcingJet N v «D».domain «D».samples im fee ∧
          fee ≤ «D».seed*slot.value h δ (β+η) 1 ∧
          ∀ (old : ForcingSeedRate) (degree : ℕ), old.Pays h δ (β+η) degree «D».seed →
            (old.times slot).Pays h δ (β+η) (degree+1) fee := by
  obtain ⟨gain,original,hgain,_,buy⟩ := exists_rawWord_native_velocity_price_of_germ
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis R m L det
  refine ⟨gain,original.coefficient,hgain,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small raw ell
  obtain ⟨nativeFee,fee0,bound,read⟩ := buy «D» e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
  refine ⟨nativeFee,fee0,bound,?_⟩
  intro C K paid piece W tab i hr hi same re im
  have jets := read W tab i same (by
    intro z hz c
    rw [hr,hi,same]
    exact piece.position_germ z hz c)
  refine ⟨jets.1,jets.2,?_⟩
  intro N grade a β η y h1 hβ hη oldWidth nextWidth v fee slot
  have proportional : fee ≤ «D».seed*slot.value h δ (β+η) 1 := by
    have width := forcingSeed_width_ratio hh h1 hβ hη oldWidth nextWidth N
    apply (mul_le_mul width bound fee0 (Real.rpow_nonneg hh.le _)).trans_eq
    simp only [slot,ForcingSeedRate.value,NNReal.coe_natCast,Nat.cast_one,mul_one]
    ring
  have jr : ForcingJet N v «D».domain «D».samples re fee := jets.1.change_width grade Subset.rfl Subset.rfl
  exact ⟨jr,jets.2.change_width grade Subset.rfl Subset.rfl,proportional,
    fun _ _ seed ↦ seed.mul_slot hh hδ jr.budget.2.1 proportional⟩

/-- At a purchased word's own slow width the two velocity quadratures
are paid by its seed and determinant scale. The quote precedes the
choice of a receiving width. -/
theorem exists_purchasedWord_native_velocity_proportional
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ slot : ForcingSeedRate, 1 ≤ gain ∧ slot.loss = (m+2:ℕ) ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      ∀ C K (paid : «D».sourcePlaced j e G m L μ h C K),
      let piece := «D».purchasedPiece j e G m L μ h C K raw.openDomain raw.inChart paid
      ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
      W.realField i = piece.paid.mode.realField → W.imagField i = piece.paid.mode.imagField →
      tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
      ∃ fee : ℝ, let v : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ForcingJet (m+2) v «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
      ForcingJet (m+2) v «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee ∧
      fee ≤ (slot.coefficient:ℝ)*δ^(-3/2:ℝ)*«D».seed := by
  obtain ⟨gain,coefficient,hgain,buy⟩ := exists_purchasedWord_velocity_prices_by_order
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis R m L det
  refine ⟨gain,⟨coefficient,(m+2:ℕ)⟩,hgain,rfl,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small raw C K paid piece W tab i hr hi same
  obtain ⟨fee,_,bound,read⟩ := buy «D» e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
  have jets := read C K paid W tab i hr hi same
  exact ⟨fee,jets.1,jets.2.1,bound⟩

/-- From a purchased physical word to a slow jet receipt for each of
its actual velocity quadratures. All shape, Gram and feedback constants
are selected before h, the two physical exponents and the incoming seed. -/
theorem exists_purchasedWord_velocity_proportional
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ slot : ForcingSeedRate, 1 ≤ gain ∧ slot.loss = (m+2:ℕ) ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ a β η y : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), h ≤ 1 → 0 < δ → 0 ≤ β → 0 ≤ η →
      («D».exponent = a ∨ «D».exponent = a+2*β) → (y = a ∨ y = a+2*β) →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → 0 < «D».determinant → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      ∀ C K (paid : «D».sourcePlaced j e G m L μ h C K),
      let piece := «D».purchasedPiece j e G m L μ h C K raw.openDomain raw.inChart paid
      ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
      W.realField i = piece.paid.mode.realField → W.imagField i = piece.paid.mode.imagField →
      tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
      ∃ fee : ℝ, let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (h^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ForcingJet (m+2) v «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
      ForcingJet (m+2) v «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee ∧
      fee ≤ «D».seed*slot.value h δ (β+η) 1 := by
  obtain ⟨gain,coefficient,hgain,buy⟩ := exists_purchasedWord_velocity_prices_by_order
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis R m L det
  refine ⟨gain,⟨coefficient,(m+2:ℕ)⟩,hgain,rfl,?_⟩
  intro «D» e he G smooth μ h δ a β η y hμ hh h1 hδ hβ hη oldWidth nextWidth w dw w1 _ floor small
    raw C K paid piece W tab i hr hi same
  obtain ⟨nativeFee,_,_,read⟩ := buy «D» e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
  have jets := (read C K paid W tab i hr hi same).2.2 (m+2) le_rfl a β η y h1 hβ hη oldWidth nextWidth
  exact ⟨_,jets.1,jets.2.1,jets.2.2.1⟩

/-- Charge the proportional velocity quote to the incoming seed at its original degree. -/
theorem exists_purchasedWord_seed_rate
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ slot : ForcingSeedRate, 1 ≤ gain ∧ slot.loss = (m+2:ℕ) ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ a β η y : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), h ≤ 1 → 0 < δ → 0 ≤ β → 0 ≤ η →
      («D».exponent = a ∨ «D».exponent = a+2*β) → (y = a ∨ y = a+2*β) →
      let w := h^«D».exponent
      δ ≤ w → w ≤ 1 → 0 < «D».determinant → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
      gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
      ∀ raw : R.words j basisX basis «D» e G μ h (m+3+L),
      ∀ C K (paid : «D».sourcePlaced j e G m L μ h C K),
      let piece := «D».purchasedPiece j e G m L μ h C K raw.openDomain raw.inChart paid
      ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
      W.realField i = piece.paid.mode.realField → W.imagField i = piece.paid.mode.imagField →
      tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
      ∀ (old : ForcingSeedRate) (degree : ℕ), old.Pays h δ (β+η) degree «D».seed →
      ∃ fee : ℝ, let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (h^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ForcingJet (m+2) v «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
      ForcingJet (m+2) v «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee ∧
      (old.times slot).Pays h δ (β+η) (degree+1) fee := by
  obtain ⟨gain,coefficient,hgain,buy⟩ := exists_purchasedWord_velocity_prices_by_order
    (κ := κ) (M := M) («ι» := «ι») (q := q) j basisX basis R m L det
  refine ⟨gain,⟨coefficient,(m+2:ℕ)⟩,hgain,rfl,?_⟩
  intro «D» e he G smooth μ h δ a β η y hμ hh h1 hδ hβ hη oldWidth nextWidth w dw w1 _ floor small
    raw C K paid piece W tab i hr hi phase old degree seed
  obtain ⟨nativeFee,_,_,read⟩ := buy «D» e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
  have jets := (read C K paid W tab i hr hi phase).2.2 (m+2) le_rfl a β η y h1 hβ hη oldWidth nextWidth
  exact ⟨_,jets.1,jets.2.1,jets.2.2.2 old degree seed⟩

end Returned

/-- A local sum over mixed pieces pays both the old primary overlap and
the actual number of occupied cut cells. Empty and repeated labels are
handled by the finite pair injection, before the velocity fees are added. -/
def mixedActiveSeedRate (degree : ℕ) (primary cuts word : ForcingSeedRate) : ForcingSeedRate :=
  ⟨cuts.coefficient*(1+2*primary.coefficient)^degree*word.coefficient,
    cuts.loss+(degree:ℝ≥0)*primary.loss+word.loss⟩

theorem forcingSeed_mixed_slot_mass {I Cut : Type*} [DecidableEq I] [DecidableEq Cut]
    (active : Finset I) (cells : Finset Cut) (cut : I → Cut) (labels : I → Label) (P : Finset κ)
    (degree r : ℕ) (f : I → ℝ) {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (primary pieces source : ForcingSeedRate) (many : primary.Pays h δ τ 0 (P.card:ℝ))
    (held : pieces.Pays h δ τ 0 (cells.card:ℝ)) (inCut : ∀ i ∈ active, cut i ∈ cells)
    (supported : ∀ i ∈ active, labels i ∈ integerPrimaryWords P degree)
    (unique : Set.InjOn (fun i ↦ (cut i,labels i)) (active:Set I))
    (single : ∀ i ∈ active, source.Pays h δ τ r (f i)) :
    (mixedActiveSeedRate degree primary pieces source).Pays h δ τ r (∑ i ∈ active,f i) := by
  have capCount (A : ForcingSeedRate) {x : ℝ} (p : A.Pays h δ τ 0 x) :
      x ≤ (A.coefficient:ℝ)*h^(-((A.loss:ℝ)*τ)) := by
    simpa only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one,neg_mul] using p.bound
  have hsingle : ∀ i ∈ active,
      f i ≤ (source.coefficient : ℝ) * h ^ (-((source.loss : ℝ) * τ)) * δ ^ (-3 * (r : ℝ) / 2) := by
    intro i hi
    refine (single i hi).bound.trans_eq ?_
    unfold ForcingSeedRate.value
    rw [neg_mul]
  have sum := mixedWord_active_source_price active cells cut labels P degree r f hh small hδ
    primary.coefficient.2 source.coefficient.2 pieces.coefficient.2 (mul_nonneg primary.loss.2 hτ)
    (capCount primary many) (capCount pieces held) inCut supported unique hsingle
  refine ⟨Finset.sum_nonneg (fun i hi ↦ (single i hi).nonneg), ?_⟩
  refine sum.trans_eq ?_
  unfold ForcingSeedRate.value mixedActiveSeedRate
  push_cast
  refine congrArg (· * _) (congrArg (HMul.hMul _) (congrArg (HPow.hPow h) ?_))
  simp only [NNReal.val_eq_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
  first | ring | (ring_nf; rfl)

/-- Adding the actual mean and dropping the zero-germ exterior yields
the mass of the same list of velocity slots used in the Gram. -/
theorem forcingSeed_weight_mass {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (fees : Option I → ℝ) (outside : ∀ i, i ∉ active → fees (some i) = 0)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (r : ℕ)
    (mean modes : ForcingSeedRate) (smoothPart : mean.Pays h δ τ r (fees none))
    (finitePart : modes.Pays h δ τ r (∑ i ∈ active,fees (some i))) :
    (mean.plus modes).Pays h δ τ r (∑ i,fees i) := by
  have all : (∑ i, fees (some i)) = ∑ i ∈ active,fees (some i) :=
    (Finset.sum_subset (Finset.subset_univ active) (fun i _ hi ↦ outside i hi)).symm
  rw [Fintype.sum_option,all]
  first | exact smoothPart.add hh small hδ hτ finitePart
        | simpa only [add_comm] using smoothPart.add hh small hδ hτ finitePart

/-- A strictly positive majorant can be elected for all words including
dormant ones. This adds one to the fixed coefficient and keeps the same
loss coefficient and physical degree. -/
def ForcingSeedRate.positiveRate (A : ForcingSeedRate) : ForcingSeedRate := ⟨1+A.coefficient,A.loss⟩

theorem ForcingSeedRate.positiveRate_spec (A : ForcingSeedRate) {h δ τ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (d : ℕ) : 0 < A.positiveRate.value h δ τ d ∧ A.value h δ τ d ≤ A.positiveRate.value h δ τ d := by
  have coef : (0:ℝ) < (1+(A.coefficient:ℝ)) := by positivity
  have hp := Real.rpow_pos_of_pos hh (-(A.loss:ℝ)*τ)
  have dp := Real.rpow_pos_of_pos hδ (-3*(d:ℝ)/2)
  constructor
  · exact mul_pos (mul_pos (by simpa [positiveRate] using coef) hp) dp
  · apply mul_le_mul_of_nonneg_right _ dp.le
    apply mul_le_mul_of_nonneg_right _ hp.le
    change (A.coefficient:ℝ) ≤ ((1+A.coefficient:ℝ≥0):ℝ)
    simp

/-- Elect precisely the two rate fields used in MixedStageInput.seedBound
once the raw geometric losses are fixed. The determinant, angular and
mean entries continue to be those selected for this stage. -/
def ForcingSeedRate.stageRates (A : ForcingSeedRate) (base : MixedStageRates) (τ : ℝ) : MixedStageRates :=
  { base with seed := A.positiveRate.coefficient, seedLoss := (A.loss:ℝ)*τ }

section Elected
variable {«ι» S V : Type*} {q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Word" => MixedIntegerWord κ «ι» S V n q
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)

/-- Create the two input fields and price before invoking the mixed
inverse. The body remains the true nonzero support of these very fields.
The window, old phases, determinant and shape geometry are inherited
from the geometric cell. -/
def MixedIntegerWord.withFoldedSeed («D» : Word) (rows : Rows) (rate : ForcingSeedRate)
    (h δ τ : ℝ) (i : Fin 3) : Word :=
  { «D» with forcing := rows, seed := rate.positiveRate.value h δ τ i.val }

/-- The algebraic stage bound and the genuine dual jet input hold for
the same elected word. The computed seed did not have to be known
before differentiating the old fields. -/
theorem MixedIntegerWord.withFoldedSeed_input («D» : Word) (rows : Rows) (N : ℕ) (ell : ℝ)
    {h δ τ actual : ℝ} (hh : 0 < h) (hδ : 0 < δ) (i : Fin 3)
    (rate : ForcingSeedRate) (template : MixedStageRates)
    (computed : IntegerReturnInput «D».domain «D».samples «D».outerBody ell N actual rows)
    (price : rate.Pays h δ τ i.val actual) :
    let out := «D».withFoldedSeed rows rate h δ τ i
    let chosen := rate.stageRates template τ
    0 < out.seed ∧ IntegerReturnInput out.domain out.samples out.outerBody ell N out.seed out.forcing ∧
      out.seed ≤ (chosen.seed:ℝ)*h^(-chosen.seedLoss)*δ^(-3*(i.val:ℝ)/2) := by
  intro out chosen
  have hp := rate.positiveRate_spec (τ := τ) hh hδ i.val
  have lift : actual ≤ out.seed := price.bound.trans hp.2
  refine ⟨hp.1,⟨computed.1,computed.2.1,computed.2.2.1,?_⟩,?_⟩
  · intro k hk z hz
    exact ⟨(computed.2.2.2 k hk z hz).1.trans lift,(computed.2.2.2 k hk z hz).2.trans lift⟩
  · apply le_of_eq
    dsimp only [out,chosen,withFoldedSeed,ForcingSeedRate.stageRates,ForcingSeedRate.positiveRate,ForcingSeedRate.value]
    rw [neg_mul]

/-- Elect the actual word used by MixedStageInput. Both folded rows
and the positive seed are computed from the old velocity tables on the
same geometric cell. No bound on a preexisting outgoing seed is supplied. -/
theorem elected_folded_word_from_velocity_tables
    («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (e ob : OpenPartialHomeomorph M X) (i : Fin 3) (mask : X → ℝ)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (one : (ell:ℝ) ≤ 1) (U : Set X)
    (openU : IsOpen U) (openΩ : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (T : ℝ≥0) (P : ℝ) (cutoff : ForcingJet N ell «D».domain «D».samples mask P)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (base : MixedStageRates) {h δ τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (maskPaid : cut.Pays h δ τ 0 P) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let rows := quarticFoldedSourceRows j ka kb kc e ob «D».label i mask
    let rate := foldedPhysicalSeedRate j N T cut R₁ R₂ R₃ i
    let out := «D».withFoldedSeed rows rate h δ τ i
    let prices := rate.stageRates base τ
    ContDiffOn ℝ ∞ R «D».domain → MapsTo R «D».domain U →
    (∀ z ∈ «D».samples, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k) →
    FullVelocityJetTable pa ob N ell U (R '' «D».samples) a → R₁.Pays h δ τ 0 (∑ l,a l) →
    (1 ≤ i.val → FullVelocityJetTable pb ob N ell U (R '' «D».samples) b ∧ R₂.Pays h δ τ 1 (∑ l,b l)) →
    (2 ≤ i.val → FullVelocityJetTable pc ob N ell U (R '' «D».samples) c ∧ R₃.Pays h δ τ 2 (∑ l,c l)) →
    out.forcing = rows ∧ out.label = «D».label ∧ 0 < out.seed ∧
      IntegerReturnInput «D».domain «D».samples «D».outerBody ell N out.seed out.forcing ∧
      out.seed ≤ (prices.seed:ℝ)*h^(-prices.seedLoss)*δ^(-3*(i.val:ℝ)/2) := by
  intro R rows rate out prices reg maps tr first primary second third
  have both := quarticFoldedSourceRows_prepaid_seed j ka kb kc e ob «D».label i mask N ell one U
    «D».domain «D».samples «D».outerBody openU openΩ inside a b c T P cutoff off cut R₁ R₂ R₃ hh small hδ hτ
    maskPaid reg maps tr first primary second third
  exact ⟨rfl,rfl,«D».withFoldedSeed_input rows N ell hh hδ i rate base both.1 both.2⟩

/-- Elect the two signed fourth-source rows on the original word when the
third weight's actual mean vanishes. Its entire incoming velocity price is
the sum over the installed modes, for every elected Fourier label. -/
theorem elected_fourth_word_from_zero_mean_modes
    («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (e ob : OpenPartialHomeomorph M X) (he : ob ∈ maximalAtlas (𝓘(ℝ,X)) ∞ M) (mask : X → ℝ)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (one : (ell:ℝ) ≤ 1) (U : Set X)
    (openU : IsOpen U) (target : U ⊆ ob.target) (openΩ : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Fin C.count → ℝ)
    (T : ℝ≥0) (P : ℝ) (cutoff : ForcingJet N ell «D».domain «D».samples mask P)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (base : MixedStageRates) {h δ τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (maskPaid : cut.Pays h δ τ 0 P)
    (mean : C.mean = 0) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let rows := quarticFoldedSourceRows j ka kb kc e ob «D».label 2 mask
    let rate := foldedPhysicalSeedRate j N T cut R₁ R₂ R₃ 2
    let out := «D».withFoldedSeed rows rate h δ τ 2
    let prices := rate.stageRates base τ
    ContDiffOn ℝ ∞ R «D».domain → MapsTo R «D».domain U →
    (∀ z ∈ «D».samples, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k) →
    FullVelocityJetTable pa ob N ell U (R '' «D».samples) a → R₁.Pays h δ τ 0 (∑ l,a l) →
    FullVelocityJetTable pb ob N ell U (R '' «D».samples) b → R₂.Pays h δ τ 1 (∑ l,b l) →
    (∀ l, ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).1) (c l) ∧
      ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).2) (c l)) →
    R₃.Pays h δ τ 2 (∑ l,c l) →
    out.forcing = rows ∧ out.label = «D».label ∧ 0 < out.seed ∧
      IntegerReturnInput «D».domain «D».samples «D».outerBody ell N out.seed out.forcing ∧
      out.seed ≤ (prices.seed:ℝ)*h^(-prices.seedLoss)*δ^(-3*(2:ℝ)/2) := by
  intro R rows rate out prices reg maps transition first firstPaid second secondPaid modes modePaid
  have samples : R '' «D».samples ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact maps (inside hz)
  have third := fullVelocityJetTable_of_zero_mean_modes pc ob he N ell U (R '' «D».samples)
    openU samples target mean c modes
  have total : R₃.Pays h δ τ 2 (∑ l : Option (Fin C.count),(Option.elim' 0 c) l) := by
    simpa only [Fintype.sum_option,Option.elim',zero_add,add_zero] using modePaid
  exact elected_folded_word_from_velocity_tables «D» j ka kb kc e ob 2 mask N ell one U openU openΩ inside
    a b (Option.elim' 0 c) T P cutoff off cut R₁ R₂ R₃ base hh small hδ hτ maskPaid
    reg maps transition first firstPaid (fun _ ↦ ⟨second,secondPaid⟩) (fun _ ↦ ⟨third,total⟩)

/-- The two tested rows of the elected fourth word use its positive seed
and the original physical powers. Both stress tests retain their actual
jet prices at the native width before the source is read at radius d. -/
theorem elected_fourth_word_tested_source_jets
    («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (e ob : OpenPartialHomeomorph M X) (he : ob ∈ maximalAtlas (𝓘(ℝ,X)) ∞ M) (mask : X → ℝ)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (one : (ell:ℝ) ≤ 1) (U : Set X)
    (openU : IsOpen U) (target : U ⊆ ob.target) (openΩ : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Fin C.count → ℝ)
    (T : ℝ≥0) (P : ℝ) (cutoff : ForcingJet N ell «D».domain «D».samples mask P)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (base : MixedStageRates) {h δ τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (maskPaid : cut.Pays h δ τ 0 P)
    (mean : C.mean = 0) (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples)
    (d : {s : ℝ // 0 < s}) (vp vq : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P₁ P₂ : ℝ)
    (jp : ForcingJet N ell «D».domain «D».samples vp P₁) (jq : ForcingJet N ell «D».domain «D».samples vq P₂) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let rows := quarticFoldedSourceRows j ka kb kc e ob «D».label 2 mask
    let rate := foldedPhysicalSeedRate j N T cut R₁ R₂ R₃ 2
    let out := «D».withFoldedSeed rows rate h δ τ 2
    let prices := rate.stageRates base τ
    let seedBudget := (prices.seed:ℝ)*h^(-prices.seedLoss)*δ^(-3*(2:ℝ)/2)
    let testCost := (2:ℝ)^N*(‖Lre‖*P₁+‖Lim‖*P₂)
    let source := integerReturnTestedSource «D».domain out.forcing vp vq Lre Lim
    ContDiffOn ℝ ∞ R «D».domain → MapsTo R «D».domain U →
    (∀ z ∈ «D».samples, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k) →
    FullVelocityJetTable pa ob N ell U (R '' «D».samples) a → R₁.Pays h δ τ 0 (∑ l,a l) →
    FullVelocityJetTable pb ob N ell U (R '' «D».samples) b → R₂.Pays h δ τ 1 (∑ l,b l) →
    (∀ l, ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).1) (c l) ∧
      ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).2) (c l)) →
    R₃.Pays h δ τ 2 (∑ l,c l) →
    out.forcing = rows ∧ out.label = «D».label ∧ 0 < out.seed ∧ out.seed ≤ seedBudget ∧
      ContDiff ℝ ∞ source ∧ tsupport source ⊆ «D».outerBody ∧ HasCompactSupport source ∧
      (∀ j ≤ N, ∀ z ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤
        ((d:ℝ)/ell)^j*(testCost*seedBudget)) ∧
      (∀ j ≤ N, ∀ z ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤
        (max 1 ((d:ℝ)/ell))^N*(testCost*seedBudget)) := by
  intro R rows rate out prices seedBudget testCost source reg maps transition first firstPaid second secondPaid modes modePaid
  obtain ⟨sameRows,sameLabel,positive,input,bound⟩ :=
    elected_fourth_word_from_zero_mean_modes «D» j ka kb kc e ob he mask N ell one U openU target openΩ inside
      a b c T P cutoff off cut R₁ R₂ R₃ base hh small hδ hτ maskPaid mean
      reg maps transition first firstPaid second secondPaid modes modePaid
  have tested := integerReturnInput_tested_source_jets «D».domain «D».samples «D».outerBody openΩ inside compact.isClosed
    body ell d N out.seed positive.le out.forcing input vp vq Lre Lim P₁ P₂ jp jq
  have cost0 : 0 ≤ testCost := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (norm_nonneg _) jp.budget.2.1) (mul_nonneg (norm_nonneg _) jq.budget.2.1))
  have testBound : ‖Lre‖*((2:ℝ)^N*out.seed*P₁)+‖Lim‖*((2:ℝ)^N*out.seed*P₂) ≤ testCost*seedBudget := by
    calc
      _ = testCost*out.seed := by dsimp only [testCost]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound cost0
  obtain ⟨smooth,support,exactWidth,allWidths⟩ := tested
  refine ⟨sameRows,sameLabel,positive,bound,smooth,support,compact.of_isClosed_subset isClosed_closure support,?_,?_⟩
  · intro k hk z hz
    exact (exactWidth k hk z hz).trans (mul_le_mul_of_nonneg_left testBound
      (pow_nonneg (div_nonneg d.property.le ell.property.le) k))
  · intro k hk z hz
    exact (allWidths k hk z hz).trans (mul_le_mul_of_nonneg_left testBound
      (pow_nonneg (zero_le_one.trans (le_max_left 1 ((d:ℝ)/ell))) N))

/-- The oscillator profile and the finite jet receipt come from the same
two tested fourth rows. Reading a coarse table at the installed band's
physical radius incurs a width factor of one. -/
theorem elected_fourth_word_rescaled_schwartz
    («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (e ob : OpenPartialHomeomorph M X) (he : ob ∈ maximalAtlas (𝓘(ℝ,X)) ∞ M) (mask : X → ℝ)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (one : (ell:ℝ) ≤ 1) (U : Set X)
    (openU : IsOpen U) (target : U ⊆ ob.target) (openΩ : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Fin C.count → ℝ)
    (T : ℝ≥0) (P : ℝ) (cutoff : ForcingJet N ell «D».domain «D».samples mask P)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (base : MixedStageRates) {h δ τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (maskPaid : cut.Pays h δ τ 0 P)
    (mean : C.mean = 0) (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples)
    (center : X) (d : {s : ℝ // 0 < s}) (vp vq : X → S) (Lre Lim : ℝ →L[ℝ] ℂ) (P₁ P₂ : ℝ)
    (jp : ForcingJet N ell «D».domain «D».samples vp P₁) (jq : ForcingJet N ell «D».domain «D».samples vq P₂) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let rows := quarticFoldedSourceRows j ka kb kc e ob «D».label 2 mask
    let rate := foldedPhysicalSeedRate j N T cut R₁ R₂ R₃ 2
    let out := «D».withFoldedSeed rows rate h δ τ 2
    let prices := rate.stageRates base τ
    let seedBudget := (prices.seed:ℝ)*h^(-prices.seedLoss)*δ^(-3*(2:ℝ)/2)
    let testCost := (2:ℝ)^N*(‖Lre‖*P₁+‖Lim‖*P₂)
    let source := integerReturnTestedSource «D».domain out.forcing vp vq Lre Lim
    let widthFactor := (max 1 ((d:ℝ)/ell))^N
    ContDiffOn ℝ ∞ R «D».domain → MapsTo R «D».domain U →
    (∀ z ∈ «D».samples, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k) →
    FullVelocityJetTable pa ob N ell U (R '' «D».samples) a → R₁.Pays h δ τ 0 (∑ l,a l) →
    FullVelocityJetTable pb ob N ell U (R '' «D».samples) b → R₂.Pays h δ τ 1 (∑ l,b l) →
    (∀ l, ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).1) (c l) ∧
      ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).2) (c l)) →
    R₃.Pays h δ τ 2 (∑ l,c l) →
    out.forcing = rows ∧ out.label = «D».label ∧ 0 < out.seed ∧ out.seed ≤ seedBudget ∧
      ∃ f : SchwartzMap X ℂ, (∀ y, f y = source (center+(d:ℝ) • y)) ∧
        tsupport source ⊆ «D».outerBody ∧ 0 ≤ widthFactor*(testCost*seedBudget) ∧
        (∀ j ≤ N, ∀ z ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤
          ((d:ℝ)/ell)^j*(testCost*seedBudget)) ∧
        (∀ j ≤ N, ∀ z ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤
          widthFactor*(testCost*seedBudget)) ∧
        (∀ a β : ℝ, 0 ≤ β → («D».exponent = a ∨ «D».exponent = a+2*β) →
          (d:ℝ) = Real.sqrt (h^«D».exponent) → (ell:ℝ) = Real.sqrt (h^a) → widthFactor = 1) := by
  intro R rows rate out prices seedBudget testCost source widthFactor reg maps transition first firstPaid second secondPaid modes modePaid
  obtain ⟨sameRows,sameLabel,positive,bound,smooth,supported,compactSource,exactWidth,uniform⟩ :=
    elected_fourth_word_tested_source_jets «D» j ka kb kc e ob he mask N ell one U openU target openΩ inside
      a b c T P cutoff off cut R₁ R₂ R₃ base hh small hδ hτ maskPaid mean compact body d vp vq Lre Lim P₁ P₂ jp jq
      reg maps transition first firstPaid second secondPaid modes modePaid
  let f := rescaledSchwartzOfCompactSource source smooth compactSource center d
  have cost0 : 0 ≤ testCost := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (norm_nonneg _) jp.budget.2.1) (mul_nonneg (norm_nonneg _) jq.budget.2.1))
  have width0 : 0 ≤ widthFactor := pow_nonneg (zero_le_one.trans (le_max_left 1 ((d:ℝ)/ell))) N
  refine ⟨sameRows,sameLabel,positive,bound,f.1,f.2,supported,
    mul_nonneg width0 (mul_nonneg cost0 (positive.le.trans bound)),exactWidth,uniform,?_⟩
  intro a β hβ band actualWidth coarseWidth
  have exponent : a ≤ «D».exponent := by
    rcases band with old | fine
    · exact old.ge
    · rw [fine]
      linarith only [hβ]
  have smaller : (d:ℝ) ≤ ell := by
    rw [actualWidth,coarseWidth]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hh small exponent)
  dsimp only [widthFactor]
  rw [max_eq_left ((div_le_one ell.property).2 smaller),one_pow]

/-- Test the elected fourth rows at two fixed vectors. Their literal norms
pay the tests at every order. On either physical band the uniform source
estimate uses the original seed budget with width factor one. -/
theorem elected_fourth_word_fixed_tests_rescaled_schwartz
    («D» : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (e ob : OpenPartialHomeomorph M X) (he : ob ∈ maximalAtlas (𝓘(ℝ,X)) ∞ M) (mask : X → ℝ)
    (N : ℕ) (ell : {s : ℝ // 0 < s}) (one : (ell:ℝ) ≤ 1) (U : Set X)
    (openU : IsOpen U) (target : U ⊆ ob.target) (openΩ : IsOpen «D».domain) (inside : «D».samples ⊆ «D».domain)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Fin C.count → ℝ)
    (T : ℝ≥0) (P : ℝ) (cutoff : ForcingJet N ell «D».domain «D».samples mask P)
    (off : ∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0)
    (cut R₁ R₂ R₃ : ForcingSeedRate) (base : MixedStageRates) {h δ τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ) (maskPaid : cut.Pays h δ τ 0 P)
    (mean : C.mean = 0) (compact : IsCompact «D».outerBody) (body : «D».outerBody ⊆ «D».samples)
    (center : X) (d : {s : ℝ // 0 < s}) (u v : S) (Lre Lim : ℝ →L[ℝ] ℂ) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let rows := quarticFoldedSourceRows j ka kb kc e ob «D».label 2 mask
    let rate := foldedPhysicalSeedRate j N T cut R₁ R₂ R₃ 2
    let out := «D».withFoldedSeed rows rate h δ τ 2
    let prices := rate.stageRates base τ
    let seedBudget := (prices.seed:ℝ)*h^(-prices.seedLoss)*δ^(-3*(2:ℝ)/2)
    let testCost := (2:ℝ)^N*(‖Lre‖*‖u‖+‖Lim‖*‖v‖)
    let source := integerReturnTestedSource «D».domain out.forcing (fun _ ↦ u) (fun _ ↦ v) Lre Lim
    let widthFactor := (max 1 ((d:ℝ)/ell))^N
    ContDiffOn ℝ ∞ R «D».domain → MapsTo R «D».domain U →
    (∀ z ∈ «D».samples, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ (T:ℝ)^k) →
    FullVelocityJetTable pa ob N ell U (R '' «D».samples) a → R₁.Pays h δ τ 0 (∑ l,a l) →
    FullVelocityJetTable pb ob N ell U (R '' «D».samples) b → R₂.Pays h δ τ 1 (∑ l,b l) →
    (∀ l, ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).1) (c l) ∧
      ForcingJet N ell U (R '' «D».samples) (fun z ↦ (fullIntegerVelocityOperators pc ob z (some l)).2) (c l)) →
    R₃.Pays h δ τ 2 (∑ l,c l) →
    out.forcing = rows ∧ out.label = «D».label ∧ 0 < out.seed ∧ out.seed ≤ seedBudget ∧
      ∃ f : SchwartzMap X ℂ, (∀ y, f y = source (center+(d:ℝ) • y)) ∧
        tsupport source ⊆ «D».outerBody ∧ 0 ≤ widthFactor*(testCost*seedBudget) ∧
        (∀ j ≤ N, ∀ z ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤
          ((d:ℝ)/ell)^j*(testCost*seedBudget)) ∧
        (∀ j ≤ N, ∀ z ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤
          widthFactor*(testCost*seedBudget)) ∧
        (∀ a β : ℝ, 0 ≤ β → («D».exponent = a ∨ «D».exponent = a+2*β) →
          (d:ℝ) = Real.sqrt (h^«D».exponent) → (ell:ℝ) = Real.sqrt (h^a) →
          widthFactor = 1 ∧ ∀ j ≤ N, ∀ z ∈ tsupport source,
            (d:ℝ)^j*‖iteratedFDeriv ℝ j source z‖ ≤ testCost*seedBudget) := by
  intro R rows rate out prices seedBudget testCost source widthFactor reg maps transition first firstPaid second secondPaid modes modePaid
  obtain ⟨sameRows,sameLabel,positive,bound,f,read,supported,nonnegative,exactWidth,uniform,bandWidth⟩ :=
    elected_fourth_word_rescaled_schwartz «D» j ka kb kc e ob he mask N ell one U openU target openΩ inside
      a b c T P cutoff off cut R₁ R₂ R₃ base hh small hδ hτ maskPaid mean compact body center d
      (fun _ ↦ u) (fun _ ↦ v) Lre Lim ‖u‖ ‖v‖ (ForcingJet.const u) (ForcingJet.const v)
      reg maps transition first firstPaid second secondPaid modes modePaid
  refine ⟨sameRows,sameLabel,positive,bound,f,read,supported,nonnegative,exactWidth,uniform,?_⟩
  intro coarse gap nonnegGap band radius coarseRadius
  have unit : widthFactor = 1 := bandWidth coarse gap nonnegGap band radius coarseRadius
  refine ⟨unit,?_⟩
  intro k hk z hz
  have charged : (d:ℝ)^k*‖iteratedFDeriv ℝ k source z‖ ≤ widthFactor*(testCost*seedBudget) :=
    uniform k hk z hz
  simpa only [unit,one_mul] using charged

end Elected

/-- A cutoff selected on cells of size h to the power of its geometric
loss has one such factor per derivative. The unscaled derivative table
and the observation radius determine its Nth order rate. -/
theorem forcingSeed_cutoff_rate (N : ℕ) (ell : {s : ℝ // 0 < s}) (smallWidth : (ell:ℝ) ≤ 1)
    (Ω Z : Set X) (mask : X → ℝ) (smooth : ContDiffOn ℝ ∞ mask Ω)
    (C b : ℝ≥0) (h δ τ : ℝ) (hh : 0 < h) (small : h ≤ 1) (hτ : 0 ≤ τ)
    (raw : ∀ k ≤ N, ∀ y ∈ Z, ‖iteratedFDeriv ℝ k mask y‖ ≤ (C:ℝ)*h^(-(k:ℝ)*(b:ℝ)*τ)) :
    let rate : ForcingSeedRate := ⟨C,(N:ℝ≥0)*b⟩
    ForcingJet N ell Ω Z mask (rate.value h δ τ 0) ∧ rate.Pays h δ τ 0 (rate.value h δ τ 0) := by
  intro rate
  have eq : rate.value h δ τ 0 = (C:ℝ)*h^(-(N:ℝ)*(b:ℝ)*τ) := by
    simp [rate,ForcingSeedRate.value,neg_mul]
  have fee : 0 ≤ rate.value h δ τ 0 := by rw [eq]; exact mul_nonneg C.2 (Real.rpow_nonneg hh.le _)
  refine ⟨⟨smooth,smooth.of_le (by simp),fee,?_⟩,⟨fee,le_rfl⟩⟩
  intro k hk z hz
  have order : (k:ℝ)*(b:ℝ)*τ ≤ (N:ℝ)*(b:ℝ)*τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) b.2) hτ
  rw [eq]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ell.property.le smallWidth)).trans
    (raw k hk z hz)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh small (by linarith only [order])) C.2)

/-- Apply a fixed chart transport tariff to an actual slot receipt.
It changes the coefficient while keeping the physical delta degree. -/
theorem ForcingSeedRate.Pays.chart {A : ForcingSeedRate} {h δ τ x y : ℝ} {r : ℕ}
    (hh : 0 < h) (hδ : 0 < δ) (fee : A.Pays h δ τ r x) (T : ℝ≥0)
    (pos : 0 ≤ y) (read : y ≤ (T:ℝ)*x) :
    ((ForcingSeedRate.fixed T).times A).Pays h δ τ r y := by
  have unit : (ForcingSeedRate.fixed T).Pays h δ τ 0 (T:ℝ) :=
    ForcingSeedRate.fixed_pays T.2 le_rfl
  simpa only [Nat.zero_add] using ((unit.mul hh hδ fee).down pos read)

/-- The slot list below is exactly one physical mean and the original
localized positions, each at its previously purchased fee. A chart
transition may have its own fixed tariff. -/
theorem forcingSeed_observed_mixed_weight_mass {I Cut : Type*} [Fintype I] [DecidableEq I] [DecidableEq Cut]
    (active : Finset I) (cells : Finset Cut) (cut : I → Cut) (labels : I → Label) (P : Finset κ)
    (degree r : ℕ) (fees : Option I → ℝ) (native : I → ℝ) {h δ τ : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (primary pieces word mean : ForcingSeedRate) (T : ℝ≥0)
    (many : primary.Pays h δ τ 0 (P.card:ℝ)) (held : pieces.Pays h δ τ 0 (cells.card:ℝ))
    (inCut : ∀ i ∈ active, cut i ∈ cells) (support : ∀ i ∈ active, labels i ∈ integerPrimaryWords P degree)
    (unique : Set.InjOn (fun i ↦ (cut i,labels i)) (active:Set I))
    (nativePaid : ∀ i ∈ active, word.Pays h δ τ r (native i))
    (transferred : ∀ i ∈ active, 0 ≤ fees (some i) ∧ fees (some i) ≤ (T:ℝ)*native i)
    (off : ∀ i, i ∉ active → fees (some i) = 0) (meanPaid : mean.Pays h δ τ r (fees none)) :
    (mean.plus (mixedActiveSeedRate degree primary pieces ((ForcingSeedRate.fixed T).times word))).Pays
      h δ τ r (∑ i,fees i) := by
  apply forcingSeed_weight_mass active fees off hh small hδ hτ r _ _ meanPaid
  apply forcingSeed_mixed_slot_mass active cells cut labels P degree r (fun i ↦ fees (some i))
    hh small hδ hτ primary pieces _ many held inCut support unique
  intro i hi
  exact (nativePaid i hi).chart hh hδ T (transferred i hi).1 (transferred i hi).2

section SelectedGrid

variable {«ι» Base : Type*} [Fintype Base] [DecidableEq Base]
variable (L : MixedPhysicalSite κ «ι» n M) (U V Z : MixedPhysicalWeight κ n M)
  (cover : MixedPrimaryCover L U) (i : Fin 3)
variable (base : Base → OpenPartialHomeomorph M (E n)) (originalWindow : Base → Set M)
  (o : Base → (E n)) (spacing : {s : ℝ // 0 < s}) (I : Finset (Base × (Fin n → ℤ)))
  («π» : SmoothPartitionOfUnity I 𝓘(ℝ,(E n)) M univ)
  (subordinate : «π».IsSubordinate (fun c ↦ nativeGridWindow (base c.val.1) (originalWindow c.val.1)
    (o c.val.1) spacing c.val.2))
  (origin : I → «ι») (window cell : I → Set (E n))
local notation "poolₛ" => (Finset.univ.image cover.primary)
local notation "paletteₛ" => (fun c : I ↦ fourierCellPrimaryPalette L U cover (origin c) (window c))
local notation "labelsₛ" => (fun c : I ↦ selectedReturnWordSet (paletteₛ c) (i.val+2) (cell c)
  (L.forcing U V Z i (origin c)))
local notation "Slotₛ" => Fin (Fintype.card (MixedGridEntries labelsₛ))
local notation "cutₛ" => mixedGridCell labelsₛ
local notation "labelₛ" => mixedGridLabel labelsₛ
variable (source :
    let selected := fun c : I ↦ selectedReturnWordSet (fourierCellPrimaryPalette L U cover (origin c) (window c))
      (i.val+2) (cell c) (L.forcing U V Z i (origin c))
    Fin (Fintype.card (MixedGridEntries selected)) → «ι»)
  (body :
    let selected := fun c : I ↦ selectedReturnWordSet (fourierCellPrimaryPalette L U cover (origin c) (window c))
      (i.val+2) (cell c) (L.forcing U V Z i (origin c))
    Fin (Fintype.card (MixedGridEntries selected)) → Set (E n))
  (carried :
    let selected := fun c : I ↦ selectedReturnWordSet (fourierCellPrimaryPalette L U cover (origin c) (window c))
      (i.val+2) (cell c) (L.forcing U V Z i (origin c))
    ∀ a, (L.chart (source a)).symm '' body a ⊆ tsupport («π» (mixedGridCell selected a)))
  (b : «ι») (z : (E n))
local notation "activeₛ" => activeIntegerPacketModes L.chart source body b z
local notation "primaryₛ" => ForcingSeedRate.fixed (U.weight.count : ℝ≥0)
local notation "cutsₛ" => ForcingSeedRate.fixed ((Fintype.card Base : ℝ≥0)*2^n)

include subordinate carried in
/-- The fixed list of primary marks covers every whole-cell palette. The
grid overlap counts the distinct occupied cells, and the dependent grid
index counts each selected cell and label pair once. -/
theorem selectedGrid_occupied_seed_geometry :
    ((poolₛ).card:ℝ) ≤ U.weight.count ∧
    (((activeₛ).image cutₛ).card:ℝ) ≤ (Fintype.card Base:ℝ)*2^n ∧
    (∀ a, labelₛ a ∈ integerPrimaryWords poolₛ (i.val+2)) ∧
    Injective (fun a ↦ (cutₛ a,labelₛ a)) := by
  classical
  have marks : (poolₛ).card ≤ U.weight.count :=
    Finset.card_image_le.trans_eq (by simp)
  have occupied : (activeₛ).image cutₛ ⊆ «π».fintsupport ((L.chart b).symm z) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    exact («π».mem_fintsupport_iff _ _).2 (carried a (Finset.mem_filter.mp ha).2)
  have overlap := (Finset.card_le_card occupied).trans
    (nativeGrid_partition_overlap base originalWindow o spacing I «π» subordinate ((L.chart b).symm z))
  refine ⟨by exact_mod_cast marks,by exact_mod_cast overlap,?_,mixedGridCell_label_injective labelsₛ⟩
  apply mixedGridLabel_ancestry paletteₛ (i.val+2) cell (fun c ↦ L.forcing U V Z i (origin c)) poolₛ
  intro c k hk
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

include subordinate carried in
/-- Charge the native seeds on these occupied component slots to the
fixed-mark and native-grid rates, before the chart transport. -/
theorem selectedGrid_occupied_seed_mass (r : ℕ) (fee : Slotₛ → ℝ) (word : ForcingSeedRate)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (each : ∀ a ∈ activeₛ, word.Pays h δ τ r (fee a)) :
    (mixedActiveSeedRate (i.val+2) primaryₛ cutsₛ word).Pays h δ τ r (∑ a ∈ activeₛ,fee a) := by
  classical
  obtain ⟨marks,occupied,ancestry,unique⟩ := selectedGrid_occupied_seed_geometry
    L U V Z cover i base originalWindow o spacing I «π» subordinate origin window cell source body carried b z
  apply forcingSeed_mixed_slot_mass activeₛ ((activeₛ).image cutₛ) cutₛ labelₛ poolₛ (i.val+2) r fee
    hh small hδ hτ primaryₛ cutsₛ word (ForcingSeedRate.fixed_pays (by positivity) marks)
    (ForcingSeedRate.fixed_pays (by positivity) (by simpa using occupied))
    (fun a ha ↦ Finset.mem_image_of_mem _ ha) (fun a _ ↦ ancestry a) unique.injOn each

include subordinate carried in
/-- Add the actual mean and charted mode fees on this selected grid. The
fixed-mark and occupied-cut factors are the same as in its native seed
purchase. The positions outside the observer retain their zero fee. -/
theorem forcingSeed_observed_selected_grid_weight_mass (r : ℕ) (fees : Option Slotₛ → ℝ) (native : Slotₛ → ℝ)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (word mean : ForcingSeedRate) (T : ℝ≥0)
    (nativePaid : ∀ a ∈ activeₛ, word.Pays h δ τ r (native a))
    (transferred : ∀ a ∈ activeₛ, 0 ≤ fees (some a) ∧ fees (some a) ≤ (T:ℝ)*native a)
    (off : ∀ a, a ∉ activeₛ → fees (some a) = 0) (meanPaid : mean.Pays h δ τ r (fees none)) :
    (mean.plus (mixedActiveSeedRate (i.val+2) primaryₛ cutsₛ ((ForcingSeedRate.fixed T).times word))).Pays
      h δ τ r (∑ a,fees a) := by
  apply forcingSeed_weight_mass activeₛ fees off hh small hδ hτ r _ _ meanPaid
  apply selectedGrid_occupied_seed_mass L U V Z cover i base originalWindow o spacing I «π» subordinate
    origin window cell source body carried b z r (fun a ↦ fees (some a)) _ hh small hδ hτ
  intro a ha
  exact (nativePaid a ha).chart hh hδ T (transferred a ha).1 (transferred a ha).2

end SelectedGrid

/-- Propagate the actual source receipts in chronological weight order.
The first prior source feeds the second velocity list, then the second
source feeds the third list. The mean and occupied-cell rates are supplied
separately from the unit inverse and its material partitions. -/
def quarticSuccessiveSeedRates {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : Fin 3 → ℕ) (T : Fin 3 → ℝ≥0)
    (mask : Fin 3 → ForcingSeedRate) (primary : ForcingSeedRate)
    (primaryCount : ForcingSeedRate) (cuts word mean : Fin 2 → ForcingSeedRate) (chart : Fin 2 → ℝ≥0) :
    (Fin 3 → ForcingSeedRate) × (Fin 3 → ForcingSeedRate) :=
  let z := ForcingSeedRate.fixed 0
  let first := foldedPhysicalSeedRate j (N 0) (T 0) (mask 0) primary z z 0
  let secondVel := (mean 0).plus (mixedActiveSeedRate 2 primaryCount (cuts 0) ((ForcingSeedRate.fixed (chart 0)).times (first.positiveRate.times (word 0))))
  let second := foldedPhysicalSeedRate j (N 1) (T 1) (mask 1) primary secondVel z 1
  let thirdVel := (mean 1).plus (mixedActiveSeedRate 3 primaryCount (cuts 1) ((ForcingSeedRate.fixed (chart 1)).times (second.positiveRate.times (word 1))))
  let third := foldedPhysicalSeedRate j (N 2) (T 2) (mask 2) primary secondVel thirdVel 2
  (![first,second,third],![primary,secondVel,thirdVel])

/-- Choose beta and eta only after the finite grade-dependent source
and count loss coefficients have been computed. Each stage's full
MixedStageInput.reserve then fits in its paper allowance. -/
theorem exists_seed_feedback_parameters (n r : ℕ) :
    ∃ L : ℕ, 4 < ((L+1:ℕ):ℝ)*physicalFeedbackMargin r ∧ 3 ≤ physicalFeedbackGain r*((L+1:ℕ):ℝ) ∧
      ∀ (primary : ℝ≥0) (cuts : Fin 3 → ℝ≥0) (seed : Fin 3 → ForcingSeedRate),
      ∃ P : PhysicalFeedbackParameters n r, ∀ i : Fin 3,
        (cuts i:ℝ)*(P.β+P.η)+((i.val+2:ℕ):ℝ)*((primary:ℝ)*(P.β+P.η))+
          ((seed i).loss:ℝ)*(P.β+P.η) ≤ 1/40 := by
  obtain ⟨L,d,gain,buy⟩ := exists_physicalFeedback_parameters n r
  refine ⟨L,d,gain,?_⟩
  intro primary cuts seed
  let total := fun i : Fin 3 ↦ (cuts i:ℝ)+((i.val+2:ℕ):ℝ)*(primary:ℝ)+((seed i).loss:ℝ)
  obtain ⟨P,paid⟩ := buy Finset.univ total
  refine ⟨P,?_⟩
  intro i
  have less := paid i (Finset.mem_univ i)
  unfold total at less
  linarith only [show (cuts i:ℝ)*(P.β+P.η)+((i.val+2:ℕ):ℝ)*((primary:ℝ)*(P.β+P.η))+
    ((seed i).loss:ℝ)*(P.β+P.η) =
    ((cuts i:ℝ)+((i.val+2:ℕ):ℝ)*(primary:ℝ)+((seed i).loss:ℝ))*(P.β+P.η) by ring,less]

#print axioms elected_folded_word_from_velocity_tables
#print axioms elected_fourth_word_from_zero_mean_modes
#print axioms elected_fourth_word_tested_source_jets
#print axioms elected_fourth_word_rescaled_schwartz
#print axioms elected_fourth_word_fixed_tests_rescaled_schwartz
#print axioms normalized_fourth_seed_fee
#print axioms forcingSeed_observed_mixed_weight_mass
#print axioms selectedGrid_occupied_seed_geometry
#print axioms selectedGrid_occupied_seed_mass
#print axioms forcingSeed_observed_selected_grid_weight_mass
#print axioms quarticFoldedSourceRows_prepaid_seed
#print axioms exists_purchasedWord_seed_rate
#print axioms exists_rawWord_native_velocity_price_of_germ
#print axioms exists_rawWord_native_velocity_price
#print axioms exists_purchasedWord_velocity_prices_by_order
#print axioms exists_purchasedWord_native_velocity_proportional
#print axioms exists_purchasedWord_velocity_proportional
#print axioms forcingSeed_mixed_slot_mass
#print axioms MixedIntegerWord.withFoldedSeed_input
#print axioms exists_seed_feedback_parameters
end CriticalEmbedding.Convergence
end

