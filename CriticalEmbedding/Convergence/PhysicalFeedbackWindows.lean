import CriticalEmbedding.Convergence.PhysicalIntegerFeedback
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Convergence.PhysicalFiniteContinuation

/-! The depth is fixed from the inherited block exponent. The finite losses of
the required derivative orders can then enter the choice of the two sampling
exponents. The last threshold pays the stress reading and transport operators
of the fixed source charts. Active labels may be selected after that threshold. -/
noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

def physicalFeedbackMargin (r : ℕ) : ℝ := (32/10000)*blockExponent r

theorem physicalFeedbackMargin_pos (r : ℕ) : 0 < physicalFeedbackMargin r :=
  mul_pos (by norm_num) (blockExponent_pos r)

def physicalFeedbackGain (r : ℕ) : ℝ := 3*physicalFeedbackMargin r/4

theorem physicalFeedbackGain_pos (r : ℕ) : 0 < physicalFeedbackGain r := by
  unfold physicalFeedbackGain
  linarith only [physicalFeedbackMargin_pos r]

structure PhysicalFeedbackParameters (n r : ℕ) where
  β : ℝ
  η : ℝ
  beta_pos : 0 < β
  eta_pos : 0 < η
  fine_width : 2*β ≤ blockExponent r/4096
  determinant_loss : η+2*(n : ℝ)*β ≤ physicalFeedbackMargin r/4

def PhysicalFeedbackParameters.detLoss {n r : ℕ} (P : PhysicalFeedbackParameters n r) : ℝ :=
  P.η+2*(n : ℝ)*P.β

/-- The derivative order appearing in any of the finite loss coefficients may
depend on L. All these coefficients are supplied before β and η are selected. -/
theorem exists_physicalFeedback_parameters (n r : ℕ) :
    ∃ L : ℕ, 4 < ((L+1 : ℕ) : ℝ)*physicalFeedbackMargin r ∧
      3 ≤ physicalFeedbackGain r*((L+1 : ℕ) : ℝ) ∧
      ∀ {«D» : Type*} (I : Finset «D») (loss : «D» → ℝ), ∃ P : PhysicalFeedbackParameters n r,
        ∀ i ∈ I, loss i*(P.β+P.η) ≤ 1/160 := by
  classical
  obtain ⟨L,depth,gain⟩ := exists_integerReturn_depth (physicalFeedbackMargin_pos r)
  refine ⟨L,depth,gain _ le_rfl,?_⟩
  intro «D» I loss
  let K : ℝ := ∑ i ∈ I, max 0 (loss i)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
  have hn : 0 < 4*(1+2*(n : ℝ)) := by positivity
  have hden : 0 < 320*(1+K) := by positivity
  let t := min (blockExponent r/8192)
    (min (physicalFeedbackMargin r/(4*(1+2*(n : ℝ)))) (1/(320*(1+K))))
  have ht : 0 < t := lt_min (div_pos (blockExponent_pos r) (by norm_num))
    (lt_min (div_pos (physicalFeedbackMargin_pos r) hn) (div_pos zero_lt_one hden))
  have width : t ≤ blockExponent r/8192 := min_le_left _ _
  have det := (le_div_iff₀ hn).mp ((min_le_right _ _).trans (min_le_left _ _) :
    t ≤ physicalFeedbackMargin r/(4*(1+2*(n : ℝ))))
  have fee := (le_div_iff₀ hden).mp ((min_le_right _ _).trans (min_le_right _ _) :
    t ≤ 1/(320*(1+K)))
  refine ⟨⟨t,t,ht,ht,by linarith only [width],by nlinarith only [det]⟩,?_⟩
  intro i hi
  have bound : loss i ≤ K := (le_max_right _ _).trans
    (Finset.single_le_sum (s := I) (f := fun j ↦ max 0 (loss j)) (fun _ _ ↦ le_max_left _ _) hi)
  change loss i*(t+t) ≤ 1/160
  have major := mul_le_mul_of_nonneg_right bound (show 0 ≤ t+t by linarith only [ht])
  nlinarith only [major,fee,ht]

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

variable {A : BufferedScalarAtlas «ι» n M} {s : {v : ℝ // 0 < v}} {hs : (s : ℝ) ≤ 1}
  {B : ℕ → TransferBlock} {σ : ℝ} {r : ℕ}

/-- Margin left after paying the actual incoming and smoothing exponents. -/
theorem PhysicalIterationStandard.feedback_margin
    {c : «ι» → E n} {metric : MetricData} {Fstar : M → E (criticalDim n)}
    {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (exp : (B r).ε = blockExponent r/2048) :
    physicalFeedbackMargin r < blockExponent r/2-p.incomingExponent-(B r).ε := by
  rw [exp]
  unfold physicalFeedbackMargin
  have incoming : p.incomingExponent ≤
      blockExponent r * ((64 / 129 : ℝ) * (1 + 1 / 4096)) := std.2
  linarith only [incoming,blockExponent_pos r]

/-- The determinant reserve is a measured input of the operation. The two
width ratios, the exit velocity reserve and the smoothing band are consequences
for the very same block, independently of the label's derivative order. -/
theorem PhysicalIterationStandard.feedback_windows
    {c : «ι» → E n} {metric : MetricData} {Fstar : M → E (criticalDim n)}
    {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (exp : (B r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r)
    {C Δ x : ℝ} (hC : 0 < C) (reserve : p.amplitude^P.detLoss ≤ C*Δ)
    (label : x = blockExponent r ∨ x = blockExponent r+2*P.β) :
    let h := p.amplitude
    let b := p.width*h^(B r).ε
    let v := h^(blockExponent r+2*P.β)
    let w := h^x
    let ell := Real.sqrt w
    0 < Δ ∧ 0 < ell ∧ ell ≤ b ∧ b ≤ 1 ∧ v ≤ w ∧ w ≤ 1 ∧
      v^(1/2 : ℝ) ≤ C*Δ ∧ ell/(b*Δ) ≤ C*h^(physicalFeedbackGain r) ∧
      w/(ell*Δ) ≤ C*h^(physicalFeedbackGain r) := by
  intro h b v w ell
  have hh : 0 < h := p.positive
  have h1 : h ≤ 1 := p.small.le
  have gap := std.feedback_margin exp
  have hε : 0 ≤ (B r).ε := by rw [exp]; exact div_nonneg (blockExponent_pos r).le (by norm_num)
  have ha : blockExponent r ≤ x := by rcases label with e | e <;> rw [e] <;> linarith only [P.beta_pos]
  have dsmall : P.detLoss ≤ physicalFeedbackMargin r/4 := P.determinant_loss
  have positive : 0 < C*Δ := (Real.rpow_pos_of_pos hh _).trans_le reserve
  have hΔ : 0 < Δ := pos_of_mul_pos_right positive hC.le
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have hell : 0 < ell := Real.sqrt_pos.2 hw
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos hh _)
  have b1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) p.width_le_one).trans
    (Real.rpow_le_one hh.le h1 hε)
  have hbell : b = h^(p.incomingExponent+(B r).ε) := (Real.rpow_add hh _ _).symm
  have root : ell = h^(x/2) := by
    change Real.sqrt (h^x) = _
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le]
    congr 1
    ring
  have hg : 0 < physicalFeedbackMargin r := physicalFeedbackMargin_pos r
  have eb : ell ≤ b := by
    rw [root,hbell]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [gap,ha,hg])
  have price : ell/b ≤ h^(physicalFeedbackGain r+P.detLoss) := by
    rw [root,hbell,← Real.rpow_sub hh]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    unfold physicalFeedbackGain
    linarith only [gap,ha,dsmall]
  have rb : ell/(b*Δ) ≤ C*h^(physicalFeedbackGain r) := by
    rw [← div_div]
    apply (div_le_iff₀ hΔ).2
    calc
      _ ≤ h^(physicalFeedbackGain r+P.detLoss) := price
      _ = h^(physicalFeedbackGain r)*h^P.detLoss := Real.rpow_add hh _ _
      _ ≤ h^(physicalFeedbackGain r)*(C*Δ) := mul_le_mul_of_nonneg_left reserve (Real.rpow_nonneg hh.le _)
      _ = _ := by ring
  have old := integerReturn_paper_windows hh h1 (blockExponent_pos r).le P.beta_pos.le hΔ reserve
    (g := physicalFeedbackGain r)
    (by unfold physicalFeedbackGain; linarith only [gap,dsmall,p.nonnegativeExponent,hε])
    (by linarith only [gap,dsmall,P.beta_pos,p.nonnegativeExponent,hε,hg]) label
  exact ⟨hΔ,hell,eb,b1,old.1,old.2.1,old.2.2.1,rb,by simpa only [root] using old.2.2.2⟩

/-- A finite chart and order table fixed before the active label set. It bounds
both the bare transport in the last error and the stress read of each internal
transport, including the case of a vanishing stress read. -/
def physicalFeedbackTransportPrice {«D» V : Type*} [Fintype «D»] [SeminormedAddCommGroup V]
    (transport : «D» → ℝ) (read : «D» → V) : ℝ :=
  1+∑ i : «D», max 0 (transport i)*(1+‖read i‖)

theorem physicalFeedbackTransportPrice_spec {«D» V : Type*} [Fintype «D»] [SeminormedAddCommGroup V]
    (transport : «D» → ℝ) (read : «D» → V) :
    1 ≤ physicalFeedbackTransportPrice transport read ∧
      ∀ i, transport i ≤ physicalFeedbackTransportPrice transport read ∧
        ‖read i‖*transport i ≤ physicalFeedbackTransportPrice transport read := by
  classical
  let f := fun i ↦ max 0 (transport i)*(1+‖read i‖)
  have hf (i : «D») : 0 ≤ f i := mul_nonneg (le_max_left _ _) (by positivity)
  have sum0 : 0 ≤ ∑ j : «D», f j := Finset.sum_nonneg (fun i _ ↦ hf i)
  change 1 ≤ 1+∑ j : «D», f j ∧ _
  refine ⟨by linarith only [sum0],?_⟩
  intro i
  have bound : f i ≤ ∑ j : «D», f j := Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)
  have big : f i ≤ physicalFeedbackTransportPrice transport read := by
    change f i ≤ 1+∑ j : «D», f j
    linarith only [bound]
  have price := le_max_right 0 (transport i)
  have pos := le_max_left 0 (transport i)
  have hn := norm_nonneg (read i)
  constructor
  · apply le_trans _ big
    dsimp [f]
    nlinarith only [price,mul_nonneg pos hn]
  · apply le_trans _ big
    dsimp [f]
    nlinarith only [mul_le_mul_of_nonneg_left price hn,pos]

/-- One threshold is chosen after the fixed source-order prices. It also pays
the unit constant needed to put the cutoff radius inside the determinant band. -/
def physicalFeedbackEntryCap (r : ℕ) (C Ct : ℝ) : ℝ :=
  fixedSourceThreshold (C*Ct) (physicalFeedbackGain r) 1

theorem physicalFeedbackEntryCap_spec {r : ℕ} {C Ct : ℝ} (hC : 0 < C) (hCt : 1 ≤ Ct) :
    0 < physicalFeedbackEntryCap r C Ct ∧ physicalFeedbackEntryCap r C Ct < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ physicalFeedbackEntryCap r C Ct →
        Ct*(C*h^(physicalFeedbackGain r)) ≤ 1 ∧ C*h^(physicalFeedbackGain r) ≤ 1 := by
  have K : 0 ≤ C*Ct := mul_nonneg hC.le (zero_le_one.trans hCt)
  obtain ⟨hp,hs,pay⟩ := fixedSourceThreshold_spec K (physicalFeedbackGain_pos r) zero_lt_one
  refine ⟨hp,hs,?_⟩
  intro h hh cap
  have paid := pay h 1 hh cap zero_lt_one le_rfl 1 le_rfl (C*Ct) K le_rfl
  simp only [one_mul,pow_one] at paid
  have full : Ct*(C*h^(physicalFeedbackGain r)) ≤ 1 := calc
    _ = h^(physicalFeedbackGain r)*(C*Ct) := by ring
    _ ≤ 1 := paid
  exact ⟨full,(le_mul_of_one_le_left (mul_nonneg hC.le (Real.rpow_nonneg hh.le _)) hCt).trans full⟩

/-- At the same entry threshold the source cutoff also fits inside the
sampled determinant reserve, as required by the transported shape rows. -/
theorem PhysicalIterationStandard.feedback_cutoff_le_det
    {c : «ι» → E n} {metric : MetricData} {Fstar : M → E (criticalDim n)}
    {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (exp : (B r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r)
    {C Ct Δ x : ℝ} (hC : 0 < C) (hCt : 1 ≤ Ct)
    (cap : p.amplitude ≤ physicalFeedbackEntryCap r C Ct) (reserve : p.amplitude^P.detLoss ≤ C*Δ)
    (label : x = blockExponent r ∨ x = blockExponent r+2*P.β) :
    Real.sqrt (p.amplitude^x) ≤ Δ := by
  obtain ⟨hd,_,_,b1,_,_,_,ratio,_⟩ := std.feedback_windows exp P hC reserve label
  have small := ((physicalFeedbackEntryCap_spec hC hCt).2.2 _ p.positive cap).2
  have den := mul_pos (mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive ((B r).ε))) hd
  exact ((div_le_one den).mp (ratio.trans small)).trans (mul_le_of_le_one_left hd.le b1)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev windowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] windowDualSeminorm

private abbrev windowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] windowFormSeminorm

private abbrev windowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] windowFormNorm

private abbrev windowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] windowFormSpace

private abbrev windowReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] windowReaderNorm

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)

/-- Prices of the actual repeated rows at the elected carrier, from the
unit-source solver. The scalar sequence appearing here is the one summed
in the component fees below. -/
theorem PhysicalIterationStandard.feedback_rows
    {c : «ι» → E n} {metric : MetricData} {Fstar : M → E (criticalDim n)}
    {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (exp : (B r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r)
    {C Δ x Cslow : ℝ} (hC : 0 < C) (reserve : p.amplitude^P.detLoss ≤ C*Δ)
    (label : x = blockExponent r ∨ x = blockExponent r+2*P.β)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) {k : ℕ} (shape : X → S →L[ℝ] E k)
    (mixed : (y : X) → StrongDual ℝ X →L[ℝ] StrongDual ℝ (shape y).ker)
    {Ω Z K : Set X} (openΩ : IsOpen Ω) (closed : IsClosed K) (sample : Z ⊆ Ω)
    (bij : ∀ z ∈ Ω, Function.Bijective (mixed z))
    (m L : ℕ) {seed : ℝ} (hu : 0 < seed) (hslow : 0 ≤ Cslow) (T : Rows)
    (initial : IntegerReturnInput Ω Z K (Real.sqrt (p.amplitude^x)) (m+3+L) seed T)
    (unit : ∀ g, m+2 ≤ g → g ≤ m+2+L → ∀ Q : Rows,
      IntegerReturnInput Ω Z K (Real.sqrt (p.amplitude^x)) (g+1) 1 Q →
      IntegerReturnSlowTransport Ω Z (Real.sqrt (p.amplitude^x)) Δ g Cslow G
        (integerReturnCovectors shape mixed Q)) :
    let w := p.amplitude^x
    let ell := Real.sqrt w
    let t := max 1 (‖integerFeedbackStressRead j‖*Cslow)
    let rows := integerReturnRows j w G shape mixed T
    ∀ l ≤ L, IntegerReturnInput Ω Z K ell (m+3+(L-l))
      ((t*(w/(ell*Δ)))^l*seed) (rows l) := by
  obtain ⟨hd,he,_⟩ := std.feedback_windows exp P hC reserve label
  exact integerReturnRows_finite_budget j G shape mixed openΩ closed sample bij he hd
    (Real.rpow_pos_of_pos p.positive x) hu hslow m L T initial unit

/-- Sum the fees using the actual repeated-row budgets. A label selects
one of the fixed source readings and its transport price for this finite
order. The amplitude threshold does not use the number of active labels. -/
theorem PhysicalIterationStandard.integerReturn_fees {«D» J : Type*} [Fintype «D»]
    {c : «ι» → E n} {metric : MetricData} {Fstar : M → E (criticalDim n)}
    {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (exp : (B r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r)
    (ident : «D» → S ≃ₗ[ℝ] SymmetricSquare X) (transport : «D» → ℝ)
    (I : Finset J) (kind : J → «D») (x Δ seed : J → ℝ) (L m k : ℕ) (grade : J → ℕ → ℕ)
    {C T μ fast CT Cnor modulated : ℝ} (hC : 0 < C)
    (cap : p.amplitude ≤ physicalFeedbackEntryCap r C
      (physicalFeedbackTransportPrice transport (fun d ↦ integerFeedbackStressRead (ident d))))
    (label : ∀ j ∈ I, x j = blockExponent r ∨ x j = blockExponent r+2*P.β)
    (reserve : ∀ j ∈ I, p.amplitude^P.detLoss ≤ C*Δ j) (hseed : ∀ j ∈ I, 0 ≤ seed j)
    (hT : 0 ≤ T) (hfast : 0 ≤ fast) (hCT : 0 ≤ CT) (hCnor : 0 ≤ Cnor) (hmod : 0 ≤ modulated) :
    let h := p.amplitude
    let v := h^(blockExponent r+2*P.β)
    let w := fun j ↦ h^(x j)
    let ell := fun j ↦ Real.sqrt (w j)
    let read := fun d ↦ integerFeedbackStressRead (ident d)
    let Ct := physicalFeedbackTransportPrice transport read
    let u := fun j (l : ℕ) ↦
      (max 1 (‖read (kind j)‖*transport (kind j))*(w j/(ell j*Δ j)))^l*seed j
    let pos := packetTransitionPrice T (m+2)
    let tensorCost := packetTransportPrice T k
    let movement := fun j l ↦ Endpoint.integerModeNativePrice (w j) v (grade j l)
      (integerReturnRawValue μ (w j) (Δ j) fast CT Cnor (u j l))
      (integerReturnRawVelocity μ (w j) (Δ j) fast CT Cnor (u j l))
    let tail := fun j ↦ Endpoint.integerModeWidthCost (w j) v (grade j L) *
      integerReturnRawError (w j) (ell j) (Δ j) modulated Ct (u j L)
    (∑ j ∈ I, pos * ∑ l ∈ Finset.range (L+1), movement j l) ≤
      (pos*((L+1 : ℕ) : ℝ)*(fast*(|μ| * CT+Cnor)*C))*v^(-3/2 : ℝ)*(∑ j ∈ I, seed j) ∧
    (∑ j ∈ I, tensorCost*tail j) ≤
      (tensorCost*(modulated*(Ct*C)^(L+1)))*h^(physicalFeedbackGain r*((L+1 : ℕ) : ℝ))*(∑ j ∈ I, seed j) := by
  classical
  intro h v w ell read Ct u pos tensorCost movement tail
  have fixed := physicalFeedbackTransportPrice_spec transport read
  have hCt : 1 ≤ Ct := fixed.1
  have small := ((physicalFeedbackEntryCap_spec hC hCt).2.2 h p.positive cap).1
  have band (j : J) (hj : j ∈ I) :
      v ≤ w j ∧ w j ≤ 1 ∧ 0 < ell j ∧ 0 < Δ j ∧
        v^(1/2 : ℝ) ≤ C*Δ j ∧ w j/(ell j*Δ j) ≤ C*h^(physicalFeedbackGain r) := by
    obtain ⟨hd,he,_,_,vw,w1,det,_,slow⟩ := std.feedback_windows exp P hC (reserve j hj) (label j hj)
    exact ⟨vw,w1,he,hd,det,slow⟩
  have ratio0 (j : J) (hj : j ∈ I) : 0 ≤ w j/(ell j*Δ j) := by
    obtain ⟨_,_,he,hd,_⟩ := band j hj
    exact div_nonneg (Real.rpow_nonneg p.positive.le _) (mul_nonneg he.le hd.le)
  have u0 (j : J) (hj : j ∈ I) (l : ℕ) : 0 ≤ u j l :=
    mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (ratio0 j hj)) _) (hseed j hj)
  have next (j : J) (hj : j ∈ I) (l : ℕ) (_hl : l < L) :
      u j (l+1) ≤ (Ct*(w j/(ell j*Δ j)))*u j l := by
    have coefficient : max 1 (‖read (kind j)‖*transport (kind j)) ≤ Ct :=
      max_le hCt (fixed.2 (kind j)).2
    calc
      _ = (max 1 (‖read (kind j)‖*transport (kind j))*(w j/(ell j*Δ j)))*u j l := by
        dsimp only [u]
        rw [pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coefficient (ratio0 j hj)) (u0 j hj l)
  have fees := integerReturn_component_fees I L m k grade w ell Δ u (μ := μ) hT p.positive
    (Real.rpow_pos_of_pos p.positive (blockExponent r+2*P.β)) hfast hCT hCnor hmod
    (zero_le_one.trans hCt) hC.le hC.le small u0 band next
  have first (j : J) : u j 0 = seed j := by dsimp only [u]; simp
  simpa only [first] using fees

end CriticalEmbedding.Convergence
