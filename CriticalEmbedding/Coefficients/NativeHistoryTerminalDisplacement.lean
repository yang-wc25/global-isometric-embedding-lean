import CriticalEmbedding.Installation.FiniteInstallationFamily

/-! A terminal position price from the six aggregate prices of the
actual covered history. The window may change its old widths, its
individual slot prices, its center, and its signed payment plan. -/

noncomputable section

open Set Filter Function Bundle Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget.InstalledPacket Installation.DonorGramJets
open Installation.NativeAccelerationJets Installation.NativeCircleJets
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private theorem history_position_sum {n N k : ℕ} {L : Type*} [Fintype L]
    {O S : Set (Eu n)} (hO : IsOpen O) (hS : S ⊆ O)
    (f : L → Eu n → Eu N) (A : L → ℝ) (row : ∀ i, JetBudget k nativeScale O S (f i) (A i)) :
    JetBudget k nativeScale O S (fun y => ∑ i, f i y) (∑ i, A i) := by
  classical
  refine ⟨ContDiffOn.sum (fun i _ => (row i).1), Finset.sum_nonneg (fun i _ => (row i).2.1), ?_⟩
  intro j hj y hy
  have ord : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((row i).1.contDiffAt (hO.mem_nhds (hS hy))).of_le ord)]
  simp only [nativeScale, one_pow, one_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa only [nativeScale, one_pow, one_mul] using (row i).2.2 j hj y hy)

private theorem history_first_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n J : ℕ} {r : {r : ℝ // 0 < r}} {O S : Set (Eu n)} {f : Eu n → V} {B : ℝ}
    (pay : JetBudget (J+1) r O S f B) : JetBudget 1 r O S f B :=
  ⟨pay.1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le J)),
    pay.2.1, fun i hi => pay.2.2 i (by omega)⟩

variable {n d N : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

private theorem history_packet_position (φ : Lab → Eu n → ℝ) (K U : Set (Eu n))
    (compact : IsCompact K) (opened : IsOpen U) (inside : K ⊆ U)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (φ i) U) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (p : MainPacket Reg Lab n d N) (pr : PacketPrices Lab) (c : Eu n)
        (s : {r : ℝ // 0 < r}) (t : ℝ) (O S : Set (Eu n)) (J : ℕ),
        p.phase=φ → IsOpen O → S⊆O →
        MapsTo (fun y => c+(s:ℝ) • y) O U → MapsTo (fun y => c+(s:ℝ) • y) S K →
        (s:ℝ)≤1 → t≤1 → pr.Valid p J U S c s t →
        JetBudget 1 nativeScale O S (p.position c s) (A * pr.total) := by
  classical
  choose H pos buy using fun i => exists_masked_fourModePrimitive_finite_position_budget
    (d:=d) (N:=N) 0 (φ i) K U compact opened inside (smooth i)
  refine ⟨∑ i, H i, Finset.sum_nonneg (fun i _ => (pos i).le), ?_⟩
  intro p pr c s t O S grade phases domain seen mat obs short fast valid
  have width (r : {r : ℝ // 0 < r}) (bound : (s:ℝ)/(r:ℝ)≤t) : (s:ℝ)≤r := by
    simpa only [one_mul] using (div_le_iff₀ r.property).mp (bound.trans fast)
  let term (i : Lab) (y : Eu n) :=
    let z := c+(s:ℝ) • y
    p.mask i z • p.transport i z (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
      (p.accel i z).1 (p.accel i z).2 (nativePhase (p.phase i) c s y))
  have each (i : Lab) : JetBudget 1 nativeScale O S (term i)
      ((∑ j, H j) * (pr.mask i * pr.transport i * pr.accel i)) := by
    have paid := buy i (pr.mask i) (pr.transport i) (pr.accel i) c s (pr.rMask i) (pr.rTransport i)
      (pr.rAccel i) short (width _ (valid.widths i).1) (width _ (valid.widths i).2.1)
      (width _ (valid.widths i).2.2) O S (p.mask i) (p.transport i) (p.accel i) domain seen mat obs
      (history_first_jet (valid.masks i)) (history_first_jet (valid.transports i))
      (history_first_jet (valid.accelerations i)) 0
    have cap : H i ≤ ∑ j, H j :=
      Finset.single_le_sum (fun j _ => (pos j).le) (Finset.mem_univ i)
    have prices := mul_nonneg (mul_nonneg (valid.masks i).2.1 (valid.transports i).2.1)
      (valid.accelerations i).2.1
    apply JetBudget.le _ (mul_le_mul_of_nonneg_right cap prices)
    change JetBudget 1 nativeScale O S (term i) (H i * (pr.mask i * pr.transport i * pr.accel i))
    dsimp only [term]
    rw [phases]
    have order_eq : TerminalFourierData.harmonicOrder = (fun j : Fin 2 => (j.val : ℤ) + 1) := rfl
    rw [order_eq]
    simpa only [zero_add, mul_assoc] using paid
  have position_eq : p.position c s = fun y => ∑ i, term i y := rfl
  rw [position_eq, PacketPrices.total, Finset.mul_sum]
  exact history_position_sum domain seen term _ each

private theorem history_occurrence_price (ψ : MainPacket.Event Lab d → Eu n → ℝ)
    (v : MainPacket.Event Lab d → ℝ) (K U : Set (Eu n)) (compact : IsCompact K)
    (opened : IsOpen U) (inside : K⊆U) (regular : ∀ o, ContDiffOn ℝ ∞ (ψ o) U) :
    ∃ H : MainPacket.Event Lab d → ℝ, (∀ o, 0<H o) ∧
      ∀ (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.eventPhase=ψ → w.Valid J K U v → ∀ a : w.plan.Entry,
        JetBudget 1 nativeScale w.domain w.observations
          (fun y => w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
            w.main.carrier a.1 w.center w.scale y) (H a.1) := by
  classical
  choose H hH price using fun o => ThirdBatch07.strong_coefficient_budget_consumer 0 ({()} : Finset Unit)
    (fun _ => ψ o) K U compact opened inside (fun _ _ => regular o) (fun _ => |v o|)
      (fun _ _ => abs_nonneg _)
  refine ⟨H,hH,?_⟩
  intro w grade phases h a
  let q := w.plan.slowCharge (w.main.amplitude w.receiverSize) a
  let A := w.amplitudePrice a
  obtain ⟨δ,_,eqδ,_,use⟩ := price a.1 (fun _ => A) (fun _ _ => h.positiveAmplitudePrice a)
  have δeq : δ=(1+A)⁻¹ := by simpa using eqδ
  let tag := MainPacket.eventSine a.1
  let off : ℝ := if tag then -(Real.pi/2) else 0
  have bill := use w.center w.scale (fun _ => w.amplitudeWidth a) h.scale_le
    (fun _ _ => by simpa only [δeq] using h.amplitudeRatio a) w.domain w.observations (fun _ => q) (fun _ => off)
    h.openDomain h.observed h.material h.compactMaterial
    (fun _ _ => (h.regularAmplitude a).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le grade)))
    (fun _ _ x hx => (h.boundedAmplitude a x hx).trans (le_abs_self _))
    (fun _ _ j h1 hj x hx => h.slowAmplitude a j h1 (by omega) x hx)
  change JetBudget 1 _ _ _ (fun y => q (w.point y) *
    (if tag then Real.sin (nativePhase (w.main.eventPhase a.1) w.center w.scale y)
     else Real.cos (nativePhase (w.main.eventPhase a.1) w.center w.scale y))) _
  rw [phases]
  have point_eq (y : Eu n) : w.point y = w.center + (w.scale : ℝ) • y := rfl
  cases ht : tag <;> simpa [point_eq, off, ht, add_comm (-(Real.pi/2)), ← sub_eq_add_neg,
    Real.cos_sub_pi_div_two] using bill

private theorem history_occurrence_count {Ev : Type*} [Fintype Ev] (plan : CopyPlan Ev Donor Copy n)
    (price : Ev → ℝ) (hp : ∀ o, 0≤price o) :
    (∑ a : plan.Entry, price a.1) ≤ ∑ o : Ev, ∑ _g : Copy, (5:ℝ)*price o := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro o _
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro g _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have count : (plan.scheme o g).count≤5 := by cases plan.scheme o g <;> simp [Funding.count]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (hp o)

private theorem history_occurrence_sum (w : Window Reg Lab Donor Copy n d N) :
    packetPosition Finset.univ w.b w.donorColumn = fun y =>
      ∑ a : w.plan.Entry, (w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
        w.main.carrier a.1 w.center w.scale y) • w.donorColumn (w.plan.payName a) y := by
  classical
  funext y
  let val (a : w.plan.Entry) := w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
    w.main.carrier a.1 w.center w.scale y
  change (∑ j : Donor, (∑ a : w.plan.Entry, if w.plan.payName a=j then val a else 0) • w.donorColumn j y) = _
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ j : Donor, (if w.plan.payName a=j then val a else 0) • w.donorColumn j y) =
        ∑ j : Donor, if w.plan.payName a=j then val a • w.donorColumn j y else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> simp
    _ = val a • w.donorColumn (w.plan.payName a) y := by simp

private theorem history_donor_position (ψ : MainPacket.Event Lab d → Eu n → ℝ)
    (initial : MainPacket.Event Lab d → ℝ) (K U : Set (Eu n)) (compact : IsCompact K)
    (opened : IsOpen U) (inside : K⊆U) (smooth : ∀ o, ContDiffOn ℝ ∞ (ψ o) U) :
    ∃ H : MainPacket.Event Lab d → ℝ, (∀ o, 0<H o) ∧
      ∀ (C : ℝ) (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.eventPhase=ψ → w.Valid J K U initial → (∀ j, w.columnPrice j≤C) →
        JetBudget 1 nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn)
          (∑ o : MainPacket.Event Lab d, ∑ _g : Copy, (5:ℝ)*(2*|H o| * (1+|C|))) := by
  classical
  obtain ⟨H,hH,buy⟩ := history_occurrence_price (d:=d) (Reg:=Reg) (Donor:=Donor) (Copy:=Copy) (N:=N)
    ψ initial K U compact opened inside smooth
  refine ⟨H,hH,?_⟩
  intro C w grade phase h prices
  have col (j : Donor) : JetBudget 1 nativeScale w.domain w.observations (w.donorColumn j) (1+|C|) := by
    refine ⟨(h.regularDonor j).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le grade)),by positivity,?_⟩
    intro k hk y hy
    have casesK : k=0 ∨ k=1 := by omega
    rcases casesK with rfl|rfl
    · simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact (h.donorUnit j y hy).trans (le_add_of_nonneg_right (abs_nonneg C))
    · simp only [nativeScale,one_pow,one_mul]
      have pos := (h.slowColumn j).2 0 (Nat.zero_le grade) y hy
      exact pos.trans ((mul_le_of_le_one_left (h.nonnegColumn j) h.t_le).trans
        ((prices j).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))))
  let f (a : w.plan.Entry) (y : Eu n) :=
    (w.plan.slowCharge (w.main.amplitude w.receiverSize) a (w.point y) *
      w.main.carrier a.1 w.center w.scale y) • w.donorColumn (w.plan.payName a) y
  let price (o : MainPacket.Event Lab d) := 2*|H o| * (1+|C|)
  have each (a : w.plan.Entry) : JetBudget 1 nativeScale w.domain w.observations (f a) (price a.1) := by
    have both := JetBudget.smul h.openDomain h.observed (buy w grade phase h a) (col (w.plan.payName a))
    simpa only [f,price,pow_one,abs_of_pos (hH a.1)] using both
  rw [history_occurrence_sum]
  exact JetBudget.le (history_position_sum h.openDomain h.observed f
    (fun a => price a.1) each) (history_occurrence_count w.plan price (fun o => by dsimp [price]; positivity))

/-- Only the two packet totals and the paid donor column bound enter
the three position estimates. The old map and metric errors remain free. -/
theorem history_terminal_profile_prices_of_bounds (φ : Lab → Eu n → ℝ)
    (ψ : MainPacket.Event Lab d → Eu n → ℝ) (init : MainPacket.Event Lab d → ℝ)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (hφ : ∀ i,ContDiffOn ℝ ∞ (φ i) U) (hψ : ∀ o,ContDiffOn ℝ ∞ (ψ o) U)
    (mainCap tangentCap columnCap : ℝ) :
    ∃ m s t : ℝ, 0≤m ∧ 0≤s ∧ 0≤t ∧
      ∀ (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K U init →
        w.mainPrices.total ≤ mainCap → w.tangentPrices.total ≤ tangentCap →
        (∀ j, w.columnPrice j ≤ columnCap) →
        JetBudget 1 nativeScale w.domain w.observations (w.main.position w.center w.scale) m ∧
        JetBudget 1 nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn) s ∧
        JetBudget 1 nativeScale w.domain w.observations (w.tangent.position w.center w.scale) t := by
  classical
  obtain ⟨H,hH,main⟩ := history_packet_position (Reg := Reg) (d := d) (N := N)
    φ K U compact opened inside hφ
  obtain ⟨P,_,strong⟩ := history_donor_position (d := d) (Reg := Reg) (Donor := Donor) (Copy := Copy)
    (N := N) ψ init K U compact opened inside hψ
  obtain ⟨T,hT,tangent⟩ := history_packet_position (Reg := Reg) (d := n) (N := N)
    ψ K U compact opened inside hψ
  refine ⟨H * |mainCap|,
    (∑ o : MainPacket.Event Lab d, ∑ _g : Copy, (5:ℝ)*(2 * |P o| * (1 + |columnCap|))),
    T * |tangentCap|, mul_nonneg hH (abs_nonneg _),
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)),
    mul_nonneg hT (abs_nonneg _),?_⟩
  intro w J phase event valid mainBound tangentBound columns
  have m := main w.main w.mainPrices w.center w.scale w.t w.domain w.observations J phase
    valid.openDomain valid.observed valid.material valid.compactMaterial valid.scale_le valid.t_le valid.regularMain
  have t := tangent w.tangent w.tangentPrices w.center w.scale w.t w.domain w.observations J
    (show w.tangent.phase=ψ from event) valid.openDomain valid.observed valid.material valid.compactMaterial
    valid.scale_le valid.t_le valid.regularTangent
  exact ⟨m.le (mul_le_mul_of_nonneg_left (mainBound.trans (le_abs_self _)) hH),
    strong columnCap w J event valid columns,
    t.le (mul_le_mul_of_nonneg_left (tangentBound.trans (le_abs_self _)) hT)⟩

/-- At a fixed material chart the three prices depend on its phases,
its initial event charge, and its covered history. In particular their
sum precedes the choice of the actual slope and terminal radius. -/
theorem history_terminal_profile_prices (φ : Lab → Eu n → ℝ)
    (ψ : MainPacket.Event Lab d → Eu n → ℝ) (init : MainPacket.Event Lab d → ℝ)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (hφ : ∀ i,ContDiffOn ℝ ∞ (φ i) U) (hψ : ∀ o,ContDiffOn ℝ ∞ (ψ o) U)
    (hist : HistoryPrices) :
    ∃ m s t : ℝ, 0≤m ∧ 0≤s ∧ 0≤t ∧
      ∀ (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K U init → hist.Covers w →
        JetBudget 1 nativeScale w.domain w.observations (w.main.position w.center w.scale) m ∧
        JetBudget 1 nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn) s ∧
        JetBudget 1 nativeScale w.domain w.observations (w.tangent.position w.center w.scale) t := by
  obtain ⟨m,s,t,hm,hs,ht,buy⟩ := history_terminal_profile_prices_of_bounds
    (Reg := Reg) (d := d) (N := N) (Donor := Donor) (Copy := Copy)
    φ ψ init K U compact opened inside hφ hψ hist.main hist.tangent hist.columnPositive
  refine ⟨m,s,t,hm,hs,ht,?_⟩
  intro w J phase event valid covered
  exact buy w J phase event valid covered.1 covered.2.1 covered.2.2.2.1

/-- In the original unrescaled coordinates the radius multiplies the
value, and the slope alone multiplies the differential. The result
applies to every map having the actual paid displacement on the window. -/
theorem history_terminal_displacement {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (φ : Lab → Eu n → ℝ) (ψ : MainPacket.Event Lab d → Eu n → ℝ)
    (init : MainPacket.Event Lab d → ℝ) (K U : Set (Eu n))
    (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (hφ : ∀ i,ContDiffOn ℝ ∞ (φ i) U) (hψ : ∀ o,ContDiffOn ℝ ∞ (ψ o) U)
    (hist : HistoryPrices) (e : OpenPartialHomeomorph M (Eu n)) :
    ∃ F≥(0:ℝ), ∀ (w : Window Reg Lab Donor Copy n d N) (J : ℕ) (move : M → Eu N),
      w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K U init → hist.Covers w →
      (∀ y∈w.domain, move (e.symm (w.point y))=(w.scale:ℝ) • w.Z y) →
      ∀ y∈w.observations,
        ‖move (e.symm (w.point y))‖ ≤ (w.scale:ℝ)*(w.μ*F) ∧
        ‖fderiv ℝ (move ∘ (e.symm : Eu n → M)) (w.point y)‖ ≤ w.μ*F := by
  obtain ⟨m,s,t,hm,hs,ht,profiles⟩ :=
    history_terminal_profile_prices (d := d) (Reg := Reg) (Donor := Donor) (Copy := Copy) (N := N)
      φ ψ init K U compact opened inside hφ hψ hist
  refine ⟨m+s+t,by positivity,?_⟩
  intro w J move phase event valid covered read
  obtain ⟨main,strong,tangent⟩ := profiles w J phase event valid covered
  exact (terminalDisplacement_low_order m s t move w e valid.openDomain valid.observed valid.C_ge
    valid.μ_pos.le valid.μ_le main strong tangent read).2

/-- Price all centers before choosing the covering windows. Only the
material atlas is finite. In particular the index of the eventual
cover need not be finite and its members can have different grades. -/
theorem history_terminal_displacement_on_priced_atlas
    {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [Fintype «ι»]
    (e : «ι» → OpenPartialHomeomorph M (Eu n))
    (φ : «ι» → Lab → Eu n → ℝ) (ψ : «ι» → MainPacket.Event Lab d → Eu n → ℝ)
    (init : «ι» → MainPacket.Event Lab d → ℝ) (K U : «ι» → Set (Eu n))
    (compact : ∀ i, IsCompact (K i)) (opened : ∀ i, IsOpen (U i)) (inside : ∀ i, K i ⊆ U i)
    (hφ : ∀ i j, ContDiffOn ℝ ∞ (φ i j) (U i)) (hψ : ∀ i o, ContDiffOn ℝ ∞ (ψ i o) (U i))
    (mainCap tangentCap columnCap : «ι» → ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ {L : Type*} (patch : L → «ι»)
      (w : L → Window Reg Lab Donor Copy n d N) (grade : L → ℕ)
      (move : M → Eu N) (r : {r : ℝ // 0 < r}) (μ : ℝ),
      (∀ l, (w l).main.phase = φ (patch l)) →
      (∀ l, (w l).main.eventPhase = ψ (patch l)) →
      (∀ l, (w l).Valid (grade l) (K (patch l)) (U (patch l)) (init (patch l))) →
      (∀ l, (w l).scale = r ∧ (w l).μ = μ) →
      (∀ l, (w l).mainPrices.total ≤ mainCap (patch l) ∧
        (w l).tangentPrices.total ≤ tangentCap (patch l) ∧
        ∀ j, (w l).columnPrice j ≤ columnCap (patch l)) →
      (∀ l y, y ∈ (w l).domain →
        move ((e (patch l)).symm ((w l).point y)) = ((w l).scale:ℝ) • (w l).Z y) →
      (∀ x : M, ∃ l y, y ∈ (w l).observations ∧ (e (patch l)).symm ((w l).point y) = x) →
      (∀ x, ‖move x‖ ≤ (r:ℝ)*μ*B) ∧
      ∀ l y, y ∈ (w l).observations →
        ‖fderiv ℝ (move ∘ ((e (patch l)).symm : Eu n → M)) ((w l).point y)‖ ≤ μ*B := by
  classical
  choose m s t hm hs ht buy using fun i => history_terminal_profile_prices_of_bounds
    (Reg := Reg) (d := d) (N := N) (Donor := Donor) (Copy := Copy)
    (φ i) (ψ i) (init i) (K i) (U i) (compact i) (opened i) (inside i) (hφ i) (hψ i)
    (mainCap i) (tangentCap i) (columnCap i)
  let cost := fun i => m i + s i + t i
  have nn (i) : 0 ≤ cost i := add_nonneg (add_nonneg (hm i) (hs i)) (ht i)
  refine ⟨∑ i, cost i, Finset.sum_nonneg (fun i _ => nn i), ?_⟩
  intro L patch w grade move r μ phase event valid scales prices read cover
  have point (l : L) (y : Eu n) (hy : y ∈ (w l).observations) :
      ‖move ((e (patch l)).symm ((w l).point y))‖ ≤ (r:ℝ)*μ*(∑ i, cost i) ∧
      ‖fderiv ℝ (move ∘ ((e (patch l)).symm : Eu n → M)) ((w l).point y)‖ ≤ μ*(∑ i, cost i) := by
    obtain ⟨main,strong,tangent⟩ := buy (patch l) (w l) (grade l) (phase l) (event l)
      (valid l) (prices l).1 (prices l).2.1 (prices l).2.2
    have loc := (terminalDisplacement_low_order (m (patch l)) (s (patch l)) (t (patch l))
      move (w l) (e (patch l)) (valid l).openDomain (valid l).observed (valid l).C_ge
      (valid l).μ_pos.le (valid l).μ_le main strong tangent (read l)).2 y hy
    have cap : cost (patch l) ≤ ∑ i, cost i :=
      Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ (patch l))
    have slope := mul_le_mul_of_nonneg_left cap (valid l).μ_pos.le
    have value := loc.1.trans (mul_le_mul_of_nonneg_left slope (w l).scale.property.le)
    have deriv := loc.2.trans slope
    constructor
    · simpa only [(scales l).1, (scales l).2, mul_assoc] using value
    · simpa only [(scales l).2] using deriv
  constructor
  · intro x
    obtain ⟨l,y,hy,rfl⟩ := cover x
    exact (point l y hy).1
  · exact fun l y hy => (point l y hy).2

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
