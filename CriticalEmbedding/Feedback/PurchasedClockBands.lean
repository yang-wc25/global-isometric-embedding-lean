import CriticalEmbedding.Feedback.ActualPrimaryVisitSlot
import CriticalEmbedding.Feedback.PurchasedCubicOrders
import CriticalEmbedding.Feedback.FineSlowJets

/-!
# Two orders on the original primary clocks

Use the same purchased layer on both sides of the cut. Individual
visits retain their physical moment radius and charge. The amplitude
bound is taken after dividing by the actual cube of the primary width.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric
open GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n h stage L₀ : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

def purchasedVisitPower (par : PhysicalFeedbackParameters n stage) (i : ℕ) : ℝ :=
  (i:ℝ)*(7*(blockExponent stage/5120)) - ((i+1:ℕ):ℝ)*par.η

theorem purchased_visit_power_min (par : PhysicalFeedbackParameters n stage) (i : ℕ) :
    -par.η ≤ purchasedVisitPower par i := by
  have margin : par.η ≤ physicalFeedbackMargin stage/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
      par.determinant_loss
  have net : par.η ≤ 7*(blockExponent stage/5120) := by
    unfold physicalFeedbackMargin at margin
    linarith only [margin,blockExponent_pos stage]
  unfold purchasedVisitPower
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left net (Nat.cast_nonneg (α:=ℝ) i)]

def purchasedVisitBill (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin (L₀+1) → ℝ) (initial amplitude : ℝ) (d₂ : Pos)
    (i : Fin (L₀+1)) : ℝ :=
  let vals := registeredFineValues fee amplitude par.η (7*(blockExponent stage/5120)) initial
  solution i*amplitude^(-par.η)*((d₂:ℝ)^3*vals i.val)

/-- Exact equality at an individual visit, including a zero initial
charge or a vanishing coefficient of the primary recurrence. -/
theorem purchased_visit_bill_exact (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin (L₀+1) → ℝ) (nf : ∀ i, 0 ≤ fee i)
    (initial amplitude : ℝ) (ni : 0 ≤ initial) (hp : 0 < amplitude)
    (d₂ : Pos) (i : Fin (L₀+1)) :
    let gain := 7*(blockExponent stage/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    purchasedVisitBill par fee solution initial amplitude d₂ i/(d₂:ℝ)^3 =
      solution i*unit i.val*amplitude^(purchasedVisitPower par i.val) := by
  intro gain unit
  let vals := registeredFineValues fee amplitude par.η gain initial
  have eq : vals i.val = unit i.val*(amplitude^(-par.η)*amplitude^gain)^i.val :=
    (registered_fine_prefix fee nf amplitude par.η gain initial ni _ i.isLt.le).2
  have pow : amplitude^(-par.η)*(amplitude^(-par.η)*amplitude^gain)^i.val =
      amplitude^(purchasedVisitPower par i.val) := by
    rw [← Real.rpow_add hp (-par.η) gain,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    unfold purchasedVisitPower gain
    rw [Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  change solution i*amplitude^(-par.η)*((d₂:ℝ)^3*vals i.val)/(d₂:ℝ)^3 = _
  rw [mul_left_comm (solution i*amplitude^(-par.η)),mul_div_cancel_left₀ _ (pow_ne_zero 3 d₂.property.ne'),
    eq,← pow]
  ring

/-- The sum over a selected set of visits includes the initial atom
only when selected. The bound holds also for the empty set. -/
theorem purchased_visit_sum (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin (L₀+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial amplitude : ℝ) (ni : 0 ≤ initial) (hp : 0 < amplitude) (small : amplitude ≤ 1)
    (d₂ : Pos) (mag overlap velocity : ℝ) (no : 0 ≤ overlap) (nv : 0 ≤ velocity)
    (I : Finset (Fin (L₀+1))) (α : ℝ) (time : ∀ i ∈ I, α ≤ purchasedVisitPower par i.val) :
    let unit := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial
    let base := ∑ i, solution i*unit i.val
    let bill := purchasedVisitBill par fee solution initial amplitude d₂
    (∑ i ∈ I, |mag| * (overlap*(velocity*(bill i/(d₂:ℝ)^3)))) ≤
      |mag| * overlap*velocity*base*amplitude^α := by
  intro unit base bill
  let A := |mag| * overlap*velocity
  have an : 0 ≤ A := mul_nonneg (mul_nonneg (abs_nonneg _) no) nv
  have nn (i : Fin (L₀+1)) : 0 ≤ solution i*unit i.val :=
    mul_nonneg (ns i) (registered_fine_prefix fee nf amplitude par.η
      (7*(blockExponent stage/5120)) initial ni i.val i.isLt.le).1
  calc
    _ ≤ ∑ i ∈ I, A*(solution i*unit i.val)*amplitude^α := by
      apply Finset.sum_le_sum
      intro i hi
      have eq : bill i/(d₂:ℝ)^3 = solution i*unit i.val*amplitude^(purchasedVisitPower par i.val) :=
        purchased_visit_bill_exact par fee solution nf initial amplitude ni hp d₂ i
      rw [eq]
      exact le_trans (le_of_eq (show _ = A*(solution i*unit i.val)*amplitude^(purchasedVisitPower par i.val)
        by dsimp only [A]; ring))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small (time i hi))
          (mul_nonneg an (nn i)))
    _ ≤ ∑ i, A*(solution i*unit i.val)*amplitude^α :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        mul_nonneg (mul_nonneg an (nn i)) (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]; rfl

def purchasedVisitBand (layer : ℕ → X → RegisteredClockPair n)
    (I : Finset (Fin (L₀+1))) (z : X) : RegisteredClockPair n :=
  ∑ i ∈ I, layer i.val z

theorem purchased_visit_band_jet {m : ℕ} {v : Pos} {O : Set X} (op : IsOpen O)
    (layer : ℕ → X → RegisteredClockPair n) (I : Finset (Fin (L₀+1)))
    (charge : Fin (L₀+1) → ℝ) (r : ℝ) (p : ℕ) {cap : ℝ} (rp : 0 < r)
    (budget : (∑ i ∈ I, charge i) ≤ cap)
    (jet : ∀ i ∈ I, RegisteredClockJet m v O (layer i.val) (charge i/r^p)) :
    RegisteredClockJet m v O (purchasedVisitBand layer I) (cap/r^p) := by
  have cost : ∑ i ∈ I, charge i/r^p ≤ cap/r^p := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right budget (pow_nonneg rp.le _)
  have re := ForcingJet.sum op Subset.rfl I
    (fun i z => (layer i.val z).1) (fun i => charge i/r^p) (fun i hi => (jet i hi).1)
  have im := ForcingJet.sum op Subset.rfl I
    (fun i z => (layer i.val z).2) (fun i => charge i/r^p) (fun i hi => (jet i hi).2)
  constructor
  · apply ForcingJet.congr op Subset.rfl (re.increase cost)
    intro z _
    simp only [purchasedVisitBand,Prod.fst_sum]
  · apply ForcingJet.congr op Subset.rfl (im.increase cost)
    intro z _
    simp only [purchasedVisitBand,Prod.snd_sum]

section Installation

variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
  {R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law body rad x}
  {c : CriticalEmbedding.E n} {w : Pos} {grade : ℕ → ℕ} {ord : ℕ}
  {positionPrice cG G₀ freq Bβ B₁ invoice overlap mag : ℝ} {Gate : Prop}
  {full : CriticalEmbedding.E n → RegisteredClockPair n}

/-- Read the actual installed slot once. All cuts and both sets of
grades are chosen after the common layer has been extracted. -/
theorem OriginalSpatialSiteRoom.RegisteredActualVisitSlot.purchased_bands
    (par : PhysicalFeedbackParameters n stage) (fee solution : Fin (L₀+1) → ℝ)
    (initial : ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i) (ni : 0 ≤ initial)
    (fr : 0 ≤ freq) (active : 0 ≤ overlap) (enabled : Gate)
    (paid : R.RegisteredActualVisitSlot c w L₀ grade
      (purchasedVisitBill par fee solution initial site.amplitude (registeredPrimaryWidth w))
      positionPrice Gate ord cG G₀ freq Bβ B₁ invoice overlap mag full) :
    let d₂ := registeredPrimaryWidth w
    let unit := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial
    let base := ∑ i, solution i*unit i.val
    let cost := fun m => |mag| * overlap*
      registeredActualVisitPrice tensor h m cG G₀ positionPrice freq Bβ B₁ invoice*base
    ∃ layer : ℕ → X → RegisteredClockPair n,
      (∀ t : ℕ, ∀ z ∈ (site.chart o).target,
        full z = purchasedVisitBand layer (Finset.univ.filter (fun i : Fin (L₀+1) => i.val ≤ t)) z +
          purchasedVisitBand layer (Finset.univ.filter (fun i : Fin (L₀+1) => ¬ i.val ≤ t)) z) ∧
      ∀ I : Finset (Fin (L₀+1)), ∀ (m p : ℕ) (α : ℝ), m+2 ≤ ord →
      (∀ i ∈ I, m+1 ≤ grade i.val ∧ p ≤ grade i.val ∧ α ≤ purchasedVisitPower par i.val) →
      ∀ radius > (0:ℝ), ∀ v : Pos, (v:ℝ) ≤ d₂ →
      ∀ O : Set X, IsOpen O → O ⊆ (site.chart o).target →
      (p = 0 ∨ ∀ z ∈ O, radius ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      RegisteredClockJet m v O (purchasedVisitBand layer I) (cost m*site.amplitude^α/radius^p) := by
  intro d₂ unit base cost
  obtain ⟨layer,_,_,finish,read⟩ := paid
  refine ⟨layer,?_,?_⟩
  · intro t z hz
    have same : full z = ∑ i : Fin (L₀+1), layer i.val z := by
      rw [← finish hz]
      exact (Fin.sum_univ_eq_sum_range (fun i => layer i z) (L₀+1)).symm
    rw [same]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (L₀+1) => i.val ≤ t) (fun i => layer i.val z)).symm
  intro I m p α order fit radius rp v hv O op target far
  let velocity := registeredActualVisitPrice tensor h m cG G₀ positionPrice freq Bβ B₁ invoice
  let bill := purchasedVisitBill par fee solution initial site.amplitude d₂
  let charge := fun i => |mag| * (overlap*(velocity*(bill i/(d₂:ℝ)^3)))
  have nv : 0 ≤ velocity := by
    dsimp only [velocity,registeredActualVisitPrice]
    exact mul_nonneg (by positivity) (abs_nonneg _)
  have total : (∑ i ∈ I, charge i) ≤ cost m*site.amplitude^α :=
    purchased_visit_sum par fee solution nf ns initial site.amplitude ni site.positive site.small
      d₂ mag overlap velocity active nv I α (fun i hi => (fit i hi).2.2)
  exact purchased_visit_band_jet op layer I charge radius p rp total fun i hi =>
    read enabled i m p (fit i hi).1 order (fit i hi).2.1 radius rp v hv O op target far


/-- The concrete cut at depth retains the request for the short
inverse and all purchased cubic moments. Every later visit has the
ordinary source order and its own amplitude discount. Both sides
refer to the original center c at the original primary width. -/
theorem OriginalSpatialSiteRoom.RegisteredActualVisitSlot.purchased_cubic_bands
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {dim a material degree : ℕ} {power : Pos}
    (par : PhysicalFeedbackParameters n stage) (m : ℕ)
    (fr : 0 ≤ freq) (active : 0 ≤ overlap) (enabled : Gate) :
    let depth := nativeGridFeedbackDepth n stage
    let slots := registeredFineSlots ids
    let N := registeredFineMoments par
    let J := quarticFeedbackBase m depth 0 + 3
    let g := registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N
    let visit := fun i => g J (2*depth+1+1-i)
    let order := g J (2*depth+1+1+1)+1
    let high := g (quarticFeedbackBase m depth 1 + 3) (depth/2+1+1+1)
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let charge := 4*C*(par.β+par.η)
    let d₂ := registeredPrimaryWidth w
    RegisteredHermiteBudget ids 7 J (2*depth+1) par dim power a material degree →
    ∀ (fee solution : Fin (2*depth+1+1) → ℝ) (initial : ℝ),
      (∀ i, 0 ≤ fee i) → (∀ i, 0 ≤ solution i) → 0 ≤ initial →
    let unit := registeredFineValues fee 1 par.η (7*(blockExponent stage/5120)) initial
    let base := ∑ i, solution i*unit i.val
    let cost := fun k => |mag| * overlap*
      registeredActualVisitPrice tensor h k cG G₀ positionPrice freq Bβ B₁ invoice*base
    R.RegisteredActualVisitSlot c w (2*depth+1) visit
      (purchasedVisitBill par fee solution initial site.amplitude d₂)
      positionPrice Gate order cG G₀ freq Bβ B₁ invoice overlap mag full →
    ∃ E₁ T₁ : X → RegisteredClockPair n, EqOn full (E₁+T₁) (site.chart o).target ∧
      (∀ k p : ℕ, k ≤ high+depth+5 → p ≤ high+depth+6 →
        ∀ radius > (0:ℝ), ∀ v : Pos, (v:ℝ) ≤ d₂ →
        ∀ O : Set X, IsOpen O → O ⊆ (site.chart o).target →
        (p = 0 ∨ ∀ z ∈ O, radius ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
        RegisteredClockJet k v O E₁ (cost k*site.amplitude^(-par.η)/radius^p)) ∧
      ∀ k p : ℕ, k ≤ quarticFeedbackOrder m depth → p ≤ J+N →
        ∀ radius > (0:ℝ), ∀ v : Pos, (v:ℝ) ≤ d₂ →
        ∀ O : Set X, IsOpen O → O ⊆ (site.chart o).target →
        (p = 0 ∨ ∀ z ∈ O, radius ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
        RegisteredClockJet k v O T₁ (cost k*site.amplitude^(5/3+charge)/radius^p) := by
  intro depth slots N J g visit order high C charge d₂ budget fee solution initial
    nf ns ni unit base cost paid
  obtain ⟨layer,finish,read⟩ :=
    OriginalSpatialSiteRoom.RegisteredActualVisitSlot.purchased_bands
      par fee solution initial nf ns ni fr active enabled paid
  let early := Finset.univ.filter (fun i : Fin (2*depth+1+1) => i.val ≤ depth)
  let late := Finset.univ.filter (fun i : Fin (2*depth+1+1) => ¬ i.val ≤ depth)
  have room := RegisteredHermiteBudget.purchased_cubic_margins budget
  have all := RegisteredHermiteBudget.fine_all_sources m depth budget
  have moments : 7 ≤ N := purchased_cubic_moments par (registered_fine_moments par)
  have orders := (purchased_cubic_prefix_orders slots m N depth room.1 moments).1
  refine ⟨purchasedVisitBand layer early,purchasedVisitBand layer late,
    fun z hz => finish depth z hz,?_,?_⟩
  · intro k p hk hp
    have room₀ : high+depth+6 ≤ visit 0 := (orders 0 (Nat.zero_le _)).1
    have grade₀ : visit 0+1 ≤ g J (2*depth+1+1+1) := (all.2.2.2 0).2
    have limit : high+depth+5+2 ≤ order :=
      ((Nat.add_le_add_right room₀ 1).trans grade₀).trans (Nat.le_succ _)
    refine read early k p (-par.η) ((Nat.add_le_add_right hk 2).trans limit) ?_
    intro i hi
    have high₁ := (orders i.val (Finset.mem_filter.mp hi).2).1
    exact ⟨(Nat.add_le_add_right hk 1).trans high₁,hp.trans high₁,purchased_visit_power_min par i.val⟩
  intro k p hk hp
  have limits (i : Fin (2*depth+1+1)) :
      k+1 ≤ visit i.val ∧ p ≤ visit i.val ∧ visit i.val+1 ≤ g J (2*depth+1+1+1) := by
    obtain ⟨lo,hi⟩ := all.2.2.2 i
    exact ⟨(Nat.add_le_add_right hk 1).trans (all.2.1.trans lo),hp.trans lo,hi⟩
  have order₀ : k+2 ≤ order := by
    obtain ⟨one,_,two⟩ := limits 0
    exact ((Nat.add_le_add_right one 1).trans two).trans (Nat.le_succ _)
  refine read late k p (5/3+charge) order₀ ?_
  intro i hi
  have gt : depth < i.val := lt_of_not_ge (Finset.mem_filter.mp hi).2
  have slope : 5/3 < purchasedVisitPower par i.val - charge := (room.2.2 i gt).2
  exact ⟨(limits i).1,(limits i).2.1,(lt_sub_iff_add_lt.mp slope).le⟩

end Installation

#print axioms purchased_visit_power_min
#print axioms purchased_visit_bill_exact
#print axioms purchased_visit_sum
#print axioms purchased_visit_band_jet
#print axioms OriginalSpatialSiteRoom.RegisteredActualVisitSlot.purchased_bands
#print axioms OriginalSpatialSiteRoom.RegisteredActualVisitSlot.purchased_cubic_bands

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
