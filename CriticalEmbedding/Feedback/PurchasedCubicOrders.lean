import CriticalEmbedding.Feedback.PrimaryHermiteBudget
import CriticalEmbedding.Feedback.ActualTerminalClock
import CriticalEmbedding.Feedback.ActualTerminalDrive
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-!
# Derivative and decay margins for cubic harmonics

Keep the high-order prefix of each previously paid series.  The
arbitrary seminorm requests are embedded as finite sets.  Neither
coordinate of a request is estimated by its index in the series.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence
open scoped BigOperators Classical NNReal

variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Slots" => (ℕ → ℕ → Finset (ℕ × ℕ))

private theorem cubic_request_mono (grid : Slots) {a b : ℕ} (le : a ≤ b) :
    registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) a ⊆
      registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) b := by
  have union (u v : ℕ × ℕ) (h : u ≤ v) :
      ((Finset.Iic u).biUnion fun z => grid z.1 z.2) ⊆
        ((Finset.Iic v).biUnion fun z => grid z.1 z.2) := by
    intro z hz
    obtain ⟨p,hp,hit⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hp).trans h),hit⟩
  refine Finset.union_subset_union (Finset.union_subset_union
    (union (a+2,a+1) (b+2,b+1) ⟨Nat.add_le_add_right le _,Nat.add_le_add_right le _⟩)
    (union (a+1,a+2) (b+1,b+2) ⟨Nat.add_le_add_right le _,Nat.add_le_add_right le _⟩)) ?_
  intro p hp
  exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hp).trans ⟨le,Nat.add_le_add_right le 1⟩)

private theorem cubic_order_mono (grid : Slots) (N : ℕ) {a b : ℕ} (le : a ≤ b) (p : ℕ) :
    registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N a p ≤
      registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N b p := by
  induction p with
  | zero => exact le
  | succ p ih =>
    have sub := cubic_request_mono grid ih
    simp only [registeredPrimaryOrder]
    exact max_le_max (Nat.add_le_add_right (Finset.sup_mono sub) N) (Finset.sup_mono sub)

private theorem cubic_order_gap (grid : Slots) (N a : ℕ) (enough : 7 ≤ N)
    {p q : ℕ} (le : p ≤ q) :
    let g := registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N a
    g p + 7*(q-p) ≤ g q := by
  intro g
  induction q, le using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    have inc : g q + N ≤ g (q+1) := by
      have step := ((registered_primary_orders grid (registeredPrimarySectionSlots grid)
        N a (q+1)).2.2 0 (Nat.succ_pos q)).2.2.1
      simpa only [Nat.sub_zero,Nat.add_sub_cancel,g] using step
    omega

/-- The full cubic table and the short mixed inverse fit in each
early profile.  The two coordinate bounds are stated on every member
of the actual rectangle.  The source price is read before the
ordinary derivative of either component of a clock. -/
theorem purchased_cubic_prefix_orders (grid : Slots) (m N depth : ℕ)
    (hd : 20 ≤ depth) (enough : 7 ≤ N) :
    let t := depth/2+1
    let base₃ := quarticFeedbackBase m depth 1 + 3
    let base₂ := quarticFeedbackBase m depth 0 + 3
    let g := registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N
    let high := g base₃ (t+1+1)
    let ord := g base₂ (2*depth+1+1+1)+1
    let visit := fun i => g base₂ (2*depth+1+1-i)
    let rect := registeredPrimaryRectangles grid N base₃ (t+1)
    let mixed := high+3+(depth-520)
    (∀ i ≤ depth, high+depth+6 ≤ visit i ∧ mixed+1 ≤ visit i ∧ mixed+2 ≤ ord) ∧
      ∀ j, ∀ z ∈ rect j, z.1+N ≤ high ∧ z.2 ≤ high ∧
        ∀ i ≤ depth, z.1+N+depth+6 ≤ visit i ∧ z.2+depth+6 ≤ visit i := by
  intro t base₃ base₂ g high ord visit rect mixed
  have grade : base₃ ≤ base₂ := by
    change m+1*(depth+1)+3 ≤ m+2*(depth+1)+3
    omega
  have same : high ≤ g base₂ (t+1+1) := cubic_order_mono grid N grade _
  have fits (i : ℕ) (hi : i ≤ depth) : high+depth+6 ≤ visit i := by
    have steps : t+1+1 ≤ 2*depth+1+1-i := by dsimp only [t]; omega
    have span : g base₂ (t+1+1) + 7*(2*depth+1+1-i-(t+1+1)) ≤ visit i :=
      cubic_order_gap grid N base₂ enough steps
    have spare : depth+6 ≤ 7*(2*depth+1+1-i-(t+1+1)) := by dsimp only [t]; omega
    rw [Nat.add_assoc]
    exact (Nat.add_le_add same spare).trans span
  constructor
  · intro i hi
    have room := fits i hi
    have supply : visit i ≤ g base₂ (2*depth+1+1+1) := by
      have step := cubic_order_gap grid N base₂ enough
        (show 2*depth+1+1-i ≤ 2*depth+1+1+1 by omega)
      exact (Nat.le_add_right _ _).trans step
    dsimp only [ord,mixed]
    omega
  intro j z hz
  obtain ⟨fst,snd⟩ := ((registered_primary_rectangles_fit grid N base₃ (t+1)).2 j).2.2.2.2 z hz
  change z.1+N ≤ high at fst
  change z.2 ≤ high at snd
  refine ⟨fst,snd,?_⟩
  intro i hi
  have room := fits i hi
  omega

#print axioms purchased_cubic_prefix_orders

/-- The actual annular threshold forces at least seven additional
spatial moments. No comparison with the cardinality of the rows
or with a particular choice of seminorm labels is used. -/
theorem purchased_cubic_moments (par : PhysicalFeedbackParameters n stage) {N : ℕ}
    (moment : 7*(blockExponent stage/5120) < (N:ℝ)*par.β) : 7 ≤ N := by
  by_contra! lt
  have hN : (N:ℝ) ≤ 6 := by exact_mod_cast (show N ≤ 6 by omega)
  linarith only [moment,par.fine_width,blockExponent_pos stage,
    mul_le_mul_of_nonneg_right hN par.beta_pos.le]

/-- The retained half-depth has a margin above the ordinary cubic
target, after paying the entire spectral reserve. Every discarded
primary and driven quadratic clock has a separate stronger margin
at the actual index, including the loss at its own solve. -/
theorem RegisteredHermiteBudget.purchased_cubic_margins
    {ids : Slots} {J dim a material degree : ℕ}
    {par : PhysicalFeedbackParameters n stage} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 J (2*nativeGridFeedbackDepth n stage+1)
      par dim power a material degree) :
    let depth := nativeGridFeedbackDepth n stage
    let t := depth/2+1
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let charge := 4*C*(par.β+par.η)
    let gain := 7*(blockExponent stage/5120)
    20 ≤ depth ∧ 5/6 < registeredTerminalLateExponent par t - charge ∧
    ∀ i : Fin (2*depth+1+1), depth < i.val →
      5/3 < registeredTerminalDriveExponent par i.val - par.η - charge ∧
      5/3 < (i.val:ℝ)*gain - ((i.val+1:ℕ):ℝ)*par.η - charge := by
  intro depth t C charge gain
  have slope := (nativeGridFeedbackDepth_spec n stage).1
  change 4 < ((depth+1:ℕ):ℝ)*((32/10000)*blockExponent stage) at slope
  have ep := (blockExponent_pos stage).le
  have small := blockExponent_le stage
  let K := registeredPrimaryReserve ids 7 J (2*depth+1)
  have loss (j : ℕ) (hj : j ≤ 2*depth+1+1) :
      (j:ℝ)*par.η + charge ≤ 1/160 := by
    have bound : (K:ℝ)*par.β + (j:ℝ)*par.η + charge ≤ 1/160 := paid.2.2.2.2.2 j hj
    linarith only [bound,mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) par.beta_pos.le]
  have large : 20 ≤ depth := by
    by_contra! lt
    have hi : ((depth+1:ℕ):ℝ) ≤ 20 := by exact_mod_cast (show depth+1 ≤ 20 by omega)
    linarith only [slope,small,mul_le_mul_of_nonneg_right hi ep]
  refine ⟨large,?_,?_⟩
  · have half : ((depth+1:ℕ):ℝ) ≤ 2*((t-1:ℕ):ℝ)+2 := by
      exact_mod_cast (show depth+1 ≤ 2*(t-1)+2 by dsimp only [t]; omega)
    have bill := loss (t+1) (by dsimp only [t]; omega)
    unfold registeredTerminalLateExponent
    linarith only [slope,small,bill,mul_le_mul_of_nonneg_right half ep]
  intro i hi
  have bill := loss (i.val+1) i.isLt
  have late : ((depth+1:ℕ):ℝ) ≤ ((i.val-2:ℕ):ℝ)+2 := by
    exact_mod_cast (show depth+1 ≤ i.val-2+2 by omega)
  have more : ((depth+1:ℕ):ℝ) ≤ (i.val:ℝ) := by
    exact_mod_cast (show depth+1 ≤ i.val from hi)
  constructor
  · unfold registeredTerminalDriveExponent
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at bill
    linarith only [slope,small,bill,mul_le_mul_of_nonneg_right late ep]
  · unfold gain
    linarith only [slope,small,bill,mul_le_mul_of_nonneg_right more ep]

#print axioms purchased_cubic_moments
#print axioms RegisteredHermiteBudget.purchased_cubic_margins

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
