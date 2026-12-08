import CriticalEmbedding.Coefficients.NativeWindowPriceBook

/-! Individual prices of the two terminal packets. The prices are read
from the unit-width copies of the very same native tables. Each finite
sum is taken before the responding map and before all later widths. -/

noncomputable section
open Set GlobalEmbedding.Paper
open scoped Classical BigOperators NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Installation Installation.TerminalMetricBudget
  Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
  Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.NativeCircleJets
  Installation.FirstJetClass Installation.PolarGap Installation.DonorGramJets Convergence Convergence.Smoothing
  CriticalEmbedding.NewBatch09 CriticalEmbedding.NewBatch06 Correction.Phase1

/-- Seven bounds needed separately when differentiating the physical
normal rather than squaring the complete terminal increment. -/
structure FundedShapeCaps where
  mainMask : ℝ≥0
  mainTransport : ℝ≥0
  mainAccel : ℝ≥0
  tangMask : ℝ≥0
  tangTransport : ℝ≥0
  tangAccel : ℝ≥0
  column : ℝ≥0

namespace FundedShapeCaps

variable {n d N : ℕ} {Reg Lab Donor Copy : Type*}

def Holds (p : FundedShapeCaps) (w : Window Reg Lab Donor Copy n d N) : Prop :=
  (∀ i, w.mainPrices.mask i ≤ p.mainMask ∧ w.mainPrices.transport i ≤ p.mainTransport ∧
    w.mainPrices.accel i ≤ p.mainAccel) ∧
  (∀ i, w.tangentPrices.mask i ≤ p.tangMask ∧ w.tangentPrices.transport i ≤ p.tangTransport ∧
    w.tangentPrices.accel i ≤ p.tangAccel) ∧
  ∀ j, w.columnPrice j ≤ p.column

private def cap {α : Type*} [Fintype α] (f : α → ℝ) : ℝ≥0 :=
  ⟨∑ j, |f j|, Finset.sum_nonneg (fun _ _ => abs_nonneg _)⟩

private theorem le_cap {α : Type*} [Fintype α] (f : α → ℝ) (i : α) :
    f i ≤ (cap f : ℝ) :=
  (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i))

variable {Ord Res Ax Mode Site : Type*}
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

/-- The six coefficient arrays do not contain the radius fields of
their two packets. A unit width therefore computes the bounds even
before the physical pulse width is chosen. -/
def ofNative (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ) :
    FundedShapeCaps :=
  let one : {t : ℝ // 0<t} := ⟨1,zero_lt_one⟩
  let main := nativeMainPrices H one mask slots C proj J N m
  let tang := nativeTangentPrices (n:=n) one cov inversePrice
  ⟨cap main.mask,cap main.transport,cap main.accel,cap tang.mask,cap tang.transport,cap tang.accel,
   ⟨|C|,abs_nonneg C⟩⟩

theorem ofNative_holds (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ)
    (r : {t : ℝ // 0<t}) (w : Window Reg (Label H) (Fin m) (Fin 2) n N N)
    (main : w.mainPrices=nativeMainPrices H r mask slots C proj J N m)
    (tang : w.tangentPrices=nativeTangentPrices (n:=n) r cov inversePrice)
    (column : ∀ j,w.columnPrice j=C) :
    (ofNative H J m N mask proj C inversePrice slots cov).Holds w := by
  let one : {t : ℝ // 0<t} := ⟨1,zero_lt_one⟩
  let M := nativeMainPrices H one mask slots C proj J N m
  let T := nativeTangentPrices (n:=n) one cov inversePrice
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [main]
    exact ⟨le_cap M.mask i,le_cap M.transport i,le_cap M.accel i⟩
  · intro i
    rw [tang]
    exact ⟨le_cap T.mask i,le_cap T.transport i,le_cap T.accel i⟩
  · intro j
    rw [column]
    exact le_abs_self C

/-- Complete the shape price record from the actual post-pulse lower
bound, raw first derivative, displacement and carried reader prices. -/
def prices (p : FundedShapeCaps) (J q : ℕ) (a : ℝ) (ha : 0<a)
    (first raw reader : ℝ≥0) : ShapePrices where
  elliptic := a
  elliptic_pos := ha
  firsts := first
  rawOld := raw
  reader := reader
  mainMask := p.mainMask
  mainTransport := p.mainTransport
  mainAccel := p.mainAccel
  tangMask := p.tangMask
  tangTransport := p.tangTransport
  tangAccel := p.tangAccel
  column := p.column
  oldRows := (q:ℝ≥0)*((2:ℝ≥0)^J*reader)

end FundedShapeCaps
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
