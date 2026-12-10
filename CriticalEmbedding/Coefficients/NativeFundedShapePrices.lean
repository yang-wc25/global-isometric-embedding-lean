import CriticalEmbedding.Installation.TerminalShapeBudget

/-! Individual prices of the two terminal packets. The prices are read
from the unit-width copies of the very same native tables. Each finite
sum is taken before the responding map and before all later widths. -/

noncomputable section
open Set GlobalEmbedding.Paper
open scoped Classical BigOperators NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.TerminalMetricBudget
  Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
  CriticalEmbedding.NewBatch09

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

/- These are the fixed coordinate maps and the two packet tables of
Endpoint.NativePacketPrices.  Keeping their formulas transparent here
lets this bound use the tables without a prior realization of the window. -/
private abbrev Slots (N : ℕ) := (Fin 2 → Eu N) × (Fin 2 → Eu N)

private abbrev shapeSlotInsertion (side : Bool) (h : Fin 2) : Eu N →L[ℝ] Slots N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun (v : Eu N) => if side then (0,fun k => if h=k then v else 0) else (fun k => if h=k then v else 0,0)
    map_add' := by
      intro u v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn]
    map_smul' := by
      intro c v
      cases side <;> apply Prod.ext <;> funext k <;> by_cases eqn : h=k <;> simp [eqn] }

private abbrev shapeHalfSlot (sine : Bool) : StrongDual ℝ (Eu n) →L[ℝ] Slots n :=
  let sharp := (InnerProductSpace.toDual ℝ (Eu n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  if sine then (-(2:ℝ)⁻¹) • (shapeSlotInsertion false 0).comp sharp
  else ((2:ℝ)⁻¹) • (shapeSlotInsertion true 0).comp sharp

private abbrev expandedMainPrices (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (r : {t : ℝ // 0<t})
    (mask : Label H → ℝ) (weakSlot : ↥H.residual → Bool × Fin 2 → ℝ) (C P : ℝ) (J N m : ℕ) :
    PacketPrices (Label H) where
  mask := mask
  transport :=
    let amt := (2:ℝ)^(J+1)*C*C
    Sum.elim (fun _ => P+((m+1:ℕ):ℝ)*amt) (fun _ => amt)
  accel := fun i => ∑ c : Bool × Fin 2, ‖shapeSlotInsertion (N:=N) c.1 c.2‖*
    Sum.elim weakSlot (fun (j : MasterEntry H) (c : Bool × Fin 2) => if c.1=false ∧ c.2=0 then
      |-(H.masterAmplitude*H.code j.1 j.2.2.1)| * C else 0) i c
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

private abbrev expandedTangentPrices (r : {t : ℝ // 0<t}) (R : MainPacket.Event Lab d → ℝ) (L : ℝ) :
    PacketPrices (MainPacket.Event Lab d) where
  mask := fun _ => 1
  transport := fun _ => L
  accel := fun o => ‖shapeHalfSlot (n:=n) (MainPacket.eventSine o)‖*R o
  rMask := fun _ => r
  rTransport := fun _ => r
  rAccel := fun _ => r

/-- The six coefficient arrays do not contain the radius fields of
their two packets. A unit width therefore computes the bounds even
before the physical pulse width is chosen. -/
def ofNative (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ) :
    FundedShapeCaps :=
  let one : {t : ℝ // 0<t} := ⟨1,zero_lt_one⟩
  let main := expandedMainPrices H one mask slots C proj J N m
  let tang := expandedTangentPrices (n:=n) one cov inversePrice
  ⟨cap main.mask,cap main.transport,cap main.accel,cap tang.mask,cap tang.transport,cap tang.accel,
   ⟨|C|,abs_nonneg C⟩⟩

theorem ofNative_holds (H : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (J m N : ℕ)
    (mask : Label H → ℝ) (proj C inversePrice : ℝ)
    (slots : ↥H.residual → Bool × Fin 2 → ℝ) (cov : MainPacket.Event (Label H) N → ℝ)
    (r : {t : ℝ // 0<t}) (w : Window Reg (Label H) (Fin m) (Fin 2) n N N)
    (main : w.mainPrices=expandedMainPrices H r mask slots C proj J N m)
    (tang : w.tangentPrices=expandedTangentPrices (n:=n) r cov inversePrice)
    (column : ∀ j,w.columnPrice j=C) :
    (ofNative H J m N mask proj C inversePrice slots cov).Holds w := by
  let one : {t : ℝ // 0<t} := ⟨1,zero_lt_one⟩
  let M := expandedMainPrices H one mask slots C proj J N m
  let T := expandedTangentPrices (n:=n) one cov inversePrice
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
