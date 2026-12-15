import CriticalEmbedding.Convergence.PhysicalReachedOscillatorOrder
import CriticalEmbedding.Convergence.PhysicalReachedMeasuredCompletion

/-! Deterministic union of input orders for the selected physical
primitive, the compensated curl and the complementary real row. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set
open scoped Classical
set_option maxHeartbeats 1500000

def hermiteSlot (n extra k l : ℕ) : Finset (ℕ × ℕ) :=
  let t := 2*(n+(n+k+l)+extra+2*n)
  Finset.Iic (registeredL2Weight n+t,t)

def movedSlot (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  Finset.Iic (s.sup Prod.fst+1,s.sup Prod.snd+1)

def pairedSlot (n k l : ℕ) : Finset (ℕ × ℕ) :=
  let s := hermiteSlot n 0 k l
  let out := insert (k,l) (movedSlot s)
  s ∪ movedSlot (out.biUnion fun i ↦ hermiteSlot n 2 i.1 i.2)

def restoredSlot (n k l : ℕ) : Finset (ℕ × ℕ) :=
  let work := (Finset.Iic (l+k,l)).biUnion fun i ↦ pairedSlot n i.1 i.2
  work.biUnion fun i ↦ Finset.Iic (i.2+i.1,i.2)

def registeredDoubleOrder (n K J : ℕ) :=
  40*n + 2*registeredL2Weight n + 8*K + 16*J + 33

def registeredShapeOrder (n g : ℕ) :=
  40*n + 2*registeredL2Weight n + 24*g + 81

private theorem movedSlot_mono (s : Finset (ℕ × ℕ)) (w j : ℕ)
    (h : s ⊆ Finset.Iic (w,j)) :
    movedSlot s ⊆ Finset.Iic (w+1,j+1) := by
  have a : s.sup Prod.fst ≤ w := Finset.sup_le (fun i hi ↦ (Finset.mem_Iic.mp (h hi)).1)
  have b : s.sup Prod.snd ≤ j := Finset.sup_le (fun i hi ↦ (Finset.mem_Iic.mp (h hi)).2)
  intro i hi
  apply Finset.mem_Iic.mpr
  exact (Finset.mem_Iic.mp hi).trans ⟨Nat.succ_le_succ a,Nat.succ_le_succ b⟩

theorem pairedSlot_mono (n k l : ℕ) :
    let t := 2*(4*n+k+l)
    let j := 8*n+2*registeredL2Weight n+4*t+9
    pairedSlot n k l ⊆ Finset.Iic (registeredL2Weight n+j,j) := by
  intro t j
  let s := hermiteSlot n 0 k l
  let out := insert (k,l) (movedSlot s)
  have x : s ⊆ Finset.Iic (registeredL2Weight n+t,t) := by
    intro a ha
    apply Finset.mem_Iic.mpr
    refine (Finset.mem_Iic.mp ha).trans ?_
    constructor <;> dsimp only [t] <;> omega
  have req : out ⊆ Finset.Iic (registeredL2Weight n+t+1,t+1) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with e | hr
    · subst i
      apply Finset.mem_Iic.mpr
      constructor <;> dsimp [t] <;> omega
    · exact movedSlot_mono s _ _ x hr
  have need : (out.biUnion fun i ↦ hermiteSlot n 2 i.1 i.2) ⊆
      Finset.Iic (registeredL2Weight n+(j-1),j-1) := by
    intro a ha
    obtain ⟨i,hi,inside⟩ := Finset.mem_biUnion.mp ha
    have w : i.1 ≤ registeredL2Weight n+t+1 := (Finset.mem_Iic.mp (req hi)).1
    have u : i.2 ≤ t+1 := (Finset.mem_Iic.mp (req hi)).2
    apply Finset.mem_Iic.mpr
    refine (Finset.mem_Iic.mp inside).trans ?_
    constructor <;> dsimp [j] <;> omega
  have jy : 1 ≤ j := by dsimp only [j]; omega
  have fy := movedSlot_mono _ _ _ need
  rw [show registeredL2Weight n+(j-1)+1=registeredL2Weight n+j by omega,
      Nat.sub_add_cancel jy] at fy
  apply Finset.union_subset _ fy
  intro a ha
  apply Finset.mem_Iic.mpr
  refine (Finset.mem_Iic.mp (x ha)).trans ?_
  constructor <;> dsimp only [j] <;> omega

private theorem entered_union (s : Finset (ℕ × ℕ))
    (q : ℕ → ℕ → Finset (ℕ × ℕ)) (a : ℕ × ℕ)
    (h : a ∈ s.biUnion fun i ↦ q i.1 i.2) : ∃ i ∈ s, a ∈ q i.1 i.2 :=
  Finset.mem_biUnion.mp h

set_option maxRecDepth 4096 in
theorem paidRowRectangle_bounds (n K J : ℕ) :
    let u := registeredDoubleOrder n K J
    paidRowRectangle K J (restoredSlot n) ⊆ Finset.Iic (registeredL2Weight n+2*u,u) := by
  intro u a ha
  obtain ⟨v,hv,hs⟩ := entered_union (Finset.Iic (K,J) ∪ Finset.Iic (K+1,J+1))
    (restoredSlot n) a ha
  have bound : v ≤ (K+1,J+1) := by
    rcases Finset.mem_union.mp hv with small | big
    · exact (Finset.mem_Iic.mp small).trans ⟨Nat.le_succ _,Nat.le_succ _⟩
    · exact Finset.mem_Iic.mp big
  have w : v.1 ≤ K+1 := bound.1
  have l : v.2 ≤ J+1 := bound.2
  obtain ⟨b,hb,hz⟩ := entered_union
    ((Finset.Iic (v.2+v.1,v.2)).biUnion fun i ↦ pairedSlot n i.1 i.2)
    (fun k l ↦ Finset.Iic (l+k,l)) a hs
  obtain ⟨c,hc,inside⟩ := entered_union (Finset.Iic (v.2+v.1,v.2)) (pairedSlot n) b hb
  have k : c.1 ≤ v.2+v.1 := (Finset.mem_Iic.mp hc).1
  have j : c.2 ≤ v.2 := (Finset.mem_Iic.mp hc).2
  have both := Finset.mem_Iic.mp (pairedSlot_mono n c.1 c.2 inside)
  have h₁ : b.1 ≤ registeredL2Weight n+(8*n+2*registeredL2Weight n+4*(2*(4*n+c.1+c.2))+9) := both.1
  have h₂ : b.2 ≤ 8*n+2*registeredL2Weight n+4*(2*(4*n+c.1+c.2))+9 := both.2
  apply Finset.mem_Iic.mpr
  refine (Finset.mem_Iic.mp hz).trans ?_
  constructor <;> dsimp only [u,registeredDoubleOrder] <;> omega

theorem shapeOrder_bounds (n g : ℕ) :
    let u := registeredShapeOrder n g
    g+2 ≤ u ∧ paidRowRectangle (g+2) (g+2) (restoredSlot n) ⊆
      Finset.Iic (registeredL2Weight n+2*u,u) := by
  intro u
  have eqn : registeredDoubleOrder n (g+2) (g+2) = u := by
    unfold registeredDoubleOrder
    dsimp only [u,registeredShapeOrder]
    omega
  refine ⟨by dsimp only [u,registeredShapeOrder]; omega,?_⟩
  rw [← eqn]
  exact paidRowRectangle_bounds n (g+2) (g+2)

#print axioms paidRowRectangle_bounds
#print axioms shapeOrder_bounds
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
