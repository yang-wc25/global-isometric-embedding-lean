import CriticalEmbedding.Convergence.PhysicalFeedbackWindows

/-! The original finite request and order schedule, independent of the
realized manifold, fields and amplitude. These are the original public
definitions used by both the inverse and its purchased rectangles. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped Classical BigOperators

/-- The first table is the request made by the two scalar slots. The
second is the extra table used by registered_signed_section_fee. -/
def registeredGainSlots (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic (J+2,J+1)).biUnion fun p => ids p.1 p.2

/-- First order multiplication uses at most one more weight and
differentiation uses at most one further derivative. -/
def registeredPrimarySectionSlots (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (J : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic (J+1,J+2)).biUnion fun z => ids z.1 z.2

/-- The direct section now uses every requested spatial moment. An
additional N powers are reserved on the preceding annulus. -/
def registeredPrimaryRequest (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (J : ℕ) : Finset (ℕ × ℕ) :=
  registeredGainSlots ids J ∪ extra J ∪ Finset.Iic (J,J+1)

def registeredPrimaryOrder (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (N J : ℕ) : ℕ → ℕ
  | 0 => J
  | k+1 =>
    let rect := registeredPrimaryRequest ids extra (registeredPrimaryOrder ids extra N J k)
    max (rect.sup Prod.fst+N) (rect.sup Prod.snd)

theorem registered_primary_orders (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (N J L₀ : ℕ) :
    let grade := fun i => registeredPrimaryOrder ids extra N J (L₀-i)
    grade L₀ = J ∧ (∀ i, grade i ≤ grade 0) ∧
    ∀ i < L₀,
      let rect := registeredPrimaryRequest ids extra (grade (i+1))
      rect.sup Prod.fst+N ≤ grade i ∧ rect.sup Prod.snd ≤ grade i ∧
      grade (i+1)+N ≤ grade i ∧ grade (i+1)+1 ≤ grade i := by
  intro grade
  have step (i : ℕ) (hi : i < L₀) :
      let rect := registeredPrimaryRequest ids extra (grade (i+1))
      rect.sup Prod.fst+N ≤ grade i ∧ rect.sup Prod.snd ≤ grade i ∧
      grade (i+1)+N ≤ grade i ∧ grade (i+1)+1 ≤ grade i := by
    intro rect
    have eq : grade i = max (rect.sup Prod.fst+N) (rect.sup Prod.snd) := by
      change registeredPrimaryOrder ids extra N J (L₀-i) = _
      rw [show L₀-i = L₀-(i+1)+1 from by omega,registeredPrimaryOrder] <;> rfl
    have mem : (grade (i+1),grade (i+1)+1) ∈ rect :=
      Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
    have one : grade (i+1) ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) mem
    have two : grade (i+1)+1 ≤ rect.sup Prod.snd := Finset.le_sup (f:=Prod.snd) mem
    omega
  refine ⟨by simp [grade,registeredPrimaryOrder],?_,step⟩
  intro i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases hi : i < L₀
    · exact (Nat.le_of_succ_le (step i hi).2.2.2).trans ih
    have eq : grade (i+1) = grade i := by
      unfold grade
      rw [show L₀-(i+1) = L₀-i by omega]
    exact eq.le.trans ih

#print axioms registered_primary_orders

/-- Table of input rectangles in evaluation order, including the
terminal section. This table depends on no material or amplitude. -/
def registeredPrimaryRectangles (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ) (i : Fin (ℓ+1)) : Finset (ℕ × ℕ) :=
  let extra := registeredPrimarySectionSlots ids
  registeredPrimaryRequest ids extra (registeredPrimaryOrder ids extra N J (ℓ-i.val))

def registeredPrimaryReserve (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ) : ℕ :=
  ∑ i, (registeredPrimaryRectangles ids N J ℓ i).sup Prod.fst

/-- Each requested pair is available from the preceding order, with
N spare moments. The first order therefore bounds the whole chain. -/
theorem registered_primary_rectangles_fit (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ) :
    let extra := registeredPrimarySectionSlots ids
    let grade := fun i => registeredPrimaryOrder ids extra N J (ℓ+1-i)
    let rect := registeredPrimaryRectangles ids N J ℓ
    grade (ℓ+1) = J ∧
    ∀ i : Fin (ℓ+1), grade i.val ≤ grade 0 ∧
      rect i = registeredPrimaryRequest ids extra (grade (i.val+1)) ∧
      (rect i).sup Prod.fst + N ≤ grade i.val ∧
      (rect i).sup Prod.snd ≤ grade i.val ∧
      ∀ z ∈ rect i, z.1 + N ≤ grade 0 ∧ z.2 ≤ grade 0 := by
  intro extra grade rect
  obtain ⟨terminal,cap,step⟩ := registered_primary_orders ids extra N J (ℓ+1)
  refine ⟨terminal,?_⟩
  intro i
  have eq : rect i = registeredPrimaryRequest ids extra (grade (i.val+1)) := by
    dsimp only [rect,grade,registeredPrimaryRectangles,extra]
    rw [show ℓ+1-(i.val+1) = ℓ-i.val by omega]
  have cover := step i.val i.isLt
  change (registeredPrimaryRequest ids extra (grade (i.val+1))).sup Prod.fst + N ≤ grade i.val ∧
    (registeredPrimaryRequest ids extra (grade (i.val+1))).sup Prod.snd ≤ grade i.val ∧ _ at cover
  rw [← eq] at cover
  refine ⟨cap i.val,eq,cover.1,cover.2.1,?_⟩
  intro z hz
  exact ⟨((Nat.add_le_add_right (Finset.le_sup (f:=Prod.fst) hz) N).trans cover.1).trans
    (cap i.val), ((Finset.le_sup (f:=Prod.snd) hz).trans cover.2.1).trans (cap i.val)⟩

#print axioms registered_primary_rectangles_fit

#print axioms registeredGainSlots
#print axioms registeredPrimarySectionSlots
#print axioms registeredPrimaryRequest
#print axioms registeredPrimaryOrder
#print axioms registeredPrimaryRectangles
#print axioms registeredPrimaryReserve

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
