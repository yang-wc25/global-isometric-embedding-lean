import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! Common inputs for the actual fourth radial payment. The existing
appended fields, local palette rules and signed discount are shared by
the original consumers and the pointwise payment theorem. -/

noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal

section AppendedField
variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Retain the original mean and concatenate both quadratures of the
oscillatory lists. No multiplier is applied to the installed fields. -/
def MixedPhysicalWeight.appendModes (A B : Weight) : Weight :=
  let J := Fin A.weight.count ⊕ Fin B.weight.count
  let pick := (Fintype.equivFin J).symm
  { weight := {
      count := Fintype.card J
      mean := A.weight.mean
      meanSmooth := A.weight.meanSmooth
      realField := fun j => Sum.elim A.weight.realField B.weight.realField (pick j)
      imagField := fun j => Sum.elim A.weight.imagField B.weight.imagField (pick j)
      wavelength := fun j => Sum.elim A.weight.wavelength B.weight.wavelength (pick j)
      realSmooth := by
        intro j
        cases pick j with
        | inl i => exact A.weight.realSmooth i
        | inr i => exact B.weight.realSmooth i }
    label := fun j => Sum.elim A.label B.label (pick j) }

end AppendedField

/-- Spend the unused part of the loss allowance directly in the active
source sum. Neither the source nor either returned mode is changed. -/
theorem registered_mode_sums {h A g B K E₀ S₀ velocity error loss : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1/100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss ≤ 1/160) (depth : 3 ≤ g*((L+1 : ℕ) : ℝ))
    (move : K*B*h^(3/160:ℝ) ≤ 1) (last : E₀*B*h^(3/160:ℝ) ≤ 1) :
    let v := h^A
    let i := r+1
    S₀ ≤ B*h^(-loss)*v^(-3*(r : ℝ)/2) →
    velocity ≤ K*v^(-3/2 : ℝ)*S₀ →
    error ≤ E₀*h^(g*((L+1 : ℕ) : ℝ))*S₀ →
    (Real.sqrt h)^(i+1)*velocity ≤ 1 * (h^(((i : ℝ)+1)/2-1/40)*v^(-3*(i : ℝ)/2)) ∧
    (Real.sqrt h)^(i+1)*error ≤ 1*h^(2+1/8 : ℝ) := by
  intro v i active movement residual
  have charged : S₀ ≤ (B*h^(3/160:ℝ))*h^(-(loss+3/160))*v^(-3*(r : ℝ)/2) := by
    rw [mul_assoc B,←Real.rpow_add hh,show (3:ℝ)/160 + -(loss+3/160) = -loss by ring]
    exact active
  have entered : loss+3/160 ≤ 1/40 := by linarith only [reserve]
  have paid := integerReturn_quartic_purchase (r:=r) (L:=L) hh h1 hA smallA hr
    (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE entered depth charged movement residual
  rw [mul_assoc] at move last
  have vv : 0 < v := Real.rpow_pos_of_pos hh _
  exact ⟨paid.1.trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg vv.le _))),
    paid.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

theorem marked_union_count {κ : Type*} [DecidableEq κ] (s t : Finset κ)
    {h a b u v : ℝ} (pos : 0 < h) (small : h ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : (s.card:ℝ) ≤ a*h^(-u)) (ht : (t.card:ℝ) ≤ b*h^(-v)) :
    ((s ∪ t).card:ℝ) ≤ (a+b)*h^(-max u v) := by
  rw [add_mul]
  have card : ((s ∪ t).card:ℝ) ≤ (s.card:ℝ) + (t.card:ℝ) := by
    exact_mod_cast Finset.card_union_le s t
  exact card.trans (add_le_add
    (hs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge pos small
      (neg_le_neg (le_max_left u v))) ha))
    (ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge pos small
      (neg_le_neg (le_max_right u v))) hb)))

section LocalPalette

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ

theorem appended_label_at (V W : Weight) (x : M) (f : Row → Prop)
    (left : ∀ i, x ∈ tsupport (V.weight.realField i) ∪ tsupport (V.weight.imagField i) → f (V.label i))
    (right : ∀ i, x ∈ tsupport (W.weight.realField i) ∪ tsupport (W.weight.imagField i) → f (W.label i)) :
    ∀ i, x ∈ tsupport ((V.appendModes W).weight.realField i) ∪
      tsupport ((V.appendModes W).weight.imagField i) → f ((V.appendModes W).label i) := by
  intro i
  simp only [MixedPhysicalWeight.appendModes]
  cases (Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)).symm i with
  | inl a => exact left a
  | inr a => exact right a

theorem palette_letter_at (L : Site) (U : Weight) (P : MixedPrimaryCover L U)
    (b : «ι») (O : Set X) (p : Finset κ) (sub : fourierCellPrimaryPalette L U P b O ⊆ p)
    (y : X) (hy : y ∈ O) (i : Fin U.weight.count)
    (active : (L.chart b).symm y ∈ tsupport (U.weight.realField i) ∪ tsupport (U.weight.imagField i)) :
    U.label i ∈ integerPrimaryWords p 1 := by
  classical
  have body := active.elim (fun h ↦ P.realBody i h) (fun h ↦ P.imagBody i h)
  have mem : P.primary i ∈ fourierCellPrimaryPalette L U P b O :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,body⟩,rfl⟩
  exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters p _).2
    (Or.inr ⟨P.primary i,sub mem,P.label i⟩))

end LocalPalette

#print axioms MixedPhysicalWeight.appendModes
#print axioms registered_mode_sums
#print axioms marked_union_count
#print axioms appended_label_at
#print axioms palette_letter_at

end CriticalEmbedding.Convergence
end
