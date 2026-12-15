import CriticalEmbedding.Coefficients.NativeMaskedMaterialSlots
import CriticalEmbedding.Installation.NativeAccelerationJets

/-! Weighted spatial jet bounds for pairs, constants, derivatives, operator
application, and the native finite-template raw material tuple, extracted
along a clean dependency boundary from `NativePurchasedShapeHistory`. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

section WeightedMaterialHost

open CriticalEmbedding.Convergence.Smoothing

/-- The product norm keeps the larger of the two actual spatial prices. -/
theorem weighted_jet_pair {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (left : X₀→Y₀) (right : X₀→Z₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smoothLeft : ContDiffOn ℝ ∞ left Ω)
    (smoothRight : ContDiffOn ℝ ∞ right Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J : ℕ) {R S : ℝ}
    (leftPrice : WeightedJetBound J v B left R)
    (rightPrice : WeightedJetBound J v B right S) :
    WeightedJetBound J v B (fun z => (left z,right z)) (max R S) := by
  refine ⟨leftPrice.1.trans (le_max_left _ _),?_⟩
  intro k hk x hx
  have hl := smoothLeft.contDiffAt (opened.mem_nhds (inside hx))
  have hr := smoothRight.contDiffAt (opened.mem_nhds (inside hx))
  rw [iteratedFDeriv_prodMk hl hr (by simp : (k:ℕ∞ω)≤∞),
    ContinuousMultilinearMap.opNorm_prod]
  rcases le_total ‖iteratedFDeriv ℝ k left x‖ ‖iteratedFDeriv ℝ k right x‖ with h | h
  · rw [max_eq_right h]
    exact (rightPrice.2 k hk x hx).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (leftPrice.2 k hk x hx).trans (le_max_left _ _)

/-- A purchased stem is constant in the material coordinate; its only
nonzero contribution to the full host price is its value. -/
theorem weighted_jet_constant {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (u : Y₀) (B : Set X₀) (v : {s:ℝ // 0<s}) (J : ℕ) :
    WeightedJetBound J v B (fun _ : X₀ => u) ‖u‖ := by
  refine ⟨norm_nonneg _,?_⟩
  intro k _ x _
  cases k with
  | zero => rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero, mul_zero]
    exact norm_nonneg _

/-- Paying one further row derivative pays the full row derivative
field. The loss of one observation width is explicit. -/
theorem weighted_jet_fderiv {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field : X₀→Y₀) (B : Set X₀) (v : {s:ℝ // 0<s}) (J : ℕ) {R : ℝ}
    (price : WeightedJetBound (J+1) v B field R) :
    WeightedJetBound J v B (fderiv ℝ field) (R/(v:ℝ)) := by
  refine ⟨div_nonneg price.1 v.property.le,?_⟩
  intro k hk x hx
  rw [norm_iteratedFDeriv_fderiv]
  apply (le_div_iff₀ v.property).2
  calc
    ((v:ℝ)^k*‖iteratedFDeriv ℝ (k+1) field x‖)*(v:ℝ) =
        (v:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) field x‖ := by rw [pow_succ]; ring
    _≤R:=price.2 (k+1) (Nat.add_le_add_right hk 1) x hx


/-- The actual changing reader acts on the actual changing complete
column. The bilinear Leibniz budget keeps both derivative families. -/
theorem weighted_jet_apply {X₀ Y₀ Z₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
    (reader : X₀→Y₀→L[ℝ]Z₀) (column : X₀→Y₀) {Ω B : Set X₀}
    (opened : IsOpen Ω) (smoothReader : ContDiffOn ℝ ∞ reader Ω)
    (smoothColumn : ContDiffOn ℝ ∞ column Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J : ℕ) {R S : ℝ}
    (readerPrice : WeightedJetBound J v B reader R)
    (columnPrice : WeightedJetBound J v B column S) :
    WeightedJetBound J v B (fun z=>reader z (column z)) (2^J*R*S) := by
  have paidReader : JetBudget J v Ω B reader R :=
    ⟨smoothReader.of_le (by simp),readerPrice.1,readerPrice.2⟩
  have paidColumn : JetBudget J v Ω B column S :=
    ⟨smoothColumn.of_le (by simp),columnPrice.1,columnPrice.2⟩
  have paid := JetBudget.bilinear opened inside
    (ContinuousLinearMap.id ℝ (Y₀→L[ℝ]Z₀)) ContinuousLinearMap.norm_id_le paidReader paidColumn
  exact ⟨paid.2.1,paid.2.2⟩


/-- Assemble exactly the tuple consumed by the original finite-template
material solver: complete covector columns, the original reader, mask
and guard. The order of the finite names is retained. -/
def nativeMaterialRaw {X₀ S₀ I₀ : Type*}
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) (z:X₀) (a:I₀) :=
  (columns a z,(reader a z,(mask a z,guard a z)))

theorem nativeMaterialRaw_smooth {X₀ S₀ I₀ : Type*} [Fintype I₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) (Ω:Set X₀)
    (columnsSmooth:∀ a j,ContDiffOn ℝ ∞ (fun z=>columns a z j) Ω)
    (readerSmooth:∀ a,ContDiffOn ℝ ∞ (reader a) Ω)
    (maskSmooth:∀ a,ContDiffOn ℝ ∞ (mask a) Ω)
    (guardSmooth:∀ a,ContDiffOn ℝ ∞ (guard a) Ω) :
    ContDiffOn ℝ ∞ (nativeMaterialRaw count dim columns reader mask guard) Ω := by
  apply contDiffOn_pi.mpr
  intro a
  exact (contDiffOn_pi.mpr (columnsSmooth a)).prodMk
    ((readerSmooth a).prodMk ((maskSmooth a).prodMk (guardSmooth a)))

theorem nativeMaterialRaw_weighted_jets {X₀ S₀ I₀ : Type*} [Fintype I₀]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) {Ω B:Set X₀} (opened:IsOpen Ω) (inside:B⊆Ω)
    (columnsSmooth:∀ a j,ContDiffOn ℝ ∞ (fun z=>columns a z j) Ω)
    (readerSmooth:∀ a,ContDiffOn ℝ ∞ (reader a) Ω)
    (maskSmooth:∀ a,ContDiffOn ℝ ∞ (mask a) Ω)
    (guardSmooth:∀ a,ContDiffOn ℝ ∞ (guard a) Ω)
    (v:{s:ℝ // 0<s}) (J:ℕ) (C R A₀ B₀:ℝ)
    (hC:0≤C) (hR:0≤R) (hA:0≤A₀) (hB:0≤B₀)
    (columnPrice:∀ a j,WeightedJetBound J v B (fun z=>columns a z j) C)
    (readerPrice:∀ a,WeightedJetBound J v B (reader a) R)
    (maskPrice:∀ a,WeightedJetBound J v B (mask a) A₀)
    (guardPrice:∀ a,WeightedJetBound J v B (guard a) B₀) :
    WeightedJetBound J v B (nativeMaterialRaw count dim columns reader mask guard)
      (max C (max R (max A₀ B₀))) := by
  let fee:=max C (max R (max A₀ B₀))
  have feeNonneg:0≤fee:=hC.trans (le_max_left _ _)
  apply weighted_jet_finite_family
    (fun a z=>(columns a z,(reader a z,(mask a z,guard a z)))) opened
  · intro a
    exact (contDiffOn_pi.mpr (columnsSmooth a)).prodMk
      ((readerSmooth a).prodMk ((maskSmooth a).prodMk (guardSmooth a)))
  · exact inside
  · exact feeNonneg
  · intro a
    have masks:=weighted_jet_pair (mask a) (guard a) opened
      (maskSmooth a) (guardSmooth a) inside v J (maskPrice a) (guardPrice a)
    have right:=weighted_jet_pair (reader a) (fun z=>(mask a z,guard a z)) opened
      (readerSmooth a) ((maskSmooth a).prodMk (guardSmooth a)) inside v J (readerPrice a) masks
    have cols:=weighted_jet_finite_family (fun j z=>columns a z j) opened
      (columnsSmooth a) inside v J C hC (columnPrice a)
    exact weighted_jet_pair (columns a) (fun z=>(reader a z,(mask a z,guard a z))) opened
      (contDiffOn_pi.mpr (columnsSmooth a))
      ((readerSmooth a).prodMk ((maskSmooth a).prodMk (guardSmooth a)))
      inside v J cols right



/-- Zeroth-order control of the same raw tuple is separate from its
higher spatial price, so the early primitive constant need not depend
on the subsequently requested derivative order. -/
theorem nativeMaterialRaw_norm {X₀ S₀ I₀ : Type*} [Fintype I₀]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    (count dim:I₀→ℕ)
    (columns:(a:I₀)→X₀→Fin (count a)→StrongDual ℝ S₀)
    (reader:(a:I₀)→X₀→StrongDual ℝ S₀→L[ℝ]CriticalEmbedding.E (dim a))
    (mask guard:I₀→X₀→ℝ) (B:Set X₀) (C R A₀ B₀:ℝ) (hC:0≤C)
    (columnPrice:∀ z∈B,∀ a j,‖columns a z j‖≤C)
    (readerPrice:∀ z∈B,∀ a,‖reader a z‖≤R)
    (maskPrice:∀ z∈B,∀ a,‖mask a z‖≤A₀)
    (guardPrice:∀ z∈B,∀ a,‖guard a z‖≤B₀) :
    ∀ z∈B,‖nativeMaterialRaw count dim columns reader mask guard z‖≤
      max C (max R (max A₀ B₀)) := by
  let fee:=max C (max R (max A₀ B₀))
  have feeNonneg:0≤fee:=hC.trans (le_max_left _ _)
  intro z hz
  apply (pi_norm_le_iff_of_nonneg feeNonneg).mpr
  intro a
  change ‖(columns a z,(reader a z,(mask a z,guard a z)))‖≤fee
  simp only [Prod.norm_def]
  apply max_le
  · exact ((pi_norm_le_iff_of_nonneg hC).mpr (columnPrice z hz a)).trans (le_max_left _ _)
  · apply max_le
    · exact (readerPrice z hz a).trans ((le_max_left R _).trans (le_max_right C _))
    · apply max_le
      · exact (maskPrice z hz a).trans
          ((le_max_left A₀ B₀).trans ((le_max_right R _).trans (le_max_right C _)))
      · exact (guardPrice z hz a).trans
          ((le_max_right A₀ B₀).trans ((le_max_right R _).trans (le_max_right C _)))


end WeightedMaterialHost

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
