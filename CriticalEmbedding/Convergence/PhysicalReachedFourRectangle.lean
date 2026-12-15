import CriticalEmbedding.Convergence.PhysicalReachedMeasuredCompletion
import CriticalEmbedding.Convergence.PhysicalReachedPricedOrdinaryPair

/-! Consume the two weighted exceptional readings and the whole-kernel
source estimate at their actual scales. The derivative order and weight
are chosen independently of the selected row and its kernel. -/
noncomputable section
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.NewBatch08
open scoped Classical ContDiff
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

private theorem two_signed_input_rectangles (req:Finset (ℕ × ℕ)) (K J:ℕ)
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g:Fin 2→SchwartzMap (CriticalEmbedding.E n) ℂ) (r s:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ V))
    {X Y:ℝ} (hx:0≤X) (hy:0≤Y)
    (weighted : ∀ k ≤ max K (req.sup Prod.fst), ∀ l ≤ max J (req.sup Prod.snd), ∀ y : (CriticalEmbedding.E n),
      (∀ i, ‖y‖^k * ‖iteratedFDeriv ℝ l (g i:(CriticalEmbedding.E n)→ℂ) y‖ ≤ X) ∧
      ‖y‖^k * ‖iteratedFDeriv ℝ l (r:(CriticalEmbedding.E n)→StrongDual ℝ V) y‖ ≤ Y ∧
      ‖y‖^k * ‖iteratedFDeriv ℝ l (s:(CriticalEmbedding.E n)→StrongDual ℝ V) y‖ ≤ Y) :
    (∑i:Fin 2,(req.sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (g i)) ≤ 2*X ∧
    rowRect (n:=n) K J (StrongDual ℝ V) r ≤ Y ∧
    rowRect (n:=n) K J (StrongDual ℝ V) s ≤ Y := by
  have first (i:Fin 2) : (req.sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (g i) ≤ X := by
    apply Seminorm.finset_sup_apply_le hx
    rintro ⟨k,l⟩ hi
    have hk:k≤req.sup Prod.fst:=Finset.le_sup (s:=req) (f:=Prod.fst) hi
    have hl:l≤req.sup Prod.snd:=Finset.le_sup (s:=req) (f:=Prod.snd) hi
    apply SchwartzMap.seminorm_le_bound ℂ k l _ hx
    intro y
    exact (weighted k (hk.trans (le_max_right _ _)) l (hl.trans (le_max_right _ _)) y).1 i
  refine ⟨by rw [Fin.sum_univ_two,two_mul]; exact add_le_add (first 0) (first 1),?_,?_⟩
  · apply Seminorm.finset_sup_apply_le hy
    rintro ⟨k,l⟩ hi
    obtain ⟨hk,hl⟩:=Finset.mem_Iic.mp hi
    apply SchwartzMap.seminorm_le_bound ℝ k l _ hy
    intro y
    exact (weighted k (hk.trans (le_max_left _ _)) l (hl.trans (le_max_left _ _)) y).2.1
  · apply Seminorm.finset_sup_apply_le hy
    rintro ⟨k,l⟩ hi
    obtain ⟨hk,hl⟩:=Finset.mem_Iic.mp hi
    apply SchwartzMap.seminorm_le_bound ℝ k l _ hy
    intro y
    exact (weighted k (hk.trans (le_max_left _ _)) l (hl.trans (le_max_left _ _)) y).2.2

private theorem two_row_read_norm {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f:ℂ→L[ℝ]ℝ) :
    ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro g
  exact ContinuousLinearMap.opNorm_comp_le f g

/-- The exceptional readings gain one factor of the fast width; the rest
of the same input only has a mass bound. Both output prices use one actual
spectral separation. No price of a zeroth-order projection on a varying
kernel is requested here. -/
theorem price_measured_four_rectangle (n K J:ℕ) (req:Finset (ℕ × ℕ))
    (c₁ c₂ C B gain full:ℝ) (h₁:0≤c₁) (h₂:0≤c₂) (hc:0≤C) (hb:0≤B)
    (hg:0≤gain) (hf:0≤full) :
    let p := max K (req.sup Prod.fst)
    let N := max J (req.sup Prod.snd)
    ∃ a₀ b₀:ℝ, 0≤a₀ ∧ 0≤b₀ ∧
    ∀ {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (g:Fin 2→SchwartzMap (CriticalEmbedding.E n) ℂ) (r s:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ V))
      (A B':SchwartzMap (CriticalEmbedding.E n) ℂ) (a b:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ (CriticalEmbedding.E n)))
      (mass d ε L loss coeff:ℝ), 0≤mass → 0<d → d≤1 → 0<ε →
      0≤L → L≤C → 0≤loss → loss ≤ C*(1+ε⁻¹) → 0≤coeff → coeff≤B →
      (∀ k ≤ p, ∀ l ≤ N, ∀ y:(CriticalEmbedding.E n),
        (∀ i, ‖y‖^k * ‖iteratedFDeriv ℝ l (g i:(CriticalEmbedding.E n)→ℂ) y‖ ≤ gain*mass*d) ∧
        ‖y‖^k * ‖iteratedFDeriv ℝ l (r:(CriticalEmbedding.E n)→StrongDual ℝ V) y‖ ≤ full*mass ∧
        ‖y‖^k * ‖iteratedFDeriv ℝ l (s:(CriticalEmbedding.E n)→StrongDual ℝ V) y‖ ≤ full*mass) →
      let total := c₁ * loss * ∑i:Fin 2,(req.sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (g i)
      let G₀ := coeff * ((2:ℝ)^K * (c₂ * total))
      let rate := fun (u : SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ V)) (o : ℝ) ↦
        (2:ℝ)^K * (‖(2:ℝ)⁻¹‖ * (L * ((2:ℝ)^K *
          (rowRect (n:=n) K J (StrongDual ℝ V) u + o*((2:ℝ)^K * G₀)))))
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      schwartzPacketPrice K J A + schwartzPacketPrice K J B' ≤ (2:ℝ)^K * total →
      schwartzPacketPrice K J a ≤ rate s ‖im‖ →
      schwartzPacketPrice K J b ≤ rate r ‖re‖ →
      let M₀:=mass*(1+ε⁻¹)
      schwartzPacketPrice K J A + schwartzPacketPrice K J B' ≤ a₀*M₀*d ∧
      schwartzPacketPrice K J a ≤ b₀*M₀ ∧ schwartzPacketPrice K J b ≤ b₀*M₀ ∧
      G₀ ≤ B*((2:ℝ)^K*(c₂*(c₁*C*(2*gain))))*M₀*d := by
  intro p N
  let t := (2:ℝ)^K
  let q := c₁ * C * (2*gain)
  let i₀ := ‖Complex.reCLM‖ + ‖Complex.imCLM‖
  let v := B*(t*(c₂*q))
  let b₀ := t*(‖(2:ℝ)⁻¹‖*(C*(t*(full+i₀*(t*v)))))
  have ht:0≤t:=by unfold t; positivity
  have hq:0≤q:=by unfold q; positivity
  have hi:0 ≤ i₀:=by unfold i₀; positivity
  have hv:0≤v:=by unfold v; positivity
  refine ⟨t*q,b₀,mul_nonneg ht hq,
    by unfold b₀; positivity,?_⟩
  intro V _ _ g r s A B' a b mass d ε L loss coeff hm hd width ep hL cap hl gap hco hB
    weighted total G₀ rate re im first second third M₀
  have hn : 0≤M₀ := by unfold M₀; positivity
  have mo : mass ≤ M₀ := le_mul_of_one_le_right hm (le_add_of_nonneg_right (by positivity))
  obtain ⟨sum,rr,ss⟩ := two_signed_input_rectangles req K J g r s
    (mul_nonneg (mul_nonneg hg hm) hd.le) (mul_nonneg hf hm) weighted
  have straight : total ≤ q*M₀*d := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left gap h₁) sum
      (Finset.sum_nonneg (fun _ _ ↦ apply_nonneg _ _)) (by positivity)).trans_eq ?_
    dsimp only [q,M₀]
    ring
  have pos : 0≤total := mul_nonneg (mul_nonneg h₁ hl)
    (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
  have exactImage : G₀ ≤ v*M₀*d := by
    refine (mul_le_mul hB (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left straight h₂) ht)
      (mul_nonneg ht (mul_nonneg h₂ pos)) hb).trans_eq ?_
    unfold v t
    ring
  have gv : G₀ ≤ v*M₀ :=
    exactImage.trans (mul_le_of_le_one_right (mul_nonneg hv hn) width)
  have paid (u:SchwartzMap (CriticalEmbedding.E n) (StrongDual ℝ V)) (o:ℝ) (ho:0≤o) (price:o ≤ i₀)
      (su:rowRect (n:=n) K J (StrongDual ℝ V) u ≤ full*mass) : rate u o ≤ b₀*M₀ := by
    have ok : 0≤G₀ := mul_nonneg hco (mul_nonneg ht (mul_nonneg h₂ pos))
    have lo := su.trans (mul_le_mul_of_nonneg_left mo hf)
    have mix := add_le_add lo (mul_le_mul price (mul_le_mul_of_nonneg_left gv ht) (mul_nonneg ht ok) hi)
    have all := mul_le_mul cap (mul_le_mul_of_nonneg_left mix ht)
      (mul_nonneg ht (add_nonneg (apply_nonneg _ _) (mul_nonneg ho (mul_nonneg ht ok)))) hc
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left all (norm_nonneg (2:ℝ)⁻¹)) ht).trans_eq ?_
    unfold b₀
    ring
  refine ⟨first.trans ((mul_le_mul_of_nonneg_left straight ht).trans_eq (by ring)),second.trans
    (paid s ‖im‖ (norm_nonneg im) ((two_row_read_norm (V:=V) Complex.imCLM).trans
      (le_add_of_nonneg_left (norm_nonneg _))) ss),third.trans
    (paid r ‖re‖ (norm_nonneg re) ((two_row_read_norm (V:=V) Complex.reCLM).trans
      (le_add_of_nonneg_right (norm_nonneg _))) rr),exactImage⟩

#print axioms price_measured_four_rectangle
end CriticalEmbedding.Convergence.ReachedNormal
end
