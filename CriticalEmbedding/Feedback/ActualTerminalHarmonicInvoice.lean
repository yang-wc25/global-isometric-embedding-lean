import CriticalEmbedding.Feedback.ActualTerminalHarmonicGate
import CriticalEmbedding.Feedback.PrimaryOrderRequests
import CriticalEmbedding.Convergence.PhysicalForcingSeedBudget

/-! Pay the two nonzero particular rows on the first harmonic edge.
This is the zero-moment entry of the same source rectangle, transported
to the solving width. Every subsequent edge uses the very same gate
budget at the next derivative of its profile order. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Convergence Convergence.Smoothing GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical NNReal ContDiff

variable {n stage : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem registered_terminal_harmonic_orders (slots : ℕ → ℕ → Finset (ℕ × ℕ))
    (N g t : ℕ) :
    let extra := registeredPrimarySectionSlots slots
    let rect := registeredPrimaryRectangles slots N (g+3) (t+1)
    let grade := fun p => registeredPrimaryOrder slots extra N (g+3) (t+1-p)
    let need := registeredPrimaryOrder slots extra N (g+3) (t+1+1)
    g+3 ≤ (rect 0).sup Prod.snd ∧ (rect 0).sup Prod.snd ≤ need ∧
    g+4 ≤ need ∧ ∀ i : Fin (t+1), g+4 ≤ grade i.val+1 := by
  intro extra rect grade need
  have atLeast (i : ℕ) : g+3 ≤ grade i := by
    have sub := registered_primary_orders slots extra N (g+3) (t+1-i)
    exact sub.1.ge.trans (sub.2.1 (t+1-i))
  have mark : (grade 0,grade 0+1) ∈ rect 0 :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have entry : grade 0+1 ≤ (rect 0).sup Prod.snd := Finset.le_sup (f:=Prod.snd) mark
  have upper : (rect 0).sup Prod.snd ≤ need :=
    ((registered_primary_rectangles_fit slots N (g+3) (t+1)).2 0).2.2.2.1
  have room := (Nat.add_le_add_right (atLeast 0) 1).trans entry
  exact ⟨(Nat.le_succ _).trans room,upper,room.trans upper,
    fun i => Nat.add_le_add_right (atLeast i.val) 1⟩

private theorem harmonic_invoice_jet {m j : ℕ} {d u : Pos} {U : Set X}
    {T : X → StrongDual ℝ S} {C price seed : ℝ}
    (width : (u:ℝ) ≤ 2*(d:ℝ)) (order : j ≤ m) (cn : 0 ≤ C) (fits : price ≤ seed)
    (jet : ForcingJet m d U U T (C*price)) :
    ForcingJet j u U U T ((2:ℝ)^j*C*seed) := by
  have low : ForcingJet j d U U T (C*price) :=
    ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
      fun l hl x hx => jet.budget.2.2 l (hl.trans order) x hx⟩
  apply (low.change_width_of_le_mul (delta:=u) (B:=2) (by norm_num) width).increase
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left fits (mul_nonneg (by positivity) cn)

/-- The preselected coefficient pays the actual first edge for all four
solving widths, including a dormant registered row. The factor of two
per derivative applies only to the measured position and pair. -/
theorem registered_terminal_harmonic_invoice
    (par : PhysicalFeedbackParameters n stage) (rate : ForcingSeedRate)
    (count : ℝ≥0) (dimension : 2 ≤ n) (enough : 2*(n:ℝ) ≤ (count:ℝ))
    (slots : ℕ → ℕ → Finset (ℕ × ℕ)) (N g t : ℕ) (C : ℝ) (cn : 0 ≤ C) :
    let τ := par.β+par.η
    let growth := (2:ℝ≥0)*count
    let incoming := rate.positiveRate
    let rect := registeredPrimaryRectangles slots N (g+3) (t+1)
    let p₀ := (rect 0).sup Prod.fst
    let m₀ := (rect 0).sup Prod.snd
    let row := (2:ℝ)^(g+3)*C
    0 ≤ row ∧ ∀ h : ℝ, ∀ hp : 0 < h, h ≤ 1 →
    let δ := h^(blockExponent stage+2*par.β)
    let seed := incoming.value h δ τ 1 * h^(-(growth:ℝ)*τ)
    let amount := incoming.value h δ τ 1 * h^(-par.η+ -(2*par.η))
    let d : Pos := ⟨Real.sqrt δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let d₂ := registeredPrimaryWidth d
    0 < seed ∧ amount ≤ seed ∧
    ∀ (u : Pos) (k : ℤ), 1 ≤ k → k ≤ 4 → (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2 →
    ∀ (c : X) (U : Set X) (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)), IsOpen U →
    (∀ p ≤ p₀, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ y ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (y-c)‖) →
      ForcingJet m₀ d O O T.1 (C*amount/R^p) ∧
      ForcingJet m₀ d O O T.2 (C*amount/R^p)) →
    ForcingJet (g+3) u U U T.1 (row*seed) ∧
    ForcingJet (g+3) u U U T.2 (row*seed) := by
  intro τ growth incoming rect p₀ m₀ row
  refine ⟨mul_nonneg (by positivity) cn,?_⟩
  intro h hp small δ seed amount d d₂
  have positive : 0 < incoming.value h δ τ 1 :=
    (rate.positiveRate_spec hp (Real.rpow_pos_of_pos hp _) (τ:=τ) 1).1
  have dn : (2:ℝ) ≤ n := by exact_mod_cast dimension
  have four : (4:ℝ) ≤ (growth:ℝ) := by
    simp only [growth,NNReal.coe_mul,NNReal.coe_ofNat]
    linarith only [dn,enough]
  have cap : 4*par.η ≤ (growth:ℝ)*τ :=
    mul_le_mul four (le_add_of_nonneg_left par.beta_pos.le) par.eta_pos.le growth.property
  have fits : amount ≤ seed := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [cap,par.eta_pos])) positive.le
  refine ⟨mul_pos positive (Real.rpow_pos_of_pos hp _),fits,?_⟩
  intro u k lo hi pulse c U T op source
  have width := (registered_terminal_harmonic_widths d u k lo hi pulse).2.2
  have order := (registered_terminal_harmonic_orders slots N g t).1
  obtain ⟨left,right⟩ := source 0 (Nat.zero_le _) 1 one_pos U op Subset.rfl (Or.inl rfl)
  rw [pow_zero,div_one] at left right
  exact ⟨harmonic_invoice_jet width order cn fits left,
    harmonic_invoice_jet width order cn fits right⟩

#print axioms registered_terminal_harmonic_orders
#print axioms registered_terminal_harmonic_invoice

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
