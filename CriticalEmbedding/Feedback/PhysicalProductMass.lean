import CriticalEmbedding.Feedback.PhysicalOriginalAngles

/-! Actual mass of a common product draw. The inverse marginal density
cancels the mass of the unused labels exactly. Both scalar caps are
selected before the number of labels and their source arities. -/

noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped BigOperators Topology Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1600000

private theorem layout_price (m : ℕ → ℝ) (count arityCap : ℕ) :
    ∃ B ≥ (1:ℝ), ∀ s ≤ count, ∀ arity : Fin s → ℕ, (∀ j, arity j ≤ arityCap) →
      (∏ j, m (arity j)) ≤ B ∧
      ∀ j, |(∏ i ∈ Finset.univ.erase j, m (arity i))⁻¹| ≤ B := by
  let Layout := Σ s : Fin (count+1), Fin s.val → Fin (arityCap+1)
  let debit := fun (p : Layout) (j : Fin p.1.val) =>
    |(∏ i ∈ Finset.univ.erase j, m (p.2 i).val)⁻¹|
  let rate := fun p : Layout =>
    |∏ j, m (p.2 j).val| + ∑ j, debit p j
  have nn (p : Layout) : 0 ≤ rate p :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let B := 1+∑ p : Layout, rate p
  refine ⟨B,le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => nn p),?_⟩
  intro s hs arity ha
  let p : Layout := ⟨⟨s,Nat.lt_succ_of_le hs⟩,fun i => ⟨arity i,Nat.lt_succ_of_le (ha i)⟩⟩
  have part : rate p ≤ ∑ q : Layout, rate q :=
    Finset.single_le_sum (fun q _ => nn q) (Finset.mem_univ p)
  have bound : rate p ≤ B := part.trans (le_add_of_nonneg_left zero_le_one)
  have nonnegative (j : Fin p.1.val) : 0 ≤ debit p j := abs_nonneg _
  constructor
  · exact (le_abs_self _).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nonnegative i)).trans bound)
  · intro j
    have single : debit p j ≤ ∑ i, debit p i :=
      Finset.single_le_sum (fun i _ => nonnegative i) (Finset.mem_univ j)
    exact single.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans bound)

variable {V : ℕ → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
  (μ : ∀ j, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (V j))

def productDensity {s : ℕ} (arity : Fin s → ℕ) (j : Fin s) : ℝ≥0 :=
  ((∏ i ∈ Finset.univ.erase j, μ (arity i) (K (arity i)))⁻¹).toNNReal

/-- This uses the compact original law and the positive angular density
of each label, including singleton and empty products. -/
theorem prepaid_product_mass (count arityCap : ℕ) :
    ∃ B ≥ (1:ℝ), ∀ s ≤ count, ∀ arity : Fin s → ℕ, (∀ j, arity j ≤ arityCap) →
      (∀ j, IsCompact (K (arity j))) →
      (∀ j, (0 : V (arity j)) ∈ interior (K (arity j))) →
      let law := compactMaterialHaar (Set.univ.pi fun j => K (arity j))
        (Measure.pi fun j => μ (arity j))
      law.real univ ≤ B ∧
      ∀ j, 0 < (productDensity μ K arity j : ℝ) ∧ |(productDensity μ K arity j : ℝ)| ≤ B ∧
        law.real univ * (productDensity μ K arity j : ℝ) = (μ (arity j)).real (K (arity j)) := by
  let m := fun j => (μ j).real (K j)
  obtain ⟨B,one,paid⟩ := layout_price m count arityCap
  refine ⟨B,one,?_⟩
  intro s hs arity ha compact inside law
  let set := fun j => K (arity j)
  let laws := fun j => μ (arity j)
  let body := Set.univ.pi set
  have ck : IsCompact body := isCompact_univ_pi compact
  have push := congrArg (fun ν : Measure ((j : Fin s) → V (arity j)) => ν univ)
    (compactMaterialHaar_spec body (Measure.pi laws) ck).2
  have eq : law univ = Measure.pi laws body := by
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] using push
  have volume : law.real univ = ∏ j, m (arity j) := by
    change (law univ).toReal = _
    rw [eq,show Measure.pi laws body = ∏ j, laws j (set j) from Measure.pi_pi _ set,
      ENNReal.toReal_prod] <;> rfl
  have positive (j : Fin s) : 0 < m (arity j) := by
    have h := (isOpen_interior.measure_pos (laws j) ⟨0,inside j⟩).trans_le
      (measure_mono (interior_subset : interior (set j) ⊆ set j))
    exact ENNReal.toReal_pos h.ne' (compact j).measure_lt_top.ne
  rw [volume]
  refine ⟨(paid s hs arity ha).1,?_⟩
  intro j
  have density : (productDensity μ K arity j : ℝ) =
      (∏ i ∈ Finset.univ.erase j, m (arity i))⁻¹ := by
    change ((∏ i ∈ Finset.univ.erase j, μ (arity i) (K (arity i)))⁻¹).toReal = _
    rw [ENNReal.toReal_inv,ENNReal.toReal_prod] <;> rfl
  rw [density]
  have live : 0 < ∏ i ∈ Finset.univ.erase j, m (arity i) :=
    Finset.prod_pos (fun i _ => positive i)
  refine ⟨inv_pos.mpr live,(paid s hs arity ha).2 j,?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun i => m (arity i)) (Finset.mem_univ j),
    mul_assoc,mul_inv_cancel₀ live.ne',mul_one]

#print axioms prepaid_product_mass
end CriticalEmbedding.Endpoint.PhysicalAngles
