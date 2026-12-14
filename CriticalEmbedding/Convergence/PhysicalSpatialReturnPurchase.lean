import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! Pay the mixed modes on a fixed atlas before choosing the physical
state. The actual mode prices are retained, including the two mean
coefficients that occur in those prices. Bounds for the separate mean
solver are used only by the compatibility theorems for a complete return.
The inverse may use a different positive amplitude gain. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

variable {κ idx J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (windows : MixedPriceGeometry ag)

/-- The part of a physical return's budget consumed by its mode sums.
The numerical prices are exactly the original prices. An independent
mean solver need not impose its undiscounted cap on this mode consumer. -/
def mixedModeFitsFour (L : MixedPhysicalSite κ idx n M) (R : MixedInverseRates)
    (c : MixedStageRates) (m depth : ℕ) (i : Fin 3) (rate loss : ℝ) : Prop :=
  let bill := mixedChainPrices (q:=q) j dual basis L R c m depth (i.val+2) rate
  c.cutLoss + ((i.val+2:ℕ):ℝ)*loss + c.seedLoss ≤ 1/160 ∧
  bill.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ bill.2*L.amplitude^(3/160:ℝ) ≤ 1

theorem mixedReturnFitsFour.modes
    {L : MixedPhysicalSite κ idx n M} {R : MixedInverseRates}
    {c : MixedStageRates} {m depth : ℕ} {i : Fin 3} {rate loss : ℝ}
    (paid : mixedReturnFitsFour (q:=q) j dual basis L R c m depth i rate loss) :
    mixedModeFitsFour (q:=q) j dual basis L R c m depth i rate loss :=
  ⟨paid.1, paid.2.2.2⟩

theorem mixedModeFitsFour.with_means
    {L : MixedPhysicalSite κ idx n M} {R : MixedInverseRates}
    {c : MixedStageRates} {m depth : ℕ} {i : Fin 3} {rate loss : ℝ}
    (paid : mixedModeFitsFour (q:=q) j dual basis L R c m depth i rate loss)
    (move : (c.meanMovement:ℝ) ≤ 3) (last : (c.meanError:ℝ) ≤ 3) :
    mixedReturnFitsFour (q:=q) j dual basis L R c m depth i rate loss :=
  ⟨paid.1, move, last, paid.2⟩

private theorem fixed_return_charge {K x h a : ℝ} (hn : 0 ≤ K) (pos : 0 < a)
    (hp : 0 < h) (small : h ≤ fixedSourceThreshold K a 1) (le : x ≤ K) :
    x * h^a ≤ 1 := by
  have paid := (fixedSourceThreshold_spec hn pos zero_lt_one).2.2 h 1 hp small
    zero_lt_one le_rfl 1 le_rfl K hn le_rfl
  rw [one_mul, pow_one, mul_comm] at paid
  exact (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg hp.le a)).trans paid

/-- The installed transition is a function of the actual carrier windows.
A single upper bound on the number of active letters pays both mode sums.
The same amplitude also pays the unit inverse at its own positive gap. -/
theorem exists_mixed_mode_entry
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ) (i : Fin 3)
    (count loss : ℝ≥0) (gap : 0 < c.gap)
    (reserve : c.cutLoss + ((i.val+2:ℕ):ℝ)*(loss:ℝ) + c.seedLoss ≤ 1/160) :
    ∃ entry : ℝ, 0 < entry ∧ entry < 1 ∧
      ∀ L : MixedPhysicalSite κ idx n M, L.atlas = ag → L.window = windows.window →
        L.amplitude ≤ entry → ∀ rate actual : ℝ≥0, rate ≤ count → actual ≤ loss →
        mixedModeFitsFour (q:=q) j dual basis L R c m depth i rate actual ∧
        (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
          ((c.determinant:ℝ)*L.amplitude^c.gap) ≤ 1 := by
  let bill := earlyMixedPrice (κ:=κ) (q:=q) j dual basis ag windows R c m depth (i.val+2) count
  let unit := mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth
  let K := max bill.1 bill.2
  let inversePrice := unit.1 * (c.determinant:ℝ)
  have kp : 0 ≤ K :=
    (earlyMixedPrice_nonneg (κ:=κ) (q:=q) j dual basis ag windows R c m depth
      (i.val+2) count.property).1.trans (le_max_left _ _)
  have dp : 0 ≤ inversePrice := mul_nonneg
    (zero_le_one.trans (mixedUnitFees_spec (κ:=κ) («ι»:=idx) (q:=q) (M:=M)
      j dual basis R m depth).1) c.determinant.property
  have pos : (0:ℝ) < 3/160 := by norm_num
  have modes := fixedSourceThreshold_spec kp pos zero_lt_one
  have inverse := fixedSourceThreshold_spec dp gap zero_lt_one
  refine ⟨min (fixedSourceThreshold K (3/160) 1) (fixedSourceThreshold inversePrice c.gap 1),
    lt_min modes.1 inverse.1, (min_le_left _ _).trans_lt modes.2.1, ?_⟩
  intro L same window small rate actual many low
  have both := le_min_iff.mp small
  have fit : c.cutLoss + ((i.val+2:ℕ):ℝ)*(actual:ℝ) + c.seedLoss ≤ 1/160 :=
    (add_le_add (add_le_add (le_refl c.cutLoss)
      (mul_le_mul_of_nonneg_left (show (actual:ℝ) ≤ (loss:ℝ) from low)
        (Nat.cast_nonneg _))) (le_refl c.seedLoss)).trans reserve
  have bound := mixedChainPrices_mono_primaryCount (q:=q) j dual basis L R c m depth
    (i.val+2) many
  have equal : mixedChainPrices (q:=q) j dual basis L R c m depth (i.val+2) count = bill :=
    mixedChainPrices_eq_early (q:=q) j dual basis ag windows L same window R c m depth (i.val+2) count
  have first := bound.1.trans_eq (congrArg Prod.fst equal)
  have second := bound.2.trans_eq (congrArg Prod.snd equal)
  constructor
  · exact ⟨fit,
      fixed_return_charge kp pos L.positive both.1 (first.trans (le_max_left _ _)),
      fixed_return_charge kp pos L.positive both.1 (second.trans (le_max_right _ _))⟩
  · rw [← mul_assoc]
    exact fixed_return_charge dp gap L.positive both.2 le_rfl

/-- A complete return uses the same purchased mode threshold and the
separately supplied mean bounds. -/
theorem exists_mixed_return_entry
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ) (i : Fin 3)
    (count loss : ℝ≥0) (gap : 0 < c.gap)
    (reserve : c.cutLoss + ((i.val+2:ℕ):ℝ)*(loss:ℝ) + c.seedLoss ≤ 1/160)
    (move : (c.meanMovement:ℝ) ≤ 3) (last : (c.meanError:ℝ) ≤ 3) :
    ∃ entry : ℝ, 0 < entry ∧ entry < 1 ∧
      ∀ L : MixedPhysicalSite κ idx n M, L.atlas = ag → L.window = windows.window →
        L.amplitude ≤ entry → ∀ rate actual : ℝ≥0, rate ≤ count → actual ≤ loss →
        mixedReturnFitsFour (q:=q) j dual basis L R c m depth i rate actual ∧
        (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
          ((c.determinant:ℝ)*L.amplitude^c.gap) ≤ 1 := by
  obtain ⟨entry,hp,small,paid⟩ := exists_mixed_mode_entry (κ:=κ) (q:=q)
    j dual basis ag windows R c m depth i count loss gap reserve
  refine ⟨entry,hp,small,?_⟩
  intro L same window h rate actual many low
  have actualPaid := paid L same window h rate actual many low
  exact ⟨mixedModeFitsFour.with_means j dual basis actualPaid.1 move last, actualPaid.2⟩

/-- For the fourth return the old and the added palette contribute
additively to occupancy, while the larger loss pays both. The installed
depth provides the required positive gap. -/
theorem exists_mixed_fourth_mode_entry
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (count₁ count₂ loss₁ loss₂ : ℝ≥0)
    (long : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (reserve : c.cutLoss + 4 * max (loss₁:ℝ) (loss₂:ℝ) + c.seedLoss ≤ 1/160) :
    ∃ entry : ℝ, 0 < entry ∧ entry < 1 ∧
      ∀ L : MixedPhysicalSite κ idx n M, L.atlas = ag → L.window = windows.window →
        L.amplitude ≤ entry → ∀ a b u v : ℝ≥0, a ≤ count₁ → b ≤ count₂ → u ≤ loss₁ → v ≤ loss₂ →
        mixedModeFitsFour (q:=q) j dual basis L R c m depth 2 ((a:ℝ)+b) (max (u:ℝ) (v:ℝ)) ∧
        (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
          ((c.determinant:ℝ)*L.amplitude^c.gap) ≤ 1 := by
  have gap : 0 < c.gap := pos_of_mul_pos_left
    ((show (0:ℝ) < 3 by norm_num).trans_le long) (Nat.cast_nonneg _)
  have coeMax (x y : ℝ≥0) : (↑(max x y) : ℝ) = max (x:ℝ) (y:ℝ) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (show (x:ℝ) ≤ (y:ℝ) from h)]
    · rw [max_eq_left h, max_eq_left (show (y:ℝ) ≤ (x:ℝ) from h)]
  have four : (((2:Fin 3).val + 2 : ℕ) : ℝ) = 4 := by
    change ((4:ℕ):ℝ) = 4
    norm_num
  obtain ⟨entry,hp,small,paid⟩ := exists_mixed_mode_entry (κ:=κ) (q:=q)
    j dual basis ag windows R c m depth 2 (count₁+count₂) (max loss₁ loss₂) gap
    (by rw [four,coeMax]; exact reserve)
  refine ⟨entry,hp,small,?_⟩
  intro L same window h a b u v ha hb hu hv
  have actual := paid L same window h (a+b) (max u v) (add_le_add ha hb) (max_le_max hu hv)
  rw [NNReal.coe_add,coeMax] at actual
  exact actual

/-- Preserve the complete fourth-return interface. Its two mean caps are
independent of the newly purchased mode threshold. -/
theorem exists_mixed_fourth_entry
    (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (count₁ count₂ loss₁ loss₂ : ℝ≥0)
    (long : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (reserve : c.cutLoss + 4 * max (loss₁:ℝ) (loss₂:ℝ) + c.seedLoss ≤ 1/160)
    (move : (c.meanMovement:ℝ) ≤ 3) (last : (c.meanError:ℝ) ≤ 3) :
    ∃ entry : ℝ, 0 < entry ∧ entry < 1 ∧
      ∀ L : MixedPhysicalSite κ idx n M, L.atlas = ag → L.window = windows.window →
        L.amplitude ≤ entry → ∀ a b u v : ℝ≥0, a ≤ count₁ → b ≤ count₂ → u ≤ loss₁ → v ≤ loss₂ →
        mixedReturnFitsFour (q:=q) j dual basis L R c m depth 2 ((a:ℝ)+b) (max (u:ℝ) (v:ℝ)) ∧
        (mixedUnitFees (κ:=κ) («ι»:=idx) (q:=q) (M:=M) j dual basis R m depth).1 *
          ((c.determinant:ℝ)*L.amplitude^c.gap) ≤ 1 := by
  obtain ⟨entry,hp,small,paid⟩ := exists_mixed_fourth_mode_entry (κ:=κ) (q:=q)
    j dual basis ag windows R c m depth count₁ count₂ loss₁ loss₂ long reserve
  refine ⟨entry,hp,small,?_⟩
  intro L same window h a b u v ha hb hu hv
  have actual := paid L same window h a b u v ha hb hu hv
  exact ⟨mixedModeFitsFour.with_means j dual basis actual.1 move last, actual.2⟩

#print axioms mixedReturnFitsFour.modes
#print axioms mixedModeFitsFour.with_means
#print axioms exists_mixed_mode_entry
#print axioms exists_mixed_fourth_mode_entry
#print axioms exists_mixed_return_entry
#print axioms exists_mixed_fourth_entry

end CriticalEmbedding.Convergence
end
