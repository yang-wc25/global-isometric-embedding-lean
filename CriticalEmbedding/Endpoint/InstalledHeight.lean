import CriticalEmbedding.Endpoint.HeightSeparation
import CriticalEmbedding.Endpoint.IncrementBudgets

/-!
# The remaining margins after a finite installation

The reference entering the correction series is the actual installed map.
These lemmas transfer the complete height certificate through its measured
finite changes. Subsequent increments start from that attained reference,
so the same installation charge is not paid a second time.

Fixed manuscript: lines 2264–2267, 2303–2307 and 3702–3714.
-/

namespace CriticalEmbedding.Endpoint

/-- Retain the full reference-height certificate with its exact remaining
chord and cross-component margins. -/
theorem heightMargins_of_perturbation {X : Type*} [TopologicalSpace X] {a : ℕ}
    (b H : X → E a) (d : X → X → ℝ) {cb db L η : ℝ}
    (hb : Reference.Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x →
      ‖(H x - b x) - (H y - b y)‖ ≤ L * d x y)
    (hval : ∀ x, ‖H x - b x‖ ≤ η) :
    Reference.Draft.heightMargins H d (cb - L) (db - 2 * η) := by
  obtain ⟨_, _, hd, hchord, hsep⟩ := hb
  obtain ⟨hc, hs⟩ := perturbedHeightBounds b H
    (fun x y ↦ y ∈ connectedComponent x) d hchord hsep hLip hval
  exact ⟨sub_pos.mpr hL, sub_pos.mpr hη, hd, hc, hs⟩

/-- Every prefix of the same actual installation sequence retains the stated
remaining margins when its two displacement costs stay inside the reserves. -/
theorem heightMargins_after_physical_prefix {X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {a : ℕ}
    (F U : ℕ → X → V) (hstep : ∀ j x, F (j + 1) x = F j x + U j x)
    (project : V →ₗ[ℝ] E a) (d : X → X → ℝ) {cb db L η : ℝ}
    (hb : Reference.Draft.heightMargins (fun x ↦ project (F 0 x)) d cb db)
    (hL : L < cb) (hη : 2 * η < db)
    (hd : ∀ x y, y ∈ connectedComponent x → 0 ≤ d x y)
    (chordCost valueCost : ℕ → ℝ)
    (hchordStep : ∀ j x y, y ∈ connectedComponent x →
      ‖project (U j x) - project (U j y)‖ ≤ chordCost j * d x y)
    (hvalueStep : ∀ j x, ‖project (U j x)‖ ≤ valueCost j)
    (hchordBudget : ∀ N, ∑ j ∈ Finset.range N, chordCost j ≤ L)
    (hvalueBudget : ∀ N, ∑ j ∈ Finset.range N, valueCost j ≤ η) :
    ∀ N, Reference.Draft.heightMargins (fun x ↦ project (F N x)) d
      (cb - L) (db - 2 * η) := by
  obtain ⟨hLip, hval⟩ := physicalHeightBudgets F U hstep project
    (fun x y ↦ y ∈ connectedComponent x) d chordCost valueCost hd
    hchordStep hvalueStep hchordBudget hvalueBudget
  intro N
  exact heightMargins_of_perturbation (fun x ↦ project (F 0 x))
    (fun x ↦ project (F N x)) d hb hL hη (hLip N) (hval N)

#print axioms heightMargins_of_perturbation
#print axioms heightMargins_after_physical_prefix

end CriticalEmbedding.Endpoint
