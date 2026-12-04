import CriticalEmbedding.Reference.InterfaceDraft
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Height separation for the limiting map

TeX lines 3688–3714 use the reference height after its finite modifications.
A difference estimate on each component and a value estimate across components
preserve explicit parts of its two margins.
-/

namespace CriticalEmbedding.Endpoint

/-- Compare the reference chord with the new chord and the change between their endpoints. -/
private theorem referenceChord_le {V : Type*} [NormedAddCommGroup V] (u v a b : V) :
    ‖u - v‖ ≤ ‖a - b‖ + ‖(a - u) - (b - v)‖ := by
  have heq : u - v = (a - b) - ((a - u) - (b - v)) := by abel
  calc
    ‖u - v‖ = ‖(a - b) - ((a - u) - (b - v))‖ := congrArg (fun z : V => ‖z‖) heq
    _ ≤ _ := norm_sub_le _ _

/-- Quantitative margins for a perturbed height. The relation identifies the
pairs for which the within-component chord and discrepancy estimates apply.
The bounds hold before imposing strict smallness on either error. -/
theorem perturbedHeightBounds {X V : Type*} [NormedAddCommGroup V]
    (b H : X → V) (same : X → X → Prop) (d : X → X → ℝ) {cb db L η : ℝ}
    (hchord : ∀ x y, same x y → cb * d x y ≤ ‖b x - b y‖)
    (hsep : ∀ x y, ¬ same x y → db ≤ ‖b x - b y‖)
    (hLip : ∀ x y, same x y → ‖(H x - b x) - (H y - b y)‖ ≤ L * d x y)
    (hval : ∀ x, ‖H x - b x‖ ≤ η) :
    (∀ x y, same x y → (cb - L) * d x y ≤ ‖H x - H y‖) ∧
      (∀ x y, ¬ same x y → db - 2 * η ≤ ‖H x - H y‖) := by
  constructor
  · intro x y hs
    rw [sub_mul]
    linarith only [hchord x y hs, hLip x y hs,
      referenceChord_le (b x) (b y) (H x) (H y)]
  · intro x y hs
    linarith only [hsep x y hs, hval x, hval y, norm_sub_le (H x - b x) (H y - b y),
      referenceChord_le (b x) (b y) (H x) (H y)]

/-- A fixed height projection of the same map supplies global injectivity once
the discrepancy uses less than the available chord margin and less than half
the cross-component separation. The same-component bound on the discrepancy
is the result of integrating the derivative bound along curves in TeX 3708–3710. -/
theorem injective_of_projectedHeight {X Y : Type*} [TopologicalSpace X] {a : ℕ}
    (F : X → Y) (π : Y → E a) (b : X → E a) (d : X → X → ℝ) {cb db L η : ℝ}
    (hb : Reference.Draft.heightMargins b d cb db) (hL : L < cb) (hη : 2 * η < db)
    (hLip : ∀ x y, y ∈ connectedComponent x →
      ‖(π (F x) - b x) - (π (F y) - b y)‖ ≤ L * d x y)
    (hval : ∀ x, ‖π (F x) - b x‖ ≤ η) :
    Function.Injective F := by
  obtain ⟨_, _, hd, hchord, hsep⟩ := hb
  obtain ⟨withinComponent, acrossComponents⟩ :=
    perturbedHeightBounds b (fun x => π (F x)) (fun x y => y ∈ connectedComponent x)
      d hchord hsep hLip hval
  intro x y hF
  by_contra hxy
  have hpos : 0 < ‖π (F x) - π (F y)‖ := by
    by_cases hs : y ∈ connectedComponent x
    · exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hL) (hd x y hs hxy)) (withinComponent x y hs)
    · exact lt_of_lt_of_le (sub_pos.mpr hη) (acrossComponents x y hs)
  simp only [hF, sub_self, norm_zero, lt_self_iff_false] at hpos

end CriticalEmbedding.Endpoint
