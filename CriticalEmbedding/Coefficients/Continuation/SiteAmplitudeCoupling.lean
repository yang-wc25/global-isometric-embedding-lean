import CriticalEmbedding.Coefficients.Continuation.SelectorCoupling
import CriticalEmbedding.Incidence.SiteCutoffs

/-! Regrouping the actual selector array with the site amplitudes constructed
in the incidence packet. The formula uses the given site functions throughout.
The color is part of the label when it changes the interpolation profile. -/

namespace CriticalEmbedding.Coefficients.Continuation

open CriticalEmbedding.Incidence

/-- Regrouping a weighted site sum by its true target keeps every repeated
target in the amplitude of that same target. -/
theorem sum_siteAmplitude_mul {Site Label M : Type*} [Fintype Site] [Fintype Label]
    (target : Site → Label) (w : Site → M → ℝ) (v : Label → ℝ) (x : M) :
    ∑ i, siteAmplitude target w i x * v i = ∑ s, w s x * v (target s) := by
  classical
  simp only [siteAmplitude, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc
    (∑ i, (if target s = i then w s x else 0) * v i) =
        ∑ i, if target s = i then w s x * v i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = w s x * v (target s) := by simp

/-- The color/receiver amplitude of the incidence packet gives the same
linear operator on the same vector of measured names. -/
theorem selectorCoupling_groupedByColorReceiver {Site Name Color M : Type*}
    [Fintype Site] [Fintype Name] [Fintype Color]
    (color : Site → Color) (receiver : Site → Name) (profile : Color → Name → ℝ)
    (w : Site → M → ℝ) (x : M) (v : Name → ℝ) (i : Name) :
    selectorCouplingMap color receiver profile (fun s => w s x) v i =
      ∑ a : Color × Name, siteAmplitude (fun s => (color s, receiver s)) w a x *
        (v a.2 * profile a.1 i) := by
  rw [sum_siteAmplitude_mul]
  exact selectorCouplingMap_apply color receiver profile (fun s => w s x) v i

/-- For grouping by receiver alone, the row profile belongs inside the site
weight. This identity also covers signed interpolation constants. -/
theorem selectorCoupling_groupedByReceiver {Site Name Color M : Type*}
    [Fintype Site] [Fintype Name] (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) (w : Site → M → ℝ) (x : M) (v : Name → ℝ) (i : Name) :
    selectorCouplingMap color receiver profile (fun s => w s x) v i =
      ∑ j : Name, siteAmplitude receiver (fun s y => w s y * profile (color s) i) j x * v j := by
  rw [sum_siteAmplitude_mul, selectorCouplingMap_apply]
  apply Finset.sum_congr rfl
  intro s _
  ring

#print axioms sum_siteAmplitude_mul
#print axioms selectorCoupling_groupedByColorReceiver
#print axioms selectorCoupling_groupedByReceiver

end CriticalEmbedding.Coefficients.Continuation
