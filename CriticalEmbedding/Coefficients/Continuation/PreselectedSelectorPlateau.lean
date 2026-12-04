import CriticalEmbedding.Coefficients.Continuation.PreselectedSiteCutoffs
import CriticalEmbedding.Coefficients.Continuation.SelectorPlateau

/-! A counted menu of selectors before the data-dependent funded sites are
chosen. The chosen array reads each actual receiver, with all of its chart
jets, in a neighborhood of its own core. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set Filter
open scoped Topology ContDiff

theorem existsPreselectedActualSelectorPlateaus {Site Color Name X H M : Type*}
    [Fintype Site] [Fintype Name] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] :
    ∃ menu : Set (Site → M → ℝ), menu.Countable ∧
      ∀ K U : Site → Set M, (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ U s) →
        ∃ w ∈ menu,
          (∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w s) ∧ K s ⊆ interior {y | w s y = 1} ∧
            tsupport (w s) ⊆ U s) ∧
          (∀ a : Finset Site, (⋂ s ∈ a, tsupport (w s)) = ∅ ↔ (⋂ s ∈ a, K s) = ∅) ∧
          ∀ (color : Site → Color) (receiver : Site → Name) (profile : Color → Name → ℝ)
            (b : M → Name → ℝ) (ε : ℝ),
            (∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t)) →
            ∀ s x, x ∈ K s →
              let L (y : M) := selectorCouplingMap color receiver profile (fun q => w q y)
              let Φ (y : M) := couplingInverse L (ε, y) (b y)
              let reading := selectorColorReading color receiver w Φ (color s)
              (reading =ᶠ[𝓝 x] (fun y => Φ y (receiver s))) ∧
              mfderiv I 𝓘(ℝ, ℝ) reading x = mfderiv I 𝓘(ℝ, ℝ) (fun y => Φ y (receiver s)) x ∧
              ∀ center : M, x ∈ (extChartAt I center).source →
                let e := extChartAt I center
                ∀ k : ℕ, iteratedFDeriv ℝ k (reading ∘ e.symm) (e x) =
                  iteratedFDeriv ℝ k ((fun y => Φ y (receiver s)) ∘ e.symm) (e x) := by
  classical
  obtain ⟨menu, hmenu, hsmooth, hselect⟩ := existsPreselectedIncidenceSiteCutoffs (D := Site) (M := M) I
  refine ⟨menu, hmenu, ?_⟩
  intro K U hKU
  obtain ⟨V, w, hw, hV, _, hmask, hinc⟩ := hselect K U hKU
  refine ⟨w, hw, fun s => ⟨(hsmooth w hw s).1, (hmask s).1,
    (hmask s).2.1.trans (subset_closure.trans (hV s).2.2.1)⟩, hinc, ?_⟩
  intro color receiver profile b ε hcolor s x hx
  have hone : ∀ᶠ y in 𝓝 x, w s y = 1 := mem_interior_iff_mem_nhds.mp ((hmask s).1 hx)
  have hdisj (t : Site) (ht : t ≠ s) (hc : color t = color s) :
      Disjoint (tsupport (w s)) (tsupport (w t)) := by
    have hcores : (⋂ q ∈ ({s, t} : Finset Site), K q) = ∅ := by
      simpa using disjoint_iff_inter_eq_empty.mp (hcolor s t ht.symm hc.symm)
    apply disjoint_iff_inter_eq_empty.mpr
    simpa using (hinc {s, t}).mpr hcores
  let L (y : M) := selectorCouplingMap color receiver profile (fun q => w q y)
  let Φ (y : M) := couplingInverse L (ε, y) (b y)
  exact ⟨selectorColorReading_eventuallyEq color receiver w Φ s x hone hdisj,
    actualSelectorPlateau_mfderiv (I := I) color receiver profile w b ε s x hone hdisj,
    fun center hc => actualSelectorPlateau_chartJets (I := I) color receiver profile w b ε
      s x center hc hone hdisj⟩

#print axioms existsPreselectedActualSelectorPlateaus

end CriticalEmbedding.Coefficients.Continuation
