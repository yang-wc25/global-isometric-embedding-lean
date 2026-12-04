import CriticalEmbedding.Coefficients.Continuation.SiteAmplitudeCoupling

/-! The larger selectors at manuscript lines 712–715 and 785–795 isolate the
actual receiving measurement on a funded site, including its material firsts. -/

namespace CriticalEmbedding.Coefficients.Continuation

open CriticalEmbedding.Incidence Set Filter Function Manifold
open scoped Topology

variable {Site Color Name M : Type*} [Fintype Site] [TopologicalSpace M]

/-- The reading of one color in the joint system is a site amplitude with
site contribution equal to selector times the measurement of its receiver. -/
noncomputable def selectorColorReading (color : Site → Color) (receiver : Site → Name)
    (w : Site → M → ℝ) (Φ : M → Name → ℝ) (c : Color) : M → ℝ :=
  siteAmplitude color (fun s y => w s y * Φ y (receiver s)) c

/-- In a neighborhood of a funded site the complete same-color reading is the
one receiving scalar. The larger selector is one there and distinct same-color
selectors have disjoint closed supports. -/
theorem selectorColorReading_eventuallyEq (color : Site → Color) (receiver : Site → Name)
    (w : Site → M → ℝ) (Φ : M → Name → ℝ) (s : Site) (x : M)
    (hone : ∀ᶠ y in 𝓝 x, w s y = 1)
    (hdisj : ∀ t, t ≠ s → color t = color s → Disjoint (tsupport (w s)) (tsupport (w t))) :
    selectorColorReading color receiver w Φ (color s) =ᶠ[𝓝 x] (fun y => Φ y (receiver s)) := by
  classical
  filter_upwards [hone] with y hy
  have hs : y ∈ tsupport (w s) := subset_closure (mem_support.mpr (hy.trans_ne one_ne_zero))
  change (∑ t, if color t = color s then w t y * Φ y (receiver t) else 0) = Φ y (receiver s)
  rw [Finset.sum_eq_single s]
  · simp [hy]
  · intro t _ hts
    by_cases hc : color t = color s
    · have hzero : w t y = 0 := by
        by_contra hn
        exact disjoint_left.mp (hdisj t hts hc) hs (subset_closure (mem_support.mpr hn))
      simp [hc, hzero]
    · simp [hc]
  · simp

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [ChartedSpace H M] [Fintype Name]

/-- The differential read by the colored donor is literally the differential
of the named receiving component of the same coupled solution. -/
theorem actualSelectorPlateau_mfderiv (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) (w : Site → M → ℝ) (b : M → Name → ℝ) (ε : ℝ)
    (s : Site) (x : M) (hone : ∀ᶠ y in 𝓝 x, w s y = 1)
    (hdisj : ∀ t, t ≠ s → color t = color s → Disjoint (tsupport (w s)) (tsupport (w t))) :
    let L (y : M) := selectorCouplingMap color receiver profile (fun t => w t y)
    let Φ (y : M) := couplingInverse L (ε, y) (b y)
    mfderiv I 𝓘(ℝ, ℝ) (selectorColorReading color receiver w Φ (color s)) x =
      mfderiv I 𝓘(ℝ, ℝ) (fun y => Φ y (receiver s)) x := by
  let L (y : M) := selectorCouplingMap color receiver profile (fun t => w t y)
  let Φ (y : M) := couplingInverse L (ε, y) (b y)
  have heq := (selectorColorReading_eventuallyEq color receiver w Φ s x hone hdisj).mfderiv_eq
    (I := I) (I' := 𝓘(ℝ, ℝ))
  ext v
  exact congrArg (fun A : TangentSpace I x →L[ℝ] ℝ => A v) heq

/-- On any chart containing the tested point, all ordinary spatial derivatives
of the color reading agree with those of the receiving measurement there. -/
theorem actualSelectorPlateau_chartJets (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) (w : Site → M → ℝ) (b : M → Name → ℝ) (ε : ℝ)
    (s : Site) (x center : M) (hx : x ∈ (extChartAt I center).source)
    (hone : ∀ᶠ y in 𝓝 x, w s y = 1)
    (hdisj : ∀ t, t ≠ s → color t = color s → Disjoint (tsupport (w s)) (tsupport (w t))) :
    let e := extChartAt I center
    let L (y : M) := selectorCouplingMap color receiver profile (fun t => w t y)
    let Φ (y : M) := couplingInverse L (ε, y) (b y)
    ∀ k : ℕ, iteratedFDeriv ℝ k ((selectorColorReading color receiver w Φ (color s)) ∘ e.symm) (e x) =
      iteratedFDeriv ℝ k ((fun y => Φ y (receiver s)) ∘ e.symm) (e x) := by
  let e := extChartAt I center
  let L (y : M) := selectorCouplingMap color receiver profile (fun t => w t y)
  let Φ (y : M) := couplingInverse L (ε, y) (b y)
  have hg := selectorColorReading_eventuallyEq color receiver w Φ s x hone hdisj
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have ht' : Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) :=
      (continuousAt_extChartAt_symm' (I := I) hx).tendsto
    rwa [e.left_inv hx] at ht'
  exact fun k : ℕ => ((hg.comp_tendsto ht).iteratedFDeriv ℝ k).eq_of_nhds

#print axioms selectorColorReading_eventuallyEq
#print axioms actualSelectorPlateau_mfderiv
#print axioms actualSelectorPlateau_chartJets

end CriticalEmbedding.Coefficients.Continuation
