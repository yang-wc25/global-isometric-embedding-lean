import CriticalEmbedding.Coefficients.Continuation.SelectorJetElection

/-! One actual smooth measuring solution remains available at every finite
derivative order, manuscript lines 783–798 and 1465–1476. The positive coupling
interval and the finite material atlas are chosen before the derivative order;
only its finite bound depends on that order. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set Metric
open scoped ContDiff

/-- Smooth input selects one nonzero coupling interval and one buffered atlas.
All actual named scalar equations and compact strict tests hold throughout
that interval. The same functions, interval and atlas admit a bound for every
later finite order; no infinitely repeated shrinking is used. -/
theorem smoothSelectorAvailability {Site Name Color J W T X H M : Type*}
    [Fintype Site] [Fintype Name] [Finite J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace H]
    {I : ModelWithCorners ℝ X H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace T]
    (color : Site → Color) (receiver : Site → Name) (profile : Color → Name → ℝ)
    (w : Site → M → ℝ) (b : M → Name → ℝ)
    (hw : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w s))
    (hb : ContMDiff I 𝓘(ℝ, Name → ℝ) ∞ b)
    (evaluation : J → ℝ × W → T) (domain : J → Set (ℝ × W)) (window : J → Set T)
    (hdomain : ∀ j, IsOpen (domain j)) (heval : ∀ j, ContinuousOn (evaluation j) (domain j))
    (hwindow : ∀ j, IsOpen (window j))
    (hstrict : ∀ j u, (0, u) ∈ domain j ∧ evaluation j (0, u) ∈ window j) :
    let L (x : M) := selectorCouplingMap color receiver profile (fun s => w s x)
    let Φ (z : ℝ × M) := couplingInverse L z (b z.2)
    ∃ (t : Finset M) (K : t → Set M) (ε : ℝ), 0 < ε ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
      (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, Name → ℝ) ∞ Φ (Icc (-ε) ε ×ˢ univ) ∧
      (∀ τ ∈ Icc (-ε) ε, (∀ j u, (τ, u) ∈ domain j ∧ evaluation j (τ, u) ∈ window j) ∧
        ∀ x : M, ∀ i, Φ (τ, x) i - τ * ∑ s, w s x *
          (Φ (τ, x) (receiver s) * profile (color s) i) = b x i) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ τ ∈ Icc (-ε) ε, ∀ (c : t) i k, k ≤ r → ∀ x ∈ K c,
          ‖iteratedFDeriv ℝ k
            (fun y => Φ (τ, (extChartAt I (c : M)).symm y) i) (extChartAt I (c : M) x)‖ ≤ C := by
  let L (x : M) := selectorCouplingMap color receiver profile (fun s => w s x)
  let Φ (z : ℝ × M) := couplingInverse L z (b z.2)
  obtain ⟨a, ha, Ω, hΩ, hslice, hΦ, hsolve⟩ :=
    selectorMeasuringSystemOn color receiver profile w b univ univ isOpen_univ
      isCompact_univ (subset_refl _) (fun s => (hw s).contMDiffOn) hb.contMDiffOn
  obtain ⟨d, hd, hwin⟩ := finiteWindowNeighborhoodOn evaluation domain window
    hdomain heval hwindow 0 hstrict
  obtain ⟨t, K, hK, hchart, hcover⟩ := existsCoveringCompactChartBuffers (M := M) I
  let ε := min a d / 2
  have hε : 0 < ε := half_pos (lt_min ha hd)
  have hsmall : ε ≤ min a d := half_le_self (lt_min ha hd).le
  have hεa : ε ≤ a := hsmall.trans (min_le_left _ _)
  have hεd : ε ≤ d := hsmall.trans (min_le_right _ _)
  have hinterval {τ : ℝ} (hτ : τ ∈ Icc (-ε) ε) : τ ∈ Icc (-a) a :=
    ⟨(neg_le_neg hεa).trans hτ.1, hτ.2.trans hεa⟩
  have hball {τ : ℝ} (hτ : τ ∈ Icc (-ε) ε) : τ ∈ closedBall (0 : ℝ) d := by
    rw [Real.closedBall_zero_eq_Icc]
    exact ⟨(neg_le_neg hεd).trans hτ.1, hτ.2.trans hεd⟩
  refine ⟨t, K, ε, hε, hK, hchart, hcover,
    hΦ.mono (fun z hz => hslice ⟨hinterval hz.1, hz.2⟩), ?_, ?_⟩
  · intro τ hτ
    exact ⟨hwin τ (hball hτ), fun x => hsolve (τ, x) (hslice ⟨hinterval hτ, mem_univ _⟩)⟩
  · intro r
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤)
    have hscalars (i : Name) :
        ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) r (fun z => Φ z i) Ω :=
      (contMDiffOn_pi_module_iff.mp hΦ i).of_le hr
    obtain ⟨C, hC, hbound⟩ := compactManifoldParameterFiniteOrders (I := I) (D := t × Name) r
      (fun ci z => Φ z ci.2) (fun ci => (ci.1 : M)) (Icc (-ε) ε) (fun ci => K ci.1)
      isCompact_Icc (fun ci => hK ci.1) (fun ci => hchart ci.1)
      (fun _ => Ω) (fun _ => hΩ)
      (fun _ z hz => hslice ⟨hinterval hz.1, mem_univ _⟩) (fun ci => hscalars ci.2)
    exact ⟨C, hC, fun τ hτ c i k hk x hx => hbound (c, i) k hk τ hτ x hx⟩

#print axioms smoothSelectorAvailability

end CriticalEmbedding.Coefficients.Continuation
