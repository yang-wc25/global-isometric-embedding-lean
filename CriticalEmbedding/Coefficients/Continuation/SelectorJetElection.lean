import CriticalEmbedding.Coefficients.Continuation.SelectorCoupling

/-! A common positive coupling for the named scalar measuring equations, their
prescribed finite spatial derivatives and the compact strict mark tests. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set Metric
open scoped ContDiff

/-- Every named scalar is taken from the same actual vector solution. A single
strictly positive coupling preserves the finite windows, solves the equations
at every material point and keeps all requested jets uniformly close to the
uncoupled scalars in one finite atlas. -/
theorem existsPositiveSelectorCouplingWithGlobalJets {Site Name Color J W T X H M : Type*}
    [Fintype Site] [Fintype Name] [Finite J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace H]
    {I : ModelWithCorners ℝ X H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [CompactSpace M] [TopologicalSpace W] [CompactSpace W] [TopologicalSpace T]
    (r : ℕ) [IsManifold I r M] (color : Site → Color) (receiver : Site → Name)
    (profile : Color → Name → ℝ) (w : Site → M → ℝ) (b : M → Name → ℝ)
    (hw : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) r (w s)) (hb : ContMDiff I 𝓘(ℝ, Name → ℝ) r b)
    (evaluation : J → ℝ × W → T) (domain : J → Set (ℝ × W)) (window : J → Set T)
    (hdomain : ∀ j, IsOpen (domain j)) (heval : ∀ j, ContinuousOn (evaluation j) (domain j))
    (hwindow : ∀ j, IsOpen (window j))
    (hstrict : ∀ j u, (0, u) ∈ domain j ∧ evaluation j (0, u) ∈ window j)
    (η : ℝ) (hη : 0 < η) :
    let L (x : M) := selectorCouplingMap color receiver profile (fun s => w s x)
    let Φ (z : ℝ × M) := couplingInverse L z (b z.2)
    ∃ (t : Finset M) (K : t → Set M) (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
      (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
      (∀ j u, (ε, u) ∈ domain j ∧ evaluation j (ε, u) ∈ window j) ∧
      (∀ x : M, ∀ i, Φ (ε, x) i - ε * ∑ s, w s x * (Φ (ε, x) (receiver s) * profile (color s) i)
        = b x i) ∧
      ∀ (c : t) i k, k ≤ r → ∀ x ∈ K c,
        let e := extChartAt I (c : M)
        let jet := iteratedFDeriv ℝ k (fun y => Φ (ε, e.symm y) i) (e x)
        ‖jet‖ ≤ C ∧ ‖jet - iteratedFDeriv ℝ k (fun y => b (e.symm y) i) (e x)‖ < η := by
  let L (x : M) := selectorCouplingMap color receiver profile (fun s => w s x)
  let Φ (z : ℝ × M) := couplingInverse L z (b z.2)
  obtain ⟨a, ha, Ω, hΩ, hslice, hΦ, hsolve⟩ := selectorMeasuringSystemOn color receiver profile w b
    univ univ isOpen_univ isCompact_univ (subset_refl _) (fun s => (hw s).contMDiffOn) hb.contMDiffOn
  have hbase (x : M) : (0, x) ∈ Ω := hslice ⟨⟨neg_nonpos.mpr ha.le, ha.le⟩, mem_univ _⟩
  have hscalars (i : Name) : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) r (fun z => Φ z i) Ω :=
    contMDiffOn_pi_module_iff.mp hΦ i
  obtain ⟨t, K, δ, C, hδ, hC, hK, hchart, hcover, _, hjets⟩ :=
    globalBufferedFiniteJetAvailability (I := I) (D := Name) (V := fun _ => ℝ) r
      (fun i z => Φ z i) (fun _ => Ω) (fun _ => hΩ) hscalars 0 (fun _ => hbase) η hη
  obtain ⟨d, hd, hwin⟩ := finiteWindowNeighborhoodOn evaluation domain window hdomain heval
    hwindow 0 hstrict
  let ε := min a (min δ d) / 2
  have hε : 0 < ε := half_pos (lt_min ha (lt_min hδ hd))
  have hεsmall : ε ≤ min a (min δ d) := by
    exact half_le_self (le_of_lt (lt_min ha (lt_min hδ hd)))
  have hεa : ε ∈ Icc (-a) a := ⟨(neg_nonpos.mpr ha.le).trans hε.le, hεsmall.trans (min_le_left _ _)⟩
  have hεball {v : ℝ} (hv : min δ d ≤ v) : ε ∈ closedBall (0 : ℝ) v := by
    rw [Real.closedBall_zero_eq_Icc]
    have hvε : ε ≤ v := (hεsmall.trans (min_le_right _ _)).trans hv
    exact ⟨(neg_nonpos.mpr (hε.le.trans hvε)).trans hε.le, hvε⟩
  refine ⟨t, K, ε, C, hε, hC, hK, hchart, hcover, hwin ε (hεball (min_le_right _ _)),
    fun x => hsolve (ε, x) (hslice ⟨hεa, mem_univ _⟩), ?_⟩
  intro c i k hk x hx
  have h := hjets ε (hεball (min_le_left _ _)) c i k hk x hx
  have hzero (y : X) :
      Φ (0, (extChartAt I (c : M)).symm y) i = b ((extChartAt I (c : M)).symm y) i := by
    simp [Φ, couplingInverse, couplingOperator]
  simpa only [hzero] using h

#print axioms existsPositiveSelectorCouplingWithGlobalJets

end CriticalEmbedding.Coefficients.Continuation
