import CriticalEmbedding.Coefficients.Continuation.ManifoldFiniteStability
import CriticalEmbedding.Coefficients.Continuation.SmallCouplingInverse

/-! The measuring array acts on a fixed coefficient space. Its entry field lives
on a material manifold, and its tangent bundle may be arbitrary. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set Metric
open scoped ContDiff

variable {X H M E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pull the actual small-coupling inverse on the space of coefficient matrices
back along the material field. Both inverse identities, smoothness and the exact
measuring equation hold on the same open neighborhood of the compact slice. -/
theorem manifoldSmallCouplingOn {r : ℕ∞ω} (L : M → E →L[ℝ] E) (b : M → E)
    (U K : Set M) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hL : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) r L U) (hb : ContMDiffOn I 𝓘(ℝ, E) r b U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Ω : Set (ℝ × M), IsOpen Ω ∧ Icc (-δ) δ ×ˢ K ⊆ Ω ∧
      Ω ⊆ Prod.snd ⁻¹' U ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, E →L[ℝ] E) r (couplingInverse L) Ω ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, E) r (fun z => couplingInverse L z (b z.2)) Ω ∧
      ∀ z ∈ Ω, IsUnit (couplingOperator L z) ∧
        couplingOperator L z * couplingInverse L z = 1 ∧
        couplingInverse L z * couplingOperator L z = 1 ∧
        couplingOperator L z (couplingInverse L z (b z.2)) = b z.2 := by
  let A := E →L[ℝ] E
  have hcomp : IsCompact (L '' K) := hK.image_of_continuousOn (hL.continuousOn.mono hKU)
  obtain ⟨δ, hδ, V, hV, hslice, _, hunit, hinv⟩ := smallCouplingInverseOn (r := r)
    (id : A → A) univ (L '' K) isOpen_univ hcomp (subset_univ _) contDiff_id.contDiffOn
  let W : Set (ℝ × M) := Prod.snd ⁻¹' U
  let entry (z : ℝ × M) : ℝ × A := (z.1, L z.2)
  have hentry : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ × A) r entry W :=
    contMDiffOn_fst.prodMk_space (hL.comp contMDiffOn_snd (fun _ hz => hz))
  let Ω := W ∩ entry ⁻¹' V
  have hΩ : IsOpen Ω :=
    hentry.continuousOn.isOpen_inter_preimage (hU.preimage continuous_snd) hV
  have hactual : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, A) r (couplingInverse L) Ω :=
    hinv.contMDiffOn.comp (hentry.mono inter_subset_left) inter_subset_right
  refine ⟨δ, hδ, Ω, hΩ, ?_, inter_subset_left, hactual,
    hactual.clm_apply (hb.comp contMDiffOn_snd inter_subset_left), ?_⟩
  · intro z hz
    exact ⟨hKU hz.2, hslice ⟨hz.1, mem_image_of_mem L hz.2⟩⟩
  · intro z hz
    obtain ⟨hu, hleft, hright⟩ := hunit (entry z) hz.2
    exact ⟨hu, hleft, hright, congrArg (fun T : A => T (b z.2)) hleft⟩

/-- On a compact material manifold one positive neighborhood preserves the exact
measuring equation on all of `M` and all finite spatial jets of its solution on a
single finite chart cover, selected from the manifold itself. -/
theorem globalMeasuredFiniteJetAvailability [I.Boundaryless] [T2Space M] [CompactSpace M]
    (r : ℕ) [IsManifold I r M] (L : M → E →L[ℝ] E) (b : M → E)
    (hL : ContMDiff I 𝓘(ℝ, E →L[ℝ] E) r L) (hb : ContMDiff I 𝓘(ℝ, E) r b)
    (η : ℝ) (hη : 0 < η) :
    ∃ (t : Finset M) (K : t → Set M) (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
      (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
      (∀ ε ∈ closedBall (0 : ℝ) δ, ∀ x : M,
        couplingOperator L (ε, x) (couplingInverse L (ε, x) (b x)) = b x) ∧
      ∀ ε ∈ closedBall (0 : ℝ) δ, ∀ (c : t) j, j ≤ r → ∀ x ∈ K c,
        let e := extChartAt I (c : M)
        let jet := iteratedFDeriv ℝ j (fun y => couplingInverse L (ε, e.symm y) (b (e.symm y))) (e x)
        ‖jet‖ ≤ C ∧ ‖jet - iteratedFDeriv ℝ j (b ∘ e.symm) (e x)‖ < η := by
  obtain ⟨a, ha, Ω, hΩ, hslice, _, _, hsolution, hexact⟩ :=
    manifoldSmallCouplingOn L b univ univ isOpen_univ isCompact_univ (subset_refl _)
      hL.contMDiffOn hb.contMDiffOn
  have hbase (x : M) : (0, x) ∈ Ω :=
    hslice ⟨⟨neg_nonpos.mpr ha.le, ha.le⟩, mem_univ _⟩
  obtain ⟨t, K, δ, C, hδ, hC, hK, hchart, hcover, hdomain, hjets⟩ :=
    globalBufferedFiniteJetAvailability (I := I) (D := Unit) (V := fun _ => E) r
      (fun _ z => couplingInverse L z (b z.2)) (fun _ => Ω) (fun _ => hΩ)
      (fun _ => hsolution) 0 (fun _ => hbase) η hη
  refine ⟨t, K, δ, C, hδ, hC, hK, hchart, hcover, ?_, ?_⟩
  · intro ε hε x
    exact (hexact (ε, x) (hdomain ε hε () x)).2.2.2
  · intro ε hε c j hj x hx
    have hid (y : X) :
        couplingInverse L (0, (extChartAt I (c : M)).symm y) (b ((extChartAt I (c : M)).symm y)) =
          b ((extChartAt I (c : M)).symm y) := by
      simp [couplingInverse, couplingOperator]
    simpa only [hid, Function.comp_def] using hjets ε hε c () j hj x hx

#print axioms manifoldSmallCouplingOn
#print axioms globalMeasuredFiniteJetAvailability

end CriticalEmbedding.Coefficients.Continuation
