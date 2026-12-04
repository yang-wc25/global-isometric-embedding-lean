import CriticalEmbedding.Coefficients.Continuation.AffineGlobalJetFamily
import CriticalEmbedding.Coefficients.Continuation.RectangularPivot

/-! Reading the derivatives of distinct independent scalar names in a material
basis gives every full rectangular array, simultaneously in the same parameters. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold CriticalEmbedding.Incidence
open scoped Topology ContDiff AtlasParameterInstances

variable {E N R S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype N] [Fintype R] [Fintype S]

/-- Rows evaluate on tangent basis vectors. Columns are a sublist with no
repeated scalar names. Only first derivatives are read. -/
noncomputable def independentFirstReadout (b : Module.Basis R ℝ E) (names : S ↪ N) :
    (N → ℝ × (E →L[ℝ] ℝ)) →L[ℝ] (R → S → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj (names j)))

theorem independentFirstReadout_surjective (b : Module.Basis R ℝ E) (names : S ↪ N) :
    Function.Surjective (independentFirstReadout b names) := by
  classical
  intro Y
  let cov (j : S) : E →L[ℝ] ℝ := (b.constr ℝ (fun i => Y i j)).toContinuousLinearMap
  let slots := Function.extend names cov (fun _ : N => (0 : E →L[ℝ] ℝ))
  refine ⟨fun k => ((0 : ℝ), slots k), ?_⟩
  funext i j
  change slots (names j) (b i) = Y i j
  have hh : slots (names j) = cov j := names.injective.extend_apply cov _ j
  rw [hh]
  exact b.constr_basis ℝ (fun i => Y i j) i

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

theorem surjective_fderiv_independentAffineFirsts (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (b : Module.Basis R ℝ E) (names : S ↪ N)
    (c x : M) (hx : x ∈ (extChartAt I c).source) (p : FiniteJetParameters A N) :
    Function.Surjective (fderiv ℝ (fun q : FiniteJetParameters A N =>
      independentFirstReadout b names (affineGlobalChartJets A f₀ (extChartAt I c).symm
        (q, extChartAt I c x))) p) := by
  let e := extChartAt I c
  let G := affineGlobalChartJets A f₀ e.symm
  let y := e x
  let L := independentFirstReadout b names
  have openTarget := isOpen_extChartAt_target (I := I) c
  have hG := contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target openTarget (contMDiffOn_extChartAt_symm c)
  have hd : DifferentiableAt ℝ G (p, y) := (hG.contDiffAt ((isOpen_univ.prod openTarget).mem_nhds
    (show (p, y) ∈ univ ×ˢ e.target from ⟨mem_univ _, e.map_source hx⟩))).differentiableAt (by simp)
  have hfix : HasFDerivAt (fun q : FiniteJetParameters A N => (q,y))
      (ContinuousLinearMap.inl ℝ (FiniteJetParameters A N) E) p := hasFDerivAt_prodMk_left p y
  have hs : DifferentiableAt ℝ (G ∘ fun q : FiniteJetParameters A N => (q,y)) p :=
    hd.comp p hfix.differentiableAt
  have hchain := (L.hasFDerivAt.comp p hs.hasFDerivAt).fderiv
  change Function.Surjective (fderiv ℝ ((fun u => L u) ∘ (G ∘ fun q => (q,y))) p)
  rw [hchain]
  exact (independentFirstReadout_surjective b names).comp (surjective_fderiv_affineGlobalChartJets A f₀ hf c x hx p)

#print axioms independentFirstReadout_surjective
#print axioms surjective_fderiv_independentAffineFirsts

end CriticalEmbedding.Coefficients.Continuation
