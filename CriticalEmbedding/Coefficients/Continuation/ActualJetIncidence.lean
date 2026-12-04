import CriticalEmbedding.Coefficients.Continuation.AffineGlobalJetFamily
import CriticalEmbedding.Coefficients.Continuation.GlobalJetIncidence
import CriticalEmbedding.Coefficients.Continuation.CommonElection

/-! Pull back actual normal equations by a fixed-mark parameter submersion.
The mark can contain auxiliary variables. A countable list of normal charts can
use different marked sources and normal target spaces for the same raw array. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory Manifold CriticalEmbedding.Incidence
open scoped Topology ContDiff AtlasParameterInstances

/-- Local data to be proved for an actual normal chart of the bad incidence.
The parameter family is part of the type so that each tangent certificate
is evaluated on the particular perturbation used in its conclusion. -/
structure NormalJetChart (p : ℕ) (X B J F : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (jet : (Fin p → ℝ) × X → J) where
  host : Set X
  hostOpen : IsOpen host
  ancillary : X → B
  ancillarySmooth : ContDiffOn ℝ ∞ ancillary host
  window : Set (B × J)
  windowOpen : IsOpen window
  equation : B × J → F
  equationSmooth : ContDiffOn ℝ ∞ equation window
  incidence : Set ((Fin p → ℝ) × X)
  relevant : ∀ z ∈ incidence, z.2 ∈ host ∧ (ancillary z.2, jet z) ∈ window ∧
    equation (ancillary z.2, jet z) = 0
  tangent : (Fin p → ℝ) × X → Submodule ℝ (B × J)
  tangent_eq : ∀ z ∈ incidence, (fderiv ℝ equation (ancillary z.2, jet z)).ker = tangent z
  codim : ℕ
  verticalCodim : ∀ z ∈ incidence, codim +
    Module.finrank ℝ ((tangent z).comap (LinearMap.inr ℝ B J)) ≤ Module.finrank ℝ J
  hostDim : Module.finrank ℝ X < codim

/-- Fixed-mark surjectivity supplies the required variations fixing every
ancillary coefficient that depends only on the mark. -/
theorem fixedMarkJetIncidenceProjectionNull {p : ℕ} {X B J F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup J] [NormedSpace ℝ J]
    [FiniteDimensional ℝ J] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {jet : (Fin p → ℝ) × X → J} (C : NormalJetChart p X B J F jet)
    (hj : ContDiffOn ℝ ∞ jet (univ ×ˢ C.host))
    (hsur : ∀ z ∈ C.incidence, Function.Surjective (fderiv ℝ (fun q => jet (q, z.2)) z.1)) :
    volume (Prod.fst '' C.incidence) = 0 := by
  have ha : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => C.ancillary z.2) (univ ×ˢ C.host) :=
    C.ancillarySmooth.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  apply ancillaryIncidenceProjectionNull (univ ×ˢ C.host) (isOpen_univ.prod C.hostOpen)
    C.window C.windowOpen (fun z => C.ancillary z.2) jet C.equation ha hj C.equationSmooth C.incidence
    (fun z hz => ⟨⟨mem_univ _, (C.relevant z hz).1⟩, (C.relevant z hz).2⟩)
    C.tangent C.tangent_eq C.verticalCodim ?_ C.hostDim
  intro z hz u
  obtain ⟨v, hv⟩ := hsur z hz u
  have hx := (C.relevant z hz).1
  have hjd := (hj.contDiffAt ((isOpen_univ.prod C.hostOpen).mem_nhds
    (show z ∈ univ ×ˢ C.host from ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
  have freeze := (hjd.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have hsnd : HasFDerivAt (@Prod.snd (Fin p → ℝ) X)
      (ContinuousLinearMap.snd ℝ (Fin p → ℝ) X) z := hasFDerivAt_snd
  have ha' := (((C.ancillarySmooth.contDiffAt (C.hostOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.comp z hsnd).fderiv
  refine ⟨v, ?_, (DFunLike.congr_fun freeze v).symm.trans hv⟩
  calc
    _ = fderiv ℝ C.ancillary z.2 0 := DFunLike.congr_fun ha' (v, 0)
    _ = 0 := map_zero _

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [Fintype N] [T2Space M] [IsManifold I ∞ M]

noncomputable def markedAffineAtlasJets {p : ℕ} {X : Type*} (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (c : M)
    (foot : X → E) (z : (Fin p → ℝ) × X) : N → ℝ × (E →L[ℝ] ℝ) :=
  affineGlobalChartJets A f₀ (extChartAt I c).symm (coords z.1, foot z.2)

/-- The same affine perturbations work on each supplied outer marked host.
Only its material footpoint is used to take spatial derivatives. -/
theorem affineAtlasIncidenceProjectionNull {p : ℕ} {X B F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : M) (foot : X → E)
    (C : NormalJetChart p X B (N → ℝ × (E →L[ℝ] ℝ)) F (markedAffineAtlasJets A coords f₀ c foot))
    (hfoot : ContDiffOn ℝ ∞ foot C.host) (hchart : MapsTo foot C.host (extChartAt I c).target) :
    volume (Prod.fst '' C.incidence) = 0 := by
  let e := extChartAt I c
  let J := affineGlobalChartJets A f₀ e.symm
  have he := isOpen_extChartAt_target (I := I) c
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ e.target) :=
    contDiffOn_affineGlobalChartJets A f₀ hf e.symm e.target he (contMDiffOn_extChartAt_symm c)
  let ren (z : (Fin p → ℝ) × X) := (coords z.1, foot z.2)
  have hr : ContDiffOn ℝ ∞ ren (univ ×ˢ C.host) := (coords.contDiff.comp contDiff_fst).contDiffOn.prodMk
    (hfoot.comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  apply fixedMarkJetIncidenceProjectionNull C (hJ.comp hr (fun _ hz => ⟨mem_univ _, hchart hz.2⟩))
  intro z hz
  have hx := hchart (C.relevant z hz).1
  have hs := surjective_fderiv_affineGlobalChartJets A f₀ hf c (e.symm (foot z.2))
    (e.map_target hx) (coords z.1)
  change Function.Surjective (fderiv ℝ (fun q => J (q, e (e.symm (foot z.2)))) (coords z.1)) at hs
  rw [e.right_inv hx] at hs
  have hdiff : DifferentiableAt ℝ J (coords z.1, foot z.2) := (hJ.contDiffAt
    ((isOpen_univ.prod he).mem_nhds (show (coords z.1, foot z.2) ∈ univ ×ˢ e.target from
      ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
  let slice (q : FiniteJetParameters A N) := J (q, foot z.2)
  have hslice : DifferentiableAt ℝ slice (coords z.1) := by
    change DifferentiableAt ℝ (J ∘ fun q : FiniteJetParameters A N => (q, foot z.2)) (coords z.1)
    have hpair : HasFDerivAt (fun q : FiniteJetParameters A N => (q, foot z.2))
        (ContinuousLinearMap.inl ℝ (FiniteJetParameters A N) E) (coords z.1) :=
      hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords z.1) (foot z.2)
    exact hdiff.comp (coords z.1) hpair.differentiableAt
  have hchain := (hslice.hasFDerivAt.comp z.1 coords.toContinuousLinearMap.hasFDerivAt).fderiv
  change Function.Surjective (fderiv ℝ (slice ∘ fun q => coords q) z.1)
  rw [hchain]
  exact hs.comp coords.surjective

#print axioms fixedMarkJetIncidenceProjectionNull
#print axioms affineAtlasIncidenceProjectionNull

end CriticalEmbedding.Coefficients.Continuation
