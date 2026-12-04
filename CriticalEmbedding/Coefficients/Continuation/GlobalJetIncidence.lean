import CriticalEmbedding.Coefficients.Continuation.GlobalJetAtlasChartRank
import CriticalEmbedding.Coefficients.Continuation.AncillaryIncidenceNull

/-! Null projection for the fixed finite chart-polynomial perturbation array
on a material chart inside a marked source that may carry auxiliary variables. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory Manifold CriticalEmbedding.Incidence
open scoped Topology ContDiff AtlasParameterInstances

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [Fintype N] [T2Space M] [IsManifold I ∞ M]

/-- Ordinary Euclidean parameters for the whole fixed array, including every
original chart and every named scalar slot. -/
noncomputable def globalAtlasCoordinates (A : FiniteJetAtlas I M) :
    (Fin (Module.finrank ℝ (FiniteJetParameters A N)) → ℝ) ≃L[ℝ] FiniteJetParameters A N := by
  letI : Module.Finite ℝ (FiniteJetParameters A N) := finiteJetParameters_finite A
  exact (Module.finBasis ℝ (FiniteJetParameters A N)).equivFun.toContinuousLinearEquiv.symm

/-- A genuine normal equation on a chart of a fixed stratum with sufficient
vertical codimension gives an outer-null exceptional set for the original
finite-dimensional perturbations. The material footpoint can ignore auxiliary
marked coordinates. No global Whitney map or free jet table is supplied. -/
theorem globalAtlasIncidenceProjectionNull {p d : ℕ} {X B F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (c : M)
    (O : Set X) (hO : IsOpen O) (base : X → E) (hb : ContDiffOn ℝ ∞ base O)
    (hchart : MapsTo base O (extChartAt I c).target) (anc : X → B) (ha : ContDiffOn ℝ ∞ anc O)
    (W : Set (B × (N → ℝ × (E →L[ℝ] ℝ)))) (hW : IsOpen W)
    (eqn : B × (N → ℝ × (E →L[ℝ] ℝ)) → F) (he : ContDiffOn ℝ ∞ eqn W)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z.2 ∈ O ∧
      (anc z.2, globalAtlasChartJets A (extChartAt I c).symm (coords z.1, base z.2)) ∈ W ∧
      eqn (anc z.2, globalAtlasChartJets A (extChartAt I c).symm (coords z.1, base z.2)) = 0)
    (T : (Fin p → ℝ) × X → Submodule ℝ (B × (N → ℝ × (E →L[ℝ] ℝ))))
    (htangent : ∀ z ∈ R, (fderiv ℝ eqn (anc z.2,
      globalAtlasChartJets A (extChartAt I c).symm (coords z.1, base z.2))).ker = T z)
    (hcodim : ∀ z ∈ R, d + Module.finrank ℝ
      ((T z).comap (LinearMap.inr ℝ B (N → ℝ × (E →L[ℝ] ℝ)))) ≤
      Module.finrank ℝ (N → ℝ × (E →L[ℝ] ℝ))) (hdim : Module.finrank ℝ X < d) :
    volume (Prod.fst '' R) = 0 := by
  let e := extChartAt I c
  let J := globalAtlasChartJets (N := N) A e.symm
  let ren (z : (Fin p → ℝ) × X) := (coords z.1, base z.2)
  let field := fun z => J (ren z)
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ e.target) := contDiffOn_globalAtlasChartJets A
    e.symm e.target (isOpen_extChartAt_target (I := I) c) (contMDiffOn_extChartAt_symm c)
  have hr : ContDiffOn ℝ ∞ ren (univ ×ˢ O) := (coords.contDiff.comp contDiff_fst).contDiffOn.prodMk
    (hb.comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  have hfield : ContDiffOn ℝ ∞ field (univ ×ˢ O) :=
    hJ.comp hr (fun _ hz => ⟨mem_univ _, hchart hz.2⟩)
  have hanc : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => anc z.2) (univ ×ˢ O) :=
    ha.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  apply ancillaryIncidenceProjectionNull (univ ×ˢ O) (isOpen_univ.prod hO) W hW
    (fun z => anc z.2) field eqn hanc hfield he R
    (fun z hz => ⟨⟨mem_univ _, (hrelevant z hz).1⟩, (hrelevant z hz).2⟩)
    T htangent hcodim ?_ hdim
  intro z hz target
  have ho := (hrelevant z hz).1
  have hx : base z.2 ∈ e.target := hchart ho
  have hs := surjective_fderiv_globalAtlasChartJets A c (e.symm (base z.2)) (e.map_target hx)
    (coords z.1)
  change Function.Surjective (fderiv ℝ (fun q => J (q, e (e.symm (base z.2)))) (coords z.1)) at hs
  rw [e.right_inv hx] at hs
  obtain ⟨w, hw⟩ := hs target
  let v := coords.symm w
  have hJd : DifferentiableAt ℝ J (ren z) := (hJ.contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds
      (show ren z ∈ univ ×ˢ e.target from ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
  have hfreeze := (hJd.hasFDerivAt.comp (coords z.1)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords z.1) (base z.2))).fderiv
  have hfst : HasFDerivAt (@Prod.fst (Fin p → ℝ) X)
      (ContinuousLinearMap.fst ℝ (Fin p → ℝ) X) z := hasFDerivAt_fst
  have hsnd : HasFDerivAt (@Prod.snd (Fin p → ℝ) X)
      (ContinuousLinearMap.snd ℝ (Fin p → ℝ) X) z := hasFDerivAt_snd
  have hren := (coords.toContinuousLinearMap.hasFDerivAt.comp z hfst).prodMk
    (((hb.contDiffAt (hO.mem_nhds ho)).differentiableAt (by simp)).hasFDerivAt.comp z hsnd)
  have hjoint := (hJd.hasFDerivAt.comp z hren).fderiv
  have hanc' := (((ha.contDiffAt (hO.mem_nhds ho)).differentiableAt (by simp)).hasFDerivAt.comp z hsnd).fderiv
  refine ⟨v, ?_, ?_⟩
  · calc
      _ = fderiv ℝ anc z.2 0 := DFunLike.congr_fun hanc' (v, 0)
      _ = 0 := map_zero _
  · calc
      fderiv ℝ field z (v, 0) = fderiv ℝ J (ren z) (coords v, fderiv ℝ base z.2 0) :=
        DFunLike.congr_fun hjoint (v, 0)
      _ = fderiv ℝ J (ren z) (w, 0) := by rw [map_zero, coords.apply_symm_apply]
      _ = target := (DFunLike.congr_fun hfreeze w).symm.trans hw

#print axioms globalAtlasCoordinates
#print axioms globalAtlasIncidenceProjectionNull

end CriticalEmbedding.Coefficients.Continuation
