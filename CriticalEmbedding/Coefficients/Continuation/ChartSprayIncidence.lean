import CriticalEmbedding.Coefficients.Continuation.AncillaryIncidenceNull
import CriticalEmbedding.Coefficients.Continuation.ChartScalarJet

/-! Actual Whitney perturbations in real parameter coordinates, with ancillary
data depending on the mark. This instantiates the null-incidence statement
at manuscript lines 1200–1230 for a supplied normal-coordinate stratum. -/

namespace CriticalEmbedding.Coefficients.Continuation

open MeasureTheory Set
open scoped ContDiff

/-- A supplied normal-coordinate incidence on the genuine named scalar jets
has null parameter projection when the fixed-ancillary fiber codimension
exceeds the dimension of the marked host chart. The material point may vary
through a smooth map from the host, which may also carry pulse or angle coordinates. The smoothness and parameter
lifts of the jet are proved for the very perturbations used in the conclusion. -/
theorem chartSprayIncidenceProjectionNull {p c : ℕ} {N X H V A F : Type*}
    [Fintype N] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (coords : (Fin p → ℝ) ≃L[ℝ] (N → ℝ × (V →L[ℝ] ℝ)))
    (U : Set X) (hU : IsOpen U) (b : X → V) (hb : ContDiffOn ℝ ∞ b U)
    (O : Set H) (hO : IsOpen O) (base : H → X) (hbase : ContDiffOn ℝ ∞ base O)
    (hbaseU : MapsTo base O U) (anc : H → A) (ha : ContDiffOn ℝ ∞ anc O)
    (W : Set (A × (N → ℝ × (X →L[ℝ] ℝ)))) (hW : IsOpen W)
    (eqn : A × (N → ℝ × (X →L[ℝ] ℝ)) → F) (he : ContDiffOn ℝ ∞ eqn W)
    (R : Set ((Fin p → ℝ) × H))
    (hrelevant : ∀ z ∈ R, z.2 ∈ O ∧
      (anc z.2, chartNamedScalarJets b (coords z.1, base z.2)) ∈ W ∧
      eqn (anc z.2, chartNamedScalarJets b (coords z.1, base z.2)) = 0)
    (hinj : ∀ z ∈ R, Function.Injective (fderiv ℝ b (base z.2)))
    (T : (Fin p → ℝ) × H → Submodule ℝ (A × (N → ℝ × (X →L[ℝ] ℝ))))
    (htangent : ∀ z ∈ R,
      (fderiv ℝ eqn (anc z.2, chartNamedScalarJets b (coords z.1, base z.2))).ker = T z)
    (hcodim : ∀ z ∈ R, c + Module.finrank ℝ
      ((T z).comap (LinearMap.inr ℝ A (N → ℝ × (X →L[ℝ] ℝ)))) ≤
      Module.finrank ℝ (N → ℝ × (X →L[ℝ] ℝ))) (hdim : Module.finrank ℝ H < c) :
    volume (Prod.fst '' R) = 0 := by
  let ren : ((Fin p → ℝ) × H) → (N → ℝ × (V →L[ℝ] ℝ)) × X :=
    fun z => (coords z.1, base z.2)
  let J := chartNamedScalarJets (N := N) b
  let field := fun z => J (ren z)
  have hr : ContDiffOn ℝ ∞ ren (univ ×ˢ O) :=
    (coords.contDiff.comp contDiff_fst).contDiffOn.prodMk
      (hbase.comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U) := contDiffOn_chartNamedScalarJets b U hU hb
  have hfield : ContDiffOn ℝ ∞ field (univ ×ˢ O) :=
    hJ.comp hr (fun _ hz => ⟨mem_univ _, hbaseU hz.2⟩)
  have hanc : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × H => anc z.2) (univ ×ˢ O) :=
    ha.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  apply ancillaryIncidenceProjectionNull (univ ×ˢ O) (isOpen_univ.prod hO) W hW
    (fun z => anc z.2) field eqn hanc hfield he R
    (fun z hz => ⟨⟨mem_univ _, (hrelevant z hz).1⟩, (hrelevant z hz).2⟩)
    T htangent hcodim ?_ hdim
  intro z hz target
  have hmark := (hrelevant z hz).1
  have hx := hbaseU hmark
  have had := (ha.contDiffAt (hO.mem_nhds hmark)).differentiableAt (by simp)
  have hbd := (hb.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hbased := (hbase.contDiffAt (hO.mem_nhds hmark)).differentiableAt (by simp)
  obtain ⟨w, hw⟩ := surjective_fderiv_chartNamedScalarJets_fixed b (base z.2) hbd
    (hinj z hz) (coords z.1) target
  let v := coords.symm w
  have hJd : DifferentiableAt ℝ J (ren z) := (hJ.contDiffAt ((isOpen_univ.prod hU).mem_nhds
    (show ren z ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩))).differentiableAt (by simp)
  have hfreeze := (hJd.hasFDerivAt.comp (coords z.1)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords z.1) (base z.2))).fderiv
  have hfst : HasFDerivAt (@Prod.fst (Fin p → ℝ) H)
      (ContinuousLinearMap.fst ℝ (Fin p → ℝ) H) z := hasFDerivAt_fst
  have hsnd : HasFDerivAt (@Prod.snd (Fin p → ℝ) H)
      (ContinuousLinearMap.snd ℝ (Fin p → ℝ) H) z := hasFDerivAt_snd
  have hren := (coords.toContinuousLinearMap.hasFDerivAt.comp z hfst).prodMk
    (hbased.hasFDerivAt.comp z hsnd)
  have hchain := (hJd.hasFDerivAt.comp z hren).fderiv
  have hanc' := (had.hasFDerivAt.comp z hsnd).fderiv
  refine ⟨v, ?_, ?_⟩
  · calc
      _ = fderiv ℝ anc z.2 0 := DFunLike.congr_fun hanc' (v, 0)
      _ = 0 := map_zero _
  · calc
      fderiv ℝ field z (v, 0) = fderiv ℝ J (ren z) (coords v, fderiv ℝ base z.2 0) :=
        DFunLike.congr_fun hchain (v, 0)
      _ = fderiv ℝ J (ren z) (w, 0) := by rw [map_zero, coords.apply_symm_apply]
      _ = target := (DFunLike.congr_fun hfreeze w).symm.trans hw

#print axioms chartSprayIncidenceProjectionNull

end CriticalEmbedding.Coefficients.Continuation
