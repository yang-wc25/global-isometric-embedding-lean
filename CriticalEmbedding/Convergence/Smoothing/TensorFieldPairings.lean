import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! Smooth full tensor representatives of the actual Gram and cross terms.
These remove separate regularity premises from the full tensor L03 transfer. -/

noncomputable section
open Manifold Bundle Set Function GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence.Smoothing

open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) tensorFieldPairingsSeminormedGroup
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- The two covariant slots contain the actual inverse-chart derivative. -/
theorem chartTensorField_inducedMetric_eqOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (P : M → E N) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P) :
    EqOn (chartTensorField e (inducedMetric (I := 𝓘(ℝ,E n)) P))
      (fun z => (nativeRealInner (E N)).bilinearComp (fderiv ℝ (P ∘ (e.symm : E n → M)) z)
        (fderiv ℝ (P ∘ (e.symm : E n → M)) z)) e.target := by
  intro z hz
  ext v w
  change chartBilinCoefficient e (inducedMetric (I := 𝓘(ℝ,E n)) P) v w z =
    inner ℝ (fderiv ℝ (P ∘ (e.symm : E n → M)) z v)
      (fderiv ℝ (P ∘ (e.symm : E n → M)) z w)
  rw [fderiv_chart_repr_apply P e he hz (hP.contMDiffAt.mdifferentiableAt (by simp)),
    fderiv_chart_repr_apply P e he hz (hP.contMDiffAt.mdifferentiableAt (by simp))]
  rfl

theorem chartTensorField_inducedMetric_contDiffOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (P : M → E N) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P) :
    ContDiffOn ℝ ∞ (chartTensorField e (inducedMetric (I := 𝓘(ℝ,E n)) P)) e.target := by
  have hp := (hP.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have hj := hp.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  exact (nativeGram_contDiffOn hj).congr (chartTensorField_inducedMetric_eqOn e he P hP)

/-- Both terms of the symmetric Gram cross are retained, using the same two
maps and the same inverse chart throughout. -/
theorem chartTensorField_metricCrossTerm_eqOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (P Q : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hQ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q) :
    EqOn (chartTensorField e (metricCrossTerm (I := 𝓘(ℝ,E n)) P Q))
      (fun z => (nativeRealInner (E N)).bilinearComp (fderiv ℝ (P ∘ (e.symm : E n → M)) z)
        (fderiv ℝ (Q ∘ (e.symm : E n → M)) z) +
        (nativeRealInner (E N)).bilinearComp (fderiv ℝ (Q ∘ (e.symm : E n → M)) z)
          (fderiv ℝ (P ∘ (e.symm : E n → M)) z)) e.target := by
  intro z hz
  ext v w
  change chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,E n)) P Q) v w z =
    inner ℝ (fderiv ℝ (P ∘ (e.symm : E n → M)) z v)
      (fderiv ℝ (Q ∘ (e.symm : E n → M)) z w) +
    inner ℝ (fderiv ℝ (Q ∘ (e.symm : E n → M)) z v)
      (fderiv ℝ (P ∘ (e.symm : E n → M)) z w)
  exact metricCrossTerm_chart_eqOn e he P Q hP hQ v w hz

theorem chartTensorField_metricCrossTerm_contDiffOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (P Q : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hQ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q) :
    ContDiffOn ℝ ∞ (chartTensorField e (metricCrossTerm (I := 𝓘(ℝ,E n)) P Q)) e.target := by
  have hp := (hP.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have hq := (hQ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have hj := hp.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have hk := hq.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  exact ((nativeGramPair_contDiffOn hj hk).add (nativeGramPair_contDiffOn hk hj)).congr
    (chartTensorField_metricCrossTerm_eqOn e he P Q hP hQ)

/-- The complete actual comparison residual inherits its regularity from the
smoothed input tensor and the very same comparison map and correction. -/
theorem chartTensorField_comparisonResidual_contDiffOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (h μ : ℝ) (D : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hD : ContDiffOn ℝ ∞ (chartTensorField e D.val) e.target)
    (P Q : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hQ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q) :
    ContDiffOn ℝ ∞
      (chartTensorField e (comparisonResidual (I := 𝓘(ℝ,E n)) h μ D P Q)) e.target := by
  simp only [comparisonResidual, chartTensorField_sub, chartTensorField_smul]
  exact ((hD.const_smul h).sub
    ((chartTensorField_metricCrossTerm_contDiffOn e he P Q hP hQ).const_smul μ⁻¹)).sub
      (chartTensorField_inducedMetric_contDiffOn e he Q hQ)

#print axioms nativeGramPair_contDiffOn
#print axioms chartTensorField_inducedMetric_eqOn
#print axioms chartTensorField_inducedMetric_contDiffOn
#print axioms chartTensorField_metricCrossTerm_eqOn
#print axioms chartTensorField_metricCrossTerm_contDiffOn
#print axioms chartTensorField_comparisonResidual_contDiffOn

end CriticalEmbedding.Convergence.Smoothing
