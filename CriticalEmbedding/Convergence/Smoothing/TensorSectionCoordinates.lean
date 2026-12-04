import CriticalEmbedding.Convergence.Smoothing.RealGramSmooth
import CriticalEmbedding.Convergence.ErrorTransferJets
import CriticalEmbedding.Convergence.Smoothing.ChartTensorFrames
import CriticalEmbedding.Convergence.Smoothing.TensorJetEvaluation
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The same correction tensor in continuous native coordinates

The Correction carrier is a bilinear form on each actual tangent fiber. In
finite dimensions it has a canonical continuous version in that fiber's
existing topology. Pulling both slots through the genuine inverse chart
therefore gives the same scalar coefficients and a normed model tensor.
The independently given metric and actual Gram remain the residual inputs.
-/

noncomputable section
open Manifold Bundle Set Function GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence.Smoothing

open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

-- This is the existing operator norm instance, exposed without unfolding
-- ChartForm through the large manifold instance search graph.
local instance (priority := 2100) chartTensorFieldSeminormedGroup
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Finite dimensionality supplies continuity in the original fiber topology;
no norm or global trivialization of the tangent bundle is selected. -/
def continuousTensorSection (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (x : M) : TangentForm (E n) x := (T x).toContinuousBilinearMap

/-- The original linear tensor pulled back through both actual inverse-chart
differentials, now as a continuous bilinear map of the native model. -/
def chartTensorField (e : OpenPartialHomeomorph M (E n))
    (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) (z : E n) : ChartForm (E n) :=
  ((T (e.symm z)).compl₁₂ (inverseChartTangent e z).toLinearMap
    (inverseChartTangent e z).toLinearMap).toContinuousBilinearMap

@[simp] theorem chartTensorField_apply (e : OpenPartialHomeomorph M (E n))
    (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) (z v w : E n) :
    chartTensorField e T z v w = chartBilinCoefficient e T v w z := rfl

/-- This continuous coordinate representation is exactly the one used by
the genuine Hom-bundle chart smoothing. -/
theorem chartTensorField_eq_maximalCoordinates (e : OpenPartialHomeomorph M (E n))
    (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) :
    chartTensorField e T = maximalTensorCoordinates e (continuousTensorSection T) := by
  funext z
  ext v w
  rfl

theorem chartTensorField_add (e : OpenPartialHomeomorph M (E n))
    (T S : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) :
    chartTensorField e (T + S) = chartTensorField e T + chartTensorField e S := by
  funext z
  ext v w
  rfl

theorem chartTensorField_sub (e : OpenPartialHomeomorph M (E n))
    (T S : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) :
    chartTensorField e (T - S) = chartTensorField e T - chartTensorField e S := by
  funext z
  ext v w
  rfl

theorem chartTensorField_smul (e : OpenPartialHomeomorph M (E n)) (c : ℝ)
    (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) :
    chartTensorField e (c • T) = c • chartTensorField e T := by
  funext z
  ext v w
  rfl

variable [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Genuine smoothness of the tensor section gives all its native coordinate
jets; scalar component regularity need not be assumed separately. -/
theorem chartTensorField_contDiffOn (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (hT : ContMDiff 𝓘(ℝ,E n) (𝓘(ℝ,E n).prod 𝓘(ℝ,ChartForm (E n))) ∞
      (fun x => TotalSpace.mk' (ChartForm (E n)) x (continuousTensorSection T x))) :
    ContDiffOn ℝ ∞ (chartTensorField e T) e.target := by
  rw [chartTensorField_eq_maximalCoordinates]
  exact maximalTensorCoordinates_contDiffOn he hT

/-- The full coordinate residual is the given metric minus the Gram of the
same actual chart representative. -/
theorem chartTensorField_originalResidual_eqOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F) :
    EqOn (chartTensorField e (originalResidual g F))
      (fun z => maximalTensorCoordinates e g.inner z -
        (nativeRealInner (E (criticalDim n))).bilinearComp (fderiv ℝ (F ∘ (e.symm : E n → M)) z)
          (fderiv ℝ (F ∘ (e.symm : E n → M)) z)) e.target := by
  intro z hz
  ext v w
  change chartTensorField e (originalResidual g F) z v w =
    maximalTensorCoordinates e g.inner z v w -
      inner ℝ (fderiv ℝ (F ∘ (e.symm : E n → M)) z v)
        (fderiv ℝ (F ∘ (e.symm : E n → M)) z w)
  rw [fderiv_chart_repr_apply F e he hz (hF.contMDiffAt.mdifferentiableAt (by simp)),
    fderiv_chart_repr_apply F e he hz (hF.contMDiffAt.mdifferentiableAt (by simp))]
  rfl

/-- Original-g residual smoothness is derived from the true input metric and
actual map, before any uniform compact reference price is selected. -/
theorem chartTensorField_originalResidual_contDiffOn
    (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _))
    (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F) :
    ContDiffOn ℝ ∞ (chartTensorField e (originalResidual g F)) e.target := by
  have hg := maximalTensorCoordinates_contDiffOn he g.contMDiff
  have hf := (hF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have hd := hf.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  exact (hg.sub (nativeGram_contDiffOn hd)).congr
    (chartTensorField_originalResidual_eqOn e he g F hF)

#print axioms chartTensorField_eq_maximalCoordinates
#print axioms chartTensorField_contDiffOn
#print axioms nativeGram_contDiffOn
#print axioms chartTensorField_originalResidual_eqOn
#print axioms chartTensorField_originalResidual_contDiffOn

end CriticalEmbedding.Convergence.Smoothing
