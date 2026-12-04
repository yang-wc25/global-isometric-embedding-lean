import CriticalEmbedding.Installation.NativeResidual
import CriticalEmbedding.Installation.UniformPolar
import GlobalEmbedding.Paper.NormalSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The actual normal polar on overlaps of native charts

The inverse chart contributes a surjective tangent map. The positive native
radius cancels in the first derivative. Consequently both normal projections
and their ambient polar operator are identical on overlaps, including when
the two charts use different centers and radii.
-/

noncomputable section

open Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff

namespace CriticalEmbedding.Installation

open PolarGap UniformPolar

section Linear

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Precomposing a first derivative by a surjective coordinate map preserves
its actual range and thus its normal subspace. -/
theorem firstJetNormal_comp_surjective (A : Y →L[ℝ] V) (C : X →L[ℝ] Y)
    (hC : Function.Surjective C) : firstJetNormal (A.comp C) = firstJetNormal A := by
  change (LinearMap.range (A.toLinearMap.comp C.toLinearMap))ᗮ = _
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hC)]

/-- The full old-to-new polar remainder is insensitive to a common
surjective reparametrization of its first derivative and increment. -/
theorem transportRemainder_comp_surjective [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A D : Y →L[ℝ] V) (C : X →L[ℝ] Y) (hC : Function.Surjective C) :
    transportRemainder (A.comp C, D.comp C) = transportRemainder (A, D) := by
  simp only [transportRemainder, ← ContinuousLinearMap.add_comp,
    firstJetNormal_comp_surjective _ C hC]

end Linear

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

private theorem chart_fderiv_eq_comp (F : M → E N) (e : OpenPartialHomeomorph M (E n))
    (z : E n) (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm z))
    (he : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z) :
    fderiv ℝ (F ∘ (e.symm : E n → M)) z =
      ((tangentSpaceCastModel 𝓘(ℝ, E N) (F (e.symm z))).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm z))).comp
          (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z) := by
  have h := mfderiv_comp z hF he
  rw [mfderiv_eq_fderiv] at h
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L => tangentSpaceCastModel 𝓘(ℝ, E N) (F (e.symm z))
    (L ((tangentSpaceCastModel 𝓘(ℝ, E n) z).symm v))) h

private theorem chart_inverse_deriv_surjective (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (z : E n) (hz : z ∈ e.target) :
    Function.Surjective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z) := by
  have hec : e.MDifferentiable 𝓘(ℝ, E n) 𝓘(ℝ, E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  exact (hec.symm.mfderiv_bijective hz).surjective

/-- The derivative of the unscaled inverse-chart representative has exactly
the intrinsic normal subspace. This holds for every maximal chart. -/
theorem chart_firstJetNormal_eq (F : M → E N) (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (z : E n) (hz : z ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm z)) :
    firstJetNormal (fderiv ℝ (F ∘ (e.symm : E n → M)) z) =
      normalSpace (I := 𝓘(ℝ, E n)) F (e.symm z) := by
  let A := (tangentSpaceCastModel 𝓘(ℝ, E N) (F (e.symm z))).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm z))
  let C := mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E n) (e.symm : E n → M) z
  have hinv := (contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp)
  have hchain := chart_fderiv_eq_comp F e z hF hinv
  rw [hchain]
  change (LinearMap.range (A.toLinearMap.comp C.toLinearMap))ᗮ = (LinearMap.range A.toLinearMap)ᗮ
  rw [LinearMap.range_comp_of_range_eq_top A.toLinearMap
    (LinearMap.range_eq_top.mpr (chart_inverse_deriv_surjective e he z hz))]

/-- The orthogonal complement of the derivative image in native coordinates
is the original manifold normal space. Only differentiability of the global
map at the physical evaluation point is needed. -/
theorem native_firstJetNormal_eq (F : M → E N)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {a : ℝ // 0 < a}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm (c + (s : ℝ) • y))) :
    firstJetNormal (fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y) =
      normalSpace (I := 𝓘(ℝ, E n)) F (e.symm (c + (s : ℝ) • y)) := by
  let z := c + (s : ℝ) • y
  have hez := (contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)
  have hdiff : DifferentiableAt ℝ (F ∘ (e.symm : E n → M)) z :=
    mdifferentiableAt_iff_differentiableAt.mp (hF.comp z hez)
  rw [fderiv_nativePosition _ c s y hdiff]
  exact chart_firstJetNormal_eq F e he z hy hF

/-- In the Euclidean source model the manifold normal space of the actual
centered native position is the very same normal space as that of the global map. -/
theorem native_normalSpace_eq (F : M → E N)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {a : ℝ // 0 < a}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm (c + (s : ℝ) • y))) :
    normalSpace (I := 𝓘(ℝ, E n)) (nativePosition (F ∘ (e.symm : E n → M)) c s) y =
      normalSpace (I := 𝓘(ℝ, E n)) F (e.symm (c + (s : ℝ) • y)) := by
  unfold normalSpace
  rw [mfderiv_eq_fderiv]
  exact native_firstJetNormal_eq F e he c s y hy hF

/-- Ambient extension of the old-to-new normal polar computed from the
two actual native derivatives. The new projection comes first. -/
def nativeChartPolar (F G : M → E N) (e : OpenPartialHomeomorph M (E n))
    (c : E n) (s : {a : ℝ // 0 < a}) (y : E n) : E N →L[ℝ] E N :=
  actualPolarOperator
    (firstJetNormal (fderiv ℝ (nativePosition (G ∘ (e.symm : E n → M)) c s) y)).starProjection
    (firstJetNormal (fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) c s) y)).starProjection

/-- The chart calculation equals the polar formed directly from the two
global normal spaces at the physical point. -/
theorem nativeChartPolar_eq_global (F G : M → E N)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {a : ℝ // 0 < a}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm (c + (s : ℝ) • y)))
    (hG : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) G (e.symm (c + (s : ℝ) • y))) :
    nativeChartPolar F G e c s y =
      actualPolarOperator
        (normalSpace (I := 𝓘(ℝ, E n)) G (e.symm (c + (s : ℝ) • y))).starProjection
        (normalSpace (I := 𝓘(ℝ, E n)) F (e.symm (c + (s : ℝ) • y))).starProjection := by
  exact congrArg₂ (fun K L : Submodule ℝ (E N) => actualPolarOperator K.starProjection L.starProjection)
    (native_firstJetNormal_eq G e he c s y hy hG) (native_firstJetNormal_eq F e he c s y hy hF)

/-- On an old global normal vector, the native formula evaluates to the
canonical isometry into the new global normal fiber whenever the two
orthogonal projections have gap less than one. -/
theorem nativeChartPolar_apply_normalEquiv (F G : M → E N)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : E n) (s : {a : ℝ // 0 < a}) (y : E n) (hy : c + (s : ℝ) • y ∈ e.target)
    (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm (c + (s : ℝ) • y)))
    (hG : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) G (e.symm (c + (s : ℝ) • y))) :
    let x := e.symm (c + (s : ℝ) • y)
    let K := normalSpace (I := 𝓘(ℝ, E n)) F x
    let L := normalSpace (I := 𝓘(ℝ, E n)) G x
    ∀ (hgap : ‖L.starProjection - K.starProjection‖ < 1) (v : K),
      nativeChartPolar F G e c s y (v : E N) = (actualNormalPolarEquiv L K hgap v : E N) := by
  dsimp only
  intro hgap v
  rw [nativeChartPolar_eq_global F G e he c s y hy hF hG, ← actualNormalPolarEquiv_operator _ _ hgap]
  simp [ContinuousLinearMap.comp_apply]

/-- The entire old-to-new ambient operator has the same value in two charts
at one physical point, with independent choices of centers and positive radii. -/
theorem nativeChartPolar_eq_on_overlap (F G : M → E N)
    (e d : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c b : E n) (s t : {a : ℝ // 0 < a}) (y w : E n)
    (hy : c + (s : ℝ) • y ∈ e.target) (hw : b + (t : ℝ) • w ∈ d.target)
    (hx : e.symm (c + (s : ℝ) • y) = d.symm (b + (t : ℝ) • w))
    (hF : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) F (e.symm (c + (s : ℝ) • y)))
    (hG : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) G (e.symm (c + (s : ℝ) • y))) :
    nativeChartPolar F G e c s y = nativeChartPolar F G d b t w := by
  rw [nativeChartPolar_eq_global F G e he c s y hy hF hG,
    nativeChartPolar_eq_global F G d hd b t w hw (hx ▸ hF) (hx ▸ hG), hx]

#print axioms firstJetNormal_comp_surjective
#print axioms transportRemainder_comp_surjective
#print axioms chart_firstJetNormal_eq
#print axioms native_firstJetNormal_eq
#print axioms native_normalSpace_eq
#print axioms nativeChartPolar_eq_global
#print axioms nativeChartPolar_apply_normalEquiv
#print axioms nativeChartPolar_eq_on_overlap

end CriticalEmbedding.Installation
