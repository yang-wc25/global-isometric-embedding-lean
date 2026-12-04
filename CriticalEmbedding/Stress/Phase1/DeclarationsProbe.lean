import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Phase 1 declaration lookup. This file adds no declaration to the public interface. -/

#check LinearMap.ker
#check LinearMap.domRestrict
#check LinearMap.domRestrict_apply
#check LinearMap.smulRight
#check LinearMap.smulRight_apply
#check LinearMap.range_eq_top
#check LinearMap.finrank_range_add_finrank_ker
#check LinearMap.toContinuousLinearMap
#check EuclideanSpace.single
#check EuclideanSpace.basisFun
#check Real.Angle.sin
#check Real.Angle.cos
#check contMDiffAt_hom_bundle
#check ContMDiff.clm_bundle_apply
