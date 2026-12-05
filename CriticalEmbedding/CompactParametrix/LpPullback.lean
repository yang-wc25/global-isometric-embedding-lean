module

public import Mathlib.MeasureTheory.Function.Holder

/-! Measure-preserving pullback of the Hölder product induced by a continuous bilinear map. -/

public section

open MeasureTheory
open scoped ENNReal

namespace CriticalEmbedding.CompactParametrix

/-- Pulling back a Hölder product pulls back both of its inputs. -/
theorem compMeasurePreserving_holder
    {α β 𝕜 E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    {μ : Measure α} {ν : Measure β} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (φ : α → β) (hφ : MeasurePreserving φ μ ν)
    (B : E →L[𝕜] F →L[𝕜] G) (u : Lp E p ν) (v : Lp F q ν) :
    Lp.compMeasurePreserving φ hφ (B.holder r u v) =
      B.holder r (Lp.compMeasurePreserving φ hφ u) (Lp.compMeasurePreserving φ hφ v) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (B.holder r u v) hφ).trans ?_
  refine (hφ.quasiMeasurePreserving.ae_eq_comp (B.coeFn_holder (r := r) u v)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (B.coeFn_holder (r := r)
    (Lp.compMeasurePreserving φ hφ u) (Lp.compMeasurePreserving φ hφ v)).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving u hφ, Lp.coeFn_compMeasurePreserving v hφ]
    with a hu hv
  exact congrArg₂ (fun x y ↦ B x y) hu.symm hv.symm

end CriticalEmbedding.CompactParametrix
