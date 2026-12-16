import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The radial coordinate of a native sample

The source splits into the original sheet and one real coordinate.
The radial interval has unit mass, so the product law preserves the
mass of each original sheet on the augmented support.
-/

noncomputable section

open Set MeasureTheory CriticalEmbedding.SignedPencils.P04

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- Reserve the first ordinary free coordinate for an independent radial
draw. The rectangular pivot coordinates stay in the original sheet. -/
def nativeRadialSourceSplit (k : ℕ) :
    NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p.1,fun i => p.2 i.succ),p.2 0)
      invFun := fun p => (p.1.1,Fin.cons p.2 p.1.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨w,t⟩,s⟩
        rfl }

def nativeRadialInterval : Set ℝ := Icc (-(1/2:ℝ)) (1/2:ℝ)

theorem nativeRadialInterval_mass : (volume : Measure ℝ) nativeRadialInterval = 1 := by
  norm_num [nativeRadialInterval,Real.volume_Icc]

def nativeRadialBody {k : ℕ} (K : Set (NativeMarkSource 96 k)) : Set (NativeMarkSource 96 (k+1)) :=
  nativeRadialSourceSplit k ⁻¹' (K ×ˢ nativeRadialInterval)

def nativeRadialLaw {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) : Measure (NativeMarkSource 96 (k+1)) :=
  (μ.prod (volume : Measure ℝ)).map (nativeRadialSourceSplit k).symm

theorem nativeRadialLaw_haar {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure] :
    (nativeRadialLaw μ).IsAddHaarMeasure :=
  (nativeRadialSourceSplit k).symm.isAddHaarMeasure_map (μ.prod (volume : Measure ℝ))

theorem nativeRadialBody_compact {k : ℕ} {K : Set (NativeMarkSource 96 k)} (hK : IsCompact K) :
    IsCompact (nativeRadialBody K) := by
  exact (nativeRadialSourceSplit k).toHomeomorph.isCompact_preimage.mpr (hK.prod isCompact_Icc)

/-- Laws and supports for the first radial election. Only successor
arities occur in the new room. The old zero index is retained so that
the family of laws is total. -/
def nativeRadialLaws {H : Type*} (μ : H→∀k,Measure (NativeMarkSource 96 k))
    (h : H) : (k : ℕ) → Measure (NativeMarkSource 96 k)
  | 0 => μ h 0
  | k+1 => nativeRadialLaw (μ h k)

def nativeRadialBodies {H : Type*} (body : H→∀k,Set (NativeMarkSource 96 k))
    (h : H) : (k : ℕ) → Set (NativeMarkSource 96 k)
  | 0 => body h 0
  | k+1 => nativeRadialBody (body h k)

#print axioms nativeRadialInterval_mass
#print axioms nativeRadialLaw_haar
#print axioms nativeRadialBody_compact

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
