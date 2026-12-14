import CriticalEmbedding.Feedback.HistoryRadialCells
import CriticalEmbedding.Feedback.HistoryRadialMarginals

/-! # Measured events read at the registered arities

The common coordinates come from the actual arity equation. Both
the scalar test and the mixed event therefore concern the same
draw as the one used to solve the moment equations.
-/

noncomputable section
open Set Function MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped Classical BigOperators Topology ENNReal NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Endpoint.PhysicalAngles Installation Convergence CriticalEmbedding.SignedPencils.P04
set_option backward.isDefEq.respectTransparency false

local notation "laws" Host =>
  nativeRadialLaws (H:=Host) (fun _ k => (volume : Measure (NativeMarkSource 96 k)))
local notation "bodies" Host =>
  nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k)

theorem history_ordinary_event {s : ℕ} {H : Type*} (label : Fin s → H)
    (actual old : Fin s → ℕ) (shape : actual = fun i => old i+1) (j : Fin s)
    {β η h r fee : ℝ} (positive : 0 < h) :
    let K := fun i => (bodies H) (label i) (actual i)
    let μ := compactMaterialHaar (K j) ((laws H) (label j) (actual j))
    let key := sheetRead K j ∘ historyRadialRead label actual old shape
    ∀ Φ : K j → ℝ, μ.real (spectralFailure Φ (h^η)) ≤ fee*h^η/(r*h^β) →
      (radialMomentHaar old).real (spectralFailure (Φ ∘ key) (h^η)) ≤
        ((historyOtherMass old j).toReal*(fee/r))*h^(η-β) := by
  subst actual
  intro K μ key Φ paid
  letI (k : ℕ) := nativeMark_volume_haar k
  letI (k : ℕ) := nativeRadialLaw_haar (k:=k) (volume : Measure (NativeMarkSource 96 k))
  exact ordinary_sheet_charge
    (fun i => nativeRadialLaw (volume : Measure (NativeMarkSource 96 (old i))))
    (fun i => nativeRadialBody (nativeSamplingUnitBall (old i)))
    (fun i => (history_radial_sheet (old i)).1) j (β:=β) (η:=η) (r:=r) (fee:=fee) positive Φ paid

#print axioms history_ordinary_event

theorem history_pair_event {s t : ℕ} {H G : Type*} (label : Fin s → H) (other : Fin t → G)
    (actual a : Fin s → ℕ) (otherArity b : Fin t → ℕ)
    (shape : actual = fun i => a i+1) (size : otherArity = fun j => b j+1) (i : Fin s) (j : Fin t) :
    let A := fun p => (bodies H) (label p) (actual p)
    let B := fun p => (bodies G) (other p) (otherArity p)
    let μ := compactMaterialHaar (A i) ((laws H) (label i) (actual i))
    let ν := compactMaterialHaar (B j) ((laws G) (other j) (otherArity j))
    let key := sheetRead A i ∘ historyRadialRead label actual a shape
    let key₁ := sheetRead B j ∘ historyRadialRead other otherArity b size
    ∀ E₀ : Set (A i × B j),
    ((radialMomentHaar a).prod (radialMomentHaar b)).real (Prod.map key key₁ ⁻¹' E₀) ≤
      ((historyOtherMass a i).toReal*(historyOtherMass b j).toReal)*(μ.prod ν).real E₀ := by
  subst actual
  subst otherArity
  intro A B μ ν key key₁ E₀
  exact history_radial_pair a b i j E₀

#print axioms history_pair_event

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
