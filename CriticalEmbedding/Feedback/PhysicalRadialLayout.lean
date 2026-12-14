import CriticalEmbedding.Coefficients.NativeMaterialHaarReadings
import CriticalEmbedding.Feedback.PhysicalLayoutPurchase

/-! The radial law of a registered room is the product law already
paid on its bounded coordinate list. The count, chart, cells and
samples are unchanged. In particular the density below is the factor
in the submitted material menu. -/

noncomputable section
open Set Function Filter MeasureTheory Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff BigOperators Topology ENNReal NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Endpoint.PhysicalAngles Installation Convergence CriticalEmbedding.Feedback
open Endpoint.SpatialGaussianFamily CriticalEmbedding.SignedPencils.P04
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

private theorem layout_coordinate_borel (k : ℕ) :
    BorelSpace (NativeMarkSource 96 k) := by infer_instance

attribute [local instance 2100] layout_coordinate_borel

universe uIdx
variable {n stage : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "laws₀" => (fun k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k)))
local notation "bodies₀" => (fun k => nativeRadialBody (nativeSamplingUnitBall k))
attribute [local instance] nativeMark_volume_haar

theorem layoutRadialHaar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

attribute [local instance] layoutRadialHaar

theorem registered_sheet_haar {Host : Type*} (j : Host) (k : ℕ) :
    (nativeRadialLaws (H:=Host) (fun _ l => (volume : Measure (NativeMarkSource 96 l))) j k).IsAddHaarMeasure := by
  cases k with
  | zero => exact nativeMark_volume_haar _
  | succ l => exact layoutRadialHaar l

/-- Transfer the numerical sheet bounds by the known equality of the
registered arities. The last conclusion is universal in all choices
of joint cells and in the actual good angular tuple. -/
theorem registered_layout_price (par : PhysicalFeedbackParameters n stage)
    (levels count arityCap q : ℕ) (mass c : ℝ) (hc : 0 < c) (J N₀ degree : ℕ)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (initial floor R₀ angular spatial Rad cost total atom : ℝ)
    (paid : PreparedLayout.{uIdx,0} (M:=M) (Y:=fun k => NativeMarkSource 96 (k+1))
      laws₀ bodies₀ par levels count arityCap q mass c hc J N₀ degree tensor
      initial floor R₀ angular spatial Rad cost total atom)
    {s : ℕ} (size : s ≤ count) (old : Fin s → ℕ) (bounded : ∀ j, old j ≤ arityCap)
    {Host : Type*} (sheet : Fin s → Host) (actual : Fin s → ℕ)
    (shape : actual = fun j => old j+1) :
    let laws := nativeRadialLaws (H:=Host) (fun _ k => (volume : Measure (NativeMarkSource 96 k)))
    let bodies := nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k)
    let Θ := ∀ j, NativeMarkSource 96 (actual j)
    let μ := fun j => laws (sheet j) (actual j)
    let K := fun j => bodies (sheet j) (actual j)
    letI (j : Fin s) : (μ j).IsAddHaarMeasure := registered_sheet_haar (sheet j) (actual j)
    let body := Set.univ.pi K
    let law := compactMaterialHaar body (Measure.pi μ)
    let density := fun j => ((∏ b ∈ Finset.univ.erase j, μ b (K b))⁻¹).toNNReal
    let B := max 1 ‖(euclidean Θ).symm.toContinuousLinearMap‖
    let sampling := J+q+n+1
    let m := max sampling (N₀+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fees := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let signed := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree+1) => fees j.val)
    let bound := max (max 1 signed) (max spatial (angular * B^sampling))
    Convex ℝ body ∧ (0:Θ) ∈ body ∧ law.real univ ≤ mass ∧ law.real univ * bound ≤ atom ∧
    (∀ j, 0 < (density j : ℝ) ∧ |(density j : ℝ)| ≤ mass ∧
      law.real univ * (density j : ℝ) = (μ j).real (K j) ∧
      (law.withDensity (fun _ => (density j : ℝ≥0∞))).map
        (sheetRead K j) = compactMaterialHaar (K j) (μ j)) ∧
    ∃ price ∈ Icc (0:ℝ) total, FixedJointHaarEstimate.{uIdx,0} (M:=M) levels par q (Measure.pi μ) body
      c hc J N₀ degree count tensor initial floor R₀ mass angular spatial Rad cost price := by
  subst actual
  obtain ⟨_,convex,interiorZero⟩ := radial_moment_body_geometry old
  exact ⟨convex,interior_subset interiorZero,paid s size old bounded⟩

#print axioms layoutRadialHaar
#print axioms registered_sheet_haar
#print axioms registered_layout_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
