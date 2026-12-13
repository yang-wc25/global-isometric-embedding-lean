import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.Checks.Inventory
import CriticalEmbedding.Reference.MetricReserve

/-! A single smooth height immersion, reserved metric, and both fixed readout bounds. -/
noncomputable section
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
open Set Function Filter Manifold Bundle
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Reference
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Amb" => CriticalEmbedding.E (2*n-1)

theorem original_reference_height_reserve (h₇ : 7 ≤ n) (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height,
        Injective height ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*GlobalEmbedding.Paper.inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨b₀,smooth,embed,injb⟩ := heightExists_of_compact (n:=n) (M:=M)
  let J := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let height := J ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height :=
    J.toContinuousLinearMap.contMDiff.comp smooth
  have inject : Injective height := J.injective.comp embed.injective
  have immersion (x : M) : Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x) :=
    injective_mfderiv_linear_isometry J (smooth.mdifferentiableAt (by simp)) (injb x)
  obtain ⟨s,hs,g₀,reserved,half⟩ := exists_reserved_height_metric g height hh
  obtain ⟨c,d,hcd⟩ :=
    exists_heightMargins_of_injective_immersion g height (hh.of_le (by simp)) inject immersion
  have margins : Draft.heightMargins (fun x => s • height x) dist (s*c) (s*d) := by
    simpa only [LinearIsometry.id_apply] using
      heightMargins_scaled_isometry hcd hs
        (LinearIsometry.id : CriticalEmbedding.E Q →ₗᵢ[ℝ] CriticalEmbedding.E Q)
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,s*c,s*d,reserved,half,margins,
    criticalHeightReadout_norm_le n h₇,
    fun u => funext (criticalHeightReadout_graph h₇ u height s)⟩

#print axioms original_reference_height_reserve
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
