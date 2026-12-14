import CriticalEmbedding.Feedback.ChargedAtlasComparison

/-! Smoothness of the two actual rows and their common double carrier
on the owner window. The material phase keeps its original center. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Convergence Convergence.Smoothing Endpoint
open Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Letter" => (ℕ⊕ℕ)
local notation "Site" => MixedPhysicalSite Letter L n M

theorem terminal_row_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set X} (op : IsOpen U) (mask : X → ℝ) (sub : tsupport mask ⊆ U)
    (f : X → V) (smooth : ContDiffOn ℝ ∞ f U) (vanish : ∀ z, mask z = 0 → f z = 0) :
    ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hit : z ∈ U
  · exact smooth.contDiffAt (op.mem_nhds hit)
  have off : z ∉ tsupport mask := fun hz => hit (sub hz)
  have zero : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp off] with w hw
    exact vanish w hw
  exact contDiffAt_const.congr_of_eventuallyEq zero

theorem terminal_carrier_smooth (site : Site) (o : L) {count : ℕ}
    (src : Fin count → FixedGaussianMaterial site) (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin count) {Ω : Set X} (inside : Ω ⊆ (site.chart o).target) :
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let key := (Sum.inl slot.val : Letter)
    let label := Finsupp.single key (2:ℤ)
    ContDiffOn ℝ ∞ (materialIntegerPhase label (actual.phase o) (actual.wavelength o)) Ω := by
  intro actual key label
  have he : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have smooth : ContDiffOn ℝ ∞ (actual.phase o key) Ω := by
    intro z hz
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl slot.val) ∘
      ((site.chart o).symm : X → M)) Ω z
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
    exact ((((src slot).extension.smooth _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas he (inside hz))).contDiffAt).contDiffWithinAt
  have angle : materialIntegerPhase label (actual.phase o) (actual.wavelength o) =
      fun z => Complex.exp (Complex.I*((((2:ℤ):ℝ)*actual.phase o key z /
        actual.wavelength o key : ℝ) : ℂ)) := by
    funext z
    have value := congrFun (integer_carrier_product_eq_exp label (actual.phase o)
      (actual.wavelength o)) z
    simpa [materialIntegerPhase,label,Finsupp.prod] using value
  rw [angle]
  exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul smooth).div_const _))).cexp

#print axioms terminal_row_smooth
#print axioms terminal_carrier_smooth

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
