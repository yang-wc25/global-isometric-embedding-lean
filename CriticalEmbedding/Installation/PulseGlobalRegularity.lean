import CriticalEmbedding.Installation.PulseChartConsistency

/-! # Smoothness of the globally glued pulse

The scalar companion and the normal profile are the literal joint
periodic primitives. The coordinate lift is smooth on the open
injective-jet locus. Local equality with the same global representative
then gives smoothness on the original manifold.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace CriticalEmbedding.Installation.PulseGlobalRegularity
open PulseChartConsistency PulsePhysicalStage TangentPrimitive PulsePrimitive PulseCompanion

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E N
local notation "I" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The global representative for this single choice of physical data. -/
def globalMap (F : M → Y) (T : ℝ) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (x : M) : Y :=
  chartMap F T K a ψ r μ (chartAt X x) (chartAt X x x)

theorem globalMap_in_chart (F : M → Y) (T : ℝ) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (x : M) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (hx : x ∈ e.source)
    (hF : MDifferentiableAt I IY F x) (hψ : MDifferentiableAt I IR ψ x)
    (hi : Function.Injective (mfderiv I IY F x)) :
    globalMap (n := n) F T K a ψ r μ x = chartMap F T K a ψ r μ e (e x) :=
  chartMap_agrees F T K a ψ r μ (chartAt X x) e x (IsManifold.chart_mem_maximalAtlas x)
    he (mem_chart_source X x) hx hF hψ hi

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
private theorem fixed_chart_lift_smooth (F : M → Y) (ψ : M → ℝ)
    (hF : ContMDiff I IY ∞ F) (hψ : ContMDiff I IR ∞ ψ)
    (hi : ∀ x, Function.Injective (mfderiv I IY F x))
    (x : M) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (xe : x ∈ e.source) :
    ContMDiffAt I IY ∞ (fun y => coefficient (F ∘ e.symm)
      (fderiv ℝ (ψ ∘ e.symm)) (e y)) x := by
  have hz := e.map_source xe
  have hInv := contMDiffAt_symm_of_mem_maximalAtlas he hz
  have hFz := ((hF (e.symm (e x))).comp (e x) hInv).contDiffAt
  have hψz := ((hψ (e.symm (e x))).comp (e x) hInv).contDiffAt
  have hA : ContDiffAt ℝ ∞ (fderiv ℝ (F ∘ e.symm)) (e x) := hFz.fderiv_right (m := ∞) (by simp)
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ (ψ ∘ e.symm)) (e x) := hψz.fderiv_right (m := ∞) (by simp)
  have hei : e.MDifferentiable I I :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have him := (hi (e.symm (e x))).comp (hei.symm.mfderiv_injective hz)
  have hcomp := mfderiv_comp (e x) ((hF _).mdifferentiableAt (by simp)) (hei.mdifferentiableAt_symm hz)
  rw [mfderiv_eq_fderiv] at hcomp
  change Function.Injective ((mfderiv I IY F (e.symm (e x))).comp (mfderiv I I e.symm (e x))) at him
  rw [← hcomp] at him
  have hin : Function.Injective (fderiv ℝ (F ∘ e.symm) (e x)) := him
  let O : Set ((X →L[ℝ] Y) × StrongDual ℝ X) := {p | Function.Injective p.1}
  have ho : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage continuous_fst
  let B := fun z : X => (fderiv ℝ (F ∘ e.symm) z,fderiv ℝ (ψ ∘ e.symm) z)
  have hB : ContDiffAt ℝ ∞ B (e x) := hA.prodMk hc
  have hresp : ContDiffOn ℝ ∞ (fun z : (X →L[ℝ] Y) × StrongDual ℝ X => dualTangentLift z.1 z.2) O :=
    contDiffOn_dualTangentLift
  have hL : ContDiffAt ℝ ∞ (fun z => dualTangentLift (B z).1 (B z).2) (e x) :=
    (((hresp (B (e x)) hin).contDiffAt (ho.mem_nhds hin)).comp (e x) hB)
  let L := fun y : M => dualTangentLift (B (e y)).1 (B (e y)).2
  exact hL.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas he xe)

/-- A single global map with the literal local formula is smooth. Regularity
of the two angular integrals follows from the actual smooth acceleration. -/
theorem globalMap_smooth (F : M → Y) (T : ℝ) (hT : T ≠ 0) (K : M × ℝ → Y)
    (a ψ : M → ℝ) (r : {b : ℝ // 0<b}) (μ : ℝ)
    (hF : ContMDiff I IY ∞ F) (hK : ContMDiff (𝓘(ℝ,E n).prod IR) IY ∞ K)
    (ha : ContMDiff I IR ∞ a) (hψ : ContMDiff I IR ∞ ψ)
    (hi : ∀ x, Function.Injective (mfderiv I IY F x)) :
    ContMDiff I IY ∞ (globalMap (n := n) F T K a ψ r μ) := by
  let θ : M → ℝ := fun y => (r:ℝ)⁻¹ • ψ y
  have hconst : ContMDiff I IR ∞ (fun _ : M => (r:ℝ)⁻¹) := contMDiff_const
  have hθ : ContMDiff I IR ∞ θ := hconst.mul hψ
  let u : M → Y := fun y => twicePrimitive T (fun t => K (y,t)) (θ y)
  let h : M → ℝ := fun y => tangentProfile T (fun t => K (y,t)) (a y) (θ y)
  have hu : ContMDiff I IY ∞ u := PulseEnergy.twicePrimitive_contMDiff_at_phase T hT K hK θ hθ
  have hh : ContMDiff I IR ∞ h := PulseEnergy.tangentProfile_contMDiff_at_phase T hT K hK a θ ha hθ
  intro x
  let e := chartAt X x
  have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x
  have xe : x ∈ e.source := mem_chart_source X x
  let L := fun y : M => coefficient (F ∘ e.symm) (fderiv ℝ (ψ ∘ e.symm)) (e y)
  have hL' : ContMDiffAt I IY ∞ L x := fixed_chart_lift_smooth F ψ hF hψ hi x e he xe
  have hM₁ : ContMDiffAt I IR ∞ (fun _ : M => (r:ℝ)*μ) x := contMDiffAt_const
  have hM₂ : ContMDiffAt I IR ∞ (fun _ : M => (r:ℝ)*μ^2) x := contMDiffAt_const
  have hfull : ContMDiffAt I IY ∞ (fun y => F y + ((r:ℝ)*μ) • (a y • u y) +
      ((r:ℝ)*μ^2) • (h y • L y)) x :=
    ((hF x).add (hM₁.smul ((ha x).smul (hu x)))).add
      (hM₂.smul ((hh x).smul hL'))
  apply hfull.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds xe] with y hy
  rw [globalMap_in_chart F T K a ψ r μ y e he hy
    ((hF y).mdifferentiableAt (by simp)) ((hψ y).mdifferentiableAt (by simp)) (hi y)]
  simp only [chartMap,physicalMap,ParameterizedTangent.position,ParameterizedTangent.reading,
    PulseStage.normalPosition,PulseStage.profile,PulseStage.companion,u,h,L,θ,
    Function.comp_apply,e.left_inv hy]

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- The physical map depends quadratically on the signed defect scale. The
odd/even differences at ±1 give its actual global coefficient fields. -/
theorem globalMap_scale_identity (F : M → Y) (T : ℝ) (K : M × ℝ → Y) (a ψ : M → ℝ)
    (r : {b : ℝ // 0<b}) (μ : ℝ) (x : M) :
    let G := globalMap (n := n) F T K a ψ r
    let U := (1/2:ℝ) • (G 1 x-G (-1) x)
    let W := (1/2:ℝ) • (G 1 x+G (-1) x)-F x
    G μ x = F x+μ • U+μ^2 • W := by
  dsimp only
  simp only [globalMap,chartMap,physicalMap,Function.comp_apply,
    (chartAt X x).left_inv (mem_chart_source X x)]
  module

#print axioms globalMap_in_chart
#print axioms globalMap_smooth
#print axioms globalMap_scale_identity
end CriticalEmbedding.Installation.PulseGlobalRegularity
