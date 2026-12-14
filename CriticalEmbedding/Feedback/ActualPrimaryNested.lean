import CriticalEmbedding.Feedback.ActualPrimaryProjection
import CriticalEmbedding.Feedback.GainTables

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Metric
open Convergence Convergence.Smoothing Endpoint Installation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000

/-- The chosen gates retain the two width estimates, cutoff prices and
support inclusions when used by a finite sequence of returns. -/
abbrev RegisteredActualNestedGateFamily (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (N depth : ℕ) (o : L)
    (mask θ : M → ℝ) (anchor : M) (c : X) (D₀ ρ : ℝ) (gate : ℕ → X → ℝ) : Prop :=
    let a := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (a^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨Real.sqrt (a^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₂ := registeredPrimaryWidth d
    let u := site.chart o
    let source := u.target.indicator (mask ∘ (u.symm : X → M))
    let χ := u.target.indicator (θ ∘ (u.symm : X → M))
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let U := ball (u anchor) (2*r)
    (∀ i, HasCompactSupport (gate i)) ∧
    (∀ i, tsupport (gate i) ⊆ tsupport χ) ∧ (∀ i, tsupport (gate i) ⊆ U) ∧
    (∀ i, ContDiff ℝ ∞ (gate i)) ∧
    (∀ i, ∀ J ≤ N, ForcingJet J mesh univ univ (gate i) D₀ ∧ ForcingJet J mesh U U (gate i) D₀) ∧
    (∀ i, ∀ z ∈ tsupport source, gate i =ᶠ[𝓝 z] fun _ => 1) ∧
    (∀ i, (fun z => gate i z * source z) = source) ∧
    (∀ i < depth, ∀ z ∈ tsupport (gate i), gate (i+1) =ᶠ[𝓝 z] fun _ => 1) ∧
    (∀ i, ∀ y : X, c+(d:ℝ) • y ∈ tsupport (gate i) →
      ‖y‖ < ρ*a^(-par.β) → gate i =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1) ∧
    (c ∉ U → ∀ i, ∀ y : X, c+(d:ℝ) • y ∈ tsupport (gate i) → a^(-par.β) ≤ ‖y‖) ∧
    (∀ i, ∀ y : X, c+(d₂:ℝ) • y ∈ tsupport (gate i) →
      ‖y‖ < ρ/2*a^(-par.β) → gate i =ᶠ[𝓝 (c+(d₂:ℝ) • y)] fun _ => 1) ∧
    (c ∉ U → ∀ i, ∀ y : X, c+(d₂:ℝ) • y ∈ tsupport (gate i) → ρ/2*a^(-par.β) ≤ ‖y‖)

/-- At every positive grade the atlas price fixes the jet bound and the
annular fraction before the owner, the cell or the test center is used.
Both harmonic widths use the same sequence of gates. -/
abbrev RegisteredActualNestedGates (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (N : ℕ) (o : L)
    (mask θ : M → ℝ) (anchor : M) : Prop :=
    ∀ (depth : ℕ) (order : 1 ≤ N),
    let K := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let book := registered_nested_old_cell_gates (n:=n) N depth K order
    let D₀ := book.choose
    let ρ := book.choose_spec.2.choose
    0 ≤ D₀ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ c : X, ∃ gate : ℕ → X → ℝ,
      RegisteredActualNestedGateFamily site par N depth o mask θ anchor c D₀ ρ gate

/-- Transport the shared plateau and use its actual mask as the source.
The projection window controls all exterior offsets, even for the
second harmonic. -/
theorem registered_actual_nested_gates (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (N : ℕ) (o : L)
    (mask θ : M → ℝ) (anchor : M)
    {V₀ : Set M} {w : Pos} {center : X} {width : ℝ} {packetWindow : Set X} :
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    RegisteredActualOwnerPrice site N mesh V₀ mask θ o →
    RegisteredActualProjectionWindow site par w o center width packetWindow V₀ mask anchor →
    RegisteredActualNestedGates site par N o mask θ anchor := by
  classical
  intro mesh₀ price projection
  unfold RegisteredActualNestedGates
  intro depth order K book D₀ ρ
  have stored := book.choose_spec.2.choose_spec
  have short : ρ ≤ 1 := stored.2.1
  refine ⟨book.choose_spec.1,stored.1,short,?_⟩
  intro c
  let a := site.amplitude
  let mesh := mesh₀
  let d : Pos := ⟨Real.sqrt (a^(blockExponent stage+2*par.β)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let u := site.chart o
  let source := u.target.indicator (mask ∘ (u.symm : X → M))
  let χ := u.target.indicator (θ ∘ (u.symm : X → M))
  let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
  let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
  let U := ball (u anchor) (2*r)
  obtain ⟨_,_,_,_,support,_,held,_,_,_,flat,_,_,cut,_⟩ := price
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,project⟩ := projection
  obtain ⟨_,guardHeld,far⟩ := project χ held
  have plateau : ∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1 :=
    fun z hz => flat z (support hz)
  obtain ⟨gate,each,nest,offset⟩ := stored.2.2 mesh source χ c cut guardHeld plateau
  have under (i : ℕ) : tsupport (gate i) ⊆ tsupport χ := (each i).2.1
  have ratio : (d:ℝ) = (mesh:ℝ)*a^par.β := by
    change Real.sqrt (a^(blockExponent stage+2*par.β)) =
      Real.sqrt (a^(blockExponent stage))*a^par.β
    have hp : 0 < a := site.positive
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    congr 1
    ring
  have first := offset d a par.β site.positive ratio.le
  have outside (hc : c ∉ U) (i : ℕ) (y : X) (hy : c+(d:ℝ) • y ∈ tsupport (gate i)) :
      a^(-par.β) ≤ ‖y‖ :=
    (far c hc).1.trans ((far c hc).2 (gate i) (under i) y hy)
  have annulus (i : ℕ) := registered_primary_actual_annulus (w:=d) (mesh:=mesh)
    site.positive par.beta_pos short ratio c (gate i) (first i)
  refine ⟨gate,fun i => (each i).2.2.1,under,fun i => (under i).trans guardHeld,
    fun i => contDiffOn_univ.mp (each i).1.smooth,?_,fun i => (each i).2.2.2.1,
    fun i => (each i).2.2.2.2.1,nest,first,outside,fun i => (annulus i).2.2.1,
    fun hc i => (annulus i).2.2.2 (outside hc i)⟩
  intro i J le
  have full : ForcingJet N mesh univ univ (gate i) D₀ := (each i).1
  constructor
  · simpa only [div_self mesh.property.ne',max_self,one_pow,one_mul] using
      full.change_width (v:=mesh) le (subset_univ (univ : Set X)) (subset_univ (univ : Set X))
  · simpa only [div_self mesh.property.ne',max_self,one_pow,one_mul] using
      full.change_width (v:=mesh) le (subset_univ U) (subset_univ U)

#print axioms registered_actual_nested_gates

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
