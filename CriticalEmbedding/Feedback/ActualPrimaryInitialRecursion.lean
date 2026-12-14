import CriticalEmbedding.Feedback.ActualPrimaryInitialPrice
import CriticalEmbedding.Feedback.ActualPrimaryNested
import CriticalEmbedding.Feedback.ActualPrimaryRecursion

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- Retain the original inverse receipt and the full table moment bounds
for the seed driving every finite path. The gates are chosen once per
depth, before any choice of admissible derivative orders. -/
abbrev RegisteredActualFullIteratedKernelReceipt (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (bill : ℝ) (fullJ : ℕ) (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) : Prop :=
    let χ := (site.chart o).target.indicator (θ ∘ ((site.chart o).symm : X → M))
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let carrier := materialIntegerPhase (Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ))
      (actual.phase o) (actual.wavelength o)
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let basis := (P.registered_visit_basis c center).toBasis
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let fee := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n) floor cap lower upper).choose
    RegisteredActualForcedKernelReceipt site par o P W src other wave slot mask anchor rate
      J N J₀ B I c d A floor cap ε lower upper j center t χ seed ∧
    RegisteredActualFullKernelSeedPrice site par o P anchor bill fullJ N B I c d seed ∧
    ∀ (depth : ℕ) (positive : 1 ≤ N),
      let K := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
      let book := registered_nested_old_cell_gates (n:=n) N depth K positive
      let D₀ := book.choose
      let ρ := book.choose_spec.2.choose
      ∃ gate : ℕ → X → ℝ,
        RegisteredActualNestedGateFamily site par N depth o mask θ anchor c D₀ ρ gate ∧
        ∀ order : Fin depth → ℕ,
          (∀ i, order i+1 ≤ N) → (∀ i, order i ≤ fullJ) →
          P.RegisteredActualSeedRecursion j c center t basis ε ids fee gate
            (site.chart o anchor) (2*r) order d seed carrier

/-- One witness carries the full receipt for all the requested paths. -/
abbrev RegisteredActualFullIteratedKernelSource (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (bill : ℝ) (fullJ : ℕ) : Prop :=
    ∃ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
      RegisteredActualFullIteratedKernelReceipt site par o P W src other wave slot mask θ anchor
        rate J N J₀ B I c d A floor cap ε lower upper j center t bill fullJ seed

/-- Keep the seed of the forced receipt throughout the higher-order
recursion. Each step uses its actual cutoff and one extra derivative. -/
theorem registered_actual_full_iterated_kernel_source (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (bill : ℝ) (fullJ : ℕ)
    (forced : RegisteredActualFullForcedKernelSource site par o P W src other wave slot mask anchor
      rate J N J₀ B I c d A floor cap ε lower upper j center t
      ((site.chart o).target.indicator (θ ∘ ((site.chart o).symm : X → M))) bill fullJ)
    (nested : RegisteredActualNestedGates site par N o mask θ anchor)
    (same :
      let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
      let field := P.original j
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • t.val)
      EqOn (materialIntegerPhase (Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ))
          (actual.phase o) (actual.wavelength o))
        (materialIntegerPhase (Finsupp.single () (2:ℤ))
          (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d:ℝ)^2))
        (tsupport ((site.chart o).target.indicator (θ ∘ ((site.chart o).symm : X → M)))))
    (solve : ∀ m : ℕ, m+1 ≤ N → m ≤ fullJ →
      let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
      let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
      let basis := (P.registered_visit_basis c center).toBasis
      let ids := (exists_physical_double_rows_uniform_rectangle
        (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
      let fee := (exists_priced_registered_feedback_profiles_uniform
        (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n) floor cap lower upper).choose
      ∀ (cutoff : X → ℝ) (cutPrice : ℝ), HasCompactSupport cutoff →
        tsupport cutoff ⊆ ball (site.chart o anchor) (2*r) →
        ContDiff ℝ ∞ cutoff → ForcingJet (m+1) mesh univ univ cutoff cutPrice →
        ∀ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
          P.RegisteredActualSeedSolve j c center t basis ε ids fee cutoff
            (site.chart o anchor) (2*r) m d seed) :
    RegisteredActualFullIteratedKernelSource site par o P W src other wave slot mask θ anchor
      rate J N J₀ B I c d A floor cap ε lower upper j center t bill fullJ := by
  obtain ⟨seed,receipt,high⟩ := forced
  refine ⟨seed,?_⟩
  unfold RegisteredActualFullIteratedKernelReceipt
  intro χ actual carrier mesh cmp r basis ids fee
  refine ⟨receipt,high,?_⟩
  have support := receipt.2.1
  intro depth positive K book D₀ ρ
  obtain ⟨_,_,_,families⟩ := nested depth positive
  obtain ⟨gate,family⟩ := families c
  refine ⟨gate,family,?_⟩
  intro order cuts grades
  obtain ⟨compact,under,inside,smooth,jets,flat,_,nest,_⟩ := family
  apply P.registered_actual_seed_recursion j c center t basis ε ids fee gate
    (site.chart o anchor) (2*r) order d seed carrier
  · intro y
    by_cases hit : y ∈ tsupport (seed : X → (N₁.row c).ker →L[ℝ] ℂ)
    · rw [(flat 0 _ (support hit)).eq_of_nhds,one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hit,smul_zero]
  · intro i z hz
    exact (nest i.val i.isLt z hz).eq_of_nhds
  · intro i f kept
    apply P.registered_actual_carried_seed_solve j c center t basis ε ids fee (gate i.val)
      (site.chart o anchor) (2*r) (order i) d f carrier
      (solve (order i) (cuts i) (grades i) (gate i.val) D₀ (compact i.val)
        (inside i.val) (smooth i.val) (jets i.val (order i+1) (cuts i)).1 f)
    · intro z hz
      exact same (under i.val hz)
    · exact kept

#print axioms registered_actual_full_iterated_kernel_source

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
