import CriticalEmbedding.Feedback.ActualPrimaryKernelPrice
import CriticalEmbedding.Feedback.ActualPrimarySeedSolve
import CriticalEmbedding.Feedback.ActualPrimaryForcedCarrier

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
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- A single projected source supplies the two test readings and drives
the forced inverse on the same sheet. The basis and inverse prices are
fixed before reading any derivative grade. -/
abbrev RegisteredActualForcedKernelReceipt (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (χ : X → ℝ) (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) : Prop :=
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    let K := (N₁.row c).ker
    let x := fun y : X => c+(d:ℝ) • y
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let z := chart anchor
    let R := max 1 ((2*r+dist z c)/(d:ℝ))
    let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let rawRe := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) Complex.ofRealCLM
    let rawIm := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    let basis := (P.registered_visit_basis c center).toBasis
    let ids := (exists_physical_double_rows_uniform_rectangle
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let fee := (exists_priced_registered_feedback_profiles_uniform
      (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n) floor cap lower upper).choose
    (∀ y (q : K),
      let p := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
      seed y q = ((rows.1 (x y) p : ℂ)+Complex.I*(rows.2 (x y) p : ℂ))/2) ∧
    tsupport seed ⊆ x ⁻¹' tsupport source ∧
    (∀ y, χ (x y) • seed y = seed y) ∧
    ∀ m : ℕ, m ≤ N → m ≤ J → m ≤ J₀ →
      let velocity := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ m:ℝ) *
        rate.value site.amplitude site.δ (par.β+par.η) 0
      let rowFee := (2:ℝ)^m*C*(‖integerFeedbackStressRead N₁.stress‖*((2:ℝ)^m*velocity*velocity))
      let rawFee := ‖rawRe‖*(A^m*rowFee)+‖rawIm‖*(A^m*rowFee)
      RegisteredActualKernelMoments seed m R rawFee (registeredActualProjectionPrice n m B I) ∧
      (m+1 ≤ N → MaterialHaarRoom.RegisteredActualCarriedSeedSolve P j c center t basis ε ids fee
        χ z (2*r) m d seed (materialIntegerPhase label (actual.phase o) (actual.wavelength o)))

/-- Keep the receipt attached to its single projected kernel source. -/
abbrev RegisteredActualForcedKernelSource (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (χ : X → ℝ) : Prop :=
    ∃ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
      RegisteredActualForcedKernelReceipt site par o P W src other wave slot mask anchor
        rate J N J₀ B I c d A floor cap ε lower upper j center t χ seed

/-- Feed the actual source to the chosen inverse whenever the one extra
cutoff derivative is available. All grades use the original two fields. -/
theorem registered_actual_forced_kernel_source (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (χ : X → ℝ)
    (priced : RegisteredActualPricedKernelSource site par o P W src other wave slot mask anchor
      rate J N J₀ B I c d A)
    (flat : ∀ w ∈ tsupport ((site.chart o).target.indicator (mask ∘ ((site.chart o).symm : X → M))),
      χ w = 1)
    (same :
      let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
      let field := P.original j
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • t.val)
      EqOn (materialIntegerPhase (Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ))
          (actual.phase o) (actual.wavelength o))
        (materialIntegerPhase (Finsupp.single () (2:ℤ))
          (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d:ℝ)^2)) (tsupport χ))
    (solve : ∀ m : ℕ, m+1 ≤ N → m ≤ J → ∀ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
      let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
      let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
      let basis := (P.registered_visit_basis c center).toBasis
      let ids := (exists_physical_double_rows_uniform_rectangle
        (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
      let fee := (exists_priced_registered_feedback_profiles_uniform
        (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n) floor cap lower upper).choose
      MaterialHaarRoom.RegisteredActualSeedSolve P j c center t basis ε ids fee
        χ (site.chart o anchor) (2*r) m d seed) :
    RegisteredActualForcedKernelSource site par o P W src other wave slot mask anchor
      rate J N J₀ B I c d A floor cap ε lower upper j center t χ := by
  obtain ⟨u,v,_,read,support,plateau,moments⟩ := priced
  let K := (N₁.row c).ker
  let re := (ContinuousLinearMap.compL ℝ K ℝ ℂ) Complex.ofRealCLM
  let im := (ContinuousLinearMap.compL ℝ K ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  let seed := SchwartzMap.postcompCLM re u + SchwartzMap.postcompCLM im v
  refine ⟨seed,?_⟩
  unfold RegisteredActualForcedKernelReceipt
  intro actual chart source ka label rows K₀ x mesh cmp r z R C rawRe rawIm basis ids fee
  refine ⟨read,support,plateau χ flat,?_⟩
  intro m mN mJ mJ₀ velocity rowFee rawFee
  refine ⟨moments m mN mJ mJ₀,?_⟩
  intro extra
  exact P.registered_actual_carried_seed_solve j c center t basis ε ids fee χ z (2*r) m d seed
    (materialIntegerPhase label (actual.phase o) (actual.wavelength o))
    (solve m extra mJ seed) same (plateau χ flat)

#print axioms registered_actual_forced_kernel_source

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
