import CriticalEmbedding.Feedback.ActualPrimaryRowPrice
import CriticalEmbedding.Feedback.OrdinarySlotError

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

/-- The full complex source at a doubled letter in coordinates centered
at the lattice site. Both quadratures are read before any projection or
division by two. The domain is the preimage of the owner's open ball. -/
abbrev RegisteredActualDoubleOffsetPrices
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ) (W : Weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J N : ℕ)
    (slot : Fin W.weight.count) (o : L) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (c : X) (d : Pos) : Prop :=
    let actual := site.withMaterialPhases phase wave
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let B := Metric.ball (chart anchor) (2*r)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' B
    let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    let re := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    ∀ m : ℕ, m ≤ N → m ≤ J → ∀ j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X,
    let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ m:ℝ) *
      rate.value site.amplitude site.δ (par.β+par.η) 0
    let rows := quarticFoldedSourceRows j ka ka ka chart chart label 0 source
    let rowFee := (2:ℝ)^m*C*(‖integerFeedbackStressRead j‖*((2:ℝ)^m*fee*fee))
    let forcing := fun z => Complex.ofRealCLM.comp (rows.1 z) + Complex.I • (Complex.ofRealCLM.comp (rows.2 z))
    ∀ l ≤ m, ForcingJet l d O O (forcing ∘ x) (‖re‖*rowFee+‖im‖*rowFee)

/-- The two factors of the offset width come from the affine change of
variables and the jet weight. Narrowing the chart jet costs nothing. -/
theorem registered_actual_primary_offset_prices
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ) (W : Weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J N : ℕ)
    (slot : Fin W.weight.count) (o : L) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (c : X) (d : Pos)
    (priced : RegisteredActualDoubleRowPrices site phase wave W par J N slot o mask anchor rate)
    (fit : (d:ℝ)^2 ≤ Real.sqrt (site.amplitude^(blockExponent stage))) :
    RegisteredActualDoubleOffsetPrices site phase wave W par J N slot o mask anchor rate c d := by
  unfold RegisteredActualDoubleOffsetPrices
  intro actual chart source mesh cmp r B x O C ka label re im m maskOrder velocityOrder j
    fee rows rowFee forcing l le
  let w : Pos := ⟨(d:ℝ)^2,pow_pos d.2 2⟩
  have narrow : (w:ℝ) ≤ mesh := fit
  obtain ⟨_,real,imag⟩ := priced m maskOrder velocityOrder j
  have left : ForcingJet m w B B rows.1 rowFee := registeredSlotNarrow narrow real
  have right : ForcingJet m w B B rows.2 rowFee := registeredSlotNarrow narrow imag
  exact registered_folded_offset_price le c d Metric.isOpen_ball left right

/-- If the width itself fits the chart mesh, the unprojected complex
source also has a unit-width jet on the same offset domain. -/
theorem registered_actual_folded_unit_offset {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {m l : ℕ}
    (le : l ≤ m) (c : X) (d : Pos) {mesh : Pos} (fit : (d:ℝ) ≤ mesh)
    {B : Set X} (op : IsOpen B) {p q : X → StrongDual ℝ S} {C : ℝ}
    (real : ForcingJet m mesh B B p C) (imag : ForcingJet m mesh B B q C) :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' B
    let forcing := fun z => Complex.ofRealCLM.comp (p z) + Complex.I • (Complex.ofRealCLM.comp (q z))
    let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    ForcingJet l ⟨1,one_pos⟩ O O (forcing ∘ x) (‖re‖*C+‖im‖*C) := by
  intro x O forcing re im
  have paid : ForcingJet m mesh B B forcing (‖re‖*C+‖im‖*C) :=
    ForcingJet.add op Subset.rfl (ForcingJet.linear op Subset.rfl re real)
      (ForcingJet.linear op Subset.rfl im imag)
  have lower : ForcingJet l d B B forcing (‖re‖*C+‖im‖*C) := by
    simpa only [max_eq_left ((div_le_one mesh.property).mpr fit),one_pow,one_mul] using
      paid.change_width (v:=d) le (Subset.refl B) (Subset.refl B)
  exact registeredKernelUnit c lower

/-- Wider offsets are also available at unit jet width. Each original
row pays the indicated mesh ratio once, at its purchased order. -/
theorem registered_actual_folded_unit_offset_of_le_mul {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {m l : ℕ}
    (le : l ≤ m) (c : X) (d : Pos) {mesh : Pos} {A : ℝ}
    (one : 1 ≤ A) (fit : (d:ℝ) ≤ A*(mesh:ℝ))
    {B : Set X} (op : IsOpen B) {p q : X → StrongDual ℝ S} {C : ℝ}
    (real : ForcingJet m mesh B B p C) (imag : ForcingJet m mesh B B q C) :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' B
    let forcing := fun z => Complex.ofRealCLM.comp (p z) + Complex.I • (Complex.ofRealCLM.comp (q z))
    let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    ForcingJet l ⟨1,one_pos⟩ O O (forcing ∘ x) (‖re‖*(A^m*C)+‖im‖*(A^m*C)) :=
  registered_actual_folded_unit_offset (mesh:=d) le c d le_rfl op
    (real.change_width_of_le_mul (delta:=d) one fit)
    (imag.change_width_of_le_mul (delta:=d) one fit)

/-- Unit-width jets of the same two folded rows, with the mesh ratio
charged at the order of the original observations. -/
abbrev RegisteredActualDoubleUnitOffsetPrices
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ) (W : Weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J N : ℕ)
    (slot : Fin W.weight.count) (o : L) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (c : X) (d : Pos) (A : ℝ) : Prop :=
    let actual := site.withMaterialPhases phase wave
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let B := Metric.ball (chart anchor) (2*r)
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' B
    let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    let re := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    ∀ m : ℕ, m ≤ N → m ≤ J → ∀ j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X,
    let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ m:ℝ) *
      rate.value site.amplitude site.δ (par.β+par.η) 0
    let rows := quarticFoldedSourceRows j ka ka ka chart chart label 0 source
    let rowFee := (2:ℝ)^m*C*(‖integerFeedbackStressRead j‖*((2:ℝ)^m*fee*fee))
    let forcing := fun z => Complex.ofRealCLM.comp (rows.1 z) + Complex.I • (Complex.ofRealCLM.comp (rows.2 z))
    ∀ l ≤ m, ForcingJet l ⟨1,one_pos⟩ O O (forcing ∘ x) (‖re‖*(A^m*rowFee)+‖im‖*(A^m*rowFee))

/-- Both actual widths use the same velocity and mask observations. -/
theorem registered_actual_primary_unit_offset_prices
    (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ) (W : Weight)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J N : ℕ)
    (slot : Fin W.weight.count) (o : L) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (c : X) (d : Pos) (A : ℝ)
    (priced : RegisteredActualDoubleRowPrices site phase wave W par J N slot o mask anchor rate)
    (one : 1 ≤ A) (fit : (d:ℝ) ≤ A*Real.sqrt (site.amplitude^(blockExponent stage))) :
    RegisteredActualDoubleUnitOffsetPrices site phase wave W par J N slot o mask anchor rate c d A := by
  unfold RegisteredActualDoubleUnitOffsetPrices
  intro actual chart source mesh cmp r B x O C ka label re im m maskOrder velocityOrder j
    fee rows rowFee forcing l le
  obtain ⟨_,real,imag⟩ := priced m maskOrder velocityOrder j
  exact registered_actual_folded_unit_offset_of_le_mul (mesh:=mesh) le c d one fit
    Metric.isOpen_ball real imag

#print axioms registered_actual_primary_offset_prices
#print axioms registered_actual_folded_unit_offset
#print axioms registered_actual_folded_unit_offset_of_le_mul
#print axioms registered_actual_primary_unit_offset_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
