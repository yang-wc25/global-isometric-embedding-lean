import CriticalEmbedding.Coefficients.NativeFourDirectionFiber
import CriticalEmbedding.Coefficients.NativeCriticalPulseTransport
import CriticalEmbedding.Coefficients.NativeMetricResponseTransport

/-! Specializations on the original metric. The pulse, critical graph,
and smooth reference arguments are independent of the Thom construction. -/

noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Bundle Manifold Topology Matrix MeasureTheory GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Reference Stress Continuation Incidence Incidence.OldRows Incidence.MasterGroup
  Incidence.FundedBaseline Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister
  DenseFundedCharacters DenseRewrittenFunding FundedInertia
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff MeasureTheory BigOperators Classical AtlasParameterInstances

-- The two half-reserves give the graph a quarter of the original metric.
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Final" => CriticalEmbedding.E (criticalDim n)
local notation "Vert" => CriticalEmbedding.E Q

-- Read the intrinsic distance with the same fiber norm as the height margins.
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- The horizontal start is exactly the reference chapter's R02 input.
It is shared by the differential of the short graph and every
coefficient elected for further correction of that graph. -/
theorem original_four_directions_on_critical_graph (hn : originalFourThreshold≤n)
    (g : Draft.Metric n M) (horizontal : Draft.horizontalStart n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) (ord : lo≤hi) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (u : M → Amb) (b₀ : M → CriticalEmbedding.E (2*n+1))
      (t δ cb db : ℝ) (reserve : Draft.Metric n M),0<t ∧ 0<δ ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let f := t • u
      let b := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      let F := criticalGraphCoordinates n h₇ ∘ referenceGraph f b δ
      let d := fun x y : M => (riemannianEDist IM x y).toReal
      ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧ ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
        (∀ x,criticalHorizontalRead h₇ (F x)=f x) ∧
        (∀ x,criticalHeightReadout n h₇ (F x)=δ • b x) ∧
        (∀ x v w,reserve.inner x v w=g.inner x v w-δ^2*inducedMetric (I := IM) b x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤reserve.inner x v v) ∧
        ContMDiff IM 𝓘(ℝ,Final) ∞ F ∧ IsClosedEmbedding F ∧
        (∀ x,Injective (mfderiv IM 𝓘(ℝ,Final) F x)) ∧
        (∀ x v,(1/4:ℝ)*g.inner x v v≤g.inner x v v-inducedMetric (I := IM) F x v v) ∧
        Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) d cb db ∧ Draft.heightMargins F d cb db ∧
        FourDirectionData f inj g U Nmin lo hi ord := by
  exact original_four_directions_on_critical_graph_of_comparison (n := n) (M := M)
    (native_terminal_comparison (n := n) (M := M)) hn g horizontal U hU Nmin lo hi hl ord

#print axioms original_four_directions_on_critical_graph
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

-- Pull the normalization back along any surjection onto the pulse interval.
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:max q:max y:max i:max => materialSpray (n := n) (M := M) (lo := lowerₚ) (hi := upperₚ) (f := f) radius₁ B (materialRawDecode (n := n) q) y i

theorem exists_four_direction_pulse_fiber (hn : originalFourThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    FourDirectionPulseData f hiF g U Nmin :=
  exists_four_direction_pulse_fiber_of_comparison (n := n) (M := M)
    (native_terminal_comparison (n := n) (M := M)) hn f hf hiF g U hU Nmin

open CriticalEmbedding.Reference Topology
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Final" => CriticalEmbedding.E (criticalDim n)

-- Read the intrinsic distance with the same fiber norm as the height margins.
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- The short graph carries the chosen four-window incoming pulse and
one physical rotation at the critical target dimension. -/
theorem physical_pulse_on_critical_graph (hn : originalFourThreshold≤n)
    (g : Draft.Metric n M) (horizontal : Draft.horizontalStart n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (u : M → Amb) (b₀ : M → CriticalEmbedding.E (2*n+1))
      (t δ cb db : ℝ) (reserve : Draft.Metric n M),0<t ∧ 0<δ ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let f := t • u
      let b := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      let F := criticalGraphCoordinates n h₇ ∘ referenceGraph f b δ
      let d := fun x y : M => (riemannianEDist IM x y).toReal
      ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧ ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
        (∀ x,criticalHorizontalRead h₇ (F x)=f x) ∧
        (∀ x,criticalHeightReadout n h₇ (F x)=δ • b x) ∧
        (∀ x v w,reserve.inner x v w=g.inner x v w-δ^2*inducedMetric (I := IM) b x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤reserve.inner x v v) ∧
        ContMDiff IM 𝓘(ℝ,Final) ∞ F ∧ IsClosedEmbedding F ∧
        (∀ x,Injective (mfderiv IM 𝓘(ℝ,Final) F x)) ∧
        (∀ x v,(1/4:ℝ)*g.inner x v v≤g.inner x v v-inducedMetric (I := IM) F x v v) ∧
        Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) d cb db ∧ Draft.heightMargins F d cb db ∧
        FourDirectionPulseData f inj g U Nmin := by
  exact physical_pulse_on_critical_graph_of_comparison (n := n) (M := M)
    (native_terminal_comparison (n := n) (M := M)) hn g horizontal U hU Nmin

#print axioms physical_pulse_on_critical_graph
#print axioms exists_four_direction_pulse_fiber
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Stress
open scoped ContDiff Topology InnerProductSpace Classical Bundle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n

/-- For an actual horizontal C¹ reference and its H2 approximation
contract, elect the normal bundle, pulse fields and rotating four-column
family before requesting a priced smooth debit. -/
theorem four_directions_on_smooth_horizontal_reference (hn : originalFourThreshold≤n)
    (g₀ g : Draft.Metric n M) (f : M → Amb) (hf : Draft.c1Realizes g₀ f)
    (contract : Draft.approximationContract g₀ f) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
      ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
        (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
        FourDirectionPulseData (n := n) (M := M) P inj g U Nmin ∧ HandlesHorizontalDebits g₀ f P := by
  exact four_directions_on_smooth_horizontal_reference_of_comparison (n := n) (M := M)
    (native_terminal_comparison (n := n) (M := M)) hn g₀ g f hf contract U hU Nmin

#print axioms four_directions_on_smooth_horizontal_reference
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
  CriticalEmbedding.Reference Installation Installation.FiniteInstallationFamily
open scoped ContDiff Topology InnerProductSpace Classical

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {pos : 0<n}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation:max "Nrm" F:arg x:arg => normalSpace (I := IM) F x

section ReservedHeight
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm
/-- The separating height is chosen once. After the R03 horizontal
limit and its approximation estimates have been constructed for the
resulting reserved metric, a single smooth normal bundle supports the
elected coefficients and every subsequent debited critical graph. -/
theorem height_and_responding_four_directions (hn : originalFourThreshold≤n) (g : Draft.Metric n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            FourDirectionPulseData P inj g U Nmin ∧ OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  exact height_and_responding_four_directions_of_comparison (n := n) (M := M)
    (native_terminal_comparison (n := n) (M := M)) hn g U hU Nmin

#print axioms height_and_responding_four_directions
end ReservedHeight
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
open CriticalEmbedding.Reference Topology
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

theorem elected_graphs_for_original_metric (hn : originalFourThreshold≤n) (g : Draft.Metric n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            RespondingMaterialData P inj g U Nmin g₀ h₇ height s dist cb db f := by
  exact elected_graphs_for_original_metric_of_comparison (n := n) (M := M)
    (native_terminal_comparison (n := n) (M := M)) hn g U hU Nmin

#print axioms elected_graphs_for_original_metric
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
