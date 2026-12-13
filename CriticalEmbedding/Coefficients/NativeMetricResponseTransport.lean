import CriticalEmbedding.Coefficients.NativeComparativeDirectionFiber
import CriticalEmbedding.Coefficients.NativeFourDirectionPulseGeometry
import CriticalEmbedding.Coefficients.NativeReferenceProjection
import CriticalEmbedding.Coefficients.NativeReservedGraphResponse
import CriticalEmbedding.Coefficients.NativeNamedGraphResponse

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

theorem exists_four_direction_pulse_fiber_of_comparison (compare : TerminalKernelComparison (n := n) (M := M)) (hn : originalFourThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    FourDirectionPulseData f hiF g U Nmin :=
  FourDirectionData.with_pulse (exists_native_four_directions_of_comparison compare hn f hf hiF g U hU Nmin
    lowerₚ upperₚ (materialPulseInterval 4).1 orderₚ)

#print axioms exists_four_direction_pulse_fiber_of_comparison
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
theorem four_directions_on_smooth_horizontal_reference_of_comparison (compare : TerminalKernelComparison (n := n) (M := M)) (hn : originalFourThreshold≤n)
    (g₀ g : Draft.Metric n M) (f : M → Amb) (hf : Draft.c1Realizes g₀ f)
    (contract : Draft.approximationContract g₀ f) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
      ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
        (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
        FourDirectionPulseData (n := n) (M := M) P inj g U Nmin ∧ HandlesHorizontalDebits g₀ f P := by
  obtain ⟨P,a,pos,bound,smooth,inj,d0,d1⟩ := smooth_normal_reference g₀ f hf contract
  exact ⟨P,a,pos,bound,smooth,inj,d0,d1,
    exists_four_direction_pulse_fiber_of_comparison (n := n) (M := M) compare hn P smooth inj g U hU Nmin,
    handles_horizontal_debits g₀ f P hf contract a pos.le bound d1⟩

#print axioms four_directions_on_smooth_horizontal_reference_of_comparison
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
theorem height_and_responding_four_directions_of_comparison (compare : TerminalKernelComparison (n := n) (M := M)) (hn : originalFourThreshold≤n) (g : Draft.Metric n M)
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
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,s,hs,g₀,cb,db,reserve,half,margin,respond⟩ :=
    reserved_height_graph_response h₇ g
  refine ⟨b₀,smooth,embed,s,hs,g₀,cb,db,reserve,half,margin,?_⟩
  intro f hf contract
  obtain ⟨P,a,pa,upper,sP,inj,pos,der,fields,buy⟩ :=
    four_directions_on_smooth_horizontal_reference_of_comparison compare hn g₀ g f hf contract U hU Nmin
  exact ⟨P,a,pa,upper,sP,inj,pos,der,fields,respond f P buy⟩

#print axioms height_and_responding_four_directions_of_comparison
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

theorem elected_graphs_for_original_metric_of_comparison (compare : TerminalKernelComparison (n := n) (M := M)) (hn : originalFourThreshold≤n) (g : Draft.Metric n M)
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
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,bsm,bemb,s,spos,g₀,cb,db,exactReserve,half,margin,purchase⟩ :=
    height_and_responding_four_directions_of_comparison compare hn g U hU Nmin
  refine ⟨b₀,bsm,bemb,s,spos,g₀,cb,db,exactReserve,half,margin,?_⟩
  intro f exactGram contract
  obtain ⟨P,a,pa,upper,smooth,inj,close,diff,program,respond⟩ := purchase f exactGram contract
  refine ⟨P,a,pa,upper,smooth,inj,close,diff,?_⟩
  exact FourDirectionPulseData.responding_material
    (n := n) (M := M) (P := P) (imm := inj) (g := g) (g₀ := g₀) (h₇ := h₇)
    (height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀)
    (s := s) (dist := fun x y : M => (riemannianEDist IM x y).toReal)
    (cb := cb) (db := db) (lim := f) (U := U) (Nmin := Nmin) smooth program respond

#print axioms elected_graphs_for_original_metric_of_comparison
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
