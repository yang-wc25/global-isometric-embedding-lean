import CriticalEmbedding.Coefficients.NativeElectedSignedFrames
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Coefficients.NativeMaterialSignedGroups

/-! Joint election of the signed physical kernel and its named graph
response. The measuring solution, signed planes, four-direction spray
and prescribed-metric response are taken at one positive coupling. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

theorem signedGraphMeet {P : ℝ → Prop} {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (prove : ∀ e ∈ Ioc 0 a, |e| ≤ c → P e) :
    ∃ u > (0:ℝ), ∀ e ∈ Ioc 0 u, P e := by
  refine ⟨min a c,lt_min ha hc,?_⟩
  intro e he
  apply prove e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  rw [abs_of_pos he.1]
  exact he.2.trans (min_le_right _ _)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (le_of_lt (And.left (And.right (materialPulseInterval 4))))
open CriticalEmbedding.Endpoint Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)

/-- Both real indices and the actual measuring equation at one positive
coupling, including smoothness of that very solution. -/
def SignedSolvedAt (e : ℝ) : Prop :=
  HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code e

theorem NativeMainlineWindow.signed_solve_window
    (main : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code) :
    ∃ a > (0 : ℝ), ∀ e ∈ Ioc 0 a, SignedSolvedAt «D» raw z m ρ θ d ds δ C code e := by
  obtain ⟨a,κ,ha,_,sign⟩ := original_material_signature_window b «D» raw z m ρ sf θ d ds δ C code g main
  obtain ⟨_,_,pay⟩ := main
  obtain ⟨_,_,c,_,hc,_,_,_,_,_,solve,_⟩ := pay
  refine signedGraphMeet ha hc ?_
  intro e he hbound
  have fe := solve e hbound
  exact ⟨(sign e he).2,fe.1,fe.2.1⟩

#print axioms signedGraphMeet
#print axioms SignedSolvedAt
#print axioms NativeMainlineWindow.signed_solve_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
