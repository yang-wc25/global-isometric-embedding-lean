import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.Coefficients.NativeElectedInnerDebit
import CriticalEmbedding.Coefficients.NativeRespondingMetricJets
import CriticalEmbedding.Coefficients.PhysicalDonorStrength


/-! Regularity in the original realized inventory, before billing the
last chart. Both the signed solution and the terminal split are written
out at their defining equations. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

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
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev historyRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (historyRawDecode (n := n) q) pulse


private abbrev solvedWindow (e : ℝ) : Prop :=
  let layout := CoupledQuint.measuring pos «D».name
    (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin («D».beforePulse+1)) =>
    restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
  (∀ y : PaidMark n M lowerₚ upperₚ,∀ form : originalHeldForms y.1
      (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code e y),form ≠ 0 →
    n/8≤sigPos form.val.toQuadraticMap ∧ n/8≤sigNeg form.val.toQuadraticMap) ∧
  ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout ds base e) ∧
  ∀ x,couplingOperator (layout.operator ds) (e,x) (solvedScalarFamily layout ds base e x)=base x

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev installedWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => installedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)

include hh doors in
/-- The signed solution supplies both sets of phases of the native
recipe. The immersion of each successor is paid by its true polar door. -/
theorem original_prefix_smooth_immersions
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    ∀ j≤bCount+1,
      let F := historyMap (n := n) innerData paid physical width α pulseWidth αp j
      ContMDiff IM 𝓘(ℝ,Target) ∞ F ∧ ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x) := by
  have realDoors := (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp).mpr doors
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have axes := actualHeightColumns_vertical_contMDiff (inventory_target_size (M := M) (n := n) (pos := pos) «D») innerData f u physicalHeight s
    place.smooth (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  have moved (i : Fin 4) : ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => (innerData).weight i x • (paid).weak i x) :=
    contMDiffOn_univ.mp (actualHeightColumns_weighted_weak_contMDiffOn (inventory_target_size (M := M) (n := n) (pos := pos) «D»)
      innerData f u physicalHeight s refSmooth refImm place.smooth place.immersive place.door weak member₄
      univ i (fields.2.2.2.2.2 i).contMDiffOn)
  have amp (i : Fin bCount) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).amplitude i) :=
    physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs i.castSucc
  have smooth := realized_history_maps_smooth innerData paid physical width α pulseWidth αp
    place.graph_smooth place.graph_immersive realDoors amp (fun i => φ i.castSucc) axes.1 axes.2
    fields.1 moved contMDiff_const (φ (Fin.last bCount))
  have inj := realized_history_immersions innerData paid physical width α pulseWidth αp place.graph_immersive realDoors
  exact fun j hj => ⟨smooth j hj,inj j hj⟩

-- Pointwise expansion of the same terminal isometry in graph coordinates.
local notation "onPair" x:arg a:arg v:arg =>
  (inventoryGraphCoordinates «D» h₇
    (State.G (st (bCount+1)) x (graphVerticalReader (actualGraphSlope u physicalHeight s place.immersive x) a +
      graphHorizontalReader (bCount+1) (horizontalPolarReader f u place.door x) v)))

/-- Smoothness of the actual lifted fields, including both harmonic
pairs after their common reference field has been transported by the
last realized graph polar. -/
theorem original_carried_harmonics_smooth
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    (∀ j : Fin (bCount+1),ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => onPair x
      ((EuclideanSpace.basisFun (Fin (bCount+1)) ℝ) j) (0 : normalSpace (I := IM) f x))) ∧
    ∀ (i : OldLine n) (a : Fin 2),
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => onPair x (0:CriticalEmbedding.E (bCount+1)) ((table).cosAccel i x a)) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => onPair x (0:CriticalEmbedding.E (bCount+1)) ((table).sinAccel i x a)) := by
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have amp (j : Fin bCount) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).amplitude j) :=
    physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc
  obtain ⟨named,transport⟩ := realized_terminal_readers_smooth innerData f u physicalHeight s place.smooth
    (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2)
    fields.2.2.2.2.1 width α pulseWidth αp doors refSmooth refImm amp (fun i => φ i.castSucc)
    fields.1 fields.2.2.2.2.2 contMDiff_const (φ (Fin.last bCount))
  have ht := normalized_incoming_smooth innerData columns initial prior valid carry pulseWidth fields.1 (φ (Fin.last bCount))
  let J := (inventoryGraphCoordinates «D» h₇).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun j => J.contDiff.comp_contMDiff (named j),?_⟩
  intro i a
  have pair := elected_slice_harmonics_smooth «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray
    (historyRawDecode (n := n) q) time ht i a
  exact ⟨J.contDiff.comp_contMDiff (transport (fun x => (table).cosAccel i x a) pair.1),
    J.contDiff.comp_contMDiff (transport (fun x => (table).sinAccel i x a) pair.2)⟩

#print axioms original_prefix_smooth_immersions
#print axioms original_carried_harmonics_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
