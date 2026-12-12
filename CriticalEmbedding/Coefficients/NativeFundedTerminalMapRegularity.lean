import CriticalEmbedding.Coefficients.NativePolarHistoryRegularity
import CriticalEmbedding.Coefficients.NativeElectedWorkingWindow
import CriticalEmbedding.Coefficients.NativeElectedInitialCharge
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.Coefficients.NativeTransportedTerminalReaders
import Mathlib.Geometry.Manifold.Instances.Icc
import CriticalEmbedding.Coefficients.NativeHistoryTerminalDisplacement

/-! The actual funded terminal map and its three displacements are smooth.
For a fixed installation, every subsequent chart cover has the same
position and derivative bounds, independent of the local grades. -/

noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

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

open Installation.TerminalMetricBudget.InstalledPacket

/-- Read a row on the chosen chart directly from the very same slow
table. The acceleration and polar fields play no role in this step. -/
private theorem carriedChartPhaseSmooth
    {n N m : ℕ} {Reg Ord Res Ax Mode Site M : Type*} [Fintype Reg]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    [∀ x, CompleteSpace (W x)]
    (T : TerminalFourierData Reg Res Mode M W)
    (H : SlowDebit.FourPartData Ord Res Ax Mode Site M)
    (L : ∀ x, WithLp 2 (CriticalEmbedding.E (m+1) × W x) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (receive : Ax → Fin (m+1))
    (slow : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Reg → ℝ) ∞ T.slow)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M)
    (U : Set (CriticalEmbedding.E n)) (hu : U ⊆ e.target) (j : physicalTerminalLabels H) :
    ContDiffOn ℝ ∞ ((terminalCarriedChart T H L receive (e.symm : CriticalEmbedding.E n → M)).phase j) U := by
  have rd (k : Reg → ℤ) : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (T.read k) := by
    change ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (fun x => ∑ i : Reg, (k i : ℝ) * T.slow x i)
    apply ContMDiff.sum
    intro i _
    exact (show ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (k i : ℝ)) from contMDiff_const).mul
      ((contMDiff_pi_module_iff.mp slow) i)
  have hj : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (terminalLabelAngle T H j) := by
    unfold terminalLabelAngle
    exact rd _
  rw [terminalLabelAngle_chart]
  exact ((hj.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono hu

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
private abbrev mapRawDecode :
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

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (mapRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (mapRawDecode (n := n) q) pulse


variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "ThEnergy" t:arg => TreadEnergy B energySpray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {energySpray}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev mapWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => mapWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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
local notation "tableEnergy" => ThEnergy time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => Subtype.val (speed x))
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  table lastLift paidPhase paidStrength
local notation "invoiceEnergy" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  tableEnergy lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
local notation "FoutEnergy" => terminalInstalledMap tableEnergy H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoiceEnergy pre terminalWidth αt strength

private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

private abbrev mapSlotPrices {Lab : Type*} (p q : PacketPrices Lab) : Prop :=
  p.mask = q.mask ∧ p.transport = q.transport ∧ p.accel = q.accel

private theorem mapSlotTotal {Lab : Type*} [Fintype Lab] {p q : PacketPrices Lab}
    (h : mapSlotPrices p q) : p.total ≤ q.total := by
  simp only [PacketPrices.total,h.1,h.2.1,h.2.2,le_refl]

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev mapChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => mapChartPull atlas i
local notation "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pull i) ε ψ
  (terminalDebitChartData H₁ (pull i))
local notation "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
  (pull i) win fund rad
local notation "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))
local notation "workAtEnergy" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData tableEnergy (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun y => lastLift ((pull i) y)) id id (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i win fund rad))

/-- Smoothness of the actual lifted fields, including both harmonic
pairs after their common reference field has been transported by the
last realized graph polar. -/
theorem original_carried_harmonics_smooth
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    (∀ j : Fin (bCount+1),ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalNamedAxis (lastLift x) j)) ∧
    ∀ (i : OldLine n) (a : Fin 2),
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((table).cosAccel i x a)) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((table).sinAccel i x a)) := by
  exact HistoryCoordinates.carried_harmonics_smooth (hh:=hh) (place:=place) (seed:=seed)
    (q:=q) (spray:=spray) width pulseWidth doors refSmooth refImm regular ranged hs solved

/-- The manifold map of the registered invoice, the strong and
tangential corrections and the uncentered main displacement are
smooth in the original critical target. Each positive width uses
the same selected phase, pulse field, partition and column. -/
theorem original_funded_terminal_map_smooth
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (nn : 0≤αt) (short : αt≤1)
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target)
    (initialCharge : «ι» → Ev → ℝ) (mainPrice : «ι» → PacketPrices Cells) (tangentPrice : «ι» → PacketPrices Ev)
    (columnPrice : «ι» → ℝ) :
    let main := terminalMainPhysical table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
      (fun i x => fundedTerminalNamedAxis (lastLift x) i) terminalWidth αt
    let strong := terminalStrongPosition invoice terminalWidth αt strength
    let tangential := terminalTangentPosition invoice pre terminalWidth αt
    ContMDiff IM 𝓘(ℝ,Target) ∞ main ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ strong ∧
    ContMDiff IM 𝓘(ℝ,Target) ∞ tangential ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ Fout ∧
    Fout-pre=main+strong+tangential ∧
    ∃ K≥(0:ℝ),∀ {L : Type*} (patch : L → «ι») (start : L → Local) (grade : L → ℕ)
      (fund : ∀ l,(chartBill (patch l)).Entry → ℝ) (rad : ∀ l,(chartBill (patch l)).Entry → Installation.FiniteInstallationFamily.Scale),
      let w := fun l => workAt (patch l) (start l) (fund l) (rad l)
      (∀ l,(w l).Valid (grade l) (tsupport (atlas.cutoff (patch l))) (U (patch l)) (initialCharge (patch l))) →
      (∀ l,(start l).scale=terminalWidth ∧ (start l).μ=αt ∧ (start l).C=strength) →
      (∀ l,mapSlotPrices (start l).mainPrices (mainPrice (patch l)) ∧
        mapSlotPrices (start l).tangentPrices (tangentPrice (patch l)) ∧
        ∀ j,(start l).columnPrice j≤columnPrice (patch l)) →
      (∀ x : M,∃ l y,y∈(w l).observations ∧ (pull (patch l)) ((w l).point y)=x) →
      (∀ x,‖(Fout-pre) x‖≤(terminalWidth:ℝ)*αt*K) ∧
      ∀ l y,y∈(w l).observations →
        ‖fderiv ℝ ((Fout-pre) ∘ (pull (patch l))) ((w l).point y)‖≤αt*K := by
  intro main strong tangential
  have hF := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved (bCount+1) le_rfl
  obtain ⟨named,pair⟩ := original_carried_harmonics_smooth (seed := seed) (q := q) (spray := spray)
    (hh := hh) (place := place) width pulseWidth doors refSmooth refImm regular ranged hs solved
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have ph (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      exact φ (Fin.last bCount)
    · simp only [Fin.lastCases_castSucc]
      exact φ j.castSucc
  have amp (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidStrength i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [fundedHistoryStrength,Fin.lastCases_last] using
        incomingPulseMark_smooth innerData columns initial prior valid carry fields.1 (φ (Fin.last bCount)) pulseWidth
    · simpa only [fundedHistoryStrength,Fin.lastCases_castSucc] using
        physicalDonorWeight_smooth χ regular ranged (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) hs j.castSucc
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (table).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  let pieces := (ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies).choose
  have cosOK : ∀ j∈(H₁).residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => (H₁).residualMask j x • fundedTerminalWeakReader (lastLift x) ((table).cosAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth «D» sf ds hsf hds j).smul (pair j a).1
  have sinOK : ∀ j∈(H₁).residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => (H₁).residualMask j x • fundedTerminalWeakReader (lastLift x) ((table).sinAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth «D» sf ds hsf hds j).smul (pair j a).2
  have smooth := funded_terminal_installation_smooth table H₁ lastLift id id paidPhase paidStrength
    (nativeFundedScheme (N:=criticalDim n) «D» H₁ z m ε)
    (nativeFundedPartition (N:=criticalDim n) «D» H₁ ψ)
    (nativeFundedShift (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    (nativeFundedStep (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    pre terminalWidth αt strength slow ph
    (native_funded_partition_smooth (N:=criticalDim n) «D» H₁ _ pieces)
    (native_funded_shift_smooth (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    (native_funded_step_smooth (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    hF.1 hF.2 cosOK sinOK named (fun _ _ j _ => hd j) (fun i _ j _ => (hd j).mul (amp i))
  refine ⟨smooth.1,smooth.2.1,smooth.2.2.1,smooth.2.2.2.1,smooth.2.2.2.2,?_⟩
  let packets := fun i => terminalCarriedChart table H₁ lastLift id (pull i)
  have regularRow (i : «ι») (j : Cells) : ContDiffOn ℝ ∞ ((packets i).phase j) (U i) :=
    carriedChartPhaseSmooth (N:=criticalDim n) (W:=fun x : M => Nrm x) table H₁ lastLift id
      slow (atlas.chart i) (atlas.smoothChart i) (U i) (target i) j
  obtain ⟨K,kn,buy⟩ := history_terminal_displacement_on_priced_atlas
    (Reg:=Register n) (d:=criticalDim n) (N:=criticalDim n) (Donor:=Fin «D».beforePulse) (Copy:=Fin 2)
    atlas.chart (fun i => (packets i).phase) (fun i => (packets i).eventPhase) initialCharge
    (fun i => tsupport (atlas.cutoff i)) U atlas.compactCutoff opened seen regularRow
    (fun i => funded_event_phase_regular (packets i) (U i) (regularRow i))
    (fun i => (mainPrice i).total) (fun i => (tangentPrice i).total) columnPrice
  refine ⟨K,kn,?_⟩
  intro L patch start grade fund rad w good scales prices covered
  have packetAt (l : L) : (w l).main = packets (patch l) := by
    let i := patch l
    have rows := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
      (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
      (fun y => lastLift ((pull i) y)) (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
      (pre ∘ (pull i)) (startAt i (start l) (fund l) (rad l))
    exact rows.1
  refine buy patch w grade (Fout-pre) terminalWidth αt
    (fun l => congrArg MainPacket.phase (packetAt l))
    (fun l => congrArg MainPacket.eventPhase (packetAt l))
    good (fun l => ⟨(scales l).1,(scales l).2.1⟩)
    (fun l => ⟨mapSlotTotal (prices l).1,mapSlotTotal (prices l).2.1,(prices l).2.2⟩) ?_ covered
  intro l
  exact (funded_window_position (N:=criticalDim n) (W:=fun x : M => Nrm x) («D»:=«D»)
    (raw:=raw) (z:=z) (m:=m) (ε:=ε) H₁ table rawSmooth lastLift paidPhase paidStrength ψ pre
    (atlas.chart (patch l)) (start l) (fund l) (rad l) (atlas.smoothChart (patch l))
    (U (patch l)) (opened (patch l)) (target (patch l)) hF.1 hF.2 slow ph terminalWidth αt strength
    (scales l).1 (scales l).2.1 (scales l).2.2 (good l).openDomain (good l).material).2.1

theorem original_carried_harmonics_smoothOfEnergy
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    (∀ j : Fin (bCount+1),ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalNamedAxis (lastLift x) j)) ∧
    ∀ (i : OldLine n) (a : Fin 2),
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((tableEnergy).cosAccel i x a)) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((tableEnergy).sinAccel i x a)) := by
  exact HistoryCoordinates.carried_harmonics_smoothOfEnergy (hh:=hh) (place:=place) (seed:=seed)
    (q:=q) (energySpray:=energySpray) width pulseWidth doors refSmooth refImm regular ranged hs solved

/-- The manifold map of the registered invoiceEnergy, the strong and
tangential corrections and the uncentered main displacement are
smooth in the original critical target. Each positive width uses
the same selected phase, pulse field, partition and column. -/
theorem original_funded_terminal_map_smoothOfEnergy
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hs : 0<strength)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε) (nn : 0≤αt) (short : αt≤1)
    (U : «ι» → Set Model) (opened : ∀ a,IsOpen (U a)) (seen : ∀ a,tsupport (atlas.cutoff a)⊆U a)
    (target : ∀ a,U a⊆(atlas.chart a).target)
    (initialCharge : «ι» → Ev → ℝ) (mainPrice : «ι» → PacketPrices Cells) (tangentPrice : «ι» → PacketPrices Ev)
    (columnPrice : «ι» → ℝ) :
    let main := terminalMainPhysical tableEnergy H₁ (fun x => fundedTerminalWeakReader (lastLift x))
      (fun i x => fundedTerminalNamedAxis (lastLift x) i) terminalWidth αt
    let strong := terminalStrongPosition invoiceEnergy terminalWidth αt strength
    let tangential := terminalTangentPosition invoiceEnergy pre terminalWidth αt
    ContMDiff IM 𝓘(ℝ,Target) ∞ main ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ strong ∧
    ContMDiff IM 𝓘(ℝ,Target) ∞ tangential ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ FoutEnergy ∧
    FoutEnergy-pre=main+strong+tangential ∧
    ∃ K≥(0:ℝ),∀ {L : Type*} (patch : L → «ι») (start : L → Local) (grade : L → ℕ)
      (fund : ∀ l,(chartBill (patch l)).Entry → ℝ) (rad : ∀ l,(chartBill (patch l)).Entry → Installation.FiniteInstallationFamily.Scale),
      let w := fun l => workAtEnergy (patch l) (start l) (fund l) (rad l)
      (∀ l,(w l).Valid (grade l) (tsupport (atlas.cutoff (patch l))) (U (patch l)) (initialCharge (patch l))) →
      (∀ l,(start l).scale=terminalWidth ∧ (start l).μ=αt ∧ (start l).C=strength) →
      (∀ l,mapSlotPrices (start l).mainPrices (mainPrice (patch l)) ∧
        mapSlotPrices (start l).tangentPrices (tangentPrice (patch l)) ∧
        ∀ j,(start l).columnPrice j≤columnPrice (patch l)) →
      (∀ x : M,∃ l y,y∈(w l).observations ∧ (pull (patch l)) ((w l).point y)=x) →
      (∀ x,‖(FoutEnergy-pre) x‖≤(terminalWidth:ℝ)*αt*K) ∧
      ∀ l y,y∈(w l).observations →
        ‖fderiv ℝ ((FoutEnergy-pre) ∘ (pull (patch l))) ((w l).point y)‖≤αt*K := by
  intro main strong tangential
  have hF := original_prefix_smooth_immersions (hh := hh) (place := place) width pulseWidth doors
    refSmooth refImm regular ranged hs solved (bCount+1) le_rfl
  obtain ⟨named,pair⟩ := original_carried_harmonics_smoothOfEnergy (seed := seed) (q := q) (energySpray := energySpray)
    (hh := hh) (place := place) width pulseWidth doors refSmooth refImm regular ranged hs solved
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have ph (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidPhase i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      exact φ (Fin.last bCount)
    · simp only [Fin.lastCases_castSucc]
      exact φ j.castSucc
  have amp (i : Fin (bCount+1)) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (paidStrength i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [fundedHistoryStrength,Fin.lastCases_last] using
        incomingPulseMark_smooth innerData columns initial prior valid carry fields.1 (φ (Fin.last bCount)) pulseWidth
    · simpa only [fundedHistoryStrength,Fin.lastCases_castSucc] using
        physicalDonorWeight_smooth χ regular ranged (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) hs j.castSucc
  have slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ (tableEnergy).slow := masterSlowMap_smooth (fundedTorusAxis n) raw rawSmooth
  let pieces := (ClosedCopyPrograms.partitions (I := IM) «D».name core d ds copies).choose
  have cosOK : ∀ j∈(H₁).residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => (H₁).residualMask j x • fundedTerminalWeakReader (lastLift x) ((tableEnergy).cosAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth «D» sf ds hsf hds j).smul (pair j a).1
  have sinOK : ∀ j∈(H₁).residual,∀ a : Fin 2,ContMDiff IM 𝓘(ℝ,Target) ∞
      (fun x => (H₁).residualMask j x • fundedTerminalWeakReader (lastLift x) ((tableEnergy).sinAccel j x a)) :=
    fun j _ a => (installedOptionalMask_smooth «D» sf ds hsf hds j).smul (pair j a).2
  have smooth := funded_terminal_installation_smooth tableEnergy H₁ lastLift id id paidPhase paidStrength
    (nativeFundedScheme (N:=criticalDim n) «D» H₁ z m ε)
    (nativeFundedPartition (N:=criticalDim n) «D» H₁ ψ)
    (nativeFundedShift (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    (nativeFundedStep (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    pre terminalWidth αt strength slow ph
    (native_funded_partition_smooth (N:=criticalDim n) «D» H₁ _ pieces)
    (native_funded_shift_smooth (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    (native_funded_step_smooth (N:=criticalDim n) «D» H₁ z m raw rawSmooth ε ψ)
    hF.1 hF.2 cosOK sinOK named (fun _ _ j _ => hd j) (fun i _ j _ => (hd j).mul (amp i))
  refine ⟨smooth.1,smooth.2.1,smooth.2.2.1,smooth.2.2.2.1,smooth.2.2.2.2,?_⟩
  let packets := fun i => terminalCarriedChart tableEnergy H₁ lastLift id (pull i)
  have regularRow (i : «ι») (j : Cells) : ContDiffOn ℝ ∞ ((packets i).phase j) (U i) :=
    carriedChartPhaseSmooth (N:=criticalDim n) (W:=fun x : M => Nrm x) tableEnergy H₁ lastLift id
      slow (atlas.chart i) (atlas.smoothChart i) (U i) (target i) j
  obtain ⟨K,kn,buy⟩ := history_terminal_displacement_on_priced_atlas
    (Reg:=Register n) (d:=criticalDim n) (N:=criticalDim n) (Donor:=Fin «D».beforePulse) (Copy:=Fin 2)
    atlas.chart (fun i => (packets i).phase) (fun i => (packets i).eventPhase) initialCharge
    (fun i => tsupport (atlas.cutoff i)) U atlas.compactCutoff opened seen regularRow
    (fun i => funded_event_phase_regular (packets i) (U i) (regularRow i))
    (fun i => (mainPrice i).total) (fun i => (tangentPrice i).total) columnPrice
  refine ⟨K,kn,?_⟩
  intro L patch start grade fund rad w good scales prices covered
  have packetAt (l : L) : (w l).main = packets (patch l) := by
    let i := patch l
    have rows := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
      (terminalFourierChartData tableEnergy (pull i)) (terminalDebitChartData H₁ (pull i))
      (fun y => lastLift ((pull i) y)) (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
      (pre ∘ (pull i)) (startAt i (start l) (fund l) (rad l))
    exact rows.1
  refine buy patch w grade (FoutEnergy-pre) terminalWidth αt
    (fun l => congrArg MainPacket.phase (packetAt l))
    (fun l => congrArg MainPacket.eventPhase (packetAt l))
    good (fun l => ⟨(scales l).1,(scales l).2.1⟩)
    (fun l => ⟨mapSlotTotal (prices l).1,mapSlotTotal (prices l).2.1,(prices l).2.2⟩) ?_ covered
  intro l
  exact (funded_window_position (N:=criticalDim n) (W:=fun x : M => Nrm x) («D»:=«D»)
    (raw:=raw) (z:=z) (m:=m) (ε:=ε) H₁ tableEnergy rawSmooth lastLift paidPhase paidStrength ψ pre
    (atlas.chart (patch l)) (start l) (fund l) (rad l) (atlas.smoothChart (patch l))
    (U (patch l)) (opened (patch l)) (target (patch l)) hF.1 hF.2 slow ph terminalWidth αt strength
    (scales l).1 (scales l).2.1 (scales l).2.2 (good l).openDomain (good l).material).2.1

#print axioms original_carried_harmonics_smooth
#print axioms original_funded_terminal_map_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
