import CriticalEmbedding.Coefficients.NativeElectedWorkingWindow
import CriticalEmbedding.Coefficients.NativePhysicalChartRates
import CriticalEmbedding.Coefficients.NativeElectedTerminalDisplacement
import CriticalEmbedding.Coefficients.NativeElectedPositionJets
import CriticalEmbedding.Coefficients.NativeTerminalReferenceRows
import CriticalEmbedding.Coefficients.NativeInstalledAnalyticTail

/-! The low positive jets of the selected last map on its actual
observation set. The old and new terms are charged at the same
terminal-to-pulse ratio and the same physical amplitude. -/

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
private abbrev refJetRawDecode :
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
  seed orderₚ radius₁ B spray (refJetRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (refJetRawDecode (n := n) q) pulse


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

private abbrev refJetWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => refJetWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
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

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
private abbrev refJetChartPull (i : «ι») : Model → M := (atlas.chart i).symm
local notation "pull" i:arg => refJetChartPull atlas i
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

open Installation.PolarGap Installation.FiniteStageMetricBudget GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
open scoped NNReal
private abbrev refJetAlignment {Reg Lab Donor Copy : Type*} {n' d' N' : ℕ}
    (w : Window Reg Lab Donor Copy n' d' N') (ratio oldCap : ℝ) (c : CriticalEmbedding.E n')
    (r : FiniteInstallationFamily.Scale) (μ held : ℝ) (U K : Set (CriticalEmbedding.E n')) :
    Window Reg Lab Donor Copy n' d' N' :=
  {w with
    t := ratio, eOld := oldCap, center := c,scale := r,μ := μ,C := held,
    domain := (fun y => c+(r:ℝ) • y) ⁻¹' U,observations := (fun y => c+(r:ℝ) • y) ⁻¹' K}

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)

local notation "Receipt" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=refJetRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength
local notation "ReceiptEnergy" i:arg J:arg U₀:arg init:arg history:arg lead:arg tail:arg =>
  ElectedTerminalReceiptAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=refJetRawDecode (n:=n) q)
    (atlas:=atlas) i J U₀ (fun _ => init) history lead tail strength

variable (J : ℕ) (charge fund cap τ : ℝ)
local notation "prepared" i:arg y:arg start:arg => refJetAlignment start τ cap
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation "funded" i:arg y:arg start:arg => workAt i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)
local notation "fundedEnergy" i:arg y:arg start:arg => workAtEnergy i (prepared i y start) (fun _ => fund) (fun _ => pulseWidth)

local notation "JetPrice" i:arg J:arg init:arg history:arg bill:arg =>
  ElectedPositionJetsAt («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (spray:=spray) (q:=refJetRawDecode (n:=n) q)
    (atlas:=atlas) i J (U.patch i) (fun _ => init) history bill
local notation "JetPriceEnergy" i:arg J:arg init:arg history:arg bill:arg =>
  ElectedPositionJetsAtOfEnergy («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (σ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) (B:=B) (energySpray:=energySpray) (q:=refJetRawDecode (n:=n) q)
    (atlas:=atlas) i J (U.patch i) (fun _ => init) history bill

/-- The full quartic family elected on this atlas requests at least
two derivative orders already in its initial block. -/
theorem priced_block_two (blocks : PhysicalTransferBlocks atlas) {comparison velocity : ℕ → ℝ≥0}
    (prices : QuarticBlockPrices blocks comparison velocity) : 2≤(blocks.block 0).grade := by
  rw [(prices 0).1]
  unfold Convergence.Checks.outputGrade
  omega

/-- Both scalar quarters are fixed without choosing a graph, a
physical window or any absolute width. -/
theorem terminal_ratio_and_reference_quarter (m : ℕ) (goal budget fund column : ℝ)
    (hg : 0<goal) (hb : 0<budget) (hf : 0<fund) (hc : 0≤column) :
    ∃ τ∈Ioc (0:ℝ) 1,τ≤(1+fund)⁻¹ ∧ τ*column≤1/4 ∧
      ∀ (t : Fin (m+1) → ℝ),(∀ i,t i∈Ioc (0:ℝ) 1) →
        ∀ A∈Ioc (0:ℝ) 1,∀ old≤τ^2*goal/((m:ℝ)+2),old+τ+A*totalRatio τ t≤budget := by
  let τ := min (min 1 (budget/(goal+2))) (1+max fund (4*column))⁻¹
  have den : 0<goal+2 := by linarith only [hg]
  have f : 0<max fund (4*column) := hf.trans_le (le_max_left _ _)
  have big := add_pos zero_lt_one f
  have pos : 0<τ := lt_min (lt_min zero_lt_one (div_pos hb den)) (inv_pos.mpr big)
  have h := (show τ≤min 1 (budget/(goal+2)) from min_le_left _ _)
  have unit : τ≤1 := h.trans (min_le_left _ _)
  have small : τ*(goal+2)≤budget := (le_div_iff₀ den).mp (h.trans (min_le_right _ _))
  have inv : τ ≤ 1/(1+max fund (4*column)) := by
    rw [one_div]
    exact min_le_right _ _
  have cap := (le_div_iff₀ big).mp inv
  have one : τ*(1+fund)≤1 := (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (1:ℝ)) (le_max_left fund (4*column))) pos.le).trans cap
  have cost := mul_le_mul_of_nonneg_left (le_max_right fund (4*column)) pos.le
  refine ⟨τ,⟨pos,unit⟩,?_,?_,?_⟩
  · rw [← one_div]
    exact (le_div_iff₀ (add_pos zero_lt_one hf)).mpr one
  · nlinarith only [cost,cap,pos]
  intro t ht A hA old hOld
  have square : τ^2≤τ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left unit pos.le
  have denom : 1≤(m:ℝ)+2 := by exact_mod_cast (show 1≤m+2 by omega)
  have divided : τ^2*goal/((m:ℝ)+2)≤τ^2*goal :=
    div_le_self (mul_nonneg (sq_nonneg _) hg.le) denom
  have past := (hOld.trans divided).trans (mul_le_mul_of_nonneg_right square hg.le)
  have ratioPos : 0≤totalRatio τ t := mul_nonneg pos.le (Finset.prod_nonneg fun i _ => (ht i).1.le)
  have ratioSmall : totalRatio τ t≤τ :=
    mul_le_of_le_one_right pos.le (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))
  have last := (mul_le_of_le_one_left ratioPos hA.2).trans ratioSmall
  linarith only [past,last,small]

theorem terminal_amplitude_reference_quarter (bill : ℝ) (nn : 0≤bill) :
    ∃ cap>(0:ℝ),∀ A∈Ioo (0:ℝ) cap,∀ μ≤A,μ*bill≤1/4 := by
  let cap := 1/(4*(1+bill))
  have hp : 0<4*(1+bill) := by positivity
  refine ⟨cap,one_div_pos.mpr hp,?_⟩
  intro A hA μ hμ
  have e := (le_div_iff₀ hp).mp hA.2.le
  exact (mul_le_mul_of_nonneg_right hμ nn).trans (by nlinarith only [e,hA.1.le])

/-- The reference rows of this same map at every later origin. -/
def OriginalInstalledReference : Prop :=
  ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout

/-- The realized post-pulse derivative and the full terminal increment
are read in a single window centered at the prescribed origin. All
positive orders through the registered grade use these two prices. -/
theorem funded_last_reference_jets (i : «ι») (c y : Model)
    (observed : c+(terminalWidth:ℝ) • y∈tsupport (atlas.cutoff i))
    (start : Local) (hist : HistoryPrices) (lead tail bill column L upper lower : ℝ)
    (price : JetPrice i J charge hist bill) (receiptCost : Receipt i J (U.patch i) charge hist lead tail)
    (old : PrefixChartReadings innerData paid physical (atlas.chart i) (U.patch i) J width pulseWidth α αp
      L upper lower column cap)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (validWindow : (funded i c start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge))
    (covered : hist.Covers (funded i c start)) (j : ℕ) (order : j≤J) :
    ‖iteratedFDeriv ℝ (j+1) (nativePosition (Fout ∘ (pull i)) c terminalWidth) y‖ ≤
      ((terminalWidth:ℝ)/(pulseWidth:ℝ))^j*column+αt*bill := by
  let w := funded i c start
  have seen : y∈w.observations := observed
  have inside := validWindow.observed seen
  have visible := U.observes i observed
  have read := original_working_window_readings (hh:=hh) (place:=place) (seed:=seed) (q:=q) (spray:=spray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (a:=i)
    (window:=prepared i c start) (fund:=fun _ => fund) (paint:=fun _ => pulseWidth)
    refSmooth refImm regular ranged hs solve J (U.patch i) (U.patch_open i) (U.patch_target i)
    (fun _ => charge) hist lead tail receiptCost rfl rfl rfl validWindow covered
  have rowsAt := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
    (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun z => lastLift ((pull i) z)) (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i (prepared i c start) (fun _ => fund) (fun _ => pulseWidth))
  have cost := price ratios rp rt strength time lastLift w rowsAt.1 validWindow covered
  have past : ContDiffOn ℝ ∞ (pre ∘ (pull i)) (U.patch i) :=
    old.post_smooth.congr (fun x hx => old.after.map_eq hx)
  have oldEq : w.old = nativePosition (pre ∘ (pull i)) c terminalWidth := read.2.2.1
  have reg : ContDiffAt ℝ (j+1:ℕ) w.old y := by
    rw [oldEq]
    exact centered_native_smooth (k:=j+1) (pre ∘ (pull i)) c terminalWidth y
      ((past.contDiffAt ((U.patch_open i).mem_nhds visible)).of_le (by simp))
  have priorBound : ‖iteratedFDeriv ℝ (j+1) w.old y‖≤((terminalWidth:ℝ)/(pulseWidth:ℝ))^j*column := by
    rw [oldEq]
    exact old.terminal_positive (U.patch_open i) terminalWidth c y visible j (by omega)
  exact final_native_jet_addition _ w.old w.Z w.domain w.observations y seen inside validWindow.openDomain
    _ j (J+1) (by omega) w.μ bill _ validWindow.μ_pos read.2.2.2.2.1 reg cost priorBound

theorem funded_last_reference_jetsOfEnergy (i : «ι») (c y : Model)
    (observed : c+(terminalWidth:ℝ) • y∈tsupport (atlas.cutoff i))
    (start : Local) (hist : HistoryPrices) (lead tail bill column L upper lower : ℝ)
    (price : JetPriceEnergy i J charge hist bill) (receiptCost : ReceiptEnergy i J (U.patch i) charge hist lead tail)
    (old : PrefixChartReadings innerData paid physical (atlas.chart i) (U.patch i) J width pulseWidth α αp
      L upper lower column cap)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (validWindow : (fundedEnergy i c start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge))
    (covered : hist.Covers (fundedEnergy i c start)) (j : ℕ) (order : j≤J) :
    ‖iteratedFDeriv ℝ (j+1) (nativePosition (FoutEnergy ∘ (pull i)) c terminalWidth) y‖ ≤
      ((terminalWidth:ℝ)/(pulseWidth:ℝ))^j*column+αt*bill := by
  let w := fundedEnergy i c start
  have seen : y∈w.observations := observed
  have inside := validWindow.observed seen
  have visible := U.observes i observed
  have read := original_working_window_readingsOfEnergy (hh:=hh) (place:=place) (seed:=seed) (q:=q) (energySpray:=energySpray)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas) (a:=i)
    (window:=prepared i c start) (fund:=fun _ => fund) (paint:=fun _ => pulseWidth)
    refSmooth refImm regular ranged hs solve J (U.patch i) (U.patch_open i) (U.patch_target i)
    (fun _ => charge) hist lead tail receiptCost rfl rfl rfl validWindow covered
  have rowsAt := registeredWindow_rows (n:=n) (m:=bCount) (N:=criticalDim n)
    (terminalFourierChartData tableEnergy (pull i)) (terminalDebitChartData H₁ (pull i))
    (fun z => lastLift ((pull i) z)) (fun j => paidPhase j ∘ (pull i)) (fun j => paidStrength j ∘ (pull i))
    (pre ∘ (pull i)) (startAt i (prepared i c start) (fun _ => fund) (fun _ => pulseWidth))
  have cost := price ratios rp rt strength time lastLift w rowsAt.1 validWindow covered
  have past : ContDiffOn ℝ ∞ (pre ∘ (pull i)) (U.patch i) :=
    old.post_smooth.congr (fun x hx => old.after.map_eq hx)
  have oldEq : w.old = nativePosition (pre ∘ (pull i)) c terminalWidth := read.2.2.1
  have reg : ContDiffAt ℝ (j+1:ℕ) w.old y := by
    rw [oldEq]
    exact centered_native_smooth (k:=j+1) (pre ∘ (pull i)) c terminalWidth y
      ((past.contDiffAt ((U.patch_open i).mem_nhds visible)).of_le (by simp))
  have priorBound : ‖iteratedFDeriv ℝ (j+1) w.old y‖≤((terminalWidth:ℝ)/(pulseWidth:ℝ))^j*column := by
    rw [oldEq]
    exact old.terminal_positive (U.patch_open i) terminalWidth c y visible j (by omega)
  exact final_native_jet_addition _ w.old w.Z w.domain w.observations y seen inside validWindow.openDomain
    _ j (J+1) (by omega) w.μ bill _ validWindow.μ_pos read.2.2.2.2.1 reg cost priorBound

/-- The absolute unweighted second and third reference derivatives
are simultaneously bounded on every cutoff of this installed map. -/
theorem funded_last_native_reference (order : 2≤J) (L upper lower column bill lead tail : ℝ)
    (nn : 0≤column) (unit : (terminalWidth:ℝ)/(pulseWidth:ℝ)≤1)
    (oldQuarter : ((terminalWidth:ℝ)/(pulseWidth:ℝ))*column≤1/4) (newQuarter : αt*bill≤1/4)
    (hist : «ι» → HistoryPrices) (prices : ∀ i,JetPrice i J charge (hist i) bill)
    (receipts : ∀ i,Receipt i J (U.patch i) charge (hist i) lead tail)
    (prefixes : ∀ i,PrefixChartReadings innerData paid physical (atlas.chart i) (U.patch i) J width
      pulseWidth α αp L upper lower column cap)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j)) (ranged : ∀ j,range (χ j)⊆Icc 0 1) (hs : 0<strength)
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (windows : ∀ i c,∃ start : Local,
      (funded i c start).Valid J (tsupport (atlas.cutoff i)) (U.patch i) (fun _ => charge) ∧
      (hist i).Covers (funded i c start)) :
    ∀ centers : «ι» → Model,NativeReferenceSecondThird atlas centers terminalWidth (1/2) Fout := by
  intro centers i y hy
  have observed : centers i+(terminalWidth:ℝ) • y∈tsupport (atlas.cutoff i) := by
    change y∈tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) terminalWidth) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  obtain ⟨start,good,covered⟩ := windows i (centers i)
  have estimate := funded_last_reference_jets (hh:=hh) (place:=place) (seed:=seed) (spray:=spray)
    (q:=q) (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (J:=J) (τ:=τ) (cap:=cap)
    (fund:=fund) (charge:=charge) i (centers i) y observed start (hist i) lead tail bill column L upper lower
    (prices i) (receipts i) (prefixes i) refSmooth refImm regular ranged hs solve good covered
  let r : ℝ := (terminalWidth:ℝ)/(pulseWidth:ℝ)
  have hr : 0≤r := div_nonneg terminalWidth.property.le pulseWidth.property.le
  have second := estimate 1 (by omega)
  have third := estimate 2 (by omega)
  change _≤r^1*column+αt*bill at second
  change _≤r^2*column+αt*bill at third
  have sq : r^2*column≤r*column :=
    mul_le_mul_of_nonneg_right (by rw [pow_two]; exact mul_le_of_le_one_right hr unit) nn
  have sumSmall : r*column+αt*bill≤(1/2:ℝ) := by linarith only [oldQuarter,newQuarter]
  exact ⟨second.trans (by simpa only [pow_one] using sumSmall),
    third.trans ((add_le_add sq le_rfl).trans sumSmall)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
