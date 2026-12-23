import CriticalEmbedding.Coefficients.NativePurchasedPolarCore
import CriticalEmbedding.Coefficients.NativePurchasedCurvatureWidths
import CriticalEmbedding.Coefficients.NativePurchasedPreferredGaussian
import CriticalEmbedding.Coefficients.NativeMaterialEnergyTransport
/-! All funded starts of one fixed elected trajectory carry the normal columns and the terminal jet comparison at their original polar charts (Chain-B-independent). -/

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Coefficients.RewrittenPrefix
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)

local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)

open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc (materialPulseLower 4) (materialPulseUpper 4))
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i

open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B spray (materialRawDecode q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4))))
    (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}

local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j, 0 < analytic j)
  (guard : ℝ) (hg : 0 < guard)
local notation "entry" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "grade" => (blocks.block 0).grade

variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation "ordRatio" t:arg => (fun i : Fin bCount => prefixRatio t i.castSucc)
local notation "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation "termR" τ:arg t:arg => totalRatio τ t

local notation "debit" held:arg τ:arg t:arg => Hdebit ε (ordRatio t) (pulseR t) (termR τ t) held
local notation "recipe" held:arg => innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
local notation "col" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)

open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names

open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "fullMenu" => physicalTerminalLabels (Hdebit ε (fun _ => 1) 1 1 1)

section CriticalReadingMatrices

open Module SignedPencils.P04

local notation "matrixNames" => inventoryMeasuredRowNames «D»
local notation "criticalMark" x:arg angle:arg pulse:arg => ((x,angle,pulse x) : PaidMark n M lowerₚ upperₚ)
local notation "criticalColumns" pulse:arg => SliceCoordinates.electedSliceColumn (f:=f) «D» raw z m ρ sf θ d ds ε δ C code orderₚ
  radius₁ B spray (materialRawDecode q) (fun x => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse x))

/-- The explicit matrix of the full original held and Fourier packet in the
registered coordinates of this observation. -/
def OriginalCriticalPacketRows
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) : Prop :=
    let mark := criticalMark x angle pulse
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun i => ((criticalColumns pulse) i x).toLinearMap) angle
    let full := completePacketOperator matrixNames frame G R
    let F := originalReadingMatrix co full
    let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
      frame (registeredMaterialTensor n) chart
    OriginalCompleteMatrixRows co matrixNames frame G R ∧
    F.rank=criticalDim n-n ∧ finrank ℝ F.mulVecLin.ker=n ∧
      (∀ Q : Old x,∀ i,F.mulVec (co Q) i=
        physical (originalChartTensorEquiv (registeredMaterialTensor n) chart Q) i) ∧
      ∃ lift : (Fin (criticalDim n-n)→ℝ) →L[ℝ] Old x,∃ price>0,
        (∀ v,F.mulVec (co (lift v))=v) ∧ ∀ v,‖lift v‖≤price*‖v‖

/-- At any pulse field evaluate the chosen complete nominal row in the
registered coordinates of the original stress. Its matrix has the
critical codimension, an n-dimensional kernel, and the same action as
the purchased chart on every original stress. -/
theorem ElectedPulseGeometry.complete_registered_rows
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source) :
    OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart := by
  let mark := criticalMark x angle pulse
  let co := originalStressCoordinates b chart
  let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
  let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun i => ((criticalColumns pulse) i x).toLinearMap) angle
  let full := completePacketOperator matrixNames frame G R
  let F := originalReadingMatrix co full
  let physical := groupedNominalRow («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) mark matrixNames
    frame (registeredMaterialTensor n) chart

  have held : ExactHeldMap n G := ((geom.choose_spec.2.2.1 mark).1).1
  have same : R.domRestrict G.ker=
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q) mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1
      radius₁ B spray (materialRawDecode q) pulse x angle
  have hR : Surjective (R.domRestrict G.ker) := by
    rw [same]
    exact (rot.2.1 mark).2
  have rows := originalCompleteMatrixRows co matrixNames frame G R held.1 hR
  have total := rows.nullity
  change finrank ℝ F.mulVecLin.ker+((2*n-1)-n)=finrank ℝ G.ker at total
  rw [held.2.1] at total
  have chartRead : physical=chartNamedShape (registeredMaterialTensor n) chart full :=
    groupedNominalRow_at_pulse («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle matrixNames frame (registeredMaterialTensor n) chart
  have dim : finrank ℝ F.mulVecLin.ker = n := by omega
  refine ⟨rows,rows.rowRank,dim,?_,?_⟩
  · intro Q i
    change F.mulVec (co Q) i = physical (originalChartTensorEquiv (registeredMaterialTensor n) chart Q) i
    rw [chartRead]
    exact (congrFun (originalReadingMatrix_apply co full Q) i).trans
      (chartNamedShape_apply (registeredMaterialTensor n) chart full Q i).symm
  · obtain ⟨lift,price,positive,sectionEq,bound⟩ :=
      completePacketOperator_rightInverse matrixNames frame G R held.1 hR
    exact ⟨lift,price,positive,fun v => (originalReadingMatrix_apply co full (lift v)).trans (sectionEq v),bound⟩


/-- The actual Gaussian selection and finite signed rooms on the fixed
critical register. Matrix statements and all tolerances are properties
of this single selected rotation and spray. -/
def RegisteredPreferredGaussianProgram
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∃ q∈Metric.ball (0:Parameter) 1,∃ p∈Metric.ball (0:Parameter) 1,OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm p ∧ OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) (ord:=orderₚ) y) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            (∀ (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
              (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) (c : M)
              (src : x∈(extChartAt IM c).source),
              OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
                (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B') (q:=p) (spray:=live)
                pulse x angle frame src) ∧
            ∀ order : ℕ,∃ r κ cap total geometry : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧ 0<total ∧ 0<geometry ∧
              (∀ sign : ℝ,sign=1 ∨ sign= -1 →
                FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g (registeredMaterialTensor n) chart
                  (originalCutoffBody atlas chart) inChart orderₚ radius₁ B' imm q p sign order
                  r κ cap total geometry) ∧
              ∀ tolerance>(0:ℝ),∀ shapeOrder : ℕ,1≤shapeOrder →
                MeasuredShapePurchase (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
                  (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (atlas:=atlas)
                  (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields) (names:=inventoryMeasuredRowNames «D»)
                  (material:=registeredMaterialTensor n) tolerance shapeOrder

theorem PreferredMeasuredGaussianProgram.registered_menus
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad : ℝ) (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (source : PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm) :
    RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩ := source
  refine ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,?_,menus⟩
  intro pulse x angle frame center hc
  exact ElectedPulseGeometry.complete_registered_rows (spray:=spray) imm rad geom rot
    pulse x angle frame hc



/-- The raw affine material, original integer and coupling carry both
registered matrices together with every price of their selected pulse. -/
def FundedRegisteredCriticalFiber
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) : Prop :=
    let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
      fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
    let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
      MaterialFlagProgram (I:=IM) (pointShift base'.1.2)
        (originalFields (characterPhysicalFields w (fun j => raw' (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I:=IM) pos raw') (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I:=IM) (rewrittenList pos «D».name raw' ρ θ base') «D».name (fun a => tsupport (sw a)) ∧
      ∃ (K O : Site → Set M) (d ds : Site → M → ℝ) (η : ℝ),
      InstalledRewrittenSites (I:=IM) pos «D».name raw' base' ρ sf θ sw K O d ds η ∧
      ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : Site → M → ℝ),
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i) ∧ range (χ i)⊆Icc 0 1) ∧
        (∀ i,tsupport (d i)⊆interior {x | χ i x=1} ∧ tsupport (χ i)⊆interior {x | ds i x=1}) ∧
        (∀ S : Finset Site,(⋂ i∈S,tsupport (χ i))=∅ ↔ (⋂ i∈S,tsupport (d i))=∅) ∧
        ∃ code∈region,
        DetectsScalarRows IM (rewrittenList pos «D».name raw' ρ θ base') (fundedReceiver «D».name)
          (Fin.last «D».beforePulse) (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)),
        IsOpen J → base'∈J → ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw' z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw'
           plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
             RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held) ∧
          ∃ floor>(0:ℝ),∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            MeasuredGroupedFrames («D»:=«D») (raw:=raw') (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf)
              (θ:=θ) (d:=d) (ds:=ds) (g:=g) (δ:=δ) (C:=C) (code:=code) (ε:=ε) (f:=f) floor ∧
            SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
            ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            WholePaymentFirsts.{_,0,0} «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
              (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
            GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
            (∀ (mark : PaidMark n M lowerₚ upperₚ) (c : M) (src : mark.1∈(extChartAt IM c).source),
              OriginalRegisteredGammaAt (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
                (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (ε:=ε) mark src) ∧
            RegisteredPreferredGaussianProgram (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
              (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
              (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
              (hh:=hh) (rawSmooth:=smoothRaw)
              (core:=K) (copies:=copies) (atlas:=atlas) chart charts imm

theorem FundedPreferredGaussianFiber.registered_candidate
    (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ) (Nmin : Fin 2 → ℕ)
    (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (source : FundedPreferredGaussianFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas) (names:=inventoryMeasuredRowNames «D»)
      (registeredMaterialTensor n) chart charts imm r Nmin f₀ hf₀ t old bank w region) :
    FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
      (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db)
      (lim:=lim) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
      chart charts imm r Nmin f₀ hf₀ t old bank w region := by
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let base' : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  obtain ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,pick⟩ := source
  refine ⟨ρ,hr,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,
    inner,layer,nerve,code,hcode,detect,?_⟩
  intro δ δpos J opened baseIn
  obtain ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,next⟩ :=
    pick δ δpos J opened baseIn
  refine ⟨z,m,member,candidate,main,mixed,directions,initial,floor,floorPos,?_⟩
  intro upper upperPos
  obtain ⟨ε,hε,groups,solve,geom,firsts,prices,program⟩ := next upper upperPos
  refine ⟨ε,hε,groups,solve,geom,firsts,prices,?_,?_⟩
  · intro mark c src
    exact ElectedPulseGeometry.registered_gamma_rows (rawSmooth:=smoothRaw) r geom mark src
  · exact PreferredMeasuredGaussianProgram.registered_menus
      (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies) (atlas:=atlas)
      chart charts imm r geom program

/-- The original preferred atlas with its canonical material coordinates,
held matrix and full critical matrix at the winning Gaussian rotation. -/
def OriginalRegisteredCriticalMaterial
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (g : Reference.Draft.Metric n M)
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n) (height : M→CriticalEmbedding.E ((n-2)*(n-1)/2))
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
    (s : ℝ) (dist : M→M→ℝ) (cb db : ℝ) (lim : M→Amb)
    {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),∃ fields : ReferencePulseFields (f := f) weight weak,
    ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ neighborhoods c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        FundedRegisteredCriticalFiber (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (g:=g) (C:=C)
          (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
          (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas)
          chart charts imm r Nmin f₀ (fun _ => contMDiff_const)
          t old bank w (Metric.ball 0 1)

theorem OriginalPreferredGaussianMaterial.registered_critical_material
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (neighborhoods : M→Set M) (Nmin : Fin 2→ℕ)
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (source : OriginalPreferredGaussianMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim atlas chart charts) :
    OriginalRegisteredCriticalMaterial imm g neighborhoods Nmin g₀ h₇ height hh s dist cb db lim
      atlas chart charts := by
  obtain ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,chosen⟩ := source
  refine ⟨seed,weight,weak,fields,r,positive,pos,«D»,support,C,minors,codeDist,
    old,oldCount,bank,bankCount,library,w,t,initial,basic,?_⟩
  exact FundedPreferredGaussianFiber.registered_candidate (hh:=hh) (seed:=seed)
    (atlas:=atlas) chart charts imm r Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t old bank w (Metric.ball 0 1) chosen

attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- Choose the absolute dimension first, the prescribed metric and original
horizontal start next, and the raw material, coupling and rotation once. -/
theorem original_metric_registered_critical_starts
    (large : originalCriticalMeasurementThreshold≤n)
    (g : Draft.Metric n M) (U : M→Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2→ℕ)
    (horizontal : Draft.horizontalStart n M) :
    have h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (originalMeasuredThreshold_spec (originalCriticalMeasurementThreshold_spec large).1).1))
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ Topology.IsEmbedding b₀ ∧
      (∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) b₀ x)) ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height,
        Function.Injective height ∧ (∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) height x)) ∧
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I:=IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ‖criticalHeightReadout n h₇‖≤1 ∧
        (∀ u : M → Amb,criticalHeightReadout n h₇ ∘ criticalGraphCoordinates n h₇ ∘
          referenceGraph u height s=(fun x => s • height x)) ∧
        ∃ f : M → Amb,Draft.c1Realizes g₀ f ∧ Draft.approximationContract g₀ f ∧
          ∃ (refF : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ refF ∧
          ∃ imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) refF x),
            (∀ x,‖refF x-f x‖≤a) ∧ referenceDerivativeBound g₀ f refF a ∧
            ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M),
              (∀ i w,|atlas.cutoff i w|≤1) ∧
              ∃ charts : ∀ i : indices,(atlas.chart i).toPartialEquiv=extChartAt IM (i:M),
              RespondingMaterialData refF imm g U Nmin g₀ h₇ height s dist cb db f ∧
              OriginalRegisteredCriticalMaterial imm g U Nmin g₀ h₇ height hh s dist cb db f atlas
                (fun i : indices => (i:M)) charts := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,measured⟩ :=
    original_metric_preferred_gaussian_histories (originalCriticalMeasurementThreshold_spec large).1 g U hU Nmin horizontal
  refine ⟨b₀,smooth,embed,injb,hh,inject,immersion,s,hs,g₀,cb,db,reserved,half,margins,
    readBound,readGraph,f,realizes,contract,refF,a,pa,small,smoothRef,immRef,«near»,der,
    indices,atlas,unit,charts,responding,?_⟩
  exact OriginalPreferredGaussianMaterial.registered_critical_material (hh:=hh) (atlas:=atlas)
    immRef U Nmin (fun i : indices => (i:M)) charts measured

end CriticalReadingMatrices


section RegisteredMetricUnits

open Module SignedPencils.P04


/-- The entire unit common kernel at the selected pulse is exactly the
Gram ellipsoid in the null space of its measured matrix. This also
produces a unit stress at each given material point. -/
theorem OriginalCriticalPacketRows.unit_kernel
    (pulse : M→Icc lowerₚ upperₚ) (x : M) (angle : Angles)
    (frame : CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm x) {c : M} (chart : x∈(extChartAt IM c).source)
    (rows : OriginalCriticalPacketRows (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (B:=B) (q:=q) (spray:=spray)
      pulse x angle frame chart) :
    let k : PaidMark n M lowerₚ upperₚ := (x,angle,pulse x)
    let co := originalStressCoordinates b chart
    let G := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
    let cols := SliceCoordinates.electedSliceColumn (f:=f) «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
      (materialRawDecode q) (fun y => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse y))
    let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun l => (cols l x).toLinearMap) angle
    let full := completePacketOperator (inventoryMeasuredRowNames «D») frame G R
    let A := originalReadingMatrix co full
    let gram := originalRegisteredMetricGram (g:=g) b x chart
    gram.PosDef ∧ (registeredUnitKernel A gram).Nonempty ∧
      (∀ v,v∈registeredUnitKernel A gram ↔
        (co.symm v∈G.ker ∧ co.symm v∈R.ker) ∧ stressMetricForm g x (co.symm v) (co.symm v)=1) ∧
      ∃ e : {Q : Old x // Q∈full.ker ∧ stressMetricForm g x Q Q=1} ≃ₜ registeredUnitKernel A gram,
        (∀ Q,(e Q).val=co Q.val) ∧ ∀ v,(e.symm v).val=co.symm v.val := by
  intro k co G cols R full A gram
  have dim : finrank ℝ A.mulVecLin.ker=n := rows.2.2.1
  have oldDim := (originalReadingMatrix_kernelEquiv co full).finrank_eq.symm.trans dim
  refine ⟨originalRegisteredMetricGram_positive (g:=g) b x chart,
    registeredUnitKernel_exists (g:=g) b x chart full (by rw [oldDim]; exact pos),?_,?_⟩
  · intro v
    have eq := registeredUnitKernel_mem co full (stressMetricCLM g x) v
    rw [show full.ker=G.ker⊓R.ker from packetStratumRows_ker (inventoryMeasuredRowNames «D») frame G R] at eq
    exact eq
  · exact ⟨registeredUnitKernelHomeomorph co full (stressMetricCLM g x),fun _ => rfl,fun _ => rfl⟩


/-- Forget the displayed matrices while retaining the finite signed rooms
and the entire terminal purchase of this same rotation. -/
theorem RegisteredPreferredGaussianProgram.to_preferred
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (imm : ∀ x,Function.Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (source : RegisteredPreferredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      chart charts imm) :
    PreferredMeasuredGaussianProgram (hh:=hh) (seed:=seed) (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
      (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (g:=g) (g₀:=g₀) (h₇:=h₇)
      (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
      (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields) (core:=core) (copies:=copies)
      (atlas:=atlas) (rawSmooth:=rawSmooth)
      (names:=inventoryMeasuredRowNames «D») (registeredMaterialTensor n) chart charts imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,_,menus⟩ := source
  exact ⟨E,V,B,opened,slab,smooth,norm,comparison,spray,q,hq,p,hp,regular,rot,
    unit,reads,pair,stable,signs,complex,menus⟩


end RegisteredMetricUnits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
