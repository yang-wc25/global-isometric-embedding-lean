import CriticalEmbedding.Coefficients.Shape.MixedCutoffDerivatives

noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] shapeElectionRelClosed
attribute [local instance] shapeElectionSqNorm
attribute [local instance] shapeElectionCompactAngle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] shapeElectionOldNorm
attribute [local instance] shapeElectionOldSpace
attribute [local instance] shapeElectionOldFinite
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
local notation "Nrm" => normalSpace (I := IM) f
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)
open CategoryTheory
open scoped Manifold
local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
attribute [local instance] shapeElectionSprayTorusChart
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
open SliceCoordinates DirectedMasterFunding Endpoint.InvoicePrimitives CriticalEmbedding.ThirdBatch07.TerminalMixedGram
local notation "ℓₑ" => sprayLabel n
open MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (electionRawDecode (n := n) q) y i
open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Qₑ" => ((n-2)*(n-1)/2)
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)
local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (electionRawDecode (n := n) q) pulse
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)) (u : M → (ReferenceAmbient n))
local notation "H₁ₑ" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁ₑ).family (n := n) A) A price η u
local notation "physicalₑ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ₑ ∧ (Th τ).install H₁ₑ=H₁ₑ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ₑ a x v w=(H₁ₑ).family a x v w)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : (OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u))
local notation "innerData" => electionWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialₑ" => referenceGraph u physicalHeight s
local notation "columnsₑ" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "validₑ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
local notation "αₑ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "stₑ" => realize (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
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
local notation "rowsₑ" => historyDebit (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
local notation "slopeₑ" => historySlope αₑ αp
local notation "carryₑ" => realize_carries innerData columnsₑ initialₑ width αₑ pulseWidth αp validₑ doors bCount
local notation "priorₑ" => stₑ bCount
local notation "speedₑ" => incomingPulseMark innerData columnsₑ initialₑ priorₑ validₑ carryₑ pulseWidth
local notation "timeₑ" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speedₑ x))
local notation "tableₑ" => Th timeₑ
local notation:max "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((tableₑ).residualGram H₁ₑ A x v w) +
  ∑ i∈(H₁ₑ).axes,formalTrigMean ((tableₑ).masterGram H₁ₑ A i x v w))
local notation "movesₑ" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (stₑ j).F)
local notation "errsₑ" => ActualMetricHistory.stageError movesₑ rowsₑ slopeₑ
local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width αₑ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)
local notation "ψₑ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => (speedₑ x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ₑ z m raw rawSmooth ε ψₑ
  tableₑ lastLift paidPhase paidStrength
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paidₑ" => criticalHistoryColumns «D» h₇ columnsₑ
local notation "preₑ" => historyMap (n := n) innerData paidₑ physicalₑ width αₑ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap tableₑ H₁ₑ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice preₑ terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)
attribute [local instance] shapeElectionElectionNormalComplete
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁ₑ
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pullₑ" i:arg => ((atlas.chart i).symm : Model → M)
local notation:max "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pullₑ i) ε ψₑ
  (terminalDebitChartData H₁ₑ (pullₑ i))
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ₑ z m raw ε ψₑ
  (pullₑ i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData tableₑ (pullₑ i)) (terminalDebitChartData H₁ₑ (pullₑ i))
    (fun y => lastLift ((pullₑ i) y)) id id (fun j => paidPhase j ∘ (pullₑ i)) (fun j => paidStrength j ∘ (pullₑ i))
    (preₑ ∘ (pullₑ i)) (startAt i win fund rad))
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entryₑ" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "gradeₑ" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entryₑ (entrySpec).1 (entrySpec).2.1
local notation:max "Prefix" a:arg => nativePrefixGramError innerData paidₑ physicalₑ width αₑ pulseWidth αp (atlas.chart a)
local notation:max "receiptₑ" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := electionRawDecode (n := n) q)
    (atlas := atlas) i gradeₑ U (fun _ => charge) hist c₀ c₁ held
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation:max "ordₑ" t:arg => (fun i : Fin bCount => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t
local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ordₑ t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => electionWindowRecipe («D» := «D») (raw := raw) (z := z)
  (m := m) (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "colₑ" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation:max "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φₑ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation:max "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "fractionₑ" => fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j)
local notation:max "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation:max "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

section SmoothWidthExchange

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

/- Spatial and width derivatives commute as complete multilinear maps on
the actual smooth material extension. Directional words are interchanged
using symmetry of the second derivative. -/



/-- Keep width directions and offset parameters jointly smooth, including
after specialization to width zero. -/
private theorem zero_width_derivative_smooth {X B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (j:ℕ) :
    ContDiff ℝ ∞ (fun x:X=>iteratedDeriv j (fun a=>f (a,x)) 0) := by
  let v:ℝ×X:=(1,0)
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>ℝ×X) B (fun _=>v)
  have eq (x:X) : iteratedDeriv j (fun a:ℝ=>f (a,x)) 0=ev (iteratedFDeriv ℝ j f (0,x)) := by
    have path : (fun a:ℝ=>f (a,x))=GlobalEmbedding.Offline.lineProfile f (0,x) v := by
      funext a
      change _=f ((0,x)+a•v)
      simp [v,Prod.smul_mk]
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv hf _ _ _ (by simp) 0]
    simp [ev]
  simp_rw [eq]
  exact ev.contDiff.comp ((hf.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).comp
    (contDiff_const.prodMk contDiff_id))

section FrozenGaussianCoefficients

open CriticalEmbedding.Endpoint GaussianPrimary



/-- Mixed price for a Taylor coefficient at one material point, tested
against fixed material directions. The material map is charged through
order q, including when the lattice requests a larger offset order. -/
theorem frozen_gaussian_mixed_coefficient {Z:Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (rate cap:ℝ) (positive:0<rate) (test:Fin n) (slot:(Model×Model)⊕Option Model)
    (q k b:ℕ) (param:Z→GroundParameterSpace n) (smooth:ContDiff ℝ ∞ param)
    (p:Z) (v:{s:ℝ//0<s}) (L:ℝ) (one:1≤L)
    (member:param p∈(groundParameterMenu n rate cap positive).parameters)
    (inner:∀ j,1≤j→j≤q→(v:ℝ)^j*‖iteratedFDeriv ℝ j param p‖≤L) :
    let menu:=groundParameterMenu n rate cap positive
    let F:=translatedPacketSlot menu slot
    let B:=groundParameterPrice rate cap positive 1 one_pos test slot (k+b+q) 0
    ∀y:Model,∀dir:Fin q→Z,
      (v:ℝ)^q*‖iteratedFDeriv ℝ b (fun t:Model=>iteratedFDeriv ℝ q
        (fun a:Z=>originalOffsetDifferential F k (param a,t)) p dir) y‖≤
        ((q.factorial:ℝ)*B*L^q)*(∏j,‖dir j‖)*Real.exp (-(rate/2)*‖y‖^2) := by
  intro menu F B y dir
  have full:ContDiff ℝ ∞ F:=by
    cases slot with
    | inl uv=>exact menu.fullSlot_smooth _ _
    | inr u=>exact (positionMassRead_price menu (groundParameterMenu_plateau _ _ _) test u 0).1
  let off:=originalOffsetDifferential F k
  let twice:=originalOffsetDifferential off b
  have first:ContDiff ℝ ∞ off:=originalOffsetDifferential_regular F full k
  have second:ContDiff ℝ ∞ twice:=originalOffsetDifferential_regular off first b
  let g:=fun z:Z×Model=>off (param z.1,z.2)
  have sg:ContDiff ℝ ∞ g:=first.comp ((smooth.comp contDiff_fst).prodMk contDiff_snd)
  have swap:=frozen_material_offset_exchange g sg p y q b dir
  change (v:ℝ)^q*‖iteratedFDeriv ℝ b (fun t=>iteratedFDeriv ℝ q (fun a=>g (a,t)) p dir) y‖≤_
  rw [swap]
  let slice:=fun a:GroundParameterSpace n=>twice (a,y)
  have sr:ContDiff ℝ ∞ slice:=second.comp (contDiff_id.prodMk contDiff_const)
  have point (j:ℕ) (hj:j≤q):‖iteratedFDeriv ℝ j slice (param p)‖≤B*Real.exp (-(rate/2)*‖y‖^2):=by
    let ins:=ContinuousLinearMap.inl ℝ (GroundParameterSpace n) Model
    have ni:‖ins‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun a=>by simp [ins])
    have add (a:GroundParameterSpace n):((0:GroundParameterSpace n),y)+ins a=(a,y):=by simp [ins]
    have eqn:=material_affine_slice_jet twice second ((0:GroundParameterSpace n),y) ins (param p) j
    simp only [add] at eqn
    change ‖iteratedFDeriv ℝ j (fun a=>twice (a,y)) (param p)‖≤_
    rw [eqn]
    have norm:=((iteratedFDeriv ℝ j twice (param p,y)).norm_compContinuousLinearMap_le (fun _:Fin j=>ins))
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at norm
    have mixed:=(originalOffsetDifferential_bound off first b j (param p,y)).trans
      (originalOffsetDifferential_bound F full k (b+j) (param p,y))
    exact (norm.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ni))).trans
      (mixed.trans (((ground_parameter_slot_prices rate cap positive 1 one_pos test slot (k+b+q) 0).choose_spec.2
        (param p) member y (k+(b+j)) (by omega)).1))
  have comp:=ground_composite_jet slice param p q q le_rfl sr smooth v.property one point inner
  have read:=(iteratedFDeriv ℝ q (slice∘param) p).le_opNorm dir
  change (v:ℝ)^q*‖iteratedFDeriv ℝ q (slice∘param) p dir‖≤_
  calc
    _ ≤ ((v:ℝ)^q*‖iteratedFDeriv ℝ q (slice∘param) p‖)*(∏j,‖dir j‖):=by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left read (pow_nonneg v.property.le _)
    _ ≤ _ := (mul_le_mul_of_nonneg_right comp (Finset.prod_nonneg (fun _ _=>norm_nonneg _))).trans_eq (by ring)


private theorem frozen_direction_expansion {Z:Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ Z] (q:ℕ)
    (T:Z [×q]→L[ℝ] B) (u:Z) :
    let basis:=Module.finBasis ℝ Z
    T (fun _=>u)=∑i:Fin q→Fin (Module.finrank ℝ Z),
      (∏j,basis.repr u (i j)) • T (fun j=>basis (i j)) := by
  classical
  intro basis
  have expand:=T.map_sum (fun (_:Fin q) j=>basis.repr u j • basis j)
  simpa only [basis.sum_repr,T.map_smul_univ] using expand

private def frozenDirectionPolynomial (q:ℕ)
    (i:Fin q→Fin (Module.finrank ℝ (ℝ×Model))) (z:ℝ×Model):ℝ :=
  ∏j,(Module.finBasis ℝ (ℝ×Model)).repr z (i j)

private theorem frozenDirectionPolynomial_smooth (q:ℕ)
    (i:Fin q→Fin (Module.finrank ℝ (ℝ×Model))) :
    ContDiff ℝ ∞ (frozenDirectionPolynomial (n:=n) q i) := by
  classical
  let b:=Module.finBasis ℝ (ℝ×Model)
  change ContDiff ℝ ∞ (fun z:ℝ×Model=>∏j,(b.coord (i j)).toContinuousLinearMap z)
  fun_prop

/-- The affine direction in the width track is (1,-y). After taking
any number of offset derivatives its q-fold coordinate product grows
at most like (1+‖y‖)^q, with a constant fixed before the Gaussian. -/
private theorem frozenDirectionPolynomial_price (q b:ℕ) :
    ∃P₀>0,∀(i:Fin q→Fin (Module.finrank ℝ (ℝ×Model))) (y:Model) (j:ℕ),j≤b →
      ‖iteratedFDeriv ℝ j (fun t:Model=>frozenDirectionPolynomial q i (1,-t)) y‖≤P₀*(1+‖y‖)^q := by
  classical
  let Z:=ℝ×Model
  let labels:=Fin q→Fin (Module.finrank ℝ Z)
  let basis:=Module.finBasis ℝ Z
  let K:=closedBall (0:Z) 1
  choose C bound using fun (i:labels) (j:Fin (b+1))=>(isCompact_closedBall (0:Z) 1).exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ j.val (frozenDirectionPolynomial q i))
    (((frozenDirectionPolynomial_smooth q i).iteratedFDeriv_right (m:=∞) (i:=j.val) (by simp)).continuous.continuousOn)
  let M₀:=1+∑p:labels×Fin (b+1),|C p.1 p.2|
  have mp:0<M₀:=by dsimp [M₀]; positivity
  refine ⟨M₀,mp,?_⟩
  intro i y j hj
  let P:=frozenDirectionPolynomial q i
  let a:=1+‖y‖
  have ha:1≤a:=by dsimp [a]; linarith [norm_nonneg y]
  have hp:0<a:=zero_lt_one.trans_le ha
  let e:Model→L[ℝ] Z:=-(ContinuousLinearMap.inr ℝ ℝ Model)
  have ne:‖e‖≤1:=by
    rw [show e=-(ContinuousLinearMap.inr ℝ ℝ Model) from rfl,norm_neg]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  let p:Z:=(1,-y)
  let c:Z:=a⁻¹ • p
  let L:=a⁻¹ • e
  have nL:‖L‖≤1:=by
    rw [show L=a⁻¹ • e from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (mul_le_mul_of_nonneg_right (by rw [inv_eq_one_div]; exact (div_le_one hp).mpr ha) (norm_nonneg _)).trans (by simpa using ne)
  have nc:c∈K:=by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    change a⁻¹*max ‖(1:ℝ)‖ ‖-y‖≤1
    rw [norm_one,norm_neg]
    calc
      _ ≤ a⁻¹*a:=mul_le_mul_of_nonneg_left (max_le ha (by dsimp [a];linarith)) (inv_nonneg.mpr hp.le)
      _=1:=inv_mul_cancel₀ hp.ne'
  have homo (z:Z):P (a•z)=a^q*P z:=by
    change (∏j,(basis.repr (a•z)) (i j))=a^q*∏j,basis.repr z (i j)
    simp [Finset.prod_mul_distrib]
  have identify (v:Model):P (1,-(y+v))=a^q • P (c+L v):=by
    have pe:a•(c+L v)=((1:ℝ),-(y+v)):=by
      dsimp only [c,L]
      rw [smul_add,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,
        ContinuousLinearMap.smul_apply,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
      ext <;> simp [e,p,add_comm]
    rw [←pe,homo,smul_eq_mul]
  have regP:=frozenDirectionPolynomial_smooth q i
  have reg:ContDiff ℝ ∞ (fun v:Model=>P (c+L v)):=regP.comp (contDiff_const.add L.contDiff)
  have hh:=iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=fun t:Model=>P (1,-t)) j y 0
  have atZero:iteratedFDeriv ℝ j (fun v:Model=>P (1,-(y+v))) 0=
      (a^q) • ((iteratedFDeriv ℝ j P c).compContinuousLinearMap (fun _=>L)) := by
    rw [show (fun v:Model=>P (1,-(y+v)))=(a^q) • (fun v:Model=>P (c+L v)) from funext identify,
      iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp))]
    simpa only [map_zero,add_zero] using congrArg (fun T:Model [×j]→L[ℝ] ℝ=>(a^q) • T)
      (material_affine_slice_jet P regP c L 0 j)
  rw [add_zero] at hh
  rw [←hh,atZero,norm_smul,Real.norm_of_nonneg (pow_nonneg hp.le _)]
  let j₀:Fin (b+1):=⟨j,by omega⟩
  have inc:=Finset.single_le_sum (f:=fun p:labels×Fin (b+1)=>|C p.1 p.2|)
    (fun p _=>abs_nonneg _) (Finset.mem_univ (i,j₀))
  have pp:‖iteratedFDeriv ℝ j P c‖≤M₀:=by
    apply (bound i j₀ c nc).trans
    exact (le_abs_self _).trans (inc.trans (by dsimp [M₀]; linarith))
  have contraction:‖(iteratedFDeriv ℝ j P c).compContinuousLinearMap (fun _=>L)‖≤M₀:=by
    apply ((iteratedFDeriv ℝ j P c).norm_compContinuousLinearMap_le (fun _:Fin j=>L)).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)).trans pp
  exact (mul_le_mul_of_nonneg_left contraction (pow_nonneg hp.le _)).trans_eq (mul_comm _ _)

private theorem frozen_constant_material_row_smooth {Z X B:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (g:Z×X→B) (sg:ContDiff ℝ ∞ g)
    (p:Z) (q:ℕ) (dirs:Fin q→Z) :
    ContDiff ℝ ∞ (fun y:X=>iteratedFDeriv ℝ q (fun u:Z=>g (u,y)) p dirs) := by
  let L:=ContinuousLinearMap.inl ℝ Z X
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin q=>Z×X) B (fun j=>L (dirs j))
  have row (y:X):iteratedFDeriv ℝ q (fun u:Z=>g (u,y)) p dirs=ev (iteratedFDeriv ℝ q g (p,y)):=by
    have pair (u:Z):((0:Z),y)+L u=(u,y):=by simp [L]
    simpa only [pair,ContinuousMultilinearMap.compContinuousLinearMap_apply] using
      congrArg (fun T:Z [×q]→L[ℝ] B=>T dirs) (material_affine_slice_jet g sg ((0:Z),y) L p q)
  simp_rw [row]
  exact ev.contDiff.comp ((sg.iteratedFDeriv_right (m:=∞) (i:=q) (by simp)).comp
    (contDiff_const.prodMk contDiff_id))

/-- Any requested lattice derivative of the genuine width coefficient.
At width zero the material point is z and the direction is (1,-y).
The early constant is independent of the material map and its scale;
only q derivatives of that map are used. -/
theorem frozen_gaussian_width_coefficient (rate cap:ℝ) (positive:0<rate) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ) :
    let F:=translatedPacketSlot (groundParameterMenu n rate cap positive) slot
    ∃C₁>0,∀(param:(ℝ×Model)→GroundParameterSpace n),ContDiff ℝ ∞ param →
      ∀z:Model,∀v:{s:ℝ//0<s},∀L:ℝ,1≤L→
      param (0,z)∈(groundParameterMenu n rate cap positive).parameters →
      (∀j,1≤j→j≤q→(v:ℝ)^j*‖iteratedFDeriv ℝ j param (0,z)‖≤L) →
      let coeff:=fun y:Model=>iteratedDeriv q (fun s:ℝ=>
        originalOffsetDifferential F k (param (s,z-s•y),y)) 0
      ContDiff ℝ ∞ coeff ∧ ∀y:Model,∀b≤N₁,(v:ℝ)^q*‖iteratedFDeriv ℝ b coeff y‖≤
        C₁*L^q*Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  intro F
  obtain ⟨A,hA,poly⟩:=frozenDirectionPolynomial_price (n:=n) q N₁
  let Z:=ℝ×Model
  let ix:=Fin (Module.finrank ℝ Z)
  let basis:=Module.finBasis ℝ Z
  let dirs:=fun (i:Fin q→ix) (j:Fin q)=>basis (i j)
  let cost:=fun (b:ℕ)=>groundParameterPrice rate cap positive 1 one_pos test slot (k+b+q) 0
  let maxCost:=1+∑b∈Finset.range (N₁+1),|cost b|
  let m:=1+∑i:Fin q→ix,∏j,‖dirs i j‖
  let T:ℝ:=1+∑b∈Finset.range (N₁+1),∑j∈Finset.range (b+1),(b.choose j:ℝ)
  let factor:ℝ:=(q.factorial:ℝ)*Real.exp (1+1/(2*(rate/2)))
  let C₁:=T*A*(q.factorial:ℝ)*maxCost*m*factor
  have mc:0<maxCost:=by dsimp [maxCost]; positivity
  have mm:0<m:=by dsimp [m]; positivity
  have tt:0<T:=by dsimp [T]; positivity
  have ff:0<factor:=by dsimp [factor]; positivity
  refine ⟨C₁,by dsimp [C₁]; positivity,?_⟩
  intro param sp z v L one member inner coeff
  have full:ContDiff ℝ ∞ F:=by
    cases slot with
    | inl uv=>exact (groundParameterMenu n rate cap positive).fullSlot_smooth _ _
    | inr u=>exact (positionMassRead_price _ (groundParameterMenu_plateau _ _ _) test u 0).1
  let g:=fun p:Z×Model=>originalOffsetDifferential F k (param p.1,p.2)
  have sg:ContDiff ℝ ∞ g:=(originalOffsetDifferential_regular F full k).comp ((sp.comp contDiff_fst).prodMk contDiff_snd)
  let u:=fun y:Model=>((1:ℝ),-y)
  let dirPoly:=fun (i:Fin q→ix) (y:Model)=>frozenDirectionPolynomial q i (u y)
  let ro:=fun (i:Fin q→ix) (y:Model)=>iteratedFDeriv ℝ q (fun a:Z=>g (a,y)) (0,z) (dirs i)
  let term:=fun (i:Fin q→ix) (y:Model)=>dirPoly i y • ro i y
  have ds (i:Fin q→ix):ContDiff ℝ ∞ (dirPoly i):=
    (frozenDirectionPolynomial_smooth q i).comp (contDiff_const.prodMk contDiff_id.neg)
  have rs (i:Fin q→ix):ContDiff ℝ ∞ (ro i):=frozen_constant_material_row_smooth g sg (0,z) q (dirs i)
  have ts (i:Fin q→ix):ContDiff ℝ ∞ (term i):=(ds i).smul (rs i)
  have same:coeff=fun y:Model=>∑i:Fin q→ix,term i y:=by
    funext y
    let G:=fun t:Z=>g (t,y)
    have reg:ContDiff ℝ ∞ G:=sg.comp (contDiff_id.prodMk contDiff_const)
    have path:(fun s:ℝ=>originalOffsetDifferential F k (param (s,z-s•y),y))=
        GlobalEmbedding.Offline.lineProfile G (0,z) (u y):=by
      funext s
      change _=originalOffsetDifferential F k (param ((0:ℝ)+s•1,z+s•(-y)),y)
      simp [sub_eq_add_neg,smul_neg]
    change iteratedDeriv q _ 0=_
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv reg _ _ _ (by simp) 0]
    simpa [term,dirPoly,ro,dirs,frozenDirectionPolynomial,G,g,u] using
      frozen_direction_expansion q (iteratedFDeriv ℝ q G (0,z)) (u y)
  rw [same]
  refine ⟨ContDiff.sum (fun i _=>ts i),?_⟩
  intro y b hb
  let weight:=(v:ℝ)^q
  let phi:=Real.exp (-(rate/2)*‖y‖^2)
  let out:=Real.exp (-(rate/4)*‖y‖^2)
  have absorb:(1+‖y‖)^q*phi≤factor*out:=by
    simpa only [phi,factor,out,show rate/2/2=rate/4 by ring] using
      absorb_gaussian_power q (half_pos positive) ‖y‖ (norm_nonneg _)
  have subCost {j:ℕ} (hj:j≤N₁):cost j≤maxCost:=by
    have inc:=Finset.single_le_sum (f:=fun j=>|cost j|) (fun _ _=>abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (le_abs_self _).trans (inc.trans (by dsimp [maxCost]; linarith))
  let mult:ℝ:=∑j∈Finset.range (b+1),(b.choose j:ℝ)
  have mt:mult≤T:=by
    have inc:=Finset.single_le_sum (f:=fun b=>∑j∈Finset.range (b+1),(b.choose j:ℝ))
      (fun _ _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
    exact inc.trans (by dsimp [T];linarith)
  have oneTerm (i:Fin q→ix):
      weight*‖iteratedFDeriv ℝ b (term i) y‖≤
        mult*A*(q.factorial:ℝ)*maxCost*(∏j,‖dirs i j‖)*factor*L^q*out:=by
    have leib:=norm_iteratedFDeriv_smul_le (ds i) (rs i) y (n:=b) (by simp)
    apply (mul_le_mul_of_nonneg_left leib (pow_nonneg v.property.le q)).trans
    rw [Finset.mul_sum]
    calc
      _≤∑j∈Finset.range (b+1),(b.choose j:ℝ)*
          (A*(q.factorial:ℝ)*maxCost*(∏j,‖dirs i j‖)*factor*L^q*out):=by
        apply Finset.sum_le_sum
        intro j hj
        have jj:=Finset.mem_range.mp hj
        have r₀:=frozen_gaussian_mixed_coefficient rate cap positive test slot q k (b-j) param sp
          (0,z) v L one member inner y (dirs i)
        have r₁:weight*‖iteratedFDeriv ℝ (b-j) (ro i) y‖≤
            ((q.factorial:ℝ)*maxCost*L^q)*(∏t,‖dirs i t‖)*phi:=by
          apply r₀.trans
          have zL:0≤L:=zero_le_one.trans one
          dsimp only [phi]
          gcongr
          exact subCost (by omega : b-j≤N₁)
        calc
          _=(b.choose j:ℝ)*(‖iteratedFDeriv ℝ j (dirPoly i) y‖*
              (weight*‖iteratedFDeriv ℝ (b-j) (ro i) y‖)):=by ring
          _≤(b.choose j:ℝ)*((A*(1+‖y‖)^q)*(((q.factorial:ℝ)*maxCost*L^q)*(∏t,‖dirs i t‖)*phi)):=
            mul_le_mul_of_nonneg_left (mul_le_mul (poly i y j (by omega)) r₁
              (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (by positivity)) (by positivity)
          _=(b.choose j:ℝ)*(A*(q.factorial:ℝ)*maxCost*(∏t,‖dirs i t‖)*L^q)*
              ((1+‖y‖)^q*phi):=by ring
          _≤_ := (mul_le_mul_of_nonneg_left absorb (by have zL:0≤L:=zero_le_one.trans one; positivity)).trans_eq (by ring)
      _ = _ := by rw [←Finset.sum_mul];dsimp [mult];ring
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>(ts i).contDiffAt.of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _=>oneTerm i)).trans
  have mass: (∑i:Fin q→ix,∏j,‖dirs i j‖)≤m:=by dsimp [m];linarith
  have zL:0≤L:=zero_le_one.trans one
  calc
    _ = mult*A*(q.factorial:ℝ)*maxCost*(∑i:Fin q→ix,∏j,‖dirs i j‖)*factor*L^q*out:=by
      simp only [Finset.mul_sum,Finset.sum_mul]
    _ ≤ _ := by dsimp [C₁,out];gcongr


/-- The complete derivative of the cutoff-free packet coefficient
after integrating over its original compact Haar law. The integer
order of the offset quadrature does not enter the material budget. -/
theorem original_frozen_haar_coefficient {Ω:Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
    (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (rate cap:ℝ) (positive:0<rate) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ) :
    let C₁:=(frozen_gaussian_width_coefficient rate cap positive test slot q k N₁).choose
    ∀A:GrowingPrimaryMenu (Fin 1) (Ω×(ℝ×Model)) n,
      A.cutoff=(groundParameterMenu n rate cap positive).cutoff →
      A.coordinate=(groundParameterMenu n rate cap positive).coordinate →
      A.grade=(groundParameterMenu n rate cap positive).grade →
      A.powers=(groundParameterMenu n rate cap positive).powers →
      ∀z:Model,∀v:{s:ℝ//0<s},∀gain L:ℝ,0<gain→1≤L →
        let par:=fun w:Ω×(ℝ×Model)=>normalizedGroundParameter gain (A.mark w)
        (∀θ∈Kθ,par (θ,(0,z))∈(groundParameterMenu n rate cap positive).parameters) →
        (∀θ∈Kθ,∀j≤q,(v:ℝ)^j*‖iteratedFDeriv ℝ j par (θ,(0,z))‖≤L) →
        let coeff:=fun y:Model=>iteratedDeriv q (frozenSlotTrack μ (translatedPacketSlot A slot) k z y) 0
        ContDiff ℝ ∞ coeff ∧ ∀b≤N₁,∀y:Model,(v:ℝ)^q*‖iteratedFDeriv ℝ b coeff y‖≤
          gain*μ.real univ*C₁*L^q*Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  intro C₁
  have priced:=(frozen_gaussian_width_coefficient rate cap positive test slot q k N₁).choose_spec.2
  intro A cut coords grades powers z v gain L hg hl par member paid coeff
  let F:=translatedPacketSlot (groundParameterMenu n rate cap positive) slot
  let src:=translatedPacketSlot A slot
  have sp:ContDiff ℝ ∞ par:=normalized_parameter_smooth A.mark A.smoothMark gain
  have sF:ContDiff ℝ ∞ F:=by
    cases slot with
    | inl uv=>exact (groundParameterMenu n rate cap positive).fullSlot_smooth _ _
    | inr u=>exact (positionMassRead_price _ (groundParameterMenu_plateau _ _ _) test u 0).1
  have ident (p:Ω×(ℝ×Model)) (y:Model):src (p,y)=gain • F (par p,y):=by
    simpa only [cut_slot_at_zero A test slot,cut_slot_at_zero _ test slot] using
      ground_parameter_cut_slot A rate cap positive gain hg cut coords grades powers test slot 0 p y
  have ssrc:ContDiff ℝ ∞ src:=by
    have all:src=gain • (fun w:(Ω×(ℝ×Model))×Model=>F (par w.1,w.2)):=funext (fun w=>ident w.1 w.2)
    rw [all]
    exact (sF.comp ((sp.comp contDiff_fst).prodMk contDiff_snd)).const_smul _
  let off:=originalOffsetDifferential F k
  let field:=fun (p:Ω×Model) (s:ℝ)=>off (par (p.1,(s,z-s•p.2)),p.2)
  let frozen:=fun p:Ω×Model=>iteratedDeriv q (field p) 0
  have sf:ContDiff ℝ ∞ (fun w:ℝ×(Ω×Model)=>field w.2 w.1):=by
    apply (originalOffsetDifferential_regular F sF k).comp
    dsimp only [field]
    exact (sp.comp (show ContDiff ℝ ∞ (fun w:ℝ×(Ω×Model)=>(w.2.1,(w.1,z-w.1•w.2.2))) by fun_prop)).prodMk
      (contDiff_snd.comp contDiff_snd)
  have sr:ContDiff ℝ ∞ frozen:=zero_width_derivative_smooth _ sf q
  have fiber (θ:Ω) (s:ℝ) (y:Model):packetFrozenJet k src ((θ,(s,z-s•y)),y)=gain • field (θ,y) s:=by
    rw [←packetFrozenJet_read k src ssrc,show (fun u:Model=>src ((θ,(s,z-s•y)),u))=
      gain • (fun u:Model=>F (par (θ,(s,z-s•y)),u)) from funext (ident _),
      iteratedFDeriv_const_smul_apply' ((sF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp))]
    rfl
  have transfer:coeff=gain • (fun y:Model=>∫θ:Kθ,frozen (θ.val,y) ∂μ):=by
    funext y
    have trk:frozenSlotTrack μ src k z y=gain • (fun s:ℝ=>∫θ:Kθ,field (θ.val,y) s ∂μ):=by
      funext s
      simp only [frozenSlotTrack,fiber,integral_smul,Pi.smul_apply]
    let jF:=fun t:Ω×ℝ=>field (t.1,y) t.2
    have sj:ContDiff ℝ ∞ jF:=sf.comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))
    change iteratedDeriv q (frozenSlotTrack μ src k z y) 0=_
    let mean:=fun s:ℝ=>∫θ:Kθ,jF (θ.val,s) ∂μ
    have sm:ContDiff ℝ ∞ mean:=angularIntegral_smooth _ _ continuous_subtype_val _ sj
    rw [trk]
    change iteratedDeriv q (gain • mean) 0=_
    rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_smul_apply' (sm.contDiffAt.of_le (by simp)),
      ContinuousMultilinearMap.smul_apply]
    exact congrArg (gain • ·) (by simpa only [iteratedDeriv_eq_iteratedFDeriv] using compactAngle_deriv μ ((↑):Kθ→Ω) continuous_subtype_val jF sj q 0)
  rw [transfer]
  have sm:ContDiff ℝ ∞ (fun y:Model=>∫θ:Kθ,frozen (θ.val,y) ∂μ):=
    angularIntegral_smooth _ _ continuous_subtype_val _ sr
  refine ⟨sm.const_smul _,?_⟩
  intro b hb y
  rw [iteratedFDeriv_const_smul_apply' (sm.contDiffAt.of_le (by simp)),norm_smul,Real.norm_of_nonneg hg.le]
  let H:=fun θ:Kθ=>iteratedFDeriv ℝ b (fun t:Model=>frozen (θ.val,t)) y
  have averaged:iteratedFDeriv ℝ b (fun y:Model=>∫θ:Kθ,frozen (θ.val,y) ∂μ) y=∫θ:Kθ,H θ ∂μ:=by
    let obs:NativeMeanObservation ↥Kθ Model ((Model [×k]→L[ℝ] ℝ)) b :=
      { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
        field:=fun θ t=>frozen (θ.val,t)
        regular:=fun θ=>(sr.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
        joint:=by
          intro l _
          exact (((originalOffsetDifferential_regular frozen sr l).continuous.comp
            ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).continuousOn) }
    exact obs.mean_jet μ b le_rfl (mem_univ y)
  rw [averaged]
  let bound:=C₁*L^q*Real.exp (-(rate/4)*‖y‖^2)
  have pos:0<(v:ℝ)^q:=pow_pos v.property _
  have point (θ:↥Kθ):‖H θ‖≤bound/(v:ℝ)^q:=by
    let g:=fun w:ℝ×Model=>par (θ.val,w)
    have ss:ContDiff ℝ ∞ g:=sp.comp (contDiff_const.prodMk contDiff_id)
    have inner (l:ℕ) (_hl:1≤l) (lh:l≤q):(v:ℝ)^l*‖iteratedFDeriv ℝ l g (0,z)‖≤L:=
      (mul_le_mul_of_nonneg_left (by simpa only [norm_iteratedFDeriv_zero,Nat.add_zero,originalOffsetDifferential] using
        (originalOffsetDifferential_bound par sp l 0 (θ.val,(0,z)))) (pow_nonneg v.property.le l)).trans
          (paid θ.val θ.property l lh)
    have right:=(priced g ss z v L hl (member θ.val θ.property) inner).2 y b hb
    exact (le_div_iff₀ pos).mpr (by simpa only [mul_comm _ ((v:ℝ)^q)] using right)
  have avg:=norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ point)
  calc
    _ ≤ (v:ℝ)^q*(gain*((bound/(v:ℝ)^q)*μ.real univ)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left avg hg.le) pos.le
    _ = _ := by dsimp [bound];field_simp [pos.ne'];ring

/-- Apply the native translated-lattice rule to a complete tensor
coefficient. Its Gaussian jet bounds construct the actual Schwartz map. -/
theorem frozen_gaussian_grid {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (rate:ℝ) (positive:0<rate) (N:ℕ) (f:Model→B) (reg:ContDiff ℝ ∞ f)
    (fee:ℕ→ℝ) (nn:∀k,0≤fee k)
    (paid:∀k:ℕ,∀y:Model,‖iteratedFDeriv ℝ k f y‖≤fee k*Real.exp (-rate*‖y‖^2)) :
    let C₁:=(exists_translated_lattice_quadrature_bound_banach n N).choose
    ∀mesh:ℝ,0<mesh→mesh≤1→∀shift:Model,
      ‖mesh^n • (∑'m:Fin n→ℤ,f (shift+mesh • nativeIntegerPoint m))-∫y:Model,f y‖≤
        C₁*mesh^N*(∑l∈Finset.range (N+n+1+1),fee l)*∫y:Model,Real.exp (-rate*‖y‖^2) := by
  intro C₁ mesh hmesh small shift
  let sch:SchwartzMap Model B:=
    { toFun:=f, smooth':=reg
      decay':=by
        intro k j
        let P:ℝ:=(k.factorial:ℝ)*Real.exp (1+1/(2*rate))
        refine ⟨fee j*P,?_⟩
        intro y
        have absb:=absorb_gaussian_power k positive ‖y‖ (norm_nonneg _)
        have unit:Real.exp (-(rate/2)*‖y‖^2)≤1:=Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        have pow:‖y‖^k≤(1+‖y‖)^k:=pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
        calc
          _≤(1+‖y‖)^k*(fee j*Real.exp (-rate*‖y‖^2)):=
            mul_le_mul pow (paid j y) (norm_nonneg _) (by positivity)
          _=fee j*((1+‖y‖)^k*Real.exp (-rate*‖y‖^2)):=by ring
          _≤fee j*(P*Real.exp (-(rate/2)*‖y‖^2)):=mul_le_mul_of_nonneg_left absb (nn j)
          _≤_:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by dsimp [P];positivity) unit) (nn j) }
  have actual:=(exists_translated_lattice_quadrature_bound_banach n N).choose_spec.2 B sch mesh shift hmesh small
  have ints (l:ℕ): (∫y:Model,‖iteratedFDeriv ℝ l f y‖)≤fee l*∫y:Model,Real.exp (-rate*‖y‖^2):=by
    have integrable:Integrable (fun y:Model=>fee l*Real.exp (-rate*‖y‖^2)):=
      (integrable_floor_gaussian n positive).const_mul _
    have cont:Continuous (fun y:Model=>‖iteratedFDeriv ℝ l f y‖):=
      (reg.iteratedFDeriv_right (m:=∞) (i:=l) (by simp)).continuous.norm
    have first:Integrable (fun y:Model=>‖iteratedFDeriv ℝ l f y‖):=
      integrable.mono' cont.aestronglyMeasurable (ae_of_all _ fun y=>by simpa using paid l y)
    simpa only [integral_const_mul] using integral_mono first integrable (paid l)
  apply actual.trans
  rw [mul_assoc (C₁*mesh^N),Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _=>ints l))
    (mul_nonneg ((exists_translated_lattice_quadrature_bound_banach n N).choose_spec.1.le) (pow_nonneg hmesh.le _))


end FrozenGaussianCoefficients


private theorem smooth_width_spatial_exchange {X:Type} {B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (g:ℝ×X→B) (sg:ContDiff ℝ ∞ g) (j k:ℕ) (z:X) :
    iteratedDeriv j (fun a:ℝ=>iteratedFDeriv ℝ k (fun x:X=>g (a,x)) z) 0 =
      iteratedFDeriv ℝ k (fun x:X=>iteratedDeriv j (fun a:ℝ=>g (a,x)) 0) z := by
  let p₀:ℝ×X:=(0,z)
  let I:=ContinuousLinearMap.inl ℝ ℝ X
  let J:=ContinuousLinearMap.inr ℝ ℝ X
  let Q:=fun (a:ℝ) (x:X)=>g (a,x)
  let H:=fun x:X=>iteratedDeriv j (fun a=>Q a x) 0
  have hMx:=material_mixed_slices isOpen_univ g sg.contDiffOn (p:=p₀) (mem_univ _) I J j k (fun _=>1)
  have inWX (a : ℝ) (b : X) : p₀ + I a + J b = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have inXW (b : X) (a : ℝ) : p₀ + J b + I a = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have lf : (fun a : ℝ ↦ iteratedFDeriv ℝ k (fun b : X ↦ g (p₀+I a+J b)) 0) =
      (fun a ↦ iteratedFDeriv ℝ k (Q a) z) := by
    funext a
    simp only [inWX]
    exact (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := Q a) k z 0).trans
      (congrArg (iteratedFDeriv ℝ k (Q a)) (add_zero z))
  have rf : (fun b : X ↦ iteratedFDeriv ℝ j (fun a : ℝ ↦ g (p₀+J b+I a)) 0 (fun _ ↦ 1)) =
      (fun b : X ↦ H (z+b)) := by
    funext b
    simp only [inXW,H,Q,iteratedDeriv_eq_iteratedFDeriv]
  rw [lf,rf,iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := H) k z 0,add_zero] at hMx

  simpa only [H,Q,iteratedDeriv_eq_iteratedFDeriv] using hMx

/-- A genuine smooth width polynomial has spatial derivative equal to
the width polynomial of the complete spatial derivative. -/
private theorem spatial_jet_width_polynomial {X:Type} {B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (q k:ℕ) (d:ℝ) (z:X) :
    iteratedFDeriv ℝ k (fun x:X=>materialTaylorPolynomial q (fun s:ℝ=>f (s,x)) d) z =
      materialTaylorPolynomial q (fun s:ℝ=>iteratedFDeriv ℝ k (fun x:X=>f (s,x)) z) d := by
  let term (j:ℕ) (x:X):=(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (fun s:ℝ=>f (s,x)) 0
  have eq : (fun x:X=>materialTaylorPolynomial q (fun s:ℝ=>f (s,x)) d)=
      ∑j∈Finset.range (q+1),term j := by funext x; simp [materialTaylorPolynomial,term,Finset.sum_apply]
  have reg (j:ℕ) : ContDiff ℝ ∞ (term j):=(zero_width_derivative_smooth f hf j).const_smul _
  rw [eq,iteratedFDeriv_sum_apply (fun j _=>(reg j).contDiffAt.of_le (by simp))]
  unfold materialTaylorPolynomial
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  rw [iteratedFDeriv_const_smul_apply' ((zero_width_derivative_smooth f hf j).contDiffAt.of_le (by simp)),
    ←smooth_width_spatial_exchange f hf j k z]

end SmoothWidthExchange


section IntegratedObservationRemainder

open CriticalEmbedding.Convergence.Smoothing
open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

private theorem moving_joint_smooth (a:I) (E₁:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) :
    ContDiff ℝ ∞ (fun w:ℝ×(Model×Model)=>movingAngularSlot G a E₁ slot w.2.1 w.2.2 w.1) := by
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  have reg:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr v => exact (positionMassRead_price menu (G.menu a).plateau test v 0).1
  exact (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ reg).comp
    (show ContDiff ℝ ∞ (fun w:ℝ×(Model×Model)=>((w.1,w.2.1-w.1•w.2.2),w.2.2)) by fun_prop)

private theorem moving_cut_joint_smooth (a:I) (E₁:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (d ρ:ℝ) :
    ContDiff ℝ ∞ (fun w:Model×Model=>movingCutAngularSlot G a E₁ slot d ρ w.1 w.2) := by
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  exact (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _
    (cutTranslatedPacketSlot_regular (originalPositionMenu G a E₁) test slot ρ)).comp
    (show ContDiff ℝ ∞ (fun w:Model×Model=>((d,w.1-d•w.2),w.2)) by fun_prop)

private theorem joint_width_polynomial_smooth {X B:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f:ℝ×X→B) (hf:ContDiff ℝ ∞ f) (q:ℕ) (d:ℝ) :
    ContDiff ℝ ∞ (fun x:X=>materialTaylorPolynomial q (fun a:ℝ=>f (a,x)) d) :=
  ContDiff.sum (s:=Finset.range (q+1)) fun j _=>(zero_width_derivative_smooth f hf j).const_smul _

private theorem offset_partial_measurable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X×Model→ℝ) (sf:ContDiff ℝ ∞ f) (k:ℕ) (x:X) :
    AEStronglyMeasurable (fun y:Model=>iteratedFDeriv ℝ k (fun z:X=>f (z,y)) x) volume := by
  let L:=ContinuousLinearMap.inl ℝ X Model
  let pull : ((X×Model) [×k]→L[ℝ] ℝ)→L[ℝ](X [×k]→L[ℝ] ℝ):=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin k=>L)
  have eq (y:Model) : iteratedFDeriv ℝ k (fun z:X=>f (z,y)) x=pull (iteratedFDeriv ℝ k f (x,y)) := by
    have pair (z:X) : ((0:X),y)+L z=(z,y):=by simp [L]
    simpa only [pair] using material_affine_slice_jet f sf ((0:X),y) L x k
  simp_rw [eq]
  exact (pull.continuous.comp ((sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).continuous.comp
    (continuous_const.prodMk continuous_id))).aestronglyMeasurable

/-- All observed jets of the positive-width continuum Gaussian minus
its signed Taylor table. The finite sum contains the actual width
derivatives at zero of the original moving angle integral. The price
is bought before the width and applies to every point of the same
open half-ball. -/
private theorem offset_integral_finite_regular {O:Set Model} {f:Model→Model→ℝ} {l:ℕ}
    (R:MaterialIntegralRows l ⟨1,one_pos⟩ O volume f) :
    ContDiffOn ℝ l (fun x:Model=>∫y:Model,f y x) O := by
  let op:=R.openDomain
  let mean:=fun x:Model=>∫y:Model,f y x
  let g:=fun (j:ℕ) (x:Model)=>∫y:Model,iteratedFDeriv ℝ j (f y) x
  have germ (j : ℕ) (hj : j ≤ l) (x : Model) (hx : x ∈ O) :
      iteratedFDerivWithin ℝ j mean O =ᶠ[𝓝 x] g j :=
    (op.mem_nhds hx).mono fun w hw ↦ ((iteratedFDerivWithin_of_isOpen j op) hw).trans (R.integral_jet hj hw)
  have finiteReg : ContDiffOn ℝ l mean O := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn op.uniqueDiffOn).2
    constructor
    · intro j hj x hx
      have cont : ContinuousAt (g j) x :=
        tendsto_integral_filter_of_dominated_convergence (R.envelope j)
          ((op.mem_nhds hx).mono fun w hw ↦ R.measurable j hj w hw)
          ((op.mem_nhds hx).mono fun w hw ↦ (R.bound j hj).mono fun y hy ↦ by
            simpa only [one_pow,one_mul] using hy w hw)
          (R.integrable j hj) (R.regular.mono fun y hy ↦
            ((hy.contDiffAt (op.mem_nhds hx)).continuousAt_iteratedFDeriv (k:=j) (by simp)))
      exact (cont.congr_of_eventuallyEq (germ j hj x hx)).continuousWithinAt
    · intro j hj x hx
      have next : j+1 ≤ l := hj
      let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ Model) ℝ
      have diff : HasFDerivAt (g j) (∫ y, fderiv ℝ (iteratedFDeriv ℝ j (f y)) x ∂volume) x := by
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume) (s:=O) (bound:=R.envelope (j+1)) (op.mem_nhds hx)
        · exact (op.mem_nhds hx).mono fun w hw ↦ R.measurable j hj.le w hw
        · exact R.jet_integrable hj.le hx
        · exact c.continuous.comp_aestronglyMeasurable (R.measurable (j+1) next x hx)
        · filter_upwards [R.bound (j+1) next] with y hy
          intro w hw
          simpa only [norm_fderiv_iteratedFDeriv,one_pow,one_mul] using hy w hw
        · exact R.integrable _ next
        · filter_upwards [R.regular] with y hy
          intro w hw
          exact ((hy.contDiffAt (op.mem_nhds hw)).differentiableAt_iteratedFDeriv (by simp)).hasFDerivAt
      exact (diff.congr_of_eventuallyEq (germ j hj.le x hx)).differentiableAt.differentiableWithinAt

  exact finiteReg

/-- At a nonzero physical radius the outer integral has compact support.
The angular integration uses the same mark at every translated center. -/
theorem moving_cut_integrable_at_radius (a:I) (row:G.Coefficients a t) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (z:Model) (d ρ:ℝ) (positive:0<ρ) :
    Integrable (movingCutAngularSlot G a row slot d ρ z) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a row
  let read:=movingCutAngularSlot G a row slot d ρ z
  have smooth:=cutTranslatedPacketSlot_regular menu test slot ρ
  have continuousRead:Continuous read :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ smooth).continuous.comp
      (show Continuous (fun y:Model=>((d,z-d•y),y)) by fun_prop)
  let K:=(fun y:Model=>ρ⁻¹•y) '' tsupport (G.menu a).cutoff
  have compactK:IsCompact K:=(G.menu a).compactCutoff.image (continuous_const.smul continuous_id)
  have included:Function.support read⊆K:=by
    intro y hy
    have hit:ρ•y∈tsupport (G.menu a).cutoff:=by
      by_contra off
      apply hy
      change (∫θ:Kθ,cutTranslatedPacketSlot menu slot ρ ((θ.val,(d,z-d•y)),y) ∂G.law₀)=0
      have zero (θ:Kθ):cutTranslatedPacketSlot menu slot ρ ((θ.val,(d,z-d•y)),y)=0:=
        cutTranslatedPacketSlot_off menu test slot off
      simp only [zero,integral_zero]
    exact ⟨ρ•y,hit,by simp [smul_smul,positive.ne']⟩
  exact continuousRead.integrable_of_hasCompactSupport
    (compactK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal included compactK.isClosed))


/-- Positive Taylor coefficients require exactly their own number of
width derivatives, also after the outer spatial integral. Both
derivative directions retain the original observation length. -/
theorem integrated_width_coefficient_price (a:I) (E₁:G.Coefficients a t)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (rate B:ℝ) (positive:0<rate) (posB:0<B)
    (paid:∀θ∈Kθ,∀z∈O,∀y:Model,∀k≤J+l,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,((0:ℝ),z)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2)) :
    let field:=fun z:Model=>((l.factorial:ℝ)⁻¹*(∫y:Model,iteratedDeriv l (movingAngularSlot G a E₁ slot z y) 0))
    let fee:=(1+G.law₀.real univ)*B*Real.exp (1+1/rate)*
      ∫y:Model,Real.exp (-(rate/4)*‖y‖^2)
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field (fee/(v:ℝ)^l) := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro field fee
  let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
  have sr:ContDiff ℝ ∞ read:=by cases slot with
    | inl uv=>exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir=>exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  let moving:=fun p:ℝ×(Model×Model)=>movingAngularSlot G a E₁ slot p.2.1 p.2.2 p.1
  let coeff:=fun p:Model×Model=>iteratedDeriv l (fun s:ℝ=>moving (s,p)) 0
  have sm:ContDiff ℝ ∞ moving:=moving_joint_smooth G a E₁ test slot
  have reg:ContDiff ℝ ∞ coeff:=zero_width_derivative_smooth moving sm l
  let env:=fun y:Model=>(1+G.law₀.real univ)*B*((l.factorial:ℝ)*Real.exp (1+1/rate))*
    Real.exp (-(rate/4)*‖y‖^2)
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have envPos (y:Model):0≤env y:=by dsimp [env]; positivity
  have intEnv:Integrable env:=(integrable_floor_gaussian n (by linarith:0<rate/4)).const_mul _
  have point (k:ℕ) (hk:k≤J) (y z:Model) (hz:z∈O):
      ‖iteratedFDeriv ℝ k (fun x=>coeff (x,y)) z‖≤((v:ℝ)^(k+l))⁻¹*env y:=by
    let fy:=fun p:ℝ×Model=>moving (p.1,(p.2,y))
    have sf:ContDiff ℝ ∞ fy:=sm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have exchange:=smooth_width_spatial_exchange fy sf l k z
    change iteratedDeriv l (movingSlotSpatialJet G a E₁ slot k z y) 0=
      iteratedFDeriv ℝ k (fun x=>coeff (x,y)) z at exchange
    rw [←exchange]
    let jet:=packetCenterJet k read
    have sj:ContDiff ℝ ∞ jet:=packetCenterJet_smooth k sr
    have equal:movingSlotSpatialJet G a E₁ slot k z y=
        (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀):=
      funext fun s=>angular_packetCenterJet G.law₀ G.compactAngle k read sr s y z
    rw [equal]
    let amount:=B/(v:ℝ)^(k+l)
    have amountPos:0<amount:=div_pos posB (pow_pos v.property _)
    have input:∀θ∈Kθ,∀s:ℝ,|s|≤0→∀x∈O,∀y:Model,∀b≤l,
        ‖iteratedFDeriv ℝ b jet ((θ,(s,x)),y)‖≤amount*Real.exp (-(rate/2)*‖y‖^2):=by
      intro θ hθ s hs x hx y b hb
      have eqs:s=0:=abs_eq_zero.mp (le_antisymm hs (abs_nonneg _))
      subst s
      apply (packetCenterJet_mixed_bound k b read sr _).trans
      have down: (v:ℝ)^(k+l)≤(v:ℝ)^(k+b):=
        pow_le_pow_of_le_one v.property.le small (Nat.add_le_add_left hb k)
      have enough: k+b≤J+l:=Nat.add_le_add hk hb
      have bound:=(mul_le_mul_of_nonneg_right down (norm_nonneg
        (iteratedFDeriv ℝ (k+b) read ((θ,((0:ℝ),x)),y)))).trans (paid θ hθ x hx y _ enough)
      have div:‖iteratedFDeriv ℝ (k+b) read ((θ,((0:ℝ),x)),y)‖≤
          (B*Real.exp (-(rate/2)*‖y‖^2))/(v:ℝ)^(k+l):=
        (le_div_iff₀ (pow_pos v.property (k+l))).2 (by simpa only [mul_comm] using bound)
      exact div.trans_eq (by dsimp [amount]; ring)
    let «hλ»:0<rate/2:=half_pos positive
    have result:=(angular_translated_line_price_fixed G.law₀ G.compactAngle jet sj O «hλ» amountPos l input).2.2
      z y 0 (by simp) (by simpa using hz) l le_rfl
    calc
      _ ≤ _ :=result
      _ = _ :=by
        dsimp only [amount,env]
        rw [show 2*(rate/2)=rate by ring,show rate/2/2=rate/4 by ring]
        ring
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y z:Model=>coeff (z,y)) :=
    { openDomain:=openO
      regular:=ae_of_all _ (fun y=>(reg.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun k _ z _=>offset_partial_measurable coeff reg k z
      envelope:=fun k y=>((v:ℝ)^(k+l))⁻¹*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property.le _)) (envPos y))
      integrable:=fun k _=>intEnv.const_mul _
      bound:=fun k hk=>ae_of_all _ (fun y z hz=>by simpa using point k hk y z hz) }
  let mean:=fun z:Model=>∫y:Model,coeff (z,y)
  have rm:ContDiffOn ℝ J mean O:=offset_integral_finite_regular rows
  have it:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg (fun y=>(Real.exp_pos _).le)
  have fn:0≤fee:=by dsimp [fee]; positivity
  refine ⟨contDiffOn_const.mul rm,div_nonneg fn (pow_nonneg v.property.le _),?_⟩
  intro k hk z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k ((l.factorial:ℝ)⁻¹ • mean) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((rm.contDiffAt (openO.mem_nhds hz)).of_le (by exact_mod_cast hk)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),rows.integral_jet hk hz]
  have bound:=norm_integral_le_of_norm_le (intEnv.const_mul (((v:ℝ)^(k+l))⁻¹))
    (ae_of_all _ (fun y=>point k hk y z hz))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
    (inv_nonneg.mpr (Nat.cast_nonneg _))) (pow_nonneg v.property.le _)).trans_eq
  dsimp only [env,fee]
  simp only [integral_const_mul,pow_add]
  field_simp [v.property.ne',show (l.factorial:ℝ)≠0 by positivity] <;> ring

/-- Differentiation and integration at the prescribed width keep the same
weighted multilinear estimate and the full Gaussian mass on the offset space. -/
theorem material_integrated_error_from_envelope (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ)
    (v:{s:ℝ//0<s}) (d:ℝ) (positive:0<d) (env:Model→ℝ) (env_pos:∀y,0≤env y) (env_int:Integrable env)
    (bound:∀k≤J,∀z∈closedBall c (r/2),∀y:Model,
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤env y) :
    let f:=fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
      ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)
    ContDiffOn ℝ J f (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,(v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤∫y:Model,env y := by
  classical
  intro f
  obtain ⟨η₀,h₀,_,_,scalar⟩:=power_integrated_spatial_remainder G ν hν small a E₁ c hr inside
  let read:=movingAngularSlot G a E₁ slot
  let cut:=movingCutAngularSlot G a E₁ slot d (d^ν)
  let joint:=fun p:ℝ×(Model×Model)=>read p.2.1 p.2.2 p.1
  let poly:=fun x y:Model=>materialTaylorPolynomial q (read x y) d
  let err:=fun p:Model×Model=>cut p.1 p.2-poly p.1 p.2
  let O:=ball c (r/2)
  have hcut:=moving_cut_joint_smooth G a E₁ test slot d (d^ν)
  have hjoint : ContDiff ℝ ∞ joint:=moving_joint_smooth G a E₁ test slot
  have hpoly : ContDiff ℝ ∞ (fun p:Model×Model=>poly p.1 p.2):=joint_width_polynomial_smooth joint hjoint q d
  have herr : ContDiff ℝ ∞ err:=hcut.sub hpoly
  have point (i:ℕ) (hi:i≤J) (y x:Model) (hx:x∈O) :
      ‖iteratedFDeriv ℝ i (fun u:Model=>err (u,y)) x‖≤((v:ℝ)^i)⁻¹*env y := by
    let fy:=fun w:ℝ×Model=>joint (w.1,(w.2,y))
    have sf : ContDiff ℝ ∞ fy:=hjoint.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have regC : ContDiff ℝ ∞ (fun u:Model=>cut u y):=hcut.comp (contDiff_id.prodMk contDiff_const)
    have regP : ContDiff ℝ ∞ (fun u:Model=>poly u y):=hpoly.comp (contDiff_id.prodMk contDiff_const)
    change ‖iteratedFDeriv ℝ i ((fun u:Model=>cut u y)-(fun u:Model=>poly u y)) x‖≤_
    rw [iteratedFDeriv_sub_apply (regC.contDiffAt.of_le (by simp)) (regP.contDiffAt.of_le (by simp))]
    rw [show iteratedFDeriv ℝ i (fun u:Model=>poly u y) x =
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot i x y) d from
      spatial_jet_width_polynomial fy sf q i d x]
    rw [mul_comm (((v:ℝ)^i)⁻¹) (env y),←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos v.property i)).mpr
    rw [mul_comm]
    exact bound i hi x (ball_subset_closedBall hx) y
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y x:Model=>err (x,y)) :=
    { openDomain:=isOpen_ball
      regular:=ae_of_all _ (fun y=>(herr.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun i _ x _=>offset_partial_measurable err herr i x
      envelope:=fun i y=>((v:ℝ)^i)⁻¹*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (inv_nonneg.mpr (pow_nonneg v.property.le _)) (env_pos y))
      integrable:=fun i _=>env_int.const_mul _
      bound:=fun i hi=>ae_of_all _ (fun y x hx=>by simpa using point i hi y x hx) }
  obtain ⟨_,_,realTable⟩:=scalar test slot q
  have onO (x:Model) (hx:x∈O) :
      (∫y:Model,cut x y)-∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)=
        ∫y:Model,err (x,y) := by
    obtain ⟨_,ij,_⟩:=realTable η₀ ⟨h₀,le_rfl⟩ x (ball_subset_closedBall hx)
    have ic:=moving_cut_integrable_at_radius G a E₁ test slot x d (d^ν) (Real.rpow_pos_of_pos positive _)
    have it (j:ℕ) (h:j∈Finset.range (q+1)) :
        Integrable (fun y:Model=>(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0):=
      (ij j (by have := Finset.mem_range.mp h; omega)).smul _
    change _=∫y:Model,cut x y-∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0
    rw [integral_sub ic (integrable_finsetSum _ it),integral_finsetSum _ it]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [integral_smul,mul_assoc]
  refine ⟨(offset_integral_finite_regular rows).congr (fun x hx=>onO x hx),?_⟩
  intro z hz k hk
  have «near» : (fun x:Model=>(∫y:Model,cut x y)-∑j∈Finset.range (q+1),
      d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0))=ᶠ[𝓝 z]
      (fun x:Model=>∫y:Model,err (x,y)) := (isOpen_ball.mem_nhds hz).mono onO
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,cut x y)-
    ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)) z‖≤_
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,rows.integral_jet hk hz]
  calc
    _ ≤ (v:ℝ)^k * ∫y:Model,((v:ℝ)^k)⁻¹*env y :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (env_int.const_mul _)
        (ae_of_all _ fun y=>point k hk y z hz)) (pow_nonneg v.property.le _)
    _ = ∫y:Model,env y := by
      rw [integral_const_mul,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ v.property.ne'),one_mul]

theorem power_integrated_observation_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  classical
  have program:=power_spatial_jet_on_slab_at_floor G ν hν small a E₁ c hr W rate ratePos damping
  obtain ⟨η₀,h₀,_,_,scalar⟩:=power_integrated_spatial_remainder G ν hν small a E₁ c hr inside
  intro test slot J q
  choose C posC intC bound using fun k:ℕ=>program test slot k q
  let big:=1+∑i∈Finset.range (J+1),C i
  have sum_nonneg : 0≤∑i∈Finset.range (J+1),C i:=Finset.sum_nonneg fun i _=>(posC i).le
  have positive : 0<big:=by dsimp [big]; linarith
  have paid (i:ℕ) (hi:i≤J) : C i≤big:=by
    have sub:=Finset.single_le_sum (f:=C) (fun j _=>(posC j).le)
      (Finset.mem_range.mpr (show i<J+1 by omega))
    dsimp [big]
    linarith
  let env:=fun y:Model=>big*Real.exp (-(rate/16)*‖y‖^2)
  have env_pos (y:Model) : 0≤env y:=mul_nonneg positive.le (Real.exp_pos _).le
  have env_int : Integrable env:=
    (integrable_floor_gaussian n (div_pos ratePos (by norm_num : 0<(16:ℝ)))).const_mul big
  let fee:=∫y,env y
  have fee_nn : 0≤fee:=integral_nonneg env_pos
  refine ⟨1+fee,by linarith,?_⟩
  intro d hd
  let read:=movingAngularSlot G a E₁ slot
  let cut:=movingCutAngularSlot G a E₁ slot d (d^ν)
  let joint:=fun p:ℝ×(Model×Model)=>read p.2.1 p.2.2 p.1
  let poly:=fun x y:Model=>materialTaylorPolynomial q (read x y) d
  let err:=fun p:Model×Model=>cut p.1 p.2-poly p.1 p.2
  let O:=ball c (r/2)
  have hcut:=moving_cut_joint_smooth G a E₁ test slot d (d^ν)
  have hjoint : ContDiff ℝ ∞ joint:=moving_joint_smooth G a E₁ test slot
  have hpoly : ContDiff ℝ ∞ (fun p:Model×Model=>poly p.1 p.2):=joint_width_polynomial_smooth joint hjoint q d
  have herr : ContDiff ℝ ∞ err:=hcut.sub hpoly
  have point (i:ℕ) (hi:i≤J) (y x:Model) (hx:x∈O) :
      ‖iteratedFDeriv ℝ i (fun u:Model=>err (u,y)) x‖≤d^(q+1)*env y := by
    let fy:=fun w:ℝ×Model=>joint (w.1,(w.2,y))
    have sf : ContDiff ℝ ∞ fy:=hjoint.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have regC : ContDiff ℝ ∞ (fun u:Model=>cut u y):=hcut.comp (contDiff_id.prodMk contDiff_const)
    have regP : ContDiff ℝ ∞ (fun u:Model=>poly u y):=hpoly.comp (contDiff_id.prodMk contDiff_const)
    change ‖iteratedFDeriv ℝ i ((fun u:Model=>cut u y)-(fun u:Model=>poly u y)) x‖≤_
    rw [iteratedFDeriv_sub_apply (regC.contDiffAt.of_le (by simp)) (regP.contDiffAt.of_le (by simp))]
    rw [show iteratedFDeriv ℝ i (fun u:Model=>poly u y) x =
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot i x y) d from
      spatial_jet_width_polynomial fy sf q i d x]
    apply (bound i d hd x (ball_subset_closedBall hx) y).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (paid i hi) (Real.exp_pos _).le)
      (pow_nonneg hd.1.le _)
  let rows:MaterialIntegralRows J ⟨1,one_pos⟩ O volume (fun y x:Model=>err (x,y)) :=
    { openDomain:=isOpen_ball
      regular:=ae_of_all _ (fun y=>(herr.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
      measurable:=fun i _ x _=>offset_partial_measurable err herr i x
      envelope:=fun _ y=>d^(q+1)*env y
      nonnegative:=fun _ _=>ae_of_all _ (fun y=>mul_nonneg (pow_nonneg hd.1.le _) (env_pos y))
      integrable:=fun _ _=>env_int.const_mul _
      bound:=fun i hi=>ae_of_all _ (fun y x hx=>by simpa using point i hi y x hx) }
  obtain ⟨_,_,realTable⟩:=scalar test slot q
  have onO (x:Model) (hx:x∈O) :
      (∫y:Model,cut x y)-∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)=
        ∫y:Model,err (x,y) := by
    obtain ⟨_,ij,_⟩:=realTable η₀ ⟨h₀,le_rfl⟩ x (ball_subset_closedBall hx)
    have ic:=moving_cut_integrable_at_radius G a E₁ test slot x d (d^ν) (Real.rpow_pos_of_pos hd.1 _)
    have it (j:ℕ) (h:j∈Finset.range (q+1)) :
        Integrable (fun y:Model=>(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0):=
      (ij j (by have := Finset.mem_range.mp h; omega)).smul _
    change _=∫y:Model,cut x y-∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j (read x y) 0
    rw [integral_sub ic (integrable_finsetSum _ it),integral_finsetSum _ it]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp [integral_smul,mul_assoc]
  refine ⟨(offset_integral_finite_regular rows).congr (fun x hx=>onO x hx),?_⟩
  intro z hz k hk
  have «near» : (fun x:Model=>(∫y:Model,cut x y)-∑j∈Finset.range (q+1),
      d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0))=ᶠ[𝓝 z]
      (fun x:Model=>∫y:Model,err (x,y)) := (isOpen_ball.mem_nhds hz).mono onO
  change ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,cut x y)-
    ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv j (read x y) 0)) z‖≤(1+fee)*d^(q+1)
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,rows.integral_jet hk hz]
  calc
    _ ≤ ∫y:Model,d^(q+1)*env y :=
      norm_integral_le_of_norm_le (env_int.const_mul _) (ae_of_all _ fun y=>point k hk y z hz)
    _ = d^(q+1)*fee := integral_const_mul _ _
    _ ≤ _ := by nlinarith only [pow_nonneg hd.1.le (q+1)]

theorem power_integrated_observation_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) :=
  power_integrated_observation_on_slab_at_floor G ν hν small a E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_integrated_observation_regular (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,
      ContDiffOn ℝ J (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) (ball c (r/2)) ∧
      ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_integrated_observation_on_slab G ν hν small a E₁ c hr inside W⟩

theorem power_integrated_observation_remainder (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun x:Model=>(∫y:Model,movingCutAngularSlot G a E₁ slot d (d^ν) x y)-
        ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
          ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot x y) 0)) z‖ ≤ B*d^(q+1) := by
  obtain ⟨η,hη,one,buffer,program⟩:=power_integrated_observation_regular G ν hν small a E₁ c hr inside
  refine ⟨η,hη,one,buffer,?_⟩
  intro test slot J q
  obtain ⟨B,hB,price⟩:=program test slot J q
  exact ⟨B,hB,fun d hd=>(price d hd).2⟩


/-- Prices for multiplying the actual observed slot error by a
spatially varying amplitude. All derivatives of the factor are read
on the same original ball. -/
theorem ball_multiplier_price (A₀:Model→ℝ) (smooth:ContDiff ℝ ∞ A₀)
    (c:Model) (r:ℝ) (J:ℕ) :
    ∃W>0,∀f:Model→ℝ,ContDiffOn ℝ J f (ball c r)→∀H:ℝ,0≤H→
      (∀x∈ball c r,∀i≤J,‖iteratedFDeriv ℝ i f x‖≤H)→
      ∀x∈ball c r,∀i≤J,‖iteratedFDeriv ℝ i (fun w=>A₀ w*f w) x‖≤W*H := by
  classical
  choose C bound using fun i:ℕ=>(isCompact_closedBall c r).exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ i A₀) (smooth.iteratedFDeriv_right (m:=∞) (i:=i) (by simp)).continuous.continuousOn
  let W:=1+∑i∈Finset.range (J+1),|C i|
  let coeff (k:ℕ):=∑i∈Finset.range (k+1),(k.choose i:ℝ)
  let total:=1+∑k∈Finset.range (J+1),coeff k
  have pW : 0<W:=by dsimp [W]; positivity
  have pc (k:ℕ) : 0≤coeff k:=by dsimp [coeff]; positivity
  have ptotal : 0<total:=by dsimp only [total]; linarith [Finset.sum_nonneg (s:=Finset.range (J+1)) (fun k _=>pc k)]
  refine ⟨total*W,mul_pos ptotal pW,?_⟩
  intro f reg H hn hp x hx k hk
  have ob (i:ℕ) (hi:i≤J) : ‖iteratedFDeriv ℝ i A₀ x‖≤W:=by
    have inc:=Finset.single_le_sum (f:=fun j=>|C j|) (fun j _=>abs_nonneg (C j))
      (Finset.mem_range.mpr (show i<J+1 by omega))
    have here:=bound i x (ball_subset_closedBall hx)
    dsimp [W]
    linarith [le_abs_self (C i)]
  have ble:=norm_iteratedFDerivWithin_mul_le (smooth.contDiffOn.of_le (by simp)) reg
      isOpen_ball.uniqueDiffOn hx (show (k:ℕ∞ω)≤J by exact_mod_cast hk)
  simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx] at ble
  apply ble.trans
  calc
    _ ≤ ∑i∈Finset.range (k+1),(k.choose i:ℝ)*W*H := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ob i (by have := Finset.mem_range.mp hi; omega)) (by positivity))
        (hp x hx (k-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = coeff k*W*H := by simp only [coeff,Finset.sum_mul]
    _ ≤ total*W*H := by
      have inc:=Finset.single_le_sum (f:=coeff) (fun i _=>pc i)
        (Finset.mem_range.mpr (show k<J+1 by omega))
      apply mul_le_mul_of_nonneg_right _ hn
      apply mul_le_mul_of_nonneg_right _ pW.le
      dsimp [total]
      linarith

/-- The four entries are the original Hermitian term, the two
cross terms, and the squared-position term of the product rule. -/
def maskedMomentDegree : Fin 4→ℕ:=![0,3,3,4]

def maskedMomentSlot (u v:Model) : Fin 4→((Model×Model)⊕Option Model):=
  ![Sum.inl (u,v),Sum.inr (some v),Sum.inr (some u),Sum.inr none]

def maskedMomentMultiplier (α:Model→ℝ) (u v:Model) (i:Fin 4) (w:Model) : ℝ:=
  ![(α w)^2, (1/2:ℝ)*α w*(fderiv ℝ α w u), (1/2:ℝ)*α w*(fderiv ℝ α w v),
    (fderiv ℝ α w u)*(fderiv ℝ α w v)] i

theorem maskedMultiplier_smooth (α:Model→ℝ) (reg:ContDiff ℝ ∞ α) (u v:Model) (i:Fin 4) :
    ContDiff ℝ ∞ (maskedMomentMultiplier α u v i) := by
  have df (w:Model):ContDiff ℝ ∞ (fun x=>fderiv ℝ α x w):=
    (reg.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  fin_cases i <;> dsimp [maskedMomentMultiplier]
  · exact reg.pow 2
  · exact (contDiff_const.mul reg).mul (df u)
  · exact (contDiff_const.mul reg).mul (df v)
  · exact (df u).mul (df v)

def finiteWidthMaskedSlot (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (d ρ:ℝ) (z:Model) : ℝ:=
  ∑i:Fin 4,d^(maskedMomentDegree i)*
    (maskedMomentMultiplier α u v i z*(∫y:Model,movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d ρ z y))

def truncatedMaskedSlot (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (order:ℕ) (d:ℝ) (z:Model) : ℝ:=
  ∑i:Fin 4,if maskedMomentDegree i≤order then
    d^(maskedMomentDegree i)*(maskedMomentMultiplier α u v i z*
      ∑j∈Finset.range (order-maskedMomentDegree i+1),d^j*((j.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ (maskedMomentSlot u v i) z y) 0)) else 0


/-- Number of spatial amplitude derivatives in each of the four
Hermitian terms. The corresponding full width degrees are 0,3,3,4. -/
def maskedCutDerivativeCount : Fin 4→ℕ:=![0,1,1,2]

def scaledMaskedMultiplier (α:Model→ℝ) (scale:ℝ) (u v:Model) (i:Fin 4) (z:Model) : ℝ :=
  scale^(maskedCutDerivativeCount i)*maskedMomentMultiplier α u v i z

end IntegratedObservationRemainder
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
