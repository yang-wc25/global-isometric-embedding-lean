import CriticalEmbedding.Coefficients.Shape.WidthExchange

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

def integratedSlotError (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (q:ℕ) (d radius:ℝ) (z:Model) : ℝ :=
  (∫y:Model,movingCutAngularSlot G a E₁ slot d radius z y)-
    ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
      ∫y:Model,iteratedDeriv l (movingAngularSlot G a E₁ slot z y) 0)

/-- Reassemble the actual four physical slots at a specified width.
A differentiated amplitude consumes exactly one factor of the inverse
source radius. The two cross terms keep one such factor and the last
term keeps two, including after all observer derivatives. -/
theorem fixed_width_masked_slot_price (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ)
    (smooth:ContDiff ℝ ∞ α) (u₀ u₁:Model) (d radius:ℝ) (dpos:0<d) (J q:ℕ)
    (scale v:{s:ℝ//0<s}) (O Z:Set Model) (openO:IsOpen O) (inside:Z⊆O)
    (maskFee:ℝ) (slotFee:Fin 4→ℝ)
    (weights:∀i:Fin 4,WeightedJetBound J v Z (scaledMaskedMultiplier α scale u₀ u₁ i) maskFee)
    (rows:∀i:Fin 4,let k:=q+4-maskedMomentDegree i
      let f:=integratedSlotError G a E₁ (maskedMomentSlot u₀ u₁ i) k d radius
      ContDiffOn ℝ J f O ∧ WeightedJetBound J v Z f ((d/(v:ℝ))^(k+1)*slotFee i)) :
    let f:=finiteWidthMaskedSlot G a E₁ α u₀ u₁ d radius-truncatedMaskedSlot G a E₁ α u₀ u₁ (q+4) d
    ContDiffOn ℝ J f O ∧ WeightedJetBound J v Z f
      (∑i:Fin 4,d^(maskedMomentDegree i-maskedCutDerivativeCount i)*
        (d/(scale:ℝ))^(maskedCutDerivativeCount i)*
          (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree i+1)*slotFee i))) := by
  classical
  intro f
  let k:=fun i=>q+4-maskedMomentDegree i
  let μ:=scaledMaskedMultiplier α (scale:ℝ) u₀ u₁
  let err:=fun i=>integratedSlotError G a E₁ (maskedMomentSlot u₀ u₁ i) (k i) d radius
  let gain:=fun i=>d^(maskedMomentDegree i-maskedCutDerivativeCount i)*(d/(scale:ℝ))^(maskedCutDerivativeCount i)
  let g:=fun i:Fin 4=>fun z:Model=>gain i • (μ i z*err i z)
  have hg (i:Fin 4):0≤gain i:=mul_nonneg (pow_nonneg dpos.le _) (pow_nonneg (div_nonneg dpos.le scale.property.le) _)
  have degrees (i:Fin 4):maskedCutDerivativeCount i≤maskedMomentDegree i:=by
    fin_cases i <;> decide
  have full (i:Fin 4):maskedMomentDegree i≤q+4:=by
    fin_cases i <;> simp [maskedMomentDegree] <;> omega
  have cancel (i:Fin 4):gain i*(scale:ℝ)^(maskedCutDerivativeCount i)=d^(maskedMomentDegree i):=by
    dsimp only [gain]
    rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ scale.property.ne'),
      ←pow_add,Nat.sub_add_cancel (degrees i)]
  have same:f=∑i:Fin 4,g i:=by
    funext z
    simp only [f,Pi.sub_apply,finiteWidthMaskedSlot,truncatedMaskedSlot,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (full i)]
    dsimp only [g,μ,err,k,scaledMaskedMultiplier,integratedSlotError,smul_eq_mul]
    rw [←cancel i]
    ring
  have product (i:Fin 4):JetBudget J v O Z (fun z=>μ i z*err i z)
      (2^J*maskFee*((d/(v:ℝ))^(k i+1)*slotFee i)):=by
    have mreg:ContDiff ℝ ∞ (μ i):=contDiff_const.mul (maskedMultiplier_smooth α smooth u₀ u₁ i)
    have paidM:JetBudget J v O Z (μ i) maskFee:=
      ⟨mreg.contDiffOn.of_le (by simp),(weights i).1,(weights i).2⟩
    have paidE:JetBudget J v O Z (err i) ((d/(v:ℝ))^(k i+1)*slotFee i):=
      ⟨(rows i).1,(rows i).2.1,(rows i).2.2⟩
    exact JetBudget.bilinear openO inside
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ]ℝ→L[ℝ]ℝ)
      ContinuousLinearMap.opNorm_lsmul_le paidM paidE
  have regular (i:Fin 4):ContDiffOn ℝ J (g i) O:=(product i).1.const_smul (gain i)
  rw [same]
  refine ⟨?_,Finset.sum_nonneg (fun i _=>mul_nonneg (hg i) (product i).2.1),?_⟩
  · simpa only [Finset.sum_apply] using (ContDiffOn.sum (s:=Finset.univ) (fun i _=>regular i))
  intro k₀ enough z hz
  have here:=openO.mem_nhds (inside hz)
  rw [iteratedFDeriv_sum_apply (fun i _=>((regular i).contDiffAt here).of_le (by exact_mod_cast enough))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (v:ℝ)^k₀*‖iteratedFDeriv ℝ k₀ (fun z=>gain i • (μ i z*err i z)) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (((product i).1.contDiffAt here).of_le (by exact_mod_cast enough)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (hg i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((product i).2.2 k₀ enough z hz) (hg i)

/-- The expansion ends at total degree q+4. In particular the two
cross terms use only q+1 further coefficients of this order and the
squared-position term uses q. The cutoff is not differentiated as
a formal constant in the native coordinate. -/
theorem power_masked_hermitian_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  classical
  have prices:=power_integrated_observation_on_slab_at_floor G ν hν small a E₁ c hr inside W rate ratePos damping
  intro α reg u v test J q
  let m:=maskedMomentDegree
  let μ:=maskedMomentMultiplier α u v
  let σ₀:=maskedMomentSlot u v
  let O:=ball c (r/2)
  have hm (i:Fin 4) : m i≤q+4:=by fin_cases i <;> simp [m,maskedMomentDegree] <;> omega
  choose C hC prog using fun i:Fin 4=>prices test (σ₀ i) J (q+4-m i)
  choose W hW mult using fun i:Fin 4=>
    ball_multiplier_price (μ i) (maskedMultiplier_smooth α reg u v i) c (r/2) J
  let B:=1+∑i:Fin 4,W i*C i
  have total : 0≤∑i:Fin 4,W i*C i:=Finset.sum_nonneg fun i _=>mul_nonneg (hW i).le (hC i).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro d hd
  let err (i:Fin 4) (w:Model):=(∫y:Model,movingCutAngularSlot G a E₁ (σ₀ i) d (d^ν) w y)-
    ∑j∈Finset.range (q+4-m i+1),d^j*((j.factorial:ℝ)⁻¹*
      ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ (σ₀ i) w y) 0)
  let term (i:Fin 4) (w:Model):=d^(m i)*(μ i w*err i w)
  have sm (i:Fin 4) : ContDiffOn ℝ J (term i) O :=
    contDiffOn_const.mul (((maskedMultiplier_smooth α reg u v i).contDiffOn.of_le (by simp)).mul (prog i d hd).1)
  have exactErr : finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-truncatedMaskedSlot G a E₁ α u v (q+4) d=
      ∑i:Fin 4,term i:=by
    funext w
    simp only [Pi.sub_apply,finiteWidthMaskedSlot,truncatedMaskedSlot,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [if_pos (hm i)]
    dsimp only [term,err,m,μ,σ₀]
    ring
  refine ⟨?_,?_⟩
  · rw [exactErr]
    have summed : ContDiffOn ℝ J (fun w=>∑i:Fin 4,term i w) O :=
      ContDiffOn.sum (fun i _=>sm i)
    simpa only [Finset.sum_apply] using summed
  intro z hz k hk
  have each (i:Fin 4) : ‖iteratedFDeriv ℝ k (term i) z‖≤W i*C i*d^(q+5):=by
    have regs : ContDiffAt ℝ k (fun w=>μ i w*err i w) z:=
      (((maskedMultiplier_smooth α reg u v i).contDiffOn.of_le (by simp)).mul (prog i d hd).1
        |>.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk)
    change ‖iteratedFDeriv ℝ k (fun w=>(d^(m i)) • (μ i w*err i w)) z‖≤_
    rw [iteratedFDeriv_const_smul_apply' regs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd.1.le _)]
    have e:=mult i (err i) (prog i d hd).1 _ (by positivity) (prog i d hd).2 z hz k hk
    apply (mul_le_mul_of_nonneg_left e (pow_nonneg hd.1.le _)).trans_eq
    have deg:m i+(q+4-m i+1)=q+5:=by have := hm i; omega
    calc
      _ = W i*C i*(d^(m i)*d^(q+4-m i+1)):=by ring
      _ = _:=by rw [←pow_add,deg]
  rw [exactErr,iteratedFDeriv_sum_apply (fun i _=>((sm i).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _=>each i)).trans
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd.1.le _)
  dsimp [B]
  linarith

theorem power_masked_hermitian_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) :=
  power_masked_hermitian_on_slab_at_floor G ν hν small a E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_masked_hermitian_regular (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,ContDiffOn ℝ J (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_masked_hermitian_on_slab G ν hν small a E₁ c hr inside W⟩

theorem power_masked_hermitian_remainder (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(α:Model→ℝ),ContDiff ℝ ∞ α→∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (finiteWidthMaskedSlot G a E₁ α u v d (d^ν)-
        truncatedMaskedSlot G a E₁ α u v (q+4) d) z‖≤B*d^(q+5) := by
  obtain ⟨η,hη,one,buf,fee⟩:=power_masked_hermitian_regular G ν hν small a E₁ c hr inside
  refine ⟨η,hη,one,buf,?_⟩
  intro α reg u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg u v test J q
  exact ⟨B,hB,fun d hd=>(paid d hd).2⟩

/-- Specialization at both physical exponents. The cutoff in the
positive-width positions is exactly h^β on this purchase, and the
Taylor coefficients are the readings of the original material table. -/
theorem physical_band_observation_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
      ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ),∃B>0,
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀z∈ball c (r/2),∀k≤J,
        let d₀:=Real.sqrt (h₀^x)
        ‖iteratedFDeriv ℝ k (fun w:Model=>(∫y:Model,movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) w y)-
          ∑j∈Finset.range (q+1),d₀^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot w y) 0)) z‖
            ≤ B*h₀^(x*(q+1:ℕ)/2) := by
  intro ν Q E'
  have posν:0<ν:=(physical_band_radius P band).1
  have hiν:ν<1:=(physical_band_radius P band).2.1
  obtain ⟨u,hu,_,buffer,priced⟩:=power_integrated_observation_remainder Q ν posν hiν a E' c hr inside
  let η:=min u (Q.plan a).cap
  refine ⟨η,lt_min hu (Q.plan a).positive,min_le_right _ _,
    fun d hd z hz=>buffer d (hd.trans (min_le_left _ _)) z hz,?_⟩
  intro test slot J q
  obtain ⟨B,hB,fee⟩:=priced test slot J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below z hz k hk d₀
  have hd:d₀∈Ioc (0:ℝ) u:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),below.trans (min_le_left _ _)⟩
  have b:=fee d₀ hd z hz k hk
  have «matches» : d₀^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have same (w y:Model) : movingAngularSlot Q a E' slot w y=movingAngularSlot G a E₁ slot w y := by
    funext d
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν hiν E₁ slot θ d (w-d•y) y
  have power : d₀^(q+1)=h₀^(x*(q+1:ℕ)/2) := by
    dsimp [d₀]
    rw [←Real.rpow_natCast _ (q+1),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  simpa only [«matches»,same,power] using b


/-- The density and the physical mean both use the translated center.
The two positions belong to the source plan before multiplication by
the actual manifold amplitude. -/
def materialPlanHermitianRead (a:I) (E₁:G.Coefficients a t) (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) : ℝ :=
  let x:=z-d•y
  E₁.density (θ.val,(d,x))*((G.menu a).mark θ (d,x)).weight*
    (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean (site.chart index) θ z u v

private theorem native_diagonal_off {J':Type*} [Fintype J'] (m:PolynomialMark J' n (criticalDim n))
    (χ:Model→ℝ) (ξ:Fin n→Model→L[ℝ]ℝ) (g:J'→ℕ) (p:J'→Fin n→ℕ)
    (ρ d:ℝ) (y:Model) (off:ρ•y∉tsupport χ) (A₀:ℝ) (dA:Model→L[ℝ]ℝ) (u v:Model) :
    let c:=m.chartAmplitude χ ξ g p true
    spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y A₀ dA u v=0 := by
  intro c
  have «near» : ∀ᶠ w:Model in 𝓝 y,ρ•w∉tsupport χ :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds off)
  have vanish (b:Bool) : c b ρ=ᶠ[𝓝 y] fun _=>0 := by
    filter_upwards [«near»] with w hw
    simp [c,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hw]
  simp [spatialAmplitudeKernel,kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜:=ℝ),
    (vanish true).fderiv_eq (𝕜:=ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

/-- Pointwise finite-radius identity for the actual pair of global
positions. Unoccupied centers and the open complement of the angular
cutoff separately give the zero physical row. -/
theorem materialPlanHermitianRead_slots (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z y:Model) (hz:z∈(site.chart index).target)
    (window:(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer) (θ:Kθ) :
    let α₀:=materialChartPart (site.chart index) α
    let menu:=originalPositionMenu G a E₁
    materialPlanHermitianRead G a E₁ α reg u v d z y θ =
      ∑i:Fin 4,d^(maskedMomentDegree i)*(maskedMomentMultiplier α₀ u v i z*
        cutTranslatedPacketSlot menu (maskedMomentSlot u v i) (G.radius a d) ((θ.val,(d,z-d•y)),y)) := by
  intro α₀ menu
  let e:=site.chart index
  let x:=z-d•y
  let ρ:=G.radius a d
  let m:=(G.menu a).mark θ (d,x)
  let b:=m.chartAmplitude (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi true
  have loc : α₀=ᶠ[𝓝 z] (α ∘ (e.symm:Model→M)) :=
    (e.open_target.mem_nhds hz).mono fun w hw=>materialChartPart_on_target e α hw
  have shift:x+d•y=z:=sub_add_cancel _ _
  have chart (hx:x∈(G.plan a).tube.centerWindow) :
      (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean e θ z u v=
        spatialAmplitudeKernel m.frequency (b false ρ) (b true ρ) d y (α₀ z) (fderiv ℝ α₀ z) u v := by
    have h:=materialAmplitudePrimary_gaussian (G.plan a) α reg hd hx θ y u v (shift.symm ▸ hz)
    simpa only [shift,loc.eq_of_nhds,loc.fderiv_eq (𝕜:=ℝ)] using h
  by_cases hit : ρ•y∈tsupport (G.menu a).cutoff
  · have buf:=window hit
    have inside:=E₁.placed (d,x) buf
    let den:=E₁.density (θ.val,(d,x))
    have eq : menu.mark (θ.val,(d,x))=weightedGaussianMark den m :=
      congrArg (weightedGaussianMark den) (E₁.marks (d,x) buf θ)
    have identity:=cutTranslatedPacketSlot_masked menu test ρ (θ.val,(d,x)) y (α₀ z) (fderiv ℝ α₀ z) u v
    dsimp only at identity
    rw [eq] at identity
    change (den*m.weight)*_=_
    rw [chart inside]
    change den*m.weight*spatialAmplitudeKernel m.frequency (b false ρ) (b true ρ) d y
      (α₀ z) (fderiv ℝ α₀ z) u v=_
    apply identity.trans
    simp [Fin.sum_univ_succ,maskedMomentDegree,maskedMomentSlot,maskedMomentMultiplier]
    <;> ring
  · have zero (i:Fin 4) : cutTranslatedPacketSlot menu (maskedMomentSlot u v i) ρ ((θ.val,(d,x)),y)=0 :=
      cutTranslatedPacketSlot_off menu test _ hit
    change _=∑i:Fin 4,d^(maskedMomentDegree i)*(maskedMomentMultiplier α₀ u v i z*
      cutTranslatedPacketSlot menu (maskedMomentSlot u v i) ρ ((θ.val,(d,x)),y))
    simp only [zero,mul_zero,Finset.sum_const_zero]
    unfold materialPlanHermitianRead
    by_cases hx:x∈(G.plan a).tube.centerWindow
    · change _* (materialAmplitudePrimary ((G.plan a).family d x) α reg).chartMean e θ z u v=0
      rw [chart hx,native_diagonal_off m (G.menu a).cutoff (G.menu a).coordinate (G.menu a).grade
        (G.menu a).multi ρ d y hit]
      exact mul_zero _
    · have inactive : ¬(d∈Ioc (0:ℝ) (G.plan a).cap ∧ x∈(G.plan a).tube.centerWindow):=fun h=>hx h.2
      let V:=(G.plan a).family d x
      let pair:=materialAmplitudePrimary V α reg
      have re : pair.realPosition θ=0:=by
        funext w
        simp [pair,V,materialAmplitudePrimary,GaussianSourcePlan.family,inactive]
      have im : pair.imagPosition θ=0:=by
        funext w
        simp [pair,V,materialAmplitudePrimary,GaussianSourcePlan.family,inactive]
      change _*((1/2:ℝ)*(inner ℝ (weightChartVelocity e (pair.realPosition θ) z u)
        (weightChartVelocity e (pair.realPosition θ) z v)+inner ℝ (weightChartVelocity e (pair.imagPosition θ) z u)
        (weightChartVelocity e (pair.imagPosition θ) z v)))=0
      rw [re,im]
      simp [weightChartVelocity,actualVelocity]


/-- Compare the full density of the continuum's actual global
positions, including the zero branch of their center indicator, to
the four native integrals at one and the same width. -/
private theorem materialPlanHermitian_integral_regular (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z:Model) (hz:z∈(site.chart index).target)
    (window:∀y:Model,(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer)
    (int:∀i:Fin 4,Integrable (movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d (G.radius a d) z)) :
    Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀) ∧
    (∫y:Model,∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
    finiteWidthMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v d (G.radius a d) z := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  let slot:=maskedMomentSlot u v
  let gain (i:Fin 4):=d^(maskedMomentDegree i)*maskedMomentMultiplier (materialChartPart (site.chart index) α) u v i z
  let f (i:Fin 4) (y:Model) (θ:Kθ):=cutTranslatedPacketSlot menu (slot i) (G.radius a d) ((θ.val,(d,z-d•y)),y)
  have angular (y:Model) :
      (∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
      ∑i:Fin 4,gain i*movingCutAngularSlot G a E₁ (slot i) d (G.radius a d) z y := by
    have continuousSample (i:Fin 4) : Continuous (f i y):=
      (cutTranslatedPacketSlot_regular menu test (slot i) (G.radius a d)).continuous.comp
        ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    have integrableSample (i:Fin 4) : Integrable (f i y) G.law₀:=
      (continuousSample i).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have same (θ:Kθ) : materialPlanHermitianRead G a E₁ α reg u v d z y θ=∑i:Fin 4,gain i*f i y θ := by
      rw [materialPlanHermitianRead_slots G a E₁ α reg test u v hd z y hz (window y) θ]
      simp only [gain,f,slot,menu,mul_assoc]
    simp_rw [same]
    rw [integral_finsetSum _ (fun i _=>(integrableSample i).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_const_mul _ _
  have sm : Integrable (fun y=>∑i:Fin 4,gain i*movingCutAngularSlot G a E₁ (slot i) d (G.radius a d) z y) :=
    integrable_finsetSum _ (fun i _=>(int i).const_mul _)
  refine ⟨sm.congr (.of_forall fun y=>(angular y).symm),?_⟩
  simp_rw [angular]
  rw [integral_finsetSum _ (fun i _=>(int i).const_mul _)]
  unfold finiteWidthMaskedSlot
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact mul_assoc _ _ _

theorem materialPlanHermitian_integral (a:I) (E₁:G.Coefficients a t)
    (α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z:Model) (hz:z∈(site.chart index).target)
    (window:∀y:Model,(G.radius a d)•y∈tsupport (G.menu a).cutoff→(d,z-d•y)∈E₁.buffer)
    (int:∀i:Fin 4,Integrable (movingCutAngularSlot G a E₁ (maskedMomentSlot u v i) d (G.radius a d) z)) :
    (∫y:Model,∫θ:Kθ,materialPlanHermitianRead G a E₁ α reg u v d z y θ ∂G.law₀)=
    finiteWidthMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v d (G.radius a d) z := by
  exact (materialPlanHermitian_integral_regular G a E₁ α reg test u v hd z hz window int).2

/-- In each of the two installation bands the original Hermitian mean
of the manifold-valued positions is approximated by the Taylor rows
with their true total degrees. Every derivative is taken after the
two original integrations and the amplitude multiplication. -/
theorem physical_band_plan_rows_on_slab_at_floor {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r (2*P.β/x) η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→Real.sqrt (h₀^x)≤(Q.plan a).cap→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  have posν:= (physical_band_radius P band).1
  have smallν:= (physical_band_radius P band).2.1
  have moved:MaterialWidthSlab Q a E' c r ν η:=
    ⟨W.positive,W.one,W.buffer,W.damping,W.track⟩
  have prices:=power_masked_hermitian_on_slab_at_floor Q ν posν smallν a E' c hr inside moved rate ratePos damping
  intro α reg smooth u v₁ test J q
  let α₀:=materialChartPart (site.chart index) α
  obtain ⟨B,hB,ready⟩:=prices α₀ smooth u v₁ test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below legal d err
  have dd : 0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have planWidth : d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,legal⟩
  have radius : Q.radius a d=d^ν:=rfl
  have existing (w':Model) (hw':w'∈ball c (r/2)) :
      Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀) ∧
      (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀)=
        finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν) w' := by
    have full : w'∈closedBall c r:=
      closedBall_subset_closedBall (by linarith : r/2≤r) (ball_subset_closedBall hw')
    apply materialPlanHermitian_integral_regular Q a E' α reg test u v₁ planWidth w' (N.inside (inside full))
    · intro y hcut
      have offset:‖d^ν • y‖≤materialCutoffBound Q a:=materialCutoffBound_support Q a _ hcut
      have center:=moved.track d ⟨dd,below⟩ w' (ball_subset_closedBall hw') y offset d ⟨dd.le,le_rfl⟩
      exact moved.buffer d (by rwa [abs_of_pos dd]) _ center
    · intro i
      exact moving_cut_integrable_at_radius Q a E' test (maskedMomentSlot u v₁ i) w' d (d^ν)
        (Real.rpow_pos_of_pos dd _)
  have original (slot) (w' y:Model) : movingAngularSlot Q a E' slot w' y=movingAngularSlot G a E₁ slot w' y:=by
    funext s
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν smallν E₁ slot θ s (w'-s•y) y
  have preserved (w':Model) : truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d w'=
      truncatedMaskedSlot G a E₁ α₀ u v₁ (q+4) d w':=by simp only [truncatedMaskedSlot,original]
  have fieldEq : EqOn err
      (finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν)-truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d) (ball c (r/2)) :=
    fun w' hw'=>congrArg₂ (·-·) (existing w' hw').2 (preserved w').symm
  have paid:=ready d ⟨dd,below⟩
  refine ⟨fun w' hw'=>(existing w' hw').1,paid.1.congr fieldEq,?_⟩
  intro z hz k hk
  have «near» : (fun w':Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v₁ d w' y θ ∂Q.law₀)-
      truncatedMaskedSlot G a E₁ α₀ u v₁ (q+4) d w')=ᶠ[𝓝 z]
      (finiteWidthMaskedSlot Q a E' α₀ u v₁ d (d^ν)-truncatedMaskedSlot Q a E' α₀ u v₁ (q+4) d):=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w' hw'
    exact congrArg₂ (·-·) (existing w' hw').2 (preserved w').symm
  have b:=paid.2 z hz k hk
  have power : d^(q+5)=h₀^(x*(q+5:ℕ)/2) := by
    dsimp [d]
    rw [←Real.rpow_natCast _ (q+5),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,←power]
  exact b

theorem physical_band_plan_rows_on_slab {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain)
    (W:MaterialWidthSlab G a E₁ c r (2*P.β/x) η) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→Real.sqrt (h₀^x)≤(Q.plan a).cap→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) :=
  physical_band_plan_rows_on_slab_at_floor G P band E₁ c hr inside W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem physical_band_plan_rows_paid {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    (∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d z y θ ∂Q.law₀)) ∧
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨cap,W⟩:=exists_material_width_slab G ν (physical_band_radius P band).2.1 a E₁ c hr inside
  let η:=min cap (Q.plan a).cap
  refine ⟨η,lt_min W.positive (Q.plan a).positive,min_le_right _ _,?_⟩
  intro α reg smooth u v test J q
  obtain ⟨B,hB,price⟩:=physical_band_plan_rows_on_slab G P band E₁ c hr inside W α reg smooth u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>price h₀ hh (hd.trans (min_le_left _ _)) (hd.trans (min_le_right _ _))⟩

theorem physical_band_plan_hermitian_regular {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    let d:=Real.sqrt (h₀^x)
    let err:=fun w:Model=>(∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w
    ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨η,hη,cap,fee⟩:=physical_band_plan_rows_paid G P band E₁ c hr inside
  refine ⟨η,hη,cap,?_⟩
  intro α reg sm u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg sm u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>(paid h₀ hh hd).2⟩

theorem physical_band_plan_hermitian_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧
    ∀(α:M→ℝ) (reg:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
    ∀z∈ball c (r/2),∀k≤J,
      let d:=Real.sqrt (h₀^x)
      ‖iteratedFDeriv ℝ k (fun w:Model=>
        (∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α reg u v d w y θ ∂Q.law₀)-
        truncatedMaskedSlot G a E₁ (materialChartPart (site.chart index) α) u v (q+4) d w) z‖
        ≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro ν Q E'
  obtain ⟨η,hη,cap,fee⟩:=physical_band_plan_hermitian_regular G P band E₁ c hr inside
  refine ⟨η,hη,cap,?_⟩
  intro α reg sm u v test J q
  obtain ⟨B,hB,paid⟩:=fee α reg sm u v test J q
  exact ⟨B,hB,fun h₀ hh hd=>(paid h₀ hh hd).2⟩

/-- The actual integrated material row at a positive width. The angular
law and the two functions placed by the source plan are retained. -/
def bandHermitianMean {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (a:I) (E₁:G.Coefficients a t) (α:M→ℝ) (regular:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z:Model) : ℝ :=
  let ν:=2*P.β/x
  let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
  let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
  ∫y:Model,∫θ:Kθ,materialPlanHermitianRead Q a E' α regular u v d z y θ ∂Q.law₀

/-- Finite source summation preserves the full spatial jet estimate.
In particular, the width used by the two Hermitian cross terms is the
same width as the one used for the mass and Gram terms. -/
theorem physical_band_room_hermitian_regular {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (coeff:∀a,G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀a,η≤(Q.plan a).cap) ∧
    ∀(α:M→ℝ) (regular:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→
    ∀(u v:Model) (test:Fin n) (J q:ℕ),∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
      let d:=Real.sqrt (h₀^x)
      let err:=fun z:Model=>(∑a,bandHermitianMean G P band a (coeff a) α regular u v d z)-
        ∑a,truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart index) α) u v (q+4) d z
      ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
        ‖iteratedFDeriv ℝ k err z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro Q
  choose cap pos legal price using fun a:I=>physical_band_plan_hermitian_regular G P band (coeff a) c hr inside
  have allCaps : ∀ᶠ d:ℝ in 𝓝[>] 0,∀a:I,d<cap a :=
    eventually_all.mpr (fun a=>(eventually_lt_nhds (pos a)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,all⟩:=((self_mem_nhdsWithin:∀ᶠ d:ℝ in 𝓝[>] 0,0<d).and allCaps).exists
  let η:=min 1 δ
  have less (a:I):η≤cap a:=(min_le_right _ _).trans (all a).le
  refine ⟨η,lt_min zero_lt_one hδ,min_le_left _ _,fun a=>(less a).trans (legal a),?_⟩
  intro α regular smooth u v test J q
  choose b hb paid using fun a:I=>price a α regular smooth u v test J q
  let B:=1+∑a,b a
  have nb:0≤∑a,b a:=Finset.sum_nonneg fun a _=>(hb a).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro h₀ hh hd d err
  let f (a:I) (z:Model):=bandHermitianMean G P band a (coeff a) α regular u v d z-
    truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart index) α) u v (q+4) d z
  have smoothAt (a:I):ContDiffOn ℝ J (f a) (ball c (r/2)) :=
    (paid a h₀ hh (hd.trans (less a))).1
  have same : err=∑a,f a:=by
    funext z
    simp only [err,Finset.sum_apply,f,Finset.sum_sub_distrib]
  rw [same]
  refine ⟨?_,?_⟩
  · have s:ContDiffOn ℝ J (fun z=>∑a,f a z) (ball c (r/2)):=ContDiffOn.sum (fun a _=>smoothAt a)
    simpa only [Finset.sum_apply] using s
  intro z hz k hk
  rw [iteratedFDeriv_sum_apply (fun a _=>((smoothAt a).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun a _=>(paid a h₀ hh (hd.trans (less a))).2 z hz k hk)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg hh.le _)

/-- Outside the physical offset cutoff the full Hermitian observation
of the two original positions vanishes, including its density and
both amplitude derivatives. -/
theorem materialPlanHermitianRead_off (a:I) (E₁:G.Coefficients a t) (α:M→ℝ)
    (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (test:Fin n) (u v:Model) {d:ℝ}
    (hd:d∈Ioc (0:ℝ) (G.plan a).cap) (z y:Model) (hz:z∈(site.chart index).target)
    (off:(G.radius a d)•y∉tsupport (G.menu a).cutoff) (θ:Kθ) :
    materialPlanHermitianRead G a E₁ α sm u v d z y θ=0 := by
  rw [materialPlanHermitianRead_slots G a E₁ α sm test u v hd z y hz (fun h=>False.elim (off h)) θ]
  apply Finset.sum_eq_zero
  intro i _
  rw [cutTranslatedPacketSlot_off _ test _ off,mul_zero,mul_zero]

/-- The unscaled angular measure and native volume factor accompany
the already reweighted pair. The positive part extends its constant
square-root intensity to centers outside the occupied window. -/
def reachedPositiveHermitianRead (a:I) (unit:G.Coefficients a SpatialGaussianFamily.unitIntensity)
    (strength:Model→ℝ) (α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) : ℝ:=
  let center:=z-d•y
  let pair:=materialAmplitudePrimary ((G.plan a).family d center) α sm
  unit.density (θ.val,(d,center))*((G.menu a).mark θ (d,center)).weight*
    (pair.reweight (fun _=>max 0 (strength center))).chartMean (site.chart index) θ z u v

theorem reachedPositiveHermitianRead_scale (a:I) (unit:G.Coefficients a SpatialGaussianFamily.unitIntensity)
    (strength:Model→ℝ) (α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (u v:Model) (d:ℝ) (z y:Model) (θ:Kθ) :
    reachedPositiveHermitianRead G a unit strength α sm u v d z y θ=
      max 0 (strength (z-d•y))*materialPlanHermitianRead G a unit α sm u v d z y θ := by
  let c:=z-d•y
  let pair:=materialAmplitudePrimary ((G.plan a).family d c) α sm
  have rescale:=pair.chartMean_reweight (fun _=>max 0 (strength c))
    (fun _=>le_max_left _ _) (site.chart index) θ z
  change _*(pair.reweight _).chartMean (site.chart index) θ z u v=_
  rw [rescale]
  unfold materialPlanHermitianRead
  dsimp only [pair,c]
  ring

/-- The integrability price uses the true outer volume, including
centers outside the occupied offset region. It is simultaneous in
every subsequent basis direction. -/
theorem physical_band_integrable_positions {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ ∀(α:M→ℝ) (sm:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α),
      ContDiff ℝ ∞ (materialChartPart (site.chart index) α)→∀(test:Fin n) (u v:Model) (h₀:ℝ),
      0<h₀→Real.sqrt (h₀^x)≤η→∀z∈ball c (r/2),Integrable (fun y:Model=>∫θ:Kθ,
        materialPlanHermitianRead Q a E' α sm u v (Real.sqrt (h₀^x)) z y θ ∂Q.law₀) := by
  intro ν Q E'
  obtain ⟨η,pos,cap,pay⟩:=physical_band_plan_rows_paid G P band E₁ c hr inside
  refine ⟨η,pos,cap,?_⟩
  intro α sm chart test u v
  obtain ⟨_,_,rows⟩:=pay α sm chart u v test 0 0
  exact fun h₀ hh hd z hz=>(rows h₀ hh hd).1 z hz


end IntegratedObservationRemainder

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
