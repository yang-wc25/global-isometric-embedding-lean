import CriticalEmbedding.Coefficients.Shape.InitialDemand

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
section ReachedPhysicalCoefficients
open CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09
open Endpoint GaussianPrimary MeasureTheory Metric IsManifold CriticalEmbedding.Convergence
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)
variable (H₁:ReachedGaussianTarget R E₀)

/-- At a fixed material center the motional observation scale is the
square of the packet width. Rescaling the observation variable costs
exactly one inverse width per spatial derivative of the offset profile. -/
private theorem fixed_center_observer_jet (f:Model→ℝ) (c y:Model) (d:ℝ) (hd:0<d) (k:ℕ) :
    (d^2)^k*‖iteratedFDeriv ℝ k (fun z:Model=>f (d⁻¹ • (z-c))) (c+d•y)‖=
      d^k*‖iteratedFDeriv ℝ k f y‖ := by
  let g:=fun z:Model=>f (d⁻¹ • (z-c))
  have same:(fun t:Model=>g ((c+d•y)+d•t))=(fun t:Model=>f (y+(1:ℝ)•t)):=by
    funext t
    dsimp only [g]
    rw [show c+d•y+d•t-c=d•(y+t) by rw [smul_add]; abel,smul_smul,inv_mul_cancel₀ hd.ne',one_smul,one_smul]
  have a:=norm_material_dilated_jet g (c+d•y) ⟨d,hd⟩ k
  have b:=norm_material_dilated_jet f y ⟨1,one_pos⟩ k
  change ‖iteratedFDeriv ℝ k (fun t:Model=>g ((c+d•y)+d•t)) 0‖=_ at a
  rw [same] at a
  simp only [one_pow,one_mul] at b
  have scale:d^k*‖iteratedFDeriv ℝ k g (c+d•y)‖=‖iteratedFDeriv ℝ k f y‖:=a.symm.trans b
  change _*(‖iteratedFDeriv ℝ k g (c+d•y)‖)=_
  rw [pow_two,mul_pow,mul_assoc,scale]

theorem fixed_parameter_offset_jet {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f:X×Model→Y) (reg:ContDiff ℝ ∞ f) (p:X) (y:Model) (k:ℕ) :
    ‖iteratedFDeriv ℝ k (fun t:Model=>f (p,t)) y‖≤‖iteratedFDeriv ℝ k f (p,y)‖ := by
  let L:=ContinuousLinearMap.inr ℝ X Model
  let g:=fun z:X×Model=>f ((p,(0:Model))+z)
  have sm:ContDiff ℝ ∞ g:=reg.comp (contDiff_const.add contDiff_id)
  have eqn : g ∘ L = (fun t : Model => f (p,t)) := by
    funext t
    simp [g,L]
  have tr:iteratedFDeriv ℝ k g (L y)=iteratedFDeriv ℝ k f (p,y):=by
    simpa [g,L] using iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) k (p,(0:Model)) (L y)
  have jet:=L.iteratedFDerivWithin_comp_right (sm.contDiffOn (s:=univ)) uniqueDiffOn_univ
    (by simpa only [preimage_univ] using (uniqueDiffOn_univ:UniqueDiffOn ℝ (univ:Set Model)))
    (mem_univ (L y)) (i:=k) (by simp)
  simp only [preimage_univ,iteratedFDerivWithin_univ,eqn,tr] at jet
  rw [jet]
  apply ((iteratedFDeriv ℝ k f (p,y)).norm_compContinuousLinearMap_le (fun _:Fin k=>L)).trans
  have normL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t=>by simp [L])
  have prodL:(∏_i:Fin k,‖L‖)≤1:=by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using pow_le_one₀ (norm_nonneg L) normL
  simpa only [mul_one] using mul_le_mul_of_nonneg_left prodL (norm_nonneg (iteratedFDeriv ℝ k f (p,y)))

/-- Every observer derivative at fixed center is a derivative in the offset
of the original normalized Gaussian. The same early parameter body pays
arbitrarily many such derivatives from the Gaussian value and damping
alone. The displayed estimate is at the true scale d squared. -/
theorem fixed_center_gaussian_observer_price {X:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate value:ℝ) (positive:0<rate)
    (cut:A.cutoff=(groundParameterMenu n rate value positive).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate value positive).coordinate)
    (levels:A.grade=(groundParameterMenu n rate value positive).grade)
    (powers:A.powers=(groundParameterMenu n rate value positive).powers)
    (ν:ℝ) (hν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N:ℕ)
    (a:X) (gain:ℝ) (hg:0<gain) (hw:|(A.mark a).width|≤1) (weight:|(A.mark a).weight|≤gain)
    (params:‖((A.mark a).frequency,((A.mark a).damping,((A.mark a).chirp,
      ((A.mark a).realCoeff 0,(A.mark a).imagCoeff 0))))‖≤value)
    (floor:∀u:Model,rate*‖u‖^2≤(A.mark a).damping u u)
    (d:ℝ) (hd:d∈Ioc (0:ℝ) 1) (c y:Model) (k:ℕ) (hk:k≤N) :
    let F:=fun z:Model=>cutTranslatedPacketSlot A slot (d^ν) (a,d⁻¹ • (z-c))
    (d^2)^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤d^k*
      (2*gain*groundParameterPrice rate value positive ν hν test slot N 0*
        Real.exp (-(rate/2)*‖y‖^2)) := by
  intro F
  let menu:=groundParameterMenu n rate value positive
  let p:=normalizedGroundParameter gain (A.mark a)
  let uncut:=translatedPacketSlot menu slot
  let field:=cutTranslatedPacketSlot menu slot (d^ν)
  have su:ContDiff ℝ ∞ uncut:=by
    rw [show uncut=cutTranslatedPacketSlot menu slot 0 from (cut_slot_at_zero menu test slot).symm]
    exact cutTranslatedPacketSlot_regular menu test slot 0
  have sc:ContDiff ℝ ∞ field:=cutTranslatedPacketSlot_regular menu test slot _
  have member:p∈menu.parameters:=normalizedGroundParameter_mem gain rate value (A.mark a) hg hw weight params floor
  have bought:=(ground_parameter_slot_prices rate value positive ν hν test slot N 0).choose_spec.2
    p member y k hk
  let B:=groundParameterPrice rate value positive ν hν test slot N 0*Real.exp (-(rate/2)*‖y‖^2)
  have full:‖iteratedFDeriv ℝ k uncut (p,y)‖≤B:=bought.1
  have diff:‖iteratedFDeriv ℝ k (field-uncut) (p,y)‖≤B:=by
    simpa only [pow_zero,one_mul] using bought.2 d hd
  rw [iteratedFDeriv_sub_apply (sc.contDiffAt.of_le (by simp)) (su.contDiffAt.of_le (by simp))] at diff
  have cf:‖iteratedFDeriv ℝ k field (p,y)‖≤B+B:=by
    let U₀:=iteratedFDeriv ℝ k uncut (p,y)
    let V₀:=iteratedFDeriv ℝ k field (p,y)
    calc
      ‖V₀‖=‖(V₀-U₀)+U₀‖:=by rw [sub_add_cancel]
      _≤‖V₀-U₀‖+‖U₀‖:=norm_add_le _ _
      _≤_:=add_le_add diff full
  have slicebd:‖iteratedFDeriv ℝ k (fun t:Model=>field (p,t)) y‖≤B+B:=
    (fixed_parameter_offset_jet field sc p y k).trans cf
  let f:=fun t:Model=>cutTranslatedPacketSlot A slot (d^ν) (a,t)
  have identity:f=gain • (fun t:Model=>field (p,t)):=by
    funext t
    exact ground_parameter_cut_slot A rate value positive gain hg cut coords levels powers test slot (d^ν) a t
  have smoothSlice:ContDiff ℝ ∞ (fun t:Model=>field (p,t)):=sc.comp (contDiff_const.prodMk contDiff_id)
  have priced:‖iteratedFDeriv ℝ k f y‖≤gain*(B+B):=by
    rw [identity,iteratedFDeriv_const_smul_apply' (smoothSlice.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left slicebd hg.le
  change (d^2)^k*‖iteratedFDeriv ℝ k (fun z:Model=>f (d⁻¹ • (z-c))) (c+d•y)‖≤_
  rw [fixed_center_observer_jet f c y d hd.1 k]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd.1.le k)
  exact priced.trans_eq (by dsimp [B];ring)

abbrev FrozenGaussianTuple (n:ℕ) :=
  StrongDual ℝ (CriticalEmbedding.E n) × (ChartForm (CriticalEmbedding.E n) ×
    (ChartForm (CriticalEmbedding.E n) × (CriticalEmbedding.E (criticalDim n) ×
      CriticalEmbedding.E (criticalDim n))))

/-- Width and material density are fixed at this site. Frequency, both
quadratic forms, both ground vectors and the observation offset still
enter the nonlinear Gaussian together. -/
def groundFixedWidthSlot (rate value:ℝ) (positive:0<rate)
    (slot:(Model×Model)⊕Option Model) (radius width density gain:ℝ)
    (p:FrozenGaussianTuple n×Model) : ℝ :=
  gain*cutTranslatedPacketSlot (groundParameterMenu n rate value positive) slot radius
    (((width,density/gain),p.1),p.2)

theorem groundFixedWidthSlot_prices (rate value:ℝ) (positive:0<rate)
    (ν:ℝ) (hν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model)
    (J:ℕ) (d:ℝ) (hd:d∈Ioc (0:ℝ) 1) (density gain:ℝ) (gp:0<gain) :
    let menu:=groundParameterMenu n rate value positive
    let slotRead:=groundFixedWidthSlot rate value positive slot (d^ν) d density gain
    let price:=2*gain*groundParameterPrice rate value positive ν hν test slot J 0
    ContDiff ℝ ∞ slotRead ∧ 0<price ∧
    ∀G:FrozenGaussianTuple n,((d,density/gain),G)∈menu.parameters →
    ∀Y:Model,∀j≤J,‖iteratedFDeriv ℝ j slotRead (G,Y)‖≤price*Real.exp (-(rate/2)*‖Y‖^2) := by
  intro menu slotRead price
  let add:GroundParameterSpace n×Model:=(((d,density/gain),0),0)
  let L:(FrozenGaussianTuple n×Model)→L[ℝ](GroundParameterSpace n×Model):=
    ((ContinuousLinearMap.inr ℝ (ℝ×ℝ) (FrozenGaussianTuple n)).comp
      (ContinuousLinearMap.fst ℝ _ Model)).prod (ContinuousLinearMap.snd ℝ _ Model)
  let cut:=cutTranslatedPacketSlot menu slot (d^ν)
  let uncut:=translatedPacketSlot menu slot
  have cs:ContDiff ℝ ∞ cut:=cutTranslatedPacketSlot_regular menu test slot _
  have us:ContDiff ℝ ∞ uncut:=by
    rw [show uncut=cutTranslatedPacketSlot menu slot 0 from (cut_slot_at_zero menu test slot).symm]
    exact cutTranslatedPacketSlot_regular menu test slot _
  have embed(p:FrozenGaussianTuple n×Model):add+L p=(((d,density/gain),p.1),p.2):=by simp [add,L]
  have nL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change max (max ‖(0:ℝ×ℝ)‖ ‖p.1‖) ‖p.2‖≤1*max ‖p.1‖ ‖p.2‖
    simp)
  have identity:slotRead=gain • (fun p:FrozenGaussianTuple n×Model=>cut (add+L p)):=by
    funext p;rw [Pi.smul_apply,embed];rfl
  have js:ContDiff ℝ ∞ (fun p:FrozenGaussianTuple n×Model=>cut (add+L p)):=
    cs.comp (contDiff_const.add L.contDiff)
  have early:0<groundParameterPrice rate value positive ν hν test slot J 0:=
    (ground_parameter_slot_prices rate value positive ν hν test slot J 0).choose_spec.1
  refine ⟨by rw [identity];exact js.const_smul _,mul_pos (mul_pos (by norm_num) gp) early,?_⟩
  intro G hG Y j hj
  let p:FrozenGaussianTuple n×Model:=(G,Y)
  let B:=groundParameterPrice rate value positive ν hν test slot J 0*Real.exp (-(rate/2)*‖Y‖^2)
  have prices:=(ground_parameter_slot_prices rate value positive ν hν test slot J 0).choose_spec.2
    _ hG Y j hj
  have unc:‖iteratedFDeriv ℝ j uncut (add+L p)‖≤B:=by simpa only [embed] using prices.1
  have diff:‖iteratedFDeriv ℝ j (cut-uncut) (add+L p)‖≤B:=by
    rw [embed];simpa only [pow_zero,one_mul] using prices.2 d hd
  rw [iteratedFDeriv_sub_apply (cs.contDiffAt.of_le (by simp)) (us.contDiffAt.of_le (by simp))] at diff
  have both:‖iteratedFDeriv ℝ j cut (add+L p)‖≤B+B:=by
    calc
      _=‖(iteratedFDeriv ℝ j cut (add+L p)-iteratedFDeriv ℝ j uncut (add+L p))+
          iteratedFDeriv ℝ j uncut (add+L p)‖:=by rw [sub_add_cancel]
      _≤_:= (norm_add_le _ _).trans (add_le_add diff unc)
  have slice:=material_affine_slice_jet cut cs add L p j
  rw [identity,iteratedFDeriv_const_smul_apply' (js.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos gp,slice]
  apply (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ j cut (add+L p)).norm_compContinuousLinearMap_le
    (fun _:Fin j=>L)) gp.le).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)).trans both) gp.le).trans_eq
  dsimp only [price,B];ring

theorem fixed_center_observer_jet_eq (f:Model→ℝ) (regular:ContDiff ℝ ∞ f)
    (c Y:Model) (d:ℝ) (positive:0<d) (m:ℕ) :
    iteratedFDeriv ℝ m (fun q:Model=>f (d⁻¹ • (q-c))) (c+d • Y)=
      (d⁻¹)^m • iteratedFDeriv ℝ m f Y := by
  let L:=d⁻¹ • ContinuousLinearMap.id ℝ Model
  let offset:=-(d⁻¹ • c)
  have mk(q:Model):offset+L q=d⁻¹ • (q-c):=by
    change -(d⁻¹ • c)+d⁻¹ • q=_
    rw [smul_sub];abel
  have point:offset+L (c+d • Y)=Y:=by
    rw [mk,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ positive.ne',one_smul]
  have eqn:=material_affine_slice_jet f regular offset L (c+d • Y) m
  rw [point] at eqn
  simp only [mk] at eqn
  rw [eqn]
  apply ContinuousMultilinearMap.ext
  intro args
  change (iteratedFDeriv ℝ m f Y) (fun j=>d⁻¹ • args j)=(d⁻¹)^m • (iteratedFDeriv ℝ m f Y) args
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ m f Y).toMultilinearMap.map_smul_univ (fun _:Fin m=>d⁻¹) args

/-- Cubature of one of the four actual Hermitian slots uses a single
rule at the fixed spatial site. Its derivatives may run over the
whole observer space. The spatial price keeps the original Gaussian
tail, including for observation points far from the center. -/
theorem ReachedGaussianPartition.unit_fixed_moment_slot
    (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:(R i.val).packet.PolynomialGaussianBounds (R i.val).packet.samplingRadius rate value)
    (body:∀θ:nativeMomentBody (R i.val).packet.arity,θ.val∈(R i.val).packet.commonBody)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (degree slots m:ℕ) (cost coord:ℝ)
    (paid:(R i.val).packet.FrozenMomentResponses degree m cost coord)
    (rule:NativeFixedMomentPacket (R i.val).packet.arity degree slots) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let actual:=originalPositionMenu Q a unit
    let d:=Real.sqrt (h^x)
    let J:=degree+1+m
    let gain:=max 1 (P.density a:ℝ)
    let profile:=2*gain*groundParameterPrice rate value positive ν (physical_band_radius par band).1 test slot J 0
    let fee:=(nativeMomentHaar P.arity).real univ*
      (2*(m.factorial:ℝ)*((J.factorial:ℝ)*profile*(max 1 cost)^J*coord^J)*
        coord^(degree+1)/(degree.factorial:ℝ))
    ∀c∈(E₀.equation R i).domain,∀Y:Model,
      let jets:=fun θ:nativeMomentBody P.arity=>iteratedFDeriv ℝ m
        (fun z:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),d⁻¹ • (z-c))) (c+d • Y)
      (h^x)^m*‖rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)‖≤
        d^m*(fee*P.samplingRadius^(degree+1)*Real.exp (-(rate/2)*‖Y‖^2)) := by
  classical
  intro P G ν Q unit actual d J gain profile fee c hc Y jets
  let density:ℝ:=P.density a
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) 1:=⟨dd,admitted.1⟩
  have window:c∈P.window:=(R i.val).subset hc
  let response:=groundFixedWidthSlot rate value positive slot (d^ν) d density gain
  obtain ⟨smooth,pricePos,charged⟩:=groundFixedWidthSlot_prices rate value positive
    ν (physical_band_radius par band).1 test slot J d legal density gain gp
  let tail:=Real.exp (-(rate/2)*‖Y‖^2)
  have densityBound:|density|≤gain:=by rw [abs_of_nonneg (P.density a).property];exact le_max_right _ _
  have price (θ:nativeMomentBody P.arity) (t:ℝ) (ht:t∈Icc (0:ℝ) P.samplingRadius) (k:ℕ) (hk:k≤J):
      let mark:=P.sheetPolynomial a 1 (c,(P.original a).offset c+t • θ.val a) d
      ‖iteratedFDeriv ℝ k response ((mark.frequency,(mark.damping,(mark.chirp,
        (mark.realCoeff 0,mark.imagCoeff 0)))),Y)‖≤profile*tail:=by
    intro mark
    obtain ⟨floor,size⟩:=early c window a t ht ⟨θ.val a,body θ a (mem_univ a)⟩ d
    let marked:PolynomialMark (Fin 1) n (criticalDim n):={mark with weight:=density}
    have member:=normalizedGroundParameter_mem gain rate value marked gp
      (by change |d|≤1;rw [abs_of_pos dd];exact legal.2) densityBound size floor
    exact charged _ member Y k hk
  let marked:=fun θ:nativeMomentBody P.arity=>P.sheetPolynomial a 1
    (c,(P.original a).offset c+P.samplingRadius • θ.val a) d
  let offsetJets:=fun θ:nativeMomentBody P.arity=>
    let g:=marked θ
    iteratedFDeriv ℝ m (fun u:Model=>response ((g.frequency,(g.damping,(g.chirp,
      (g.realCoeff 0,g.imagCoeff 0)))),u)) Y
  have cubature:=paid a c window d slots rule response smooth Y (profile*tail)
    (mul_nonneg pricePos.le (Real.exp_pos _).le) price
  change ‖rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(nativeMomentHaar P.arity)‖≤_ at cubature
  have step:=E₀.sharedTargets R order 0 0
  let row:=step.coefficient R E₀ order 0 0 i a
  have thick:c∈row.compactCenters:=interior_subset ((step.thick R E₀ order 0 0 i a) (subset_closure hc))
  have rad:d^ν=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have equal (θ:nativeMomentBody P.arity) :
      (fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),u)) =
        fun u:Model=>let g:=marked θ
          response ((g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0)))),u) := by
    let p:=(θ.val,(d,c))
    let name:=actual.mark p
    have raw:=((step.coefficient_original_parameters R E₀ order 0 0 i a).1 ⟨θ.val,body θ⟩ c thick d).eq_of_nhds
    have wid:name.width=d:=congrArg PolynomialMark.width raw
    have wt₀:(unit.raw p).weight=1:=congrArg PolynomialMark.weight raw
    have wt:name.weight=density:=by
      change (E₀.unitPacket R order i a).density p*(unit.raw p).weight=density
      rw [(E₀.unitPacket_cylinder R order i a).2,wt₀,mul_one]
    have tuple:(name.frequency,(name.damping,(name.chirp,(name.realCoeff 0,name.imagCoeff 0))))=
        ((marked θ).frequency,((marked θ).damping,((marked θ).chirp,
          ((marked θ).realCoeff 0,(marked θ).imagCoeff 0)))):=by
      exact congrArg (fun g:PolynomialMark (Fin 1) n (criticalDim n)=>
        (g.frequency,(g.damping,(g.chirp,(g.realCoeff 0,g.imagCoeff 0))))) raw
    have parEq:normalizedGroundParameter gain name=
        ((d,density/gain),((marked θ).frequency,((marked θ).damping,((marked θ).chirp,
          ((marked θ).realCoeff 0,(marked θ).imagCoeff 0))))) :=by
      change ((name.width,name.weight/gain),_)=_;rw [wid,wt,tuple]
    funext u
    rw [←rad,ground_parameter_cut_slot actual rate value positive gain gp cut rfl rfl rfl
      test slot (d^ν) p u,parEq]
    rfl
  have move (θ:nativeMomentBody P.arity):jets θ=(d⁻¹)^m • offsetJets θ:=by
    let f:=fun u:Model=>cutTranslatedPacketSlot actual slot (h^par.β) ((θ.val,(d,c)),u)
    have regular:ContDiff ℝ ∞ f:=(cutTranslatedPacketSlot_regular actual test slot _).comp
      (contDiff_const.prodMk contDiff_id)
    change iteratedFDeriv ℝ m (fun z:Model=>f (d⁻¹ • (z-c))) (c+d • Y)=_
    rw [fixed_center_observer_jet_eq f regular c Y d dd m,show f=_ from equal θ]
  have moveAll:rule.atoms.read jets-∫θ,jets θ ∂(nativeMomentHaar P.arity)=
      (d⁻¹)^m • (rule.atoms.read offsetJets-∫θ,offsetJets θ ∂(nativeMomentHaar P.arity)):=by
    rw [smul_sub]
    congr 1
    · rw [funext move]
      exact rule.atoms.read_smul ((d⁻¹)^m) offsetJets
    · simp only [move,integral_smul]
  have square:d^2=h^x:=Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  rw [moveAll,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr dd.le) _),
    ←mul_assoc,←square,←mul_pow,show d^2*d⁻¹=d from by field_simp [dd.ne'] <;> ring]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg dd.le _)
  exact cubature.trans_eq (by dsimp only [fee];ring)

/-- The four fixed-center slots of the elected physical pair use only
the value of the original unit-sheet density. No width, angular, or
center derivative of this density or its Gaussian parameters is
needed, for any observer order. -/
theorem ReachedGaussianPartition.unit_powered_offset_price
    (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (N:ℕ) :
    let P:=(R i.val).packet
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let menu:=originalPositionMenu Q a unit
    let d:=Real.sqrt (h^x)
    ∀c∈(E₀.equation R i).domain,∀θ:P.commonBody,∀y:Model,∀k≤N,
      let F:=fun z:Model=>cutTranslatedPacketSlot menu slot (h^par.β) ((θ.val,(d,c)),d⁻¹ • (z-c))
      d^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤
        2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive ν
          (physical_band_radius par band).1 test slot N 0 * Real.exp (-(rate/2)*‖y‖^2) := by
  classical
  intro P G ν Q unit menu d c hc θ y k hk F
  let stage₀:=E₀.sharedTargets R order 0 0
  let row:=stage₀.coefficient R E₀ order 0 0 i a
  let p:=(θ.val,(d,c))
  let gain:=max 1 (P.density a:ℝ)
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) 1:=⟨dd,admitted.1⟩
  have thick:c∈row.compactCenters:=interior_subset ((stage₀.thick R E₀ order 0 0 i a) (subset_closure hc))
  have values:=stage₀.coefficient_original_parameters R E₀ order 0 0 i a
  have raw:=(values.1 θ c thick d).eq_of_nhds
  have price:=values.2 rate value early θ c thick d
  have wid:(menu.mark p).width=d:=congrArg PolynomialMark.width raw
  have wt:(unit.raw p).weight=1:=congrArg PolynomialMark.weight raw
  have size:|(menu.mark p).weight|≤gain:=by
    change |(E₀.unitPacket R order i a).density p*(unit.raw p).weight|≤_
    rw [(E₀.unitPacket_cylinder R order i a).2,wt,mul_one,abs_of_nonneg (P.density a).property]
    exact le_max_right _ _
  have rad:d^ν=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have bound:=fixed_center_gaussian_observer_price menu rate value positive cut rfl rfl rfl
    ν (physical_band_radius par band).1 test slot N p gain gp (by rw [wid,abs_of_pos dd];exact legal.2)
    size (price.2 0) price.1 d legal c y k hk
  dsimp only at bound
  rw [rad,pow_two,mul_pow,mul_assoc] at bound
  exact le_of_mul_le_mul_left bound (pow_pos dd k)

/-- Full original Hermitian reading with the center held fixed. Observer
derivatives at the physical scale acquire a power of the packet width in
every order. The cost of each of the four amplitude terms comes from the
chosen physical bumps, including the two differentiated masks. -/
theorem ReachedGaussianPartition.fixed_center_positive_hermitian_price
    (order p:ℕ) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:E₀.admitsBand R order par x h i a) (test:Fin n) (u v:Model)
    (N:ℕ) (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let maskFee:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*ampFee*ampFee)
    let price:=(∑s:Fin 4,2^N*maskFee*(2*max 1 (P.density a:ℝ)*
      groundParameterPrice rate value positive ν (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0))
    ∀ c∈(E₀.equation R i).domain,∀θ:P.commonBody,∀y:Model,c+d•y∈(E₀.equation R i).domain→
      let F:=fun z:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d z (d⁻¹ • (z-c)) θ
      ∀ k≤N,(h^x)^k*‖iteratedFDeriv ℝ k F (c+d•y)‖≤d^k*
        (max 0 (strength c)*price*Real.exp (-(rate/2)*‖y‖^2)) := by
  classical
  intro G P ν Q unit d α sm strength ampFee maskFee price c hc θ y zIn F
  let e:=site.chart (owner i.val)
  let z:=c+d•y
  let v₀:{s:ℝ//0<s}:=⟨d,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  have dd:0<d:=v₀.property
  have one:d≤1:=admitted.1
  let scalar:=max 0 (strength c)
  let α₀:=materialChartPart e α
  let mul₀:=fun s:Fin 4=>scaledMaskedMultiplier α₀ (w:ℝ) u v s
  let menu:=originalPositionMenu Q a unit
  let prof:=fun (s:Fin 4) (q:Model)=>cutTranslatedPacketSlot menu (maskedMomentSlot u v s)
    (h^par.β) ((θ.val,(d,c)),d⁻¹ • (q-c))
  let pref:=fun s:Fin 4=>d^(maskedMomentDegree s-maskedCutDerivativeCount s)*
    (d/(w:ℝ))^(maskedCutDerivativeCount s)
  let term:=fun (s:Fin 4) (q:Model)=>pref s • (mul₀ s q • prof s q)
  let expY:=Real.exp (-(rate/2)*‖y‖^2)
  let val:=fun s:Fin 4=>2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive ν
    (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0
  have prefNN(s):0≤pref s:=mul_nonneg (pow_nonneg dd.le _) (pow_nonneg (div_nonneg dd.le w.property.le) _)
  have prefOne(s):pref s≤1:=mul_le_one₀ (pow_le_one₀ dd.le one)
    (pow_nonneg (div_nonneg dd.le w.property.le) _) (pow_le_one₀ (div_nonneg dd.le w.property.le)
      ((div_le_one w.property).mpr within))
  have scalarNN:0≤scalar:=le_max_left _ _
  have factor(s):pref s*(w:ℝ)^(maskedCutDerivativeCount s)=d^(maskedMomentDegree s):=by
    have cnt:maskedCutDerivativeCount s≤maskedMomentDegree s:=by fin_cases s <;> decide
    dsimp only [pref]
    rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne'),←pow_add,Nat.sub_add_cancel cnt]
  have posScale:Q.radius a d=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have center (q:Model):q-d•(d⁻¹ • (q-c))=c:=by
    rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]
    abel
  have epos:z∈e.target:=(E₀.equation R i).inside zIn
  have same:F=ᶠ[𝓝 z] scalar • (fun q=>∑s:Fin 4,term s q):=by
    filter_upwards [e.open_target.mem_nhds epos] with q hq
    have hd:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    have buf:(d,c)∈unit.buffer:=by
      change (d,c)∈(E₀.unitPacket R order i a).buffer
      rw [(E₀.unitPacket_cylinder R order i a).1]
      exact hc
    have exactRows:=materialPlanHermitianRead_slots Q a unit α sm test u v hd q (d⁻¹ • (q-c))
      hq (fun _=>by rw [center];exact buf) θ
    dsimp only at exactRows
    rw [posScale,center] at exactRows
    change reachedPositiveHermitianRead Q a unit strength α sm u v d q (d⁻¹ • (q-c)) θ=scalar*_
    rw [reachedPositiveHermitianRead_scale,center,exactRows]
    apply congrArg (scalar*·)
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [term,mul₀,scaledMaskedMultiplier,prof,smul_eq_mul]
    rw [←factor s]
    ring
  have maskAll:=E₀.selected_mask_prices R i w v₀ bumps within siteSmall u v N
  have asmooth:ContDiff ℝ ∞ α₀:=((E₀.amplitude_data R).2.2.1 i).1
  have ms(s):ContDiff ℝ ∞ (mul₀ s):=contDiff_const.mul (maskedMultiplier_smooth α₀ asmooth u v s)
  have gs(s):ContDiff ℝ ∞ (prof s):=(cutTranslatedPacketSlot_regular menu test _ _).comp
    (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul _))
  have ts(s):ContDiff ℝ ∞ (term s):=((ms s).smul (gs s)).const_smul _
  have sumReg:ContDiff ℝ ∞ (fun q=>∑s:Fin 4,term s q):=ContDiff.sum (fun s _=>ts s)
  have single(s):WeightedJetBound N v₀ ({z}:Set Model) (term s) (2^N*maskFee*(val s*expY)):=by
    have raw:=E₀.unit_powered_offset_price R order i a cut rate value positive early par band hp
      admitted test (maskedMomentSlot u v s) N c hc θ y
    have gh:WeightedJetBound N v₀ ({z}:Set Model) (prof s) (val s*expY):=by
      refine ⟨(mul_nonneg (pow_nonneg dd.le 0) (norm_nonneg _)).trans (raw 0 (Nat.zero_le _)),?_⟩
      intro k hk t ht
      have eq:t=z:=Set.mem_singleton_iff.mp ht
      subst t
      exact raw k hk
    have mh:WeightedJetBound N v₀ ({z}:Set Model) (mul₀ s) maskFee:=
      ⟨(maskAll s).1,fun k hk t ht=>(maskAll s).2 k hk t (by
        rw [Set.mem_singleton_iff.mp ht];exact zIn)⟩
    have both:=weighted_jet_scalar_product (mul₀ s) (prof s) isOpen_univ (ms s).contDiffOn
      (gs s).contDiffOn (subset_univ ({z}:Set Model)) v₀ N mh gh
    have scaled:=weighted_jet_fixed_scalar (fun t=>mul₀ s t • prof s t) isOpen_univ
      ((ms s).smul (gs s)).contDiffOn (subset_univ ({z}:Set Model)) v₀ N both (pref s)
    have upper:|pref s| * (2^N*maskFee*(val s*expY))≤2^N*maskFee*(val s*expY):=by
      rw [abs_of_nonneg (prefNN s)]
      exact mul_le_of_le_one_left both.1 (prefOne s)
    exact ⟨scaled.1.trans upper,fun k hk t ht=>(scaled.2 k hk t ht).trans upper⟩
  intro k hk
  have sumEstimate:d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖≤price*expY:=by
    rw [iteratedFDeriv_fun_sum_apply (f:=term) (u:=Finset.univ)
      (fun s _=>(ts s).contDiffAt.of_le (by simp))]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg dd.le k)).trans
    rw [Finset.mul_sum]
    change _≤(∑s:Fin 4,2^N*maskFee*val s)*expY
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _=>((single s).2 k hk z (Set.mem_singleton z)).trans_eq (by ring)
  have intensity:0≤h^x:=Real.rpow_nonneg hp.le _
  have native:h^x=d^2:=(Real.sq_sqrt intensity).symm
  rw [native,pow_two,mul_pow,mul_assoc,(same.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (sumReg.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_nonneg scalarNN]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg dd.le k)
  calc
    _=scalar*(d^k*‖iteratedFDeriv ℝ k (fun q=>∑s:Fin 4,term s q) z‖):=by ring
    _≤scalar*(price*expY):=mul_le_mul_of_nonneg_left sumEstimate scalarNN
    _=_:=by ring


theorem compact_fixed_parameter_regular_jet
    {A X T:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ₁:Measure T) [IsFiniteMeasure μ₁] (key:T→A) (continuousKey:Continuous key)
    (V:A×X→ℝ) (regular:ContDiff ℝ ∞ V) (k:ℕ) (z:X) :
    ContDiff ℝ k (fun x:X=>∫ c:T,V (key c,x) ∂μ₁) ∧
    iteratedFDeriv ℝ k (fun x:X=>∫ c:T,V (key c,x) ∂μ₁) z=
      ∫ c:T,iteratedFDeriv ℝ k (fun x:X=>V (key c,x)) z ∂μ₁ := by
  let L:=ContinuousLinearMap.inr ℝ A X
  have slice (c:A) (x:X) (j:ℕ):iteratedFDeriv ℝ j (fun y:X=>V (c,y)) x=
      (iteratedFDeriv ℝ j V (c,x)).compContinuousLinearMap (fun _=>L):=by
    have same (y:X):(c,(0:X))+L y=(c,y):=by simp [L]
    simpa only [same] using material_affine_slice_jet V regular (c,0) L x j
  let obs:NativeMeanObservation T X ℝ k:=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun c x=>V (key c,x)
      regular:=fun c=>(regular.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint:=by
        intro j _
        let read:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=ℝ) (fun _:Fin j=>L)
        have sc:Continuous (fun w:X×T=>(key w.2,w.1)):=(continuousKey.comp continuous_snd).prodMk continuous_fst
        exact (read.continuous.comp ((regular.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).continuous.comp sc)).continuousOn.congr
          (fun w _=>slice _ _ _) }
  exact ⟨contDiffOn_univ.mp (obs.mean_regular μ₁),obs.mean_jet μ₁ k le_rfl (Set.mem_univ z)⟩

theorem compact_fixed_parameter_jet
    {A X T:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ₁:Measure T) [IsFiniteMeasure μ₁] (key:T→A) (continuousKey:Continuous key)
    (V:A×X→ℝ) (regular:ContDiff ℝ ∞ V) (k:ℕ) (z:X) :
    iteratedFDeriv ℝ k (fun x:X=>∫ c:T,V (key c,x) ∂μ₁) z=
      ∫ c:T,iteratedFDeriv ℝ k (fun x:X=>V (key c,x)) z ∂μ₁ :=
  (compact_fixed_parameter_regular_jet μ₁ key continuousKey V regular k z).2


/-- The two prices of a physical slot. The first is for its width
remainder, and the second for its lattice spacing. The sheet density
is a linear factor outside this pair. -/
def originalFrozenGridFees (n₁:ℕ) (J q k Ngrid:ℕ) (test:Fin n₁)
    (slot:(CriticalEmbedding.E n₁×CriticalEmbedding.E n₁)⊕Option (CriticalEmbedding.E n₁))
    (rate cap ν mass joint:ℝ) (positive:0<rate) (posν:0<ν) : ℝ×ℝ :=
  let N₀:=J+(q+1)
  let L:=max 1 joint
  let B:=(N₀.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N₀ (q+1)*L^N₀
  let T:=(1+mass)*B*(1+((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
  let fixed:=fun b:ℕ=>∑l:Fin (q+1),
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose*L^l.val
  let esc:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let M:=(exists_original_gaussian_grid_mass n₁ (rate/8) (by positivity)).choose
  let Q:=(exists_translated_lattice_quadrature_bound_banach n₁ Ngrid).choose
  ((T+mass*fixed 0*esc)*(M+∫y:CriticalEmbedding.E n₁,Real.exp (-(rate/8)*‖y‖^2)),
   Q*(∑l∈Finset.range (Ngrid+n₁+1+1),mass*fixed l)*∫y:CriticalEmbedding.E n₁,Real.exp (-(rate/4)*‖y‖^2))

theorem originalFrozenGridFees_positive (J q k Ngrid:ℕ) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (rate cap ν mass joint:ℝ) (positive:0<rate)
    (posν:0<ν) (hn:0≤mass) :
    0≤(originalFrozenGridFees n J q k Ngrid test slot rate cap ν mass joint positive posν).1 ∧
    0≤(originalFrozenGridFees n J q k Ngrid test slot rate cap ν mass joint positive posν).2 := by
  let L:=max 1 joint
  let sum:=fun b:ℕ=>∑l:Fin (q+1),
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose*L^l.val
  have nl:0≤L:=zero_le_one.trans (le_max_left _ _)
  have f (b:ℕ):0≤sum b:=Finset.sum_nonneg fun l _=>mul_nonneg
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose_spec.1.le (pow_nonneg nl _)
  have p:0≤groundParameterPrice rate cap positive ν posν test slot (J+(q+1)) (q+1):=
    (ground_parameter_slot_prices rate cap positive ν posν test slot (J+(q+1)) (q+1)).choose_spec.1.le
  have m:0<(exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose:=
    (exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose_spec.1
  have c:0<(exists_translated_lattice_quadrature_bound_banach n Ngrid).choose:=
    (exists_translated_lattice_quadrature_bound_banach n Ngrid).choose_spec.1
  have total:0≤∑j∈Finset.range (Ngrid+n+1+1),mass*sum j:=
    Finset.sum_nonneg fun j _=>mul_nonneg hn (f j)
  have i₄:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  have i₈:0≤∫y:Model,Real.exp (-(rate/8)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  dsimp only [originalFrozenGridFees]
  change 0≤((_+mass*sum 0*_)*_) ∧ 0≤(_*(∑j∈Finset.range (Ngrid+n+1+1),mass*sum j)*_)
  have h:=f 0
  constructor <;> positivity

/-- The complete fixed-center field, restricted to the closed physical
site set before taking its center integral. -/
def frozenSourceGridError {Ω:Type*} [MeasurableSpace Ω] {Kθ:Set Ω}
    (μ:Measure ↥Kθ) (V:((Ω×(ℝ×Model))×Model)→ℝ) (K:Set Model) (compact:IsCompact K)
    (step:{s:ℝ//0<s}) (d:ℝ) (z:Model):ℝ :=
  let field:=fun c:Model=>∫θ:Kθ,V ((θ.val,(d,c)),siteOffset d z c) ∂μ
  ((step:ℝ)/d)^n*(∑m∈physicalLatticeSites K compact step,field (physicalLatticeSite (step:ℝ) m))-
    (d^n)⁻¹*(∫c in K,field c)

theorem frozenSourceGridError_jet {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω} (μ:Measure ↥Kθ) [IsFiniteMeasure μ]
    (angle:IsCompact Kθ) (V:((Ω×(ℝ×Model))×Model)→ℝ) (regular:ContDiff ℝ ∞ V)
    (K:Set Model) (ck:IsCompact K) (step:{s:ℝ//0<s}) (d:ℝ) :
    ContDiff ℝ ∞ (frozenSourceGridError μ V K ck step d) ∧ ∀z:Model,∀k:ℕ,
      let field:=fun (c x:Model)=>∫θ:Kθ,V ((θ.val,(d,c)),siteOffset d x c) ∂μ
      let jet:=fun c:Model=>iteratedFDeriv ℝ k (field c) z
      iteratedFDeriv ℝ k (frozenSourceGridError μ V K ck step d) z=
        (((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K ck step,jet (physicalLatticeSite (step:ℝ) m))-
          (d^n)⁻¹ • ∫c in K,jet c := by
  classical
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp angle
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  let μc:Measure K:=Measure.comap Subtype.val volume
  letI:IsFiniteMeasure μc:=by
    constructor
    rw [μc,Measure.comap_subtype_coe_apply ck.measurableSet,Set.image_univ,Subtype.range_coe]
    exact ck.measure_lt_top
  let G:=fun t:Ω×(Model×Model)=>V ((t.1,(d,t.2.1)),siteOffset d t.2.2 t.2.1)
  have sg:ContDiff ℝ ∞ G:=regular.comp (by dsimp [siteOffset];fun_prop)
  let H:=angularIntegral μ ((↑):Kθ→Ω) G
  have sh:ContDiff ℝ ∞ H:=angularIntegral_smooth μ _ continuous_subtype_val G sg
  let part:=fun c z:Model=>H (c,z)
  have each(c:Model):ContDiff ℝ ∞ (part c):=sh.comp (contDiff_const.prodMk contDiff_id)
  let total:=angularIntegral μc ((↑):K→Model) H
  have st:ContDiff ℝ ∞ total:=angularIntegral_smooth μc _ continuous_subtype_val H sh
  let sites:=physicalLatticeSites K ck step
  let discrete:=fun z:Model=>∑m∈sites,part (physicalLatticeSite (step:ℝ) m) z
  have sd:ContDiff ℝ ∞ discrete:=ContDiff.sum fun m _=>each _
  have eqn:frozenSourceGridError μ V K ck step d=(((step:ℝ)/d)^n) • discrete-(d^n)⁻¹ • total:=by
    funext z
    change _=_-((d^n)⁻¹*(∫c:K,H (c.val,z) ∂μc))
    rw [μc,integral_subtype_comap ck.measurableSet (fun c:Model=>H (c,z))];rfl
  rw [eqn]
  refine ⟨(sd.const_smul _).sub (st.const_smul _),?_⟩
  intro z k field jet
  rw [iteratedFDeriv_sub_apply ((sd.const_smul _).contDiffAt.of_le (by simp)) ((st.const_smul _).contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (sd.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (st.contDiffAt.of_le (by simp))]
  change _ • iteratedFDeriv ℝ k (fun z=>∑m∈sites,part (physicalLatticeSite (step:ℝ) m) z) z-
    _ • iteratedFDeriv ℝ k (fun x:Model=>∫c:K,H (c.val,x) ∂μc) z=_
  rw [iteratedFDeriv_fun_sum_apply (fun m _=>(each _).contDiffAt.of_le (by simp)),
    compact_fixed_parameter_jet μc ((↑):K→Model) continuous_subtype_val H sh,
    μc,integral_subtype_comap ck.measurableSet (fun c:Model=>iteratedFDeriv ℝ k (part c) z)]
  rfl


private theorem frozen_sheet_fees {I:Type*} (levels:Finset I) {a b μ M gain T E X Y Q S H:ℝ}
    (fixed:I→ℝ) (hm:0≤μ) (upper:μ≤M) (ha:0≤a) (hb:0≤b) (hg:0≤gain)
    (ht:0≤T) (he:0≤E) (hx:0≤X) (hy:0≤Y) (hq:0≤Q) (hs:0≤S)
    (hH:0≤H) (hfixed:∀i∈levels,0≤fixed i) :
    a*((1+μ)*(gain*T)*H+gain*μ*X*E)*S+
        b*(Q*(∑i∈levels,gain*μ*fixed i)*Y) ≤
      gain*(a*(((1+M)*T*H+M*X*E)*S)+b*(Q*(∑i∈levels,M*fixed i)*Y)) := by
  have first:(1+μ)*T*H+μ*X*E≤(1+M)*T*H+M*X*E:=by
    gcongr
  have second:(∑i∈levels,μ*fixed i)≤∑i∈levels,M*fixed i:=
    Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right upper (hfixed i hi)
  have pull:(∑i∈levels,gain*μ*fixed i)=gain*(∑i∈levels,μ*fixed i):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>mul_assoc _ _ _
  rw [pull]
  calc
    _=gain*(a*(((1+μ)*T*H+μ*X*E)*S)+b*(Q*(∑i∈levels,μ*fixed i)*Y)):=by ring
    _≤_:=by gcongr

/-- At the physical observer scale the two errors use one early price
pair and a single linear sheet-density factor. The quadrature order is
independent of the paid order of the spatial material. -/
theorem ReachedGaussianTarget.original_grid_error_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate cap:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q Ngrid:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee mass:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let K:=closedBall c w
    let ν:=2*P.β/x
    let fees:=fun k:ℕ=>originalFrozenGridFees n J q k Ngrid test slot rate cap ν mass jointFee
      positive (physical_band_radius P band).1
    G.law₀.real univ≤mass →
    WeightedJetBound (J+(q+1)) v (packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)) row.density densityFee →
    (∀U⊆packet.window,packet.JointCoefficientPrice (J+(q+1)) v U jointFee) →
    ∀h:ℝ,0<h→E₀.admitsBand R order P x h i a→
    let d:=Real.sqrt (h^x)
    let V:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h^P.β)
    d≤(v:ℝ)→∀step:{s:ℝ//0<s},(step:ℝ)≤d →
      WeightedJetBound J ⟨d^2,by dsimp [d];positivity⟩ (closedBall c (w/2))
        (frozenSourceGridError G.law₀ V K (isCompact_closedBall _ _) step d)
        (max 1 densityFee*((d/(v:ℝ))^(q+1)*(∑k:Fin (J+1),(fees k.val).1)+
          ((step:ℝ)/d)^Ngrid*(∑k:Fin (J+1),(fees k.val).2))) := by
  classical
  intro G packet row c w K ν fees limit density joint h hh bandAdmitted d V small step fine
  letI:=G.law₀_finite
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hν:0<ν:=(physical_band_radius P band).1
  have μpos:0≤G.law₀.real univ:=measureReal_nonneg
  have Mpos:0≤mass:=μpos.trans limit
  have gpos:0≤max 1 densityFee:=zero_le_one.trans (le_max_left _ _)
  have nn(k:ℕ):0≤(fees k).1 ∧ 0≤(fees k).2:=
    originalFrozenGridFees_positive J q k Ngrid test slot rate cap ν mass jointFee positive hν Mpos
  have sm:=cutTranslatedPacketSlot_regular (originalPositionMenu G a row) test slot (h^P.β)
  have gr:=frozenSourceGridError_jet G.law₀ G.compactAngle V sm K (isCompact_closedBall _ _) step d
  have h₁:0≤(d/(v:ℝ))^(q+1):=pow_nonneg (div_nonneg dd.le v.property.le) _
  have h₂:0≤((step:ℝ)/d)^Ngrid:=pow_nonneg (div_nonneg step.property.le dd.le) _
  refine ⟨mul_nonneg gpos (add_nonneg (mul_nonneg h₁ (Finset.sum_nonneg fun l _=>(nn l.val).1))
    (mul_nonneg h₂ (Finset.sum_nonneg fun l _=>(nn l.val).2))),?_⟩
  intro k hk z hz
  let Gc:=fun (c₁ x₁:Model)=>∫θ:packet.commonBody,V ((θ.val,(d,c₁)),siteOffset d x₁ c₁) ∂G.law₀
  let jet:=fun c₁:Model=>iteratedFDeriv ℝ k (Gc c₁) z
  have actual:=H₁.paid_frozen_offset_global R E₀ order j C i a cut P band rate cap positive early
    test slot J q v one densityFee jointFee density joint h hh bandAdmitted small z hz k hk
  have zeroJet:∀c₁∉K,jet c₁=0:=by
    intro c₁ hc
    let y:=siteOffset d z c₁
    have off:z-d•y=c₁:=by dsimp [y,siteOffset];rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul];abel
    have hzero: frozenSlotTrack G.law₀ V k z y d=0:=(actual.1 y (by rwa [off])).1
    let read:=fun p:Model×Model=>∫θ:packet.commonBody,V ((θ.val,(d,p.1)),p.2) ∂G.law₀
    have eval:=frozenSlotTrack_eq G.law₀ G.compactAngle V sm k z y d
    change frozenSlotTrack G.law₀ V k z y d=frozenSiteTensor read k (z-d•y,y) at eval
    rw [off] at eval
    have hj:d^k • jet c₁=0:=(frozenSiteTensor_physical read ⟨d,dd⟩ k c₁ z).trans (eval.symm.trans hzero)
    exact (smul_eq_zero.mp hj).resolve_left (pow_ne_zero _ dd.ne')
  have whole:(∫c₁ in K,jet c₁)=∫c₁:Model,jet c₁:=setIntegral_eq_integral_of_forall_compl_eq_zero zeroJet
  let err:=iteratedFDeriv ℝ k (frozenSourceGridError G.law₀ V K (isCompact_closedBall _ _) step d) z
  have eqn:err= (((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K (isCompact_closedBall _ _) step,jet (physicalLatticeSite (step:ℝ) m))-
      (d^n)⁻¹ • ∫c₁:Model,jet c₁:=by
    have g:=gr.2 z k
    change err=_ • (∑m∈physicalLatticeSites K (isCompact_closedBall _ _) step,jet (physicalLatticeSite (step:ℝ) m))-
      (d^n)⁻¹ • ∫c₁ in K,jet c₁ at g
    simpa only [whole] using g
  have hhpaid:=H₁.fixed_center_slot_lattice_error R E₀ order j C i a cut P band rate cap positive early
    test slot J q Ngrid v one densityFee jointFee density joint h hh bandAdmitted small z hz k hk step fine
  rw [←eqn] at hhpaid
  let N:=J+(q+1)
  let L:=max 1 jointFee
  let T:=(N.factorial:ℝ)*groundParameterPrice rate cap positive ν hν test slot N (q+1)*L^N
  let fixed:=fun b:ℕ=>∑l:Fin (q+1),
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose*L^l.val
  let esc:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let mass₈:=(exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose+
    ∫y:Model,Real.exp (-(rate/8)*‖y‖^2)
  let κ:=(exists_translated_lattice_quadrature_bound_banach n Ngrid).choose
  let g₄:=∫y:Model,Real.exp (-(rate/4)*‖y‖^2)
  let extra:=1+((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ)
  have nf(b:ℕ):0≤fixed b:=Finset.sum_nonneg fun l _=>mul_nonneg
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose_spec.1.le
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have nt:0≤T:=mul_nonneg (mul_nonneg (by positivity)
    (ground_parameter_slot_prices rate cap positive ν hν test slot N (q+1)).choose_spec.1.le)
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have nm:0≤mass₈:=add_nonneg (exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose_spec.1.le
    (integral_nonneg fun _=>(Real.exp_pos _).le)
  have q₁:0≤κ:=(exists_translated_lattice_quadrature_bound_banach n Ngrid).choose_spec.1.le
  have q₂:0≤g₄:=integral_nonneg fun _=>(Real.exp_pos _).le
  have hbound:‖((v:ℝ)*d)^k • err‖≤max 1 densityFee*
      ((d/(v:ℝ))^(q+1)*(fees k).1+((step:ℝ)/d)^Ngrid*(fees k).2):=
    hhpaid.trans (frozen_sheet_fees (Finset.range (Ngrid+n+1+1)) fixed μpos limit h₁ h₂ gpos nt
      (show 0≤esc by dsimp [esc];positivity) (nf 0) q₂ q₁ nm (show 0≤extra by dsimp [extra];positivity) (fun l _=>nf l))
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (mul_nonneg v.property.le dd.le) k)] at hbound
  have changeScale:(d^2)^k≤((v:ℝ)*d)^k:=pow_le_pow_left₀ (sq_nonneg _) (by rw [pow_two];gcongr) k
  change (d^2)^k*‖err‖≤_
  apply ((mul_le_mul_of_nonneg_right changeScale (norm_nonneg _)).trans hbound).trans
  apply mul_le_mul_of_nonneg_left _ gpos
  exact add_le_add (mul_le_mul_of_nonneg_left (material_fee_le_sum _ (fun l=>(nn l.val).1) (⟨k,by omega⟩:Fin (J+1))) h₁)
    (mul_le_mul_of_nonneg_left (material_fee_le_sum _ (fun l=>(nn l.val).2) (⟨k,by omega⟩:Fin (J+1))) h₂)

/-- The original center volume has density `d⁻ⁿ` in both physical bands.
The angular law and the two global positions are unchanged by this
change of integration variable. -/
theorem ReachedGaussianPartition.positiveBandMean_fixed_centers
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (u v:Model) {d:ℝ} (hd:0<d) (z:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    E₀.positiveBandMean R order p C par band i a u v d z=
      (d^n)⁻¹ • ∫c:Model,∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z (siteOffset d z c) θ ∂Q.law₀ := by
  intro G ν Q unit α sm strength
  let body:=fun q:Model×Model=>∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d
    (q.1+d•q.2) q.2 θ ∂Q.law₀
  have slot(c:Model):c+d•siteOffset d z c=z:=by
    simp only [siteOffset,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  simpa only [ReachedGaussianPartition.positiveBandMean,shiftedBanachSource,body,sub_add_cancel,slot]
    using shiftedBanachSource_original_volume body hd z

/-- Exchange all observer derivatives with the original angular Haar law
and the center volume on the very same closed occupied ball. Positivity
is used only for the values of the center density. -/
theorem ReachedGaussianPartition.positiveBandMean_center_receipt
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (test:Fin n) (u v:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let O:=ball (R i.val).center (E₀.width i.val/2)
    (∀c∈K,0≤strength c) →
      (∀z∈O,
        let V:=fun c θ=>reachedPositiveHermitianRead Q a unit strength α sm u v d z (siteOffset d z c) θ
        E₀.positiveBandMean R order p C par band i a u v d z=(d^n)⁻¹ • ∫c in K,∫θ,V c θ ∂Q.law₀) ∧
      (∀z∈O,∀c∈K,Continuous (fun θ=>reachedPositiveHermitianRead Q a unit strength α sm u v d z
        (siteOffset d z c) θ)) ∧
      (∀z∈O,ContinuousOn (fun c=>∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z
        (siteOffset d z c) θ ∂Q.law₀) K) ∧
      ContDiffOn ℝ ∞ (E₀.positiveBandMean R order p C par band i a u v d) O ∧
      ∀ z∈O,∀k:ℕ,iteratedFDeriv ℝ k (E₀.positiveBandMean R order p C par band i a u v d) z =
        (d^n)⁻¹ • ∫c in K,∫θ,iteratedFDeriv ℝ k
          (fun q:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ) z ∂Q.law₀ := by
  classical
  intro G ν Q unit d α sm strength K O funded
  let packet:=(R i.val).packet
  let Θ:=(l:Fin packet.count)→NativeMarkSource 96 (packet.arity l)
  let e:=site.chart (owner i.val)
  let α₀:=materialChartPart e α
  let menu:=originalPositionMenu Q a unit
  let F:=fun (θ:packet.commonBody) (c q:Model)=>
    reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ
  let V:=fun w:Θ×(Model×Model)=>strength w.2.1*∑s:Fin 4,d^(maskedMomentDegree s)*
    (maskedMomentMultiplier α₀ u v s w.2.2*cutTranslatedPacketSlot menu (maskedMomentSlot u v s)
      (Q.radius a d) ((w.1,(d,w.2.1)),siteOffset d w.2.2 w.2.1))
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨hd,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have sr:ContDiff ℝ ∞ strength:=ContDiff.sum fun j _=>contDiff_const.mul
    (((E₀.sharedTargets R order C j.val).densityRead_spec R E₀ order j.val C i a).1)
  have sa:ContDiff ℝ ∞ α₀:=((E₀.amplitude_data R).2.2.1 i).1
  have sv:ContDiff ℝ ∞ V:=by
    apply (sr.comp (contDiff_fst.comp contDiff_snd)).mul
    refine ContDiff.sum fun s _=>contDiff_const.mul (ContDiff.mul ?_ ?_)
    · exact (maskedMultiplier_smooth α₀ sa u v s).comp (contDiff_snd.comp contDiff_snd)
    · apply (cutTranslatedPacketSlot_regular menu test _ _).comp
      dsimp [siteOffset]
      fun_prop
  have into:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have center (θ:packet.commonBody) (c:Model) (hc:c∈K):
      EqOn (F θ c) (fun q=>V (θ.val,(c,q))) e.target:=by
    intro q hq
    have buffer:(d,c)∈unit.buffer:=by
      change (d,c)∈(E₀.unitPacket R order i a).buffer
      rw [(E₀.unitPacket_cylinder R order i a).1]
      exact into hc
    have same:=materialPlanHermitianRead_slots Q a unit α sm test u v legal q (siteOffset d q c) hq
      (fun _=>by rw [offset_original_site hd.ne'];exact buffer) θ
    dsimp only at same
    dsimp only [F,V]
    rw [reachedPositiveHermitianRead_scale,offset_original_site hd.ne',max_eq_right (funded c hc)]
    exact congrArg (fun b:ℝ=>strength c*b) (by simpa only [offset_original_site hd.ne'] using same)
  letI : CompactSpace packet.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
  letI := Q.law₀_finite
  let G₀:=angularIntegral Q.law₀ ((↑):packet.commonBody→Θ) V
  have sg:ContDiff ℝ ∞ G₀:=angularIntegral_smooth _ _ continuous_subtype_val V sv
  have ck:IsCompact K:=isCompact_closedBall _ _
  let μc:Measure K:=Measure.comap Subtype.val volume
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  letI : IsFiniteMeasure μc:=by
    constructor
    rw [μc,Measure.comap_subtype_coe_apply ck.measurableSet,Set.image_univ,Subtype.range_coe]
    exact ck.measure_lt_top
  let result:=angularIntegral μc ((↑):K→Model) G₀
  have sresult:ContDiff ℝ ∞ result:=angularIntegral_smooth _ _ continuous_subtype_val G₀ sg
  have target:O⊆e.target:=fun q hq=>(E₀.equation R i).inside (into
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hq)))
  have physical:EqOn (E₀.positiveBandMean R order p C par band i a u v d) ((d^n)⁻¹ • result) O:=by
    intro q hq
    have covered:=(E₀.positiveBandMean_admitted R order p C par band i a h hp admitted funded q hq u v test).1
    have off(c:Model)(hc:c∉K):(∫θ,F θ c q ∂Q.law₀)=0:=by
      have miss:(Q.radius a d)•siteOffset d q c∉tsupport (Q.menu a).cutoff:=by
        intro hit
        have hK:=(covered (siteOffset d q c) hit).1
        rw [offset_original_site hd.ne'] at hK
        exact hc hK
      have no (θ:packet.commonBody):F θ c q=0:=by
        dsimp only [F]
        rw [reachedPositiveHermitianRead_scale,materialPlanHermitianRead_off Q a unit α sm test u v legal q _ (target hq) miss θ,mul_zero]
      simp only [no,integral_zero]
    rw [E₀.positiveBandMean_fixed_centers R order p C par band i a u v hd q]
    apply congrArg ((d^n)⁻¹ • ·)
    change (∫c:Model,∫θ,F θ c q ∂Q.law₀) = ∫c:K,G₀ (c.val,q) ∂μc
    rw [μc,integral_subtype_comap ck.measurableSet (fun c:Model=>G₀ (c,q)),←setIntegral_eq_integral_of_forall_compl_eq_zero off]
    apply setIntegral_congr_fun ck.measurableSet
    intro c hc
    exact integral_congr_ae (ae_of_all _ fun θ=>center θ c hc (target hq))
  have smoothAll:=sresult.const_smul ((d^n)⁻¹)
  refine ⟨?_,?_,?_,smoothAll.contDiffOn.congr physical,?_⟩
  · intro q hq V₀
    rw [physical hq]
    apply congrArg ((d^n)⁻¹ • ·)
    change (∫c:K,G₀ (c.val,q) ∂μc)=_
    rw [μc,integral_subtype_comap ck.measurableSet (fun c:Model=>G₀ (c,q))]
    apply setIntegral_congr_fun ck.measurableSet
    intro c hc
    exact integral_congr_ae (ae_of_all _ fun θ=>(center θ c hc (target hq)).symm)
  · intro q hq c hc
    have same:(fun θ:packet.commonBody=>F θ c q)=fun θ=>V (θ.val,(c,q)):=
      funext (fun θ=>center θ c hc (target hq))
    change Continuous (fun θ=>F θ c q)
    rw [same]
    exact sv.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  · intro q hq
    have same:EqOn (fun c=>∫θ,F θ c q ∂Q.law₀) (fun c=>G₀ (c,q)) K:=by
      intro c hc
      exact integral_congr_ae (ae_of_all _ fun θ=>center θ c hc (target hq))
    exact ((sg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn).congr same
  intro z hz k
  have same:=physical.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_smul_apply' (sresult.contDiffAt.of_le (by simp))]
  apply congrArg ((d^n)⁻¹ • ·)
  change iteratedFDeriv ℝ k (fun x:Model=>∫c:K,G₀ (c.val,x) ∂μc) z=_
  rw [compact_fixed_parameter_jet μc ((↑):K→Model) continuous_subtype_val G₀ sg,
    μc,integral_subtype_comap ck.measurableSet (fun c:Model=>iteratedFDeriv ℝ k (fun x:Model=>G₀ (c,x)) z)]
  apply setIntegral_congr_fun ck.measurableSet
  intro c hc
  let F₀:=fun q:Θ×Model=>V (q.1,(c,q.2))
  have sf₀:ContDiff ℝ ∞ F₀:=sv.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  change iteratedFDeriv ℝ k (fun q=>∫θ:packet.commonBody,F₀ (θ.val,q) ∂Q.law₀) z=_
  rw [compact_fixed_parameter_jet Q.law₀ ((↑):packet.commonBody→Θ) continuous_subtype_val F₀ sf₀]
  exact integral_congr_ae (ae_of_all _ fun θ=>(((center θ c hc).eventuallyEq_of_mem
    (e.open_target.mem_nhds (target hz))).iteratedFDeriv ℝ k).eq_of_nhds.symm)

/-- Smoothness and all observer derivatives of the same compact-center integral. -/
theorem ReachedGaussianPartition.positiveBandMean_center_jets
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (test:Fin n) (u v:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let O:=ball (R i.val).center (E₀.width i.val/2)
    (∀c∈K,0≤strength c) →
      ContDiffOn ℝ ∞ (E₀.positiveBandMean R order p C par band i a u v d) O ∧
      ∀ z∈O,∀k:ℕ,iteratedFDeriv ℝ k (E₀.positiveBandMean R order p C par band i a u v d) z =
        (d^n)⁻¹ • ∫c in K,∫θ,iteratedFDeriv ℝ k
          (fun q:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ) z ∂Q.law₀ := by
  intro G ν Q unit d α sm strength K O funded
  exact (E₀.positiveBandMean_center_receipt R order p C par band hp i a admitted test u v funded).2.2.2

private theorem observer_center_gaussian_mass (K:Set Model) (ck:IsCompact K) (z:Model)
    {d rate:ℝ} (hd:0<d) (positive:0<rate) :
    let phi:=fun y:Model=>Real.exp (-rate*‖y‖^2)
    (d^n)⁻¹*∫c in K,phi (siteOffset d z c)≤∫y:Model,phi y := by
  classical
  intro phi
  let A:=(fun y:Model=>z-d•y) ⁻¹' K
  have mA:MeasurableSet A:=ck.measurableSet.preimage
    (continuous_const.sub (continuous_id.const_smul d)).measurable
  let H:=fun q:Model×Model=>if q.1∈K then phi q.2 else 0
  have hvol:=shiftedBanachSource_original_volume H hd z
  have same:(∫y:Model,A.indicator phi y)=(d^n)⁻¹*∫c in K,phi (siteOffset d z c):=by
    rw [←integral_indicator ck.measurableSet]
    simpa only [A,H,shiftedBanachSource,Set.indicator,Set.mem_preimage,smul_eq_mul] using hvol
  rw [←same]
  have full:Integrable phi:=integrable_floor_gaussian n positive
  apply integral_mono (full.indicator mA) full
  intro y
  by_cases hy:y∈A
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    exact (Real.exp_pos _).le

/-- Every spatial order of the actual positive continuum has the
fixed-center price. Its only density cost is the zeroth-order value
of the original polynomial. The Haar mass and Gaussian integral are
those of the purchased sheet and of the original offset space. -/
theorem ReachedGaussianPartition.positiveBandMean_observer_price
    (order p J N:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u v:Model) (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (fee:ℕ→ℝ×ℝ) (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fee j).2) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let d:=Real.sqrt (h^x)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let maskFee:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*A*A)
    let slots:=∑s:Fin 4,2^N*maskFee*(2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive
      ν (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0)
    let price:=physicalDensityPolynomialFee p 0 fee*|slots| * Q.law₀.real univ*
      ∫y:Model,Real.exp (-(rate/2)*‖y‖^2)
    (∀z:(E₀.equation R i).domain,(1/2:ℝ)≤E₀.actualStrength R order p C i a d z.val) →
      ∀z∈ball (R i.val).center (E₀.width i.val/2),∀k≤N,
        (h^x)^k*‖iteratedFDeriv ℝ k (E₀.positiveBandMean R order p C par band i a u v d) z‖≤d^k*price := by
  classical
  intro G P ν Q d A maskFee slots price floor z hz k hk
  let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
    (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
  let strength:=E₀.actualStrength R order p C i a d
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let phi:=fun y:Model=>Real.exp (-(rate/2)*‖y‖^2)
  let m₁:=Q.law₀.real univ
  let value₀:=physicalDensityPolynomialFee p 0 fee
  let bound:=d^k*value₀*|slots|
  let J₀:=fun (c:Model) (θ:P.commonBody)=>iteratedFDeriv ℝ k
    (fun q:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ) z
  let dk:=(h^x)^k
  let jac:=(d^n)⁻¹
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have nd:0≤dk:=pow_nonneg (Real.rpow_nonneg hp.le _) _
  have nj:0≤jac:=(inv_pos.mpr (pow_pos hd _)).le
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have zIn:=inside (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  have paid:=E₀.actualStrength_sqrt_jet R order p 0 J (by omega) C i a w fee ({d}:Set ℝ)
    (fun s hs=>by rw [Set.mem_singleton_iff.mp hs,abs_of_pos hd];exact within) source
    (fun s hs v=>by rw [Set.mem_singleton_iff.mp hs];exact floor v)
  have nn:0≤value₀:=paid.2.2.1.1
  have nb:0≤bound:=mul_nonneg (mul_nonneg (pow_nonneg hd.le _) nn) (abs_nonneg _)
  have nm:0≤m₁:=ENNReal.toReal_nonneg
  have nρ(c:Model)(hc:c∈K):0≤strength c:=(by norm_num : (0:ℝ)≤1/2).trans (floor ⟨c,inside hc⟩)
  have top(c:Model)(hc:c∈K):max 0 (strength c)≤value₀:=by
    rw [max_eq_right (nρ c hc)]
    apply (le_abs_self _).trans
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      paid.2.2.1.2 0 le_rfl (d,c) ⟨Set.mem_singleton _,inside hc⟩
  have ent:=E₀.positiveBandMean_center_jets R order p C par band hp i a admitted test u v nρ
  have point (c:Model)(hc:c∈K)(θ:P.commonBody):
      ‖dk • J₀ c θ‖≤bound*phi (siteOffset d z c):=by
    let y:=siteOffset d z c
    have occupied:c+d•y=z:=by
      dsimp only [y,siteOffset]
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      abel
    have h:=E₀.fixed_center_positive_hermitian_price R order p C i a cut rate value positive early
      par band hp admitted test u v N w within bumps siteSmall c (inside hc) θ y (occupied.symm ▸ zIn) k hk
    dsimp only at h
    rw [occupied] at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nd]
    apply h.trans
    change d^k*(max 0 (strength c)*slots*phi y)≤bound*phi y
    have growth:max 0 (strength c)*slots≤value₀*|slots|:=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_right (top c hc) (abs_nonneg _))
    calc
      _≤d^k*(value₀*|slots| * phi y):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right growth (Real.exp_pos _).le) (pow_nonneg hd.le _)
      _=bound*phi y:=by dsimp only [bound];ring
  have ck:IsCompact K:=isCompact_closedBall _ _
  letI := Q.law₀_finite
  letI : IsFiniteMeasure (volume.restrict K):=by
    constructor
    rw [Measure.restrict_apply_univ]
    exact ck.measure_lt_top
  have envelope:Integrable (fun c:Model=>phi (siteOffset d z c)) (volume.restrict K):=by
    apply (integrable_const (1:ℝ)).mono'
    · exact (show Continuous (fun c:Model=>phi (siteOffset d z c)) by dsimp [phi,siteOffset];fun_prop).aestronglyMeasurable
    · exact ae_of_all _ fun c=>by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos positive).le) (sq_nonneg _))
  have angular:∀ᵐ c ∂volume.restrict K,‖∫θ,dk • J₀ c θ ∂Q.law₀‖≤(bound*m₁)*phi (siteOffset d z c):=by
    filter_upwards [ae_restrict_mem ck.measurableSet] with c hc
    exact (norm_integral_le_of_norm_le_const (μ:=Q.law₀) (ae_of_all _ (point c hc))).trans_eq
      (by dsimp only [m₁];ring)
  have price₁:=norm_integral_le_of_norm_le (envelope.const_mul (bound*m₁)) angular
  rw [integral_const_mul] at price₁
  have gauss:=observer_center_gaussian_mass K ck z hd (half_pos positive)
  change jac*(∫c in K,phi (siteOffset d z c))≤∫y,phi y at gauss
  rw [ent.2 z hz k]
  change dk*‖jac • ∫c in K,∫θ,J₀ c θ ∂Q.law₀‖≤_
  calc
    _=jac*‖∫c in K,∫θ,dk • J₀ c θ ∂Q.law₀‖:=by
      simp only [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg nj,abs_of_nonneg nd]
      ring
    _≤jac*((bound*m₁)*∫c in K,phi (siteOffset d z c)):=mul_le_mul_of_nonneg_left price₁ nj
    _=(bound*m₁)*(jac*∫c in K,phi (siteOffset d z c)):=by ring
    _≤(bound*m₁)*∫y,phi y:=mul_le_mul_of_nonneg_left gauss (mul_nonneg nb nm)
    _=d^k*price:=by dsimp only [bound,price,value₀,m₁,phi];ring

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
