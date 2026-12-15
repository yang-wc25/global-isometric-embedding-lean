import CriticalEmbedding.Coefficients.NativeRegisteredMetricElection
import CriticalEmbedding.Coefficients.NativeRegisteredNominalVisits

/-!
# Signed readers and execution at one elected Gaussian parameter

Choose the atlas, its enlarged physical windows and a single collar.
The fiber comes from the original metric. Both signed menus and the
execution offer are obtained from its second Gaussian parameter.
The zero-order menu fixes the anchor family and the recovery accuracy
before any subsequent choice of the loss, chart orders or packet book.
-/

noncomputable section

set_option quotPrecheck false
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

open Incidence.ActualCopies DirectedMasterFunding
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives
open CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance runRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance runSquareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) registeredRunChartFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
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

open scoped Manifold
open NativeStress
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh}
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)

open Installation.PolarGap
private local instance registeredNormalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable [DecidableEq «ι»]
variable {atlas rawSmooth core copies}
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open CategoryTheory MeasureTheory
open scoped MeasureTheory
local notation "Label" => Fin (4*n)
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => (IM).prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation:max "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B

open SignedPencils.P04 GlobalEmbedding.Upgrade Topology
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise ComplexOrder
local notation "Height" => CriticalEmbedding.E ((n-2)*(n-1)/2)
local notation "axesₚ" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "dualₚ" => ((axesₚ).map (InnerProductSpace.toDual ℝ (CriticalEmbedding.E n)).toContinuousLinearEquiv.toLinearEquiv)

variable (windows : MixedPriceGeometry atlas)
variable (support : MaterialPhaseCollar atlas windows.window)
  (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)

/-- A material program with the measured signed visits and the spatial
offer of that very same parameter. The first parameter is retained for
the neighborhood comparison. -/
def RegisteredSignedVisitProgram (chart : «ι» → M)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo := lowerₚ) (hi := upperₚ),
      ∃ (V : Set (M×ℝ)) (B' : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B' V ∧
        (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B' y i) v∈Nrm y.1) ∧ ‖B' y i‖=1) ∧
        (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (f := f) «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
        ∃ live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B',
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ W : Set Parameter,IsOpen W → 0∈W →
          ∃ q∈W,∃ p∈W,extra p ∧ Regular B' p imm ∧ Rotation B' p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B' p y i)=1) ∧
            OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
              (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
              (weight:=weight) (weak:=weak) (fields:=fields) live p ∧
            MaterialPairRegular z (f:=f) orderₚ radius₁ B' p ∧
            (∀ y∈Units B',y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B' imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
              (lo:=lowerₚ) (hi:=upperₚ) radius₁ B', y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              SignedGaussianDirection (b:=b) (imm:=imm) (radius:=radius₁) (B:=B') (q:=q)
                (sign:=sign) («ord»:=orderₚ) y) ∧
            (∀ order : ℕ,∃ r κ cap : ℝ,0 < r ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
              FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B' imm q p sign order r κ cap) ∧
            OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B' imm p ∧
            RegisteredNominalVisits (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
              (g:=g) (spray:=live) (q:=p) (fields:=fields) (tensor:=registeredMaterialTensor n)
              (basis₀:=b) (chart:=chart) (met:=registeredStressCoordinateMetric n) (eb:=axesₚ)
              (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
              (bodies:=fun _ _ k => nativeSamplingUnitBall k) ∧
            RegisteredCurvatureOffer (qFrame:=criticalDim n - n) (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
              (g₀:=g₀) (g:=g) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
              (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (fields:=fields)
              (registeredMaterialTensor n) dualₚ axesₚ windows support cut hcb hdb

#print axioms RegisteredSignedVisitProgram

/-- The original metric pays for the actual chart data, cutoff and
displacement collar. The code is selected in the whole parameter space.
For every tolerance and open integer window, the resulting material
offers the two signs and the execution for the same spatial observation. -/
theorem exists_registered_metric_visits
    (dimension : max originalFourThreshold physicalSchurThreshold ≤ n)
    (g : Reference.Draft.Metric n M) (Nmin : Fin 2 → ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ (h₇ : 7 ≤ n) (height : M → Height) (hh : ContMDiff IM 𝓘(ℝ,Height) ∞ height)
        (s : ℝ), 0 < s ∧ ∃ (g₀ : Reference.Draft.Metric n M) (cb db : ℝ),
      (∀ x v w, g₀.inner x v w = g.inner x v w - s^2 * inducedMetric (I:=IM) height x v w) ∧
      (∀ x v, (1/2:ℝ) * g.inner x v v ≤ g₀.inner x v v) ∧
      ∃ margins : Reference.Draft.heightMargins (fun x => s • height x) dist cb db,
      ∃ lim : M → Amb, Reference.Draft.c1Realizes g₀ lim ∧ Reference.Draft.approximationContract g₀ lim ∧
      ∃ (f : M → Amb) (a : ℝ), 0 < a ∧ a ≤ 1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧
      ∃ imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
      (∀ x, ‖f x - lim x‖ ≤ a) ∧ referenceDerivativeBound g₀ lim f a ∧
      ∃ (seed : UnitReferenceSeed (E:=Model) f) (weight : Fin 4 → M → ℝ)
        (weak : Fin 4 → M → Amb) (fields : ReferencePulseFields (f:=f) weight weak)
        (r : ℝ), 0 < r ∧
      ∃ (hpos : 0 < n) («D» : NativeInventory IM M n hpos),
      let hd : Module.finrank ℝ Model = n := by simp [CriticalEmbedding.E]
      let b := (Module.finBasis ℝ Model).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      let hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j) := fun _ => contMDiff_const
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I:=IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
      ∃ (indices : Finset M) (atlas : BufferedScalarAtlas indices n M)
        (cut : ∀ i w, |atlas.cutoff i w| ≤ 1),
      let chart : indices → M := fun i => (i:M)
      (∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i)) ∧
      ∃ geometry : MixedPriceGeometry atlas,
        (∀ i, tsupport (atlas.part i) ⊆ geometry.window i) ∧
        (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
        (∀ i, atlas.observationBody i ⊆ interior (geometry.window i)) ∧
        ∃ collar : MaterialPhaseCollar atlas geometry.window,
        ∃ δₐ > 0, δₐ ≤ (collar.radius:ℝ) ∧
        ∃ price : ℝ, 1 ≤ price ∧ ChargedAtlasComparisonNear atlas geometry δₐ price ∧
        let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
        let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
          fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
        let base' : AllCoordinates n hpos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
        ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
          ∃ (K O : RetainedSite n («D».beforePulse+1) → Set M) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (η : ℝ),
          InstalledRewrittenSites (I:=IM) hpos «D».name raw' base' ρ sf θ sw K O d ds η ∧
          (∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) ∧
          ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ),
            (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ j) ∧ range (χ j)⊆Icc 0 1) ∧
            (∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1}) ∧
            (∀ J : Finset (RetainedSite n («D».beforePulse+1)),(⋂ i∈J,tsupport (χ i))=∅ ↔ (⋂ i∈J,tsupport (d i))=∅) ∧
            ∃ code : Fin ((«D».beforePulse+1)*colors n) → ℝ,
            ∀ δ : ℝ,0<δ → ∀ J : Set (AllCoordinates n hpos (RemainingRegister n) (MasterRegister n)),
            IsOpen J → base'∈J → ∃ (z : NativeInteger n hpos Nmin) (m : MasterChoices n),
              ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
              NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
              ∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
                SignedSolvedAt «D» raw' z m ρ θ d ds δ C code ε ∧
                ElectedPulseGeometry «D» raw' z seed m ρ sf θ d ds ε δ C code b g weight r ∧
                WholePaymentFirsts.{_,0,0} «D» z m raw' sf d ds C code (originalPaidCopyWeight K copies) ε
                  (solvedScalarFamily (nativeMeasuring «D») ds (fun x i =>
                    restoredScalarList hpos (fundedTorusAxis n) z m «D».name ρ θ raw' i x) ε) ∧
                GraphDebitPrices «D» raw' z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields ∧
                RegisteredSignedVisitProgram (atlas:=atlas) (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
                  (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
                  (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
                  (hh:=hh) (rawSmooth:=smoothRaw)
                  (core:=K) (copies:=copies)
                  geometry collar cut margins.1 margins.2.1 chart imm := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h₇,height,hh,s,hs,g₀,cb,db,reserve,half,margins,lim,realizes,contract,
    f,a,ha,small,smooth,imm,nearby,derivative,seed,weight,weak,fields,r,hr,hpos,inventory,
    C,minors,sparse,old,hOld,bank,hBank,library,w,t,initial,basic,chooseAt⟩ :=
      exists_registered_metric_election_with_masks dimension g Nmin
  obtain ⟨indices,A,cut,charts,geometry,carry,covered,observed,collar,δₐ,positive,
    bounded,price,one,comparison⟩ := exists_registered_visit_atlas (n:=n) (M:=M)
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  obtain ⟨ρ,hrho,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,hflag,copies,χ,inner,layer,nerve,
    code,_,chooseInteger⟩ := chooseAt univ room (registeredMaterialTensor n)
      dualₚ axesₚ A geometry collar cut carry
  refine ⟨h₇,height,hh,s,hs,g₀,cb,db,reserve,half,margins,lim,realizes,contract,
    f,a,ha,small,smooth,imm,nearby,derivative,seed,weight,weak,fields,r,hr,hpos,inventory,?_⟩
  refine ⟨C,minors,sparse,old,hOld,bank,hBank,library,w,t,initial,basic,indices,A,cut,?_⟩
  refine ⟨charts,geometry,carry,covered,observed,collar,δₐ,positive,bounded,price,one,comparison,?_⟩
  refine ⟨ρ,hrho,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,hflag,copies,χ,inner,layer,nerve,code,?_⟩
  intro δ hδ J opened centered
  obtain ⟨z,m,member,candidate,chooseEpsilon⟩ := chooseInteger δ hδ J opened centered
  refine ⟨z,m,member,candidate,?_⟩
  intro upper hUpper
  obtain ⟨ε,smallE,solved,geom,firsts,debits,program⟩ := chooseEpsilon upper hUpper
  refine ⟨ε,smallE,solved,geom,(@firsts),debits,?_⟩
  unfold RegisteredExecutedProgram at program
  obtain ⟨E,V,B',op,slab,sm,norm,compare,live,pick⟩ := program
  unfold RegisteredSignedVisitProgram
  refine ⟨E,V,B',op,slab,sm,norm,compare,live,?_⟩
  intro extra ae W openW zero
  obtain ⟨prior,hPrior,p,hp,test,regular,rot,unit,read,pair,both,signs,rooms,complex,offer⟩ :=
    pick extra ae W openW zero
  obtain ⟨rawRadius,κ,jets,posRadius,hκ,_,menus⟩ := rooms 0
  let f₀ : inventory.Inputs → M → ℝ := fun _ _ => 0
  have smoothRaw : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (affineGlobalField inventory.atlas f₀ (inventory.jetCoordinates t) i) :=
    fun i => (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i) from contMDiff_const).add
      (finiteJetField_contMDiff inventory.atlas (inventory.jetCoordinates t) i)
  obtain ⟨_,_,_,_,_,visits⟩ := registered_nominal_visits_of_rooms
    (names:=inventoryMeasuredRowNames inventory) (atlas:=A) (g:=g)
    (seed:=seed) (spray:=live) (q:=p) (fields:=fields)
    (chart:=fun i : indices => (i:M)) (tensor:=registeredMaterialTensor n) (eb:=axesₚ)
    (met:=registeredStressCoordinateMetric n)
    (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k => nativeSamplingUnitBall k)
    charts smooth imm prior regular 0 rawRadius κ jets posRadius.le hκ.le menus geom
    fields.1 smoothRaw sites.layout.selector_smooth hflag sites.layout.donor_smooth
    solved.2.1 (registeredStressCoordinateMetric_positive n)
    (fun _ _ k => by infer_instance) (fun _ _ k => nativeSamplingUnitBall_compact k)
    (fun _ _ k => nativeSamplingUnitBall_pos k volume)
  exact ⟨prior,hPrior,p,hp,test,regular,rot,unit,read,pair,both,signs,rooms,complex,visits,offer⟩

#print axioms exists_registered_metric_visits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
