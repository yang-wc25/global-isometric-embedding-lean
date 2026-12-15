import CriticalEmbedding.Coefficients.NativeRegisteredCurvatureElection
import CriticalEmbedding.Coefficients.NativeBufferedGaussianHistory
import CriticalEmbedding.Reference.C1Realization

/-!
# Elect the executed material from the prescribed metric

The reserved height and its horizontal reference are the ones used by
the graph election. The code, integer and two signs are chosen in the
original fiber. In particular the later transfer is evaluated at the
same second Gaussian parameter as the two menus.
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
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

open CriticalEmbedding.Reference MeasureTheory Topology
open scoped MeasureTheory Manifold
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "Height" => CriticalEmbedding.E ((n-2)*(n-1)/2)

/-- The full metric election, with both the exact height reserve and its
two positive margins. Neither a connected component nor a preferred
orientation is used. All the chart and sampling parameters may be
specified after the smooth horizontal reference and its code matrix. -/
theorem exists_registered_metric_election_with_masks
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
      ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0 < volume region →
      ∀ {RunRow RunColumn BasisIndex : Type*}
        [NormedAddCommGroup RunRow] [InnerProductSpace ℝ RunRow] [FiniteDimensional ℝ RunRow]
        [NormedAddCommGroup RunColumn] [NormedSpace ℝ RunColumn]
        [Fintype BasisIndex] [DecidableEq BasisIndex]
        (identify : RunRow ≃ₗ[ℝ] SymmetricSquare Model)
        (dual : Module.Basis BasisIndex ℝ (StrongDual ℝ Model))
        (axis : Module.Basis BasisIndex ℝ RunColumn)
        {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»] (atlas : BufferedScalarAtlas «ι» n M)
        (windows : MixedPriceGeometry atlas) (support : MaterialPhaseCollar atlas windows.window)
        (cut : ∀ i z, |atlas.cutoff i z| ≤ 1),
        (∀ i, tsupport (atlas.part i) ⊆ windows.window i) →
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
            ∃ code∈region,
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
                RegisteredExecutedProgram (qFrame:=criticalDim n - n) (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
                  (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
                  (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
                  (hh:=hh) (rawSmooth:=smoothRaw)
                  (core:=K) (copies:=copies)
                  identify dual axis windows support cut margins.1 margins.2.1 imm := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  have h₇ : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans dimension))
  obtain ⟨b₀,smoothHeight,_,s,hs,g₀,cb,db,reserve,half,margins,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric dimension g
      (fun _ => univ) (fun _ => Filter.univ_mem) Nmin
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let height := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,Height) ∞ height :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,realizes,contract⟩ := Reference.exists_c1_reference (by omega) g₀
  obtain ⟨f,a,ha,small,smooth,imm,nearby,derivative,material⟩ := elect lim realizes contract
  obtain ⟨seed,weight,weak,fields,r,hr,hpos,inventory,_,C,minors,sparse,old,hOld,
    bank,hBank,library,w,t,initial,basic,atRegion⟩ := material
  refine ⟨h₇,height,hh,s,hs,g₀,cb,db,reserve,half,margins,lim,realizes,contract,
    f,a,ha,small,smooth,imm,nearby,derivative,seed,weight,weak,fields,r,hr,hpos,inventory,?_⟩
  refine ⟨C,minors,sparse,old,hOld,bank,hBank,library,w,t,initial,basic,?_⟩
  intro region positive RunRow RunColumn BasisIndex _ _ _ _ _ _ _ identify dual axis
    indices _ _ atlas windows support cut inside
  exact NamedBufferedGaussianGraphFiber.elect_registered_executed_program_with_masks
    («D»:=inventory) (b:=_) (g:=g) (seed:=seed) (C:=C)
    (weight:=weight) (weak:=weak) (fields:=fields) (g₀:=g₀)
    (h₇:=h₇) (height:=height) (s:=s) (dist:=dist) (cb:=cb) (db:=db) (lim:=lim)
    (hh:=hh) (qFrame:=criticalDim n - n) (atlas:=atlas)
    identify dual axis windows support cut margins.1 margins.2.1
    ((le_max_right _ _).trans dimension) smooth imm r Nmin (fun _ _ => 0)
    (fun _ => contMDiff_const) t old bank library w region (atRegion region positive) inside rfl

/-- The original program after forgetting the three mask identities. -/
theorem exists_registered_metric_election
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
      ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0 < volume region →
      ∀ {RunRow RunColumn BasisIndex : Type*}
        [NormedAddCommGroup RunRow] [InnerProductSpace ℝ RunRow] [FiniteDimensional ℝ RunRow]
        [NormedAddCommGroup RunColumn] [NormedSpace ℝ RunColumn]
        [Fintype BasisIndex] [DecidableEq BasisIndex]
        (identify : RunRow ≃ₗ[ℝ] SymmetricSquare Model)
        (dual : Module.Basis BasisIndex ℝ (StrongDual ℝ Model))
        (axis : Module.Basis BasisIndex ℝ RunColumn)
        {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»] (atlas : BufferedScalarAtlas «ι» n M)
        (windows : MixedPriceGeometry atlas) (support : MaterialPhaseCollar atlas windows.window)
        (cut : ∀ i z, |atlas.cutoff i z| ≤ 1),
        (∀ i, tsupport (atlas.part i) ⊆ windows.window i) →
        let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
        let smoothRaw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
          fun j => (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
        let base' : AllCoordinates n hpos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
        ∃ ρ∈old, ∃ sf∈old, ∃ θ∈bank, ∃ sw∈bank,
          ∃ (K O : RetainedSite n («D».beforePulse+1) → Set M) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (η : ℝ),
          InstalledRewrittenSites (I:=IM) hpos «D».name raw' base' ρ sf θ sw K O d ds η ∧
          (∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) ∧
          ∃ (copies : ClosedCopyPrograms «D».name K d ds) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ),∃ code∈region,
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
                RegisteredExecutedProgram (qFrame:=criticalDim n - n) (b:=b) («D»:=«D») (raw:=raw') (z:=z) (m:=m)
                  (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
                  (seed:=seed) (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
                  (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
                  (hh:=hh) (rawSmooth:=smoothRaw)
                  (core:=K) (copies:=copies)
                  identify dual axis windows support cut margins.1 margins.2.1 imm := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h₇,height,hh,s,hs,g₀,cb,db,reserve,half,margins,lim,realizes,contract,
    f,a,ha,small,smooth,imm,nearby,derivative,seed,weight,weak,fields,r,hr,hpos,inventory,
    C,minors,sparse,old,hOld,bank,hBank,library,w,t,initial,basic,chooseAt⟩ :=
      exists_registered_metric_election_with_masks dimension g Nmin
  refine ⟨h₇,height,hh,s,hs,g₀,cb,db,reserve,half,margins,lim,realizes,contract,
    f,a,ha,small,smooth,imm,nearby,derivative,seed,weight,weak,fields,r,hr,hpos,inventory,?_⟩
  refine ⟨C,minors,sparse,old,hOld,bank,hBank,library,w,t,initial,basic,?_⟩
  intro region positive RunRow RunColumn BasisIndex _ _ _ _ _ _ _ identify dual axis
    indices _ _ atlas windows support cut inside
  obtain ⟨ρ,hrho,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,hflag,copies,χ,_,_,_,code,inCode,pick⟩ :=
    chooseAt region positive identify dual axis atlas windows support cut inside
  exact ⟨ρ,hrho,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,hflag,copies,χ,code,inCode,pick⟩

#print axioms exists_registered_metric_election_with_masks
#print axioms exists_registered_metric_election

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
