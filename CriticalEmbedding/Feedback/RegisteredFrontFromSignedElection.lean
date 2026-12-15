import CriticalEmbedding.Feedback.QuotedRegisteredFailure
import CriticalEmbedding.Coefficients.NativeMetricResponseTransport
import CriticalEmbedding.Coefficients.NativeSignedGraphElection
import CriticalEmbedding.Coefficients.NativeFixedCopyFirsts
import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars
import CriticalEmbedding.Feedback.ChargedAtlasComparison
import CriticalEmbedding.Reference.C1Realization

/-! Separate the actual metric and the first failed registered price
from the later Gaussian and regular-rotation readings. All the jets
come from one election at the intersection of the two original windows.
This theorem neither assumes a priced failed state nor excludes it. -/
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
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
open Installation.FiniteInstallationFamily

open scoped Manifold
open NativeStress
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.PolarGap
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open CategoryTheory MeasureTheory
open scoped MeasureTheory
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "Height" => CriticalEmbedding.E ((n-2)*(n-1)/2)
local notation "axesₚ" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "dualₚ" => ((axesₚ).map (InnerProductSpace.toDual ℝ (CriticalEmbedding.E n)).toContinuousLinearEquiv.toLinearEquiv)
open scoped NNReal
open Convergence.RegisteredGridSpectrum SpatialGridPriceBook
local notation "Pos" => {t : ℝ // 0 < t}
universe uTag uTest uTensor
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- Same height and atlas for all tensor coordinates and price requests. -/
def PrescribedMetricRegisteredFront
    (g : Reference.Draft.Metric n M) : Prop :=
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ (seven : 7 ≤ n) (mark : M → Height) (cb db : ℝ),
      Reference.Draft.heightMargins mark dist cb db ∧
    ∃ (indices : Finset M) (A : BufferedScalarAtlas indices n M)
      (geometry : MixedPriceGeometry A) (collar : MaterialPhaseCollar A geometry.window),
      (∀ i w, |A.cutoff i w| ≤ 1) ∧
      (∀ i, (A.chart i).toPartialEquiv = extChartAt IM (i:M)) ∧
      (∀ i, tsupport (A.part i) ⊆ geometry.window i) ∧
      (∀ i, originalCutoffBody A (fun j : indices => (j:M)) i ⊆ interior (geometry.window i)) ∧
      (∀ i, A.observationBody i ⊆ interior (geometry.window i)) ∧
      (∃ δₐ > 0, δₐ ≤ (collar.radius:ℝ) ∧
        ∃ price : ℝ, 1 ≤ price ∧ ChargedAtlasComparisonNear A geometry δₐ price) ∧
    ∀ shapeOrder : ℕ,
      QuotedMeasuredInstallation A g seven mark cb db shapeOrder ∧
      ∀ {S : Type uTensor} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
        [FiniteDimensional ℝ S] (tensor : S ≃ₗ[ℝ] SymmetricSquare Model)
        {Test : Type uTest} [Fintype Test] (loss : ℕ → SamplingLosses Test)
        (floor : ℕ → ℝ) (rawRate : ℕ → Pos) (conversion : Pos),
        QuotedRegisteredFailure.{uTag} (q:=criticalDim n - n) tensor
          dualₚ axesₚ A geometry collar g seven mark cb db shapeOrder loss floor rawRate conversion

/-- A single initial graph supplies the true registered failure, rather
than a hypothetical choice of graph at an already discovered failure. -/
theorem prescribed_metric_registered_front_of_comparison
    (comparison : TerminalKernelComparison (n:=n) (M:=M))
    (dimension : originalFourThreshold ≤ n) (g : Reference.Draft.Metric n M) :
    PrescribedMetricRegisteredFront g := by
  classical
  unfold PrescribedMetricRegisteredFront
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  have h₇ : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans dimension)
  obtain ⟨b₀,smoothHeight,_,s,hs,g₀,cb,db,reserve,half,margins,elect⟩ :=
    elected_graphs_for_original_metric_of_comparison comparison dimension g
      (fun _ => univ) (fun _ => Filter.univ_mem) (fun _ => 1)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let height := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,Height) ∞ height :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,realizes,contract⟩ := Reference.exists_c1_reference (by omega) g₀
  obtain ⟨f,a,ha,small,smooth,imm,nearby,derivative,material⟩ := elect lim realizes contract
  obtain ⟨seed,weight,weak,fields,r,hr,hpos,inventory,_,C,minors,sparse,old,hOld,
    bank,hBank,library,w,t,initial,basic,atRegion⟩ :=
    RespondingMaterialData.signed (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s)
      (dist:=dist) (cb:=cb) (db:=db) (lim:=lim) material
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  obtain ⟨ρ,hrho,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,χ,inner,layer,nerve,
    code,_,detect,pick⟩ := atRegion univ room
  obtain ⟨z,m,member,candidate,main,mixed,directions,coupled,initial₁,stalls⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (Set.mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  let hd : Module.finrank ℝ Model = n := by simp [CriticalEmbedding.E]
  let b := (Module.finBasis ℝ Model).reindex (finCongr hd)
  let base : AllCoordinates n hpos (RemainingRegister n) (MasterRegister n) :=
    ((w,fun _ => 1),initialMasterChoices n)
  let f₀ : inventory.Inputs → M → ℝ := fun _ _ => 0
  have smoothRaw : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (affineGlobalField inventory.atlas f₀ (inventory.jetCoordinates t) i) :=
    fun i => (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i) from contMDiff_const).add
      (finiteJetField_contMDiff inventory.atlas (inventory.jetCoordinates t) i)
  have buy := original_copy_firsts_and_election inventory z m 35 f₀ (fun _ => contMDiff_const)
    t b g ρ sf θ sw K O d ds base η lowerₚ upperₚ 1 sites tubes (library.1 θ hθ)
    code C candidate copies coupled
  obtain ⟨ε,interval,⟨solved,geom,rotation,debits⟩,firsts⟩ := buy 1 zero_lt_one
  obtain ⟨E,V,B',op,slab,sm,norm,comparisonOn,live,rotate⟩ := rotation
  obtain ⟨p,hp,test,rot,unit,read⟩ :=
    rotate (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
      univ isOpen_univ (Set.mem_univ _)

  obtain ⟨indices,A,cut,charts⟩ := exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  have covered (i : indices) :
      originalCutoffBody A (fun j : indices => (j:M)) i = A.observationBody i := by
    change (extChartAt IM (i:M)).symm '' tsupport (A.cutoff i) =
      (A.chart i).toPartialEquiv.symm '' tsupport (A.cutoff i)
    rw [charts i]
  have carried (i : indices) : tsupport (A.part i) ⊆ A.observationBody i := by
    intro x hx
    have eq : A.cutoff i (A.chart i x) = 1 :=
      A.plateau i x hx (Metric.mem_ball_self A.radius_pos)
    exact ⟨A.chart i x,subset_tsupport _ (eq.trans_ne one_ne_zero),
      (A.chart i).left_inv (A.subordinate i hx)⟩
  choose W compact pad contained using fun i =>
    exists_compact_between (A.compact_observationBody i)
      (A.chart i).open_source (A.observationBody_subset_source i)
  let geometry : MixedPriceGeometry A := ⟨W,fun i => (compact i).isClosed,contained⟩
  have carry (i : indices) : tsupport (A.part i) ⊆ geometry.window i :=
    (carried i).trans ((pad i).trans interior_subset)
  obtain ⟨collar⟩ := exists_materialPhaseCollar A geometry.window geometry.closed geometry.inside
  obtain ⟨δ,hδ,cost,hcost,compare⟩ := original_charged_chart_displacement_near A geometry
  refine ⟨h₇,fun x => s • height x,cb,db,margins,indices,A,geometry,collar,cut,
    charts,carry,?_,pad,⟨min δ (collar.radius:ℝ),lt_min hδ collar.radius.property,
      min_le_right _ _,cost,hcost,?_⟩,?_⟩
  · intro i
    rw [covered i]
    exact pad i
  · intro centers scale o i x y u
    exact fun hp hx hy hpo dx dy =>
      compare centers scale o i x y u hp hx hy hpo
        (dx.trans (min_le_left _ _)) (dy.trans (min_le_left _ _))
  intro shapeOrder
  have production : QuotedMeasuredInstallation A g h₇ (fun x => s • height x) cb db shapeOrder :=
    elect_quoted_measured_installation (atlas:=A) (hh:=hh) (seed:=seed)
      (q:=p) (spray:=live) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies)
      shapeOrder smooth imm (fun i => (inner i).1) (fun i => (inner i).2)
      prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth
      sites.layout.selector_plateau layer (@firsts) hn hz solved debits rfl
  refine ⟨production,?_⟩
  intro S normS innerS finiteS tensor Test finite loss floor rawRate conversion
  exact QuotedMeasuredInstallation.registered_first_obstruction (q:=criticalDim n - n)
    tensor dualₚ axesₚ A geometry collar carry g cut h₇
    (fun x => s • height x) margins.1 margins.2.1 shapeOrder production
    loss floor rawRate conversion

#print axioms prescribed_metric_registered_front_of_comparison
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
