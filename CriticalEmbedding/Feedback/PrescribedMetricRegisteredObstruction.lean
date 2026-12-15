import CriticalEmbedding.Coefficients.NativeRegisteredMetricVisits
import CriticalEmbedding.Feedback.QuotedRegisteredFailure

/-! From the prescribed metric itself, with no price or chart hypotheses.
This produces the least failed physical state if the target is absent;
it does not eliminate that state. -/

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
local notation "Label" => Fin (4*n)
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)
open SignedPencils.P04 GlobalEmbedding.Upgrade Topology
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise ComplexOrder
local notation "Height" => CriticalEmbedding.E ((n-2)*(n-1)/2)
local notation "axesₚ" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
local notation "dualₚ" => ((axesₚ).map (InnerProductSpace.toDual ℝ (CriticalEmbedding.E n)).toContinuousLinearEquiv.toLinearEquiv)
open scoped NNReal
open Convergence.RegisteredGridSpectrum SpatialGridPriceBook
local notation "Pos" => {t : ℝ // 0 < t}
universe uTest

theorem prescribed_metric_registered_obstruction
    (dimension : max originalFourThreshold physicalSchurThreshold ≤ n)
    (g : Reference.Draft.Metric n M) :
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
      ∀ {Test : Type uTest} [Fintype Test] (loss : ℕ → SamplingLosses Test)
        (floor : ℕ → ℝ) (rawRate : ℕ → Pos) (conversion : Pos),
        QuotedRegisteredFailure (q:=criticalDim n - n) (registeredMaterialTensor n)
          dualₚ axesₚ A geometry collar g seven mark cb db shapeOrder loss floor rawRate conversion := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h₇,height,hh,s,hs,g₀,cb,db,reserve,half,margins,lim,realizes,contract,
    f,a,ha,small,smooth,imm,nearby,derivative,seed,weight,weak,fields,r,hr,hpos,inventory,
    C,minors,sparse,old,hOld,bank,hBank,library,w,t,initial,basic,indices,A,cut,charts,
    geometry,carry,covered,observed,collar,δₐ,positive,bounded,price,one,comparison,
    ρ,hrho,sf,hsf,θ,hθ,sw,hsw,K,O,d,ds,η,sites,hflag,copies,χ,inner,layer,nerve,
    code,chooseInteger⟩ := exists_registered_metric_visits dimension g (fun _ => 1)
  obtain ⟨z,m,member,candidate,chooseEpsilon⟩ :=
    chooseInteger 1 zero_lt_one univ isOpen_univ (Set.mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  obtain ⟨ε,smallE,solved,geom,firsts,debits,program⟩ := chooseEpsilon 1 zero_lt_one
  unfold RegisteredSignedVisitProgram at program
  obtain ⟨E,V,B',op,slab,sm,norm,comparisonOn,live,pick⟩ := program
  obtain ⟨prior,hPrior,p,hp,test,regular,rot,unit,read,pair,both,signs,rooms,complex,visits,offer⟩ :=
    pick (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
      univ isOpen_univ (Set.mem_univ _)
  let f₀ : inventory.Inputs → M → ℝ := fun _ _ => 0
  have smoothRaw : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (affineGlobalField inventory.atlas f₀ (inventory.jetCoordinates t) i) :=
    fun i => (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ i) from contMDiff_const).add
      (finiteJetField_contMDiff inventory.atlas (inventory.jetCoordinates t) i)
  refine ⟨h₇,fun x => s • height x,cb,db,margins,indices,A,geometry,collar,cut,
    charts,carry,covered,observed,⟨δₐ,positive,bounded,price,one,comparison⟩,?_⟩
  intro shapeOrder
  have production : QuotedMeasuredInstallation A g h₇ (fun x => s • height x) cb db shapeOrder :=
    elect_quoted_measured_installation (atlas:=A) (hh:=hh) (seed:=seed)
      (q:=p) (spray:=live) (rawSmooth:=smoothRaw) (core:=K) (copies:=copies)
      shapeOrder smooth imm (fun i => (inner i).1) (fun i => (inner i).2)
      hflag sites.layout.selector_smooth sites.layout.donor_smooth
      sites.layout.selector_plateau layer (@firsts) hn hz solved debits rfl
  refine ⟨production,?_⟩
  intro Test finite loss floor rawRate conversion
  exact QuotedMeasuredInstallation.registered_first_obstruction (q:=criticalDim n - n)
    (registeredMaterialTensor n) dualₚ axesₚ A geometry collar carry g cut h₇
    (fun x => s • height x) margins.1 margins.2.1 shapeOrder production
    loss floor rawRate conversion

#print axioms prescribed_metric_registered_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
