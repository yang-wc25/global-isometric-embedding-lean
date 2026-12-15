import CriticalEmbedding.Feedback.RegisteredConnectionObstruction
import CriticalEmbedding.Feedback.RegisteredPrefixCurvature
import CriticalEmbedding.Feedback.RegisteredTerminalCurvature
import CriticalEmbedding.Feedback.RegisteredRecipeInitialNormals
import CriticalEmbedding.Coefficients.NativePolarSeedElection

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 9000
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 180000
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
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance


open Convergence Convergence.Smoothing Installation.TerminalMetricBudget.InstalledPacket
open Installation.FiniteInstallationFamily Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget Installation.FiniteStageMetricBudget Correction.Phase1
open GlobalEmbedding.NormalPolar GlobalEmbedding.Offline Installation.PolarGap
open scoped NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) installedFormNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) := inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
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
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh B spray q}
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M) (copies : ClosedCopyPrograms «D».name core d ds)

local notation "ψ" => originalPaidCopyWeight core copies
variable {rawSmooth core copies}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
private local instance (priority := 2100) curvatureRiemannianTangentNorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [h : Bundle.RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace (modelWithCornersSelf ℝ (CriticalEmbedding.E n)) x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology (h.g.continuousAt x) (h.g.isVonNBounded x)
local notation "Φ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε

local notation "bCount" => «D».beforePulse
local notation "physicalHeight" => inventoryHeight «D» height
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation:max "ord" t:arg => (fun i : Fin «D».beforePulse => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t
open RegisteredChartPrices
local notation "Nrm" => normalSpace (I := IM) f
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
private abbrev curvatureWindowRecipe (strength:ℝ) : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation:max "recipe" held:arg => curvatureWindowRecipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (χ:=χ) (ε:=ε) (weight:=weight) held
local notation:max "col" held:arg v:arg pl:arg =>
  actualGraphColumns (recipe held) f v physicalHeight s
    (OriginalGraphAt.immersive pl) (OriginalGraphAt.door pl) weak member₄
local notation:max "criticalF" v:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph v height s)

open Installation.FirstJetClass

/-- The registered first image at the installed map. The angle in a
subsequent terminal comparison is not part of the choice of frame. -/
def RegisteredInitialFrames (Reg Lab : Type*) [Fintype Lab]
    {slots : ℕ} {U₀ : PrefixChartCollars atlas slots} {patch : M → Set M}
    (rooms : FundedPolarChartCover atlas U₀ patch)
    (F₀ : M → CriticalEmbedding.E (criticalDim n)) (e₀ : FiniteInstallationFamily.Scale) (μ₀ : ℝ) : Prop :=
  criticalDim n - n + n = criticalDim n ∧
  ∀ a∈rooms.centers, ∀ center:Model,
    let i := rooms.chart a
    ∃ (w : Window Reg Lab (Fin slots) (Fin 2) n (criticalDim n) (criticalDim n))
      (frame : OldFrame n (criticalDim n) (criticalDim n - n)),
    w.μ=μ₀ ∧ w.scale=e₀ ∧ w.center=center ∧ 1≤w.C ∧
    ∀ y:Model, center+(e₀:ℝ) • y ∈ Metric.ball (atlas.chart i a) (rooms.radius a/8) →
      y∈w.domain ∧
      LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) ∧
      (∀ l, frame.kind l=.ordinary → 0≤frame.cutoff l y ∧ frame.cutoff l y≤1) ∧
      fderiv ℝ (nativePosition (F₀ ∘ ((atlas.chart i).symm:Model→M)) center e₀) y =
        fderiv ℝ (w.old+w.Z) y

private abbrev installationRawColumn :
    (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ) ≃L[ℝ]
      (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) :=
  (Module.finBasis ℝ _).equivFun.toContinuousLinearEquiv.symm

local notation "regLabel" => physicalTerminalLabels
  (receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) (fun _ => 1) 1 1 1)

private theorem registered_frame_from_paid_points
    {Reg Lab : Type*} [Fintype Lab] {slots J : ℕ}
    {w : Window Reg Lab (Fin slots) (Fin 2) n (criticalDim n) (criticalDim n)}
    {K Ω : Set Model} {init : MainPacket.Event Lab (criticalDim n) → ℝ}
    (_good : w.Valid J K Ω init)
    (e₀ : OpenPartialHomeomorph M Model) (F₀ : M → CriticalEmbedding.E (criticalDim n))
    {frame : OldFrame n (criticalDim n) (criticalDim n-n)}
    (data : 1≤w.C ∧ ∀ y∈w.domain,
      LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) ∧
      (∀ l, frame.kind l=.ordinary → 0≤frame.cutoff l y ∧ frame.cutoff l y≤1) ∧
      fderiv ℝ (nativePosition (F₀ ∘ (e₀.symm:Model→M)) w.center w.scale) y =
        fderiv ℝ (w.old+w.Z) y)
    (Ω₀ : Set Model) (sub : ∀ y, w.center+(w.scale:ℝ) • y ∈ Ω₀ → y∈w.domain) :
    ∃ (v : Window Reg Lab (Fin slots) (Fin 2) n (criticalDim n) (criticalDim n))
      (φ : OldFrame n (criticalDim n) (criticalDim n - n)),
    v.μ=w.μ ∧ v.scale=w.scale ∧ v.center=w.center ∧ 1≤v.C ∧
    ∀ y:Model, w.center+(w.scale:ℝ) • y ∈ Ω₀ →
      y∈v.domain ∧
      LinearMap.range (φ.frame y).toLinearMap = firstJetNormal (fderiv ℝ v.old y) ∧
      (∀ l, φ.kind l=.ordinary → 0≤φ.cutoff l y ∧ φ.cutoff l y≤1) ∧
      fderiv ℝ (nativePosition (F₀ ∘ (e₀.symm:Model→M)) w.center w.scale) y =
        fderiv ℝ (v.old+v.Z) y :=
  ⟨w,frame,rfl,rfl,rfl,data.1,fun y hy => ⟨sub y hy,data.2 y (sub y hy)⟩⟩

/-- The same collar and positive-order curvature tariff are elected before
blocks, the affine guard, the held strength, or the installation. Only
order zero sees the later fixed prefix. A smaller slope, when requested,
is still chosen before any terminal width or embedded start. -/
abbrev CurvatureConnectionInstallation (observer : ℕ → ℕ) (A₀ : BufferedScalarAtlas «ι» n M)
    (g₁ : Reference.Draft.Metric n M) (seven : 7 ≤ n)
    (mark : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (cb₁ db₁ : ℝ)
    (shapeOrder : ℕ) : Prop :=
  ConnectionInstallationUnder (jointConnectionOrder n observer) A₀ g₁ seven mark cb₁ db₁ shapeOrder
    (ConnectionCurvatureRows A₀ shapeOrder)

include hh seed q spray rawSmooth core copies in
theorem elect_curvature_with_initial_normals (observer : ℕ → ℕ) (shapeOrder : ℕ)
    (buy : jointConnectionOrder n observer 1 ≤ shapeOrder)
    (cut : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts.{_,0,0} «D» z m raw sf d ds C code ψ ε Φ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist=(fun x y : M => (riemannianEDist IM x y).toReal) →
    ∃ U : PrefixChartCollars atlas bCount, ∃ charge > (0:ℝ),
    (∀ G : ℕ, BufferedComponentInvoice («D»:=«D») (atlas:=atlas) (seed:=seed)
      (spray:=spray) (q:=installationRawColumn (n:=n) q) (σ:=χ)
      (weight:=weight) (weak:=weak) (fields:=fields) h₇ core copies U G charge) ∧
    ∀ rooms : FundedPolarChartCover atlas U (referencePolarPatch f),
      ConnectionInstallationUnder (jointConnectionOrder n observer) atlas g h₇
        (fun x => s • height x) cb db shapeOrder
        (fun early fixed Fstar e μ => ConnectionCurvatureRows atlas shapeOrder early fixed Fstar e μ ∧
          RegisteredInitialFrames (Register n) regLabel rooms Fstar e μ) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro distance
  obtain ⟨metric,mpos,half,allowance,_⟩ := exists_prepaid_weight_geometry g atlas
  obtain ⟨U,charge,chargePos,billed,installAt⟩ := elect_original_components_before_blocks
    (atlas:=atlas) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (fun G => G) (fun _ => le_rfl) shapeOrder refSmooth refImm regular ranged hsf hds hd outer layer
    (@firsts) hn hz solved prices
  obtain ⟨L,α,roomCap,hL,hα,hRoom,room₁,buyOrder⟩ := prepaid_registered_connection_order_for
    (jointConnectionOrder n observer) (fun _ => le_max_left _ _) atlas cut g
  obtain ⟨early,earlyPos,chartPrices⟩ := elected_original_atlas_terminal_price_before_history
    («D»:=«D») (seed:=seed) (σ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (atlas₁:=atlas) (B₁:=B) (spr₁:=spray) (q₁:=q)
    (shapeOrder+1) U charge chargePos.le rawSmooth hsf hd hds
  refine ⟨U,charge,chargePos,billed,?_⟩
  intro rooms
  refine ⟨metric,mpos,half,allowance,L,α,roomCap,hL,hα,hRoom,room₁,early,earlyPos,?_⟩
  intro bl G radius positive within
  have current : (bl.block 0).grade ≤ G :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨gate,gpos,service⟩ := buyOrder bl radius positive within
  refine ⟨gate,gpos,?_⟩
  intro fine finePos same
  obtain ⟨held,_,rates⟩ := installAt bl G current le_rfl
    (weightInitialAllowance fine metric) (weightInitialAllowance_pos finePos mpos)
    radius positive metric allowance (min_le_right _ _)
  obtain ⟨initialPrice,hi,upper,lower,hl,stages,hs,column,_,_,_,hist,_,_,_,chooseRatio⟩ := rates held le_rfl
  have ph := contMDiff_pi_module_iff.mp solved.2.1
  obtain ⟨late,latePos,r₁,hr₁,prefixPaid⟩ := original_prefix_window_before_chart_grade U (recipe held)
    (fun i => ph i.castSucc) (ph (Fin.last bCount)) shapeOrder upper lower initialPrice stages
    hl ((by norm_num : (0:ℝ) ≤ 2).trans hi) hs.le
  obtain ⟨r₂,hr₂,a₂,ha₂,terminal⟩ := chartPrices hist
  refine ⟨late,latePos,?_⟩
  intro slopeBound live
  obtain ⟨τ,hτ,ratio,t,ht,maxA,hmax,smallBound,fee,hfee,atAmplitude⟩ :=
    chooseRatio (min r₁ r₂) (lt_min hr₁ hr₂) (min (min slopeBound a₂) 1)
      (lt_min (lt_min live ha₂) zero_lt_one)
  have below := smallBound.trans (min_le_left _ _)
  have smallA := smallBound.trans (min_le_right _ _)
  let a := maxA/2
  have inside : a ∈ Ioo (0:ℝ) maxA := ⟨half_pos hmax,half_lt_self hmax⟩
  have unitA : a ∈ Ioc (0:ℝ) 1 := ⟨inside.1,inside.2.le.trans smallA⟩
  obtain ⟨η,hη,u,pl,history⟩ := atAmplitude a inside
  have hμ : 0 < a * totalRatio τ t :=
    mul_pos inside.1 (mul_pos hτ.1 (Finset.prod_pos fun j _ => (ht j).1))
  have le : a * totalRatio τ t ≤ a :=
    mul_le_of_le_one_right inside.1.le
      ((mul_le_of_le_one_right hτ.1.le
        (Finset.prod_le_one₀ (fun i _ => (ht i).1.le) (fun i _ => (ht i).2))).trans hτ.2)
  have unit := le.trans unitA.2
  have tight := le.trans (inside.2.le.trans below)
  refine ⟨a * totalRatio τ t,⟨hμ,unit⟩,tight.trans (min_le_left _ _),?_⟩
  intro bound boundPos
  let bank := criticalHistoryColumns «D» h₇ (col held u pl)
  let beginMap := criticalF u
  obtain ⟨bmax,hbmax,graph⟩ := prefixPaid a τ t ⟨inside.1,inside.2.le.trans smallA⟩ hτ
    (ratio.trans (min_le_left _ _)) ht bank beginMap pl.graph_smooth
  obtain ⟨base,baseSmall,unitBase,_,width,p,e,payment,doors,narrow,small,installed,measured,rows,
    _,_,err,ini,stagesAt,cap,_,reads,starts,windows⟩ :=
    (OriginalTightSeedHistoryWithAllRowsAtOrder.embedded_start
      (hh:=hh) (seed:=seed) (q:=q) (spray:=spray) (rawSmooth:=rawSmooth)
      (core:=core) (copies:=copies) (blocks:=bl) (U:=U) (pl:=pl)
      (analytic:=weightInitialAllowance fine metric)
      (hα:=weightInitialAllowance_pos finePos mpos) (guard:=radius) (hg:=positive)
      current history hτ ht unitA same (min bound bmax) (lt_min boundPos hbmax) distance).2.2
  let amplitude₀ := fun i : Fin bCount => a * prefixRatio t i.castSucc
  let pulse₀ := a * (pulseR t)
  let initial₀ := referenceGraph u physicalHeight s
  let data₀ := recipe held
  let columns₀ := col held u pl
  have valid₀ := actualGraphColumns_valid data₀ f u physicalHeight s pl.smooth
    (inventoryHeight_smooth «D» hh) pl.immersive pl.door weak member₄
    (fun i x => And.right ((And.left (And.right fields)) i x))
    (And.left (And.right (And.right (And.right (And.right fields)))))
  let prior₀ := realize (n:=n) data₀ columns₀ initial₀ width amplitude₀ p pulse₀ bCount
  have carry₀ := realize_carries data₀ columns₀ initial₀ width amplitude₀ p pulse₀ valid₀ doors bCount
  let clock₀ := incomingPulseMark data₀ columns₀ initial₀ prior₀ valid₀ carry₀ p
  let phase₀ := fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (clock₀ x)
  let lift₀ := fun x : M => LinearIsometry.comp
    (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
    (HistoryCoordinates.realizedTerminalSplit data₀ f u physicalHeight s pl.smooth (inventoryHeight_smooth «D» hh)
      pl.immersive pl.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x))
      (And.left (And.right (And.right (And.right (And.right fields)))))
      width amplitude₀ p pulse₀ doors x)
  obtain ⟨_,_,_,relative,_⟩ := installed.2.2.2.2 (fun _ => 0)
  refine ⟨_,e,narrow.trans (min_le_left _ _),small,installed,measured,
    service _ e _ hμ unit installed.1 relative ?_,?_,?_⟩
  · intro centers i y hy j hj order
    have enough : j ≤ G := (order.trans buy).trans
      ((Nat.le_succ shapeOrder).trans (le_max_left _ _))
    exact rows centers i y hy j hj enough
  · intro centers i y seen k hk
    obtain ⟨good,covered,_,_,old,_,whole,_⟩ := windows i (centers i)
    have visible : centers i + (e:ℝ) • y ∈ tsupport (atlas.cutoff i) := by
      change y ∈ tsupport (nativeOuterCutoff (atlas.cutoff i) (centers i) e) at seen
      rwa [nativeOuterCutoff_tsupport] at seen
    have gradeOK : shapeOrder+1 ≤ G := le_max_left _ _
    have jets := terminal i (ord t) (pulseR t) (termR τ t) held phase₀ lift₀ _ rfl
      (original_window_lower_order good gradeOK) covered
      (ratio.trans (min_le_right _ _)) (tight.trans (min_le_right _ _))
    exact graph G gradeOK (installedQuarticAmplitude atlas bl (weightInitialAllowance fine metric)
        radius positive/4) err column base width p e (baseSmall.trans (min_le_right _ _)) unitBase ini
      stagesAt payment i (centers i) (Register n) _ (Fin bCount) (Fin 2) _ _ _ _ good rfl old _ _
      whole early jets y visible (U.observes i visible) k hk

  · have sizeTarget := inventory_target_size (M:=M) (n:=n) (pos:=pos) «D»
    have dim : criticalDim n - n + n = criticalDim n := by omega
    let names : Fin (criticalDim n - n) ≃ Fin bCount ⊕ (Unit ⊕ Fin ((2*n-1)-n)) :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
        omega)
    obtain ⟨seeds⟩ := exists_original_polar_seeds «D» raw z m ρ θ ds χ ε held weight weak fields
      u height s h₇ pl.smooth hh pl.immersive pl.door rooms names refSmooth refImm
    have validAt := (critical_history_valid «D» h₇ data₀ columns₀ u height s).mpr valid₀
    have doorsAt := (critical_history_doors «D» h₇ data₀ columns₀ u height s width amplitude₀ p pulse₀).mpr doors
    let fraction := fun j : Fin bCount => donorFraction χ
      (upperSiteLabel (p:=bCount+1) (d:=siteColorBound (oldDegree n))) j.castSucc
    have bounded (j : Fin bCount) (x : M) : fraction j x ∈ Icc (0:ℝ) 1 :=
      donorFraction_range χ ranged upperSiteLabel j.castSucc x
    refine ⟨dim,?_⟩
    intro anchor _ center i
    obtain ⟨good,_,_,_,old,_,whole,_⟩ := windows i center
    have data := registered_recipe_initial_normals _ good names
      (originalPulseRecipe «D» raw z m ρ θ ds ε held weight) fraction
      beginMap (seeds.critical anchor) bank.weak width p (atlas.chart i) (atlas.smoothChart i)
      (U.patch_open i) (U.patch_target i) dim bounded bank amplitude₀ pulse₀
      (a/(base:ℝ)) upper lower column cap (seeds.critical_columns anchor)
      validAt doorsAt (reads i) old _ _ whole
    refine registered_frame_from_paid_points good (atlas.chart i) _ data
      (Metric.ball (atlas.chart i anchor) (rooms.radius anchor/8)) ?_
    intro y hy
    have patch := (rooms.supported anchor _
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (show rooms.radius anchor/8 ≤ rooms.radius anchor by linarith only [rooms.positive anchor]) hy))).1
    exact patch

#print axioms elect_curvature_with_initial_normals

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
