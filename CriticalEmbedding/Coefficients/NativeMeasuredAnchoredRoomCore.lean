import CriticalEmbedding.Coefficients.NativeMeasuredHaarMenuData
import CriticalEmbedding.Coefficients.NativeMeasuredHaarRegisteredPair

/-! Modular slice `NativeMeasuredAnchoredRoomCore` extracted from `NativeMeasuredAnchoredHaarMenu.lean`. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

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
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Nrm" => normalSpace (I := IM) f
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse
local notation "Target" => CriticalEmbedding.E (criticalDim n)

local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x
local notation "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
      incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
        (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)

section FundedMeanColumns

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped Matrix.Norms.Elementwise NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))

section FirstAnchoredMenu

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  {y:CriticalEmbedding.E n} {x:M} (hx:x∈(extChartAt 𝓘(ℝ, CriticalEmbedding.E n) (chart i)).source)
  (stamp:HeldChartMark (CriticalEmbedding.E n) (n/20)) (kernel:Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x))
  (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f u)

local notation "unitOn" v₁:arg => stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v₁)
  ((originalChartTensorEquiv j₀ hx).symm v₁)=1
local notation "validLabel" l₁:arg v₁:arg => anchors.Hit l₁ N y x hx stamp kernel frames v₁
local notation "earlyLabel" => anchors.Label i true
local notation "fixedMark" l₁:arg => (anchors.frozen l₁).haarMark (registry:=book) (N:=N)
local notation "fixedSheet" l₁:arg => (anchors.frozen l₁).haarSheet (registry:=book)
local notation "fixedArity" l₁:arg => (anchors.frozen l₁).haarArity (registry:=book)

theorem OriginalTerminalTemplates.Anchors.material_haar_room_covering_at_scale
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (O B:Set Model)
    (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O) (forceBody:B⊆O)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (graphBody:B⊆graph.domain)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (cells:∀ l:earlyLabel,(∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) →
      ∃ direction:Vg,∃ radius:ℝ,(anchors.frozen l).Box book N y direction radius ∧ B⊆Metric.ball y radius) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ B⊆P.window ∧ P.window⊆O ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P angularScale,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  classical
  let active : Finset earlyLabel := Finset.univ.filter fun l=>∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v
  have selected (l:earlyLabel) : l∈active ↔ ∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v := by
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  obtain ⟨nullity,v₀,ker₀,unit₀⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names
    (N.row y) (N.onto y atN)
  obtain ⟨l₀,hit₀⟩ := select v₀ ker₀ unit₀
  letI : Nonempty active := ⟨⟨l₀,(selected l₀).mpr ⟨v₀,ker₀,unit₀,hit₀⟩⟩⟩
  let count := Fintype.card active
  let idx : Fin count ≃ active := (Fintype.equivFin active).symm
  have find (v:Vg) (ker:v∈(N.row y).ker) (unit:unitOn v) :
      ∃ j:Fin count,validLabel (idx j).val v := by
    obtain ⟨l,hit⟩ := select v ker unit
    let label:active := ⟨l,(selected l).mpr ⟨v,ker,unit,hit⟩⟩
    exact ⟨idx.symm label,by simpa only [Equiv.apply_symm_apply] using hit⟩
  choose direction rad box contains using fun j:Fin count =>
    cells (idx j).val ((selected (idx j).val).mp (idx j).property)
  have paid (j:Fin count) := (anchors.frozen (idx j).val).haar_gaussian_field_with_pair_at_scale (registry:=book) (N:=N)
    metricPos stressEq isHaar compact mass y (direction j) (rad j) (box j) angularScale positiveScale atMost
  let field (j:Fin count) := (paid j).2.1.choose
  let coordI : (N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr
    exact (congrArg (fun k=>(N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E k) nullity).mp e
  let W := (O∩graph.domain)∩⋂ j:Fin count,Metric.ball y (rad j)
  have opened : IsOpen W :=
    (openO.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _=>Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨atO,graph.center_mem⟩,mem_iInter.mpr fun j=>Metric.mem_ball_self (box j).1⟩
  have into (j:Fin count) : W⊆Metric.ball y (rad j) := fun _ h=>mem_iInter.mp h.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count,positiveCount:=Fintype.card_pos,sheet:=fun j=>fixedSheet (idx j).val,
      arity:=fun j=>fixedArity (idx j).val,mark:=fun j=>(anchors.frozen (idx j).val).haarMarkAtScale (registry:=book) (N:=N) angularScale,
      graph:=graph,coordinates:=coordI.toContinuousLinearEquiv,window:=W,openWindow:=opened,atCenter:=yc,
      basis:=eb,samplingRadius:=angularScale,radius_pos:=positiveScale,
      original:=fun j =>
        { anchor:=(field j).anchor, frequency:=(field j).frequency,
          angular:=(field j).angular, offset:=(field j).offset, offsetSmooth:=(field j).offsetSmooth.mono (into j),
          inside:=fun z hz t => (field j).inside z (into j hz) t,
          realizes:=fun z hz t => (field j).realizes z (into j hz) t },
      inGraph:=fun _ h=>h.1.2,inDomain:=fun _ h=>graphInside h.1.2,mass:=fun j=>(paid j).1,
      integrable:=fun z hz j=>((paid j).2.2.2 z (into j hz)).1,
      regular:=fun j=>(paid j).2.2.1.mono (into j) }
  refine ⟨P,rfl,fun z hz=>⟨⟨forceBody hz,graphBody hz⟩,mem_iInter.mpr fun j=>contains j hz⟩,
    fun _ hz=>hz.1.1,fun _ hz=>same hz.1.1,?_,?_⟩
  · apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
    intro v ker _ unit
    obtain ⟨j,live,within,_,d₁,checked⟩ := find v ker unit
    have charged := (anchors.frozen (idx j).val).haar_gaussian_field_and_ratio_at_scale (registry:=book) (N:=N)
      metricPos stressEq isHaar compact mass y v d₁ checked angularScale positiveScale atMost
    have signed := ((charged.2.2.2 y (Metric.mem_ball_self checked.1)).2 v (Metric.mem_ball_self checked.1)).2
    refine ⟨j,?_⟩
    rw [P.menu_column y P.atCenter, MaterialHaarRoom.sheetLaw]
    simpa using! signed
  · let menu : anchors.HaarMenu hx stamp kernel frames P angularScale :=
      {active:=active,index:=idx,order_eq:=HEq.rfl,selected:=selected,hits:=find,radius:=rfl,scale_le:=atMost,
            basis_eq:=rfl,sheet_eq:=fun _=>rfl,arity_eq:=fun _=>rfl,mark_eq:=fun _=>HEq.rfl,
            gaussian_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.1 z hz)),
            ratio_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.2.1 z hz)),
            pair_eq:=fun j z hz=>heq_of_eq (funext ((paid j).2.1.choose_spec.2.2 z hz)),
            column_eq:=fun _ _=>rfl,coordinates_norm:=fun u=>coordI.symm.norm_map u,
            center_projection:=proj,inclusion_bound:=fun z hz=>inclusion z hz.1.2}
    exact ⟨menu,⟨{
      forcingDomain:=O,open_forcing:=openO,center:=atO,forcing_eq:=same,
      direction:=direction,radius:=rad,box:=box,window_eq:=rfl}⟩⟩

theorem OriginalTerminalTemplates.Anchors.material_haar_room_covering
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (O B:Set Model)
    (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O) (forceBody:B⊆O)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (graphBody:B⊆graph.domain)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (cells:∀ l:earlyLabel,(∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) →
      ∃ direction:Vg,∃ radius:ℝ,(anchors.frozen l).Box book N y direction radius ∧ B⊆Metric.ball y radius) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ B⊆P.window ∧ P.window⊆O ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  exact anchors.material_haar_room_covering_at_scale (N:=N) hx stamp kernel frames metricPos
    stressEq isHaar compact mass r (δpos.trans_le δsmall) le_rfl atN demand O B openO atO same
    forceBody graph graphInside proj inclusion graphBody select cells

/-- The labels are indexed before the row is reached. At the first
choice of a physical menu, select the active subset of these labels.
Multiple stress tests selecting one label read its identical frozen
angular function. No choice of a representative stress renames it. -/
theorem OriginalTerminalTemplates.Anchors.material_haar_room_with_window
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  classical
  obtain ⟨O,same,openO,atO⟩ := mem_nhds_iff.mp force
  obtain ⟨graph,graphInside,proj,inclusion⟩ := exists_normalized_mean_kernel_graph N y atN
  have cells (l:earlyLabel) (selected:∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) :
      ∃ v:Vg,∃ s:ℝ,(anchors.frozen l).Box book N y v s ∧ (∅:Set Model)⊆Metric.ball y s := by
    obtain ⟨v,_,_,_,_,_,s,box⟩ := selected
    exact ⟨v,s,box,empty_subset _⟩
  obtain ⟨P,_,_,_,pay,signed,menu,receipt⟩ := anchors.material_haar_room_covering
    (N:=N) hx stamp kernel frames metricPos stressEq isHaar compact mass atN demand O ∅
    openO atO same (empty_subset _) graph graphInside proj inclusion (empty_subset _) select cells
  exact ⟨P,pay,signed,menu,receipt⟩

/-- Select the actual finite Haar menu on a specified material ball.
Every active angular field is certified throughout the ball before it
enters the plan. Its graph is the supplied normalized kernel graph. -/
theorem OriginalTerminalTemplates.Anchors.material_haar_room_on_ball_at_scale
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (s:ℝ) (hs:0<s) (small:s≤r) (force:EqOn N.forcing demand (Metric.ball y s))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y s⊆graph.domain)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤r)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (registered:∀ (l:earlyLabel) (v:Vg),validLabel l v →
      ∃ live:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ mem:live∈(anchors.family i true l.1).window l.2,
        (anchors.matched l live mem).nominalJetPair book=nominal) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y s ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P angularScale,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  have cells (l:earlyLabel) (sel:∃ v∈(N.row y).ker,unitOn v ∧ validLabel l v) :
      ∃ dir:Vg,∃ t:ℝ,(anchors.frozen l).Box book N y dir t ∧ Metric.ball y s⊆Metric.ball y t := by
    obtain ⟨v,_,_,hit⟩ := sel
    obtain ⟨live,mem,pair⟩ := registered l v hit
    refine ⟨live.val.1.2,s,anchors.frozen_box_on_ball l live mem N y s hs small (fit.trans graphInside) ?_,
      Subset.rfl⟩
    intro z hz
    change _root_.Dist.dist (N.row z,fderiv ℝ N.row z) ((anchors.matched l live mem).nominalJetPair book)≤r
    rw [pair]
    exact «near» z hz
  obtain ⟨P,gp,within,sub,forcing,signed,menu,receipt⟩ := anchors.material_haar_room_covering_at_scale
    (N:=N) hx stamp kernel frames metricPos stressEq isHaar compact mass angularScale positiveScale atMost atN demand
    (Metric.ball y s) (Metric.ball y s) Metric.isOpen_ball (Metric.mem_ball_self hs) force
    Subset.rfl graph graphInside proj inclusion fit select cells
  exact ⟨P,gp,Subset.antisymm sub within,forcing,signed,menu,receipt⟩

theorem OriginalTerminalTemplates.Anchors.material_haar_room_on_ball
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (s:ℝ) (hs:0<s) (small:s≤r) (force:EqOn N.forcing demand (Metric.ball y s))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y s⊆graph.domain)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    («near»:∀ z∈Metric.ball y s,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal≤r)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v)
    (registered:∀ (l:earlyLabel) (v:Vg),validLabel l v →
      ∃ live:l.1.val.core ×ˢ orthogonalOutputActions ObsOut,
      ∃ mem:live∈(anchors.family i true l.1).window l.2,
        (anchors.matched l live mem).nominalJetPair book=nominal) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y s ∧
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed ∧
      ∃ menu:anchors.HaarMenu hx stamp kernel frames P,
        Nonempty (menu.WindowReceipt anchors hx stamp kernel frames demand) := by
  exact anchors.material_haar_room_on_ball_at_scale (N:=N) hx stamp kernel frames metricPos
    stressEq isHaar compact mass r (δpos.trans_le δsmall) le_rfl atN demand s hs small force
    graph graphInside proj inclusion fit nominal «near» select registered

theorem OriginalTerminalTemplates.Anchors.material_haar_room
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (select:∀ v∈(N.row y).ker,unitOn v → ∃ l:earlyLabel,validLabel l v) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ Nonempty (anchors.HaarMenu hx stamp kernel frames P) := by
  obtain ⟨P,same,signed,menu,_⟩ := anchors.material_haar_room_with_window (N:=N) hx stamp kernel frames
    metricPos stressEq isHaar compact mass atN demand force select
  exact ⟨P,same,signed,⟨menu⟩⟩

include hh rawSmooth in
/-- The reached material slot selects a subset of the early labels before constructing its Haar room. -/
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_with_window
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (force:N.forcing=ᶠ[𝓝 y] demand)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:_root_.Dist.dist (N.row y,fderiv ℝ N.row y)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  apply anchors.material_haar_room_with_window (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    atN demand force
  intro v null unit
  obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
  obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
  exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
    (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
    (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
    a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
    x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress «near»

include hh rawSmooth in
/-- Buy a reached room on the specified ball using the full measured pair
throughout it and the same original angular kernel at its center. -/
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball_at_scale
    (angularScale:ℝ) (positiveScale:0<angularScale) (atMost:angularScale≤r)
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (t:ℝ) (ht:0<t) (small:t≤r)
    (force:EqOn N.forcing demand (Metric.ball y t))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y t⊆graph.domain)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:∀ z∈Metric.ball y t,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P angularScale,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
  apply anchors.material_haar_room_on_ball_at_scale (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    angularScale positiveScale atMost atN demand t ht small force graph graphInside proj inclusion fit nominal (fun z hz=>(«near» z hz).le)
  · intro v null unit
    obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
    obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
    exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress («near» y (Metric.mem_ball_self ht))
  · intro l v hit
    obtain ⟨live,mem,physical,_⟩ := hit
    refine ⟨live,mem,?_⟩
    exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      (anchors.matched l live mem) v physical

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_material_haar_room_on_ball
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg) (t:ℝ) (ht:0<t) (small:t≤r)
    (force:EqOn N.forcing demand (Metric.ball y t))
    (graph:KernelAtlasChart N.row (N.row y).ker y) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2) (fit:Metric.ball y t⊆graph.domain)
    (hits:OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
      (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx N y)
    («near»:∀ z∈Metric.ball y t,_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<r) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  let nominal:=(originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)
  apply anchors.material_haar_room_on_ball (N:=N) hx (terminalMark (chart i) terminalWidth x)
    (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) metricPos stressEq isHaar compact mass
    atN demand t ht small force graph graphInside proj inclusion fit nominal (fun z hz=>(«near» z hz).le)
  · intro v null unit
    obtain ⟨old,oldUnit,oldKer,nearStress,both⟩ := hits v null unit
    obtain ⟨R,atR,_,_,_⟩ := both 1 (Or.inl rfl)
    exact anchors.reached_hit (side:=true) (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x hx actual old oldUnit oldKer N atN v (R.subset atR) nearStress («near» y (Metric.mem_ball_self ht))
  · intro l v hit
    obtain ⟨live,mem,physical,_⟩ := hit
    refine ⟨live,mem,?_⟩
    exact OriginalTerminalTemplates.Address.reached_registered_pair (width:=width) (pulseWidth:=pulseWidth)
      (names:=names) (rooms:=rooms) (U:=U) (hh:=hh) (place:=place) (seed:=seed) (doors:=doors)
      (spray:=spray) (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      book hx a charts center hy actual solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      (anchors.matched l live mem) v physical

include hh rawSmooth in
/-- The prescribed forcing plateau and its purchased kernel graph define the first Haar room on the same ball. -/
theorem OriginalTerminalTemplates.Anchors.reached_first_room_of_plateau_at_scale (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r)
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (field:Model→Vg→L[ℝ]CriticalEmbedding.E qFrame)
    (metAt:N.metric y=met) (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx
      (field y) (fderiv ℝ field y))
    (demand:Model→StrongDual ℝ Vg) (t δread:ℝ) (ht:0<t) (small:2*t≤r) (readCap:δread≤r)
    (force:∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] demand)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (fit:Metric.closedBall y (2*t)⊆graph.domain) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2)
    («near»:∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δread) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P angularScale,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) := by
  have extend:t≤2*t:=by linarith only [ht]
  have atN:y∈N.domain:=graphInside (fit (Metric.mem_closedBall_self (ht.le.trans extend)))
  have hits := OriginalTrueKernelNodes.normal_mean_rooms_at
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place) (doors:=doors) (hh:=hh)
    (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth) (fields:=fields) (spray:=spray)
    j₀ basis₀ met eb chart laws bodies r i x hx N y atN field stressEq metAt row jet nodes
  have inner:Metric.ball y t⊆Metric.closedBall y (2*t):=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall extend)
  exact anchors.reached_material_haar_room_on_ball_at_scale
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx angularScale hscale.1 hscale.2 a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass
    atN demand t ht (extend.trans small) (fun z hz=>(force z (Metric.ball_subset_closedBall hz)).eq_of_nhds)
    graph graphInside proj inclusion (inner.trans fit) hits (fun z hz=>(«near» z (inner hz)).trans_le readCap)

include hh rawSmooth in
theorem OriginalTerminalTemplates.Anchors.reached_first_room_of_plateau
    (a:M) (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (center:Model) (hy:center+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target)
    (actual:(extChartAt IM (chart i)).symm (center+(terminalWidth:ℝ) • y)=x)
    (solve:SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs:1≤strength) (rangeχ:∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked:∀ h,tsupport (d h)⊆interior {z | χ h z=1})
    (imm:∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (rad:ℝ)
    (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hflag:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hsite:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (smooth:∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (field:Model→Vg→L[ℝ]CriticalEmbedding.E qFrame)
    (metAt:N.metric y=met) (row:N.row y=field y) (jet:fderiv ℝ N.row y=fderiv ℝ field y)
    (nodes:OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i x hx
      (field y) (fderiv ℝ field y))
    (demand:Model→StrongDual ℝ Vg) (t δread:ℝ) (ht:0<t) (small:2*t≤r) (readCap:δread≤r)
    (force:∀ z∈Metric.closedBall y t,N.forcing=ᶠ[𝓝 z] demand)
    (graph:KernelAtlasChart N.row (N.row y).ker y)
    (fit:Metric.closedBall y (2*t)⊆graph.domain) (graphInside:graph.domain⊆N.domain)
    (proj:graph.coordinates=(N.row y).ker.orthogonalProjectionOnto)
    (inclusion:∀ z∈graph.domain,‖graph.inclusion z‖≤2)
    («near»:∀ z∈Metric.closedBall y (2*t),_root_.Dist.dist (N.row z,fderiv ℝ N.row z)
      (originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a center y,
       originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a center y)<δread) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.graph=graph ∧ P.window=Metric.ball y t ∧
      EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ ∃ menu:anchors.HaarMenu hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P,
        Nonempty (menu.WindowReceipt anchors hx _ _ _ demand) :=
  anchors.reached_first_room_of_plateau_at_scale (N:=N)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
    (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth) hx r ⟨δpos.trans_le δsmall,le_rfl⟩ a charts center hy actual solve hs
    rangeχ marked imm rad geom rot hd hflag hsite smooth metricPos stressEq isHaar compact mass field metAt row jet nodes
    demand t δread ht small readCap force graph fit graphInside proj inclusion «near»

end FirstAnchoredMenu
end FundedMeanColumns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
