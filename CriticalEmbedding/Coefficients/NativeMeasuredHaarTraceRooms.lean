import CriticalEmbedding.Coefficients.NativeMeasuredHaarAddressFields

/-! Modular slice `NativeMeasuredHaarTraceCore` extracted from `NativeMeasuredTraceHaarRoom.lean`. -/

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
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse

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

section TraceHaarRoom

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)
  {y:CriticalEmbedding.E n} {x:M} (hx:x∈(extChartAt 𝓘(ℝ, CriticalEmbedding.E n) (chart i)).source)

variable (stamp:HeldChartMark (CriticalEmbedding.E n) (n/20)) (kernel:Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x))
  (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f u)

local notation "sheetOf" a₁:arg => OriginalTerminalTemplates.Address.haarSheet (registry:=book) (addr:=a₁)
local notation "arityOf" a₁:arg => OriginalTerminalTemplates.Address.haarArity (registry:=book) (addr:=a₁)
local notation "markOf" a₁:arg => OriginalTerminalTemplates.Address.haarMark (registry:=book) (addr:=a₁) (N:=N)
local notation "μOf" a₁:arg => compactMaterialHaar (bodies i (sheetOf a₁) (arityOf a₁))
  (laws i (sheetOf a₁) (arityOf a₁))
local notation "unitAt" v₁:arg => stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v₁)
  ((originalChartTensorEquiv j₀ hx).symm v₁)=1

/-- A receipt for each purchased column. Its law and angular map are those
of the indexed cell at the actual late stem. The two finite indices, room
label and template center, may recur with different late stems. -/
structure OriginalTerminalTemplates.HaarTrace (P:MaterialHaarRoom (laws i) (bodies i) N y) where
  address : Fin P.count→book.Address i true
  direction : Fin P.count→Vg
  size : Fin P.count→ℝ
  null : ∀ j,direction j∈(N.row y).ker
  unit : ∀ j,unitAt (direction j)
  physical : ∀ j,(address j).physicalAt book x hx stamp kernel frames (direction j)
  box : ∀ j,(address j).Box book N y (direction j) (size j)
  inside : ∀ j,P.window⊆Metric.ball y (size j)
  cover : ∀ w∈(N.row y).ker,unitAt w → ∃ j,w∈Metric.ball (direction j) (size j)
  stress_near : ∀ j w,w∈Metric.ball (direction j) (size j) → ‖w-(address j).mark.2‖≤r
  radius : P.samplingRadius=r
  coordinates_norm : ∀ u,‖P.coordinates.symm u‖=‖u‖
  center_projection : P.graph.coordinates=(N.row y).ker.orthogonalProjectionOnto
  inclusion_bound : ∀ z∈P.window,‖P.graph.inclusion z‖≤2
  basis_eq : P.basis=eb
  sheet_eq : ∀ j,P.sheet j=sheetOf (address j)
  arity_eq : ∀ j,P.arity j=arityOf (address j)
  mark_eq : ∀ j,HEq (P.mark j) (markOf (address j))
  column_eq : ∀ j z,N.primaryColumn z
      (compactMaterialHaar (bodies i (P.sheet j) (P.arity j)) (laws i (P.sheet j) (P.arity j)))
      (P.mark j z)=N.primaryColumn z (μOf (address j)) ((markOf (address j)) z)

/-- Make the finite menu by covering the prescribed-unit kernel of the
reached row. Exactly these addressed marks define the room on its entire
window. The cover, the sign and all column identities concern this one room. -/
theorem OriginalTerminalTemplates.material_haar_room_of_addresses
    (charts:∀ l,(atlas.chart l).toPartialEquiv=extChartAt IM (chart l))
    (metricPos:∀ v:Vg,v≠0→0<met v v) (stressEq:N.stress=j₀)
    (isHaar:∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ l k,IsCompact (bodies i l k)) (mass:∀ l k,0<laws i l k (bodies i l k))
    (atN:y∈N.domain) (demand:Model→StrongDual ℝ Vg)
    (O:Set Model) (openO:IsOpen O) (atO:y∈O) (same:EqOn N.forcing demand O)
    (selected:∀ v∈(N.row y).ker,unitAt v → ∃ a:book.Address i true,
      a.physicalAt book x hx stamp kernel frames v ∧ ∃ d₁:ℝ,a.Box book N y v d₁) :
    ∃ P:MaterialHaarRoom (laws i) (bodies i) N y,P.window⊆O ∧ EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧ Nonempty (book.HaarTrace hx stamp kernel frames P) := by
  classical
  let z₀ := (extChartAt IM (chart i)) x
  have target : z₀∈(extChartAt IM (chart i)).target := (extChartAt IM (chart i)).map_source hx
  let point := fun _ : Model => z₀
  obtain ⟨K,compactK,V,_,yV,_,cap⟩ := local_chart_unit_bound (g:=g) (atlas:=atlas) (tensor:=j₀)
    basis₀ chart charts i N.domain N.openDomain point continuousOn_const (fun _ _=>target) y atN
  let en := fun w:Vg => nominalChartEnergy basis₀ (chart i) j₀ g (z₀,w)
  have continuousE : Continuous en := continuousOn_univ.mp
    ((nominalChartEnergy_continuousOn basis₀ (chart i) j₀ g).comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨target,mem_univ _⟩))
  let S := {v:Vg | (N.row y) v=0 ∧ en v=1}
  have closed : IsClosed S := (isClosed_eq (N.row y).continuous continuous_const).inter
    (isClosed_eq continuousE continuous_const)
  have compactS : IsCompact S := compactK.of_isClosed_subset closed (fun w hw=>cap y yV w hw.2)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compactS
  have enEq (w:Vg) := nominalChartEnergy_original basis₀ (chart i) j₀ g x hx w
  have units (u:S) : unitAt u.val := (enEq u.val).symm.trans u.property.2
  choose addr physical originalRad originalBox using fun u:S => selected u.val u.property.1 (units u)
  have centerNear (u:S) : ‖u.val-(addr u).mark.2‖<r := by
    obtain ⟨_,old,_,_,markEq,close⟩ := physical u
    simpa only [markEq] using close
  let rad (u:S) := min (originalRad u) (r-‖u.val-(addr u).mark.2‖)
  have radPos (u:S) : 0<rad u := lt_min (originalBox u).1 (sub_pos.mpr (centerNear u))
  have stressNear (u:S) (w:Vg) (hw:w∈Metric.ball u.val (rad u)) : ‖w-(addr u).mark.2‖≤r := by
    have step : _root_.Dist.dist w u.val<r-‖u.val-(addr u).mark.2‖ :=
      (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
    have tri := dist_triangle w u.val (addr u).mark.2
    rw [dist_eq_norm w (addr u).mark.2,dist_eq_norm u.val (addr u).mark.2] at tri
    linarith only [step,tri]
  have box (u:S) : (addr u).Box book N y u.val (rad u) := by
    have sub (p:Model) : Metric.ball p (rad u)⊆Metric.ball p (originalRad u) :=
      Metric.ball_subset_ball (min_le_left _ _)
    refine ⟨radPos u,(sub y).trans (originalBox u).2.1,?_⟩
    intro z hz
    obtain ⟨works,test⟩ := (originalBox u).2.2 z (sub y hz)
    exact ⟨works,fun w hw=>test w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩
  let balls (u:S) : Set S := (Subtype.val : S→Vg) ⁻¹' Metric.ball u.val (rad u)
  have allS : (univ:Set S)⊆⋃ u:S,balls u :=
    fun u _ => mem_iUnion.mpr ⟨u,Metric.mem_ball_self (box u).1⟩
  obtain ⟨indices,covered⟩ := isCompact_univ.elim_finite_subcover balls
    (fun _=>Metric.isOpen_ball.preimage continuous_subtype_val) allS
  have indexFor (v:Vg) (null:v∈(N.row y).ker) (unit:unitAt v) :
      ∃ u∈indices,v∈Metric.ball u.val (rad u) := by
    obtain ⟨u, hu, hv⟩ := mem_iUnion₂.mp (covered (mem_univ (⟨v,null,(enEq v).trans unit⟩ : S)))
    change v ∈ Metric.ball u.val (rad u) at hv
    exact ⟨u, hu, hv⟩
  obtain ⟨nullity,v,member,unit⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names
    (N.row y) (N.onto y atN)
  obtain ⟨v₀,hv₀,_⟩ := indexFor v member unit
  let J := {u:S // u∈indices}
  letI : Fintype J := Fintype.ofFinset indices (fun _=>Iff.rfl)
  letI : Nonempty J := ⟨⟨v₀,hv₀⟩⟩
  let count := Fintype.card J
  let index : Fin count ≃ J := (Fintype.equivFin J).symm
  let a (j:Fin count) := addr (index j).val
  let d₁ (j:Fin count) := rad (index j).val
  have paid (j:Fin count) := (a j).haar_field (registry:=book) (N:=N) metricPos stressEq
    isHaar compact mass y (index j).val.val (d₁ j) (box (index j).val)
  let field := fun j => (paid j).2.1.some
  obtain ⟨graph,graphInside,proj,inclusion⟩ := exists_normalized_mean_kernel_graph N y atN
  let coordI : (N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr
    exact (congrArg (fun k => (N.row y).ker≃ₗᵢ[ℝ]CriticalEmbedding.E k) nullity).mp e
  let coords := coordI.toContinuousLinearEquiv
  let W := (O∩graph.domain)∩⋂ j:Fin count,Metric.ball y (d₁ j)
  have openW : IsOpen W :=
    (openO.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _=>Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨atO,graph.center_mem⟩,mem_iInter.mpr fun j=>Metric.mem_ball_self (box (index j).val).1⟩
  have into (j:Fin count) : W⊆Metric.ball y (d₁ j) := fun _ hz=>mem_iInter.mp hz.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count,positiveCount:=Fintype.card_pos,sheet:=fun j=>sheetOf (a j),
      arity:=fun j=>arityOf (a j),mark:=fun j=>markOf (a j),
      graph:=graph,coordinates:=coords,window:=W,openWindow:=openW,atCenter:=yc,
      basis:=eb,samplingRadius:=r,radius_pos:=(book.template i true (addr v₀).room).positive,
      original:=fun j =>
        { anchor:=(field j).anchor, frequency:=(field j).frequency,
          angular:=(field j).angular, offset:=(field j).offset,
          offsetSmooth:=(field j).offsetSmooth.mono (into j),
          inside:=fun z hz t => (field j).inside z (into j hz) t,
          realizes:=fun z hz t => (field j).realizes z (into j hz) t },
      inGraph:=fun _ h=>h.1.2,inDomain:=fun _ h=>graphInside h.1.2,mass:=fun j=>(paid j).1,
      integrable:=fun z hz j=>((paid j).2.2.2 z (into j hz)).1,
      regular:=fun j=>(paid j).2.2.1.mono (into j) }
  have find (w:Vg) (null:w∈(N.row y).ker) (unit:unitAt w) :
      ∃ j:Fin count,w∈Metric.ball (index j).val.val (d₁ j) := by
    obtain ⟨u,iu,«near»⟩ := indexFor w null unit
    let j := index.symm ⟨u,iu⟩
    have found : (index j).val=u := congrArg Subtype.val (index.apply_symm_apply ⟨u,iu⟩)
    exact ⟨j,by simpa only [d₁,found] using «near»⟩
  refine ⟨P,fun _ h=>h.1.1,same.mono (fun _ h=>h.1.1),?_,?_⟩
  · apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
    intro w null _ unit
    obtain ⟨j,hj⟩ := find w null unit
    refine ⟨j,?_⟩
    rw [P.menu_column y P.atCenter, MaterialHaarRoom.sheetLaw]
    simpa using! (((paid j).2.2.2 y (into j yc)).2 w hj).2
  · exact ⟨{ address:=a,direction:=fun j=>(index j).val.val,size:=d₁,
             null:=fun j=>(index j).val.property.1,unit:=fun j=>units (index j).val,
             physical:=fun j=>physical (index j).val,box:=fun j=>box (index j).val,
             inside:=into,cover:=find,stress_near:=fun j=>stressNear (index j).val,
             radius:=rfl,coordinates_norm:=fun u=>coordI.symm.norm_map u,
             center_projection:=proj,inclusion_bound:=fun z hz=>inclusion z hz.1.2,
             basis_eq:=rfl,sheet_eq:=fun _=>rfl,
             arity_eq:=fun _=>rfl,mark_eq:=fun _=>HEq.rfl,column_eq:=fun _ _=>rfl }⟩

include hh rawSmooth in
/-- Realize the addressed room at the reached physical normal chart. The
recovered original stress and the selected terminal basis enter the receipt
of every column. The forcing is restricted to one neighborhood of this center. -/
theorem OriginalTerminalTemplates.reached_material_haar_room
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
      (P.menu y P.atCenter).Signed ∧ Nonempty (book.HaarTrace hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x : Set (Old x)) (seeds.basis a) P) := by
  obtain ⟨O,sub,openO,atO⟩ := mem_nhds_iff.mp force
  have singleton : ({x}:Set M)⊆(extChartAt IM (chart i)).source := by
    intro x₁ hx₁
    simpa only [mem_singleton_iff.mp hx₁] using hx
  have selected : ∀ v∈(N.row y).ker,unitAt v → ∃ a₁:book.Address i true,
      a₁.physicalAt book x hx (terminalMark (chart i) terminalWidth x)
        (actualAngularKernel terminalWidth x:Set (Old x)) (seeds.basis a) v ∧
        ∃ d₁:ℝ,a₁.Box book N y v d₁ := by
    intro v null unit
    obtain ⟨old,unitOld,kerOld,nearV,visits⟩ := hits v null unit
    obtain ⟨R,hit,_,_,_⟩ := visits 1 (Or.inl rfl)
    obtain ⟨addr,atOld,atFrame,d₁,box⟩ := book.reached_box_with_frame (side:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
      (hh:=hh) (place:=place) (seed:=seed) (doors:=doors) (spray:=spray)
      (q:=q) (seeds:=seeds) (rawSmooth:=rawSmooth) (terminalWidth:=terminalWidth)
      a charts {x} singleton center y hy solve hs rangeχ marked imm rad geom rot hd hflag hsite smooth
      x actual (mem_singleton x) old N atN v (R.subset hit) nearV «near»
    exact ⟨addr,⟨atFrame,old,unitOld,kerOld,atOld,nearV⟩,d₁,box⟩
  obtain ⟨P,_,same,signed,trace⟩ := book.material_haar_room_of_addresses (N:=N) hx
    (terminalMark (chart i) terminalWidth x) (actualAngularKernel terminalWidth x:Set (Old x))
    (seeds.basis a) charts metricPos stressEq isHaar compact mass atN demand O openO atO
    (fun _ hz=>sub hz) selected
  exact ⟨P,same,signed,trace⟩

theorem OriginalTerminalTemplates.HaarTrace.joint_column
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (trace:book.HaarTrace hx stamp kernel frames P)
    (j:Fin P.count) (z:Model) (stress:N.stress=j₀) (metric:N.metric z=met) :
    let a := trace.address j
    N.primaryColumn z (compactMaterialHaar (bodies i (P.sheet j) (P.arity j))
      (laws i (P.sheet j) (P.arity j))) (P.mark j z) = (a.jointColumn (registry:=book))
      (((a.mark,a.action),(N.row z,fderiv ℝ N.row z)),N.frame z) := by
  exact (trace.column_eq j z).trans ((trace.address j).jointColumn_at (registry:=book) (N:=N) z stress metric).symm

theorem OriginalTerminalTemplates.HaarTrace.coordinate_bound
    {P:MaterialHaarRoom (laws i) (bodies i) N y} (trace:book.HaarTrace hx stamp kernel frames P)
    (z:Model) (hz:z∈P.window) : ∀ u,‖(P.menu z hz).coordinates.symm u‖≤2*‖u‖ :=
  normalized_mean_graph_coordinate_bound N y P.graph P.coordinates trace.coordinates_norm
    (P.inGraph hz) (trace.inclusion_bound z hz)

end TraceHaarRoom
end FundedMeanColumns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
