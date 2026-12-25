import CriticalEmbedding.Coefficients.NativeMeasuredNormalCover
import CriticalEmbedding.Coefficients.NativeMeasuredHaarField

/-! Modular slice `NativeMeasuredHaarRoomPayments` extracted from `NativeMeasuredTraceHaarRoom.lean`. -/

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

variable («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {«D» raw z m ρ sf θ d ds ε δ C code g weight weak fields B spray q}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)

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
local notation "pencilShellAt" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "pencilShell" => pencilShellAt i

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))

/-- Fix the positive half of the two signed menus already paid at this
material point. Reindex its actual finite set, restrict its original
Haar laws, and put all columns in one graph of the reached full row. -/
theorem FullNormalMeanPaymentAt.material_haar_room_at_radius
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (d₀ : ℝ) (hd₀ : 0<d₀) (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand d₀) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.samplingRadius=r ∧ P.window⊆Metric.ball y d₀ ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  classical
  let S := {v : Vg | v∈(N.row y).ker ∧ nominalChartEnergy basis₀ (chart i) j₀ g (point y,v)=1}
  obtain ⟨inside,same,_,signs⟩ := paid
  obtain ⟨indices,size,boxes,covered⟩ := signs true
  have center : y∈Metric.closedBall y d₀ := Metric.mem_closedBall_self hd₀.le
  have atN := inside center
  obtain ⟨nullity,v,member,unit⟩ := actual_full_row_unit_stress basis₀ «D» j₀ g x hx names (N.row y) (N.onto y atN)
  have readUnit (w : Vg) : nominalChartEnergy basis₀ (chart i) j₀ g (point y,w)=
      stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm w) ((originalChartTensorEquiv j₀ hx).symm w) := by
    rw [atPoint,nominalChartEnergy_original basis₀ (chart i) j₀ g x hx]
  obtain ⟨v₀,inSet,_,_⟩ := covered y center v member ((readUnit v).trans unit)
  let J := {u : S // u∈indices}
  letI : Fintype J := Fintype.ofFinset indices (fun _ => Iff.rfl)
  letI : Nonempty J := ⟨⟨v₀,inSet⟩⟩
  let count := Fintype.card J
  let index : Fin count ≃ J := (Fintype.equivFin J).symm
  have positiveCount : 0<count := Fintype.card_pos
  let rad := fun j : Fin count => size (index j).val
  have each (j : Fin count) :
      0<rad j ∧ ∃ l : pencilShell,∃ k : ℕ,∃ mark : Model→bodies i l k→MeanAngularMark n,
        let ν := compactMaterialHaar (bodies i l k) (laws i l k)
        0<ν univ ∧ Nonempty (MaterialHaarField N eb k (bodies i l k) (Metric.ball y (rad j)) r mark) ∧ ContDiffOn ℝ ∞ (fun z => N.primaryColumn z ν (mark z)) (Metric.ball y (rad j)) ∧
        ∀ z∈Metric.ball y (rad j),
          Integrable (fun t => N.primaryIntegrand z (mark z t)) ν ∧
          ∀ w∈Metric.ball (index j).val.val (rad j),
            (∀ t,0<(1:ℝ)*N.primaryIntegrand z (mark z t) w) ∧ 0<(1:ℝ)*N.primaryColumn z ν (mark z) w := by
    exact ActualNormalBox.haar_column_with_field (names:=names) (atlas:=atlas) (g:=g) (fields:=fields)
      (spray:=spray) j₀ basis₀ met eb chart i (laws i) (bodies i) N metricPos stressEq isHaar
      compact mass r 1 y (index j).val.val (rad j) (boxes (index j).val (index j).property)
  have hp (j : Fin count) := (each j).1
  choose sheet arity mark col using fun j => (each j).2
  let field := fun j => (col j).2.1.some
  have posR : 0<r := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,posR,_⟩ := boxes v₀ inSet
    exact posR
  obtain ⟨graph,graphInside⟩ := PrimaryGaussianTransport.exists_native_kernel_graph N y atN
  let coords : (N.row y).ker≃L[ℝ]CriticalEmbedding.E n := by
    let e := (stdOrthonormalBasis ℝ (N.row y).ker).repr.toContinuousLinearEquiv
    exact (congrArg (fun k => (N.row y).ker≃L[ℝ]CriticalEmbedding.E k) nullity).mp e
  let W := (Metric.ball y d₀ ∩ graph.domain) ∩ ⋂ j : Fin count,Metric.ball y (rad j)
  have openW : IsOpen W :=
    (Metric.isOpen_ball.inter graph.isOpen_domain).inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
  have yc : y∈W := ⟨⟨Metric.mem_ball_self hd₀,graph.center_mem⟩,mem_iInter.mpr fun j => Metric.mem_ball_self (hp j)⟩
  have into (j : Fin count) : W⊆Metric.ball y (rad j) := fun _ hz => mem_iInter.mp hz.2 j
  let P : MaterialHaarRoom (laws i) (bodies i) N y :=
    { count:=count, positiveCount:=positiveCount, sheet:=sheet, arity:=arity, mark:=mark,
      graph:=graph, coordinates:=coords, window:=W, openWindow:=openW, atCenter:=yc,
      basis:=eb, samplingRadius:=r, radius_pos:=posR,
      original:=fun j =>
        { anchor:=(field j).anchor, frequency:=(field j).frequency,
          angular:=(field j).angular, offset:=(field j).offset,
          offsetSmooth:=(field j).offsetSmooth.mono (into j),
          inside:=fun z hz t => (field j).inside z (into j hz) t,
          realizes:=fun z hz t => (field j).realizes z (into j hz) t },
      inGraph:=fun _ h => h.1.2, inDomain:=fun _ h => graphInside h.1.2, mass:=fun j => (col j).1,
      integrable:=fun z hz j => ((col j).2.2.2 z (into j hz)).1, regular:=fun j => (col j).2.2.1.mono (into j) }
  refine ⟨P,rfl,fun _ hz => hz.1.1,fun z hz => same (Metric.ball_subset_closedBall hz.1.1),?_⟩
  apply physical_menu_signed_of_unit_stresses (P.menu y P.atCenter) j₀ g x hx
  intro w ker _ uw
  obtain ⟨u,iu,yu,wu⟩ := covered y center w ker ((readUnit w).trans uw)
  let j := index.symm ⟨u,iu⟩
  have found : (index j).val=u := congrArg Subtype.val (index.apply_symm_apply ⟨u,iu⟩)
  have «near» : w∈Metric.ball (index j).val.val (rad j) := by simpa only [rad,found] using wu
  have sign := (((col j).2.2.2 y (into j yc)).2 w «near»).2
  refine ⟨j,?_⟩
  rw [P.menu_column y P.atCenter, MaterialHaarRoom.sheetLaw]
  simpa only [one_mul] using! sign

theorem FullNormalMeanPaymentAt.material_haar_room
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (d₀ : ℝ) (hd₀ : 0<d₀) (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanPaymentAt (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand d₀) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.window⊆Metric.ball y d₀ ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨P,_,sub,same,signed⟩ := FullNormalMeanPaymentAt.material_haar_room_at_radius
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand d₀ hd₀ x hx atPoint paid
  exact ⟨P,sub,same,signed⟩

/-- The unreduced local payment chooses its radius here; the point, kernel,
charged cells and Haar supports coincide with those in the one-radius case. -/
theorem FullNormalMeanLocalPayment.material_haar_room_at_radius
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (x : M) (hx : x∈(extChartAt IM (chart i)).source) (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      P.samplingRadius=r ∧ EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨d₀,pos,localPay⟩ := paid
  obtain ⟨P,rad,_,same,sign⟩ := FullNormalMeanPaymentAt.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand d₀ pos x hx atPoint localPay
  exact ⟨P,rad,same,sign⟩

theorem FullNormalMeanLocalPayment.material_haar_room
    (metricPos : ∀ v : Vg,v≠0 → 0<met v v) (stressEq : N.stress=j₀)
    (isHaar : ∀ l k,(laws i l k).IsAddHaarMeasure)
    (compact : ∀ l k,IsCompact (bodies i l k)) (mass : ∀ l k,0<laws i l k (bodies i l k))
    (r : ℝ) (y : Model) (point : Model→Model) (demand : Model→StrongDual ℝ Vg)
    (x : M) (hx : x∈(extChartAt IM (chart i)).source) (atPoint : point y=extChartAt IM (chart i) x)
    (paid : FullNormalMeanLocalPayment (names:=names) (atlas:=atlas) (g:=g)
      (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i N y point demand) :
    ∃ P : MaterialHaarRoom (laws i) (bodies i) N y,
      EqOn N.forcing demand P.window ∧ (P.menu y P.atCenter).Signed := by
  obtain ⟨P,_,same,signed⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius
    (names:=names) (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart i
    N laws bodies metricPos stressEq isHaar compact mass r y point demand x hx atPoint paid
  exact ⟨P,same,signed⟩

end FundedMeanColumns

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
