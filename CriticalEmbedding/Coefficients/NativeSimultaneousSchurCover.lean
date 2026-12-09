import CriticalEmbedding.Coefficients.NativeGaugedSchurSource
import CriticalEmbedding.Coefficients.NativeMarkedSchurGraphElection

/-! # Simultaneous high restricted-Schur directions on a material chart

Local moving projected charts are chosen only at true physical
failures. The material mark retains its actual velocity from the raw
rotations. The parameter-to-kernel calculation and the register
dimension are both taken on the same real material table.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open NativeMarkedSchurElection
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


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
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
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
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section Patch
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "Src" => P.schurAugmentedSource 64
local notation "Ker₀" => ModelKer P
local notation "Kdim" => finrank ℝ Raw
local notation "Gdim" => gaugeDim Ker₀

def MaterialKernelPatch.schurEligible (q : Parameter) (s : Point P) : Prop :=
  (q,s.1)∈P.rawSource ∧ s.2=(P.rawRead (q,s.1)).2 ∧
    Surjective (MC radius B (materialRawDecode q) (Kmark s)) ∧ P.registerData b s

private def MaterialKernelPatch.actualGaugedSchurSet (r : ℕ) : Set Src :=
  {x | ∃ hx : x∈P.augmentedDomain 64, P.schurEligible b x.1.1 (P.augmentedMark x) ∧
    orderedSchurFailureTuple (Forms b P (P.augmentedMark x)) (Reg (P.augmentedMark x)) r
      (P.augmentedGaugeFrame b x hx) x.2.2}

private theorem MaterialKernelPatch.local_schur_failure_charts {r : ℕ} (hn : 2≤n)
    (cost : 64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (x₀ : Src) (bad : x₀∈P.actualGaugedSchurSet b r) :
    ∃ (N : Set Src) (I : Type) (_ : Countable I) (d : I → ℕ)
      (V : ∀ i,Set (RealChartSpace (d i))) (γ : ∀ i,RealChartSpace (d i) → Src),
      IsOpen N ∧ x₀∈N ∧ (∀ i,ContDiffOn ℝ ∞ (γ i) (V i) ∧ d i<joinedDim Kdim Gdim+64*originalHighDimension n) ∧
      ∀ x∈N,x∈P.actualGaugedSchurSet b r → x∈⋃ i,γ i '' V i := by
  obtain ⟨h₀,ok,bad₀⟩ := bad
  let s₀ := P.augmentedMark x₀
  let hs := P.within_support (materialRawDecode x₀.1.1,x₀.2.1) h₀.1
  let W := Forms b P s₀
  let C₀ := P.cubicCompression b x₀.1.1 s₀ hs imm
  let T := P.augmentedGaugeFrame b x₀ h₀
  let e := P.augmentedKernelEquiv b x₀ h₀ imm
  let χ := P.augmentedSchurReadout b x₀ h₀ imm
  let β := materialSchurAxes P.cubicBeta s₀
  let embed := P.movingSchurEmbedding b s₀ hs
  have same : T.comp e.symm.toLinearMap=C₀.ker.subtype := by
    ext1 y
    obtain ⟨a,rfl⟩ := e.surjective y
    change T (e.symm (e a))=(e a : W)
    rw [e.symm_apply_apply]
    rfl
  have initial := orderedSchurFailureTuple_reindex W (Reg s₀) T x₀.2.2 e bad₀
  rw [same] at initial
  obtain ⟨_,L,R,hL,hR,radial,_⟩ := initial
  obtain ⟨dx,dW,_,sym,_,two,_⟩ := P.original_direction_geometry b g hn imm geom x₀.1.1 s₀ h₀.1 ok.2.2.1
  obtain ⟨regular,onto⟩ := P.augmentedSchurReadout_regular b x₀ h₀ imm
  obtain ⟨axes,inside,axesSm⟩ := P.registered_schur_axes b s₀ hf hflag hsite
  have step (x : Src) (hx : x∈P.augmentedDomain 64) : (P.augmentedMark x).1∈P.support :=
    P.within_support (materialRawDecode x.1.1,x.2.1) hx.1
  have on (x : Src) (hx : x∈P.augmentedDomain 64) (h) :
      ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (β s h)) (P.augmentedMark x) := by
    have sm := (axesSm h).contDiffAt ((P.open_support.prod isOpen_univ).mem_nhds
      (show P.augmentedMark x∈P.support ×ˢ (univ : Set (Velocities P)) from ⟨step x hx,mem_univ _⟩))
    exact (cubicKernelCoordinatesEquiv Cov).toContinuousLinearEquiv.contDiff.contDiffAt.comp _ sm
  obtain ⟨N,I,c,d,V,γ,openN,live,sub,rows,hit⟩ := original_projected_moving_schur_charts
    W C₀ (Reg s₀) x₀.2.2 L R embed β χ (P.augmentedDomain 64) (P.augmentedDomain_open 64) x₀ h₀ s₀
    (P.augmentedSchurReadout_center b x₀ h₀ imm) (onto x₀ h₀) regular
    (P.movingSchurEmbedding_center b s₀ hs) axes
    (fun x hx => P.movingSchurEmbedding_smooth b s₀ hs hf hflag hsite _ (step x hx)) on sym hL hR
    (by rwa [dx]) (by omega) radial (originalSchurJ n) two
  have span := P.schurRegister_dimension b s₀ ok.2.2.2 (by omega)
  have dirDim : finrank ℝ (Fin 64 → Cov) = 64*n := by
    simp [Module.finrank_pi_fintype, dx]
  have dim : finrank ℝ Src=Kdim+Gdim+(n+1+n/20)+64*n := by
    calc
      finrank ℝ Src = (finrank ℝ Parameter + Gdim) +
          (finrank ℝ ChartSpace + finrank ℝ (Fin 64 → Cov)) := by
        simp only [MaterialKernelPatch.schurAugmentedSource, Module.finrank_prod, gaugeDim]
      _ = _ := by
        simp only [Module.finrank_fin_fun, materialChartSpace_finrank, dirDim, Nat.add_assoc]
  refine ⟨N,I,c,d,V,γ,openN,live,?_,?_⟩
  · intro i
    obtain ⟨_,sm,bill⟩ := rows i
    rw [dim] at bill
    refine ⟨sm,?_⟩
    rw [joinedDim_eq]
    exact original_registered_chart_dimension cost (le_refl _) (by omega) bill
  · rintro x hx ⟨h,_,fails⟩
    let m := P.augmentedMark x
    let W' := Forms b P m
    let shape := P.augmentedGaugeFrame b x h
    let F := shape.comp e.symm.toLinearMap
    obtain ⟨_,L',R',_,_,_,allBad⟩ :=
      orderedSchurFailureTuple_reindex W' (Reg m) shape x.2.2 e fails
    apply hit x hx W' (Reg m) F x.2.2
    · intro i
      change x.2.2 i=(cubicKernelCoordinatesEquiv Cov).symm (cubicKernelCoordinatesEquiv Cov (x.2.2 i))
      exact ((cubicKernelCoordinatesEquiv Cov).symm_apply_apply _).symm
    · exact P.augmentedSchurReadout_column b x₀ h₀ imm x h
    · exact inside m
    · rintro ⟨_,a,rfl⟩ i j
      exact P.materialForm_symmetric b m a i j
    · intro i
      simpa using Module.finrank_eq_card_basis (L' i)
    · intro i
      simpa using Module.finrank_eq_card_basis (R' i)
    · exact allBad

/-- Almost every raw rotation escapes all eligible material marks in
one point of any later nominated immersed direction-tuple family. -/
theorem MaterialKernelPatch.ae_actual_ordered_schur_escape {r : ℕ} (hn : 2≤n)
    (cost : 64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (V : Set (Fin 64 → RealChartSpace Dim))
      (F : (Fin 64 → RealChartSpace Dim) → Fin 64 → Cov) (z : Fin 64 → RealChartSpace Dim),
      IsOpen V → z∈V → ContDiffAt ℝ ∞ F z → Injective (fderiv ℝ F z) →
        ∃ y∈V,∀ (s : Point P) (h : P.schurEligible b q s),¬orderedSchurFailureTuple
          (Forms b P s) (Reg s) r (P.registeredOrderedFrame b q s h.1) (F y) := by
  let S := P.actualGaugedSchurSet b r
  choose N A c d O γ openN live rows hit using fun x : S => P.local_schur_failure_charts b g hn cost
    imm geom hf hflag hsite x.val x.property
  let coordinates := (finBasis ℝ Src).equivFun.toContinuousLinearEquiv
  letI : SecondCountableTopology Src := coordinates.toHomeomorph.secondCountableTopology
  obtain ⟨I,count,cover⟩ := TopologicalSpace.isOpen_iUnion_countable N openN
  letI : Countable I := count.to_subtype
  letI (i : I) : Countable (A i.val) := c i.val
  let List := (i : I) × A i.val
  let dim := fun j : List => d j.1.val j.2
  let region := fun j : List => O j.1.val j.2
  let maps := fun j : List => γ j.1.val j.2
  let par : Src → JoinedRaw Kdim Gdim := fun x => joinRaw Kdim Gdim (x.1.1,(gaugeReadout Ker₀).symm x.1.2)
  let dir : Src → Fin 64 → Cov := fun x => x.2.2
  have pSmooth : ContDiff ℝ ∞ par := (joinRaw Kdim Gdim).contDiff.comp
    (contDiff_fst.fst.prodMk ((gaugeReadout Ker₀).symm.contDiff.comp contDiff_fst.snd))
  have dSmooth : ContDiff ℝ ∞ dir := contDiff_snd.comp contDiff_snd
  apply ae_original_ordered_schur_of_charts (fun s : Point P => Forms b P s) (fun s : Point P => Reg s)
    (P.schurEligible b) (fun q s h => P.registeredOrderedFrame b q s h.1) dim region
    (fun j => par ∘ maps j) (fun j => dir ∘ maps j)
    (fun j => (rows j.1.val j.2).2)
    (fun j => (pSmooth.comp_contDiffOn (rows j.1.val j.2).1).differentiableOn (by simp))
    (fun j => (dSmooth.comp_contDiffOn (rows j.1.val j.2).1).differentiableOn (by simp))
  intro q a gauged s hs u fail
  let x : Src := ((q,gaugeReadout Ker₀ a),(s.1,u))
  have actual : P.augmentedMark x=s := Prod.ext rfl hs.2.1.symm
  have hdom : x∈P.augmentedDomain 64 := ⟨hs.1,gauged⟩
  have bad : x∈S := by
    refine ⟨hdom,actual.symm ▸ hs,?_⟩
    change orderedSchurFailureTuple (Forms b P (P.augmentedMark x)) (Reg (P.augmentedMark x)) r
      ((P.registeredOrderedFrame b x.1.1 (P.augmentedMark x) hdom.1).comp x.1.2.toLinearMap) x.2.2
    cases s with
    | mk mark velocity =>
      dsimp only at actual
      have eq : (P.rawRead (q,mark)).2=velocity := congrArg Prod.snd actual
      subst velocity
      exact fail
  have atUnion : x∈⋃ y : S,N y := mem_iUnion.mpr ⟨⟨x,bad⟩,live ⟨x,bad⟩⟩
  rw [←cover] at atUnion
  obtain ⟨i,hi⟩ := mem_iUnion.mp atUnion
  obtain ⟨ii,hiN⟩ := mem_iUnion.mp hi
  obtain ⟨j,t,ht,eq⟩ := mem_iUnion.mp (hit i x hiN bad)
  refine ⟨⟨⟨i,ii⟩,j⟩,t,ht,?_,?_⟩
  · change par (γ i j t)=joinRaw Kdim Gdim (q,a)
    rw [eq]
    change joinRaw Kdim Gdim (q,(gaugeReadout Ker₀).symm (gaugeReadout Ker₀ a))=_
    rw [ContinuousLinearEquiv.symm_apply_apply]
  · exact congrArg dir eq

/-- All finite coranks are elected on the same raw fiber. The absolute
threshold is taken before the manifold, metric and native spray. -/
theorem MaterialKernelPatch.ae_actual_high_schur_cover
    (tail : 1000000000000≤n) (topology : signedHighNodeThreshold96≤n)
    (cost : ∀ r,r<2*(Nat.sqrt n+1) →
      64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (s : Point P) (h : P.schurEligible b q s),
      let W := Forms b P s
      let hs := P.within_support (materialRawDecode q,s.1) h.1
      let C₀ := P.cubicCompression b q s hs imm
      ∀ j : Fin (finrank ℝ Cov),differentiableImageCover
        (highRegisteredSchurFailure W C₀ (Reg s) (originalMaterialPivot j) 96) Dim := by
  let R := {r : ℕ // r<2*(Nat.sqrt n+1)}
  have all := ae_all_iff.mpr (fun r : R => P.ae_actual_ordered_schur_escape b g (by omega)
    (cost r.val r.property) imm geom hf hflag hsite)
  filter_upwards [P.ae_registered_high_cover_of_ordered_escape b g tail topology imm geom hf hflag hsite,all]
    with q build avoid
  intro s hs W cover C₀ j
  apply build s hs.1 hs.2.2.1 _ j
  intro r _ cap V F z openV hz sm mono
  obtain ⟨y,hy,miss⟩ := avoid ⟨r,cap⟩ V F z openV hz sm mono
  exact ⟨y,hy,miss s hs⟩

/-- A single absolute dimension bound, including the signed test plane
and the projected moving-register price. -/
def physicalSchurThreshold : ℕ :=
  (absolute_original_registered_schur_fee (max 1000000000000 signedHighNodeThreshold96)).choose

theorem physicalSchurThreshold_spec {n : ℕ} (h : physicalSchurThreshold≤n) :
    1000000000000≤n ∧ signedHighNodeThreshold96≤n ∧ ∀ r,r<2*(Nat.sqrt n+1) →
      64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r := by
  obtain ⟨bound,works⟩ := (absolute_original_registered_schur_fee
    (max 1000000000000 signedHighNodeThreshold96)).choose_spec
  have low := bound.trans h
  exact ⟨(le_max_left _ _).trans low,(le_max_right _ _).trans low,works n h⟩

theorem MaterialKernelPatch.ae_physical_high_schur_cover (large : physicalSchurThreshold≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∀ᵐ q : Parameter,∀ (s : Point P) (h : P.schurEligible b q s),
      let hs := P.within_support (materialRawDecode q,s.1) h.1
      let C₀ := P.cubicCompression b q s hs imm
      ∀ j : Fin (finrank ℝ Cov),differentiableImageCover
        (highRegisteredSchurFailure (Forms b P s) C₀ (Reg s) (originalMaterialPivot j) 96) Dim :=
  let paid := physicalSchurThreshold_spec large
  P.ae_actual_high_schur_cover b g paid.1 paid.2.1 paid.2.2 imm geom hf hflag hsite

end Patch

#print axioms physicalSchurThreshold_spec
#print axioms MaterialKernelPatch.ae_physical_high_schur_cover

#print axioms MaterialKernelPatch.ae_actual_ordered_schur_escape
#print axioms MaterialKernelPatch.ae_actual_high_schur_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
