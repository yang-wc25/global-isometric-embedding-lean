import CriticalEmbedding.Coefficients.NativeGaugedSchurSource
import CriticalEmbedding.Coefficients.NativeMarkedSchurGraphElection
import CriticalEmbedding.Coefficients.NativeRegisteredSchurTuples

/-! # Simultaneous high restricted-Schur directions on a material chart

Local moving projected charts are chosen only at true physical
failures. The material mark retains its actual velocity from the raw
rotations. The parameter-to-kernel calculation and the register
dimension are both taken on the same real material table.
-/

noncomputable section
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open NativeMarkedSchurElection
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem frameAtItsKernel {K V : Type*} [AddCommGroup K] [Module ℝ K]
    [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V} (T : K →ₗ[ℝ] V) (e : K ≃ₗ[ℝ] S)
    (read : ∀ x,T x=(e x : V)) : T.comp e.symm.toLinearMap=S.subtype := by
  apply LinearMap.ext
  intro y
  exact (read (e.symm y)).trans (congrArg (fun z : S => (z : V)) (e.apply_symm_apply y))

private theorem orderedFailureRanks {X K : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] {G r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (T : K →ₗ[ℝ] W) (v : Fin G → X) (bad : orderedSchurFailureTuple W P r T v) :
    (∀ i,finrank ℝ (framedSchurForm W T (v i)).ker=r) ∧
    (∀ i,finrank ℝ (framedSchurForm W T (v i)).flip.ker=r) ∧
    (∀ i,¬Surjective (framedSchurNormal W P T (v i))) := by
  obtain ⟨_,L,R,_,_,_,fails⟩ := bad
  refine ⟨fun i => ?_,fun i => ?_,fails⟩
  · simpa using Module.finrank_eq_card_basis (L i)
  · simpa using Module.finrank_eq_card_basis (R i)

section ChartReindex
open scoped Matrix.Norms.Elementwise

private local instance chartBilinGroup {X : Type*} [AddCommGroup X] [Module ℝ X] :
    AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))
private local instance chartBilinFinite {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))

variable {X E B Z : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
variable (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) {G r : ℕ}
  (u : Fin G → X) (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
  (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))

private abbrev ReindexShape := CubicKernelCoordinates (C.ker →ₗ[ℝ] W)
private abbrev ReindexDirs (X : Type*) [AddCommGroup X] [Module ℝ X] (G : ℕ) := Fin G → CubicKernelCoordinates X
private abbrev ReindexAxes := B × (ReindexShape W C × ReindexDirs X G)

variable (embed : B → W →ₗ[ℝ] LinearMap.BilinForm ℝ X)
  (fiberAxes : B → Fin (finrank ℝ P) → X) (χ : Z → ReindexAxes (B := B) (G := G) W C)

private abbrev ReindexedHit (K : Type*) [AddCommGroup K] [Module ℝ K]
    (rankCost : ℕ) (N out : Set Z) : Prop :=
      ∀ z∈N,∀ (W' : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P' : Submodule ℝ X)
        (T' : K →ₗ[ℝ] W') (v : Fin G → X) (e : K ≃ₗ[ℝ] C.ker) (baseMark : B), (χ z).1 = baseMark →
        orderedSchurFailureTuple W' P' rankCost T' v →
        (χ z).2.2 = (fun i => cubicKernelCoordinatesEquiv X (v i)) →
        W'.subtype.comp (T'.comp e.symm.toLinearMap) =
          (embed baseMark).comp ((cubicKernelCoordinatesEquiv _).symm (χ z).2.1) →
        (∀ h,fiberAxes baseMark h∈P') → (∀ S : W',∀ x y : X,S.val x y=S.val y x) →
        z∈out

private theorem projectedReindexedCharts {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] (U : Set Z) (openU : IsOpen U) (z₀ : Z) (hz₀ : z₀∈U)
    (s₀ : B) (here : χ z₀=(s₀,cubicKernelCoordinatesEquiv _ C.ker.subtype,fun i => cubicKernelCoordinatesEquiv X (u i)))
    (epi : Surjective (fderiv ℝ χ z₀)) (smooth : ContDiffOn ℝ ∞ χ U)
    (he : embed s₀=W.subtype) (ha : ∀ h,fiberAxes s₀ h=(finBasis ℝ P h : X))
    (se : ∀ z∈U,ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (embed s)) (χ z).1)
    (sa : ∀ z∈U,∀ h,ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (fiberAxes s h)) (χ z).1)
    (sym : ∀ Q : W,∀ x y : X,Q.val x y=Q.val y x)
    (indL : LinearIndependent ℝ (schurMarkedLeft W C u L))
    (indR : LinearIndependent ℝ (fun k : Fin G × Fin r => (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (dimW : finrank ℝ W=2*finrank ℝ X-1) (pos : 1≤finrank ℝ X) (radial : ∀ i,u i∉rightAt W C (u i))
    (J : ℕ) (double : ∀ x y : X,LinearIndependent ℝ ![x,y] → finrank ℝ (schurDoubleStressKernel W x y)≤J) :
    ∃ (N : Set Z) (I : Type) (_ : Countable I) (m : I → ℕ) (V : ∀ i,Set (RealChartSpace (m i)))
      (γ : ∀ i,RealChartSpace (m i) → Z), IsOpen N ∧ z₀∈N ∧ N⊆U ∧
      (∀ i,IsOpen (V i) ∧ ContDiffOn ℝ ∞ (γ i) (V i) ∧ m i+G*(finrank ℝ P-(J+G*r+1))≤finrank ℝ Z) ∧
      ReindexedHit W C P embed fiberAxes χ K r N (⋃ i,γ i '' V i) := by
  obtain ⟨N,I,c,d,V,γ,op,live,sub,rows,hit⟩ := original_projected_moving_schur_charts
    W C P u L R embed fiberAxes χ U openU z₀ hz₀ s₀ here epi smooth he ha se sa sym indL indR dimW pos radial J double
  refine ⟨N,I,c,d,V,γ,op,live,sub,rows,?_⟩
  intro z hz W' P' T' v e baseMark markEq bad hcoords hc ha' hs
  subst baseMark
  have hv (i) : v i = (cubicKernelCoordinatesEquiv X).symm ((χ z).2.2 i) := by
    rw [hcoords]
    exact ((cubicKernelCoordinatesEquiv X).symm_apply_apply _).symm
  have a := orderedFailureRanks W' P' _ v (orderedSchurFailureTuple_reindex W' P' T' v e bad)
  exact hit z hz W' P' (T'.comp e.symm.toLinearMap) v hv hc ha' hs a.1 a.2.1 a.2.2

end ChartReindex

private theorem rangeSchurSymmetry {X V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup V] [Module ℝ V] (F : V →ₗ[ℝ] LinearMap.BilinForm ℝ X)
    (symm : ∀ v i j, F v i j = F v j i) :
    ∀ S : F.range, ∀ i j, S.val i j = S.val j i := by
  rintro ⟨_,v,rfl⟩ i j
  exact symm v i j

private theorem smoothSchurProjections (k : ℕ) (K A X : Type*)
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ContDiff ℝ ∞ (fun x : (RealChartSpace k × (K →L[ℝ] K)) × (A × (Fin 64 → X)) =>
      joinRaw k (gaugeDim K) (x.1.1,(gaugeReadout K).symm x.1.2)) ∧
    ContDiff ℝ ∞ (fun x : (RealChartSpace k × (K →L[ℝ] K)) × (A × (Fin 64 → X)) => x.2.2) := by
  exact ⟨(joinRaw k (gaugeDim K)).contDiff.comp
    (contDiff_fst.fst.prodMk ((gaugeReadout K).symm.contDiff.comp contDiff_fst.snd)),
    contDiff_snd.comp contDiff_snd⟩

private theorem augmentedDimension {X K A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {n : ℕ} (k : ℕ) (ha : finrank ℝ A=n+1+n/20) (hx : finrank ℝ X=n) :
    finrank ℝ (((Fin k → ℝ) × (K →L[ℝ] K)) × (A × (Fin 64 → X))) =
      k+gaugeDim K+(n+1+n/20)+64*n := by
  simp only [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,
    Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one, Fintype.card_fin, ha, hx, gaugeDim] <;> omega

private theorem registeredChartSize {n r k g m ell z : ℕ}
    (cost : 64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r)
    (span : ell=n/20 ∨ ell=n/20-1) (dim : z=k+g+(n+1+n/20)+64*n)
    (bill : m+64*(ell-(originalSchurJ n+64*r+1))≤z) :
    m<joinedDim k g+64*originalHighDimension n := by
  rw [joinedDim_eq]
  rw [dim] at bill
  exact original_registered_chart_dimension (raw := k) (gauge := g) (ell := ell)
    (marks := n+1+n/20) cost (le_refl _) (by omega) bill

private theorem failureAtActualMark {Z : Type*} (eligible source : Z → Prop)
    (fails : ∀ z,source z → Prop) {z z' : Z} (h : source z) (h' : source z')
    (eq : z'=z) (ok : eligible z) (bad : fails z h) : eligible z' ∧ fails z' h' := by
  subst z'
  exact ⟨ok,bad⟩

private theorem escapeOfLocalSchurCharts {X K Z A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {k d r : ℕ} (W : Z → Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Z → Submodule ℝ X)
    (eligible : RealChartSpace k → Z → Prop)
    (T : (q : RealChartSpace k) → (z : Z) → eligible q z → K →ₗ[ℝ] W z)
    (S : Set A) (par : A → JoinedRaw k (gaugeDim K)) (dir : A → Fin 64 → X)
    (pSmooth : ContDiff ℝ ∞ par) (dSmooth : ContDiff ℝ ∞ dir)
    (charts : ∀ x₀∈S,∃ (N : Set A) (I : Type) (_ : Countable I) (m : I → ℕ)
      (V : ∀ i,Set (RealChartSpace (m i))) (γ : ∀ i,RealChartSpace (m i) → A),
      IsOpen N ∧ x₀∈N ∧ (∀ i,ContDiffOn ℝ ∞ (γ i) (V i) ∧ m i<joinedDim k (gaugeDim K)+64*d) ∧
      ∀ x∈N,x∈S → x∈⋃ i,γ i '' V i)
    (realize : ∀ q a,a∈invertibleGauges K → ∀ (s : Z) (hs : eligible q s) (u : Fin 64 → X),
      orderedSchurFailureTuple (W s) (P s) r ((T q s hs).comp (gaugeReadout K a).toLinearMap) u →
      ∃ x∈S,par x=joinRaw k (gaugeDim K) (q,a) ∧ dir x=u) :
    ∀ᵐ q : RealChartSpace k,∀ (V : Set (Fin 64 → RealChartSpace d))
      (F : (Fin 64 → RealChartSpace d) → Fin 64 → X) (z : Fin 64 → RealChartSpace d),
      IsOpen V → z∈V → ContDiffAt ℝ ∞ F z → Injective (fderiv ℝ F z) →
        ∃ y∈V,∀ (s : Z) (hs : eligible q s),¬orderedSchurFailureTuple (W s) (P s) r (T q s hs) (F y) := by
  choose N J c m O γ openN live rows hit using fun x : S => charts x.val x.property
  obtain ⟨I,count,cover⟩ := TopologicalSpace.isOpen_iUnion_countable N openN
  letI : Countable I := count.to_subtype
  letI (i : I) : Countable (J i.val) := c i.val
  let Index := (i : I) × J i.val
  let dim := fun j : Index => m j.1.val j.2
  let region := fun j : Index => O j.1.val j.2
  let maps := fun j : Index => γ j.1.val j.2
  refine ae_original_ordered_schur_of_charts (r := r) (d := d) W P eligible T dim region
    (fun j => par ∘ maps j) (fun j => dir ∘ maps j)
    (fun j => (rows j.1.val j.2).2)
    (fun j => (pSmooth.comp_contDiffOn (rows j.1.val j.2).1).differentiableOn (by simp))
    (fun j => (dSmooth.comp_contDiffOn (rows j.1.val j.2).1).differentiableOn (by simp)) ?_
  intro q a gauged s hs u fail
  obtain ⟨x,bad,first,second⟩ := realize q a gauged s hs u fail
  have atUnion : x∈⋃ y : S,N y := mem_iUnion.mpr ⟨⟨x,bad⟩,live ⟨x,bad⟩⟩
  rw [←cover] at atUnion
  obtain ⟨i,hi⟩ := mem_iUnion.mp atUnion
  obtain ⟨ii,hiN⟩ := mem_iUnion.mp hi
  obtain ⟨j,t,ht,eq⟩ := mem_iUnion.mp (hit i x hiN bad)
  exact ⟨⟨⟨i,ii⟩,j⟩,t,ht,(congrArg par eq).trans first,(congrArg dir eq).trans second⟩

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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

section MaterialPatchProofs
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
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
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

private local instance gaugeSubspaceNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Submodule ℝ X) : NormedSpace ℝ U := inferInstance

private local instance gaugeSubspaceFinite {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (U : Submodule ℝ X) : FiniteDimensional ℝ U := inferInstance

private local instance gaugeKernelSpace : NormedSpace ℝ ↥(ModelKer P) :=
  gaugeSubspaceNorm (X := ↥P.domain) (ModelKer P)

private local instance gaugeKernelFinite : FiniteDimensional ℝ ↥(ModelKer P) :=
  gaugeSubspaceFinite (X := ↥P.domain) (ModelKer P)

local notation "Src" => P.schurAugmentedSource 64
local notation "Ker₀" => ModelKer P
local notation "Kdim" => finrank ℝ Raw
local notation "Gdim" => gaugeDim Ker₀

private local instance coverSourceModule : Module ℝ Src :=
  (inferInstance : NormedSpace ℝ Src).toModule

def MaterialKernelPatch.schurEligible (q : Parameter) (s : Point P) : Prop :=
  (q,s.1)∈P.rawSource ∧ s.2=(P.rawRead (q,s.1)).2 ∧
    Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)) ∧ P.registerData b s

private def MaterialKernelPatch.actualGaugedSchurSet (r : ℕ) : Set Src :=
  {x | ∃ hx : x∈P.augmentedDomain 64, P.schurEligible b x.1.1 (P.augmentedMark x) ∧
    orderedSchurFailureTuple (Forms b P (P.augmentedMark x)) (Reg (P.augmentedMark x)) r
      (P.augmentedGaugeFrame b x hx) x.2.2}

private theorem MaterialKernelPatch.applySchurHit {r : ℕ}
    (x₀ : Src) (h₀ : x₀ ∈ P.augmentedDomain 64)
    (imm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (N out : Set Src)
    (axes : ∀ m i, materialSchurAxes P.cubicBeta (P.augmentedMark x₀) m i ∈ Reg m)
    (hit : let s₀ := P.augmentedMark x₀
           let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
           ReindexedHit (Forms b P s₀) (P.cubicCompression b x₀.1.1 s₀ hs imm) (Reg s₀)
             (P.movingSchurEmbedding b s₀ hs) (materialSchurAxes P.cubicBeta s₀)
             (P.augmentedSchurReadout b x₀ h₀ imm) (↥Ker₀) r N out) :
    ∀ x∈N, x∈P.actualGaugedSchurSet b r → x∈out := by
  intro x hx bad
  refine Exists.elim bad ?_
  intro h row
  let m := P.augmentedMark x
  have col := P.augmentedSchurReadout_column (G := 64) b x₀ h₀ imm x h
  exact hit x hx (Forms b P m) (Reg m) (P.augmentedGaugeFrame b x h) x.2.2
    (P.augmentedKernelEquiv b x₀ h₀ imm) m rfl row.2 rfl col (axes m)
    (rangeSchurSymmetry (materialCubicForm (P.cubicOperator b m)) (P.materialForm_symmetric b m))

private theorem MaterialKernelPatch.local_schur_failure_charts {r : ℕ} (hn : 2≤n)
    (cost : 64*n+(n+1+n/20)<64*originalHighDimension n+originalRestrictedFee n r)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (x₀ : Src) (bad : x₀∈P.actualGaugedSchurSet b r) :
    ∃ (N : Set Src) (I : Type) (_ : Countable I) (d : I → ℕ)
      (V : ∀ i,Set (RealChartSpace (d i))) (γ : ∀ i,RealChartSpace (d i) → Src),
      IsOpen N ∧ x₀∈N ∧ (∀ i,ContDiffOn ℝ ∞ (γ i) (V i) ∧ d i<joinedDim Kdim Gdim+64*originalHighDimension n) ∧
      ∀ x∈N,x∈P.actualGaugedSchurSet b r → x∈⋃ i,γ i '' V i := by
  refine Exists.elim bad ?_
  intro h₀ cert
  have ok := cert.1
  let s₀ := P.augmentedMark x₀
  let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
  let W := Forms b P s₀
  let C₀ := P.cubicCompression b x₀.1.1 s₀ hs imm
  let T := P.augmentedGaugeFrame b x₀ h₀
  let e := P.augmentedKernelEquiv b x₀ h₀ imm
  let χ := P.augmentedSchurReadout b x₀ h₀ imm
  let β := materialSchurAxes P.cubicBeta s₀
  let embed := P.movingSchurEmbedding b s₀ hs
  have same : T.comp e.symm.toLinearMap=C₀.ker.subtype :=
    frameAtItsKernel (S := C₀.ker) T e (fun _ => rfl)
  have initial := orderedSchurFailureTuple_reindex W (Reg s₀) T x₀.2.2 e cert.2
  rw [same] at initial
  obtain ⟨_,L,R,hL,hR,radial,_⟩ := initial
  have geo := P.original_direction_geometry b g hn imm geom x₀.1.1 s₀ h₀.1 ok.2.2.1
  have regular := P.augmentedSchurReadout_regular b x₀ h₀ imm
  have axes := P.registered_schur_axes b s₀ hf hflag hsite
  have step (x : Src) (hx : x∈P.augmentedDomain 64) : (P.augmentedMark x).1∈P.support :=
    P.within_support (materialRawDecode (n := n) x.1.1,x.2.1) hx.1
  have «on» (x : Src) (hx : x∈P.augmentedDomain 64) (h) :
      ContDiffAt ℝ ∞ (fun s => cubicKernelCoordinatesEquiv _ (β s h)) (P.augmentedMark x) := by
    have sm := (axes.2.2 h).contDiffAt ((P.open_support.prod isOpen_univ).mem_nhds
      (show P.augmentedMark x∈P.support ×ˢ (univ : Set (Velocities P)) from ⟨step x hx,mem_univ _⟩))
    exact (cubicKernelCoordinatesEquiv Cov).toContinuousLinearEquiv.contDiff.contDiffAt.comp _ sm
  obtain ⟨N,I,c,d,V,γ,openN,live,sub,rows,hit⟩ := projectedReindexedCharts (K := ↥Ker₀)
    W C₀ (Reg s₀) x₀.2.2 L R embed β χ (P.augmentedDomain 64) (P.augmentedDomain_open 64) x₀ h₀ s₀
    (P.augmentedSchurReadout_center b x₀ h₀ imm) (regular.2 x₀ h₀) regular.1
    (P.movingSchurEmbedding_center b s₀ hs) axes.1
    (fun x hx => P.movingSchurEmbedding_smooth b s₀ hs hf hflag hsite (P.augmentedMark x) (step x hx)) «on» geo.2.2.2.1 hL hR
    (geo.2.1.trans (congrArg (fun k => 2*k-1) geo.1.symm)) ((show 1≤n from pos).trans geo.1.ge)
    radial (originalSchurJ n) geo.2.2.2.2.2.1
  have span := P.schurRegister_dimension b s₀ ok.2.2.2 pos
  have dim : finrank ℝ Src=Kdim+Gdim+(n+1+n/20)+64*n :=
    augmentedDimension (K := Ker₀) Kdim (materialChartSpace_finrank (n := n)) geo.1
  refine ⟨N,I,c,d,V,γ,openN,live,?_,?_⟩
  · exact fun i => ⟨(rows i).2.1,registeredChartSize cost span dim (rows i).2.2⟩
  · exact P.applySchurHit b (r := r) x₀ h₀ imm N (⋃ i,γ i '' V i) axes.2.1 hit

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
  let par : Src → JoinedRaw Kdim Gdim := fun x => joinRaw Kdim Gdim (x.1.1,(gaugeReadout Ker₀).symm x.1.2)
  let dir : Src → Fin 64 → Cov := fun x => x.2.2
  have smooth := smoothSchurProjections Kdim Ker₀ ChartSpace Cov
  have pSmooth : ContDiff ℝ ∞ par := smooth.1
  have dSmooth : ContDiff ℝ ∞ dir := smooth.2
  refine escapeOfLocalSchurCharts (k := Kdim) (K := Ker₀) (d := Dim) (r := r)
    (fun s : Point P => Forms b P s) (fun s : Point P => Reg s)
    (P.schurEligible b) (fun q s h => P.registeredOrderedFrame b q s h.1) S par dir pSmooth dSmooth
    (P.local_schur_failure_charts b g hn cost imm geom hf hflag hsite) ?_
  intro q a gauged s hs u fail
  let x : Src := ((q,gaugeReadout Ker₀ a),(s.1,u))
  have actual : P.augmentedMark x=s := Prod.ext rfl hs.2.1.symm
  have hdom : x∈P.augmentedDomain 64 := ⟨hs.1,gauged⟩
  refine ⟨x,⟨hdom,?_⟩,?_,rfl⟩
  · exact failureAtActualMark (P.schurEligible b q) (fun t : Point P => (q,t.1)∈P.rawSource)
      (fun t ht => orderedSchurFailureTuple (Forms b P t) (Reg t) r
        ((P.registeredOrderedFrame b q t ht).comp (gaugeReadout Ker₀ a).toLinearMap) u)
      (z := s) (z' := P.augmentedMark x) hs.1 hdom.1 actual hs fail
  · change joinRaw Kdim Gdim (q,(gaugeReadout Ker₀).symm (gaugeReadout Ker₀ a))=_
    rw [ContinuousLinearEquiv.symm_apply_apply]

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
      let hs := P.within_support (materialRawDecode (n := n) q,s.1) h.1
      let C₀ := P.cubicCompression b q s hs imm
      ∀ j : Fin (finrank ℝ Cov),differentiableImageCover
        (highRegisteredSchurFailure W C₀ (Reg s) (originalMaterialPivot j) 96) Dim := by
  let R := {r : ℕ // r<2*(Nat.sqrt n+1)}
  have all := ae_all_iff.mpr (fun r : R => P.ae_actual_ordered_schur_escape b g ((by decide : 2≤1000000000000).trans tail)
    (cost r.val r.property) imm geom hf hflag hsite)
  filter_upwards [P.ae_registered_high_cover_of_ordered_escape b g tail topology imm geom hf hflag hsite,all]
    with q build avoid
  intro s hs W cover C₀ j
  refine build s hs.1 hs.2.2.1 ?_ j
  intro r _ cap V F z openV hz sm mono
  exact Exists.elim (avoid ⟨r,cap⟩ V F z openV hz sm mono) fun y hy => ⟨y,hy.1,hy.2 s hs⟩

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
      let hs := P.within_support (materialRawDecode (n := n) q,s.1) h.1
      let C₀ := P.cubicCompression b q s hs imm
      ∀ j : Fin (finrank ℝ Cov),differentiableImageCover
        (highRegisteredSchurFailure (Forms b P s) C₀ (Reg s) (originalMaterialPivot j) 96) Dim :=
  let paid := physicalSchurThreshold_spec large
  P.ae_actual_high_schur_cover b g paid.1 paid.2.1 paid.2.2 imm geom hf hflag hsite

end MaterialPatchProofs

#print axioms MaterialKernelPatch.schurEligible
#print axioms physicalSchurThreshold
#print axioms physicalSchurThreshold_spec
#print axioms MaterialKernelPatch.ae_physical_high_schur_cover

#print axioms MaterialKernelPatch.ae_actual_ordered_schur_escape
#print axioms MaterialKernelPatch.ae_actual_high_schur_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
