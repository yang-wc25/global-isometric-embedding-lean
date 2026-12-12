import CriticalEmbedding.Coefficients.NativeMovingKernelAtlas
import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames

/-! # Material primitive columns on the moving compression charts

On the same chart as the held kernel, the parameter-independent cotangent
coordinate change preserves all the actual integer directions and masked
squares. Every sufficiently large erased list spans the true held dual. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

private theorem materialSpanOfFloor {X Y W ι κ : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup W] [Module ℝ W]
    (T : X →ₗ[ℝ] Y) (e : W ≃ₗ[ℝ] T.ker) (labels : ι ≃ κ) (rows : κ → X →ₗ[ℝ] ℝ)
    (energy : X → ℝ) (positive : ∀ x, x ≠ 0 → 0 < energy x)
    {p : ℕ} (L : Finset ι) (count : p ≤ L.card)
    (floor : ∀ S : Finset κ, S.card = p → ∀ x, T x = 0 → energy x ≤ ∑ j ∈ S, (rows j x)^2) :
    let row := fun i => (rows (labels i)).comp (T.ker.subtype.comp e.toLinearMap)
    Submodule.span ℝ (row '' (L : Set ι)) = ⊤ := by
  intro row
  obtain ⟨S,hSL,hS⟩ := Finset.exists_subset_card_eq count
  let old := S.map labels.toEmbedding
  have many : old.card = p := (Finset.card_map _).trans hS
  have detect (u : W) (hu : ∀ i : ↥S, row i u = 0) : u = 0 := by
    by_contra hn
    have nz : (e u).val ≠ 0 := fun h => hn (e.injective ((Subtype.ext h).trans e.map_zero.symm))
    have zeros (j : κ) (hj : j ∈ old) : rows j (e u).val = 0 := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact hu ⟨i,hi⟩
    have lower := floor old many (e u).val (e u).property
    have sum : (∑ j ∈ old, (rows j (e u).val)^2) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [zeros i hi]; norm_num
    exact (positive _ nz).not_ge (lower.trans_eq sum)
  apply top_unique
  intro h _
  obtain ⟨coef,hcoef⟩ := Stress.exists_tensor_sum_of_detects (fun i : ↥S => row i) detect h
  have sum : (∑ i : ↥S, coef i • row i) = h := by
    apply LinearMap.ext
    intro u
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm] using hcoef u
  rw [← sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i.val,hSL i.property,rfl⟩)

private theorem primitiveRangeInFrame {X Y W V : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    (T : X →ₗ[ℝ] Y) (e : W ≃ₗ[ℝ] T.ker) (co : X ≃ₗ[ℝ] V)
    (p : W →ₗ[ℝ] V) (original : ∀ w, p w = co (e w).val) :
    Injective p ∧ p.range = (T.comp co.symm.toLinearMap).ker := by
  constructor
  · intro u v eq
    rw [original u,original v] at eq
    exact e.injective (Subtype.ext (co.injective eq))
  · ext t
    constructor
    · rintro ⟨w,rfl⟩
      change T (co.symm (p w)) = 0
      rw [original,co.symm_apply_apply]
      exact (e w).property
    · intro ht
      let Q : T.ker := ⟨co.symm t,ht⟩
      refine ⟨e.symm Q,?_⟩
      rw [original,e.apply_symm_apply]
      exact co.apply_symm_apply t

private theorem measuredSpanOfSquares {W ι κ : Type*}
    [AddCommGroup W] [Module ℝ W] [Fintype κ]
    (mask : ι → ℝ) (rows : ι → κ → ℝ) (p : W →ₗ[ℝ] (κ → ℝ))
    {native : ι → W →ₗ[ℝ] ℝ} {L : Set ι}
    (top : Submodule.span ℝ (native '' L) = ⊤)
    (square : ∀ w i, native i w = mask i * dotProduct (rows i) (p w)) :
    let measured := fun i => mask i • ((∑ j, rows i j •
      (LinearMap.proj j : (κ → ℝ) →ₗ[ℝ] ℝ)).comp p)
    Submodule.span ℝ (measured '' L) = ⊤ := by
  intro measured
  have eq : measured = native := by
    funext i
    apply LinearMap.ext
    intro w
    rw [square]
    simp only [measured,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sum_apply,
      LinearMap.proj_apply,smul_eq_mul,dotProduct]
  exact eq.symm ▸ top

private theorem commonSpanInFrame {X Y F ι κ : Type*} [Fintype ι]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup F] [Module ℝ F]
    {p : ℕ} (labels : ι ≃ κ) (basic : Fin p → X) (term : κ → X) (beta : ι → Y)
    (source : X ≃ₗ[ℝ] F) (target : Y ≃ₗ[ℝ] F)
    (same : ∀ i, target (beta i) = source (term (labels i)))
    (native : ∀ S : Finset κ, S.card = p →
      Submodule.span ℝ (term '' (S : Set κ)) = Submodule.span ℝ (range basic))
    (pos : 0 < p) (total : p ≤ Fintype.card ι) :
    ∃ V : Submodule ℝ Y,
      Module.finrank ℝ V = Module.finrank ℝ (Submodule.span ℝ (range basic)) ∧
      Module.finrank ℝ V ≤ p ∧ (∀ i, beta i ∈ V) ∧
      ∀ L : Finset ι, L.card = p → Submodule.span ℝ (beta '' (L : Set ι)) = V := by
  let coords := source.trans target.symm
  let V := (Submodule.span ℝ (range basic)).map coords.toLinearMap
  have swapped (i : ι) : coords (term (labels i)) = beta i :=
    (congrArg target.symm (same i).symm).trans (target.symm_apply_apply _)
  have span (L : Finset ι) (hL : L.card = p) : Submodule.span ℝ (beta '' (L : Set ι)) = V := by
    let S := L.map labels.toEmbedding
    have card : S.card = p := (Finset.card_map _).trans hL
    change _ = (Submodule.span ℝ (range basic)).map coords.toLinearMap
    rw [← native S card,Submodule.map_span]
    apply congrArg (Submodule.span ℝ)
    ext u
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨term (labels i),⟨labels i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩,swapped i⟩
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact ⟨i,hi,(swapped i).symm⟩
  have dim : Module.finrank ℝ V = Module.finrank ℝ (Submodule.span ℝ (range basic)) :=
    coords.finrank_map_eq _
  refine ⟨V,dim,?_,?_,span⟩
  · rw [dim]
    exact (finrank_range_le_card (R := ℝ) basic).trans_eq (Fintype.card_fin p)
  · intro i
    have count : ({i} : Finset ι).card ≤ p := by simpa using pos
    have bound : p ≤ (Finset.univ : Finset ι).card := by simpa using total
    obtain ⟨L,includes,_,hL⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ ({i} : Finset ι)) count bound
    rw [← span L hL]
    exact Submodule.subset_span ⟨i,includes (Finset.mem_singleton_self i),rfl⟩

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'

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

def modelCotangentBasis (b : Module.Basis (Fin n) ℝ Model) : Module.Basis (Fin n) ℝ Cov :=
  Module.Basis.ofEquivFun (cotangentFrameCoordinates (ContinuousLinearEquiv.refl ℝ Model) b)

theorem modelCotangentBasis_apply (u : Cov) (i : Fin n) : (modelCotangentBasis b).equivFun u i=u (b i) := by
  rw [modelCotangentBasis,Module.Basis.equivFun_ofEquivFun] <;> rfl

/-- A fixed chart reads the actual scalar differentials of the elected
integer characters, including any loss of rank in their common register. -/
def materialCovectorInChart (c : M) (i : Label) (x : M) : Cov :=
  fderiv ℝ (installedOptionalScalar «D» raw z (ℓ i) ∘ (extChartAt IM c).symm) (extChartAt IM c x)

theorem materialCovectorInChart_coordinates (c : M) (x : M) (hx : x∈(extChartAt IM c).source)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (i : Label) :
    (modelCotangentBasis b).equivFun (materialCovectorInChart «D» raw z c i x) =
    (materialCoframe b hx).equivFun (terminalCovector (I := IM) «D» raw z x (ℓ i)) := by
  funext l
  rw [modelCotangentBasis_apply]
  change _=(materialCoframe b hx).repr _ l
  rw [materialCoframe_repr]
  exact (materialChartBasis_first b hx _ (installedOptionalScalar_smooth «D» raw z hf (ℓ i)) l).symm

/-- Changing only the model of the cotangent space recovers the same actual
physical terminal row as a covector, not just its diagonal reading. -/
theorem materialCovectorInChart_pullback (c : M) (x : M) (hx : x∈(extChartAt IM c).source)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (i : Label) :
    (materialCovectorInChart «D» raw z c i x).comp (chart_tangent_equiv hx).choose.toContinuousLinearMap =
      terminalCovector (I := IM) «D» raw z x (ℓ i) := by
  rw [terminalCovector,mvfderiv_eq_chart_first hx
    ((installedOptionalScalar_smooth «D» raw z hf (ℓ i)).mdifferentiableAt (by simp)),←(chart_tangent_equiv hx).choose_spec] <;> rfl

def modelMaterialMask (μ : ChartSpace → UnitMark) (i : Label) (y : ChartSpace) : ℝ :=
  installedOptionalMask «D» sf ds (ℓ i) (μ y).1.1

theorem moving_covectors_masks_smooth (c : M) (μ : ChartSpace → UnitMark) (U : Set ChartSpace)
    (hμ : ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ μ U)
    (source : ∀ x∈U,(μ x).1.1∈(extChartAt IM c).source)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (i : Label) :
    ContDiffOn ℝ ∞ (fun x => materialCovectorInChart «D» raw z c i (μ x).1.1) U ∧
      ContDiffOn ℝ ∞ (modelMaterialMask «D» sf ds μ i) U := by
  have base : ContMDiffOn 𝓘(ℝ,ChartSpace) IM ∞ (fun x => (μ x).1.1) U :=
    contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hμ)
  let e := extChartAt IM c
  have first : ContDiffOn ℝ ∞ (installedOptionalScalar «D» raw z (ℓ i) ∘ e.symm) e.target :=
    ((installedOptionalScalar_smooth «D» raw z hf (ℓ i)).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have chartSource : U ⊆ (fun x => (μ x).1.1) ⁻¹' (chartAt Model c).source := by
    intro x hx
    change (μ x).1.1 ∈ (chartAt Model c).source
    simpa only [extChartAt_source] using source x hx
  have coords : ContDiffOn ℝ ∞ (fun x => e (μ x).1.1) U :=
    ((contMDiffOn_extChartAt (I := IM) (x := c)).comp base chartSource).contDiffOn
  exact ⟨(first.fderiv_of_isOpen (isOpen_extChartAt_target (I := IM) c) (by simp)).comp coords
    (fun x hx => e.map_source (source x hx)),((installedOptionalMask_smooth «D» sf ds hflag hsite (ℓ i)).comp_contMDiffOn base).contDiffOn⟩

/-- The original floor separates the same erased list after any exact
change from a model held space into the original held kernel. -/
theorem erased_material_rows_span {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (k : Marks) (eW : W ≃ₗ[ℝ] (Hold k).ker) (L : Finset Label) (count : (31*n+9)/10≤L.card)
    {κ : ℝ} (hκ : 0<κ) (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε κ) :
    let row := fun i : Label => (originalMaskedOptional (I := IM) «D» raw z sf ds k.1 (ℓ i)).toLinearMap.comp
      ((Hold k).ker.subtype.comp eW.toLinearMap)
    Submodule.span ℝ (row '' (L : Set Label))=⊤ := by
  exact materialSpanOfFloor (Hold k).toLinearMap eW (sprayLabel n)
    (fun j => (originalMaskedOptional (I := IM) «D» raw z sf ds k.1 j).toLinearMap)
    (fun v => κ * stressMetricForm g k.1 v v) (fun v hv => mul_pos hκ (stressMetricForm_pos g k.1 v hv))
    L count (floor k)

def materialCharacterFunctional (k : Fin (n/20) → ℤ) : (Fin (n/20) → ℝ) →L[ℝ] ℝ :=
  ∑ j,(k j : ℝ) • (ContinuousLinearMap.proj j : (Fin (n/20) → ℝ) →L[ℝ] ℝ)

theorem materialCharacterFunctional_apply (k : Fin (n/20) → ℤ) (v : Fin (n/20) → ℝ) :
    materialCharacterFunctional (n := n) k v=dotProduct (fun j => (k j : ℝ)) v := by
  simp only [materialCharacterFunctional,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,dotProduct]

/-- The same differentiated material register supplies all four-n original
covectors. Its integer matrix is precisely the one read in the angular slot. -/
theorem materialCovectorInChart_integer (c : M) (x : M) (hx : x∈(extChartAt IM c).source)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (i : Label) :
    let e := extChartAt IM c
    materialCovectorInChart «D» raw z c i x=(materialCharacterFunctional (n := n) (z.oldRows (ℓ i))).comp
      (fderiv ℝ (masterSlowMap axis raw ∘ e.symm) (e x)) := by
  intro e
  let L := materialCharacterFunctional (n := n) (z.oldRows (ℓ i))
  have hfun : installedOptionalScalar «D» raw z (ℓ i) ∘ e.symm=
      L ∘ (masterSlowMap axis raw ∘ e.symm) := by
    funext u
    exact (oldScalar_eq_integer_read axis z raw (ℓ i) (e.symm u)).trans
      (materialCharacterFunctional_apply (n := n) _ _).symm
  let t := masterSlowMap axis raw ∘ e.symm
  have ht : ContDiffOn ℝ ∞ t e.target := ((masterSlowMap_smooth axis raw hf).comp_contMDiffOn
    (contMDiffOn_extChartAt_symm c)).contDiffOn
  have d₁ : DifferentiableAt ℝ t (e x) := (ht.contDiffAt
    ((isOpen_extChartAt_target (I := IM) c).mem_nhds (e.map_source hx))).differentiableAt (by simp)
  change fderiv ℝ (installedOptionalScalar «D» raw z (ℓ i) ∘ e.symm) (e x)=_
  rw [hfun]
  exact (L.hasFDerivAt.comp (e x) d₁.hasFDerivAt).fderiv

section PatchRows

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

theorem MaterialKernelPatch.material_source (x : ChartSpace) (hx : x∈P.support) :
    (μ x).1.1∈(extChartAt IM P.anchor).source := by
  have h := P.anchor_mem x hx
  change (μ x).1.1∈(chartAt Model P.anchor).source at h
  simpa only [extChartAt_source] using h

def MaterialKernelPatch.primitive (x : ChartSpace) : P.domain →L[ℝ] Primitives :=
  (modelPrimitiveCoordinates (I := IM) b P.anchor).toContinuousLinearMap.comp
    ((NativeStress.coordinateEquiv b).toContinuousLinearMap.comp
      (P.anchor_model.symm.toContinuousLinearMap.comp (P.inclusion x)))

theorem MaterialKernelPatch.primitive_smooth :
    ContDiffOn ℝ ∞ (P.primitive b) P.support := by
  exact contDiffOn_const.clm_comp (contDiffOn_const.clm_comp (contDiffOn_const.clm_comp P.inclusion_smooth))

theorem MaterialKernelPatch.primitive_original (x : ChartSpace) (hx : x∈P.support) (w : P.domain) :
    P.primitive b x w=originalStressCoordinates b (P.material_source x hx) (P.heldCoord x hx w).val := by
  let tr := trivializationAt SF (fun y : M => Old y) P.anchor
  let base := tr.continuousLinearEquivAt ℝ (μ x).1.1 (P.anchor_mem x hx)
  let Q := (P.heldCoord x hx w).val
  have eq : P.anchor_model.symm (P.inclusion x w)=base Q := by
    rw [←P.inclusion_eq x hx w,P.ambient_eq,P.anchor_model.symm_apply_apply]
  change modelPrimitiveCoordinates (I := IM) b P.anchor
    ((NativeStress.coordinateEquiv b) (P.anchor_model.symm (P.inclusion x w)))=_
  rw [modelPrimitiveCoordinates_original b (P.material_source x hx)]
  apply congrArg (originalStressCoordinates b (P.material_source x hx))
  change base.symm ((NativeStress.coordinateEquiv b).symm
    ((NativeStress.coordinateEquiv b) (P.anchor_model.symm (P.inclusion x w))))=Q
  rw [ContinuousLinearEquiv.symm_apply_apply,eq,base.symm_apply_apply]

/-- The primitive frame has exactly the kernel of the original held operator
as its range in these unordered material coordinates. -/
theorem MaterialKernelPatch.primitive_range (x : ChartSpace) (hx : x∈P.support) :
    let k := sprayMark ord (μ x)
    let co := originalStressCoordinates b (P.material_source x hx)
    let held := (Hold k).toLinearMap.comp co.symm.toLinearMap
    Injective (P.primitive b x) ∧ (P.primitive b x).toLinearMap.range=held.ker := by
  intro k co held
  exact primitiveRangeInFrame (Hold k).toLinearMap (P.heldCoord x hx) co
    (P.primitive b x).toLinearMap (P.primitive_original b x hx)

def MaterialKernelPatch.beta (x : ChartSpace) (i : Label) : Cov :=
  materialCovectorInChart «D» raw z P.anchor i (μ x).1.1

def MaterialKernelPatch.mask
    (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
    (x : ChartSpace) (i : Label) : ℝ :=
  modelMaterialMask «D» sf ds μ i x

theorem MaterialKernelPatch.measured_rows_smooth (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ContDiffOn ℝ ∞ (P.primitive b) P.support ∧
      (∀ i,ContDiffOn ℝ ∞ (fun x => P.beta x i) P.support) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun x => P.mask x i) P.support) := by
  have hs := moving_covectors_masks_smooth «D» raw z sf ds P.anchor μ P.support P.mark_smooth P.material_source
    hf hflag hsite
  exact ⟨P.primitive_smooth b,fun i => (hs i).1,fun i => (hs i).2⟩

theorem MaterialKernelPatch.measured_square (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (x : ChartSpace) (hx : x∈P.support) (w : P.domain) (i : Label) :
    originalMaskedOptional (I := IM) «D» raw z sf ds (μ x).1.1 (ℓ i) (P.heldCoord x hx w).val =
      P.mask x i * dotProduct (materialSquareRow ((modelCotangentBasis b).equivFun (P.beta x i))) (P.primitive b x w) := by
  let h := P.material_source x hx
  let Q := (P.heldCoord x hx w).val
  rw [MaterialKernelPatch.beta,materialCovectorInChart_coordinates b «D» raw z P.anchor _ h hf i,
    P.primitive_original b x hx]
  change _=P.mask x i * dotProduct _ (originalStressCoordinates b h Q)
  rw [←originalStressCoordinates_square b h (terminalCovector (I := IM) «D» raw z _ (ℓ i)),LinearEquiv.symm_apply_apply] <;> rfl

/-- The complete measured square functional on the moving model kernel. -/
def MaterialKernelPatch.measuredRow (x : ChartSpace) (i : Label) : Module.Dual ℝ P.domain :=
  let β := (modelCotangentBasis b).equivFun (P.beta x i)
  let A := materialSquareRow β
  P.mask x i • ((∑ h, A h • (LinearMap.proj h : Primitives →ₗ[ℝ] ℝ)).comp (P.primitive b x).toLinearMap)

/-- Erasures are paid from the actual original metric floor at the same
mark and the same integer table. In particular a set satisfying the extra
active-label premise in the signed-pencil election also satisfies this span. -/
theorem MaterialKernelPatch.erased_measured_span (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    {κ : ℝ} (hκ : 0<κ) (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε κ)
    (x : ChartSpace) (hx : x∈P.support) (L : Finset Label) (count : (31*n+9)/10≤L.card) :
    Submodule.span ℝ ((P.measuredRow b x) '' (L : Set Label))=⊤ := by
  let k := sprayMark ord (μ x)
  exact measuredSpanOfSquares (P.mask x)
    (fun i => materialSquareRow ((modelCotangentBasis b).equivFun (P.beta x i))) (P.primitive b x).toLinearMap
    (erased_material_rows_span «D» raw z m ρ sf θ d ds ε δ C code g k (P.heldCoord x hx) L count hκ floor)
    (P.measured_square b hf x hx)

include b in
/-- At a material point, every p-element subset of the angular labels spans
the same cotangent subspace. Its dimension equals the rank of the actual
full register. The same subspace contains every individual terminal covector. -/
theorem MaterialKernelPatch.common_cotangent_span (hn : 20≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (x : ChartSpace) (hx : x∈P.support) :
    ∃ V : Submodule ℝ Cov,
      Module.finrank ℝ V=Module.finrank ℝ (Submodule.span ℝ (range (originalBasicCovectors (I := IM) «D» raw (μ x).1.1 .full))) ∧
      Module.finrank ℝ V≤n/20 ∧ (∀ i,P.beta x i∈V) ∧
      ∀ L : Finset Label,L.card=n/20 → Submodule.span ℝ ((P.beta x) '' (L : Set Label))=V := by
  let y := (μ x).1.1
  let src := P.material_source x hx
  exact commonSpanInFrame (p := n/20) (sprayLabel n) (originalBasicCovectors (I := IM) «D» raw y .full)
    (terminalCovector (I := IM) «D» raw z y) (P.beta x) (materialCoframe b src).equivFun (modelCotangentBasis b).equivFun
    (materialCovectorInChart_coordinates b «D» raw z P.anchor y src hf)
    (terminalCovector_finset_span (I := IM) «D» raw z hf y) (by omega) (by simp <;> omega)

end PatchRows

#print axioms materialCovectorInChart_integer
#print axioms MaterialKernelPatch.primitive_range
#print axioms MaterialKernelPatch.measured_rows_smooth
#print axioms MaterialKernelPatch.erased_measured_span
#print axioms MaterialKernelPatch.common_cotangent_span

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
