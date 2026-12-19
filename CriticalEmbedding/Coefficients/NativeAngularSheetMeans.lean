import CriticalEmbedding.Coefficients.NativeWeightedMaterialHost
import CriticalEmbedding.Coefficients.NativeOriginalAngularQuadrature
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Coefficients.NativeComparisonPrices
import CriticalEmbedding.Convergence.PhysicalTerminalShapeRows
import CriticalEmbedding.Convergence.PhysicalCarrierGeometry
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.MeanSamplingAssembly
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Actual row stress normalization, signed physical mean covers, original
angular sheets, and terminal nonordinary projection speed bounds, extracted
along a clean dependency boundary from `NativePurchasedShapeHistory`. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open Stress NativeStress Endpoint Continuation Convergence SignedPencils.P04
open Installation Installation.TerminalShapeBudget Installation.PolarGap
  Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.PulseStageMetricBudget

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

section ReachedUnitStressNorm

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {h : ℕ}

/-- Normalize a nonzero vector of the measured kernel in the prescribed material
metric. The column of the measured operator scales by the same real scalar. -/
theorem actual_row_normalize_stress (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source) (rowOp : Fibre→L[ℝ] CriticalEmbedding.E h)
    (v : Fibre) (null : v∈rowOp.ker) (nz : v≠0) :
    let co := originalChartTensorEquiv tensor hx
    let e := stressMetricForm g x (co.symm v) (co.symm v)
    let a := (Real.sqrt e)⁻¹
    0<a ∧ a • v∈rowOp.ker ∧ co.symm (a • v)=a • co.symm v ∧
      stressMetricForm g x (co.symm (a • v)) (co.symm (a • v))=1 := by
  intro co e a
  have old_ne : co.symm v≠0 :=
    fun zero => nz (co.symm.injective (zero.trans co.symm.map_zero.symm))
  have energy_pos : 0<e := stressMetricForm_pos g x (co.symm v) old_ne
  have root_pos : 0<Real.sqrt e := Real.sqrt_pos.2 energy_pos
  have scaled : a*a*e=1 := by
    have root_sq : (Real.sqrt e)^2=e := Real.sq_sqrt energy_pos.le
    dsimp only [a]
    field_simp [root_pos.ne'] <;> nlinarith [root_sq]
  refine ⟨inv_pos.mpr root_pos,rowOp.ker.smul_mem a null,co.symm.map_smul a v,?_⟩
  rw [co.symm.map_smul]
  change stressMetricCLM g x (a • co.symm v) (a • co.symm v)=1
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change a*(a*e)=1
  rwa [←mul_assoc]


end ReachedUnitStressNorm

section SignedPhysicalMeans

open MeasureTheory Metric NewBatch06 GlobalEmbedding.Upgrade Correction.Phase1 GaussianPrimary
open scoped MeasureTheory ComplexOrder MatrixOrder

variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {F : M → (CriticalEmbedding.E (criticalDim n))} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ} {h : ℕ}
  {N : NormalMeanChart Fibre h F e σ} {y : (CriticalEmbedding.E n)} {hy : y ∈ N.domain}
  {Ω : Type*} [MeasurableSpace Ω]

/-- Orthogonal projection preserves the value of the original covector
on each member of the actual row kernel, for the metric carried by the chart. -/
theorem projected_mean_kernel_read (H : StrongDual ℝ Fibre) (v : (N.row y).ker) :
    N.metric y (N.projectMean y hy H : Fibre) v = H v := by
  have zero := metricKernelProjection_orthogonal (N.metric y) (N.row y) ((N.metric y).symm H)
    (v : Fibre) v.property
  rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearEquiv.apply_symm_apply] at zero
  exact (sub_eq_zero.mp zero).symm

include hy in
/-- Realize a numerical covector on the kernel using the right input of
the chart metric. Positive definiteness on the diagonal gives injectivity
also for this input; the finite kernel and its dual have equal dimension. -/
theorem physical_right_kernel_read {dim : ℕ} (coordinates : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (u : CriticalEmbedding.E dim) (nonzero : u ≠ 0) :
    ∃ v : (N.row y).ker, v ≠ 0 ∧ ∀ w : (N.row y).ker,
      N.metric y (w : Fibre) v = inner ℝ (coordinates w) u := by
  let K := (N.row y).ker
  let A : K →L[ℝ] StrongDual ℝ K :=
    ((N.metric y).toContinuousLinearMap.bilinearComp K.subtypeL K.subtypeL).flip
  have inj : Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    by_contra hn
    have nv : (v : Fibre) ≠ 0 := fun eq => hn (Subtype.ext eq)
    have val : N.metric y (v : Fibre) v = 0 :=
      congrArg (fun l : StrongDual ℝ K => l v) zero
    exact (N.positive y hy v nv).ne' val
  have dimEq : Module.finrank ℝ K = Module.finrank ℝ (StrongDual ℝ K) :=
    (InnerProductSpace.toDual ℝ K).toLinearEquiv.finrank_eq
  have onto : Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimEq).mp inj
  let l : StrongDual ℝ K := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E dim) u).comp
    coordinates.toContinuousLinearMap
  obtain ⟨v,hv⟩ := onto l
  have read (w : K) : N.metric y (w : Fibre) v = inner ℝ (coordinates w) u :=
    (congrArg (fun s : StrongDual ℝ K => s w) hv).trans (real_inner_comm (coordinates w) u)
  refine ⟨v,?_,read⟩
  intro zero
  have eq := read (coordinates.symm u)
  rw [coordinates.apply_symm_apply,zero] at eq
  have van : inner ℝ u u = 0 := by simpa using eq.symm
  exact nonzero ((inner_self_eq_zero (𝕜:=ℝ)).mp van)

/-- Positive true mean-column readings on every prescribed-unit member
of the reached kernel give the signed condition in the material menu's
own coordinates. Neither those coordinates nor the auxiliary inner
product must be orthonormal for the prescribed metric. -/
theorem physical_menu_signed_of_unit_stresses
    (P : PhysicalMeanMenu N y hy Ω) (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x ∈ (extChartAt IM c).source)
    (positive : ∀ v : Fibre, v ∈ (N.row y).ker →
      let Q := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x Q Q = 1 → ∃ j, 0 < P.column j v) : P.Signed := by
  intro u nonzero
  obtain ⟨v,nv,read⟩ := physical_right_kernel_read (hy:=hy) P.coordinates u nonzero
  obtain ⟨a,ker,_,unit⟩ := actual_row_normalize_stress tensor g x hx (N.row y) v v.property
    (fun eq => nv (Subtype.ext eq))
  obtain ⟨j,hj⟩ := positive _ ker unit
  have pos : 0 < P.column j v := by
    rw [map_smul,smul_eq_mul] at hj
    by_contra h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos a.le (le_of_not_gt h))) hj
  refine ⟨j,?_⟩
  change 0 < inner ℝ (P.coordinates (N.projectMean y hy (P.column j))) u
  rw [← read]
  exact (show 0 < N.metric y (N.projectMean y hy (P.column j) : Fibre) v by
      rw [projected_mean_kernel_read]; exact pos)

/-- Place each chosen angular law on its own tagged copy of the physical
source. This gives one menu even when the marked charts used different
dimensions. Integration on a sheet remains integration under its original law. -/
private theorem measurable_physical_sheet {J : Type*} (Θ : J → Type*)
    [m : ∀ j, MeasurableSpace (Θ j)] (j : J) : MeasurableEmbedding (@Sigma.mk J Θ j) where
  injective := fun _ _ h => by cases h; rfl
  measurable := fun _ hs => _root_.MeasurableSpace.measurableSet_iInf.mp hs j
  measurableSet_image' := by
    intro s hs
    apply _root_.MeasurableSpace.measurableSet_iInf.mpr
    intro i
    change MeasurableSet (Sigma.mk i ⁻¹' (Sigma.mk j '' s))
    by_cases eq : i = j
    · subst i
      have inj : Injective (@Sigma.mk J Θ j) := fun _ _ h => by cases h; rfl
      rw [inj.preimage_image]; exact hs
    · have empty : Sigma.mk i ⁻¹' (Sigma.mk j '' s) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro t ⟨θ,_,same⟩
        exact eq (congrArg Sigma.fst same).symm
      rw [empty]; exact MeasurableSet.empty

def physical_tagged_menu {count dim : ℕ} (hc : 0 < count)
    (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (Θ : Fin count → Type*) [∀ j, MeasurableSpace (Θ j)]
    (law : ∀ j,Measure (Θ j)) (mark : ∀ j,Θ j → MeanAngularMark n)
    (integrable : ∀ j, Integrable (fun t => N.primaryIntegrand y (mark j t)) (law j)) :
    PhysicalMeanMenu N y hy (Sigma Θ) where
  count := count
  count_pos := hc
  dim := dim
  coordinates := coords
  law j := (law j).map (Sigma.mk j)
  mark _ t := mark t.1 t.2
  integrable j := (measurable_physical_sheet Θ j).integrable_map_iff.mpr (integrable j)

theorem physical_tagged_column {count dim : ℕ} (hc : 0 < count)
    (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (Θ : Fin count → Type*) [∀ j, MeasurableSpace (Θ j)]
    (law : ∀ j,Measure (Θ j)) (mark : ∀ j,Θ j → MeanAngularMark n)
    (integrable : ∀ j, Integrable (fun t => N.primaryIntegrand y (mark j t)) (law j))
    (j : Fin count) :
    (physical_tagged_menu (hy:=hy) hc coords Θ law mark integrable).column j =
      N.primaryColumn y (law j) (mark j) :=
  (measurable_physical_sheet Θ j).integral_map (fun t : Sigma Θ => N.primaryIntegrand y (mark t.1 t.2))

/-- A signed menu fills a positive ball and gives a one-patch physical
cover with its original columns and its original moment solver. -/
theorem signed_physical_cover (P : PhysicalMeanMenu N y hy Ω) (signed : P.Signed) :
    ∃ r>0, Metric.closedBall (0 : CriticalEmbedding.E P.dim) r ⊆ convexHull ℝ (range P.vector) ∧
    ∃ A : PhysicalMeanCover N y hy Ω, (∀ i,A.menu i = P) ∧
      ∀ (a : ℕ) (C : ℝ) (H : StrongDual ℝ Fibre) (v : (N.row y).ker),
        A.leading (A.selected a C H) v = H v := by
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.count_pos⟩⟩
  have sign (v : CriticalEmbedding.E P.dim) (hv : v≠0) :
      ∃ i,0 < inner ℝ v (P.vector i) := by
    obtain ⟨i,h⟩ := signed v hv
    exact ⟨i,by rw [real_inner_comm]; exact h⟩
  obtain ⟨ε,r,he,hr,stable⟩ := finite_positive_span_stable P.vector sign
  have hhull := (stable P.vector (fun j => by simpa using he.le)).2
  let A : PhysicalMeanCover N y hy Ω :=
    { count := 1, menu := fun _ => P, signed := fun _ => signed, mask := fun _ => 1,
      guard := fun _ => 1, partition := by simp }
  refine ⟨r,hr,hhull,A,fun _ => rfl,?_⟩
  intro a C H v
  exact sub_eq_zero.mp (A.selected_kills_kernel a C H v v.property)


include hy in
/-- The shape identity and surjectivity of the physical row force its
normal frame to be injective, including when the row uses a nonorthogonal
choice of stress coordinates. -/
theorem physical_mean_frame_injective : Injective (N.frame y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let l := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) v
  let p := (l.comp (N.row y)).toLinearMap.comp N.stress.symm.toLinearMap
  have eq : p.comp (symmetricSquareQuotient Model) = 0 := by
    apply TensorProduct.ext'
    intro a b
    change inner ℝ v (N.row y (N.stress.symm (symmetricSquareProduct Model a b))) = 0
    rw [N.shape y hy,real_inner_smul_right,(N.frame y).adjoint_inner_right,hv,inner_zero_left,mul_zero]
  have vanish (w : SymmetricSquare Model) : p w = 0 := by
    induction w using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun eq t
  obtain ⟨t,ht⟩ := N.onto y hy v
  have val := vanish (N.stress t)
  change inner ℝ v (N.row y (N.stress.symm (N.stress t))) = 0 at val
  rw [N.stress.symm_apply_apply,ht] at val
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp val

include hy in
/-- Both physical ground amplitudes cannot vanish at a P04 sample. If
they did, both metric-row coefficients would vanish and the second
matrix of the true jet would be zero. Its phase Gram would then be zero,
contradicting the positive diagonal at the same sample. -/
theorem physical_sample_ground_positive (basis : Basis (Fin n) ℝ Model)
    (dC : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) (ξ : StrongDual ℝ Model)
    (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt N.stress (N.metric y) basis (N.row y) dC ξ right left H) :
    0 < N.groundEnergy y ξ (right 0) (right 1) := by
  by_contra hbad
  have sum := le_of_not_gt hbad
  unfold NormalMeanChart.groundEnergy at sum
  have null (i : Fin 2) : N.groundVector y ξ (right i) = 0 := by
    apply norm_eq_zero.mp
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith [norm_nonneg (N.groundVector y ξ (right 0)),
      norm_nonneg (N.groundVector y ξ (right 1)),
      sq_nonneg ‖N.groundVector y ξ (right 0)‖,sq_nonneg ‖N.groundVector y ξ (right 1)‖]
  let coeff := fun i => metricRowCoefficient (N.metric y) (N.row y)
    (mixedStressCovector N.stress ξ (right i))
  have coeffZero (i : Fin 2) : coeff i = 0 := by
    let sharp := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)
    apply sharp.symm.injective
    apply physical_mean_frame_injective (hy:=hy)
    exact (null i).trans (by simp only [map_zero])
  let T := nativePhysicalPair N.stress (N.metric y) basis (N.row y) dC ξ right left
  have second : T.2 = 0 := by
    have each (i : Fin 2) :
        (fullShapeJetTable N.stress (N.metric y) basis (N.row y,dC) ξ (right i) left).2 = 0 := by
      ext a b
      change coeff i (dC (basis a) (left b)) = 0
      simp only [coeffZero,ContinuousLinearMap.zero_apply]
    change openedRightTable _ = 0
    simp only [each,openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have gram : (phaseRowGram T.1 T.2).PosDef := physical.2.2.2.2.2.2.1
  have diagonal := gram.diag_pos (i:=0)
  have zero : phaseRowGram T.1 T.2 0 0 = 0 := by rw [second]; simp [phaseRowGram]
  exact diagonal.ne' zero

include hy in
/-- For the very same physical sample, the signed rank-one reading keeps
its strict sign after the Gaussian mass and both true right polarizations
have been inserted. -/
theorem physical_sample_signed_integrand (basis : Basis (Fin n) ℝ Model)
    (dC : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) (ξ : StrongDual ℝ Model)
    (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt N.stress (N.metric y) basis (N.row y) dC ξ right left H)
    (mass sg : ℝ) (hm : 0 < mass) (v : Fibre)
    (sign : 0 < sg * mixedStressCovector N.stress ξ ξ v) :
    0 < sg * N.primaryIntegrand y (N.complexColumnMark y ξ (right 0) (right 1) mass) v := by
  rw [N.complexColumnMark_value,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have energy := physical_sample_ground_positive (hy:=hy) basis dC ξ right left H physical
  calc
    0 < (mass * (1/2:ℝ) * N.groundEnergy y ξ (right 0) (right 1)) *
          (sg * mixedStressCovector N.stress ξ ξ v) := mul_pos (mul_pos (mul_pos hm (by norm_num)) energy) sign
    _ = _ := by ring

/-- A positive-mass original law preserves a strict sign on its whole
domain. The integral here is the full covector computed by the endpoint
program, evaluated on the requested stress. -/
theorem signed_physical_integral (μ : Measure Ω) (positive : 0 < μ univ) (mark : Ω → MeanAngularMark n)
    (hi : Integrable (fun θ => N.primaryIntegrand y (mark θ)) μ) (sg : ℝ) (v : Fibre)
    (one : ∀ θ,0 < sg * N.primaryIntegrand y (mark θ) v) :
    0 < sg * N.primaryColumn y μ mark v := by
  rw [NormalMeanChart.primaryColumn,ContinuousLinearMap.integral_apply hi,← integral_const_mul]
  let f := fun θ => sg * N.primaryIntegrand y (mark θ) v
  have fi : Integrable f μ :=
    (((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hi).const_mul sg)
  apply (integral_pos_iff_support_of_nonneg (f:=f) (fun θ => (one θ).le) fi).mpr
  have full : Function.support f = univ := Set.eq_univ_iff_forall.mpr fun θ => (one θ).ne'
  rw [full]; exact positive


/-- Combine original angular spaces and their true unprojected readings
on one material fiber. The same tagged columns go into the endpoint's
exponential zero-moment weights and its projected solver. -/
theorem physical_cover_of_funded_columns {count dim : ℕ} (hc : 0 < count)
    (coords : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x ∈ (extChartAt IM c).source)
    (Θ : Fin count → Type*) [∀ j,MeasurableSpace (Θ j)]
    (μ : ∀ j,Measure (Θ j)) (mark : ∀ j,Θ j → MeanAngularMark n)
    (integrable : ∀ j, Integrable (fun t => N.primaryIntegrand y (mark j t)) (μ j))
    (paid : ∀ v : Fibre,v ∈ (N.row y).ker →
      let Q := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x Q Q = 1 →
        ∃ j,0 < μ j univ ∧ ∀ t : Θ j,0 < N.primaryIntegrand y (mark j t) v) :
    let P := physical_tagged_menu (hy:=hy) hc coords Θ μ mark integrable
    P.Signed ∧ (∀ j : Fin count,P.column j=N.primaryColumn y (μ j) (mark j)) ∧
      (∑ j,P.positiveWeight j • P.vector j=0) ∧
      ∃ r>0,Metric.closedBall (0 : CriticalEmbedding.E P.dim) r ⊆ convexHull ℝ (range P.vector) ∧
        ∃ A : PhysicalMeanCover N y hy (Sigma Θ), (∀ i,A.menu i=P) ∧
          ∀ (a : ℕ) (C : ℝ) (H : StrongDual ℝ Fibre) (v : (N.row y).ker),
            A.leading (A.selected a C H) v = H v := by
  intro P
  have col (j : Fin count) : P.column j=N.primaryColumn y (μ j) (mark j) :=
    physical_tagged_column (hy:=hy) hc coords Θ μ mark integrable j
  have sign : P.Signed := by
    apply physical_menu_signed_of_unit_stresses P tensor g x hx
    intro v hv Q unit
    obtain ⟨j,mass,here⟩ := paid v hv unit
    refine ⟨j,?_⟩
    rw [col]
    simpa only [one_mul] using
      signed_physical_integral (N:=N) (y:=y) (μ j) mass (mark j) (integrable j) 1 v
        (fun t => by simpa only [one_mul] using here t)
  exact ⟨sign,col,P.positiveWeight_moment sign,signed_physical_cover P sign⟩


section OriginalAngularSheet

variable {r : ℕ} {A P K κ : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}

/-- The cell's original parameter is fixed while both coordinates of
its shape jet vary with the reached map. -/
def frozen_mean_jet (N : NormalMeanChart Fibre h F e σ) (p : A) (z : Model) :=
  (p,(N.row z,fderiv ℝ N.row z))

theorem frozen_mean_jet_smooth (N : NormalMeanChart Fibre h F e σ) (p : A) :
    ContDiffOn ℝ ∞ (frozen_mean_jet N p) N.domain :=
  contDiffOn_const.prodMk (N.rowSmooth.prodMk (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)))

variable (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (source : NativeCubicCenter r N.stress metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))
  (stem : A)

def frozen_mean_point (p : Model × NativeMarkSource r cell.d) :=
  (frozen_mean_jet N stem p.1,p.2)

variable (opened : IsOpen cell.guard) (smooth : cell.smoothOnGuard)
  {μ : Measure (NativeMarkSource r cell.d)} {L₀ : Set (NativeMarkSource r cell.d)}
  (works : cell.works N.stress metric basis source μ L₀ (frozen_mean_jet N stem y))

include hy opened smooth works in
/-- The two polarizations, Hessian and section point come from the
purchased cell. Its auxiliary metric changes to the reached physical
metric by the kernel identity on the full jet. -/
def frozen_purchased_angular_field (positive : ∀ w : Fibre,w≠0 → 0<metric w w) :
    NativeAngularField N basis (fderiv ℝ N.row)
      (fun p => source.chart (1,cell.angle (frozen_mean_point (N:=N) cell stem p)))
      (y,cell.sectionPoint (frozen_mean_jet N stem y)) where
  guard := (Prod.fst : Model × NativeMarkSource r cell.d → Model) ⁻¹' N.domain ∩
    (frozen_mean_point (N:=N) cell stem) ⁻¹' cell.guard
  isOpen_guard := by
    let Z := NativeMarkSource r cell.d
    let B := (Prod.fst : Model × Z → Model) ⁻¹' N.domain
    let inc := frozen_mean_point (N:=N) cell stem
    have ob : IsOpen B := N.openDomain.preimage continuous_fst
    have reg : ContDiffOn ℝ ∞ inc B :=
      ((frozen_mean_jet_smooth N stem).comp contDiffOn_fst (fun _ h => h)).prodMk contDiffOn_snd
    exact isOpen_iff_mem_nhds.mpr fun p hp =>
      inter_mem (ob.mem_nhds hp.1) ((reg.contDiffAt (ob.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
        (opened.mem_nhds hp.2))
  anchor := ⟨hy,works.1⟩
  inDomain := fun _ h => h.1
  right := fun p => cell.right (frozen_mean_point (N:=N) cell stem p)
  left := fun p => cell.left (frozen_mean_point (N:=N) cell stem p)
  hessian := fun p => cell.hessian (frozen_mean_point (N:=N) cell stem p)
  face := by
    let Z := NativeMarkSource r cell.d
    let B := (Prod.fst : Model × Z → Model) ⁻¹' N.domain
    let inc := frozen_mean_point (N:=N) cell stem
    have reg : ContDiffOn ℝ ∞ inc B :=
      ((frozen_mean_jet_smooth N stem).comp contDiffOn_fst (fun _ h => h)).prodMk contDiffOn_snd
    exact source.chart.contDiff.comp_contDiffOn
      (contDiffOn_const.prodMk (smooth.2.2.2.comp (reg.mono inter_subset_left) (fun _ h => h.2)))
  smoothRight := fun i => by
    let Z := NativeMarkSource r cell.d
    let B := (Prod.fst : Model × Z → Model) ⁻¹' N.domain
    let inc := frozen_mean_point (N:=N) cell stem
    have reg : ContDiffOn ℝ ∞ inc B :=
      ((frozen_mean_jet_smooth N stem).comp contDiffOn_fst (fun _ h => h)).prodMk contDiffOn_snd
    exact (smooth.1 i).comp (reg.mono inter_subset_left) (fun _ h => h.2)
  smoothLeft := fun i => by
    let Z := NativeMarkSource r cell.d
    let B := (Prod.fst : Model × Z → Model) ⁻¹' N.domain
    let inc := frozen_mean_point (N:=N) cell stem
    have reg : ContDiffOn ℝ ∞ inc B :=
      ((frozen_mean_jet_smooth N stem).comp contDiffOn_fst (fun _ h => h)).prodMk contDiffOn_snd
    exact (smooth.2.1 i).comp (reg.mono inter_subset_left) (fun _ h => h.2)
  smoothHessian := by
    let Z := NativeMarkSource r cell.d
    let B := (Prod.fst : Model × Z → Model) ⁻¹' N.domain
    let inc := frozen_mean_point (N:=N) cell stem
    have reg : ContDiffOn ℝ ∞ inc B :=
      ((frozen_mean_jet_smooth N stem).comp contDiffOn_fst (fun _ h => h)).prodMk contDiffOn_snd
    exact smooth.2.2.1.comp (reg.mono inter_subset_left) (fun _ h => h.2)
  physical := fun p hp => by
    have samples := works.2.2.2.2.2.2.2.2.2.2.2.1
    exact native_ground_sample_metric N.stress (N.row p.1) (N.onto p.1 hp.1) metric (N.metric p.1)
      positive (N.positive p.1 hp.1) basis _ _ _ _ _ (samples (frozen_mean_point (N:=N) cell stem p) hp.2).1

/-- The compact restriction retains the original positive Haar mass. -/
theorem original_body_mass {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure Z)
    [ν.IsAddHaarMeasure] (L : Set Z) (hc : IsCompact L) (pos : 0 < ν L) :
    0 < compactMaterialHaar L ν univ := by
  have same := congrArg (fun m : Measure Z => m univ) (compactMaterialHaar_spec L ν hc).2
  have mass : compactMaterialHaar L ν univ = ν L := by
    simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Measure.restrict_apply MeasurableSet.univ] using same
  exact mass.symm ▸ pos


include hy opened smooth works in
/-- Integrate both true polarizations over the original compact Haar
source. Strict signed spectral readings on this sheet pass to its full
covector column, with the elected chart Jacobian and packet weight. -/
theorem purchased_angular_column (positive : ∀ w : Fibre,w≠0 → 0<metric w w)
    (compact : IsCompact L₀) (mass : 0<μ L₀) [μ.IsAddHaarMeasure]
    (coord : Model ≃L[ℝ] (Fin n → ℝ)) {dim : ℕ}
    (frame : (N.row y).ker ≃L[ℝ] CriticalEmbedding.E dim)
    (a : ℝ) (ha : 0<a) (hs : a≤cell.scale)
    (J : ℝ) (hJ : 0<J) (scalar : L₀→ℝ) (continuousScalar : Continuous scalar)
    (positiveScalar : ∀ t, 0<scalar t) :
    let raw := frozen_mean_jet N stem y
    let pt := fun t : L₀ => (raw,cell.sectionPoint raw + a • t.val)
    let ξ := fun t => source.chart (1,cell.angle (pt t))
    let H := fun t => markHessianForm (cell.hessian (pt t)) coord Complex.imCLM
    let mark := fun t => N.complexColumnMark y (ξ t) (cell.right (pt t) 0) (cell.right (pt t) 1)
      (J * nativeGaussianMass (H t) * scalar t)
    Integrable (fun t => N.primaryIntegrand y (mark t)) (compactMaterialHaar L₀ μ) ∧
      0 < compactMaterialHaar L₀ μ univ ∧
      ∀ (sg : ℝ) (v : Fibre), (∀ t,0 < sg * mixedStressCovector N.stress (ξ t) (ξ t) v) →
        (∀ t,0 < sg * N.primaryIntegrand y (mark t) v) ∧
        0 < sg * N.primaryColumn y (compactMaterialHaar L₀ μ) mark v := by
  intro raw pt ξ H mark
  let G := frozen_purchased_angular_field (N:=N) (hy:=hy) (metric:=metric) (basis:=basis)
    (source:=source) (cell:=cell) (stem:=stem) (opened:=opened) (smooth:=smooth) (works:=works) positive
  let b := cell.sectionPoint raw
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := works
  have maps : MapsTo (fun t => (y,b + a • t)) L₀ G.guard := by
    intro t ht
    exact ⟨hy,(fiber a ha hs).1 ht⟩
  let P₀ := G.fiberMenu (μ:=μ) L₀ compact y hy b a maps (fun _ => 1) continuous_const
    scalar continuousScalar coord frame J
  let index : Fin P₀.count := ⟨0,one_pos⟩
  obtain ⟨law,marks,_⟩ := G.fiberMenu_column (μ:=μ) L₀ compact y hy b a maps
    (fun _ => 1) continuous_const scalar continuousScalar coord frame J
  have sameLaw : P₀.law index = compactMaterialHaar L₀ μ := by
    simpa [withDensity_const] using law
  have sameMark : P₀.mark index = mark := funext fun t => marks t
  have int := P₀.integrable index
  rw [sameLaw,sameMark] at int
  have positiveMass := original_body_mass μ L₀ compact mass
  refine ⟨int,positiveMass,?_⟩
  intro sg v signed
  have sign (t : L₀) : 0 < sg * N.primaryIntegrand y (mark t) v := by
    have hphys : NativePhysicalSampleAt N.stress (N.metric y) basis (N.row y) (fderiv ℝ N.row y)
        (ξ t) (cell.right (pt t)) (cell.left (pt t)) (cell.hessian (pt t)) := by
      have samples := works.2.2.2.2.2.2.2.2.2.2.2.1
      exact native_ground_sample_metric N.stress (N.row y) (N.onto y hy) metric (N.metric y)
        positive (N.positive y hy) basis _ _ _ _ _ (samples (pt t) ((fiber a ha hs).1 t.property)).1
    have damping : ∀ w : Model,w≠0 → 0 < H t w w := by
      obtain ⟨_,_,sym,_,pd,_⟩ := hphys
      exact markHessianForm_definite _ coord sym pd
    have hm := mul_pos (mul_pos hJ (nativeGaussianMass_pos _ damping)) (positiveScalar t)
    exact physical_sample_signed_integrand (hy:=hy) basis (fderiv ℝ N.row y) (ξ t)
      (cell.right (pt t)) (cell.left (pt t)) (cell.hessian (pt t)) hphys
      _ sg hm v (signed t)
  exact ⟨sign,signed_physical_integral (N:=N) (y:=y) _ positiveMass mark int sg v sign⟩

end OriginalAngularSheet


section TerminalWeakSpeeds

open Installation.TerminalShapeBudget Endpoint GlobalEmbedding.NormalPolar

private theorem finite_diagonal_basis_inner {q₁:ℕ} (gain:Fin q₁→ℝ)
    (v:CriticalEmbedding.E q₁) (i:Fin q₁) :
    let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
    inner ℝ (basis₁ i)
      ((∑ j:Fin q₁,(innerSL ℝ (basis₁ j)).smulRight (gain j • basis₁ j)) v) =
      inner ℝ (basis₁ i) v*gain i := by
  classical
  intro basis₁
  rw [_root_.sum_apply,inner_sum,Finset.sum_eq_single i]
  · change inner ℝ (basis₁ i) (inner ℝ (basis₁ i) v • (gain i • basis₁ i))=_
    rw [real_inner_smul_right,real_inner_smul_right,basis₁.inner_eq_ite,if_pos rfl,mul_one]
  · intro j _ different
    change inner ℝ (basis₁ i) (inner ℝ (basis₁ j) v • (gain j • basis₁ j))=0
    rw [real_inner_smul_right,real_inner_smul_right,basis₁.inner_eq_ite,
      if_neg (Ne.symm different),mul_zero,mul_zero]
  · simp

/-- The actual complete terminal frame has gain one on its pulse and
spare coordinates. This projection retains precisely those coordinates. -/
def terminalNonordinaryProjection {n₁ p₁ q₁:ℕ} (frame:OldFrame n₁ p₁ q₁) :
    CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E q₁ := by
  classical
  let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
  exact ∑ i:Fin q₁,(innerSL ℝ (basis₁ i)).smulRight
    ((if frame.kind i=.ordinary then (0:ℝ) else 1) • basis₁ i)

theorem terminalNonordinaryProjection_coordinate {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (v:CriticalEmbedding.E q₁) (i:Fin q₁) :
    inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) (terminalNonordinaryProjection frame v)=
      inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) v*
        (if frame.kind i=.ordinary then (0:ℝ) else 1) := by
  classical
  exact finite_diagonal_basis_inner (fun j=>if frame.kind j=.ordinary then 0 else 1) v i

theorem terminalHeldStrength_coordinate {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (C:ℝ) (y:CriticalEmbedding.E n₁)
    (v:CriticalEmbedding.E q₁) (i:Fin q₁) :
    inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) (terminalHeldStrength frame C y v)=
      inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) v*frame.gain C i y := by
  exact finite_diagonal_basis_inner (fun j=>frame.gain C j y) v i

/-- This is a contraction even when the ordinary gains approach zero. -/
theorem terminalNonordinaryProjection_contraction {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (v:CriticalEmbedding.E q₁) :
    ‖terminalNonordinaryProjection frame v‖≤‖v‖ := by
  classical
  let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
  have square : ‖terminalNonordinaryProjection frame v‖^2≤‖v‖^2 := by
    rw [←basis₁.sum_sq_norm_inner_right (terminalNonordinaryProjection frame v),
      ←basis₁.sum_sq_norm_inner_right v]
    apply Finset.sum_le_sum
    intro i _
    rw [terminalNonordinaryProjection_coordinate]
    by_cases ordinary:frame.kind i=.ordinary
    · simp only [ordinary,↓reduceIte,mul_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
      exact sq_nonneg _
    · simp only [if_neg ordinary,mul_one]; exact le_rfl
  nlinarith only [square,norm_nonneg (terminalNonordinaryProjection frame v),norm_nonneg v]

/-- The exact multiplier identity holds for every real value of C; no
reciprocal-strength lower bound is used on the retained coordinates. -/
theorem terminalNonordinaryProjection_held {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (C:ℝ) (y:CriticalEmbedding.E n₁) :
    (terminalNonordinaryProjection frame).comp (terminalHeldStrength frame C y)=
      terminalNonordinaryProjection frame := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  apply (EuclideanSpace.basisFun (Fin q₁) ℝ).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  change inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i)
    (terminalNonordinaryProjection frame (terminalHeldStrength frame C y v))=_
  rw [terminalNonordinaryProjection_coordinate,terminalHeldStrength_coordinate,
    terminalNonordinaryProjection_coordinate]
  by_cases ordinary:frame.kind i=.ordinary
  · simp only [ordinary,↓reduceIte,mul_zero]
  · have gain:frame.gain C i y=1:=by
      cases kind:frame.kind i with
      | ordinary => exact False.elim (ordinary kind)
      | pulse => simp only [OldFrame.gain,kind]
      | spare => simp only [OldFrame.gain,kind]
    simp only [if_neg ordinary,gain,mul_one]

theorem terminalNonordinaryProjection_held_norm {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (C:ℝ) (y:CriticalEmbedding.E n₁)
    (v:CriticalEmbedding.E q₁) :
    ‖terminalNonordinaryProjection frame v‖≤‖terminalHeldStrength frame C y v‖ := by
  have same:=congrArg (fun L:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E q₁=>L v)
    (terminalNonordinaryProjection_held frame C y)
  rw [←same]
  exact terminalNonordinaryProjection_contraction frame (terminalHeldStrength frame C y v)

/-- Every vector supported in the pulse and spare coordinates is fixed,
including all vectors in the original weak bank once its named slots
have been identified. -/
theorem terminalNonordinaryProjection_fixed {n₁ p₁ q₁:ℕ}
    (frame:OldFrame n₁ p₁ q₁) (v:CriticalEmbedding.E q₁)
    (supported:∀ i:Fin q₁,frame.kind i=.ordinary →
      inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i) v=0) :
    terminalNonordinaryProjection frame v=v := by
  classical
  apply (EuclideanSpace.basisFun (Fin q₁) ℝ).repr.injective
  ext i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    terminalNonordinaryProjection_coordinate]
  by_cases ordinary:frame.kind i=.ordinary
  · rw [if_pos ordinary,supported i ordinary,zero_mul]
  · rw [if_neg ordinary,mul_one]

/-- The complete physical terminal frame is the original diagonal
followed by the two actual polar operators. Hence it dominates the
original weak projection uniformly in the later held strength. -/
theorem physical_terminal_nonordinary_floor {n₁ q₁ p₁ d₁:ℕ}
    {Reg La Do Co:Type*} [Fintype La] [Fintype Do] [Fintype Co]
    (w:Window Reg La Do Co n₁ d₁ p₁) (frame:OldFrame n₁ p₁ q₁)
    (f₀ f₁:CriticalEmbedding.E n₁→CriticalEmbedding.E p₁)
    (y:CriticalEmbedding.E n₁) (hC:1≤w.C)
    (image:LinearMap.range (frame.frame y).toLinearMap=firstJetNormal (fderiv ℝ w.old y))
    (cut:∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1)
    (middle:fderiv ℝ f₀ y=fderiv ℝ (w.old+w.Z) y) :
    let G:=terminalHeldStrength frame w.C y
    let V:=(carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) y).comp G
    Injective V → ‖V‖≤1 ∧ ∀ v:CriticalEmbedding.E q₁,
      ‖terminalNonordinaryProjection frame v‖≤‖V v‖ := by
  intro G V inject
  obtain ⟨upper,exactNorm⟩:=terminal_frame_from_funded_normals w frame f₀ f₁ y hC
    image cut middle inject
  refine ⟨upper,fun v=>?_⟩
  rw [(exactNorm v).2]
  exact terminalNonordinaryProjection_held_norm frame w.C y v

/-- Allow the ordinary directions to degenerate in the compact family.
The lower condition concerns only the specified, unchanged weak read. -/
theorem compact_projection_preserving_frames {q₁ p₁:ℕ} {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (W:CriticalEmbedding.E q₁→L[ℝ]WeakSpace) (B:ℝ) :
    IsCompact {L:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁ |
      ‖L‖≤B ∧ ∀ v:CriticalEmbedding.E q₁,‖W v‖≤‖L v‖} := by
  let H:Set (CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁):=
    ⋂ v:CriticalEmbedding.E q₁,{L|‖W v‖≤‖L v‖}
  have closed:IsClosed H:=isClosed_iInter fun v=>
    isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ (CriticalEmbedding.E p₁) v).continuous.norm)
  have same:{L:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁ |
      ‖L‖≤B ∧ ∀ v:CriticalEmbedding.E q₁,‖W v‖≤‖L v‖}=
      Metric.closedBall 0 B∩H:=by
    ext L
    simp only [Metric.mem_closedBall,dist_zero_right,H,mem_inter_iff,mem_iInter,mem_setOf_eq]
  rw [same]
  exact (isCompact_closedBall _ _).inter_right closed

end TerminalWeakSpeeds

end SignedPhysicalMeans

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
