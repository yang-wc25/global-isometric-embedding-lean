import CriticalEmbedding.Coefficients.NativePurchasedTerminalWidthsCore
import CriticalEmbedding.Coefficients.NativePolarOperatorPrice

/-!
# Metric coordinates, stress bounds, local actual kernels, and signed physical means

Chain-A/B-independent registered metric coordinate, unit-stress compactness,
local actual kernel transport, and signed physical mean floor lemmas extracted
from `NativePurchasedShapeHistory.lean` with minimal section variables.
-/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation _root_.CriticalEmbedding.Endpoint
  CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
  NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
open scoped AtlasParameterInstances Manifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
private local instance oldNorm (x : M) : NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) : NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance stressCoreSmooth : (stressBundleCore IM M).IsContMDiff IM ∞ :=
  stressBundleCore_isContMDiff IM M

variable {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
  (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}

section RegisteredMetricUnitsCore

open Module SignedPencils.P04

section MetricCoordinates

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {N h : ℕ}

private theorem registered_stress_sum (co : U≃ₗ[ℝ](Fin N→ℝ)) (v : Fin N→ℝ) :
    ∑ j, v j • co.symm (Pi.single j 1)=co.symm v := by
  apply co.injective
  simp only [map_sum,map_smul,co.apply_symm_apply]
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]

/-- The Gram matrix is evaluated in the very same registered unit
columns that supply the rows of the contraction. -/
def registeredFormMatrix (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => F (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))

theorem registeredFormMatrix_pair (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ)
    (v w : Fin N→ℝ) :
    dotProduct v ((registeredFormMatrix co F).mulVec w)=F (co.symm v) (co.symm w) := by
  have row (i : Fin N) :
      (registeredFormMatrix co F).mulVec w i=F (co.symm (Pi.single i 1)) (co.symm w) := by
    have sum := congrArg (F (co.symm (Pi.single i 1))) (registered_stress_sum co w)
    simp only [map_sum,map_smul,smul_eq_mul] at sum
    change (∑ j,F (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))*w j)=_
    rw [←sum]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have sum := congrArg (fun u : U => F u (co.symm w)) (registered_stress_sum co v)
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at sum
  change (∑ i,v i*(registeredFormMatrix co F).mulVec w i)=_
  simpa only [row] using sum

theorem registeredFormMatrix_original (co : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) (u v : U) :
    dotProduct (co u) ((registeredFormMatrix co F).mulVec (co v))=F u v := by
  simpa only [co.symm_apply_apply] using registeredFormMatrix_pair co F (co u) (co v)

def registeredCoordinateChange (first second : U≃ₗ[ℝ](Fin N→ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toMatrix' (first.symm.trans second).toLinearMap

theorem registeredCoordinateChange_apply (first second : U≃ₗ[ℝ](Fin N→ℝ)) (v : Fin N→ℝ) :
    (registeredCoordinateChange first second).mulVec v=second (first.symm v) :=
  LinearMap.toMatrix'_mulVec _ v

/-- Row values commute with the material coordinate change, column by
column. No change of output labels is made. -/
theorem originalReadingMatrix_change (first second : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) :
    originalReadingMatrix second read*registeredCoordinateChange first second=originalReadingMatrix first read := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←Matrix.mulVec_mulVec,registeredCoordinateChange_apply,originalReadingMatrix_apply]
  exact (LinearMap.toMatrix'_mulVec (read.comp first.symm.toLinearMap) (Pi.single j 1)).symm

/-- The two matrix presentations of the metric are congruent, with
the same change matrix that preserves all contraction rows. -/
theorem registeredFormMatrix_change (first second : U≃ₗ[ℝ](Fin N→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) :
    let T := registeredCoordinateChange first second
    T.transpose*(registeredFormMatrix second F)*T=registeredFormMatrix first F := by
  intro T
  have pair (v w : Fin N→ℝ) :
      dotProduct v ((T.transpose*(registeredFormMatrix second F)*T).mulVec w)=
        dotProduct v ((registeredFormMatrix first F).mulVec w) := by
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    rw [registeredCoordinateChange_apply,registeredCoordinateChange_apply,registeredFormMatrix_original,
      registeredFormMatrix_pair]
  apply Matrix.ext
  intro i j
  simpa only [single_one_dotProduct,Matrix.mulVec_single_one,Matrix.col_apply] using
    pair (Pi.single i 1) (Pi.single j 1)

def registeredUnitKernel (A : Matrix (Fin h) (Fin N) ℝ) (Gram : Matrix (Fin N) (Fin N) ℝ) :
    Set (Fin N→ℝ) := {v | A.mulVec v=0 ∧ dotProduct v (Gram.mulVec v)=1}

theorem registeredUnitKernel_mem (co : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) (v : Fin N→ℝ) :
    v∈registeredUnitKernel (originalReadingMatrix co read) (registeredFormMatrix co F) ↔
      co.symm v∈read.ker ∧ F (co.symm v) (co.symm v)=1 := by
  change (originalReadingMatrix co read).mulVec v=0 ∧ dotProduct v ((registeredFormMatrix co F).mulVec v)=1 ↔
    read (co.symm v)=0 ∧ F (co.symm v) (co.symm v)=1
  rw [registeredFormMatrix_pair,show (originalReadingMatrix co read).mulVec v=read (co.symm v) from
    LinearMap.toMatrix'_mulVec (read.comp co.symm.toLinearMap) v]

/-- The numerical unit kernel has its actual subspace topology.
Both directions of the identification are the original linear chart maps. -/
def registeredUnitKernelHomeomorph (co : U≃ₗ[ℝ](Fin N→ℝ))
    (read : U→ₗ[ℝ](Fin h→ℝ)) (F : U→L[ℝ]U→L[ℝ]ℝ) :
    {u : U // u∈read.ker ∧ F u u=1} ≃ₜ
      registeredUnitKernel (originalReadingMatrix co read) (registeredFormMatrix co F) where
  toFun u := ⟨co u.val,(registeredUnitKernel_mem co read F _).2 (by
    simpa only [co.symm_apply_apply] using u.property)⟩
  invFun v := ⟨co.symm v.val,(registeredUnitKernel_mem co read F _).1 v.property⟩
  left_inv u := Subtype.ext (co.symm_apply_apply u.val)
  right_inv v := Subtype.ext (co.apply_symm_apply v.val)
  continuous_toFun := (co.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (co.symm.toContinuousLinearEquiv.continuous.comp continuous_subtype_val).subtype_mk _

end MetricCoordinates

/-- The coefficient of the prescribed tensor metric on registered stress
units. It is defined at the observed material point, in its actual chart. -/
def originalRegisteredMetricGram (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) : Matrix (Fin ((n+1).choose 2)) (Fin ((n+1).choose 2)) ℝ :=
  registeredFormMatrix (originalStressCoordinates b₀ chart) (stressMetricCLM g x)

theorem originalRegisteredMetricGram_pair (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) (Q T : Old x) :
    let co := originalStressCoordinates b₀ chart
    dotProduct (co Q) ((originalRegisteredMetricGram (g:=g) b₀ x chart).mulVec (co T))=
      stressMetricForm g x Q T :=
  registeredFormMatrix_original (originalStressCoordinates b₀ chart) (stressMetricCLM g x) Q T

theorem originalRegisteredMetricGram_positive (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) :
    (originalRegisteredMetricGram (g:=g) b₀ x chart).PosDef := by
  let co := originalStressCoordinates b₀ chart
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    change star (stressMetricForm g x (co.symm (Pi.single j 1)) (co.symm (Pi.single i 1)))=
      stressMetricForm g x (co.symm (Pi.single i 1)) (co.symm (Pi.single j 1))
    simpa only [star_trivial] using stressMetricForm_symm g x (co.symm (Pi.single j 1)) (co.symm (Pi.single i 1))
  · intro v hv
    have starv : star v=v := by funext j; rfl
    rw [starv]
    change 0<dotProduct v ((registeredFormMatrix co (stressMetricCLM g x)).mulVec v)
    rw [registeredFormMatrix_pair]
    apply stressMetricForm_pos
    exact fun zero => hv (co.symm.injective (zero.trans co.symm.map_zero.symm))

theorem originalRegisteredMetricGram_chart_change
    (first second : Basis (Fin n) ℝ Model) (x : M) {c d₀ : M}
    (hc : x∈(extChartAt IM c).source) (hd : x∈(extChartAt IM d₀).source) :
    let T := registeredCoordinateChange (originalStressCoordinates first hc) (originalStressCoordinates second hd)
    T.transpose*(originalRegisteredMetricGram (g:=g) second x hd)*T=originalRegisteredMetricGram (g:=g) first x hc :=
  registeredFormMatrix_change _ _ (stressMetricCLM g x)

theorem registeredUnitKernel_exists (b₀ : Basis (Fin n) ℝ Model) (x : M) {c : M}
    (chart : x∈(extChartAt IM c).source) {h : ℕ} (read : Old x→ₗ[ℝ](Fin h→ℝ))
    (positive : 0<finrank ℝ read.ker) :
    (registeredUnitKernel (originalReadingMatrix (originalStressCoordinates b₀ chart) read)
      (originalRegisteredMetricGram (g:=g) b₀ x chart)).Nonempty := by
  let co := originalStressCoordinates b₀ chart
  haveI : Nontrivial read.ker := Module.nontrivial_of_finrank_pos positive
  obtain ⟨v,nz⟩ := exists_ne (0 : read.ker)
  have nzv : v.val≠0 := fun hv => nz (Subtype.ext hv)
  let energy := stressMetricForm g x v.val v.val
  have good : 0<energy := stressMetricForm_pos g x v.val nzv
  let a := (Real.sqrt energy)⁻¹
  have normEq : a*a*energy=1 := by
    have hs := Real.sq_sqrt good.le
    dsimp only [a]
    field_simp [ne_of_gt (Real.sqrt_pos.2 good)] <;> nlinarith [hs]
  let T := a • v.val
  have ker : T∈read.ker := read.ker.smul_mem a v.property
  have unit : stressMetricForm g x T T=1 := by
    change stressMetricCLM g x (a • v.val) (a • v.val)=1
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a*(a*energy)=1
    rwa [←mul_assoc]
  exact ⟨co T,(registeredUnitKernel_mem co read (stressMetricCLM g x) _).2
    ⟨by simpa only [co.symm_apply_apply] using ker,
     by rw [co.symm_apply_apply]; exact unit⟩⟩

/-- Riesz identification on the fixed Euclidean space of registered
stress coordinates used by the finite-dimensional spectral reader. -/
def registeredStressCoordinateMetric (n : ℕ) :
    StressCoordinateModel n≃L[ℝ]StrongDual ℝ (StressCoordinateModel n) :=
  (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv

theorem registeredStressCoordinateMetric_positive (n : ℕ) (v : StressCoordinateModel n) (nz : v≠0) :
    0<registeredStressCoordinateMetric n v v :=
  real_inner_self_pos.mpr nz

section ReachedUnitStress

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {h : ℕ}

/-- At the specified material point the measured surjection has kernel dimension
`n`. A vector of that very kernel is unit after transport back to the prescribed
stress metric, in the given chart of the measured operator. -/
theorem actual_full_row_unit_stress (b₀ : Basis (Fin n) ℝ Model) (data : NativeInventory IM M n pos)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source)
    (labels : Fin h ≃ Fin data.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (rowOp : Fibre→L[ℝ] CriticalEmbedding.E h) (onto : Surjective rowOp) :
    finrank ℝ rowOp.ker=n ∧ ∃ v∈rowOp.ker,
      stressMetricForm g x ((originalChartTensorEquiv tensor hx).symm v)
        ((originalChartTensorEquiv tensor hx).symm v)=1 := by
  have dimension := nominalNativeOutputDimension b₀ data tensor x labels
  have tangent : finrank ℝ Model=n := by simpa using b₀.equivFun.finrank_eq
  rw [tangent] at dimension
  have total := rowOp.toLinearMap.finrank_range_add_finrank_ker
  have full : LinearMap.range rowOp.toLinearMap=⊤ := LinearMap.range_eq_top.mpr onto
  rw [full,finrank_top,dimension] at total
  have nullity : finrank ℝ rowOp.ker=n := Nat.add_left_cancel total
  refine ⟨nullity,?_⟩
  haveI : Nontrivial rowOp.ker := Module.nontrivial_of_finrank_pos (by rw [nullity]; exact pos)
  obtain ⟨v,ne⟩ := exists_ne (0 : rowOp.ker)
  have nz : v.val≠0 := fun zero => ne (Subtype.ext zero)
  obtain ⟨_,null,_,unit⟩ := actual_row_normalize_stress tensor g x hx rowOp v.val v.property nz
  exact ⟨_,null,unit⟩

end ReachedUnitStress


section MaterialStressBounds

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

theorem chart_stress_bounds (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (c : M) (K : Set M) (compact : IsCompact K)
    (inside : K⊆(extChartAt IM c).source) :
    ∃ lo>0,∃ hi>0,∀ x,∀ hx : x∈K,∀ v : Fibre,
      let Q := (originalChartTensorEquiv tensor (inside hx)).symm v
      lo*‖v‖^2 ≤ stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q ≤ hi*‖v‖^2 := by
  let chart := extChartAt IM c
  let ball := Metric.sphere (0:Fibre) 1
  let U : Set (Model×Fibre) := (chart '' K) ×ˢ ball
  let energy := nominalChartEnergy b₀ c tensor g
  have compactU : IsCompact U :=
    (compact.image_of_continuousOn ((continuousOn_extChartAt (I:=IM) c).mono inside)).prod (isCompact_sphere _ _)
  have cont : ContinuousOn energy U :=
    (nominalChartEnergy_continuousOn b₀ c tensor g).mono (by
      rintro ⟨y,v⟩ ⟨⟨x,hx,rfl⟩,_⟩
      exact ⟨chart.map_source (inside hx),mem_univ _⟩)
  have positive (w : Model×Fibre) (hw : w∈U) : 0<energy w := by
    rcases w with ⟨y,v⟩
    rcases hw with ⟨⟨x,hx,rfl⟩,hv⟩
    have nv : v≠0 := by
      intro zero
      have one := mem_sphere_zero_iff_norm.mp hv
      exact zero_ne_one (by simpa only [zero,norm_zero] using one)
    rw [show energy (chart x,v)=_ from nominalChartEnergy_original b₀ c tensor g x (inside hx) v]
    apply stressMetricForm_pos
    exact fun h => nv ((originalChartTensorEquiv tensor (inside hx)).symm.injective
      (h.trans (map_zero _).symm))
  have extrema : ∃ lo>0,∃ hi>0,∀ w∈U,lo≤energy w ∧ energy w≤hi := by
    by_cases ne : U.Nonempty
    · obtain ⟨p,hp,low⟩ := compactU.exists_isMinOn ne cont
      obtain ⟨q,hq,high⟩ := compactU.exists_isMaxOn ne cont
      exact ⟨_,positive p hp,_,positive q hq,fun _ h => ⟨low h,high h⟩⟩
    · exact ⟨1,zero_lt_one,1,zero_lt_one,fun w hw => False.elim (ne ⟨w,hw⟩)⟩
  obtain ⟨lo,hlo,hi,hhi,extreme⟩ := extrema
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro x hx v Q
  let co := originalChartTensorEquiv tensor (inside hx)
  let F (v : Fibre) := stressMetricForm g x (co.symm v) (co.symm v)
  change lo*‖v‖^2≤F v ∧ F v≤hi*‖v‖^2
  by_cases zero : v=0
  · subst v
    have F0 : F 0=0 := by
      change stressMetricCLM g x (co.symm 0) (co.symm 0)=0
      simp
    simp [F0]
  let u : Fibre := ‖v‖⁻¹ • v
  have normu : ‖u‖=1 := norm_smul_inv_norm zero
  have inU : (chart x,u)∈U := ⟨⟨x,hx,rfl⟩,mem_sphere_zero_iff_norm.mpr normu⟩
  have bounds := extreme _ inU
  have atx : energy (chart x,u)=F u := nominalChartEnergy_original b₀ c tensor g x (inside hx) u
  rw [atx] at bounds
  have back : ‖v‖ • u=v := by simp [u,smul_smul,norm_ne_zero_iff.mpr zero]
  have hom (a : ℝ) : F (a • u)=a^2*F u := by
    change stressMetricCLM g x (co.symm (a • u)) (co.symm (a • u))=a^2*F u
    rw [co.symm.map_smul]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a*(a*F u)=a^2*F u
    ring
  have mult : F v=F u*‖v‖^2 := by
    calc
      F v=F (‖v‖ • u) := congrArg F back.symm
      _=‖v‖^2*F u := hom _
      _=F u*‖v‖^2 := mul_comm _ _
  rw [mult]
  exact ⟨mul_le_mul_of_nonneg_right bounds.1 (sq_nonneg _),mul_le_mul_of_nonneg_right bounds.2 (sq_nonneg _)⟩

/-- One pair of constants compares the prescribed material stress metric with the
fixed fibre norm on every purchased chart core. The constants are independent of
the terminal widths, the reached operator and the choice of vector. -/
theorem original_cutoff_stress_metric_bounds (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ lo>0,∃ hi>0,∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,∀ v : Fibre,
      let Q := (originalChartTensorEquiv tensor (inChart i hx)).symm v
      lo*‖v‖^2 ≤ stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q ≤ hi*‖v‖^2 := by
  intro cut inChart
  have each (i : «ι») := chart_stress_bounds (g:=g) b₀ tensor (chart i)
    (originalCutoffBody atlas chart i) (originalCutoffBody_compact atlas chart i (cut i)) (inChart i)
  choose lower lowerPos upper upperPos holds using each
  obtain ⟨lo,hlo,pays⟩ := positive_floor_on_finset lower lowerPos Finset.univ
  let hi := 1+∑ i,upper i
  have sumNN : 0≤∑ i,upper i := Finset.sum_nonneg (fun i _ => (upperPos i).le)
  have hhi : 0<hi := add_pos_of_pos_of_nonneg zero_lt_one sumNN
  refine ⟨lo,hlo,hi,hhi,?_⟩
  intro i x hx v Q
  have db := holds i x hx v
  have hiBound : upper i≤hi := by
    have term := Finset.single_le_sum (f:=upper) (fun j (_ : j∈(Finset.univ : Finset «ι»)) => (upperPos j).le)
      (Finset.mem_univ i)
    exact term.trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(mul_le_mul_of_nonneg_right (pays i (Finset.mem_univ i)) (sq_nonneg _)).trans db.1,
    db.2.trans (mul_le_mul_of_nonneg_right hiBound (sq_nonneg _))⟩


/-- All actual prescribed-unit vectors above the finite chart cores lie in one
compact subset of the fixed fibre separated from zero. In particular no choice
of a later kernel or a null-vector selector enters this subset. -/
theorem original_cutoff_unit_stress_compact (b₀ : Basis (Fin n) ℝ Model)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (chart : «ι»→M)
    (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    let cut (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inChart (i : «ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ K : Set Fibre,IsCompact K ∧ ∃ gap>0,(∀ v∈K,gap≤‖v‖) ∧
      ∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,∀ v : Fibre,
        let Q := (originalChartTensorEquiv tensor (inChart i hx)).symm v
        stressMetricForm g x Q Q=1 → v∈K := by
  intro cut inChart
  obtain ⟨lo,loPos,hi,hiPos,bounds⟩ := original_cutoff_stress_metric_bounds
    (atlas:=atlas) (g:=g) b₀ tensor chart charts
  let lower : ℝ := 1/max 1 hi
  let upper : ℝ := max 1 (1/lo)
  let K : Set Fibre := Metric.closedBall 0 upper ∩ {v | lower≤‖v‖}
  have capPos : (0:ℝ)<max 1 hi := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,(isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),
    lower,div_pos zero_lt_one capPos,fun _ h => h.2,?_⟩
  intro i x hx v Q unit
  have db := bounds i x hx v
  change lo*‖v‖^2≤stressMetricForm g x Q Q ∧ stressMetricForm g x Q Q≤hi*‖v‖^2 at db
  rw [unit] at db
  have vn := norm_nonneg v
  have up : ‖v‖≤upper := by
    by_cases h : ‖v‖≤1
    · exact h.trans (le_max_left _ _)
    · have square : ‖v‖≤‖v‖^2 := by
        rw [sq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge h) vn
      have scaled : ‖v‖*lo≤1 := by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left square loPos.le).trans db.1
      exact ((le_div_iff₀ loPos).2 scaled).trans (le_max_right _ _)
  have down : lower≤‖v‖ := by
    apply (div_le_iff₀ capPos).2
    by_cases h : 1≤‖v‖
    · calc
        (1:ℝ)≤‖v‖*1 := by simpa only [mul_one] using h
        _≤‖v‖*max 1 hi := mul_le_mul_of_nonneg_left (le_max_left _ _) vn
    · have square : ‖v‖^2≤‖v‖ := by
        rw [sq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_of_not_ge h) vn
      calc
        (1:ℝ)≤hi*‖v‖^2 := db.2
        _≤hi*‖v‖ := mul_le_mul_of_nonneg_left square hiPos.le
        _=‖v‖*hi := mul_comm _ _
        _≤‖v‖*max 1 hi := mul_le_mul_of_nonneg_left (le_max_right _ _) vn
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using up,down⟩

end MaterialStressBounds


section LocalActualKernel

variable {Fibre W X : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "MaterialTotal" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "MaterialTotalModel" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,SymmetricSquare (CriticalEmbedding.E n))

/-- The total-space lift of material chart coordinates, using the original
bundle trivialization and the chosen material tensor coordinates. -/
def localMaterialStress (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (p : Model×Fibre) : MaterialTotal :=
  (trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c).toOpenPartialHomeomorph.symm
    ((extChartAt IM c).symm p.1,
      (NativeStress.coordinateEquiv b₀).symm ((chartMaterialStressFrame tensor b₀ c).symm p.2))

theorem localMaterialStress_at (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (x : M) (hx : x∈(extChartAt IM c).source) (v : Fibre) :
    localMaterialStress b₀ c tensor (extChartAt IM c x,v)=
      TotalSpace.mk' (SymmetricSquare Model) x ((originalChartTensorEquiv tensor hx).symm v) := by
  let tr := trivializationAt (SymmetricSquare Model) (fun y : M => Old y) c
  let A := NativeStress.coordinateEquiv b₀
  let B₀ := chartMaterialStressFrame tensor b₀ c
  let Q := (originalChartTensorEquiv tensor hx).symm v
  let q₀ : MaterialTotal := TotalSpace.mk' (SymmetricSquare Model) x Q
  have source : q₀∈tr.source := tr.mem_source.mpr (by
    change x∈(chartAt Model c).source
    simpa only [extChartAt_source] using hx)
  have second : (tr q₀).2=A.symm (B₀.symm v) := by
    apply A.injective
    apply B₀.injective
    change nominalStressCoordinate b₀ c tensor q₀=B₀ (A (A.symm (B₀.symm v)))
    rw [A.apply_symm_apply,B₀.apply_symm_apply]
    exact (nominalStressCoordinate_at b₀ c tensor hx Q).trans ((originalChartTensorEquiv tensor hx).apply_symm_apply v)
  have inTr : (x,A.symm (B₀.symm v))=tr q₀ := Prod.ext (tr.coe_fst source).symm second.symm
  change tr.toOpenPartialHomeomorph.symm ((extChartAt IM c).symm ((extChartAt IM c) x),A.symm (B₀.symm v))=q₀
  rw [(extChartAt IM c).left_inv hx,inTr]
  exact tr.left_inv source

theorem localMaterialStress_smooth (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) :
    ContMDiffOn 𝓘(ℝ,Model×Fibre) MaterialTotalModel ∞ (localMaterialStress b₀ c tensor)
      ((extChartAt IM c).target ×ˢ (univ:Set Fibre)) := by
  let tr := trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
  let L := (NativeStress.coordinateEquiv b₀).symm.toContinuousLinearMap.comp
    (chartMaterialStressFrame tensor b₀ c).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Ω := (extChartAt IM c).target ×ˢ (univ:Set Fibre)
  have snd : ContDiff ℝ ∞ (fun p : Model×Fibre => L p.2) := L.contDiff.comp contDiff_snd
  have fst : ContMDiffOn 𝓘(ℝ,Model×Fibre) IM ∞ (fun p => (extChartAt IM c).symm p.1) Ω :=
    (contMDiffOn_extChartAt_symm c).comp contDiff_fst.contMDiff.contMDiffOn (fun _ h => h.1)
  have inTr (p : Model×Fibre) (hp : p∈Ω) : ((extChartAt IM c).symm p.1,L p.2)∈tr.target := by
    apply tr.mem_target.mpr
    change (extChartAt IM c).symm p.1∈(chartAt Model c).source
    simpa only [extChartAt_source] using (extChartAt IM c).map_target hp.1
  exact tr.contMDiffOn_symm.comp (fst.prodMk snd.contMDiff.contMDiffOn) inTr

private theorem localMaterialEnergy_smooth (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) :
    ContDiffOn ℝ ∞ (nominalChartEnergy b₀ c tensor g)
      ((extChartAt IM c).target ×ˢ (univ:Set Fibre)) := by
  let carrier := localMaterialStress b₀ c tensor
  let Ω := (extChartAt IM c).target ×ˢ (univ:Set Fibre)
  have lift := localMaterialStress_smooth b₀ c tensor
  have foot : ContMDiffOn 𝓘(ℝ,Model×Fibre) IM ∞ (fun p => (carrier p).proj) Ω :=
    fun p hp => (Bundle.contMDiffWithinAt_totalSpace.mp (lift p hp)).1
  have metric := (contMDiff_stressMetricCLM g).comp_contMDiffOn foot
  have value : ContMDiffOn 𝓘(ℝ,Model×Fibre) (ModelWithCorners.prod IM 𝓘(ℝ,ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ (E:=fun _ : M => ℝ) (carrier p).proj
        (stressMetricCLM g (carrier p).proj (carrier p).snd (carrier p).snd)) Ω :=
    metric.clm_bundle_apply₂ lift lift
  intro p hp
  exact ((Bundle.contMDiffWithinAt_totalSpace.mp (value p hp)).2).contDiffWithinAt

private theorem reached_onto_near (row : X→Fibre→L[ℝ]W) (U : Set X) (op : IsOpen U)
    (cont : ContinuousOn row U) (z₀ : X) (hz : z₀∈U) (onto : Surjective (row z₀)) :
    ∃ O : Set X,IsOpen O ∧ z₀∈O ∧ O⊆U ∧ ∀ z∈O,Surjective (row z) := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨j,right⟩ := (row z₀).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let T := j.toContinuousLinearMap
  let A (z : X) := (row z).comp T
  have cA : ContinuousOn A U := cont.clm_comp continuousOn_const
  have base : A z₀=1 := by
    ext y
    exact LinearMap.congr_fun right y
  let O := U ∩ A ⁻¹' {f : W→L[ℝ]W | IsUnit f}
  have opened : IsOpen O := cA.isOpen_inter_preimage op Units.isOpen
  refine ⟨O,opened,⟨hz,by change IsUnit (A z₀); rw [base]; exact isUnit_one⟩,fun _ h => h.1,?_⟩
  intro z h
  obtain ⟨u,hu⟩ := (show IsUnit (A z) from h.2)
  have inverse : (row z).comp (T.comp (Ring.inverse (A z)))=ContinuousLinearMap.id ℝ W := by
    change A z*Ring.inverse (A z)=1
    rw [←hu,Ring.inverse_unit,u.mul_inv]
  exact fun y => ⟨(T.comp (Ring.inverse (A z))) y,DFunLike.congr_fun inverse y⟩

/-- Through the prescribed unit vector of the actual row at the center, transport
a kernel stress of the same differentiability class as the row and the material
chart parameter. The last equality identifies the section in the original stress
bundle throughout the chosen neighborhood. -/
theorem actual_row_local_unit_section (b₀ : Basis (Fin n) ℝ Model) (c : M)
    (tensor : Fibre≃ₗ[ℝ] SymmetricSquare Model) (k : ℕ∞ω) (order : k≤∞)
    (U : Set X) (op : IsOpen U) (point : X→Model) (hp : ContDiffOn ℝ k point U)
    (inside : MapsTo point U (extChartAt IM c).target) (row : X→Fibre→L[ℝ]W) (hr : ContDiffOn ℝ k row U)
    (z₀ : X) (hz : z₀∈U) (onto : Surjective (row z₀)) (v₀ : Fibre) (hk : v₀∈(row z₀).ker)
    (unit : let x := (extChartAt IM c).symm (point z₀)
      let Q := (originalChartTensorEquiv tensor ((extChartAt IM c).map_target (inside hz))).symm v₀
      stressMetricForm g x Q Q=1) :
    ∃ O : Set X,IsOpen O ∧ z₀∈O ∧ ∃ sub : O⊆U,∃ v : X→Fibre,v z₀=v₀ ∧ ContDiffOn ℝ k v O ∧
      ∃ S : X→MaterialTotal,ContMDiffOn 𝓘(ℝ,X) MaterialTotalModel k S O ∧
        ∀ z,∀ ha : z∈O,
          let x := (extChartAt IM c).symm (point z)
          let Q := (originalChartTensorEquiv tensor ((extChartAt IM c).map_target (inside (sub ha)))).symm (v z)
          v z∈(row z).ker ∧ stressMetricForm g x Q Q=1 ∧ S z=TotalSpace.mk' (SymmetricSquare Model) x Q := by
  let chart := extChartAt IM c
  obtain ⟨Ω,opened,inΩ,subset,ontoNear⟩ := reached_onto_near row U op hr.continuousOn z₀ hz onto
  let p (z : X) := (row z).ker.starProjection v₀
  have sp : ContDiffOn ℝ k p Ω := (contDiffOn_kernel_starProjection row (hr.mono subset) ontoNear).clm_apply contDiffOn_const
  have fixed : p z₀=v₀ := (row z₀).ker.starProjection_mem_subspace_eq_self ⟨v₀,hk⟩
  let energy (z : X) := nominalChartEnergy b₀ c tensor g (point z,p z)
  have value (z : X) (v : Fibre) (h : z∈U) :
      nominalChartEnergy b₀ c tensor g (point z,v)=
        stressMetricForm g (chart.symm (point z))
          ((originalChartTensorEquiv tensor (chart.map_target (inside h))).symm v)
          ((originalChartTensorEquiv tensor (chart.map_target (inside h))).symm v) := by
    have hOrig := nominalChartEnergy_original b₀ c tensor g (chart.symm (point z)) (chart.map_target (inside h)) v
    dsimp only [chart] at hOrig ⊢
    rwa [(extChartAt IM c).right_inv (inside h)] at hOrig
  have se : ContDiffOn ℝ k energy Ω :=
    ((localMaterialEnergy_smooth (g:=g) b₀ c tensor).of_le order).comp ((hp.mono subset).prodMk sp)
      (fun _ h => ⟨inside (subset h),mem_univ _⟩)
  have eone : energy z₀=1 := by
    change nominalChartEnergy b₀ c tensor g (point z₀,p z₀)=1
    rw [fixed,value z₀ v₀ hz]
    exact unit
  let O := Ω ∩ energy ⁻¹' Ioi (0:ℝ)
  have openO : IsOpen O := se.continuousOn.isOpen_inter_preimage opened isOpen_Ioi
  have Osub : O⊆Ω := fun _ h => h.1
  have sub := Osub.trans subset
  have Pos (z : X) (h : z∈O) : 0<energy z := h.2
  let a (z : X) := (Real.sqrt (energy z))⁻¹
  let v (z : X) := a z • p z
  have sv : ContDiffOn ℝ k v O :=
    (((se.mono Osub).sqrt (fun z h => (Pos z h).ne')).inv (fun z h => (Real.sqrt_pos.2 (Pos z h)).ne')).smul
      (sp.mono Osub)
  let S (z : X) := localMaterialStress b₀ c tensor (point z,v z)
  have pair := (hp.mono sub).prodMk sv
  have lift : ContMDiffOn 𝓘(ℝ,X) MaterialTotalModel k S O :=
    ((localMaterialStress_smooth b₀ c tensor).of_le order).comp pair.contMDiffOn
      (fun _ h => ⟨inside (sub h),mem_univ _⟩)
  refine ⟨O,openO,⟨inΩ,by change 0<energy z₀; rw [eone]; exact zero_lt_one⟩,sub,v,?_,sv,S,lift,?_⟩
  · simp [v,a,eone,fixed]
  intro z haz x Q
  let hx : x∈chart.source := chart.map_target (inside (sub haz))
  let co := originalChartTensorEquiv tensor hx
  have pker : p z∈(row z).ker := (row z).ker.starProjection_apply_mem _
  have eqEnergy : energy z=stressMetricForm g x (co.symm (p z)) (co.symm (p z)) := value z _ (sub haz)
  have normEq : a z*a z*energy z=1 := by
    have hs := Real.sq_sqrt (Pos z haz).le
    dsimp only [a]
    field_simp [(Real.sqrt_pos.2 (Pos z haz)).ne'] <;> nlinarith [hs]
  refine ⟨(row z).ker.smul_mem _ pker,?_,?_⟩
  · change stressMetricCLM g x (co.symm (a z • p z)) (co.symm (a z • p z))=1
    rw [co.symm.map_smul]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a z*(a z*stressMetricForm g x (co.symm (p z)) (co.symm (p z)))=1
    rwa [←eqEnergy,←mul_assoc]
  · simpa only [S,x,chart,(extChartAt IM c).right_inv (inside (sub haz))] using localMaterialStress_at b₀ c tensor x hx (v z)

end LocalActualKernel

section SignedPhysicalMeans

open MeasureTheory Metric NewBatch06 GlobalEmbedding.Upgrade Correction.Phase1 GaussianPrimary
open scoped MeasureTheory ComplexOrder MatrixOrder

variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ} {h : ℕ}
  {N : NormalMeanChart Fibre h F e σ} {y : CriticalEmbedding.E n} {hy : y ∈ N.domain}
  {Ω : Type*} [MeasurableSpace Ω]

-- Check the transferred operator, Gaussian, and Haar declarations at their public names.
#print axioms nativeMaterialRaw_weighted_jets
#print axioms nativeMaterialRaw_norm
#print axioms jointPhysicalGaussianRaw_at_chart
#print axioms jointPhysicalGaussianRaw_tube
#print axioms jointPhysicalGaussianRaw_from_spatial_jet
#print axioms weighted_jet_precompose_contraction
#print axioms frozen_mean_joint_host_weighted
#print axioms jointPhysicalGaussianRaw_from_joint_jet
#print axioms weighted_spatial_operator_comp_price
#print axioms jointPhysicalHaarColumn_weighted_spatial_price
#print axioms frozen_mean_host_weighted_jets
#print axioms frozen_mean_host_weighted_of_jet
#print axioms jointPhysicalHaarColumn_from_spatial_jet
#print axioms jointPhysicalHaarColumn_from_spatial_row_frame
#print axioms frozen_mean_host_sub_norm_le
#print axioms jointPhysicalHaarColumn_frozen_oscillation
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices
#print axioms ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.physical_column_eq
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor_before_strength
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_signed_haar_floor
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_strength
#print axioms jointPhysicalHaarColumn_scale_smooth
#print axioms jointPhysicalHaarColumn_uniform_scale_tube
#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_angular_haar_norms
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_haar_prices_before_scale
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_haar_prices_before_scale
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_column_oscillation
#print axioms ReferenceOutputRoom.SamplingTemplate.joint_gaussian_prices_before_scale
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_gaussian_prices_before_scale
#print axioms normalizedMeanReaderLift_norm
#print axioms normalizedMeanGraphRead_norm
#print axioms normalizedMeanGraphRead_weighted_jets
#print axioms normalizedMeanGraphColumn_weighted_jets
#print axioms normalizedMeanGraphRead_oscillation
#print axioms normalizedMeanGraphColumn_oscillation

/-- The unit stress comparison pays for a coordinate covector through
the right input of the actual chart metric. The same physical column
and the same prescribed-unit stress are used on both sides. -/
theorem physical_menu_coordinate_floor
    (P₀ : PhysicalMeanMenu N y hy Ω) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (x : M) {c : M} (hx : x∈(extChartAt IM c).source)
    (margin U₀ G₀ K₀ : ℝ) (hm : 0<margin) (hU : 0<U₀) (hG : 0<G₀) (hK : 0<K₀)
    (metricPrice : ‖(N.metric y).toContinuousLinearMap‖≤K₀)
    (liftPrice : ∀ u,‖P₀.coordinates.symm u‖≤G₀*‖u‖)
    (unitPrice : ∀ q:Fibre,let Q:=(originalChartTensorEquiv tensor hx).symm q
        stressMetricForm g₀ x Q Q=1 → ‖q‖≤U₀)
    (physical : ∀ q:Fibre,q∈(N.row y).ker →
      let Q:=(originalChartTensorEquiv tensor hx).symm q
      stressMetricForm g₀ x Q Q=1 → ∃ j,margin≤P₀.column j q) :
    ∀ u:CriticalEmbedding.E P₀.dim,‖u‖=1 →
      ∃ j,margin/(K₀*G₀*U₀) ≤ inner ℝ (P₀.vector j) u := by
  intro u unitU
  have nu : u≠0 := by intro zero; simp only [zero,norm_zero] at unitU; norm_num at unitU
  obtain ⟨v,nv,dual⟩ := physical_right_kernel_read (hy:=hy) P₀.coordinates u nu
  let co := originalChartTensorEquiv tensor hx
  let a := (Real.sqrt (stressMetricForm g₀ x (co.symm (v:Fibre)) (co.symm (v:Fibre))))⁻¹
  obtain ⟨ha,ker,_,energy⟩ := actual_row_normalize_stress tensor g₀ x hx (N.row y)
    (v:Fibre) v.property (fun zero => nv (Subtype.ext zero))
  let q : Fibre := a • (v:Fibre)
  have uq : ‖q‖≤U₀ := unitPrice q energy
  let w := P₀.coordinates.symm u
  have wu : ‖(w:Fibre)‖≤G₀ := by
    change ‖w‖≤G₀
    simpa only [w,unitU,mul_one] using liftPrice u
  have readOne : N.metric y (w:Fibre) (v:Fibre)=1 := by
    rw [dual,show P₀.coordinates w=u from P₀.coordinates.apply_symm_apply u,
      real_inner_self_eq_norm_sq,unitU,one_pow]
  have readScale : N.metric y (w:Fibre) q=a := by
    change N.metric y (w:Fibre) (a • (v:Fibre))=a
    rw [map_smul,smul_eq_mul,readOne,mul_one]
  have scaleBound : a≤K₀*G₀*U₀ := calc
    a = ‖N.metric y (w:Fibre) q‖ := by rw [readScale,Real.norm_eq_abs,abs_of_pos ha]
    _ ≤ ‖N.metric y (w:Fibre)‖*‖q‖ := (N.metric y (w:Fibre)).le_opNorm q
    _ ≤ (K₀*G₀)*U₀ := by
      apply mul_le_mul _ uq (norm_nonneg q) (mul_nonneg hK.le hG.le)
      exact ((N.metric y).toContinuousLinearMap.le_opNorm (w:Fibre)).trans
        (mul_le_mul metricPrice wu (norm_nonneg _) hK.le)
  obtain ⟨j,good⟩ := physical q ker energy
  change margin≤P₀.column j (a • (v:Fibre)) at good
  rw [map_smul,smul_eq_mul] at good
  have positive : 0<P₀.column j v :=
    pos_of_mul_pos_right (hm.trans_le good) ha.le
  have value : inner ℝ (P₀.vector j) u=P₀.column j v := by
    change inner ℝ (P₀.coordinates (N.projectMean y hy (P₀.column j))) u=_
    rw [←dual,projected_mean_kernel_read]
  refine ⟨j,?_⟩
  rw [value,div_le_iff₀ (mul_pos (mul_pos hK hG) hU),mul_comm]
  exact good.trans (mul_le_mul_of_nonneg_right scaleBound positive.le)

/-- One positive coordinate margin works on every original cutoff core.
The numerical margin is chosen before the chart point, the realized
row, the moving graph and its finite list of actual physical columns. -/
theorem original_cutoff_coordinate_margin_all
    (b₀ : Basis (Fin n) ℝ Model) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (physicalMargin : ℝ) (hp : 0<physicalMargin) :
    let cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inside (i:«ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ γ>0,∀ (Ω₁:Type*) [MeasurableSpace Ω₁],∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,
      ∀ {h₁:ℕ} {F₁:M→CriticalEmbedding.E (criticalDim n)} {e₁:OpenPartialHomeomorph M Model}
        {σ₁:ℝ} (N₁:NormalMeanChart Fibre h₁ F₁ e₁ σ₁) (z:Model) (hz:z∈N₁.domain)
        (P₁:PhysicalMeanMenu N₁ z hz Ω₁), N₁.metric z=metric →
        (∀ u,‖P₁.coordinates.symm u‖≤2*‖u‖) →
        (∀ q:Fibre,q∈(N₁.row z).ker →
          let Q:=(originalChartTensorEquiv tensor (inside i hx)).symm q
          stressMetricForm g₀ x Q Q=1 → ∃ j,physicalMargin≤P₁.column j q) →
          ∀ u:CriticalEmbedding.E P₁.dim,‖u‖=1→∃ j,γ ≤ inner ℝ (P₁.vector j) u := by
  intro cut inside
  obtain ⟨S,kS,_,_,_,unit⟩ := original_cutoff_unit_stress_compact (atlas:=atlas)
    (g:=g₀) b₀ tensor chart charts
  obtain ⟨U,up⟩ := kS.bddAbove_image continuous_norm.continuousOn
  let cap := max 1 U
  let cost := max 1 ‖metric.toContinuousLinearMap‖
  have hc : 0<cap := zero_lt_one.trans_le (le_max_left _ _)
  have hm : 0<cost := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨physicalMargin/(cost*2*cap),div_pos hp (mul_pos (mul_pos hm (by norm_num)) hc),?_⟩
  intro Ω₁ measurable i x hx h₁ F₁ e₁ σ₁ N₁ z hz P₁ same coords pay
  refine physical_menu_coordinate_floor P₁ tensor g₀ x (inside i hx) physicalMargin
    cap 2 cost hp hc (by norm_num) hm ?_ coords ?_ pay
  · rw [same]
    exact le_max_right _ _
  · intro q Q hq
    exact (up ⟨q,unit i x hx q hq,rfl⟩).trans (le_max_right _ _)

theorem original_cutoff_coordinate_margin
    (b₀ : Basis (Fin n) ℝ Model) (tensor : Fibre≃ₗ[ℝ]SymmetricSquare Model)
    (g₀ : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (chart : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (physicalMargin : ℝ) (hp : 0<physicalMargin) :
    let cut (i:«ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
      simpa only [←charts i] using atlas.supportCutoff i
    let inside (i:«ι») := originalCutoffBody_source atlas chart i (cut i)
    ∃ γ>0,∀ i x,∀ hx : x∈originalCutoffBody atlas chart i,
      ∀ {h₁:ℕ} {F₁:M→CriticalEmbedding.E (criticalDim n)} {e₁:OpenPartialHomeomorph M Model}
        {σ₁:ℝ} (N₁:NormalMeanChart Fibre h₁ F₁ e₁ σ₁) (z:Model) (hz:z∈N₁.domain)
        (P₁:PhysicalMeanMenu N₁ z hz Ω), N₁.metric z=metric →
        (∀ u,‖P₁.coordinates.symm u‖≤2*‖u‖) →
        (∀ q:Fibre,q∈(N₁.row z).ker →
          let Q:=(originalChartTensorEquiv tensor (inside i hx)).symm q
          stressMetricForm g₀ x Q Q=1 → ∃ j,physicalMargin≤P₁.column j q) →
          ∀ u:CriticalEmbedding.E P₁.dim,‖u‖=1→∃ j,γ ≤ inner ℝ (P₁.vector j) u := by
  intro cut inside
  obtain ⟨γ,hγ,works⟩ := original_cutoff_coordinate_margin_all (atlas:=atlas) b₀ tensor g₀
    chart charts metric physicalMargin hp
  exact ⟨γ,hγ,works Ω⟩

#print axioms exists_normalized_mean_kernel_graph
#print axioms original_cutoff_coordinate_margin

/-- The reached normal mean uses that same explicit graph, with the
fixed center orthogonal projection and inclusion norm at most two. -/
theorem exists_normalized_mean_kernel_graph_quantitative
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain) :
    ∃ graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,
      graph.domain=N₀.domain∩{z | nativeKernelRowCost (N₀.row y₀) (N₀.onto y₀ atN) *
        ‖N₀.row z-N₀.row y₀‖<(1:ℝ)/4} ∧
      graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization
        (N₀.row y₀) (N₀.onto y₀ atN) (N₀.row z) :=
  exists_quantitative_normalized_kernel_graph N₀.row N₀.openDomain N₀.rowSmooth
    y₀ atN (N₀.onto y₀ atN)

#print axioms exists_normalized_mean_kernel_graph_quantitative

/-- The same full metric-row price already contains a genuine right
inverse and its value bound; no additional spectral premise is added. -/
theorem normalized_mean_kernel_cost_of_metric_price
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain)
    (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre) {J₀ : ℕ} {K₀ : ℝ}
    (paid : FullMetricRowJetPrice metric J₀ K₀ (N₀.row y₀)) :
    nativeKernelRowCost (N₀.row y₀) (N₀.onto y₀ atN)≤1+K₀ :=
  nativeKernelRowCost_le_of_rightInverse (N₀.row y₀) (N₀.onto y₀ atN)
    (metricRowRightInverse metric (N₀.row y₀)) paid.2.1 paid.2.2.1

/-- Construct the normalized graph on a prescribed spatial ball using
the original metric inverse fee and the actual first row derivative.
The ball is chosen before this construction and is the literal domain. -/
theorem exists_normalized_mean_kernel_graph_on_ball
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (atN : y₀∈N₀.domain)
    (metric : Fibre≃L[ℝ]StrongDual ℝ Fibre) {J₀ : ℕ} {K₀ s₀ w₀ R₀ : ℝ}
    (paid : FullMetricRowJetPrice metric J₀ K₀ (N₀.row y₀))
    (hs : 0<s₀) (hw : 0<w₀) (hR : 0≤R₀)
    (inside : Metric.closedBall y₀ s₀⊆N₀.domain)
    (first : ∀ z∈Metric.closedBall y₀ s₀,w₀*‖fderiv ℝ N₀.row z‖≤R₀)
    (small : (1+K₀)*R₀*s₀<w₀/4) :
    ∃ graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀,
      graph.domain=Metric.ball y₀ s₀ ∧ graph.domain⊆N₀.domain ∧
      graph.coordinates=(N₀.row y₀).ker.orthogonalProjectionOnto ∧
      (∀ z∈graph.domain,‖graph.inclusion z‖≤2) ∧
      ∀ z,graph.inclusion z=supportedKernelParametrization
        (N₀.row y₀) (N₀.onto y₀ atN) (N₀.row z) := by
  obtain ⟨old,domain,projected,bound,formula⟩ :=
    exists_normalized_mean_kernel_graph_quantitative N₀ y₀ atN
  have closedIncluded := quantitative_kernel_graph_closedBall_of_rightInverse
    N₀.row N₀.openDomain N₀.rowSmooth y₀ (N₀.onto y₀ atN) old domain
    (metricRowRightInverse metric (N₀.row y₀)) paid.2.1 paid.2.2.1
    hs.le hw hR inside first small
  have included : Metric.ball y₀ s₀⊆old.domain :=
    fun _ hz => closedIncluded (Metric.ball_subset_closedBall hz)
  let graph : KernelAtlasChart N₀.row (N₀.row y₀).ker y₀ :=
    {domain:=Metric.ball y₀ s₀,isOpen_domain:=Metric.isOpen_ball,
      center_mem:=Metric.mem_ball_self hs,inclusion:=old.inclusion,
      smooth_inclusion:=old.smooth_inclusion.mono included,coordinates:=old.coordinates,
      fiberEquiv:=fun z hz => old.fiberEquiv z (included hz),
      inclusion_eq:=fun z hz u => old.inclusion_eq z (included hz) u,
      coordinates_eq:=fun z hz u => old.coordinates_eq z (included hz) u}
  exact ⟨graph,rfl,fun _ hz => inside (Metric.ball_subset_closedBall hz),
    projected,fun z hz => bound z (included hz),formula⟩

#print axioms normalized_mean_kernel_cost_of_metric_price
#print axioms exists_normalized_mean_kernel_graph_on_ball


section OriginalFrameOscillation

open CriticalEmbedding.Convergence.Smoothing

/-- A genuine unweighted first spatial price pays the variation of the
same full frame on a prescribed ball. The fee is not divided by its
radius, and can be bought before the physical observation width. -/
theorem normal_mean_frame_oscillation
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) {s₀ R₀:ℝ} (hs:0≤s₀)
    (inside:Metric.closedBall y₀ s₀⊆N₀.domain)
    (paid:WeightedJetBound 1 ⟨1,by norm_num⟩
      (Metric.closedBall y₀ s₀) N₀.frame R₀) :
    ∀ z∈Metric.closedBall y₀ s₀,
      ‖N₀.frame z-N₀.frame y₀‖≤R₀*s₀ ∧
      ‖N₀.frame z‖≤‖N₀.frame y₀‖+R₀*s₀ := by
  have first (z:Model) (hz:z∈Metric.closedBall y₀ s₀) : ‖fderiv ℝ N₀.frame z‖≤R₀ := by
    simpa only [pow_one,one_mul,norm_iteratedFDeriv_one] using paid.2 1 le_rfl z hz
  intro z hz
  have raw:‖N₀.frame z-N₀.frame y₀‖≤R₀*‖z-y₀‖ :=
    (convex_closedBall y₀ s₀).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu=>(N₀.frameSmooth.contDiffAt (N₀.openDomain.mem_nhds (inside hu))).differentiableAt (by simp)) first (Metric.mem_closedBall_self hs) hz
  have distance:‖z-y₀‖≤s₀ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have changePrice:=raw.trans (mul_le_mul_of_nonneg_left distance paid.1)
  refine ⟨changePrice,?_⟩
  calc
    ‖N₀.frame z‖=‖(N₀.frame z-N₀.frame y₀)+N₀.frame y₀‖:=by rw [sub_add_cancel]
    _≤‖N₀.frame z-N₀.frame y₀‖+‖N₀.frame y₀‖:=norm_add_le _ _
    _≤R₀*s₀+‖N₀.frame y₀‖:=add_le_add changePrice le_rfl
    _=‖N₀.frame y₀‖+R₀*s₀:=add_comm _ _

theorem normal_mean_frame_small_on_ball
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) {s₀ R₀ η:ℝ} (hs:0≤s₀)
    (inside:Metric.closedBall y₀ s₀⊆N₀.domain)
    (paid:WeightedJetBound 1 ⟨1,by norm_num⟩
      (Metric.closedBall y₀ s₀) N₀.frame R₀)
    (atCenter:‖N₀.frame y₀‖≤1) (small:R₀*s₀≤η) :
    ∀ z∈Metric.closedBall y₀ s₀,‖N₀.frame z-N₀.frame y₀‖≤η ∧ ‖N₀.frame z‖≤1+η := by
  intro z hz
  obtain ⟨variation,value⟩:=normal_mean_frame_oscillation N₀ y₀ hs inside paid z hz
  exact ⟨variation.trans small,value.trans (add_le_add atCenter small)⟩

#print axioms normal_mean_frame_oscillation
#print axioms normal_mean_frame_small_on_ball

end OriginalFrameOscillation

end SignedPhysicalMeans

end RegisteredMetricUnitsCore

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
