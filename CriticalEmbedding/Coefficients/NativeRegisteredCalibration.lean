import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-!
# A normal chart at a signed observation of the installed pair

The Gram matrix tests the first derivative of the moving rows.  Nearby,
the columns projected from the center span the full normal space.  The
same shape readings then give kernel inclusion before the first-order
calibration, without differentiating the polar frame.
-/

noncomputable section
open Set Function Filter Bundle Manifold IsManifold Matrix Module
open GlobalEmbedding.Paper CriticalEmbedding.Phase1 GlobalEmbedding.Offline
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients.Continuation GlobalEmbedding.Upgrade

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance (priority := 2100) registeredFormSeminorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n qFrame : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
  (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

open scoped ComplexOrder MatrixOrder in
/-- The second column table of a physical sample detects differentiability
of the particular row used in the phase test. -/
theorem registered_measured_differentiable
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (coords : Basis (Fin n) ℝ Model)
    (field : Model → Fibre →L[ℝ] ObsOut) (y : Model) (a : StrongDual ℝ Model)
    (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre) :
    let pair := nativePhysicalPair tensor metric coords (field y) (fderiv ℝ field y) a right left
    (phaseRowGram pair.1 pair.2).PosDef → DifferentiableAt ℝ field y := by
  intro pair gram
  by_contra hd
  have dz := fderiv_zero_of_not_differentiableAt hd
  let tab (i : Fin 2) := (fullShapeJetTable tensor metric coords
    (field y,fderiv ℝ field y) a (right i) left).2
  have zero (i : Fin 2) : tab i = 0 := by
    funext l k
    change metricRowCoefficient metric (field y) (mixedStressCovector tensor a (right i))
      (fderiv ℝ field y (coords l) (left k)) = 0
    simp only [dz,ContinuousLinearMap.zero_apply,map_zero]
  have second : pair.2 = 0 := by
    change columnsOfRealImag (Fintype.linearCombination ℝ tab (Pi.single 0 1))
      (Fintype.linearCombination ℝ tab (Pi.single 1 1)) = 0
    simp only [Fintype.linearCombination_apply_single,one_smul,zero] <;> rfl
  have eq : phaseRowGram pair.1 pair.2 = 0 := by rw [second]; simp [phaseRowGram]
  rw [eq] at gram
  exact (lt_irrefl (0:ℂ)) (gram.diag_pos (i:=(0 : Fin 2)))

/-- Two columns with the same physical vector test every tensor identically.
This is used both to detect a zero column and to transport a kernel element. -/
private theorem registered_column_inner (F : Model → Target) (σ : ℝ) (z : Model)
    (first second : Model → ObsOut →L[ℝ] Target)
    (row src : Model → Fibre →L[ℝ] ObsOut)
    (href : PhysicalRowReading tensor σ F first (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut) row z)
    (hsrc : PhysicalRowReading tensor σ F second (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut) src z)
    (v u : ObsOut) (same : first z v = second z u) (t : Fibre) :
    inner ℝ v (row z t) = inner ℝ u (src z t) := by
  let f := ((InnerProductSpace.toDual ℝ ObsOut v).comp (row z)).toLinearMap.comp tensor.symm.toLinearMap
  let g := ((InnerProductSpace.toDual ℝ ObsOut u).comp (src z)).toLinearMap.comp tensor.symm.toLinearMap
  have equal : f.comp (symmetricSquareQuotient Model) = g.comp (symmetricSquareQuotient Model) := by
    apply TensorProduct.ext'
    intro a b
    change inner ℝ v (row z (tensor.symm (symmetricSquareProduct Model a b))) =
      inner ℝ u (src z (tensor.symm (symmetricSquareProduct Model a b)))
    rw [href,hsrc,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_id,
      real_inner_smul_right,real_inner_smul_right,(first z).adjoint_inner_right,
      (second z).adjoint_inner_right,same]
  have all (x : SymmetricSquare Model) : f x = g x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact DFunLike.congr_fun equal x
  have result := all (tensor t)
  change inner ℝ v (row z (tensor.symm (tensor t))) =
    inner ℝ u (src z (tensor.symm (tensor t))) at result
  simpa only [tensor.symm_apply_apply] using result

/-- Pointwise version at every nearby point of full frozen rank. -/
theorem registered_normal_row_kernel (F : Model → Target) (σ : ℝ) (z : Model)
    (dim : finrank ℝ Target = finrank ℝ Model + finrank ℝ ObsOut)
    (immersive : Injective (fderiv ℝ F z))
    (ref actual : Model → ObsOut →L[ℝ] Target)
    (row src : Model → Fibre →L[ℝ] ObsOut)
    (inRef : ∀ v, ref z v ∈ firstJetNormal (fderiv ℝ F z))
    (inActual : ∀ v, actual z v ∈ firstJetNormal (fderiv ℝ F z))
    (href : PhysicalRowReading tensor σ F ref (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut) row z)
    (hsrc : PhysicalRowReading tensor σ F actual (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut) src z)
    (onto : Surjective (row z)) :
    (ref z).range = firstJetNormal (fderiv ℝ F z) ∧ (row z).ker ≤ (src z).ker := by
  have inj : Injective (ref z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨t,ht⟩ := onto v
    have same : ref z v = ref z 0 := hv.trans (map_zero _).symm
    have orth := registered_column_inner tensor F σ z ref ref row row href href v 0 same t
    rw [ht,inner_zero_left] at orth
    exact (inner_self_eq_zero (𝕜:=ℝ)).mp orth
  let normal := firstJetNormal (fderiv ℝ F z)
  have dimensions : finrank ℝ normal = finrank ℝ ObsOut := by
    have sum := (fderiv ℝ F z).range.finrank_add_finrank_orthogonal
    have tangent := LinearMap.finrank_range_of_inj (f:=(fderiv ℝ F z).toLinearMap) immersive
    change finrank ℝ (fderiv ℝ F z).range + finrank ℝ normal = finrank ℝ Target at sum
    rw [tangent,dim] at sum
    exact Nat.add_left_cancel sum
  have full : (ref z).range = normal := Submodule.eq_of_le_of_finrank_le
    (by rintro _ ⟨v,rfl⟩; exact inRef v)
    (dimensions.trans (LinearMap.finrank_range_of_inj (f:=(ref z).toLinearMap) inj).symm).le
  refine ⟨full,?_⟩
  intro t ht
  change row z t = 0 at ht
  change src z t = 0
  apply ext_inner_left ℝ
  intro v
  have member : actual z v ∈ (ref z).range := by rw [full]; exact inActual v
  obtain ⟨u,hu⟩ := member
  have eq := registered_column_inner tensor F σ z actual ref src row hsrc href v u hu.symm t
  simpa only [ht,inner_zero_right] using eq

/-- The first derivative of the exact output change determines the affine
matrix. The moving row itself only needs differentiability at the center. -/
private theorem registered_calibrating_change {X E₀ Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (metric : E₀ ≃L[ℝ] StrongDual ℝ E₀) (positive : ∀ q : E₀, q ≠ 0 → 0 < metric q q)
    (ref measured : X → E₀ →L[ℝ] Y) (y : X)
    (smooth : ContDiffAt ℝ ∞ ref y) (onto : Surjective (ref y))
    (reg : DifferentiableAt ℝ measured y) (base : ref y = measured y)
    (kernel : ∀ᶠ z in 𝓝 y, (ref z).ker ≤ (measured z).ker) :
    ∃ L : X →L[ℝ] (Y →L[ℝ] Y),
      let B := fun z ↦ ContinuousLinearMap.id ℝ Y + L (z-y)
      (B y).comp (ref y) = measured y ∧
        fderiv ℝ (fun z ↦ (B z).comp (ref z)) y = fderiv ℝ measured y := by
  let R (z : X) := metricRowRightInverse metric (ref z)
  let T (z : X) := (measured z).comp (R z)
  have hs := (metricRowRightInverse_smooth metric positive (ref y) onto).comp y smooth
  have hR : DifferentiableAt ℝ R y := hs.differentiableAt (by simp)
  have hT : DifferentiableAt ℝ T y := reg.clm_comp hR
  have surj : ∀ᶠ z in 𝓝 y, Surjective (ref z) :=
    smooth.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds onto)
  have eq : (fun z ↦ (T z).comp (ref z)) =ᶠ[𝓝 y] measured := by
    filter_upwards [surj,kernel] with z h k
    have right := metricRowRightInverse_rightInverse metric positive (ref z) h
    apply ContinuousLinearMap.ext
    intro q
    have mem : q-R z (ref z q) ∈ (ref z).ker := by
      change ref z (q-R z (ref z q)) = 0
      rw [map_sub,right,sub_self]
    have zero := k mem
    change measured z (q-R z (ref z q)) = 0 at zero
    exact (sub_eq_zero.mp ((map_sub (measured z) q _).symm.trans zero)).symm
  have same : T y = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro w
    change measured y (R y w) = w
    rw [←base]
    exact metricRowRightInverse_rightInverse metric positive (ref y) onto w
  let L := fderiv ℝ T y
  refine ⟨L,?_⟩
  intro B
  have value : B y = T y := by simp only [B,sub_self,map_zero,add_zero,same]
  have shift : HasFDerivAt (fun z : X ↦ z-y) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const y
  have jet : HasFDerivAt B L y := by
    simpa only [B,Function.comp_def,ContinuousLinearMap.comp_id] using
      (L.hasFDerivAt.comp y shift).const_add (ContinuousLinearMap.id ℝ Y)
  have href := (smooth.differentiableAt (by simp)).hasFDerivAt
  refine ⟨(congrArg (fun h : Y →L[ℝ] Y ↦ h.comp (ref y)) value).trans eq.eq_of_nhds,?_⟩
  calc
    _ = fderiv ℝ (fun z ↦ (T z).comp (ref z)) y := by
      rw [(jet.clm_comp href).fderiv,(hT.hasFDerivAt.clm_comp href).fderiv,value]
    _ = fderiv ℝ measured y := eq.fderiv_eq

private theorem registered_forcing_radius (y : Model) (t : ℝ) (ht : 0 < t) (V : Set Model)
    (opened : IsOpen V) (member : y ∈ V) :
    ∃ d > (0:ℝ), Metric.closedBall y (2*d) ⊆ V ∧
      (Metric.closedBall y (2*t) ⊆ V → d = t) := by
  by_cases inside : Metric.closedBall y (2*t) ⊆ V
  · exact ⟨t,ht,inside,fun _ ↦ rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp opened y member
  exact ⟨r/3,by positivity,(Metric.closedBall_subset_ball (show 2*(r/3)<r by linarith)).trans sub,
    fun proof ↦ (inside proof).elim⟩

/-- Calibrate on the chart target. The support enters a small full-rank
neighborhood. Smoothness of the row and frame holds on the entire target,
so later estimates can prove membership in the domain of a larger disk. -/
theorem registered_normal_chart_at_measurement
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q : Fibre, q ≠ 0 → 0 < metric q q)
    (F : M → Target) (e : OpenPartialHomeomorph M Model) (σ : ℝ)
    (y : Model) (hy : y ∈ e.target) (dim : finrank ℝ Target = finrank ℝ Model + finrank ℝ ObsOut)
    (hF : ContDiffOn ℝ ∞ (F ∘ (e.symm : Model → M)) e.target)
    (imm : ∀ z ∈ e.target, Injective (fderiv ℝ (F ∘ (e.symm : Model → M)) z))
    (actual : Model → ObsOut →L[ℝ] Target) (measured : Model → Fibre →L[ℝ] ObsOut)
    (normal : ∀ z ∈ e.target, ∀ v, actual z v ∈ firstJetNormal (fderiv ℝ (F ∘ (e.symm : Model → M)) z))
    (reading : ∀ z ∈ e.target, PhysicalRowReading tensor σ (F ∘ (e.symm : Model → M)) actual
      (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut) measured z)
    (onto : Surjective (measured y)) (reg : DifferentiableAt ℝ measured y)
    (forcing : Model → StrongDual ℝ Fibre) (hforcing : ContDiffOn ℝ ∞ forcing e.target)
    (t : ℝ) (ht : 0 < t) :
    ∃ N : NormalMeanChart Fibre qFrame F e σ,
      N.domain = e.target ∩ {z | Surjective (N.row z)} ∧
      AffineMeasuredShapeChart tensor F e σ y (fun _ ↦ actual y) N ∧
      y ∈ N.domain ∧ N.stress = tensor ∧ N.metric = (fun _ ↦ metric) ∧
      N.row y = measured y ∧ fderiv ℝ N.row y = fderiv ℝ measured y ∧
      N.frame y = actual y ∧ N.forcing =ᶠ[𝓝 y] forcing ∧
      ContDiffOn ℝ ∞ N.row e.target ∧ ContDiffOn ℝ ∞ N.frame e.target ∧
      (Metric.closedBall y (2*t) ⊆ N.domain →
        ∀ z ∈ Metric.closedBall y t, N.forcing =ᶠ[𝓝 z] forcing) := by
  let G := F ∘ (e.symm : Model → M)
  let ref (z : Model) := (firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  let id₀ := fun _ : Model ↦ ContinuousLinearMap.id ℝ ObsOut
  let R := physicalMaterialShapeRow tensor σ G ref id₀
  have hRef : ContDiffOn ℝ ∞ ref e.target :=
    (prepaid_normal_projector_smooth G e.open_target hF imm).clm_comp contDiffOn_const
  have refNormal (z : Model) (a : ObsOut) : ref z a ∈ firstJetNormal (fderiv ℝ G z) :=
    (firstJetNormal (fderiv ℝ G z)).starProjection_apply_mem _
  have hR : ContDiffOn ℝ ∞ R e.target :=
    prepaid_physical_shape_row_smooth tensor σ G e.open_target hF ref hRef (fun z _ ↦ refNormal z)
  have readR (z : Model) (hz : z ∈ e.target) : PhysicalRowReading tensor σ G ref id₀ R z :=
    physicalMaterialShapeRow_read tensor σ G ref id₀ (hF.contDiffAt (e.open_target.mem_nhds hz))
  have same : ref y = actual y := ContinuousLinearMap.ext fun a ↦
    Submodule.starProjection_eq_self_iff.mpr (normal y hy a)
  have measuredRef : PhysicalRowReading tensor σ G ref id₀ measured y := by
    intro v w
    rw [reading y hy,same]
  have base : R y = measured y := (measuredRef.eq_material
    (hF.contDiffAt (e.open_target.mem_nhds hy))).symm
  have sur : Surjective (R y) := by rw [base]; exact onto
  have sy := hR.contDiffAt (e.open_target.mem_nhds hy)
  have surNear : ∀ᶠ z in 𝓝 y, Surjective (R z) :=
    sy.continuousAt.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds sur)
  have kernels : ∀ᶠ z in 𝓝 y, (R z).ker ≤ (measured z).ker := by
    filter_upwards [e.open_target.mem_nhds hy,surNear] with z hz full
    exact (registered_normal_row_kernel tensor G σ z dim (imm z hz) ref actual R measured
      (refNormal z) (normal z hz) (readR z hz) (reading z hz) full).2
  obtain ⟨L,values,jets⟩ := registered_calibrating_change metric positive R measured y sy sur reg base kernels
  let T := fun z ↦ ContinuousLinearMap.id ℝ ObsOut+L (z-y)
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  let row (z : Model) := (T z).comp (R z)
  let frame (z : Model) := (ref z).comp (T z).adjoint
  let adj : (ObsOut →L[ℝ] ObsOut) ≃ₗᵢ[ℝ] (ObsOut →L[ℝ] ObsOut) := ContinuousLinearMap.adjoint
  have sr : ContDiffOn ℝ ∞ row e.target := hT.contDiffOn.clm_comp hR
  have sf : ContDiffOn ℝ ∞ frame e.target :=
    hRef.clm_comp (adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hT).contDiffOn
  let V := e.target ∩ {z | Surjective (row z)}
  have openV : IsOpen V := sr.continuousOn.isOpen_inter_preimage e.open_target
    CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have atV : y ∈ V := ⟨hy,by change Surjective (row y); rw [show row y=measured y from values]; exact onto⟩
  have inO : V ⊆ e.target := inter_subset_left
  obtain ⟨d,hd,sub,licensed⟩ := registered_forcing_radius y t ht V openV atV
  let bump : ContDiffBump y := ⟨3*d/2,2*d,by positivity,by linarith⟩
  let record : NormalMeanChart Fibre qFrame F e σ := {
    domain := V
    openDomain := openV
    inside := inO
    support := tsupport bump
    compact := bump.hasCompactSupport
    buffered := by
      rw [bump.tsupport_eq]
      exact sub
    stress := tensor
    metric := fun _ ↦ metric
    row := row
    frame := frame
    forcing := fun z ↦ bump z • forcing z
    metricSmooth := contDiffOn_const
    rowSmooth := sr.mono inO
    frameSmooth := sf.mono inO
    forcingSmooth := bump.contDiff.contDiffOn.smul (hforcing.mono inO)
    positive := fun _ _ ↦ positive
    onto := fun _ hz ↦ hz.2
    vanishes := fun z _ off ↦ by
      have zero : bump z = 0 := by
        by_contra nz
        exact off (subset_tsupport bump nz)
      rw [zero,zero_smul]
    normal := fun z _ b ↦ refNormal z ((T z).adjoint b)
    shape := by
      intro z hz a b
      change T z (R z (tensor.symm (symmetricSquareProduct Model a b))) =
        σ⁻¹ • (frame z).adjoint (nativeSecondFormArray G z a b)
      rw [readR z (inO hz),ContinuousLinearMap.comp_id,map_smul]
      simp only [frame,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply] }
  have affine : AffineMeasuredShapeChart tensor F e σ y (fun _ ↦ actual y) record := ⟨L,rfl,rfl⟩
  refine ⟨record,rfl,affine,atV,rfl,rfl,values,jets,?_,?_,sr,sf,?_⟩
  · change (ref y).comp (T y).adjoint = actual y
    simp only [T,sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id,same]
  · filter_upwards [bump.eventuallyEq_one] with z hz
    change bump z • forcing z = forcing z
    rw [show bump z = 1 from hz,one_smul]
  · intro fits z hz
    have full := licensed fits
    have room : z ∈ Metric.ball y bump.rIn := (Metric.mem_closedBall.mp hz).trans_lt
      (by dsimp only [bump]; linarith only [ht,full])
    filter_upwards [bump.eventuallyEq_one_of_mem_ball room] with p hp
    change bump p • forcing p = forcing p
    rw [show bump p = 1 from hp,one_smul]

private local instance (priority := 2300) registeredDualNorm {d : ℕ} :
    NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2300) registeredDualSpace {d : ℕ} :
    NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] ℝ) := inferInstance

private local instance (priority := 2300) registeredChartFormNorm {d : ℕ} :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E d)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2300) registeredChartFormSpace {d : ℕ} :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E d)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] ℝ))

open scoped ComplexOrder MatrixOrder in
/-- The old carrier, the centered position, and the incoming tensor all
refer to the very same installation. The only phase input used to check
differentiability is the Gram of the measured row and its own derivative. -/
theorem registered_calibrated_pair {idx : Type*} [Fintype idx]
    (atlas : BufferedScalarAtlas idx n M) (c : idx → Model) (s : Scale) (unit : (s:ℝ) ≤ 1)
    (block : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (F : M → Target)
    (μ L a guard : ℝ) (stage order : ℕ) (state : State)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (source : PhysicalCorrectionOrderAt atlas c s block g F μ L a guard stage order state)
    (dim : finrank ℝ Target = finrank ℝ Model + finrank ℝ ObsOut)
    (coords : Basis (Fin n) ℝ Model) (i : idx) (y : Model) (t : ℝ) (ht : 0 < t)
    (original : Model → ObsOut →L[ℝ] Target) (strength : Model → ObsOut →L[ℝ] ObsOut) :
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s unit
    let e := native.chart i
    let w := state.width*state.amplitude^(block stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let pair := smoothedCorrectionPair (block stage).grade w native.part native.chart
      native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : Model → M)) (c i) s
    let moved := carrierTransportedFrame prior fn original
    let U := (moved y).comp (strength y)
    let row := physicalMaterialShapeRow tensor μ fn moved strength
    let forcing := integerFeedbackStressRead tensor ∘ chartTensorField e pair.2.val
    let metric := (InnerProductSpace.toDual ℝ Fibre).toContinuousLinearEquiv
    y ∈ e.target → Surjective (row y) →
    ∀ (angle : StrongDual ℝ Model) (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre),
    let phase := nativePhysicalPair tensor metric coords (row y) (fderiv ℝ row y) angle right left
    (phaseRowGram phase.1 phase.2).PosDef →
    ∃ N : NormalMeanChart Fibre qFrame Fbar e σ,
      N.domain = e.target ∩ {z | Surjective (N.row z)} ∧
      AffineMeasuredShapeChart tensor Fbar e σ y (fun _ ↦ U) N ∧
      y ∈ N.domain ∧ N.stress = tensor ∧ N.metric = (fun _ ↦ metric) ∧
      N.row y = row y ∧ fderiv ℝ N.row y = fderiv ℝ row y ∧ N.frame y = U ∧
      N.forcing =ᶠ[𝓝 y] forcing ∧ ContDiffOn ℝ ∞ forcing e.target ∧
      ContDiffOn ℝ ∞ N.row e.target ∧ ContDiffOn ℝ ∞ N.frame e.target ∧
      (Metric.closedBall y (2*t) ⊆ N.domain →
        ∀ z ∈ Metric.closedBall y t, N.forcing =ᶠ[𝓝 z] forcing) := by
  intro native e w σ current demand pair Fbar prior fn moved U row forcing metric
    hy onto angle right left phase gram
  have positive : ∀ q : Fibre, q ≠ 0 → 0 < metric q q :=
    fun _ nz ↦ real_inner_self_pos.mpr nz
  have reg := registered_measured_differentiable tensor metric coords row y angle right left gram
  have facts := source.native_source unit
  obtain ⟨hs,imm⟩ := prepaid_physical_chart_immersion Fbar facts.1 facts.2.1 e (native.maximal i)
  let G := Fbar ∘ (e.symm : Model → M)
  let off := (s:ℝ)⁻¹ • Fbar ((atlas.chart i).symm (c i))
  have centered (z : Model) : fn z = (s:ℝ)⁻¹ • G z-off := smul_sub (s:ℝ)⁻¹ _ _
  have property := prepaid_scaled_terminal_shape_reading tensor e.open_target G fn hs s
    s.property μ off centered moved strength
  let combined (z : Model) := (moved z).comp (strength z)
  have normal (z : Model) (hz : z ∈ e.target) (v : ObsOut) :
      combined z v ∈ firstJetNormal (fderiv ℝ G z) := by
    rw [←(property z hz).1]
    change actualPolarOperator (firstJetNormal (fderiv ℝ fn z)).starProjection
      (firstJetNormal (fderiv ℝ prior z)).starProjection (original z (strength z v)) ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have inputSmooth : ContMDiff IM 𝓘(ℝ,Target) ∞ current :=
    smooth.add (contMDiff_const_rescale state.position state.smooth σ)
  have input := incoming_tensor_total_contMDiff g current inputSmooth state.positive.ne' demand
    (originalTransferDemand_spec g current σ state.amplitude state.positive)
  have output := (smoothedCorrectionPair_spec (block stage).grade w native.part native.chart
    native.maximal native.subordinate native.cutoff (fun j ↦ (native.regular j).1)
    (fun j ↦ (native.regular j).2.1) (fun j ↦ (native.regular j).2.2)
    state.position state.smooth demand input).2.2.2
  have paid : ContDiffOn ℝ ∞ forcing e.target :=
    (integerFeedbackStressRead tensor).contDiff.comp_contDiffOn
      (chartTensorField_contDiffOn e (native.maximal i) pair.2.val output)
  obtain ⟨N,domain,affine,inside,stress,metricEq,atY,jet,frame,germ,rest⟩ :=
    registered_normal_chart_at_measurement tensor metric positive Fbar e σ y hy dim
      hs imm combined row normal (fun z hz ↦ (property z hz).2) onto reg forcing paid t ht
  exact ⟨N,domain,affine,inside,stress,metricEq,atY,jet,frame,germ,paid,rest⟩

#print axioms registered_measured_differentiable
#print axioms registered_normal_row_kernel
#print axioms registered_normal_chart_at_measurement
#print axioms registered_calibrated_pair

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
