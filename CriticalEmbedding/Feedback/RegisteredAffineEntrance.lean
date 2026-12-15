import CriticalEmbedding.Feedback.RegisteredPolarCenterPayment

/-! Calibrate the *actual* moving source at its registered point, then attach
the supplied force on the elected ball without changing the affine chart.
The rank-domain step is separated from the terminal development in
NativeMeasuredSmoothedShape (original chart construction, lines 3384–3799).
Here the row need only be differentiable at the realized point. -/

noncomputable section
open Set Function Filter Module Manifold Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology InnerProductSpace TensorProduct
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint CriticalEmbedding.Installation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.PolarGap
open Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget GlobalEmbedding.NormalPolar
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section RegisteredRank
variable {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

private theorem registered_gram_smooth (metric : S ≃L[ℝ] StrongDual ℝ S) :
    ContDiff ℝ ∞ (fun F : S →L[ℝ] W => metricRowGram metric F) :=
  contDiff_id.clm_comp ((contDiff_const (c:=metric.symm.toContinuousLinearMap)).clm_comp
    contDiff_metricRowTranspose)

private theorem registered_open_rank (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q:S, q ≠ 0 → 0 < metric q q) :
    IsOpen {F : S →L[ℝ] W | Surjective F} := by
  have same : {F : S →L[ℝ] W | Surjective F} =
      (fun F : S →L[ℝ] W => metricRowGram metric F) ⁻¹' {R | R.IsInvertible} := by
    ext F
    change Surjective F ↔ (metricRowGram metric F).IsInvertible
    exact ⟨metricRowGram_isInvertible metric positive F, fun h v =>
      ⟨metricRowRightInverse metric F v,h.self_apply_inverse v⟩⟩
  rw [same]
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (registered_gram_smooth metric).continuous

private theorem registered_inverse_germ (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q:S, q ≠ 0 → 0 < metric q q) (F : S →L[ℝ] W) (onto : Surjective F) :
    ContDiffAt ℝ ∞ (fun G : S →L[ℝ] W => metricRowRightInverse metric G) F := by
  have inverse : ContDiffAt ℝ ∞ (fun G : S →L[ℝ] W => (metricRowGram metric G).inverse) F :=
    (metricRowGram_isInvertible metric positive F onto).contDiffAt_map_inverse.comp
      F (registered_gram_smooth metric).contDiffAt
  exact (contDiffAt_const (c:=metric.symm.toContinuousLinearMap)).clm_comp
    (contDiff_metricRowTranspose.contDiffAt.clm_comp inverse)

end RegisteredRank

private theorem registered_linear_extension {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X→Y) (y : X) (reg : DifferentiableAt ℝ f y) :
    let jet := fun z : X => f y + fderiv ℝ f y (z-y)
    ContDiff ℝ ∞ jet ∧ jet y = f y ∧ HasFDerivAt jet (fderiv ℝ f y) y := by
  intro jet
  have diff : HasFDerivAt (fun z : X => z-y) (ContinuousLinearMap.id ℝ X) y := (hasFDerivAt_id y).sub_const y
  have derivative := (fderiv ℝ f y).hasFDerivAt.comp y diff
  refine ⟨contDiff_const.add ((fderiv ℝ f y).contDiff.comp (contDiff_id.sub contDiff_const)),?_,?_⟩
  · simp only [jet,sub_self,map_zero,add_zero]
  · simpa only [jet,Function.comp_def,ContinuousLinearMap.comp_id] using derivative.const_add (f y)

/-- Choose a smooth output change with the value and full first derivative of
the measured rows. All factors are computed from the given physical row at
the same point, including its variation transverse to the kernel. -/
private theorem register_first_jet {X E₀ Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (metric : E₀≃L[ℝ] StrongDual ℝ E₀) (positive : ∀ q:E₀,q≠0→0<metric q q)
    (ref measured : X→E₀→L[ℝ] Y) (y : X)
    (smooth : ContDiffAt ℝ ∞ ref y) (onto : Surjective (ref y))
    (reg : DifferentiableAt ℝ measured y) (base : ref y=measured y)
    (kernel : ∀ᶠ z in 𝓝 y,(ref z).ker≤(measured z).ker) :
    ∃ change : X→Y→L[ℝ] Y,ContDiff ℝ ∞ change ∧ change y=ContinuousLinearMap.id ℝ Y ∧
      (change y).comp (ref y)=measured y ∧
      fderiv ℝ (fun z => (change z).comp (ref z)) y=fderiv ℝ measured y ∧
      ∃ L : X→L[ℝ](Y→L[ℝ]Y),change=fun z=>ContinuousLinearMap.id ℝ Y+L (z-y) := by
  let R (z : X) := metricRowRightInverse metric (ref z)
  let T (z : X) := (measured z).comp (R z)
  have hs := (registered_inverse_germ metric positive (ref y) onto).comp y smooth
  have hR : DifferentiableAt ℝ R y := hs.differentiableAt (by simp)
  have hT : DifferentiableAt ℝ T y := reg.clm_comp hR
  have surj : ∀ᶠ z in 𝓝 y,Surjective (ref z) :=
    smooth.continuousAt.eventually ((registered_open_rank metric positive).mem_nhds onto)
  have eq : (fun z => (T z).comp (ref z)) =ᶠ[𝓝 y] measured := by
    filter_upwards [surj,kernel] with z h k
    have right := metricRowRightInverse_rightInverse metric positive (ref z) h
    apply ContinuousLinearMap.ext
    intro q
    have mem : q-R z (ref z q)∈(ref z).ker := by
      change ref z (q-R z (ref z q))=0
      rw [map_sub,right,sub_self]
    have zero := k mem
    change measured z (q-R z (ref z q))=0 at zero
    exact (sub_eq_zero.mp ((map_sub (measured z) q _).symm.trans zero)).symm
  let change (z : X) := T y+fderiv ℝ T y (z-y)
  obtain ⟨hc,hval,hd⟩ := registered_linear_extension T y hT
  have same : T y=ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro w
    change measured y (R y w)=w
    rw [←base]
    exact metricRowRightInverse_rightInverse metric positive (ref y) onto w
  have href := (smooth.differentiableAt (by simp)).hasFDerivAt
  have hd₁ := hd.clm_comp href
  have hd₂ := hT.hasFDerivAt.clm_comp href
  refine ⟨change,hc,hval.trans same,?_,?_,fderiv ℝ T y,?_⟩
  · exact (congrArg (fun h : Y→L[ℝ] Y => h.comp (ref y)) hval).trans eq.eq_of_nhds
  · calc
      fderiv ℝ (fun z => (change z).comp (ref z)) y
          = fderiv ℝ (fun z => (T z).comp (ref z)) y := by
            rw [hd₁.fderiv,hd₂.fderiv,sub_self,map_zero,add_zero]
      _ = fderiv ℝ measured y := eq.fderiv_eq

  · funext z
    change T y+fderiv ℝ T y (z-y)=_
    rw [same]


variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {qFrame : ℕ}
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame

variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

private theorem registered_product_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : Fibre→L[ℝ] W) (equal : ∀ s t : Model,
      A (tensor.symm (symmetricSquareProduct Model s t))=B (tensor.symm (symmetricSquareProduct Model s t))) : A=B := by
  let a := A.toLinearMap.comp tensor.symm.toLinearMap
  let b := B.toLinearMap.comp tensor.symm.toLinearMap
  have eq : a.comp (symmetricSquareQuotient Model)=b.comp (symmetricSquareQuotient Model) :=
    TensorProduct.ext' equal
  have desc : a=b := by
    apply LinearMap.ext
    intro t
    induction t using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun eq t
  apply ContinuousLinearMap.ext
  intro t
  have at_t := DFunLike.congr_fun desc (tensor t)
  change A (tensor.symm (tensor t))=B (tensor.symm (tensor t)) at at_t
  simpa only [tensor.symm_apply_apply] using at_t

private theorem registered_frame_injective (F : Model→Target) (σ : ℝ)
    (frame : Model→ObsOut→L[ℝ] Target) (row : Model→Fibre→L[ℝ] ObsOut) (z : Model)
    (shape : PhysicalRowReading tensor σ F frame (fun _=>ContinuousLinearMap.id ℝ ObsOut) row z)
    (onto : Surjective (row z)) : Injective (frame z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let l := InnerProductSpace.toDual ℝ ObsOut v
  have annihilates : l.comp (row z)=0 := by
    apply registered_product_ext tensor
    intro a b
    change inner ℝ v (row z (tensor.symm (symmetricSquareProduct Model a b)))=0
    rw [shape,ContinuousLinearMap.comp_id,real_inner_smul_right,(frame z).adjoint_inner_right,hv,inner_zero_left,mul_zero]
  obtain ⟨t,ht⟩ := onto v
  have zt := congrArg (fun m : Fibre→L[ℝ] ℝ => m t) annihilates
  change inner ℝ v (row z t)=0 at zt
  rw [ht] at zt
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp zt

private theorem registered_frame_kernel (F : Model→Target) (σ : ℝ)
    (ref actual : Model→ObsOut→L[ℝ] Target) (row src : Model→Fibre→L[ℝ] ObsOut) (z : Model)
    (href : PhysicalRowReading tensor σ F ref (fun _=>ContinuousLinearMap.id ℝ ObsOut) row z)
    (hsrc : PhysicalRowReading tensor σ F actual (fun _=>ContinuousLinearMap.id ℝ ObsOut) src z)
    (spans : ∀ v : ObsOut,actual z v∈(ref z).range) : (row z).ker≤(src z).ker := by
  intro t ht
  change row z t=0 at ht
  change src z t=0
  apply ext_inner_left ℝ
  intro v
  obtain ⟨u,hu⟩ := spans v
  change ref z u = actual z v at hu
  let l := InnerProductSpace.toDual ℝ ObsOut v
  let k := InnerProductSpace.toDual ℝ ObsOut u
  have eq : l.comp (src z)=k.comp (row z) := by
    apply registered_product_ext tensor
    intro a b
    change inner ℝ v (src z (tensor.symm (symmetricSquareProduct Model a b)))=
      inner ℝ u (row z (tensor.symm (symmetricSquareProduct Model a b)))
    rw [hsrc,href,ContinuousLinearMap.comp_id,ContinuousLinearMap.comp_id,
      real_inner_smul_right,real_inner_smul_right,(actual z).adjoint_inner_right,
      (ref z).adjoint_inner_right,hu]
  have read := congrArg (fun A : Fibre→L[ℝ] ℝ => A t) eq
  change inner ℝ v (src z t)=inner ℝ u (row z t) at read
  simpa only [ht,inner_zero_right] using read

/-- Build the rank locus before choosing an affordable forcing collar.
The same calibrated affine chart admits every subsequently valid collar. -/
theorem registered_affine_entrance
    (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre,q≠0→0<metric q q)
    (F : M→Target) (e : OpenPartialHomeomorph M Model)
    (σ : ℝ) (y : Model) (hy : y∈e.target)
    (dim : finrank ℝ Target=finrank ℝ Model+finrank ℝ ObsOut)
    (hF : ContDiffOn ℝ ∞ (F ∘ (e.symm : Model→M)) e.target)
    (imm : ∀ z∈e.target,Injective (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (actual : Model→ObsOut→L[ℝ] Target) (measured : Model→Fibre→L[ℝ] ObsOut)
    (normal : ∀ z∈e.target,∀ v,actual z v∈firstJetNormal (fderiv ℝ (F ∘ (e.symm : Model→M)) z))
    (reading : ∀ z∈e.target,PhysicalRowReading tensor σ (F ∘ (e.symm : Model→M)) actual
      (fun _=>ContinuousLinearMap.id ℝ ObsOut) measured z)
    (onto : Surjective (measured y)) (reg : DifferentiableAt ℝ measured y) :
    ∃ N : NormalMeanChart Fibre qFrame F e σ,
      N.domain=e.target∩{z | Surjective (N.row z)} ∧
      AffineMeasuredShapeChart tensor F e σ y actual N ∧
      y∈N.domain ∧ N.stress=tensor ∧ N.metric=(fun _=>metric) ∧
      N.row y=measured y ∧ fderiv ℝ N.row y=fderiv ℝ measured y := by
  classical
  let O := e.target
  have opened : IsOpen O := e.open_target
  have rankOpen : IsOpen {B : Fibre →L[ℝ] ObsOut | Surjective B} :=
    registered_open_rank metric positive
  let F₁ := F ∘ (e.symm : Model→M)
  let N (z : Model) := firstJetNormal (fderiv ℝ F₁ z)
  let ref (z : Model) : ObsOut→L[ℝ] Target := (N z).starProjection.comp (actual y)
  let id₀ := fun _ : Model => ContinuousLinearMap.id ℝ ObsOut
  let R := physicalMaterialShapeRow tensor σ F₁ ref id₀
  have hRef : ContDiffOn ℝ ∞ ref O := (prepaid_normal_projector_smooth F₁ opened hF imm).clm_comp contDiffOn_const
  have refNormal (z : Model) (a : ObsOut) : ref z a∈N z := (N z).starProjection_apply_mem _
  have hR : ContDiffOn ℝ ∞ R O := prepaid_physical_shape_row_smooth tensor σ F₁ opened hF ref hRef
    (fun z _ a => refNormal z a)
  have readR (z : Model) (hz : z∈O) : PhysicalRowReading tensor σ F₁ ref id₀ R z :=
    physicalMaterialShapeRow_read tensor σ F₁ ref id₀ (hF.contDiffAt (opened.mem_nhds hz))
  have sameFrame : ref y=actual y := ContinuousLinearMap.ext fun a =>
    Submodule.starProjection_eq_self_iff.mpr (normal y hy a)
  have base : R y=measured y := by
    apply registered_product_ext tensor
    intro u v
    rw [readR y hy,reading y hy,sameFrame]
  have sur : Surjective (R y) := by rw [base]; exact onto
  have sy := hR.contDiffAt (opened.mem_nhds hy)
  have surNear : ∀ᶠ z in 𝓝 y,Surjective (R z) :=
    sy.continuousAt.eventually (rankOpen.mem_nhds sur)
  have kernels : ∀ᶠ z in 𝓝 y,(R z).ker≤(measured z).ker := by
    filter_upwards [opened.mem_nhds hy,surNear] with z hz hr
    have inj := registered_frame_injective tensor F₁ σ ref R z (readR z hz) hr
    have nd : finrank ℝ (N z)=finrank ℝ ObsOut := by
      have turn := (fderiv ℝ F₁ z).range.finrank_add_finrank_orthogonal
      have tangent := LinearMap.finrank_range_of_inj (f:=(fderiv ℝ F₁ z).toLinearMap) (imm z hz)
      change finrank ℝ (fderiv ℝ F₁ z).range+finrank ℝ (N z)=finrank ℝ Target at turn
      rw [tangent,dim] at turn
      exact Nat.add_left_cancel turn
    have image : (ref z).range=N z := Submodule.eq_of_le_of_finrank_le
      (by rintro _ ⟨a,rfl⟩; exact refNormal z a)
      (nd.trans (LinearMap.finrank_range_of_inj (f:=(ref z).toLinearMap) inj).symm).le
    apply registered_frame_kernel tensor F₁ σ ref actual R measured z (readR z hz) (reading z hz)
    intro a
    rw [image]
    exact normal z hz a
  obtain ⟨T,hT,_,values,jets,L,affine⟩ := register_first_jet metric positive R measured y
    sy sur reg base kernels
  let row (z : Model) := (T z).comp (R z)
  let frame (z : Model) := (ref z).comp (T z).adjoint
  let adj : (ObsOut→L[ℝ] ObsOut) ≃ₗᵢ[ℝ] (ObsOut→L[ℝ] ObsOut) := ContinuousLinearMap.adjoint
  have sr : ContDiffOn ℝ ∞ row O := hT.contDiffOn.clm_comp hR
  have sf : ContDiffOn ℝ ∞ frame O :=
    hRef.clm_comp (adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hT).contDiffOn
  let V:=O∩{z | Surjective (row z)}
  have openV:IsOpen V:=sr.continuousOn.isOpen_inter_preimage opened
    rankOpen
  have atV:y∈V:=⟨hy,by change Surjective (row y);rw [show row y=measured y from values];exact onto⟩
  have inO:V⊆O:=inter_subset_left
  let record : NormalMeanChart Fibre qFrame F e σ := {
    domain := V
    openDomain := openV
    inside := inO
    support := ∅
    compact := isCompact_empty
    buffered := empty_subset _
    stress := tensor
    metric := fun _=>metric
    row := row
    frame := frame
    forcing := fun _ => 0
    metricSmooth := contDiffOn_const
    rowSmooth := sr.mono inO
    frameSmooth := sf.mono inO
    forcingSmooth := contDiffOn_const
    positive := fun _ _ => positive
    onto := fun _ hz => hz.2
    vanishes := fun _ _ _ => rfl
    normal := fun z _ b => refNormal z _
    shape := by
      intro z hz a b
      change T z (R z (tensor.symm (symmetricSquareProduct Model a b)))=
        σ⁻¹ • (frame z).adjoint (nativeSecondFormArray F₁ z a b)
      rw [readR z (inO hz),ContinuousLinearMap.comp_id,map_smul]
      simp only [frame,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply] }
  have chart : AffineMeasuredShapeChart tensor F e σ y actual record := by
    refine ⟨L,?_,?_⟩
    · funext z
      change (T z).comp (R z)=_
      rw [affine]
    · funext z
      change (ref z).comp (T z).adjoint=_
      rw [affine]
  exact ⟨record,rfl,chart,atV,rfl,rfl,values,jets⟩

/-- The outer ball is exactly the ball priced by the registered affine
estimate at twice the requested multiplier.  The new force agrees on
neighbourhoods of all points of the *closed* inner ball. -/
theorem registered_affine_ball_force
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre qFrame F e σ)
    (y : Model) (t : ℝ) (ht : 0<t) (inside : Metric.closedBall y (2*t) ⊆ N.domain)
    (force : Model → StrongDual ℝ Fibre) (smooth : ContDiffOn ℝ ∞ force N.domain) :
    ∃ W : NormalMeanChart Fibre qFrame F e σ,
      W.domain=N.domain ∧ W.stress=N.stress ∧ W.metric=N.metric ∧ W.row=N.row ∧
      W.frame=N.frame ∧ ∀ z∈Metric.closedBall y t, W.forcing=ᶠ[𝓝 z] force := by
  let bump : ContDiffBump y := ⟨3*t/2,2*t,by linarith,by linarith⟩
  let W : NormalMeanChart Fibre qFrame F e σ := { N with
    support := tsupport bump
    compact := bump.hasCompactSupport
    buffered := by rw [bump.tsupport_eq]; exact inside
    forcing := fun z => bump z • force z
    forcingSmooth := bump.contDiff.contDiffOn.smul smooth
    vanishes := by
      intro z _ off
      have zero : bump z=0 := by
        by_contra nz
        exact off (subset_tsupport bump nz)
      rw [zero,zero_smul] }
  refine ⟨W,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro z hz
  have core : z ∈ Metric.ball y bump.rIn :=
    Metric.closedBall_subset_ball (by dsimp [bump]; linarith) hz
  filter_upwards [bump.eventuallyEq_one_of_mem_ball core] with x hx
  change bump x • force x=force x
  rw [show bump x=1 from hx,one_smul]

/-- Pay the microscopic affine chart in the moving terminal frame.
The reserve and jet constant are selected before the manifold, window,
displacement, and failed state.  The radius does not enter calibration:
the supplied force is attached once the outer ball is proved admissible. -/
theorem registered_affine_paid_entrance
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ q:Fibre, q ≠ 0 → 0 < metric q q)
    (A δ : ℝ) (hδ : 0 < δ) (J : ℕ) :
    ∃ K > (0:ℝ),
    ∀ {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace Model M₁]
      [IsManifold 𝓘(ℝ,Model) ∞ M₁] {d : ℕ}
      {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
      (stress : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
      (w : Window Reg La Do Co n d (criticalDim n)) (frame : OldFrame n (criticalDim n) qFrame)
      (f₀ f₁ : Model → Target) (y : Model),
    1 ≤ w.C →
    LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) →
    (∀ i:Fin qFrame, frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) →
    fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y →
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let strength := terminalHeldStrength frame w.C
    let actual := fun z => (moved z).comp (strength z)
    let field := physicalMaterialShapeRow stress w.μ f₁ moved strength
    ∀ (old : Fibre →L[ℝ] ObsOut) (fast : Model →L[ℝ] Fibre →L[ℝ] ObsOut),
      ‖old‖ ≤ A → ‖fast‖ ≤ A →
      (∀ B : Fibre →L[ℝ] ObsOut, ‖B-old‖ ≤ δ → Surjective B) →
      dist (field y,fderiv ℝ field y) (old,fast) ≤ δ/2 →
      fderiv ℝ field y ≠ 0 →
    ∀ (F : M₁ → Target) (e : OpenPartialHomeomorph M₁ Model) (s : ℝ) (offset : Target),
      0 < s → y∈e.target → finrank ℝ Target=finrank ℝ Model+finrank ℝ ObsOut →
      ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ F →
      (∀ x,Injective (mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,Target) F x)) →
      e∈IsManifold.maximalAtlas 𝓘(ℝ,Model) ∞ M₁ →
      (∀ z, f₁ z = s⁻¹ • F (e.symm z)-offset) →
    ∃ N : NormalMeanChart Fibre qFrame F e (s*w.μ),
      N.domain=e.target ∩ {z | Surjective (N.row z)} ∧
      y ∈ N.domain ∧ N.stress = stress ∧ N.metric=(fun _=>metric) ∧
      N.row y = field y ∧ fderiv ℝ N.row y = fderiv ℝ field y ∧
      AffineMeasuredShapeChart stress F e (s*w.μ) y actual N ∧
      ‖actual y‖ ≤ 1 ∧ ‖N.frame y‖ ≤ 1 ∧ FullMetricRowJetPrice metric J K (N.row y) ∧
      ‖N.row y‖ ≤ δ/2+A ∧ ‖fderiv ℝ N.row y‖ ≤ δ/2+A ∧
      ∀ t:ℝ, 0<t → Metric.closedBall y (2*t) ⊆ N.domain →
      ∀ force : Model → StrongDual ℝ Fibre, ContDiffOn ℝ ∞ force N.domain →
      ∃ W : NormalMeanChart Fibre qFrame F e (s*w.μ),
        W.domain=N.domain ∧ W.stress=N.stress ∧ W.metric=N.metric ∧ W.row=N.row ∧
        W.frame=N.frame ∧ ∀ z∈Metric.closedBall y t, W.forcing=ᶠ[𝓝 z] force := by
  obtain ⟨K,hK,pay⟩ := registered_polar_center_payment (n:=n) (k:=qFrame) metric positive A δ hδ J
  refine ⟨K,hK,?_⟩
  intro M₁ _ _ _ d Reg La Do Co _ _ _ stress w frame f₀ f₁ y one image cut middle
    moved strength actual field old fast cap₀ cap₁ rank close nz F e s offset hs hy dim smooth imm atlas centered
  obtain ⟨hF,inj⟩ := prepaid_physical_chart_immersion F smooth imm e atlas
  let G := F ∘ (e.symm : Model→M₁)
  have property := prepaid_scaled_terminal_shape_reading stress e.open_target G f₁ hF s hs w.μ
    offset centered moved strength
  have normal (z : Model) (hz : z∈e.target) (u : ObsOut) :
      actual z u ∈ firstJetNormal (fderiv ℝ G z) := by
    rw [←(property z hz).1]
    change actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ z)).starProjection (firstJetNormal (fderiv ℝ f₀ z)).starProjection
      (terminalCarrierFrame w frame z (strength z u))∈_
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have onto : Surjective (field y) := by
    apply rank
    have v : dist (field y) old ≤ δ/2 := (le_max_left _ (dist (fderiv ℝ field y) fast)).trans close
    rw [dist_eq_norm] at v
    exact v.trans (half_le_self hδ.le)
  have reg : DifferentiableAt ℝ field y := by
    by_contra notDiff
    exact nz (fderiv_zero_of_not_differentiableAt notDiff)
  obtain ⟨N,domain,chart,atN,tensorEq,met,val,first⟩ := registered_affine_entrance stress
    metric positive F e (s*w.μ) y hy dim hF inj actual field normal
    (fun z hz => (property z hz).2) onto reg
  obtain ⟨_,unit,norm,center,value,speed⟩ := pay stress w frame f₀ f₁ y one image cut middle
    old fast cap₀ cap₁ rank close F e (s*w.μ) N hy domain val first chart
  exact ⟨N,domain,atN,tensorEq,met,val,first,chart,unit,norm,center,value,speed,
    registered_affine_ball_force N y⟩

#print axioms registered_affine_paid_entrance
#print axioms registered_affine_entrance
#print axioms registered_affine_ball_force
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
