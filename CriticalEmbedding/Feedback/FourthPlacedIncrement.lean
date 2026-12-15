import CriticalEmbedding.Feedback.FourthDisplacedRows
import CriticalEmbedding.Convergence.PhysicalMixedChartSources
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Reading the single physical increment in every observer

Construct the inverse on the genuine normal frames. The only local
reindexing needed to turn a global normal displacement into a family
of readings is on the observation side; no new global patch is created.
-/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal Topology

namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
namespace FourthPolarization

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)


variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {k : ℕ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
local notation "V" => CriticalEmbedding.E k
variable (N : NormalMeanChart (n:=n) S k F e σ)

/-- The observer's frame need not be orthonormal. Its adjoint is
surjective because the full shape row is onto and pure symmetric
products span the stress space. -/
theorem normal_frame_onto {z : X} (hz : z ∈ N.domain) :
    Function.Surjective (N.frame z).adjoint := by
  let U := (N.frame z).adjoint.toLinearMap.range
  let q := U.mkQ.comp ((N.row z).toLinearMap.comp N.stress.symm.toLinearMap)
  have h : q.comp (symmetricSquareQuotient X) = 0 := by
    apply TensorProduct.ext'
    intro a b
    change U.mkQ (N.row z (N.stress.symm (symmetricSquareProduct X a b))) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rw [N.shape z hz a b]
    exact U.smul_mem _ ⟨_,rfl⟩
  have desc (p : SymmetricSquare X) : q p = 0 := by
    induction p using Submodule.Quotient.induction_on with
    | _ p => exact DFunLike.congr_fun h p
  intro v
  obtain ⟨p,hp⟩ := N.onto z hz v
  have kill := desc (N.stress p)
  change U.mkQ (N.row z (N.stress.symm (N.stress p))) = 0 at kill
  rw [N.stress.symm_apply_apply,hp,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at kill
  exact kill

/-- Apply the smooth metric inverse to the adjoint, not to a square
restriction with unproved full rank. -/
theorem normal_frame_retraction :
    ∃ J : X → Y →L[ℝ] V, ContDiffOn ℝ ∞ J N.domain ∧
      ∀ z ∈ N.domain, ∀ v, J z (N.frame z v) = v := by
  let A := fun z ↦ (N.frame z).adjoint
  let H := (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv
  let R := fun z ↦ metricRowRightInverse H (A z)
  let adj : (V →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] V) :=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ) (E:=V) (F:=Y)).toContinuousLinearEquiv.toContinuousLinearMap
  have positive (v : Y) (nonzero : v ≠ 0) : 0 < H v v := by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr nonzero)
  have smooth : ContDiffOn ℝ ∞ A N.domain := adj.contDiff.comp_contDiffOn N.frameSmooth
  have met : ContDiffOn ℝ ∞ (fun _ : X ↦ H.toContinuousLinearMap) N.domain := contDiffOn_const
  have inv : ContDiffOn ℝ ∞ R N.domain :=
    (contMDiffOn_metricRowRightInverse (fun _ ↦ H) A met.contMDiffOn smooth.contMDiffOn
      (fun _ _ ↦ positive) (fun _ h ↦ normal_frame_onto N h)).contDiffOn
  refine ⟨fun z ↦ (R z).adjoint,adj.contDiff.comp_contDiffOn inv,?_⟩
  intro z hz v
  apply ext_inner_left ℝ
  intro w
  have h : A z (R z w) = w :=
    metricRowRightInverse_rightInverse H positive (A z) (normal_frame_onto N hz) w
  change (N.frame z).adjoint (R z w) = w at h
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,h]

set_option maxHeartbeats 1400000 in
/-- A locally normal displacement has a literal reading on a full
observer neighbourhood.  The smooth cut is attached to the witness
chart only, and equals one on the entire comparison neighbourhood. -/
theorem observer_reading (he : e ∈ maximalAtlas IM ∞ M)
    (P : QuarticMeanField n M) {z : X} (hz : z ∈ N.domain)
    (span : ∀ y ∈ N.domain, ∃ v, N.frame y v = P.field (e.symm y)) :
    ∃ (O : Set X) (f : X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
      NormalMeanReading F e σ P O f := by
  obtain ⟨J,smooth,left⟩ := normal_frame_retraction N
  obtain ⟨r,pos,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (N.openDomain.mem_nhds hz)
  let χ : ContDiffBump z := ⟨r/2,r,half_pos pos,half_lt_self pos⟩
  let O := Metric.ball z χ.rIn
  have incl : O ⊆ N.domain := fun _ hy ↦ inside
    (Metric.closedBall_subset_closedBall χ.rIn_lt_rOut.le (Metric.ball_subset_closedBall hy))
  let α := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
  let a := fun y : X ↦ α (J y (P.field (e.symm y)))
  let ξ := fun y : X ↦ ((-2:ℝ)*χ y) • a y
  have reg : ContDiffOn ℝ ∞ (fun y ↦ P.field (e.symm y)) N.domain :=
    (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.mono N.inside
  have sξ : ContDiffOn ℝ ∞ ξ N.domain :=
    (contDiffOn_const.mul χ.contDiff.contDiffOn).smul
      (α.contDiff.comp_contDiffOn (smooth.clm_apply reg))
  let chart : NormalMeanChart S k F e σ :=
    { N with
      support := Metric.closedBall z r
      compact := isCompact_closedBall z r
      buffered := inside
      forcing := fun y ↦ (ξ y).comp (N.row y)
      forcingSmooth := sξ.clm_comp N.rowSmooth
      vanishes := by
        intro y _ off
        have h : χ y = 0 := χ.zero_of_le_dist (lt_of_not_ge (show ¬dist y z ≤ r from off)).le
        simp [ξ,h] }
  refine ⟨O,(fun u v y ↦ chart.forcing y (chart.stress.symm (symmetricSquareProduct X u v))),
    Metric.isOpen_ball,Metric.mem_ball_self χ.rIn_pos,NormalMeanReading.active chart incl ?_ ?_⟩
  · intro y hy
    have right : metricRowCoefficient (N.metric y) (N.row y) ((ξ y).comp (N.row y)) = ξ y := by
      ext w
      exact congrArg (ξ y) (metricRowRightInverse_rightInverse (N.metric y)
        (N.positive y (incl hy)) (N.row y) (N.onto y (incl hy)) w)
    have hχ : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have coeff : chart.coefficient y = a y := by
      change (-1/2:ℝ) • metricRowCoefficient (N.metric y) (N.row y) ((ξ y).comp (N.row y)) = a y
      rw [right]
      dsimp only [ξ]
      rw [hχ,smul_smul]
      norm_num
    change P.field (e.symm y) = N.frame y ((InnerProductSpace.toDual ℝ V).symm (chart.coefficient y))
    rw [coeff]
    change P.field (e.symm y) = N.frame y ((InnerProductSpace.toDual ℝ V).symm
      ((InnerProductSpace.toDual ℝ V) (J y (P.field (e.symm y)))))
    obtain ⟨v,hv⟩ := span y (incl hy)
    rw [← hv,left y (incl hy)]
    simp
  · intro y _ q hq
    change (N.row y) q = 0 at hq
    change ξ y (N.row y q) = 0
    rw [hq,map_zero]

/-- In the critical codimension the range hypothesis on a normal
field is automatic. No common frame is prescribed between observers. -/
theorem full_frame (dim : n+k = criticalDim n) {y : X} (hy : y ∈ N.domain)
    (regular : Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) y)) :
    (N.frame y).toLinearMap.range =
      (fderiv ℝ (F ∘ (e.symm : X → M)) y).toLinearMap.rangeᗮ := by
  obtain ⟨J,_,left⟩ := normal_frame_retraction N
  have inj : Function.Injective (N.frame y).toLinearMap := Function.LeftInverse.injective
    (show Function.LeftInverse (J y) (N.frame y).toLinearMap from left y hy)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    exact N.normal y hy v
  · have hj : Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) y).toLinearMap := regular
    rw [LinearMap.finrank_range_of_inj inj]
    have count := ((fderiv ℝ (F ∘ (e.symm : X → M)) y).toLinearMap.range).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj hj] at count
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + _ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (criticalDim n))) at count
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at count
    change _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))
    rw [finrank_euclideanSpace_fin]
    omega

/-- Transfer orthogonality of a single installed position to any
observer.  The Jacobian acts on both the source chart differential
and its test direction, rather than on the displacement. -/
theorem normal_in_observer (he : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM IY ∞ F) (P : QuarticMeanField n M)
    (supported : tsupport P.field ⊆ e.symm '' N.support)
    (placed : ∀ y ∈ N.domain, P.field ∘ (e.symm : X → M) =ᶠ[𝓝 y] N.position)
    (d : OpenPartialHomeomorph M X) (hd : d ∈ maximalAtlas IM ∞ M) (z : X) (hz : z ∈ d.target) :
    P.field (d.symm z) ∈ (fderiv ℝ (F ∘ (d.symm : X → M)) z).toLinearMap.rangeᗮ := by
  by_cases live : P.field (d.symm z) = 0
  · rw [live]
    exact Submodule.zero_mem _
  obtain ⟨y,hy,eq⟩ := supported (subset_tsupport _ live)
  have mem := N.buffered hy
  have target := N.inside mem
  have within : d.symm z ∈ e.source := by rw [← eq]; exact e.map_target target
  let R := (e : M → X) ∘ (d.symm : X → M)
  have point : R z = y := by change e (d.symm z) = y; rw [← eq,e.right_inv target]
  have placedY : P.field (e.symm y) = N.position y := (placed y mem).eq_of_nhds
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v,rfl⟩
  have transport : fderiv ℝ (F ∘ (d.symm : X → M)) z v =
      fderiv ℝ (F ∘ (e.symm : X → M)) y (fderiv ℝ R z v) := by
    rw [fderiv_chart_repr_apply F d hd hz (smooth.contMDiffAt.mdifferentiableAt (by simp)) v,
      fderiv_chart_repr_apply F e he target (smooth.contMDiffAt.mdifferentiableAt (by simp)) (fderiv ℝ R z v)]
    have tr : weightChartVelocity d F z v = weightChartVelocity e F (R z) (fderiv ℝ R z v) :=
      weightChartVelocity_chart_transition e d he hd F z v hz within
    rw [point] at tr
    exact tr
  change inner ℝ (fderiv ℝ (F ∘ (d.symm : X → M)) z v) (P.field (d.symm z)) = 0
  rw [transport,← eq,placedY]
  have base : N.position y ∈ (fderiv ℝ (F ∘ (e.symm : X → M)) y).toLinearMap.rangeᗮ :=
    N.normal y mem _
  exact (Submodule.mem_orthogonal _ _).mp base _ ⟨fderiv ℝ R z v,rfl⟩


section Pulse
open Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


private abbrev pulseMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pulseMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pulseMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] pulseMapNorm pulseMapSeminorm pulseMapSpace

private abbrev pulseMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pulseMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := pulseMapNorm A B
  infer_instance

attribute [local instance 2300] pulseMapOpNorm pulseMapTopology

private abbrev pulseDualSeminorm (SpaceV : Type*) [NormedAddCommGroup SpaceV] [NormedSpace ℝ SpaceV] :
    SeminormedAddCommGroup (StrongDual ℝ SpaceV) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := SpaceV) (F := ℝ)

attribute [local instance 2400] pulseDualSeminorm

private abbrev pulseFormNorm (SpaceV : Type*) [NormedAddCommGroup SpaceV] [NormedSpace ℝ SpaceV] :
    NormedAddCommGroup (ChartForm SpaceV) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := SpaceV) (F := StrongDual ℝ SpaceV)

private abbrev pulseFormSeminorm (SpaceV : Type*) [NormedAddCommGroup SpaceV] [NormedSpace ℝ SpaceV] :
    SeminormedAddCommGroup (ChartForm SpaceV) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := SpaceV) (F := StrongDual ℝ SpaceV)

attribute [local instance 2400] pulseFormNorm pulseFormSeminorm

private abbrev pulseFormSpace (SpaceV : Type*) [NormedAddCommGroup SpaceV] [NormedSpace ℝ SpaceV] :
    NormedSpace ℝ (ChartForm SpaceV) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := SpaceV) (F := StrongDual ℝ SpaceV)

attribute [local instance 2400] pulseFormSpace

private abbrev pulseStressReaderNorm (SpaceV S : Type*) [NormedAddCommGroup SpaceV] [NormedSpace ℝ SpaceV]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm SpaceV →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm SpaceV) (F := StrongDual ℝ S)

attribute [local instance 2400] pulseStressReaderNorm

private abbrev pulseGramTargetTopology (n : ℕ) :
    TopologicalSpace ((E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n)) :=
  pulseMapTopology (E n →L[ℝ] E (criticalDim n)) (ChartForm (E n))

attribute [local instance 2400] pulseGramTargetTopology

private def gramReader {n : ℕ} :
    (E n →L[ℝ] E (criticalDim n)) →L[ℝ] (E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n) :=
  (LinearMap.mk₂ ℝ (fun (A B : E n →L[ℝ] E (criticalDim n)) ↦
    (innerSL ℝ (E := E (criticalDim n))).bilinearComp A B)
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_left])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_left])
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_right])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_right])).toContinuousBilinearMap

/-- The full Gram, not just its zero Fourier coefficient. -/
def gramStress (W : QuarticWeight n M) (y : X) : StrongDual ℝ S :=
  let A := fderiv ℝ (W.field ∘ (e.symm : X → M)) y
  integerFeedbackStressRead N.stress (gramReader A A)

private theorem gramStress_contDiff (he : e ∈ maximalAtlas IM ∞ M) (W : QuarticWeight n M) :
    ContDiffOn ℝ ∞ (gramStress N W) N.domain := by
  have reg : ContMDiff IM IY ∞ W.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0
  have hA := ((contDiffOn_infty_iff_fderiv_of_isOpen N.openDomain).mp
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.mono N.inside)).2
  letI : NormedAddCommGroup ((X →L[ℝ] Y) →L[ℝ] ChartForm X) :=
    pulseMapNorm (X →L[ℝ] Y) (ChartForm X)
  letI : NormedSpace ℝ ((X →L[ℝ] Y) →L[ℝ] ChartForm X) :=
    pulseMapSpace (X →L[ℝ] Y) (ChartForm X)
  exact (integerFeedbackStressRead N.stress).contDiff.comp_contDiffOn
    (((gramReader (n:=n)).contDiff.comp_contDiffOn hA).clm_apply hA)

theorem gramStress_apply (he : e ∈ maximalAtlas IM ∞ M) (W : QuarticWeight n M)
    {y : X} (hy : y ∈ N.domain) (u v : X) :
    gramStress N W y (N.stress.symm (symmetricSquareProduct X u v)) =
      inner ℝ (weightChartVelocity e W.field y u) (weightChartVelocity e W.field y v) := by
  have reg : ContMDiff IM IY ∞ W.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0
  let A := fderiv ℝ (W.field ∘ (e.symm : X → M)) y
  have hv (w : X) : A w = weightChartVelocity e W.field y w :=
    fderiv_chart_repr_apply W.field e he (N.inside hy)
      (reg.contMDiffAt.mdifferentiableAt (by simp)) w
  change integerFeedbackStressRead N.stress (gramReader A A) _ = _
  rw [integerFeedbackStressRead_product]
  change (inner ℝ (A u) (A v) + inner ℝ (A v) (A u))/2 = _
  rw [show inner ℝ (A v) (A u) = inner ℝ (A u) (A v) from real_inner_comm _ _]
  simp only [hv]
  ring

def pulseChart (he : e ∈ maximalAtlas IM ∞ M) (A B : QuarticWeight n M)
    (χ : X → ℝ) (smooth : ContDiffOn ℝ ∞ χ N.domain)
    (off : ∀ y ∈ N.domain, y ∉ N.support → χ y = 0) : NormalMeanChart S k F e σ :=
  { N with
    forcing := fun y ↦ χ y • (gramStress N A y - gramStress N B y)
    forcingSmooth := smooth.smul
      ((gramStress_contDiff N he A).sub (gramStress_contDiff N he B))
    vanishes := by intro y hy gone; rw [off y hy gone,zero_smul] }

variable {idx : Type v} {κ : Type*} [DecidableEq κ]

theorem observed_delta
    (L : MixedPhysicalSite κ idx n M) (A B : MixedPhysicalWeight κ n M)
    (b : idx) (z u v : X) :
    let Q := mixedChartSelection L.demand A A A L.phase L.wavelength 0
    let Q' := mixedChartSelection L.demand B B B L.phase L.wavelength 0
    let g := fun W : M → Y ↦ inner ℝ (weightChartVelocity (L.chart b) W z u)
      (weightChartVelocity (L.chart b) W z v)
    Q'.observed b (L.chart b) z u v - Q.observed b (L.chart b) z u v =
      g A.weight.field - g B.weight.field := by
  intro Q Q' g
  let c := quarticPacketComponent (L.chart b) u v L.demand.val z
  have hA : c - g A.weight.field = Q.observed b (L.chart b) z u v :=
    Q.observed_eq b (L.chart b) z u v
  have hB : c - g B.weight.field = Q'.observed b (L.chart b) z u v :=
    Q'.observed_eq b (L.chart b) z u v
  rw [← hA,← hB]
  ring

/-- The physical position of the actual signed Gram increment, with
the metric, normal frame, and scale of the original chart. -/
def pulsePosition (A B : QuarticWeight n M) (χ : M → ℝ) (y : X) : Y :=
  let T := χ (e.symm y) • (gramStress N A y - gramStress N B y)
  let c := (-1/2 : ℝ) • metricRowCoefficient (N.metric y) (N.row y) T
  N.frame y ((InnerProductSpace.toDual ℝ (E k)).symm c)

/-- A compactly supported owner can cross an observer's support
boundary. On the full observation chart the residual is the kernel
part of the actual difference of the two quadratic sources. -/
theorem patch_increment [T2Space M]
    (L : MixedPhysicalSite κ idx n M) (A B : MixedPhysicalWeight κ n M)
    (o : idx) (R : NormalMeanChart S k L.G (L.chart o) L.slope)
    (χ : M → ℝ) (reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ χ)
    (inside : tsupport χ ⊆ (L.chart o).symm '' R.support) :
    let e₀ := L.chart o
    let Q := mixedChartSelection L.demand A A A L.phase L.wavelength 0
    let Q' := mixedChartSelection L.demand B B B L.phase L.wavelength 0
    ∃ P : QuarticMeanField n M, tsupport P.field ⊆ e₀.symm '' R.support ∧
      (∀ y ∈ R.domain, P.field ∘ (e₀.symm : X → M) =ᶠ[𝓝 y] pulsePosition R A.weight B.weight χ) ∧
      ∀ b z, z ∈ (L.chart b).target →
        (P.field ((L.chart b).symm z) ∈
          (fderiv ℝ (L.G ∘ ((L.chart b).symm : X → M)) z).toLinearMap.rangeᗮ) ∧
        ∀ u v : X,
        let d := L.chart b
        let y := e₀ (d.symm z)
        let J := fderiv ℝ ((e₀ : M → X) ∘ (d.symm : X → M)) z
        let q := R.stress.symm (symmetricSquareProduct X (J u) (J v))
        let f := gramStress R A.weight y - gramStress R B.weight y
        χ (d.symm z) * (Q'.observed b d z u v - Q.observed b d z u v) -
          quarticPacketComponent d u v (linearStrain (I:=IM) L.slope L.G P.field) z =
          χ (d.symm z) * f (R.kernelPart y q) := by
  intro e₀ Q Q'
  have he (i : idx) : L.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have smooth : ContMDiff IM IY ∞ L.G := contMDiff_const_rescale _ L.smooth _
  let cut := χ ∘ (e₀.symm : X → M)
  have diff : ContDiffOn ℝ ∞ cut R.domain :=
    (reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he o))).contDiffOn.mono R.inside
  have off (y : X) (hy : y ∈ R.domain) (miss : y ∉ R.support) : cut y = 0 := by
    by_contra nz
    obtain ⟨w,hw,eq⟩ := inside (subset_tsupport _ (show χ (e₀.symm y) ≠ 0 from nz))
    have same : w = y := e₀.symm.injOn (R.inside (R.buffered hw)) (R.inside hy) eq
    exact miss (same ▸ hw)
  let T := pulseChart R (he o) A.weight B.weight cut diff off
  obtain ⟨P,supp,put⟩ := T.exists_placed (he o)
  refine ⟨P,supp,put,?_⟩
  intro b z hz
  refine ⟨normal_in_observer T (he o) smooth P supp put (L.chart b) (he b) z hz,?_⟩
  intro u v d y J q f
  by_cases cover : d.symm z ∈ e₀.symm '' R.support
  · have src : d.symm z ∈ e₀.source ∧ y ∈ R.domain := by
      obtain ⟨w,hw,eq⟩ := cover
      change _ ∧ e₀ (d.symm z) ∈ R.domain
      rw [← eq,e₀.right_inv (R.inside (R.buffered hw))]
      exact ⟨e₀.map_target (R.inside (R.buffered hw)),R.buffered hw⟩
    have pull : cut y = χ (d.symm z) := congrArg χ (e₀.left_inv src.1)
    have row : Q'.observed b d z u v - Q.observed b d z u v = f q := by
      have vel (W : M → Y) (w : X) :
          weightChartVelocity d W z w = weightChartVelocity e₀ W y (J w) :=
        weightChartVelocity_chart_transition e₀ d (he o) (he b) W z w hz src.1
      change _ = gramStress R A.weight y q - gramStress R B.weight y q
      refine (observed_delta L A B b z u v).trans ?_
      dsimp only [q]
      rw [gramStress_apply R (he o) A.weight src.2,gramStress_apply R (he o) B.weight src.2]
      change inner ℝ (weightChartVelocity d A.weight.field z u) (weightChartVelocity d A.weight.field z v) -
        inner ℝ (weightChartVelocity d B.weight.field z u) (weightChartVelocity d B.weight.field z v) = _
      rw [vel,vel,vel,vel]
    have image : quarticPacketComponent d u v (linearStrain (I:=IM) L.slope L.G P.field) z =
        cut y * f q - cut y * f (R.kernelPart y q) := by
      have vel (W : M → Y) (w : X) :
          weightChartVelocity d W z w = weightChartVelocity e₀ W y (J w) :=
        weightChartVelocity_chart_transition e₀ d (he o) (he b) W z w hz src.1
      have localStrain :
          quarticPacketComponent e₀ (J u) (J v) (linearStrain (I:=IM) L.slope L.G P.field) y =
          cut y * f q - cut y * f (R.kernelPart y q) :=
        T.strain (P:=P) (he o) smooth L.slope_ne src.2 (put y src.2) (J u) (J v)
      rw [← localStrain]
      change L.slope⁻¹ * (inner ℝ (weightChartVelocity d L.G z u) (weightChartVelocity d P.field z v) +
        inner ℝ (weightChartVelocity d P.field z u) (weightChartVelocity d L.G z v)) = _
      rw [vel,vel,vel,vel] <;> rfl
    rw [row,image,pull,sub_sub_cancel]
  · have gone := image_eq_zero_of_notMem_tsupport
      (show d.symm z ∉ tsupport χ from fun h ↦ cover (inside h))
    have zero := quarticMetricPath_off_support L.G P.field (d.symm z)
      (fun h ↦ cover (supp h)) (inverseChartTangent d z u) (inverseChartTangent d z v)
    rw [deriv_actual_metric_path L.G P.field smooth P.smooth] at zero
    simp only [gone,zero_mul,zero_sub,neg_eq_zero]
    change L.slope⁻¹ * metricCrossTerm (I:=IM) L.G P.field (d.symm z)
      (inverseChartTangent d z u) (inverseChartTangent d z v) = 0
    rw [zero,mul_zero]


def projectedPulse (L : MixedPhysicalSite κ idx n M)
    (A B : MixedPhysicalWeight κ n M) (o : idx)
    (R : NormalMeanChart S k L.G (L.chart o) L.slope)
    (b : idx) (z u v : X) : ℝ :=
  let d := L.chart b
  let y := L.chart o (d.symm z)
  let J := fderiv ℝ (((L.chart o) : M → X) ∘ (d.symm : X → M)) z
  let q := R.stress.symm (symmetricSquareProduct X (J u) (J v))
  (gramStress R A.weight y - gramStress R B.weight y) (R.kernelPart y q)

/-- Produce the one extra physical position before any cost or
derivative order is prescribed.  The only unpaid input to the new
mean-error bound is now a weighted jet of explicit kernel projections.
All mixed primary harmonics are included in those projections. -/
theorem displaced_increment [Fintype idx] [T2Space M]
    (L : MixedPhysicalSite κ idx n M) (U : MixedPhysicalWeight κ n M)
    (B C : QuarticWeight n M) (x y : ℝ)
    (R : ∀ b, NormalMeanChart S k L.G (L.chart b) L.slope)
    (dim : n+k = criticalDim n)
    (whole : ∀ b, L.obs b ⊆ (R b).domain)
    (regular : ∀ b z, z ∈ (R b).domain →
      Function.Injective (fderiv ℝ (L.G ∘ ((L.chart b).symm : X → M)) z))
    (χ : idx → M → ℝ) (reg : ∀ b, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ b))
    (inside : ∀ b, tsupport (χ b) ⊆ (L.chart b).symm '' (R b).support)
    (partition : ∀ z, ∑ b, χ b z = 1) :
    let W := displaced U B C x y
    let Q := mixedChartSelection L.demand U U U L.phase L.wavelength 0
    let Q' := mixedChartSelection L.demand W W W L.phase L.wavelength 0
    ∃ P : idx → QuarticMeanField n M,
      (∀ b, tsupport (P b).field ⊆ (L.chart b).symm '' (R b).support) ∧
      (∀ i, ∀ z ∈ (R i).domain, (P i).field ∘ ((L.chart i).symm : X → M) =ᶠ[𝓝 z]
        pulsePosition (R i) U.weight W.weight (χ i)) ∧
      ∀ b z, z ∈ L.obs b →
        ∃ (O : Set X) (f : X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
          NormalMeanReading L.G (L.chart b) L.slope (finiteNormalMean Finset.univ P) O f ∧
          ∀ (u v : X) (a : ℕ) (price : ℝ),
          Nonempty (QuarticComponentJet (fun w ↦ ∑ i, χ i ((L.chart b).symm w) *
            projectedPulse L U W i (R i) b w u v) z a L.δ price) →
          Nonempty (QuarticComponentJet (fun w ↦ Q'.observed b (L.chart b) w u v -
            Q.observed b (L.chart b) w u v - f u v w) z a L.δ price) := by
  classical
  intro W Q Q'
  choose P supp germ pulse using fun i ↦ patch_increment L U W i (R i) (χ i) (reg i) (inside i)
  refine ⟨P,supp,germ,?_⟩
  intro b z hz
  let d := L.chart b
  let P₀ := finiteNormalMean Finset.univ P
  have hd : d ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have smooth : ContMDiff IM IY ∞ L.G := contMDiff_const_rescale _ L.smooth _
  have span (w : X) (hw : w ∈ (R b).domain) : ∃ v, (R b).frame w v = P₀.field (d.symm w) := by
    change (∑ i, (P i).field) (d.symm w) ∈ ((R b).frame w).toLinearMap.range
    rw [full_frame (R b) dim hw (regular b w hw),Finset.sum_apply]
    exact Submodule.sum_mem _ (fun i _ ↦ (pulse i b w ((R b).inside hw)).1)
  obtain ⟨O,f,op,hit,read⟩ := observer_reading (R b) hd P₀ (whole b hz) span
  refine ⟨O,f,op,hit,read,?_⟩
  intro u v a price owed
  obtain ⟨J⟩ := owed
  let Ω := (O ∩ d.target) ∩ J.window
  have openΩ : IsOpen Ω := (op.inter d.open_target).inter J.isOpen
  have here : z ∈ Ω := ⟨⟨hit,(R b).inside (whole b hz)⟩,J.mem⟩
  have eq : EqOn (fun w ↦ Q'.observed b d w u v - Q.observed b d w u v - f u v w)
      (fun w ↦ ∑ i, χ i (d.symm w) * projectedPulse L U W i (R i) b w u v) Ω := by
    rintro w ⟨⟨ho,hw⟩,_⟩
    have see := read.eq_strain smooth hd L.slope_ne op w ho u v
    let Δ := Q'.observed b d w u v - Q.observed b d w u v
    let strain := fun i ↦ quarticPacketComponent d u v (linearStrain (I:=IM) L.slope L.G (P i).field) w
    have sum : ∑ i, strain i = f u v w :=
      ((finite_normal_mean_strain Finset.univ P L.G L.slope).2 (d.symm w)
        (inverseChartTangent d w u) (inverseChartTangent d w v)).symm.trans see
    calc
      Δ - f u v w = ∑ i, (χ i (d.symm w) * Δ - strain i) := by
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,partition,one_mul,sum]
      _ = _ := Finset.sum_congr rfl fun i _ ↦ (pulse i b w hw).2 u v
  have old := J.reg.mono (show Ω ⊆ J.window from Set.inter_subset_right)
  refine ⟨⟨Ω,openΩ,here,old.congr_of_mem (fun _ hw ↦ eq hw) here,?_⟩⟩
  rw [eq.iteratedFDerivWithin (𝕜:=ℝ) a here]
  exact J.restrict_bound openΩ here

end Pulse
#print axioms displaced_increment
end FourthPolarization
end CriticalEmbedding.Convergence
end
