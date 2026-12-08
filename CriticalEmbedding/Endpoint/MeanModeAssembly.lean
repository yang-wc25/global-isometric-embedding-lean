import CriticalEmbedding.Endpoint.IntegerModeAssembly
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Foundations.Phase1.KernelUniform
import CriticalEmbedding.Installation.NormalStrain

/-!
# The row-space part of the real mean

The physical normal coefficient comes from the metric right inverse of the
true shape row. Its divided linear strain recovers the input reading up to
the reading of the true stress kernel. In particular, the coefficient is
computed before any chart test of the mean, and the derivatives of its
amplitude do not create additional terms in its linear strain. They remain
in every velocity estimate for the placed displacement.
-/

noncomputable section

open Bundle Manifold Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing

universe v

variable {n k : ℕ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Data obtained after the continuous primary and finite principal symbols
have been chosen. The real covector is the remaining slow forcing on the
original material stress space. The frame includes its actual strength. -/
structure NormalMeanChart (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (k : ℕ) (F : M → Y) (e : OpenPartialHomeomorph M X) (σ : ℝ) where
  domain : Set X
  openDomain : IsOpen domain
  inside : domain ⊆ e.target
  support : Set X
  compact : IsCompact support
  buffered : support ⊆ domain
  stress : S ≃ₗ[ℝ] SymmetricSquare X
  metric : X → S ≃L[ℝ] StrongDual ℝ S
  row : X → S →L[ℝ] E k
  frame : X → E k →L[ℝ] Y
  forcing : X → StrongDual ℝ S
  metricSmooth : ContDiffOn ℝ ∞ (fun z ↦ (metric z).toContinuousLinearMap) domain
  rowSmooth : ContDiffOn ℝ ∞ row domain
  frameSmooth : ContDiffOn ℝ ∞ frame domain
  forcingSmooth : ContDiffOn ℝ ∞ forcing domain
  positive : ∀ z ∈ domain, ∀ q : S, q ≠ 0 → 0 < metric z q q
  onto : ∀ z ∈ domain, Function.Surjective (row z)
  vanishes : ∀ z ∈ domain, z ∉ support → forcing z = 0
  normal : ∀ z ∈ domain, ∀ b, frame z b ∈ (LinearMap.range (fderiv ℝ (F ∘ (e.symm : X → M)) z).toLinearMap)ᗮ
  shape : ∀ z ∈ domain, ∀ v w : X,
    let Fc := F ∘ (e.symm : X → M)
    let II := (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ Fc) z v w)
    row z (stress.symm (symmetricSquareProduct X v w)) = σ⁻¹ • (frame z).adjoint II

namespace NormalMeanChart

variable {F : M → EuclideanSpace ℝ (Fin (criticalDim n))} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
variable (D : NormalMeanChart (n := n) S k F e σ)

/-- The divided linear strain has factor `-2` on a genuine normal field. -/
def coefficient (z : X) : StrongDual ℝ (E k) :=
  (-1/2 : ℝ) • metricRowCoefficient (D.metric z) (D.row z) (D.forcing z)

def position (z : X) : Y :=
  D.frame z ((InnerProductSpace.toDual ℝ (E k)).symm (D.coefficient z))

/-- The part of a stress not reconstructed by the right inverse always
belongs to the true row kernel, even when the forcing is not compatible. -/
def kernelPart (z : X) (q : S) : S :=
  q - metricRowRightInverse (D.metric z) (D.row z) (D.row z q)

theorem kernelPart_mem {z : X} (hz : z ∈ D.domain) (q : S) : D.kernelPart z q ∈ (D.row z).ker := by
  change D.row z (q - metricRowRightInverse (D.metric z) (D.row z) (D.row z q)) = 0
  have right := metricRowRightInverse_rightInverse (D.metric z) (D.positive z hz)
    (D.row z) (D.onto z hz) (D.row z q)
  exact (map_sub (D.row z) _ _).trans (sub_eq_zero.mpr right.symm)

theorem recovered (z : X) (q : S) :
    metricRowCoefficient (D.metric z) (D.row z) (D.forcing z) (D.row z q) =
      D.forcing z q - D.forcing z (D.kernelPart z q) := by
  simp only [kernelPart, map_sub, metricRowCoefficient, ContinuousLinearMap.comp_apply]
  ring

theorem recovered_of_annihilates {z : X} (hz : z ∈ D.domain) (q : S)
    (ann : ∀ r ∈ (D.row z).ker, D.forcing z r = 0) :
    metricRowCoefficient (D.metric z) (D.row z) (D.forcing z) (D.row z q) = D.forcing z q :=
  congrArg (fun A : StrongDual ℝ S ↦ A q)
    (metricRowCoefficient_comp (D.metric z) (D.positive z hz) (D.row z) (D.onto z hz) (D.forcing z) ann)

theorem smooth_position : ContDiffOn ℝ ∞ D.position D.domain := by
  have right : ContDiffOn ℝ ∞ (fun z ↦ metricRowRightInverse (D.metric z) (D.row z)) D.domain :=
    (contMDiffOn_metricRowRightInverse D.metric D.row D.metricSmooth.contMDiffOn D.rowSmooth.contMDiffOn
      D.positive D.onto).contDiffOn
  have coeff : ContDiffOn ℝ ∞ D.coefficient D.domain := by
    exact (D.forcingSmooth.clm_comp right).const_smul (-1/2 : ℝ)
  let sharp := (InnerProductSpace.toDual ℝ (E k)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact D.frameSmooth.clm_apply (sharp.contDiff.comp_contDiffOn coeff)

theorem position_zero {z : X} (hz : z ∈ D.domain) (off : z ∉ D.support) : D.position z = 0 := by
  simp [position, coefficient, D.vanishes z hz off, metricRowCoefficient]

/-- The sampled derivatives in the price all belong to the full normal
position. In particular differentiating the right inverse, frame and
coefficient is part of measuring this position. -/
theorem exists_position_price {K : Set X} (compact : IsCompact K) (inside : K ⊆ D.domain)
    (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ‖D.position z‖ ≤ C ∧
      ∀ j ≤ m+2, δ^j * ‖iteratedFDeriv ℝ j (fderiv ℝ D.position) z‖ ≤ C := by
  obtain ⟨P, hP, paid⟩ := exists_compact_coefficient_jet_price (fun _ : Unit ↦ K) (fun _ ↦ compact)
    (fun _ ↦ D.position) (fun _ z hz ↦ D.smooth_position.contDiffAt (D.openDomain.mem_nhds (inside hz))) 0 (m+3)
  let A := (max 1 δ)^(m+2) * P
  have scale : 1 ≤ (max 1 δ)^(m+2) := one_le_pow₀ (le_max_left _ _)
  have hA : P ≤ A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right scale hP
  refine ⟨A, hP.trans hA, ?_⟩
  intro z hz
  have value : ‖D.position z‖ ≤ P := by
    have atZero := paid () 0 (Nat.zero_le _) z hz
    change ‖iteratedFDeriv ℝ 0 D.position z‖ ≤ P at atZero
    simpa only [norm_iteratedFDeriv_zero] using atZero
  refine ⟨value.trans hA, ?_⟩
  intro j hj
  rw [norm_iteratedFDeriv_fderiv]
  have jet := paid () (j+1) (by omega) z hz
  have widths := (pow_le_pow_left₀ hδ (le_max_right 1 δ) j).trans
    (pow_le_pow_right₀ (le_max_left 1 δ) hj)
  exact mul_le_mul widths jet (norm_nonneg _) (pow_nonneg ((zero_le_one).trans (le_max_left 1 δ)) _)

/-- A single smooth global position, extended from the actual support of
the slow forcing. Its germ is retained on the whole material domain. -/
theorem exists_placed [T2Space M] (chart : e ∈ IsManifold.maximalAtlas IM ∞ M) :
    ∃ P : QuarticMeanField n M, tsupport P.field ⊆ e.symm '' D.support ∧
      ∀ z ∈ D.domain, P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] D.position := by
  classical
  let f := D.domain.indicator D.position
  have outside {z : X} (h : z ∉ D.support) : f z = 0 := by
    by_cases inside : z ∈ D.domain
    · exact (indicator_of_mem inside D.position).trans (D.position_zero inside h)
    · exact indicator_of_notMem inside _
  have germ {z : X} (h : z ∈ D.domain) : f =ᶠ[𝓝 z] D.position := by
    filter_upwards [D.openDomain.mem_nhds h] with y hy
    exact indicator_of_mem hy _
  have regular : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases h : z ∈ D.domain
    · exact (D.smooth_position.contDiffAt (D.openDomain.mem_nhds h)).congr_of_eventuallyEq (germ h)
    · have off : z ∉ D.support := fun hz ↦ h (D.buffered hz)
      have zeroGerm : f =ᶠ[𝓝 z] (fun _ ↦ (0 : Y)) := by
        filter_upwards [D.compact.isClosed.compl_mem_nhds off] with y hy
        exact outside hy
      exact (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq zeroGerm
  have supp : tsupport f ⊆ D.support := closure_minimal (fun _ hy ↦ by
    by_contra off
    exact hy (outside off)) D.compact.isClosed
  have image := D.compact.image_of_continuousOn (e.continuousOn_symm.mono (D.buffered.trans D.inside))
  have buffer : closure (e.symm '' D.support) ⊆ e.source := by
    rw [image.isClosed.closure_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (D.inside (D.buffered hz))
  obtain ⟨smoo, support, _, same⟩ := CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
    e chart f regular.contDiffOn supp buffer
  exact ⟨⟨_, smoo⟩, by simpa only [image.isClosed.closure_eq] using support,
    fun z hz ↦ (same z (D.inside hz)).symm.trans (germ hz)⟩

/-- The actual divided strain in the owning chart reads the recovered
forcing. This differentiates the normality constraint on a neighbourhood
and uses the given Hessian row of the very same comparison map. -/
theorem strain {P : QuarticMeanField n M} (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM IY ∞ F) (hσ : σ ≠ 0) {z : X} (hz : z ∈ D.domain)
    (placed : P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] D.position) (u v : X) :
    let q := D.stress.symm (symmetricSquareProduct X u v)
    quarticPacketComponent e u v (linearStrain (I := IM) σ F P.field) z =
      D.forcing z q - D.forcing z (D.kernelPart z q) := by
  intro q
  let Fc := F ∘ (e.symm : X → M)
  let B2 := fderiv ℝ (fderiv ℝ Fc) z u v
  let II := (LinearMap.range (fderiv ℝ Fc z).toLinearMap)ᗮ.starProjection B2
  have FcSmooth : ContDiffOn ℝ ∞ Fc e.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  have normal : ∀ᶠ y in 𝓝 z, D.position y ∈ (LinearMap.range (fderiv ℝ Fc y).toLinearMap)ᗮ := by
    filter_upwards [D.openDomain.mem_nhds hz] with y hy
    exact D.normal y hy _
  have cross := metricCrossTerm_chart_eqOn e chart F P.field smooth P.smooth u v (D.inside hz)
  have swap : inner ℝ B2 (D.position z) = inner ℝ II (D.position z) := by
    have repr := Submodule.starProjection_inner_eq_zero B2 (D.position z) normal.self_of_nhds
    rwa [inner_sub_left, sub_eq_zero] at repr
  have exactNormal := Installation.NormalStrain.mixed_terms_hessian Fc D.position z u v
    ((FcSmooth.contDiffAt (e.open_target.mem_nhds (D.inside hz))).of_le (by simp))
    ((D.smooth_position.contDiffAt (D.openDomain.mem_nhds hz)).differentiableAt (by simp)) normal
  change chartBilinCoefficient e (metricCrossTerm (I := IM) F P.field) u v z =
    inner ℝ (fderiv ℝ Fc z u) (fderiv ℝ (P.field ∘ (e.symm : X → M)) z v) +
      inner ℝ (fderiv ℝ (P.field ∘ (e.symm : X → M)) z u) (fderiv ℝ Fc z v) at cross
  rw [placed.fderiv_eq] at cross
  have shape : D.row z q = σ⁻¹ • (D.frame z).adjoint II := D.shape z hz u v
  have pair : inner ℝ II (D.position z) = σ * D.coefficient z (D.row z q) := by
    calc
      _ = inner ℝ ((D.frame z).adjoint II) ((InnerProductSpace.toDual ℝ (E k)).symm (D.coefficient z)) :=
        ((D.frame z).adjoint_inner_left _ II).symm
      _ = D.coefficient z ((D.frame z).adjoint II) := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
      _ = _ := by rw [shape, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
  change σ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := IM) F P.field) u v z = _
  rw [cross, exactNormal, show inner ℝ (fderiv ℝ (fderiv ℝ Fc) z u v) (D.position z) = _ from swap, pair,
    ← D.recovered z q]
  let reading : ℝ := metricRowCoefficient (D.metric z) (D.row z) (D.forcing z) (D.row z q)
  change σ⁻¹ * -(2 * (σ * ((-1/2 : ℝ) * reading))) = reading
  calc
    _ = (σ⁻¹ * σ) * reading := by ring
    _ = reading := by rw [inv_mul_cancel₀ hσ, one_mul]

end NormalMeanChart

/-- A price computed from the actual physical mean in the observing
coordinates, through position order `m+3`. The constant term appears
outside the differentiated velocity sum. -/
def meanObservationPrice (f : X → Y) (z : X) (m : ℕ) (δ : ℝ) : ℝ :=
  max ‖f z‖ (∑ j : Fin (m+3), δ^j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖)

theorem nativePacketBound_meanObservation (P : QuarticMeanField n M) (e : OpenPartialHomeomorph M X)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    NativePacketBound e z (m+2) δ P.field (meanObservationPrice (P.field ∘ (e.symm : X → M)) z m δ) := by
  let f := P.field ∘ (e.symm : X → M)
  refine ⟨le_max_left _ _, ?_⟩
  intro j hj
  let i : Fin (m+3) := ⟨j, by omega⟩
  rw [iteratedFDerivWithin_of_isOpen (j+1) e.open_target hz, ← norm_iteratedFDeriv_fderiv]
  exact (Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin (m+3) ↦
    δ^l.val * ‖iteratedFDeriv ℝ l.val (fderiv ℝ f) z‖)
    (fun l _ ↦ mul_nonneg (pow_nonneg hδ _) (norm_nonneg _)) (Finset.mem_univ i)).trans (le_max_right _ _)

/-- The measured velocity prices of one chart lift extend to its entire
compact set of samples. -/
theorem NormalMeanChart.exists_observation_price {F : M → EuclideanSpace ℝ (Fin (criticalDim n))}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
    (D : NormalMeanChart (n := n) S k F e σ) {K : Set X} (compact : IsCompact K) (inside : K ⊆ D.domain)
    (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, meanObservationPrice D.position z m δ ≤ C := by
  obtain ⟨T, hT, paid⟩ := D.exists_position_price compact inside m δ hδ
  let total := ∑ _ : Fin (m+3), T
  refine ⟨max T total, hT.trans (le_max_left _ _), ?_⟩
  intro z hz
  apply max_le_max (paid z hz).1
  exact Finset.sum_le_sum fun j _ ↦ (paid z hz).2 j.val (by have bound := j.isLt; omega)

/-- The physical linear strain of a finite sum is the sum of its linear
strains on the same tangent arguments. -/
theorem finite_normal_mean_strain {α : Type*} (I : Finset α) (P : α → QuarticMeanField n M)
    (F : M → Y) (σ : ℝ) :
    ContMDiff IM IY ∞ (∑ l ∈ I, (P l).field) ∧
    ∀ x : M, ∀ v w : TangentSpace IM x,
      linearStrain (I := IM) σ F (∑ l ∈ I, (P l).field) x v w =
        ∑ l ∈ I, linearStrain (I := IM) σ F (P l).field x v w := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨?_, ?_⟩
    · change ContMDiff IM IY ∞ (fun _ : M ↦ (0 : Y))
      exact contMDiff_const
    intro x v w
    have zero : actualVelocity (I := IM) (0 : M → Y) x = 0 := by
      unfold actualVelocity
      simp [Pi.zero_def, mfderiv_const]
    change σ⁻¹ * (inner ℝ _ (actualVelocity (I := IM) (0 : M → Y) x w) +
      inner ℝ (actualVelocity (I := IM) (0 : M → Y) x v) _) = 0
    simp [zero]
  | @insert l I hl ih =>
    rw [Finset.sum_insert hl]
    refine ⟨(P l).smooth.add ih.1, ?_⟩
    intro x v w
    rw [Finset.sum_insert hl, ← ih.2 x v w]
    let Q := ∑ i ∈ I, (P i).field
    have vel : actualVelocity (I := IM) ((P l).field + Q) x =
        actualVelocity (I := IM) (P l).field x + actualVelocity (I := IM) Q x :=
      ambientDerivative_add (P l).field Q (P l).smooth ih.1 x
    change σ⁻¹ * (inner ℝ _ (actualVelocity (I := IM) ((P l).field + Q) x w) +
      inner ℝ (actualVelocity (I := IM) ((P l).field + Q) x v) _) =
      σ⁻¹ * (inner ℝ _ (actualVelocity (I := IM) (P l).field x w) +
      inner ℝ (actualVelocity (I := IM) (P l).field x v) _) +
      σ⁻¹ * (inner ℝ _ (actualVelocity (I := IM) Q x w) + inner ℝ (actualVelocity (I := IM) Q x v) _)
    rw [vel]
    simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right]
    ring

def finiteNormalMean {α : Type*} (I : Finset α) (P : α → QuarticMeanField n M) : QuarticMeanField n M :=
  ⟨∑ l ∈ I, (P l).field, (finite_normal_mean_strain I P (fun _ ↦ 0) 1).1⟩

/-- At a fixed observation a placed patch either represents the stated
stress-compatible real forcing on a neighbourhood or is identically
inactive there. The latter case is measured from its actual support. -/
inductive NormalMeanReading (F : M → Y) (e : OpenPartialHomeomorph M X) (σ : ℝ)
    (P : QuarticMeanField n M) (O : Set X) : (X → X → X → ℝ) → Prop where
  | active {S₀ : Type} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
      {d : ℕ} (D : NormalMeanChart (n:=n) S₀ d F e σ) (inside : O ⊆ D.domain)
      (same : EqOn (P.field ∘ (e.symm : X → M)) D.position O)
      (ann : ∀ z ∈ O, ∀ q ∈ (D.row z).ker, D.forcing z q = 0) :
      NormalMeanReading F e σ P O (fun a b z ↦ D.forcing z (D.stress.symm (symmetricSquareProduct X a b)))
  | inactive (outside : ∀ z ∈ O, e.symm z ∉ tsupport P.field) :
      NormalMeanReading F e σ P O (fun _ _ _ ↦ 0)

theorem NormalMeanReading.eq_strain {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {P : QuarticMeanField n M} {O : Set X} {read : X → X → X → ℝ}
    (reading : NormalMeanReading F e σ P O read) (smooth : ContMDiff IM IY ∞ F)
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M) (hσ : σ ≠ 0) (openO : IsOpen O) :
    ∀ z ∈ O, ∀ a b, quarticPacketComponent e a b (linearStrain (I := IM) σ F P.field) z = read a b z := by
  intro z hz a b
  cases reading with
  | active D inside same ann =>
    have placed : P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] D.position := by
      filter_upwards [openO.mem_nhds hz] with y hy
      exact same hy
    have strain := D.strain chart smooth hσ (inside hz) placed a b
    rw [strain, ann z hz _ (D.kernelPart_mem (inside hz) _), sub_zero]
  | inactive outside =>
    have curve := quarticMetricPath_off_support F P.field (e.symm z) (outside z hz)
      (inverseChartTangent e z a) (inverseChartTangent e z b)
    rw [deriv_actual_metric_path F P.field smooth P.smooth] at curve
    change σ⁻¹ * metricCrossTerm (I := IM) F P.field (e.symm z) (inverseChartTangent e z a) (inverseChartTangent e z b) = _
    rw [curve, mul_zero]

/-- The remaining scalar is measured before inserting the normal fields.
It is the prescribed forcing minus the sum of the actual solved row
readings and the finite carrier/principal sum. It can be supplied by a
continuous mean Taylor remainder and a discrete cubature estimate. -/
def slowMeanDiscrepancy {ι α : Type*} {N : ℕ} (D : QuarticComponentData n ι N)
    (b : ι) (e : OpenPartialHomeomorph M X) (H : Tensor) (I : Finset α)
    (read : α → X → X → X → ℝ) (u v : X) (z : X) : ℝ :=
  quarticPacketComponent e u v H z - (∑ l ∈ I, read l u v z) -
    ∑ j, (D.carrier b j z * D.principal b j u v z).re

/-- The remaining scalar error of the continuous primary, its sampling
and the finite principal symbols, after the actual normal rows have been
separated. The observation window may depend on the order and directions. -/
def NormalMeanRemainder {ι α : Type*} {N : ℕ} (D : QuarticComponentData n ι N)
    (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X) (H : Tensor) (F : M → Y)
    (σ δ : ℝ) (m : ℕ) (I : Finset α) (P : α → QuarticMeanField n M) : Prop :=
  ∀ b, ∀ z ∈ observe b, ∀ k ≤ m, ∀ u v : X,
      ∃ (O : Set X) (read : α → X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
        (∀ l ∈ I, NormalMeanReading F (chart b) σ (P l) O (read l)) ∧
        ContDiffWithinAt ℝ k (slowMeanDiscrepancy D b (chart b) H I read u v) O z ∧
        δ^k * ‖iteratedFDerivWithin ℝ k (slowMeanDiscrepancy D b (chart b) H I read u v) O z‖ ≤
          D.meanError b z k * (‖u‖*‖v‖)

/-- At each observation the genuine finite mean equals the computable
sum of the paid readings throughout the window, so all derivatives of
the scalar discrepancy are transferred at once. -/
theorem meanReady_of_normal_readings {ι α : Type*} {N : ℕ} (D : QuarticComponentData n ι N)
    (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X) (H : Tensor) (F : M → Y)
    (smooth : ContMDiff IM IY ∞ F) (hc : ∀ b, chart b ∈ IsManifold.maximalAtlas IM ∞ M)
    (target : ∀ b, observe b ⊆ (chart b).target) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : 0 ≤ δ) (m : ℕ)
    (I : Finset α) (P : α → QuarticMeanField n M)
    (value : ∀ b, ∀ z ∈ observe b,
      meanObservationPrice ((finiteNormalMean I P).field ∘ ((chart b).symm : X → M)) z m δ ≤ D.meanValue b z)
    (localData : NormalMeanRemainder D chart observe H F σ δ m I P) :
    D.MeanReady chart observe H F σ δ m (finiteNormalMean I P) := by
  intro b z hz
  let mean := finiteNormalMean I P
  have native := nativePacketBound_meanObservation mean (chart b) z (target b hz) m δ hδ
  refine ⟨⟨native.1.trans (value b z hz), fun j hj ↦ (native.2 j hj).trans (value b z hz)⟩, ?_⟩
  intro k hk u v
  obtain ⟨O, read, openO, mem, terms, regular, paid⟩ := localData b z hz k hk u v
  let err := fun y ↦ quarticPacketComponent (chart b) u v H y -
    quarticPacketComponent (chart b) u v (linearStrain (I := IM) σ F mean.field) y -
      ∑ j, (D.carrier b j y * D.principal b j u v y).re
  have eq : EqOn err (slowMeanDiscrepancy D b (chart b) H I read u v) O := by
    intro y hy
    have actual (l : α) (hl : l ∈ I) := (terms l hl).eq_strain smooth (hc b) hσ openO y hy u v
    have sum := (finite_normal_mean_strain I P F σ).2 ((chart b).symm y)
      (inverseChartTangent (chart b) y u) (inverseChartTangent (chart b) y v)
    have identity : quarticPacketComponent (chart b) u v (linearStrain (I := IM) σ F mean.field) y =
        ∑ l ∈ I, read l u v y := sum.trans (Finset.sum_congr rfl actual)
    simp only [err, slowMeanDiscrepancy, identity]
  refine ⟨⟨O, openO, mem, regular.congr_of_mem (fun _ hy ↦ eq hy) mem, ?_⟩⟩
  rwa [eq.iteratedFDerivWithin (𝕜 := ℝ) k mem]

/-- Select the actual finite family of global normal positions from their
buffered charts, before the observing atlas, remainder samples or price
tables are supplied. At an owning observation the only algebraic test for
its proposed forcing is annihilation of the displayed shape kernel. -/
theorem exists_placed_finite_normal_mean [T2Space M] {α : Type*} {S₀ : Type}
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀] (I : Finset α)
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F) {σ : ℝ} (hσ : σ ≠ 0)
    (owner : α → OpenPartialHomeomorph M X) (maximal : ∀ i, owner i ∈ IsManifold.maximalAtlas IM ∞ M)
    (d : α → ℕ) (D : (i : α) → NormalMeanChart (n:=n) S₀ (d i) F (owner i) σ) :
    ∃ P : α → QuarticMeanField n M,
      (∀ i, tsupport (P i).field ⊆ (owner i).symm '' (D i).support ∧
        ∀ z ∈ (D i).domain, (P i).field ∘ ((owner i).symm : X → M) =ᶠ[𝓝 z] (D i).position) ∧
      (∀ i (O : Set X), O ⊆ (D i).domain → (∀ z ∈ O, ∀ q ∈ ((D i).row z).ker, (D i).forcing z q = 0) →
        NormalMeanReading F (owner i) σ (P i) O
          (fun u v z ↦ (D i).forcing z ((D i).stress.symm (symmetricSquareProduct X u v)))) ∧
      ∀ {ι : Type v} {N : ℕ} (comp : QuarticComponentData n ι N)
        (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X) (H : Tensor),
        (∀ b, chart b ∈ IsManifold.maximalAtlas IM ∞ M) → (∀ b, observe b ⊆ (chart b).target) →
        ∀ (δ : ℝ), 0 ≤ δ → ∀ m : ℕ,
        (∀ b, ∀ z ∈ observe b, meanObservationPrice ((finiteNormalMean I P).field ∘ ((chart b).symm : X → M))
          z m δ ≤ comp.meanValue b z) →
        NormalMeanRemainder comp chart observe H F σ δ m I P →
        comp.MeanReady chart observe H F σ δ m (finiteNormalMean I P) := by
  classical
  choose P support germ using fun i ↦ (D i).exists_placed (maximal i)
  refine ⟨P, fun i ↦ ⟨support i, germ i⟩, ?_, ?_⟩
  · intro i O inside ann
    exact NormalMeanReading.active (D i) inside (fun z hz ↦ (germ i z (inside hz)).eq_of_nhds) ann
  · intro ι N comp chart observe H hc target δ hδ m value remainder
    exact meanReady_of_normal_readings comp chart observe H F smooth hc target hσ hδ m I P value remainder

/-- If the slow forcing is exactly the finite sum of the recovered rows,
the mean-error price is zero at every spatial order. No estimate on
derivatives of the assembled mean is required to compare its strain. -/
theorem normalMeanRemainder_of_exact_rows {ι α : Type*} {N : ℕ} (D : QuarticComponentData n ι N)
    (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X) (H : Tensor) (F : M → Y)
    (σ δ : ℝ) (m : ℕ) (I : Finset α) (P : α → QuarticMeanField n M)
    (nonnegative : ∀ b, ∀ z ∈ observe b, ∀ k ≤ m, 0 ≤ D.meanError b z k)
    (exactRows : ∀ b, ∀ z ∈ observe b, ∀ u v : X, ∃ (O : Set X) (read : α → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ (∀ l ∈ I, NormalMeanReading F (chart b) σ (P l) O (read l)) ∧
      ∀ y ∈ O, quarticPacketComponent (chart b) u v H y =
        (∑ l ∈ I, read l u v y) + ∑ j, (D.carrier b j y * D.principal b j u v y).re) :
    NormalMeanRemainder D chart observe H F σ δ m I P := by
  intro b z hz k hk u v
  obtain ⟨O, read, openO, mem, rows, hdet⟩ := exactRows b z hz u v
  have zero : EqOn (slowMeanDiscrepancy D b (chart b) H I read u v) (0 : X → ℝ) O := by
    intro y hy
    simp only [slowMeanDiscrepancy, hdet y hy, Pi.zero_apply]
    ring
  have regular : ContDiffWithinAt ℝ k (0 : X → ℝ) O z := contDiffWithinAt_const
  refine ⟨O, read, openO, mem, rows, regular.congr_of_mem (fun _ hy ↦ zero hy) mem, ?_⟩
  simp only [zero.iteratedFDerivWithin (𝕜 := ℝ) k mem, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]
  exact mul_nonneg (nonnegative b z hz k hk) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Return one full weight with its actual finite sum of normal mean
positions. The integer-mode construction has only to solve for this mean.
All numerical accounts and all tangent slots refer to this one forcing. -/
theorem quarticComponentSolve_of_normal_mean_and_integer_modes {ι α : Type*} {N : ℕ}
    (D : QuarticComponentData n ι N) (chart : ι → OpenPartialHomeomorph M X) (observe : ι → Set X)
    (hc : ∀ b, chart b ∈ IsManifold.maximalAtlas IM ∞ M)
    (target : ∀ b, observe b ⊆ (chart b).target)
    (i : Fin 4) (H : Tensor) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (m : ℕ) (t σ h δ K L : ℝ) (hσ : σ ≠ 0) (hδ : 0 ≤ δ)
    (I : Finset α) (P : α → QuarticMeanField n M) (out : Set (QuarticWeight n M))
    (modeSet : (j : Fin N) → Set (QuarticModeField n M))
    (output : quarticComponentOutputs D.wavelength {finiteNormalMean I P} (fun _ ↦ modeSet) ⊆ out)
    (value : ∀ b, ∀ z ∈ observe b, |t|^(i.val+1) * (D.meanValue b z + ∑ j, D.packetValue b z j) ≤
      K * (h ^ (((i.val : ℝ)+1)/2-1/40) * δ ^ (-3*(i.val : ℝ)/2)))
    (error : ∀ b, ∀ z ∈ observe b, ∀ k ≤ m, |t|^(i.val+1) * (D.meanError b z k + ∑ j, D.packetError b z k j) ≤
      L * h ^ (2+1/8 : ℝ))
    (meanValue : ∀ b, ∀ z ∈ observe b,
      meanObservationPrice ((finiteNormalMean I P).field ∘ ((chart b).symm : X → M)) z m δ ≤ D.meanValue b z)
    (remainder : NormalMeanRemainder D chart observe H F σ δ m I P)
    (modes : ∀ j, ∃ V ∈ modeSet j, ∃ body : Set M, IsClosed body ∧
      tsupport V.realField ⊆ body ∧ tsupport V.imagField ⊆ body ∧
      (∀ b y, y ∈ (chart b).target → (chart b).symm y ∉ body →
        D.carrier b j y ≠ 0 ∧ ∀ u v, D.principal b j u v y = 0) ∧
      (∀ b, ∀ z ∈ observe b, 0 ≤ D.packetValue b z j ∧ ∀ k ≤ m, 0 ≤ D.packetError b z k j) ∧
      ∀ b, ∀ z ∈ observe b, (chart b).symm z ∈ body →
        Nonempty (IntegerModeObservation D b j (chart b) z F σ δ m V)) :
    QuarticComponentSolve chart observe i H F m t σ h δ K L out := by
  have mean := meanReady_of_normal_readings D chart observe H F smooth hc target hσ hδ m I P meanValue remainder
  exact quarticComponentSolve_of_integer_modes D chart observe target i H F m t σ h δ K L hδ out
    {finiteNormalMean I P} (fun _ ↦ modeSet) output value error ⟨_, Set.mem_singleton _, mean⟩
    (fun _ _ _ ↦ modes)

end CriticalEmbedding.Endpoint
end

