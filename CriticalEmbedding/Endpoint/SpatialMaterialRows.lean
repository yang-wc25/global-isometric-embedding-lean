import CriticalEmbedding.Endpoint.AngularGaussianSourceRows
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryFamilies
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Analytic.CPolynomial

/-!
# Observation-dependent Gaussian material tables

A native angular source can be evaluated at every center of its chart.
Its two positions, conditional law, signed intensity and transport are
then common data and its evaluating center is the actual observation.
This construction gives a varying table with a fixed finite set of
patch and angular-menu labels, even when the dependent types used to
name the same labels vary from point to point.
-/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary

@[reducible] private local instance spmChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance spmChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance spmFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

section Floor
variable {n : ℕ} {P J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [Fintype J]
local notation "X" => E n

/-- Strict positivity of the actual damping matrix at the reached
parameters yields a *single* floor by minimizing on the compact
parameter body times the unit sphere. The zero-dimensional case
uses the same statement. -/
theorem exists_spatialGaussian_floor (A : P → PolynomialMark J n (criticalDim n))
    (smooth : PolynomialMarkSmooth A) (K : Set P) (compact : IsCompact K)
    (definite : ∀ p ∈ K, ∀ y : X, y ≠ 0 → 0 < (A p).damping y y) :
    ∃ c > 0, ∀ p ∈ K, ∀ y : X, c*‖y‖^2 ≤ (A p).damping y y := by
  let s := K ×ˢ sphere (0:X) 1
  have cs : IsCompact s := compact.prod (isCompact_sphere _ _)
  have cont : Continuous (fun a : P × X ↦ (A a.1).damping a.2 a.2) :=
    (((smooth.damping.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).continuous
  obtain ⟨c,hc,unit⟩ := cs.exists_forall_le' cont.continuousOn (a := 0) (by
    intro a ha
    apply definite a.1 ha.1 a.2
    intro zero
    have h := ha.2
    simpa [zero] using h)
  refine ⟨c,hc,?_⟩
  intro p hp y
  by_cases z : y = 0
  · simp [z]
  have pos := norm_pos_iff.mpr z
  let u := ‖y‖⁻¹ • y
  have normu : ‖u‖ = 1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),pos.ne']
  have read := unit (p,u) ⟨hp,by simpa [Metric.mem_sphere,dist_zero_right] using normu⟩
  have eq : ‖y‖ • u = y := by simp [u,smul_smul,pos.ne']
  have scale : (A p).damping y y = ‖y‖^2*(A p).damping u u := by
    calc
      _ = (A p).damping (‖y‖ • u) (‖y‖ • u) := by rw [eq]
      _ = _ := by simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
  rw [scale,mul_comm c]
  exact mul_le_mul_of_nonneg_left read (sq_nonneg _)

end Floor

section Offset

variable {n : ℕ}
local notation "X" => E n
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

/-- Angular dependence is kept inside the integral over native volume. -/
def nativeGaussianMass (Q : Form) : ℝ := ∫ y : X, Real.exp (-Q y y)

def nativeGaussianProfile (J : ℝ) (Q : Form) (y : X) : ℝ :=
  (J*nativeGaussianMass Q)⁻¹ * Real.exp (-Q y y)

theorem nativeGaussian_integrable (Q : Form) (definite : ∀ y : X, y ≠ 0 → 0 < Q y y) :
    Integrable (fun y : X ↦ Real.exp (-Q y y)) := by
  let A : ℝ → PolynomialMark (Fin 0) n (criticalDim n) := fun _ ↦
    ⟨0,1,0,Q,0,fun _ ↦ 0,fun _ ↦ 0⟩
  have smooth : PolynomialMarkSmooth A :=
    ⟨contDiff_const,contDiff_const,contDiff_const,contDiff_const,contDiff_const,
      fun _ ↦ contDiff_const,fun _ ↦ contDiff_const⟩
  obtain ⟨c,hc,lower⟩ := exists_spatialGaussian_floor A smooth {(0:ℝ)} (isCompact_singleton)
    (fun _ _ y hy ↦ definite y hy)
  have cont : Continuous (fun y : X ↦ Real.exp (-Q y y)) := by fun_prop
  apply (integrable_floor_gaussian n hc).mono' cont.aestronglyMeasurable
  exact ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h := lower 0 (mem_singleton _) y
    change c*‖y‖^2 ≤ Q y y at h
    linarith

theorem nativeGaussianMass_pos (Q : Form) (definite : ∀ y : X, y ≠ 0 → 0 < Q y y) :
    0 < nativeGaussianMass Q := by
  have cont : Continuous (fun y : X ↦ Real.exp (-Q y y)) := by fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero (x := (0:X)) cont
    (nativeGaussian_integrable Q definite) (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'

theorem nativeGaussianProfile_normalized {J : ℝ} (nonzero : J ≠ 0) (Q : Form)
    (definite : ∀ y : X, y ≠ 0 → 0 < Q y y) :
    J * (∫ y : X, nativeGaussianProfile J Q y) = 1 := by
  have pos := nativeGaussianMass_pos Q definite
  unfold nativeGaussianProfile
  rw [integral_const_mul]
  change J*((J*nativeGaussianMass Q)⁻¹*nativeGaussianMass Q) = 1
  field_simp [nonzero,pos.ne'] <;> ring

theorem nativeGaussianProfile_cancel {J : ℝ} (nonzero : J ≠ 0) (Q : Form)
    (definite : ∀ y : X, y ≠ 0 → 0 < Q y y) (w : ℝ) (y : X) :
    nativeGaussianProfile J Q y * (J*nativeGaussianMass Q*w) = w*Real.exp (-Q y y) := by
  unfold nativeGaussianProfile
  field_simp [nonzero,(nativeGaussianMass_pos Q definite).ne'] <;> ring

/-- Fubini uses the exact integral of each positive profile. A measure of
large mass is allowed. There is no angular supremum or probability
normalization of the Riesz energy. -/
theorem nativeGaussianProfile_tensor_integrable {Ω Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {law : Measure Ω} [SFinite law]
    (J : ℝ) (nonzero : J ≠ 0) (Q : Ω → Form)
    (meas : Measurable (fun p : X × Ω ↦ Q p.2 p.1 p.1))
    (definite : ∀ θ (y : X), y ≠ 0 → 0 < Q θ y y) (f : Ω → Y) (fi : Integrable f law) :
    Integrable (fun p : X × Ω ↦ nativeGaussianProfile J (Q p.2) p.1 • f p.2) (volume.prod law) := by
  have gauss : StronglyMeasurable (fun p : X × Ω ↦ Real.exp (-Q p.2 p.1 p.1)) :=
    (Real.measurable_exp.comp meas.neg).stronglyMeasurable
  have mass : Measurable (fun θ ↦ nativeGaussianMass (Q θ)) := gauss.integral_prod_left'.measurable
  have profile : Measurable (fun p : X × Ω ↦ nativeGaussianProfile J (Q p.2) p.1) :=
    (measurable_const.mul (mass.comp measurable_snd)).inv.mul gauss.measurable
  apply (integrable_prod_iff' (profile.aestronglyMeasurable.smul fi.aestronglyMeasurable.comp_snd)).mpr
  constructor
  · apply ae_of_all
    intro θ
    exact ((nativeGaussian_integrable (Q θ) (definite θ)).const_mul
      ((J * nativeGaussianMass (Q θ))⁻¹)).smul_const (f θ)
  · have eval (θ : Ω) : (∫ y : X, ‖nativeGaussianProfile J (Q θ) y • f θ‖) =
        ‖J⁻¹‖ * ‖f θ‖ := by
      have pos := nativeGaussianMass_pos _ (definite θ)
      simp only [nativeGaussianProfile,norm_smul,norm_mul]
      simp_rw [Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
      rw [integral_mul_const,integral_const_mul]
      change ‖(J*nativeGaussianMass (Q θ))⁻¹‖ * nativeGaussianMass (Q θ) * ‖f θ‖ = _
      rw [mul_inv_rev,norm_mul,Real.norm_eq_abs (nativeGaussianMass (Q θ))⁻¹,
        abs_of_pos (inv_pos.mpr pos)]
      field_simp [pos.ne'] <;> ring
    change Integrable (fun θ ↦ ∫ y : X, ‖nativeGaussianProfile J (Q θ) y • f θ‖) law
    simp_rw [eval]
    exact fi.norm.const_mul ‖J⁻¹‖

end Offset

section Law
variable {n k : ℕ} {M Ω I : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace Ω] [Fintype I]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
variable {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F e σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}
local notation "Slots" => (fun z : «D».domain ↦ (a : Fin (A z).count) × Fin ((A z).menu a).count)

/-- The same primitive slot is named on each active fiber. Updating
the evaluation center leaves the complete global positions untouched. -/
def MaterialPrimarySource.atNativeCenter (L : MaterialPrimarySource A) (x : X) : MaterialPrimarySource A :=
  { L with center := x }

/-- The site name comes from the original active cover on its open
domain. Thus the resulting table proves its own election identity. -/
def spatialMaterialName (labels : ∀ z : «D».domain, I ≃ Slots z) (a : I) (x : X) :
    Option ((z : «D».domain) × (b : Fin (A z).count) × Fin ((A z).menu b).count) :=
  if h : x ∈ «D».domain then some ⟨⟨x,h⟩,labels ⟨x,h⟩ a⟩ else none

theorem spatialMaterialName_center (labels : ∀ z : «D».domain, I ≃ Slots z) (z : «D».domain) (a : I) :
    spatialMaterialName labels a z.1 = some ⟨z,labels z a⟩ := dif_pos z.property

/-- The radial density is normalized against the actual native volume.
The Jacobian remains explicit, and can depend on the allowed center. -/
def spatialGaussianProfile (J : X → ℝ) (x y : X) : ℝ :=
  (J x * (∫ u : X, Real.exp (-(1:ℝ)*‖u‖^2)))⁻¹ * Real.exp (-(1:ℝ)*‖y‖^2)

theorem spatialGaussianProfile_mass (J : X → ℝ) {x : X} (active : J x ≠ 0) :
    J x * (∫ y, spatialGaussianProfile J x y) = 1 := by
  let m := ∫ y : X, Real.exp (-(1:ℝ)*‖y‖^2)
  have pos : 0 < m := by
    dsimp only [m]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm zero_lt_one]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos zero_lt_one) _
  change J x * (∫ y : X, (J x*m)⁻¹*Real.exp (-(1:ℝ)*‖y‖^2)) = 1
  rw [integral_const_mul]
  change J x*((J x*m)⁻¹*m) = 1
  field_simp [active,pos.ne']

theorem spatialGaussianProfile_integrable (J : X → ℝ) (x : X) :
    Integrable (spatialGaussianProfile J x) :=
  (integrable_floor_gaussian n zero_lt_one).const_mul _

/-- Choose Lebesgue measure as the native offset measure. The original
angular fibers and their true leading tensors supply the second
factor of the product integral. Their total masses are not changed. -/
def spatialGaussianMeasure (labels : ∀ z : «D».domain, I ≃ Slots z) (a : I) (x : X)
    (J : X → ℝ) (positive : ∀ y ∈ «D».domain, J y ≠ 0)
    (T : Cov ≃L[ℝ] Cov) (finite : ∀ z b l, IsFiniteMeasure (((A z).menu b).law l)) :
    GaussianSourceMeasure («D» := «D») (Ω := Ω) A where
  center := x
  assign := spatialMaterialName labels a
  jacobian := J
  measure := volume
  transport := T
  profile y u _ := spatialGaussianProfile J y u
  mass y z b l read θ := by
    have h : y ∈ «D».domain := by
      by_contra off
      simp [spatialMaterialName,off] at read
    exact spatialGaussianProfile_mass J (positive y h)
  integrableProfile y z b l _ := by
    letI : IsFiniteMeasure (((A z).menu b).law l) := finite z b l
    exact (spatialGaussianProfile_integrable J y).smul_prod (((A z).menu b).integrable l)
  sigmaNative := inferInstance
  sigmaAngular z b l := by letI := finite z b l; infer_instance

/-- Haar may first be restricted and reweighted on the original angular
body. Finiteness follows from its compact support and the density cap,
regardless of the value of its total mass. -/
theorem spatialMaterial_menu_finite {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (haar : Measure P) [haar.IsAddHaarMeasure]
    {K B : Set P} (hk : IsCompact K) (hb : MeasurableSet B) (inside : B ⊆ K)
    (w : P → ℝ≥0∞) (C : ℝ≥0) (cap : w ≤ᵐ[haar.restrict B] fun _ ↦ (C:ℝ≥0∞)) :
    IsFiniteMeasure ((haar.restrict B).withDensity w) :=
  (weightedHaar_compact_source haar hk hb inside w C cap).1

/-- Evaluate a fixed finite family of sources at each observation. The
dependence on z is genuine even in a single chart. Both position germs
and every angular coefficient still come from the same mother source. -/
def centeredSpatialTable (labels : ∀ z : «D».domain, I ≃ Slots z) (source : I → MaterialPrimarySource A)
    (named : ∀ a, (source a).site = spatialMaterialName labels a) : MaterialPrimaryTable A where
  source z b l := (source ((labels z).symm ⟨b,l⟩)).atNativeCenter z.1
  elected z b l := by
    change (source _).site z.1 = _
    rw [named,spatialMaterialName_center,(labels z).apply_symm_apply]

theorem centeredSpatialTable_nativeTerm (labels : ∀ z : «D».domain, I ≃ Slots z)
    (source : I → MaterialPrimarySource A) (named : ∀ a, (source a).site = spatialMaterialName labels a)
    (z : «D».domain) (a : I) (t : MeanIntensityField A) (j r : ℕ) (y : X) :
    ((centeredSpatialTable labels source named).source z (labels z a).1 (labels z a).2).nativeTerm t j r y =
      (source a).transport (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r
        ((source a).toTaylor.centerAmplitude t j y) z.1 (fun _ ↦ -y)) := by
  change ((source ((labels z).symm (labels z a))).atNativeCenter z.1).nativeTerm t j r y = _
  rw [(labels z).symm_apply_apply]
  rfl

end Law

section Observation
variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {d : ℝ // 0 < d}

private def offsetEval (T : B →L[ℝ] B) (r : ℕ) (y : X) : ((X × X) [×r]→L[ℝ] B) →L[ℝ] B :=
  T.comp (((r.factorial:ℝ)⁻¹) • ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ X × X) B
    (fun _ ↦ (-y,(0:X))))

private theorem offsetEval_norm (T : B →L[ℝ] B) (r : ℕ) (y : X) :
    ‖offsetEval T r y‖ ≤ (‖T‖*|(r.factorial:ℝ)⁻¹|)*‖y‖^r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro g
  change ‖T (((r.factorial:ℝ)⁻¹) • g (fun _ ↦ (-y,0)))‖ ≤ _
  apply (T.le_opNorm _).trans
  rw [norm_smul,Real.norm_eq_abs]
  have eval := g.le_opNorm (fun _ ↦ (-y,(0:X)))
  simp only [Prod.norm_def,norm_neg,norm_zero,max_eq_left (norm_nonneg _),Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at eval
  calc
    _ ≤ ‖T‖*(|(r.factorial:ℝ)⁻¹| *(‖g‖*‖y‖^r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eval (abs_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

def signedSpatialMoment (T : B →L[ℝ] B) (r : ℕ) (H : X × X → B) (p : X × X) : B :=
  offsetEval T r p.2 (iteratedFDeriv ℝ r H p)

theorem signedSpatialMoment_smooth (T : B →L[ℝ] B) (r : ℕ) (H : X × X → B) (sf : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (signedSpatialMoment T r H) := by
  have ev : ContDiff ℝ ∞ (fun t : ((X × X) [×r]→L[ℝ] B) × (Fin r → X × X) ↦ t.1 t.2) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ ContinuousMultilinearMap.analyticAt_apply.contDiffAt
  have jets := sf.iteratedFDeriv_right (m := ∞) (i := r) (by simp)
  have dirs : ContDiff ℝ ∞ (fun p : X × X ↦ (fun _ : Fin r ↦ (-p.2,(0:X)))) :=
    contDiff_pi.mpr fun _ ↦ contDiff_snd.neg.prodMk contDiff_const
  exact T.contDiff.comp ((ev.comp (jets.prodMk dirs)).const_smul ((r.factorial:ℝ)⁻¹))

private theorem nativeFreeze {B' : Type*} [NormedAddCommGroup B'] [NormedSpace ℝ B']
    (f : X × X → B') (sf : ContDiff ℝ ∞ f) (z y : X) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x ↦ f (x,y)) z = (iteratedFDeriv ℝ j f (z,y)).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.inl ℝ X X) := by
  let b : X × X := (0,y)
  have grid (x : X) : b+ContinuousLinearMap.inl ℝ X X x = (x,y) := by simp [b]
  simpa only [grid] using material_affine_slice_jet f sf b (ContinuousLinearMap.inl ℝ X X) z j

/-- Differentiating the moving evaluation center leaves the vector -y
fixed in each of the r signed slots. Hence exactly k+r derivatives of
the full coefficient enter the kth observation derivative. -/
theorem signedSpatialMoment_price (T : B →L[ℝ] B) (r k : ℕ) (H : X × X → B)
    (sh : ContDiff ℝ ∞ H) (x y : X) :
    ‖iteratedFDeriv ℝ k (fun z ↦ signedSpatialMoment T r H (z,y)) x‖ ≤
      ((‖T‖*|(r.factorial:ℝ)⁻¹|)*‖y‖^r)*‖iteratedFDeriv ℝ (k+r) H (x,y)‖ := by
  let G := iteratedFDeriv ℝ r H
  have sg : ContDiff ℝ ∞ G := sh.iteratedFDeriv_right (m := ∞) (i := r) (by simp)
  let L := offsetEval T r y
  change ‖iteratedFDeriv ℝ k (L ∘ (fun z ↦ G (z,y))) x‖ ≤ _
  have slice : ContDiff ℝ ∞ (fun z : X ↦ G (z,y)) :=
    sg.comp (contDiff_id.prodMk contDiff_const)
  rw [L.iteratedFDeriv_comp_left slice.contDiffAt (by simp)]
  apply (L.norm_compContinuousMultilinearMap_le _).trans
  apply mul_le_mul (offsetEval_norm T r y) _ (norm_nonneg _) (by positivity)
  rw [nativeFreeze G sg]
  apply ((iteratedFDeriv ℝ k G (x,y)).norm_compContinuousLinearMap_le _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ X X))).trans
  exact (material_jet_tower_norm H (x,y) r k).le

/-- Form observation rows from the joint width coefficient. The native
measure is the volume used to construct the source. The polynomial
growth of all signed spatial slots is paid in that same measure. -/
def signedSpatialMoment_rows (T : B →L[ℝ] B) (N r : ℕ) (H : X × X → B) (smooth : ContDiff ℝ ∞ H)
    {O : Set X} (op : IsOpen O) {a C : ℝ} (pos : 0 < a) (nonneg : 0 ≤ C)
    (paid : ∀ x ∈ O, ∀ y k, k ≤ N+r → ‖iteratedFDeriv ℝ k H (x,y)‖ ≤ C*Real.exp (-a*‖y‖^2))
    (v : Pos) (hv : (v:ℝ) ≤ 1) (f : X → X → B)
    (actual : ∀ x ∈ O, ∀ y, f y x = signedSpatialMoment T r H (x,y)) :
    MaterialIntegralRows N v O volume f := by
  let rfee := ‖T‖*|(r.factorial:ℝ)⁻¹| *C
  let b := (r.factorial:ℝ)*Real.exp (1+1/(2*a))
  let E := fun y : X ↦ (rfee*b)*Real.exp (-(a/2)*‖y‖^2)
  have cost : 0 ≤ rfee := mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) nonneg
  let G := signedSpatialMoment T r H
  have sg := signedSpatialMoment_smooth T r H smooth
  have germs (x : X) (hx : x ∈ O) (y : X) : f y =ᶠ[𝓝 x] fun u ↦ G (u,y) :=
    by
      filter_upwards [op.mem_nhds hx] with z hz
      exact actual z hz y
  refine {
    openDomain := op
    regular := ae_of_all _ fun y ↦ (sg.comp (contDiff_id.prodMk contDiff_const)).contDiffOn.congr
      (fun x hx ↦ actual x hx y)
    envelope := fun _ ↦ E
    integrable := fun _ _ ↦ (integrable_floor_gaussian n (half_pos pos)).const_mul _
    nonnegative := fun _ _ ↦ ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg cost (by dsimp [b]; positivity)) (Real.exp_pos _).le
    measurable := ?_
    bound := ?_ }
  · intro k hk x hx
    let L : ((X × X) [×k]→L[ℝ] B) →L[ℝ] (X [×k]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ X X)
    have read : (fun y ↦ iteratedFDeriv ℝ k (f y) x) = fun y ↦ L (iteratedFDeriv ℝ k G (x,y)) := by
      funext y
      exact (((germs x hx y).iteratedFDeriv ℝ k).eq_of_nhds).trans (nativeFreeze G sg x y k)
    rw [read]
    exact (L.continuous.comp ((sg.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · intro k hk
    apply ae_of_all
    intro y x hx
    rw [((germs x hx y).iteratedFDeriv ℝ k).eq_of_nhds]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le hv)).trans
    apply (signedSpatialMoment_price T r k H smooth x y).trans
    have raw := paid x hx y (k+r) (by omega)
    have polynomial : ‖y‖^r*Real.exp (-a*‖y‖^2) ≤ b*Real.exp (-(a/2)*‖y‖^2) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖y‖ ≤ 1+‖y‖) r)
        (Real.exp_pos _).le).trans (absorb_gaussian_power r pos ‖y‖ (norm_nonneg _))
    calc
      _ ≤ ((‖T‖*|(r.factorial:ℝ)⁻¹|)*‖y‖^r)*(C*Real.exp (-a*‖y‖^2)) := mul_le_mul_of_nonneg_left raw (by positivity)
      _ = rfee*(‖y‖^r*Real.exp (-a*‖y‖^2)) := by dsimp [rfee]; ring
      _ ≤ rfee*(b*Real.exp (-(a/2)*‖y‖^2)) := mul_le_mul_of_nonneg_left polynomial cost
      _ = _ := (mul_assoc _ _ _).symm

end Observation

section Regularity
variable {Z B Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [CompleteSpace B] [MeasurableSpace Θ] {O : Set Z} {μ : Measure Θ} {f : Θ → Z → B}

/-- In the presence of all finite purchases the integral is genuinely
smooth. At each order use the next actual envelope for differentiation,
including at order zero. -/
theorem materialIntegral_smooth (op : IsOpen O)
    (data : ∀ N, Nonempty (MaterialIntegralRows N ⟨1,one_pos⟩ O μ f)) :
    ContDiffOn ℝ ∞ (fun z ↦ ∫ θ, f θ z ∂μ) O := by
  apply contDiffOn_of_differentiableOn
  intro k _ z hz
  obtain ⟨R⟩ := data (k+1)
  let g := fun x ↦ ∫ θ, iteratedFDeriv ℝ k (f θ) x ∂μ
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ Z) B
  have diff : HasFDerivAt g (∫ θ, fderiv ℝ (iteratedFDeriv ℝ k (f θ)) z ∂μ) z := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := O) (bound := R.envelope (k+1)) (op.mem_nhds hz)
    · filter_upwards [op.mem_nhds hz] with x hx
      exact R.measurable k (Nat.le_succ k) x hx
    · exact R.jet_integrable (Nat.le_succ k) hz
    · exact c.continuous.comp_aestronglyMeasurable (R.measurable (k+1) le_rfl z hz)
    · filter_upwards [R.bound (k+1) le_rfl] with θ bd
      intro x hx
      rw [norm_fderiv_iteratedFDeriv]
      have Bx := bd x hx
      change (1:ℝ)^(k+1) * _ ≤ _ at Bx
      rw [one_pow,one_mul] at Bx
      exact Bx
    · exact R.integrable _ le_rfl
    · filter_upwards [R.regular] with θ sθ
      intro x hx
      apply DifferentiableAt.hasFDerivAt
      apply (sθ.contDiffAt (op.mem_nhds hx)).differentiableAt_iteratedFDeriv
      exact lt_of_lt_of_le (show (k : ℕ∞ω) < ↑(k+1) by exact_mod_cast Nat.lt_succ_self k) (by simp)
  have same : iteratedFDerivWithin ℝ k (fun x ↦ ∫ θ, f θ x ∂μ) O =ᶠ[𝓝 z] g := by
    filter_upwards [op.mem_nhds hz] with x hx
    exact ((iteratedFDerivWithin_of_isOpen k op) hx).trans (R.integral_jet (Nat.le_succ k) hx)
  exact (diff.congr_of_eventuallyEq same).differentiableAt.differentiableWithinAt

end Regularity

/-- A directional Taylor remainder can be differentiated in a second
parameter with the interval of integration held fixed. -/
private theorem interval_center_jet {m : ℕ} {Z B : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (H : ℝ × Z → B) (smooth : ContDiff ℝ ∞ H) {d : ℝ} (hd : 0 < d)
    (z : Z) (C : ℝ)
    (paid : ∀ s ∈ Icc (0:ℝ) d, ‖iteratedFDeriv ℝ m (fun x ↦ H (s,x)) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun x ↦ ∫ s in (0:ℝ)..d, H (s,x)) z‖ ≤ C*d := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 d)
  letI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let I := ContinuousLinearMap.inr ℝ ℝ (Z)
  let pull := fun k : ℕ ↦ (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k ↦ I) :
    ((ℝ × Z) [×k]→L[ℝ] B) →L[ℝ] (Z [×k]→L[ℝ] B))
  have sectionJet (k : ℕ) (s : ℝ) (x : Z) :
      iteratedFDeriv ℝ k (fun y ↦ H (s,y)) x = pull k (iteratedFDeriv ℝ k H (s,x)) := by
    have point (y : Z) : (s,0)+I y = (s,y) := by simp [I]
    have h := material_affine_slice_jet H smooth (s,0) I x k
    simp only [point] at h
    exact h
  have joint (k : ℕ) : Continuous (fun w : ℝ × Z ↦ iteratedFDeriv ℝ k (fun y ↦ H (w.1,y)) w.2) := by
    simp only [sectionJet]
    exact (pull k).continuous.comp ((smooth.iteratedFDeriv_right (i := k) (m := ∞) (by simp)).continuous)
  have compact : IsCompact (Icc (0:ℝ) d ×ˢ closedBall z 1) := isCompact_Icc.prod (isCompact_closedBall _ _)
  choose fee price using fun k : ℕ ↦ compact.exists_bound_of_continuousOn (joint k).continuousOn
  have inμ : ∀ᵐ s ∂μ, s ∈ Ioc (0:ℝ) d := ae_restrict_mem measurableSet_Ioc
  let rows : MaterialIntegralRows m ⟨1,one_pos⟩ (ball z 1) μ (fun s x ↦ H (s,x)) := {
    openDomain := isOpen_ball
    regular := ae_of_all _ (fun _ ↦ (smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffOn)
    measurable := fun k _ x _ ↦ ((joint k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    envelope := fun k _ ↦ |fee k|
    integrable := fun _ _ ↦ integrable_const _
    nonnegative := fun _ _ ↦ ae_of_all _ (fun _ ↦ abs_nonneg _)
    bound := fun k _ ↦ inμ.mono (fun s hs x hx ↦ by
      simpa only [one_pow,one_mul] using (price k (s,x) ⟨⟨hs.1.le,hs.2⟩,ball_subset_closedBall hx⟩).trans
        (le_abs_self _)) }
  have same : (fun x ↦ ∫ s in (0:ℝ)..d, H (s,x)) = fun x ↦ ∫ s, H (s,x) ∂μ :=
    funext (fun _ ↦ intervalIntegral.integral_of_le hd.le)
  rw [same,rows.integral_jet (j := m) le_rfl (mem_ball_self one_pos)]
  have bound := norm_integral_le_of_norm_le_const (μ := μ) (inμ.mono (fun s hs ↦ paid s ⟨hs.1.le,hs.2⟩))
  have mass : μ.real univ = d := by
    change (volume.restrict (Ioc (0:ℝ) d) univ).toReal = d
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hd.le]
  simpa only [mass] using bound

private theorem affine_taylor_center_jet {m q : ℕ} {Z U B : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (H : U → B) (smooth : ContDiff ℝ ∞ H) (p v : U) (J : Z →L[ℝ] U) (z : Z)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (paid : ∀ s ∈ Icc (0:ℝ) d, ‖iteratedFDeriv ℝ (m+(q+1)) H (p+J z+s • v)‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun x ↦ H (p+J x+d • v) -
      ∑ l ∈ Finset.range (q+1), (d^l*(l.factorial:ℝ)⁻¹) •
        iteratedFDeriv ℝ l H (p+J x) (fun _ ↦ v)) z‖ ≤
      (‖v‖^(q+1)*‖J‖^m*C)*d^(q+1)/(q.factorial:ℝ) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (q+1) ↦ U) B (fun _ ↦ v)
  let row := fun w ↦ ev (iteratedFDeriv ℝ (q+1) H w)
  have deriv := smooth.iteratedFDeriv_right (i := q+1) (m := ∞) (by simp)
  have sr : ContDiff ℝ ∞ row := ev.contDiff.comp deriv
  let ker := fun w : ℝ × Z ↦ ((d-w.1)^q/(q.factorial:ℝ)) • row (p+J w.2+w.1 • v)
  have sk : ContDiff ℝ ∞ ker :=
    (((contDiff_const.sub contDiff_fst).pow q).div_const _).smul
      (sr.comp ((contDiff_const.add (J.contDiff.comp contDiff_snd)).add (contDiff_fst.smul contDiff_const)))
  have same (x : Z) : H (p+J x+d • v) -
      ∑ l ∈ Finset.range (q+1), (d^l*(l.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ l H (p+J x) (fun _ ↦ v) =
      ∫ s in (0:ℝ)..d, ker (s,x) := by
    let f := fun s : ℝ ↦ H (p+J x+s • v)
    have sf : ContDiff ℝ ∞ f := smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    let line := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have point (s : ℝ) : (p+J x)+line s = p+J x+s • v := by simp [line]
    have jets (l : ℕ) (s : ℝ) (hs : s ∈ Icc 0 d) :
        iteratedDerivWithin l f (Icc 0 d) s = iteratedFDeriv ℝ l H (p+J x+s • v) (fun _ ↦ v) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hd) (sf.contDiffAt.of_le (by simp)) hs,
        iteratedDeriv_eq_iteratedFDeriv]
      have slice := material_affine_slice_jet H smooth (p+J x) line s l
      simp only [point] at slice
      rw [slice]
      simp [line]
    have rem := taylor_integral_remainder (x₀ := (0:ℝ)) (x := d) (n := q) (f := f)
      (sf.of_le (by simp)).contDiffOn
    rw [uIcc_of_le hd.le] at rem
    have polynomial : taylorWithinEval f q (Icc 0 d) 0 d =
        ∑ l ∈ Finset.range (q+1), (d^l * (l.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ l H (p+J x) (fun _ ↦ v) := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [jets l 0 ⟨le_rfl,hd.le⟩]
      simp only [zero_smul,add_zero,sub_zero,mul_comm]
    rw [←polynomial]
    apply rem.trans
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hd.le] at hs
    dsimp only
    rw [jets _ s hs]
    rfl
  have normEv : ‖ev‖ ≤ ‖v‖^(q+1) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (norm_nonneg _) _)
    intro h
    change ‖h (fun _ ↦ v)‖ ≤ ‖v‖^(q+1)*‖h‖
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm] using h.le_opNorm (fun _ : Fin (q+1) ↦ v)
  have bound (s : ℝ) (hs : s ∈ Icc 0 d) : ‖iteratedFDeriv ℝ m (fun x ↦ ker (s,x)) z‖ ≤
      (d^q/(q.factorial:ℝ))*(‖v‖^(q+1)*‖J‖^m*C) := by
    let base := p+s • v
    have point (x : Z) : base+J x = p+J x+s • v := by dsimp [base]; abel
    have field : (fun x ↦ ker (s,x)) = ((d-s)^q/(q.factorial:ℝ)) • (fun x ↦ row (base+J x)) := by
      funext x
      simp only [ker,Pi.smul_apply,point]
    have along : ContDiff ℝ ∞ (fun x ↦ row (base+J x)) :=
      sr.comp (contDiff_const.add J.contDiff)
    rw [field,iteratedFDeriv_const_smul_apply (along.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (by positivity)),
      material_affine_slice_jet row sr base J z m]
    apply mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) _)
      (by positivity)) _ (norm_nonneg _) (by positivity)
    apply ((iteratedFDeriv ℝ m row (base+J z)).norm_compContinuousLinearMap_le _).trans
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    change ‖iteratedFDeriv ℝ m (ev ∘ iteratedFDeriv ℝ (q+1) H) (base+J z)‖ * ‖J‖^m ≤ _
    rw [ev.iteratedFDeriv_comp_left deriv.contDiffAt (by simp),point]
    apply (mul_le_mul_of_nonneg_right (ev.norm_compContinuousMultilinearMap_le _) (by positivity)).trans
    rw [material_jet_tower_norm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul normEv (paid s hs) (norm_nonneg _) (by positivity))
      (by positivity : 0 ≤ ‖J‖^m)).trans_eq (by ring)
  rw [funext same]
  exact (interval_center_jet ker sk hd z _ bound).trans_eq (by rw [pow_succ]; ring)

section Mothers
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Phase" => ℝ × X
local notation "Par" => P × Phase
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable (Kθ : Set P)

/-- The unchanged compact restriction of the original additive Haar
measure, on the subtype of possible angle parameters. -/
def compactMaterialHaar (haar : Measure P) : Measure Kθ :=
  (haar.restrict Kθ).comap ((↑) : Kθ → P)

theorem compactMaterialHaar_spec (haar : Measure P) [haar.IsAddHaarMeasure] (compact : IsCompact Kθ) :
    IsFiniteMeasure (compactMaterialHaar Kθ haar) ∧
      (compactMaterialHaar Kθ haar).map ((↑) : Kθ → P) = haar.restrict Kθ := by
  obtain ⟨_,finite,push⟩ := weightedHaar_compact_source haar compact compact.measurableSet (Subset.rfl)
    (fun _ ↦ (1:ℝ≥0∞)) (1 : ℝ≥0) (ae_of_all _ fun _ ↦ by simp)
  simpa [compactMaterialHaar,withDensity_const] using And.intro finite push

variable {Kθ}

/-- The original law may vary with the native center and with the same
physical label. Its finite total follows from the compact angle and
the actual continuous density on that angle. -/
theorem compactMaterialHaar_weight_finite (ν : Measure Kθ) [IsFiniteMeasure ν] [CompactSpace Kθ]
    (w : Kθ → ℝ≥0) (cw : Continuous w) :
    IsFiniteMeasure (ν.withDensity (fun θ ↦ (w θ : ℝ≥0∞))) := by
  obtain ⟨a,bd⟩ := (isCompact_univ : IsCompact (univ : Set Kθ)).exists_bound_of_continuousOn
    ((NNReal.continuous_coe.comp cw).continuousOn)
  let C := Real.toNNReal |a|
  have cap : ∀ᵐ θ ∂ν, (w θ : ℝ≥0∞) ≤ C := ae_of_all _ fun θ ↦ by
    apply ENNReal.coe_le_coe.mpr
    change (w θ:ℝ) ≤ (C:ℝ)
    rw [Real.coe_toNNReal _ (abs_nonneg a)]
    have bound : |(w θ : ℝ)| ≤ a := by
      rw [← Real.norm_eq_abs]
      exact bd θ (mem_univ θ)
    exact (le_abs_self _).trans (bound.trans (le_abs_self a))
  have dom : ν.withDensity (fun θ ↦ (w θ : ℝ≥0∞)) ≤ C • ν := by
    rw [← show (C : ℝ≥0∞) • ν = C • ν from rfl]
    simpa only [withDensity_const] using withDensity_mono cap
  exact isFiniteMeasure_of_le _ dom

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
local notation "Slots" => (fun z : «D».domain ↦ (b : Fin (A z).count) × Fin ((A z).menu b).count)

/-- A fixed physical list may be read at every observation, with the
locally active menu naming the same fixed label. The input laws are
identities of measures at these labels. Each original Jacobian and
transport belongs to its own source chart. -/
structure SpatialGaussianFamily (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ) (I : Type*) [Fintype I] where
  labels : ∀ z : «D».domain, I ≃ ((b : Fin (A z).count) × Fin ((A z).menu b).count)
  haar : Measure P
  additiveHaar : haar.IsAddHaarMeasure
  compactAngle : IsCompact Kθ
  weights : I → X → Kθ → ℝ≥0
  weightsContinuous : ∀ a x, Continuous (weights a x)
  law : ∀ z : «D».domain, ∀ a : I,
    ((A z).menu (labels z a).1).law (labels z a).2 = (compactMaterialHaar Kθ haar).withDensity
      (fun θ ↦ (weights a z.1 θ : ℝ≥0∞))
  jacobian : I → X → ℝ
  nonzeroJacobian : ∀ a x, x ∈ «D».domain → jacobian a x ≠ 0
  transport : I → Cov ≃L[ℝ] Cov
  menu : I → CenteredGaussianMenu Kθ n
  measurableDamping : ∀ a x, Measurable (fun p : X × Kθ ↦ ((menu a).mark p.2 (0,x)).damping p.1 p.1)
  positiveDamping : ∀ a x, x ∈ «D».domain → ∀ θ (y : X), y ≠ 0 → 0 < ((menu a).mark θ (0,x)).damping y y
  centers : I → Set X
  offsets : I → Set X
  radius : I → ℝ → ℝ
  plan (a) : GaussianSourcePlan (menu a) site i (centers a) (offsets a) (radius a)
  shrink : ∀ a, Tendsto (radius a) (𝓝[>] (0:ℝ)) (𝓝 0)
  order : ℕ

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I)

abbrev law₀ : Measure Kθ := compactMaterialHaar Kθ G.haar

theorem law₀_finite : IsFiniteMeasure G.law₀ := by
  letI := G.additiveHaar
  exact (compactMaterialHaar_spec _ G.haar G.compactAngle).1

include G in
theorem allLawsFinite (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count) :
    IsFiniteMeasure (((A z).menu b).law l) := by
  letI := G.law₀_finite
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  suffices h : ∀ u : Slots z, IsFiniteMeasure (((A z).menu u.1).law u.2) by exact h ⟨b,l⟩
  intro u
  obtain ⟨a,rfl⟩ := (G.labels z).surjective u
  rw [G.law z a]
  exact compactMaterialHaar_weight_finite G.law₀ _ (G.weightsContinuous a z.1)

/-- The normalized offset profile is built from the actual Hessian at the
actual angle. Its integral pays the Jacobian against the original volume. -/
def measureData (a : I) : GaussianSourceMeasure A where
  center := 0
  assign := spatialMaterialName G.labels a
  jacobian := G.jacobian a
  measure := volume
  transport := G.transport a
  profile x y θ := nativeGaussianProfile (G.jacobian a x) ((G.menu a).mark θ (0,x)).damping y
  mass x z b l named θ := by
    have hx : x ∈ «D».domain := by
      by_contra off
      simp [spatialMaterialName,off] at named
    exact nativeGaussianProfile_normalized (G.nonzeroJacobian a x hx) _ (G.positiveDamping a x hx θ)
  integrableProfile x z b l named := by
    have hx : x ∈ «D».domain := by
      by_contra off
      simp [spatialMaterialName,off] at named
    letI := G.allLawsFinite z b l
    exact nativeGaussianProfile_tensor_integrable _ (G.nonzeroJacobian a x hx) _ (G.measurableDamping a x)
      (G.positiveDamping a x hx) _ (((A z).menu b).integrable l)
  sigmaNative := inferInstance
  sigmaAngular z b l := by letI := G.allLawsFinite z b l; infer_instance

variable (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

def mother (a : I) : MaterialPrimarySource A :=
  (G.plan a).materialFromEnergy (G.measureData a) (pol a) G.order (G.shrink a)

def table : MaterialPrimaryTable A :=
  centeredSpatialTable G.labels (G.mother pol) (fun _ ↦ rfl)

theorem table_native (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count) :
    ((G.table pol).source z b l).nativeMeasure = volume := rfl

theorem mother_law (a : I) (z : «D».domain) : (G.mother pol a).siteLaw z.1 =
    G.law₀.withDensity (fun θ ↦ (G.weights a z.1 θ : ℝ≥0∞)) := by
  have name : (G.mother pol a).site z.1 = some ⟨z,G.labels z a⟩ :=
    spatialMaterialName_center G.labels z a
  unfold MaterialPrimarySource.siteLaw
  rw [name]
  exact G.law z a

theorem mother_intensity (a : I) (z : «D».domain) (t : MeanIntensityField A) :
    (G.mother pol a).siteIntensity t z.1 = t z (G.labels z a).1 (G.labels z a).2 := by
  have name : (G.mother pol a).site z.1 = some ⟨z,G.labels z a⟩ :=
    spatialMaterialName_center G.labels z a
  unfold MaterialPrimarySource.siteIntensity
  rw [name]

/-- Primitive extensions through a common center buffer. The mark is
identified before the Hermitian tensor is formed. The factor identifies
only the three scalar inputs. Nothing here estimates a derivative of
either the angular expectation or the native integrand. -/
structure Coefficients (a : I) (t : MeanIntensityField A) where
  buffer : Set Phase
  openBuffer : IsOpen buffer
  centers : ∀ z ∈ «D».domain, ((0:ℝ),z) ∈ buffer
  inside : ∀ z ∈ buffer, z.2 ∈ «D».domain
  placed : ∀ z ∈ buffer, z.2 ∈ (G.plan a).tube.centerWindow
  raw : Par → PolynomialMark (Fin (G.menu a).size) n (criticalDim n)
  smooth : PolynomialMarkSmooth raw
  marks : ∀ z ∈ buffer, ∀ θ : Kθ, raw (θ.val,z) = (G.menu a).mark θ z
  density : Par → ℝ
  smoothDensity : ContDiff ℝ ∞ density
  certified : ∀ z (hz : z ∈ buffer), ∀ θ : Kθ, density (θ.val,z) =
    (t ⟨z.2,inside z hz⟩ (G.labels ⟨z.2,inside z hz⟩ a).1 (G.labels ⟨z.2,inside z hz⟩ a).2 *
      G.jacobian a z.2) * (G.weights a z.2 θ : ℝ)
  compactCenters : Set X
  compact : IsCompact compactCenters
  contains : «D».domain ⊆ compactCenters
  definite : ∀ p ∈ Kθ, ∀ x ∈ compactCenters, ∀ y : X, y ≠ 0 → 0 < (raw (p,(0,x))).damping y y

namespace Coefficients
variable {G pol} {a : I} {t : MeanIntensityField A} (E : G.Coefficients a t)

/-- The angular law's change of variables is the identity of the
original compact material parameters. All inputs of the realization
are now constructed, including measurability of the physical slot. -/
def realization : GaussianSourcePlan.AngularMaterialRealization (G.plan a) (G.measureData a) (pol a)
    G.order (G.shrink a) t G.law₀ ((↑) : Kθ → P) E.raw E.density E.buffer where
  angle _ := id
  weight := G.weights a
  measurableWeight z _ := (G.weightsContinuous a z.2).aemeasurable
  measurableAngle _ _ := measurable_id.aemeasurable
  originalLaw z hz := by
    rw [Measure.map_id]
    exact G.mother_law pol a ⟨z.2,E.inside z hz⟩
  center := E.placed
  mark x := ae_of_all _ fun θ d hit ↦ E.marks (d,x) hit θ
  factor x := ae_of_all _ fun θ d hit ↦ by
    rw [E.certified (d,x) hit θ]
    change _ = ((G.mother pol a).siteIntensity t x * G.jacobian a x) * _
    rw [G.mother_intensity pol a ⟨x,E.inside _ hit⟩ t]
  measurableSlot z hz y := by
    let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
    let g := G.menu a
    let value := fun p : P ↦ T (fun j : Fin n × Fin n ↦ (E.raw (p,z)).cutSlot g.cutoff g.coordinate
      g.grade g.multi 0 y (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))
    have smooth : ContDiff ℝ ∞ value := by
      apply T.contDiff.comp
      apply contDiff_pi.mpr
      intro j
      exact (PolynomialMark.cutSlot_joint E.raw E.smooth g.cutoff g.regularCutoff g.coordinate g.grade g.multi
        (fun _ ↦ 0) contDiff_const (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)).comp
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    have equal : (fun θ ↦ (G.mother pol a).resolved z.2 y θ z.1) = fun θ : Kθ ↦ value θ.val := by
      funext θ
      change (if z.2 ∈ (G.plan a).tube.centerWindow then _ else _) = _
      rw [if_pos (E.placed z hz)]
      dsimp only [value]
      rw [E.marks z hz θ] <;> rfl
    rw [show (fun θ ↦ ((G.plan a).materialFromEnergy (G.measureData a) (pol a) G.order (G.shrink a)).resolved z.2 y θ z.1) =
        (fun θ : Kθ ↦ value θ.val) from equal]
    exact (smooth.continuous.comp continuous_subtype_val).aestronglyMeasurable

/-- There is no assumption of a uniform lower eigenvalue over the
observer. Positivity of the actual continuum model on the compact
fiber at width zero suffices for pricing every zero-width jet. -/
theorem floor : ∃ c > 0, ∀ p ∈ Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters), ∀ y : X,
    c*‖y‖^2 ≤ (E.raw p).damping y y := by
  apply exists_spatialGaussian_floor E.raw E.smooth _ (G.compactAngle.prod (isCompact_singleton.prod E.compact))
  intro p hp y hy
  rcases p with ⟨θ,d,x⟩
  obtain ⟨hθ,hd,hx⟩ := hp
  have h : d = 0 := hd
  subst d
  exact E.definite θ hθ x hx y hy

/-- On a compact set of observing centers, a common positive width keeps
the actual angular marks in their placement buffer and their damping
uniformly coercive on a compact neighborhood of those centers. -/
theorem exists_buffered_angular_menu (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ K : Set X, IsCompact K ∧ centers ⊆ interior K ∧
      Icc (-r) r ×ˢ K ⊆ E.buffer ∧ ∃ c > 0, ∀ p ∈ Kθ ×ˢ (Icc (-r) r ×ˢ K), ∀ y : X,
        c * ‖y‖^2 ≤ (E.raw p).damping y y := by
  obtain ⟨c,hc,base⟩ := E.floor
  let diff := fun p : Par ↦ (E.raw p).damping - (E.raw (p.1,(0,p.2.2))).damping
  let U : Set Par := {p | ‖diff p‖ < c/2}
  have smooth₀ : Continuous (fun p : Par ↦ (E.raw (p.1,(0,p.2.2))).damping) :=
    E.smooth.damping.continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  have openU : IsOpen U := isOpen_lt (E.smooth.damping.continuous.sub smooth₀).norm continuous_const
  have atZero : Kθ ×ˢ ({(0:ℝ)} ×ˢ centers) ⊆ U := by
    rintro ⟨θ,d,x⟩ ⟨_,hd,_⟩
    have hd' : d = 0 := hd
    subst d
    simpa [U,diff] using half_pos hc
  obtain ⟨angles,W,_,openW,anglesIn,centersIn,uniform⟩ :=
    generalized_tube_lemma G.compactAngle (isCompact_singleton.prod compact) openU atZero
  obtain ⟨s,hs,region,openV,memV,tube⟩ :=
    exists_material_width_tube centers compact (W ∩ E.buffer) (openW.inter E.openBuffer)
      (fun x hx ↦ ⟨centersIn ⟨rfl,hx⟩, E.centers x (inside hx)⟩)
  obtain ⟨K,hK,memK,inV⟩ := exists_compact_between compact openV memV
  let r := min s (G.plan a).cap
  have fit (d : ℝ) (hd : d ∈ Icc (-r) r) (x : X) (hx : x ∈ K) : (d,x) ∈ W ∩ E.buffer :=
    tube d ((abs_le.mpr hd).trans (min_le_left _ _)) x (inV hx)
  refine ⟨r,lt_min hs (G.plan a).positive,min_le_right _ _,K,hK,memK,
    fun p hp ↦ (fit p.1 hp.1 p.2 hp.2).2,c/2,half_pos hc,?_⟩
  rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
  have «near» := fit d hd x hx
  have perturb : ‖diff (θ,(d,x))‖ < c/2 := uniform ⟨anglesIn hθ,«near».1⟩
  have hxD : x ∈ «D».domain := E.inside (d,x) «near».2
  have lower := base (θ,(0,x)) ⟨hθ,rfl,E.contains hxD⟩ y
  let L := diff (θ,(d,x))
  have bound : |L y y| ≤ (c/2) * ‖y‖^2 := calc
    |L y y| = ‖L y y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L y‖ * ‖y‖ := (L y).le_opNorm y
    _ ≤ (‖L‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (L.le_opNorm y) (norm_nonneg _)
    _ = ‖L‖ * ‖y‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right perturb.le (sq_nonneg _)
  have h := (abs_le.mp bound).1
  simp only [L,diff,ContinuousLinearMap.sub_apply] at h
  linarith

/-- The resolved angular integral of the original source has a Gaussian
bound for every joint width, center and offset derivative on the same
positive-width slab. The integral retains the source's center-dependent
law and intensity. The growing spatial cutoff is priced separately. -/
theorem exists_buffered_angular_jet_price (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let F₀ := fun w : Phase × X ↦ GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t w.2 w.1
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ K : Set X, IsCompact K ∧ centers ⊆ interior K ∧
      Icc (-r) r ×ˢ K ⊆ E.buffer ∧ ∃ c > 0,
      (∀ z ∈ Icc (-r) r ×ˢ K, ∀ y : X, ContDiffAt ℝ ∞ F₀ (z,y)) ∧
      ∀ N : ℕ, ∃ C ≥ 0,
        ∀ z ∈ Icc (-r) r ×ˢ K, ∀ y : X, ∀ j ≤ N,
          ‖iteratedFDeriv ℝ j F₀ (z,y)‖ ≤
            (C * G.law₀.real univ) * Real.exp (-(c/2)*‖y‖^2) := by
  intro F₀
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  obtain ⟨r,hr,cap,K,hK,cover,buffer,c,hc,floor⟩ :=
    E.exists_buffered_angular_menu centers compact inside
  let body := Kθ ×ˢ (Icc (-r) r ×ˢ K)
  have closedBody : IsCompact body := G.compactAngle.prod (isCompact_Icc.prod hK)
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity
    body closedBody c hc floor
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let F := gaussianTensorRead T menu
  let H := angularIntegral G.law₀ ((↑) : Kθ → P) F
  have read (w : Phase × X) (hw : w.1 ∈ E.buffer) : F₀ w = H w :=
    GaussianSourcePlan.materialAngularIntegrand_eq E.smooth E.smoothDensity body closedBody c hc floor
      (E.realization (pol := pol)) w.1 hw w.2
  have germ (z : Phase) (hz : z ∈ Icc (-r) r ×ˢ K) (y : X) : F₀ =ᶠ[𝓝 (z,y)] H :=
    by
      filter_upwards [(show ∀ᶠ w : Phase × X in 𝓝 (z,y), w.1 ∈ E.buffer from
        continuous_fst.continuousAt.preimage_mem_nhds (E.openBuffer.mem_nhds (buffer hz)))] with w hw
      exact read w hw
  have smoothH := angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val F
    (gaussianTensorRead_smooth T menu)
  refine ⟨r,hr,cap,K,hK,cover,buffer,c,hc,
    fun z hz y ↦ smoothH.contDiffAt.congr_of_eventuallyEq (germ z hz y),?_⟩
  intro N
  obtain ⟨C,hC,paid⟩ := gaussianTensorRead_price T menu (G.menu a).plateau N
  refine ⟨C,hC,?_⟩
  intro z hz y j hj
  rw [((germ z hz y).iteratedFDeriv ℝ j).eq_of_nhds]
  have allAngles (θ : Kθ) : ‖iteratedFDeriv ℝ j F ((θ.val,z),y)‖ ≤
      C * Real.exp (-(c/2)*‖y‖^2) :=
    paid (θ.val,z) ⟨θ.property,hz⟩ y j hj
  have estimate := angularIntegral_jet_price G.law₀ ((↑) : Kθ → P) continuous_subtype_val F
    (gaussianTensorRead_smooth T menu) (z,y) j (ae_of_all _ allAngles)
  simpa only [H,mul_right_comm] using estimate

include E in
/-- Freeze the offset region before moving the observing center. On this
region the full positive-width angular kernel can be compared with its
zero-width value along the whole physical center segment. Outside it
only the Gaussian tail of the zero-width kernel enters this comparison. -/
theorem exists_shifted_angular_remainder (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let F₀ := fun w : Phase × X ↦ GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t w.2 w.1
    let W := tsupport (G.menu a).cutoff ∪ closedBall (0:X) 1
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0, ∃ c > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ z ∈ centers, ∀ d ∈ Ioc (0:ℝ) r,
      let ρ := G.radius a d
      |d/ρ| ≤ flight → ∀ j ≤ m,
        let err := fun y : X ↦ (if ρ • y ∈ W then iteratedFDeriv ℝ j F₀ ((d,z-d • y),y) else 0) -
          iteratedFDeriv ℝ j F₀ ((0,z),y)
        (∀ y, ‖err y‖ ≤ C*(d+|ρ|^N)*Real.exp (-c*‖y‖^2)) ∧
          ‖∫ y, err y‖ ≤ C*(d+|ρ|^N)*(∫ y : X, Real.exp (-c*‖y‖^2)) := by
  classical
  intro F₀ W
  obtain ⟨r,hr,cap,K,hK,cover,_,c,hc,reg,all⟩ :=
    E.exists_buffered_angular_jet_price (pol := pol) centers compact inside
  have compactW : IsCompact W := (G.menu a).compactCutoff.union (isCompact_closedBall _ _)
  obtain ⟨tube⟩ := exists_gaussianSourceTube centers W (interior K) compact compactW isOpen_interior cover
  let b := c/2
  have hb : 0 < b := half_pos hc
  refine ⟨r,hr,cap,tube.cap,tube.positive,b/2,half_pos hb,?_⟩
  intro m N
  obtain ⟨C,hC,paid⟩ := all (m+1)
  let price := C*G.law₀.real univ
  have price₀ : 0 ≤ price := mul_nonneg hC measureReal_nonneg
  let moment := fun l : ℕ ↦ (l.factorial:ℝ)*Real.exp (1+1/(2*b))
  have pos (l : ℕ) : 0 ≤ moment l := by dsimp [moment]; positivity
  let fee := price * (moment 1 + moment N)
  have fee₀ : 0 ≤ fee := mul_nonneg price₀ (add_nonneg (pos _) (pos _))
  refine ⟨fee,fee₀,?_⟩
  intro z hz d hd ρ flight j hj err
  have hρ : ρ ≠ 0 := ((G.plan a).cutoffScale d ⟨hd.1,hd.2.trans cap⟩).1
  have bound (y : X) : ‖err y‖ ≤ fee*(d+|ρ|^N)*Real.exp (-(b/2)*‖y‖^2) := by
    let start : Phase × X := ((0,z),y)
    let v : Phase × X := ((1,-y),0)
    let row := iteratedFDeriv ℝ j F₀
    have move (s : ℝ) : start+s • v = ((s,z-s • y),y) := by
      simp [start,v,sub_eq_add_neg]
    have absorb (k : ℕ) := absorb_gaussian_power k hb ‖y‖ (norm_nonneg y)
    by_cases active : ρ • y ∈ W
    · have path (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
          (t*d,z-(t*d) • y) ∈ Icc (-r) r ×ˢ K := by
        have magnitude : |-(t*(d/ρ))| ≤ tube.cap := by
          rw [abs_neg,abs_mul,abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans flight
        have shifted := interior_subset (tube.flight _ magnitude z (tube.centers hz) _ active)
        have coeff : -(t*(d/ρ))*ρ = -(t*d) := by field_simp [hρ]
        refine ⟨⟨le_trans (by linarith) (mul_nonneg ht.1 hd.1.le),
          (mul_le_of_le_one_left hd.1.le ht.2).trans hd.2⟩,?_⟩
        simpa only [smul_smul,coeff,neg_smul,sub_eq_add_neg] using shifted
      have segmentHit (w : Phase × X) (hw : w ∈ segment ℝ start (start+d • v)) :
          w.1 ∈ Icc (-r) r ×ˢ K ∧ w.2 = y := by
        rw [segment_eq_image'] at hw
        obtain ⟨s,hs,rfl⟩ := hw
        rw [add_sub_cancel_left]
        change (start+s • d • v).1 ∈ Icc (-r) r ×ˢ K ∧ (start+s • d • v).2 = y
        rw [smul_smul,move]
        exact ⟨path s hs,rfl⟩
      have gradient (w : Phase × X) (hw : w ∈ segment ℝ start (start+d • v)) :
          ‖fderiv ℝ row w‖ ≤ price*Real.exp (-b*‖y‖^2) := by
        change ‖fderiv ℝ (iteratedFDeriv ℝ j F₀) w‖ ≤ _
        rw [← norm_iteratedFDeriv_one,material_jet_tower_norm]
        exact (paid w.1 (segmentHit w hw).1 w.2 (1+j) (by omega)).trans_eq
          (by rw [(segmentHit w hw).2])
      have diff (w : Phase × X) (hw : w ∈ segment ℝ start (start+d • v)) : DifferentiableAt ℝ row w :=
        ((reg w.1 (segmentHit w hw).1 w.2).iteratedFDeriv_right (i := j) (m := ∞)
          (by simp)).differentiableAt (by simp)
      have mv := (convex_segment start (start+d • v)).norm_image_sub_le_of_norm_fderiv_le
        diff gradient (left_mem_segment ..) (right_mem_segment ..)
      have nv : ‖v‖ ≤ 1+‖y‖ := by
        simp only [v,Prod.norm_def,norm_one,norm_neg,norm_zero,max_le_iff]
        constructor
        · constructor <;> linarith [norm_nonneg y]
        · linarith [norm_nonneg y]
      have dist := mul_le_mul_of_nonneg_left nv hd.1.le
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd.1,move] at mv
      have cost : price*moment 1 ≤ fee :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pos N)) price₀
      simp only [err,if_pos active]
      calc
        _ ≤ (price*Real.exp (-b*‖y‖^2))*(d*(1+‖y‖)) :=
          mv.trans (mul_le_mul_of_nonneg_left dist (mul_nonneg price₀ (Real.exp_pos _).le))
        _ = (price*d)*((1+‖y‖)^1*Real.exp (-b*‖y‖^2)) := by ring
        _ ≤ (price*d)*(moment 1*Real.exp (-(b/2)*‖y‖^2)) :=
          mul_le_mul_of_nonneg_left (absorb 1) (mul_nonneg price₀ hd.1.le)
        _ = (price*moment 1)*d*Real.exp (-(b/2)*‖y‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul cost (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)) hd.1.le fee₀)
          (Real.exp_pos _).le
    · have outside : 1 ≤ |ρ| * ‖y‖ := by
        have h : ρ • y ∉ closedBall (0:X) 1 := fun hit ↦ active (Or.inr hit)
        exact le_of_lt (by simpa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs] using h)
      have one : 1 ≤ |ρ|^N * (1+‖y‖)^N := by
        rw [← mul_pow]
        exact one_le_pow₀ (outside.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))
      have h0 : ((0:ℝ),z) ∈ Icc (-r) r ×ˢ K := ⟨⟨by linarith,hr.le⟩,interior_subset (cover hz)⟩
      have cost : price*moment N ≤ fee :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pos 1)) price₀
      simp only [err,if_neg active,zero_sub,norm_neg]
      calc
        _ ≤ price*Real.exp (-b*‖y‖^2) := paid (0,z) h0 y j (by omega)
        _ ≤ (|ρ|^N*(1+‖y‖)^N)*(price*Real.exp (-b*‖y‖^2)) :=
          le_mul_of_one_le_left (mul_nonneg price₀ (Real.exp_pos _).le) one
        _ = (price*|ρ|^N)*((1+‖y‖)^N*Real.exp (-b*‖y‖^2)) := by ring
        _ ≤ (price*|ρ|^N)*(moment N*Real.exp (-(b/2)*‖y‖^2)) :=
          mul_le_mul_of_nonneg_left (absorb N) (mul_nonneg price₀ (pow_nonneg (abs_nonneg _) _))
        _ = (price*moment N)*|ρ|^N*Real.exp (-(b/2)*‖y‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul cost (le_add_of_nonneg_left hd.1.le) (pow_nonneg (abs_nonneg _) _) fee₀)
          (Real.exp_pos _).le
  refine ⟨bound,?_⟩
  have estimate := norm_integral_le_of_norm_le
    ((integrable_floor_gaussian n (half_pos hb)).const_mul (fee*(d+|ρ|^N))) (ae_of_all _ bound)
  simpa only [integral_const_mul] using estimate

private def cutTensor (ρ : ℝ) (w : Par × X) : Cov :=
  let M := G.menu a
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let mark := weightedGaussianMark (E.density w.1) (E.raw w.1)
  T (fun j : Fin n × Fin n ↦ mark.cutSlot M.cutoff M.coordinate M.grade M.multi ρ w.2
    (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))

/-- The signed angular average of the actual cut Hermitian slots,
in the material's original stress coordinates. -/
def cutAngularMean (ρ : ℝ) : Phase × X → Cov :=
  angularIntegral G.law₀ ((↑) : Kθ → P) (E.cutTensor ρ)

private theorem cutTensor_smooth (ρ : ℝ) : ContDiff ℝ ∞ (E.cutTensor ρ) := by
  let M := G.menu a
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  apply T.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  exact PolynomialMark.cutSlot_joint _ (weightedGaussianMark_smooth _ _ E.smoothDensity E.smooth)
    M.cutoff M.regularCutoff M.coordinate M.grade M.multi (fun _ ↦ ρ) contDiff_const _ _

/-- At positive width the mark in the buffer gives the actual two
physical positions, with the spatial cutoff at the prescribed inverse
radius. The original angle law and signed site intensity appear together
as the certified density against the compact Haar measure. -/
theorem physicalAmplitude_eq_cut_slots {d : ℝ} (hd : d ∈ Ioc 0 (G.plan a).cap)
    (z y : X) (seen : z ∈ (site.chart i).target)
    (buffered : (d,z-d • y) ∈ E.buffer) :
    let L := G.mother pol a
    let x := z-d • y
    (L.atNativeCenter z).physicalAmplitude t y d = E.cutAngularMean (G.radius a d) ((d,x),y) := by
  intro L x
  let M := G.menu a
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  have hx := E.placed (d,x) buffered
  have inD := E.inside (d,x) buffered
  have hit : x+d • y ∈ (site.chart i).target := by simpa only [x,sub_add_cancel] using seen
  let slots := fun (θ : Kθ) (j : Fin n × Fin n) ↦
    (E.raw (θ.val,(d,x))).cutSlot M.cutoff M.coordinate M.grade M.multi (G.radius a d) y
      (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)
  have kernel (θ : Kθ) : L.physicalKernel x y θ d = T (slots θ) := by
    let B := (G.plan a).family d x
    let H := physicalHermitianMeanTensor (B.realPosition θ) (B.imagPosition θ)
    let m := M.mark θ (d,x)
    let tensor := m.weight • «D».readGlobalMeanTensor H (x+d • y)
    have eq : «D».nativeSlotMap tensor = slots θ := by
      funext j
      dsimp only [slots]
      rw [E.marks (d,x) buffered θ]
      exact (G.plan a).actual_slot («D» := «D») hd hx y _ _ θ hit
    change (G.transport a).symm ((if x ∈ (G.plan a).tube.centerWindow then m.weight else 0) •
      «D».readGlobalMeanTensor H (x+d • y)) = (G.transport a).symm («D».ofNativeSlots (slots θ))
    rw [if_pos hx,← eq,«D».ofNativeSlots_read]
  change (L.siteIntensity t (z+d • (-y)) * G.jacobian a (z+d • (-y))) •
    (∫ θ, L.physicalKernel (z+d • (-y)) y θ d ∂L.siteLaw (z+d • (-y))) =
    ∫ θ : Kθ, E.cutTensor (G.radius a d) ((θ.val,(d,x)),y) ∂G.law₀
  rw [show z+d • (-y) = x by simp [x,sub_eq_add_neg]]
  rw [G.mother_law pol a ⟨x,inD⟩,integral_withDensity_eq_integral_smul
    (G.weightsContinuous a x).measurable,← integral_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  have factor : L.siteIntensity t x * G.jacobian a x * (G.weights a x θ : ℝ) =
      E.density (θ.val,(d,x)) := by
    rw [E.certified (d,x) buffered θ,G.mother_intensity pol a ⟨x,inD⟩ t]
  change (L.siteIntensity t x * G.jacobian a x) • ((G.weights a x θ : ℝ) • L.physicalKernel x y θ d) =
    E.cutTensor (G.radius a d) ((θ.val,(d,x)),y)
  rw [kernel,smul_smul,factor,← T.map_smul]
  apply congrArg T
  funext j
  exact (weightedGaussianMark_slot _ _ _ _ _ _ _ _ _ _).symm

private theorem cutTensor_price (body : Set Par) (compact : IsCompact body) {c : ℝ} (hc : 0 < c)
    (floor : ∀ p ∈ body, ∀ y : X, c*‖y‖^2 ≤ (E.raw p).damping y y) (m N : ℕ) :
    ∃ C ≥ 0, ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ p ∈ body, ∀ y : X, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (E.cutTensor ρ - E.cutTensor 0) (p,y)‖ ≤
        (C*ρ^N)*Real.exp (-(c/2)*‖y‖^2) := by
  classical
  let M := G.menu a
  let A₀ := GaussianSourcePlan.angularMenu M E.raw E.smooth E.density E.smoothDensity body compact c hc floor
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let slot := fun (ρ : ℝ) (i : Fin n × Fin n) (w : Par × X) ↦ (A₀.mark w.1).cutSlot
    M.cutoff M.coordinate M.grade M.multi ρ w.2 (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)
  have smooth (ρ : ℝ) (i) : ContDiff ℝ ∞ (slot ρ i) :=
    PolynomialMark.cutSlot_joint A₀.mark A₀.smoothMark M.cutoff M.regularCutoff M.coordinate M.grade M.multi
      (fun _ ↦ ρ) contDiff_const _ _
  let L : Par × X →L[ℝ] (ℝ × Par) × X :=
    ((0 : Par × X →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ Par X)).prod (ContinuousLinearMap.snd ℝ Par X)
  have normL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖(((0:ℝ),w.1),w.2)‖ ≤ 1*‖w‖
    simp [Prod.norm_def]
  have scalar (i : Fin n × Fin n) : ∃ C > 0, ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ p ∈ body, ∀ y : X, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (slot ρ i - slot 0 i) (p,y)‖ ≤ ρ^N*(C*Real.exp (-(c/2)*‖y‖^2)) := by
    obtain ⟨C,hC,_,⟨f,sf,germ⟩,_,paid⟩ := finite_polynomial_growing_tail A₀.mark A₀.smoothMark
      M.cutoff M.compactCutoff M.regularCutoff M.plateau M.coordinate M.grade M.multi
      (nativeSlotBasis n i.1) (nativeSlotBasis n i.2) body compact hc floor m N
    refine ⟨C,hC,?_⟩
    intro ρ hρ p hp y j hj
    let b : (ℝ × Par) × X := ((ρ,0),0)
    have key (w : Par × X) : b+L w = ((ρ,w.1),w.2) := by simp [b,L]
    have «near» := (germ ρ p hp y).comp_tendsto (show Tendsto (fun w : Par × X ↦ b+L w)
      (𝓝 (p,y)) (𝓝 ((ρ,p),y)) by rw [← key (p,y)]; exact (continuous_const.add L.continuous).continuousAt)
    have eq : slot ρ i - slot 0 i =ᶠ[𝓝 (p,y)] fun w ↦ f (b+L w) := by
      filter_upwards [«near»] with w hw
      simp only [Function.comp_apply] at hw
      rw [← hw]
      simp only [Pi.sub_apply,key,slot]
      unfold PolynomialMark.cutSlot PolynomialMark.chartAmplitude
      simp [PolynomialMark.windowDifference,M.plateau 0 (by simp),mul_sub,Function.comp_def]
    have est := material_affine_slice_bound f sf b L normL (p,y) j
    rw [((eq.iteratedFDeriv ℝ j).eq_of_nhds)]
    apply est.trans
    rw [key,← ((germ ρ p hp y).iteratedFDeriv ℝ j).eq_of_nhds]
    simpa only [Real.rpow_one,mul_one,Real.rpow_natCast] using
      paid (h := ρ) (ν := 1) hρ zero_le_one p hp y j hj
  choose C pos paid using scalar
  let read := fun i : Fin n × Fin n ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (T (Pi.single i 1))
  refine ⟨∑ i, ‖read i‖*C i,Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg (read i)) (pos i).le),?_⟩
  intro ρ hρ p hp y j hj
  have sd (i) : ContDiff ℝ ∞ (slot ρ i - slot 0 i) := (smooth ρ i).sub (smooth 0 i)
  have eq : E.cutTensor ρ - E.cutTensor 0 = fun w ↦ ∑ i, ((read i) ∘ (slot ρ i - slot 0 i)) w := by
    funext w
    change T (fun i ↦ slot ρ i w) - T (fun i ↦ slot 0 i w) = _
    rw [← map_sub]
    have expand := congrArg T (pi_eq_sum_univ' (fun i ↦ slot ρ i w - slot 0 i w))
    simp only [map_sum,map_smul] at expand
    exact expand
  rw [eq,iteratedFDeriv_fun_sum_apply (fun i _ ↦
    ((read i).contDiff.comp (sd i)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [(read i).iteratedFDeriv_comp_left (sd i).contDiffAt (by simp)]
  apply ((read i).norm_compContinuousMultilinearMap_le _).trans
  exact (mul_le_mul_of_nonneg_left (paid i ρ hρ p hp y j hj) (norm_nonneg (read i))).trans_eq (by ring)

private theorem cutAngularMean_sub (ρ : ℝ) :
    E.cutAngularMean ρ - E.cutAngularMean 0 =
      angularIntegral G.law₀ ((↑) : Kθ → P) (E.cutTensor ρ - E.cutTensor 0) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  funext w
  have int (s : ℝ) : Integrable (fun θ : Kθ ↦ E.cutTensor s ((θ.val,w.1),w.2)) G.law₀ :=
    ((E.cutTensor_smooth s).continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  exact (integral_sub (int ρ) (int 0)).symm

private theorem cutAngularMean_zero_on_buffer (w : Phase × X) (hw : w.1 ∈ E.buffer) :
    E.cutAngularMean 0 w = GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t w.2 w.1 := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  obtain ⟨c,hc,floor⟩ := E.floor
  exact (GaussianSourcePlan.materialAngularIntegrand_eq E.smooth E.smoothDensity
    (Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod E.compact))
    c hc floor (E.realization (pol := pol)) w.1 hw w.2).symm

private theorem cutAngularMean_jet_price (body : Set Par) (compact : IsCompact body) {c : ℝ} (hc : 0 < c)
    (floor : ∀ p ∈ body, ∀ y : X, c*‖y‖^2 ≤ (E.raw p).damping y y) (m N : ℕ) :
    ∃ C ≥ 0, ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ z : Phase, (∀ θ : Kθ, (θ.val,z) ∈ body) →
      ∀ y : X, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (E.cutAngularMean ρ - E.cutAngularMean 0) (z,y)‖ ≤
        (C*ρ^N)*Real.exp (-(c/2)*‖y‖^2) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  obtain ⟨C,hC,paid⟩ := E.cutTensor_price body compact hc floor m N
  refine ⟨C*G.law₀.real univ,mul_nonneg hC measureReal_nonneg,?_⟩
  intro ρ hρ z hz y j hj
  rw [E.cutAngularMean_sub]
  exact (angularIntegral_jet_price G.law₀ ((↑) : Kθ → P) continuous_subtype_val _
    ((E.cutTensor_smooth ρ).sub (E.cutTensor_smooth 0)) (z,y) j
    (ae_of_all _ fun θ ↦ paid ρ hρ (θ.val,z) (hz θ) y j hj)).trans_eq (by ring)

private theorem physicalAmplitude_off {d : ℝ} (hd : d ∈ Ioc 0 (G.plan a).cap) (y : X)
    (off : G.radius a d • y ∉ tsupport (G.menu a).cutoff) :
    EqOn (fun z : X ↦ ((G.mother pol a).atNativeCenter z).physicalAmplitude t y d)
      (fun _ ↦ (0 : Cov)) (site.chart i).target := by
  let L := G.mother pol a
  let M := G.menu a
  let ρ := G.radius a d
  have kill (m : PolynomialMark (Fin M.size) n (criticalDim n)) (u v : X) :
      m.cutSlot M.cutoff M.coordinate M.grade M.multi ρ y u v = 0 := by
    let amp := m.chartAmplitude M.cutoff M.coordinate M.grade M.multi true
    have gone : ∀ᶠ x in 𝓝 y, ρ • x ∉ tsupport M.cutoff :=
      ((show Continuous (fun x : X ↦ ρ • x) from continuous_id.const_smul ρ).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport M.cutoff).isOpen_compl.mem_nhds off))
    have zero (b : Bool) : amp b ρ =ᶠ[𝓝 y] (fun _ : X ↦ (0:V)) := by
      filter_upwards [gone] with x hx
      simp [amp,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hx]
    have re := (zero false).fderiv_eq (𝕜 := ℝ)
    have im := (zero true).fderiv_eq (𝕜 := ℝ)
    simp only [fderiv_fun_const,Pi.zero_apply] at re im
    change m.weight * kernel m.frequency (amp false ρ) (amp true ρ) m.width y u v = 0
    simp [kernel,realRow,imagRow,envelopeRow,re,im,(zero false).eq_of_nhds,(zero true).eq_of_nhds]
  intro z hz
  let x := z-d • y
  have hit : x+d • y ∈ (site.chart i).target := by simpa only [x,sub_add_cancel] using hz
  have zero (θ : Kθ) : L.physicalKernel x y θ d = 0 := by
    let B := (G.plan a).family d x
    let H := physicalHermitianMeanTensor (B.realPosition θ) (B.imagPosition θ)
    let m := M.mark θ (d,x)
    change (G.transport a).symm ((if x ∈ (G.plan a).tube.centerWindow then m.weight else 0) •
      «D».readGlobalMeanTensor H (x+d • y)) = 0
    by_cases hx : x ∈ (G.plan a).tube.centerWindow
    · have slots : «D».nativeSlotMap (m.weight • «D».readGlobalMeanTensor H (x+d • y)) = 0 := by
        funext j
        exact ((G.plan a).actual_slot («D» := «D») hd hx y (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) θ hit).trans
          (kill m _ _)
      have eq := congrArg (fun f ↦ «D».ofNativeSlots f) slots
      rw [«D».ofNativeSlots_read,map_zero] at eq
      rw [if_pos hx,eq,map_zero]
    · rw [if_neg hx,zero_smul,map_zero]
  change (L.siteIntensity t (z+d • (-y)) * G.jacobian a (z+d • (-y))) •
    (∫ θ, L.physicalKernel (z+d • (-y)) y θ d ∂L.siteLaw (z+d • (-y))) = 0
  rw [show z+d • (-y) = x by simp [x,sub_eq_add_neg]]
  simp only [zero,integral_zero,smul_zero]

include E in
/-- The physical mother uses the same original angular and native laws
throughout the center shift. Every derivative below is in the observing
center at fixed width and offset. The cutoff radius is the one in the
source plan, including its contribution to the error. -/
theorem exists_physicalAmplitude_jet_remainder (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    let F₀ := fun w : Phase × X ↦ GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t w.2 w.1
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0, ∃ c > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ z ∈ centers, ∀ d ∈ Ioc (0:ℝ) r,
      let ρ := G.radius a d
      ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight → ∀ j ≤ m,
        let err := fun y : X ↦ iteratedFDeriv ℝ j
          (fun x ↦ (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y)) z
        (∀ y, ‖err y‖ ≤ C*(d+ρ^N)*Real.exp (-c*‖y‖^2)) ∧
          ‖∫ y, err y‖ ≤ C*(d+ρ^N)*(∫ y : X, Real.exp (-c*‖y‖^2)) := by
  classical
  intro L F₀
  let W := tsupport (G.menu a).cutoff ∪ closedBall (0:X) 1
  obtain ⟨r₁,hr₁,cap₁,f₁,hf₁,c₁,hc₁,shift⟩ :=
    E.exists_shifted_angular_remainder (pol := pol) centers compact inside
  obtain ⟨r₂,hr₂,cap₂,K,hK,covered,buffer,c₂,hc₂,floor⟩ := E.exists_buffered_angular_menu centers compact inside
  obtain ⟨tube⟩ := exists_gaussianSourceTube centers W (interior K) compact
    ((G.menu a).compactCutoff.union (isCompact_closedBall _ _)) isOpen_interior covered
  let c := min c₁ (c₂/2)
  have hc : 0 < c := lt_min hc₁ (half_pos hc₂)
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,(min_le_left _ _).trans cap₁,min f₁ tube.cap,
    lt_min hf₁ tube.positive,c,hc,?_⟩
  intro m N
  let body := Kθ ×ˢ (Icc (-r₂) r₂ ×ˢ K)
  obtain ⟨C,hC,uncut⟩ := shift m N
  obtain ⟨B,hB,cut⟩ := E.cutAngularMean_jet_price body
    (G.compactAngle.prod (isCompact_Icc.prod hK)) hc₂ floor m N
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  intro z hz d hd ρ hρ flight j hj err
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have smooth (s : ℝ) : ContDiff ℝ ∞ (E.cutAngularMean s) :=
    angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val _ (E.cutTensor_smooth s)
  have d₁ := hd.2.trans (min_le_left r₁ r₂)
  have d₂ := hd.2.trans (min_le_right r₁ r₂)
  have hplan : d ∈ Ioc 0 (G.plan a).cap := ⟨hd.1,d₂.trans cap₂⟩
  have hz₀ : ((0:ℝ),z) ∈ E.buffer := E.centers z (inside hz)
  have observed := (site.chart i).open_target.mem_nhds («D».inside (inside hz))
  have pow₀ := pow_nonneg hρ.1.le N
  have small := add_nonneg hd.1.le pow₀
  let gain := d+ρ^N
  have bound (y : X) : ‖err y‖ ≤ (B+C)*gain*Real.exp (-c*‖y‖^2) := by
    let J : X →L[ℝ] Phase × X :=
      ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)).prod (0 : X →L[ℝ] X)
    let pull : ((Phase × X) [×j]→L[ℝ] Cov) →L[ℝ] (X [×j]→L[ℝ] Cov) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ J)
    have hJ : ‖J‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖(((0:ℝ),x),(0:X))‖ ≤ 1*‖x‖
      simp [Prod.norm_def]
    have contraction (f : (Phase × X) [×j]→L[ℝ] Cov) : ‖pull f‖ ≤ ‖f‖ := by
      apply (f.norm_compContinuousLinearMap_le (fun _ ↦ J)).trans
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)
    let zeroPoint : Phase × X := ((0,z),y)
    let atWidth : Phase × X := ((d,z-d • y),y)
    let S := E.cutAngularMean 0
    let U := E.cutAngularMean ρ
    have chartJet (s σ : ℝ) :
        iteratedFDeriv ℝ j (fun x ↦ E.cutAngularMean σ ((s,x-s • y),y)) z =
          pull (iteratedFDeriv ℝ j (E.cutAngularMean σ) ((s,z-s • y),y)) := by
      let b : Phase × X := ((s,-(s • y)),y)
      have coord (x : X) : b+J x = ((s,x-s • y),y) := by simp [b,J,sub_eq_add_neg,add_comm]
      have h := material_affine_slice_jet (E.cutAngularMean σ) (smooth σ) b J z j
      simp only [coord] at h
      exact h
    have baseJet : iteratedFDeriv ℝ j (fun x ↦ S ((0,x),y)) z = pull (iteratedFDeriv ℝ j S zeroPoint) := by
      simpa only [zero_smul,sub_zero] using chartJet 0 0
    have zeroGerm (p : Phase × X) (hp : p.1 ∈ E.buffer) : F₀ =ᶠ[𝓝 p] S :=
      by
        filter_upwards [(show ∀ᶠ w : Phase × X in 𝓝 p, w.1 ∈ E.buffer from
          continuous_fst.continuousAt.preimage_mem_nhds (E.openBuffer.mem_nhds hp))] with w hw
        exact (E.cutAngularMean_zero_on_buffer (pol := pol) w hw).symm
    have frozen : (fun x ↦ F₀ ((0,x),y)) =ᶠ[𝓝 z] fun x ↦ S ((0,x),y) :=
      (zeroGerm zeroPoint hz₀).comp_tendsto
        (((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousAt)
    have estimated := (uncut z hz d ⟨hd.1,d₁⟩ (flight.trans (min_le_left ..)) j hj).1 y
    change ‖(if ρ • y ∈ W then iteratedFDeriv ℝ j F₀ atWidth else 0) -
      iteratedFDeriv ℝ j F₀ zeroPoint‖ ≤ C*(d+|ρ|^N)*Real.exp (-c₁*‖y‖^2) at estimated
    rw [((zeroGerm zeroPoint hz₀).iteratedFDeriv ℝ j).eq_of_nhds] at estimated
    have weak (s : ℝ) (hs : c ≤ s) : Real.exp (-s*‖y‖^2) ≤ Real.exp (-c*‖y‖^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (sq_nonneg _))
    have centerSmooth : ContDiff ℝ ∞ (fun x : X ↦ S ((0,x),y)) :=
      (smooth 0).comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
    by_cases active : ρ • y ∈ W
    · have move := tube.flight (-(d/ρ)) (by rw [abs_neg]; exact flight.trans (min_le_right ..))
        z (tube.centers hz) _ active
      have inK : z-d • y ∈ K := by
        have eq : -(d/ρ)*ρ = -d := by field_simp [hρ.1.ne']
        exact interior_subset (by simpa only [smul_smul,eq,neg_smul,sub_eq_add_neg] using move)
      have inSlab : (d,z-d • y) ∈ Icc (-r₂) r₂ ×ˢ K := ⟨⟨by linarith [hd.1],d₂⟩,inK⟩
      have inBuf := buffer inSlab
      have «near» : ∀ᶠ x : X in 𝓝 z, (d,x-d • y) ∈ E.buffer :=
        ((continuous_const.prodMk (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
          (E.openBuffer.mem_nhds inBuf))
      have actual : (fun x ↦ (L.atNativeCenter x).physicalAmplitude t y d) =ᶠ[𝓝 z]
          fun x ↦ U ((d,x-d • y),y) := by
        filter_upwards [«near»,observed] with x hx ox
        exact E.physicalAmplitude_eq_cut_slots (pol := pol) hplan x y ox hx
      have actualSmooth : ContDiff ℝ ∞ (fun x : X ↦ U ((d,x-d • y),y)) :=
        (smooth ρ).comp ((contDiff_const.prodMk (contDiff_id.sub contDiff_const)).prodMk contDiff_const)
      have price := cut ρ hρ (d,z-d • y) (fun θ ↦ ⟨θ.property,inSlab⟩) y j hj
      rw [iteratedFDeriv_sub_apply ((smooth ρ).contDiffAt.of_le (by simp)) ((smooth 0).contDiffAt.of_le (by simp))] at price
      have eq : err y = pull ((iteratedFDeriv ℝ j U atWidth - iteratedFDeriv ℝ j S atWidth) +
            (iteratedFDeriv ℝ j S atWidth - iteratedFDeriv ℝ j S zeroPoint)) := by
        rw [sub_add_sub_cancel]
        have germ : (fun x ↦ (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y)) =ᶠ[𝓝 z]
            (fun x ↦ E.cutAngularMean ρ ((d,x-d • y),y)) - (fun x ↦ S ((0,x),y)) := actual.sub frozen
        change iteratedFDeriv ℝ j (fun x ↦ (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y)) z = _
        rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_sub_apply
          (actualSmooth.contDiffAt.of_le (by simp)) (centerSmooth.contDiffAt.of_le (by simp)),baseJet,chartJet d ρ,map_sub]
      have activeEstimate : ‖iteratedFDeriv ℝ j S atWidth - iteratedFDeriv ℝ j S zeroPoint‖ ≤
            C*gain*Real.exp (-c₁*‖y‖^2) := by
        simpa only [if_pos active,((zeroGerm atWidth inBuf).iteratedFDeriv ℝ j).eq_of_nhds,abs_of_pos hρ.1] using estimated
      rw [eq]
      refine (contraction _).trans ?_
      refine (norm_add_le (iteratedFDeriv ℝ j U atWidth - iteratedFDeriv ℝ j S atWidth)
        (iteratedFDeriv ℝ j S atWidth - iteratedFDeriv ℝ j S zeroPoint)).trans ?_
      calc
        _ ≤ (B*ρ^N)*Real.exp (-(c₂/2)*‖y‖^2) + C*gain*Real.exp (-c₁*‖y‖^2) :=
          add_le_add price activeEstimate
        _ ≤ (B*gain)*Real.exp (-c*‖y‖^2) + C*gain*Real.exp (-c*‖y‖^2) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd.1.le) hB)
            (weak _ (min_le_right ..)) (Real.exp_pos _).le (mul_nonneg hB small))
            (mul_le_mul_of_nonneg_left (weak _ (min_le_left ..)) (mul_nonneg hC small))
        _ = _ := by ring
    · have off : ρ • y ∉ tsupport (G.menu a).cutoff := fun h ↦ active (Or.inl h)
      have actual := (physicalAmplitude_off (pol := pol) (t := t) hplan y off).eventuallyEq_of_mem observed
      have eq : err y = pull (-(iteratedFDeriv ℝ j S zeroPoint)) := by
        have germ : (fun x ↦ (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y)) =ᶠ[𝓝 z]
            -(fun x ↦ S ((0,x),y)) := by
          filter_upwards [actual,frozen] with x h₁ h₂
          change (L.atNativeCenter x).physicalAmplitude t y d = 0 at h₁
          change (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y) = -S ((0,x),y)
          rw [h₁,h₂,zero_sub]
        change iteratedFDeriv ℝ j (fun x ↦ (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y)) z = _
        rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_neg_apply,baseJet]
        exact (map_neg pull (iteratedFDeriv ℝ j S zeroPoint)).symm
      have tail : ‖-(iteratedFDeriv ℝ j S zeroPoint)‖ ≤ C*gain*Real.exp (-c₁*‖y‖^2) := by
        simpa only [if_neg active,zero_sub,abs_of_pos hρ.1] using estimated
      rw [eq]
      exact (contraction _).trans (tail.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) small)
        (weak _ (min_le_left ..)) (Real.exp_pos _).le (mul_nonneg (add_nonneg hB hC) small)))
  refine ⟨bound,?_⟩
  have integral := norm_integral_le_of_norm_le
    ((integrable_floor_gaussian n hc).const_mul ((B+C)*gain)) (ae_of_all _ bound)
  simpa only [integral_const_mul] using integral

private theorem measurable_masked_jet {W : Type*} [NormedAddCommGroup W]
    (mask : Set X) [DecidablePred (· ∈ mask)] (hm : MeasurableSet mask)
    (u v : X → W) (hu : Continuous u) (hv : Continuous v) :
    AEStronglyMeasurable (fun y ↦ if y ∈ mask then u y else v y) (volume : Measure X) :=
  (StronglyMeasurable.ite (p := fun y ↦ y ∈ mask) hm
    hu.stronglyMeasurable hv.stronglyMeasurable).aestronglyMeasurable

include E in
/-- The true observing-center derivative of the original native integral.
The same cutoff regions work on a neighborhood of every observing
center, so differentiation under the volume integral uses one common
Gaussian majorant through the requested order. -/
private theorem exists_physicalAmplitude_integral_rows (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    let F₀ := fun w : Phase × X ↦ GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t w.2 w.1
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight → ∀ z ∈ centers,
          Integrable (fun y ↦ (L.atNativeCenter z).physicalAmplitude t y d) L.nativeMeasure ∧
          Integrable (fun y : X ↦ F₀ ((0,z),y)) L.nativeMeasure ∧
          (∃ O : Set X, z ∈ O ∧ O ⊆ «D».domain ∧ ∀ l : ℕ,
            Nonempty (MaterialIntegralRows l ⟨1,one_pos⟩ O volume (fun y x ↦
              (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y)))) ∧
          ContDiffAt ℝ ∞ (fun x ↦ (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure) -
            ∫ y, F₀ ((0,x),y) ∂L.nativeMeasure) z ∧ ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun x ↦
            (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure) -
            ∫ y, F₀ ((0,x),y) ∂L.nativeMeasure) z‖ ≤ C*(d+ρ^N) := by
  classical
  intro L F₀
  obtain ⟨K,hK,cover,sub⟩ := exists_compact_between compact «D».openDomain inside
  obtain ⟨r₁,hr₁,cap₁,f₁,hf₁,c,hc,errPrice⟩ :=
    E.exists_physicalAmplitude_jet_remainder (pol := pol) K hK sub
  obtain ⟨r₂,hr₂,cap₂,zone,_,buffered,buffer,b,hb,_,basePrice⟩ :=
    E.exists_buffered_angular_jet_price (pol := pol) K hK sub
  let W := tsupport (G.menu a).cutoff ∪ closedBall (0:X) 1
  obtain ⟨tube⟩ := exists_gaussianSourceTube K W (interior zone) hK
    ((G.menu a).compactCutoff.union (isCompact_closedBall _ _)) isOpen_interior buffered
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,(min_le_left ..).trans cap₁,min f₁ tube.cap,
    lt_min hf₁ tube.positive,?_⟩
  intro m N
  obtain ⟨C,hC,price⟩ := errPrice m N
  obtain ⟨B,hB,based⟩ := basePrice 0
  let mass := ∫ y : X, Real.exp (-c*‖y‖^2)
  have hm : 0 ≤ mass := integral_nonneg (fun _ ↦ (Real.exp_pos _).le)
  refine ⟨C*mass,mul_nonneg hC hm,?_⟩
  intro d hd ρ hρ fit
  let gain := d+ρ^N
  let mask : Set X := (fun y ↦ ρ • y) ⁻¹' W
  have maskMeas : MeasurableSet mask := ((isClosed_tsupport _).union isClosed_closedBall).measurableSet.preimage
    (show Continuous (fun y : X ↦ ρ • y) from continuous_id.const_smul ρ).measurable
  let O := interior K
  have inD : O ⊆ «D».domain := interior_subset.trans sub
  have d₁ := hd.2.trans (min_le_left r₁ r₂)
  have d₂ := hd.2.trans (min_le_right r₁ r₂)
  have hplan : d ∈ Ioc 0 (G.plan a).cap := ⟨hd.1,d₂.trans cap₂⟩
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  have smooth (s : ℝ) : ContDiff ℝ ∞ (E.cutAngularMean s) :=
    angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val _ (E.cutTensor_smooth s)
  let frozen := fun w : X × X ↦ E.cutAngularMean 0 ((0,w.1),w.2)
  let run := fun w : X × X ↦ E.cutAngularMean ρ ((d,w.1-d • w.2),w.2) - frozen w
  have sf : ContDiff ℝ ∞ frozen := (smooth 0).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have sr : ContDiff ℝ ∞ run := ((smooth ρ).comp
    ((contDiff_const.prodMk (contDiff_fst.sub (contDiff_snd.const_smul d))).prodMk contDiff_snd)).sub sf
  let f := fun (y x : X) ↦ (L.atNativeCenter x).physicalAmplitude t y d - F₀ ((0,x),y)
  have base (x : X) (hx : x ∈ O) (y : X) : F₀ ((0,x),y) = frozen (x,y) :=
    (E.cutAngularMean_zero_on_buffer (pol := pol) _ (E.centers _ (inD hx))).symm
  have sectionEq (x : X) (hx : x ∈ O) (y : X) :
      f y x = if y ∈ mask then run (x,y) else -frozen (x,y) := by
    dsimp only [f]
    rw [base x hx y]
    by_cases active : y ∈ mask
    · rw [if_pos active]
      have moved := tube.flight (-(d/ρ)) (by rw [abs_neg]; exact fit.trans (min_le_right ..))
        x (tube.centers (interior_subset hx)) _ active
      have coef : -(d/ρ)*ρ = -d := by field_simp [hρ.1.ne']
      have xv : x-d • y ∈ zone := interior_subset (by simpa only [smul_smul,coef,neg_smul,sub_eq_add_neg] using moved)
      rw [E.physicalAmplitude_eq_cut_slots (pol := pol) hplan x y («D».inside (inD hx))
        (buffer ⟨⟨by linarith [hd.1],d₂⟩,xv⟩)]
    · have off : ρ • y ∉ tsupport (G.menu a).cutoff := fun h ↦ active (Or.inl h)
      have hx0 : (L.atNativeCenter x).physicalAmplitude t y d = 0 :=
        physicalAmplitude_off (pol := pol) (t := t) hplan y off («D».inside (inD hx))
      rw [if_neg active,hx0,zero_sub]
  have op : IsOpen O := isOpen_interior
  have paid (x : X) (hx : x ∈ O) (j : ℕ) (hj : j ≤ m) := price x (interior_subset hx) d
    ⟨hd.1,d₁⟩ hρ (fit.trans (min_le_left ..)) j hj
  have rows (l : ℕ) : Nonempty (MaterialIntegralRows l ⟨1,one_pos⟩ O volume f) := by
    obtain ⟨Q,hQ,quote⟩ := errPrice l N
    have est (x : X) (hx : x ∈ O) (j : ℕ) (hj : j ≤ l) := quote x (interior_subset hx) d
      ⟨hd.1,d₁⟩ hρ (fit.trans (min_le_left ..)) j hj
    exact ⟨{
      openDomain := op
      regular := ae_of_all _ (fun y ↦ by
        have slice : ContDiff ℝ ∞ (fun x : X ↦ (x,y)) := contDiff_id.prodMk contDiff_const
        by_cases hy : y ∈ mask
        · exact (sr.comp slice).contDiffOn.congr (fun x hx ↦ by
            change f y x = run (x,y)
            simpa only [if_pos hy] using sectionEq x hx y)
        · exact (sf.neg.comp slice).contDiffOn.congr (fun x hx ↦ by
            change f y x = -frozen (x,y)
            simpa only [if_neg hy] using sectionEq x hx y))
      envelope := fun _ y ↦ (Q*gain)*Real.exp (-c*‖y‖^2)
      nonnegative := fun _ _ ↦ ae_of_all _ (fun _ ↦ mul_nonneg
        (mul_nonneg hQ (add_nonneg hd.1.le (pow_nonneg hρ.1.le N))) (Real.exp_pos _).le)
      integrable := fun _ _ ↦ (integrable_floor_gaussian n hc).const_mul _
      bound := fun j hj ↦ ae_of_all _ (fun y x hx ↦ by
        simpa only [one_pow,one_mul] using (est x hx j hj).1 y)
      measurable := by
        intro j hj x hx
        let eval : ((X × X) [×j]→L[ℝ] Cov) →L[ℝ] (X [×j]→L[ℝ] Cov) :=
          ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ X X)
        let read := fun (g : X × X → Cov) y ↦ eval (iteratedFDeriv ℝ j g (x,y))
        have continuousRead (g : X × X → Cov) (sg : ContDiff ℝ ∞ g) : Continuous (read g) :=
          eval.continuous.comp ((sg.iteratedFDeriv_right (i := j) (m := ∞) (by simp)).continuous.comp
            (continuous_const.prodMk continuous_id))
        have jets (y : X) : iteratedFDeriv ℝ j (f y) x = if y ∈ mask then read run y else read (-frozen) y := by
          have germ : f y =ᶠ[𝓝 x] fun u ↦ if y ∈ mask then run (u,y) else -frozen (u,y) :=
            by
              filter_upwards [op.mem_nhds hx] with u hu
              exact sectionEq u hu y
          by_cases active : y ∈ mask
          · simp only [if_pos active] at germ ⊢
            exact ((germ.iteratedFDeriv ℝ j).eq_of_nhds).trans (nativeFreeze run sr x y j)
          · simp only [if_neg active] at germ ⊢
            exact ((germ.iteratedFDeriv ℝ j).eq_of_nhds).trans (nativeFreeze (-frozen) sf.neg x y j)
        rw [funext jets]
        exact measurable_masked_jet (W := X [×j]→L[ℝ] Cov) mask maskMeas (read run) (read (-frozen))
          (continuousRead run sr) (continuousRead (-frozen) sf.neg) }⟩
  obtain ⟨R⟩ := rows m
  have intBase (x : X) (hx : x ∈ O) : Integrable (fun y : X ↦ F₀ ((0,x),y)) := by
    have eq : (fun y : X ↦ F₀ ((0,x),y)) = fun y ↦ frozen (x,y) := funext (base x hx)
    have cont : Continuous (fun y ↦ frozen (x,y)) := sf.continuous.comp (continuous_const.prodMk continuous_id)
    apply ((integrable_floor_gaussian n (half_pos hb)).const_mul (B*G.law₀.real univ)).mono' (by rw [eq]; exact cont.aestronglyMeasurable)
    apply ae_of_all
    intro y
    have hv : ((0:ℝ),x) ∈ Icc (-r₂) r₂ ×ˢ zone := ⟨⟨by linarith,hr₂.le⟩,interior_subset (buffered (interior_subset hx))⟩
    simpa only [norm_iteratedFDeriv_zero] using based (0,x) hv y 0 le_rfl
  have intPhys (x : X) (hx : x ∈ O) : Integrable (fun y ↦ (L.atNativeCenter x).physicalAmplitude t y d) := by
    let curry := (continuousMultilinearCurryFin0 ℝ X Cov).toContinuousLinearEquiv.toContinuousLinearMap
    have iErr : Integrable (fun y ↦ f y x) := curry.integrable_comp (R.jet_integrable (j := 0) (Nat.zero_le m) hx)
    exact (iErr.add (intBase x hx)).congr (ae_of_all _ (fun y ↦ sub_add_cancel _ _))
  intro z hz
  have hzO := cover hz
  have germ : (fun x ↦ (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure) -
      ∫ y, F₀ ((0,x),y) ∂L.nativeMeasure) =ᶠ[𝓝 z] fun x ↦ ∫ y, f y x :=
    by
      filter_upwards [op.mem_nhds hzO] with x hx
      exact (integral_sub (intPhys x hx) (intBase x hx)).symm
  refine ⟨intPhys z hzO,intBase z hzO,⟨O,hzO,inD,rows⟩,
    ((materialIntegral_smooth op rows).contDiffAt (op.mem_nhds hzO)).congr_of_eventuallyEq germ,?_⟩
  intro j hj
  rw [((germ.iteratedFDeriv ℝ j).eq_of_nhds),R.integral_jet hj hzO]
  exact (paid z hzO j hj).2.trans_eq (by dsimp [gain,mass]; ring)

include E in
/-- Smoothness and the true integral jet estimate on the compact observing set. -/
theorem exists_smooth_physicalAmplitude_integral_remainder (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    let F₀ := fun w : Phase × X ↦ GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t w.2 w.1
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight → ∀ z ∈ centers,
          Integrable (fun y ↦ (L.atNativeCenter z).physicalAmplitude t y d) L.nativeMeasure ∧
          Integrable (fun y : X ↦ F₀ ((0,z),y)) L.nativeMeasure ∧
          ContDiffAt ℝ ∞ (fun x ↦ (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure) -
            ∫ y, F₀ ((0,x),y) ∂L.nativeMeasure) z ∧ ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun x ↦
            (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure) -
            ∫ y, F₀ ((0,x),y) ∂L.nativeMeasure) z‖ ≤ C*(d+ρ^N) := by
  intro L F₀
  obtain ⟨r,hr,cap,s,hs,buy⟩ := E.exists_physicalAmplitude_integral_rows (pol := pol) centers compact inside
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro m N
  obtain ⟨C,hC,paid⟩ := buy m N
  refine ⟨C,hC,?_⟩
  intro d hd ρ hρ flight z hz
  obtain ⟨p,f,_,smooth,bound⟩ := paid d hd hρ flight z hz
  exact ⟨p,f,smooth,bound⟩

include E in
/-- The physical and frozen amplitude integrals are individually integrable,
with a common bound for the observing-center jets of their difference. -/
theorem exists_physicalAmplitude_integral_jet_remainder (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    let F₀ := fun w : Phase × X ↦ GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t w.2 w.1
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight → ∀ z ∈ centers,
          Integrable (fun y ↦ (L.atNativeCenter z).physicalAmplitude t y d) L.nativeMeasure ∧
          Integrable (fun y : X ↦ F₀ ((0,z),y)) L.nativeMeasure ∧ ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun x ↦
            (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure) -
            ∫ y, F₀ ((0,x),y) ∂L.nativeMeasure) z‖ ≤ C*(d+ρ^N) := by
  intro L F₀
  obtain ⟨r,hr,cap,s,hs,buy⟩ := E.exists_smooth_physicalAmplitude_integral_remainder
    (pol := pol) centers compact inside
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro m N
  obtain ⟨C,hC,paid⟩ := buy m N
  refine ⟨C,hC,?_⟩
  intro d hd ρ hρ fit z hz
  obtain ⟨p,f,_,estimate⟩ := paid d hd hρ fit z hz
  exact ⟨p,f,estimate⟩

include E in
/-- Full observing-center jets of the physical width Taylor remainder,
with the transported source center as parameter. The angle, original
law, offset and cutoff scale are fixed during this differentiation. -/
theorem exists_buffered_physical_width_taylor_jets (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ K : Set X, IsCompact K ∧ centers ⊆ interior K ∧
      ∃ c > 0, ∀ m q N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r, G.radius a d ∈ Ioc (0:ℝ) 1 →
        ∀ x ∈ K, ∀ y : X, x+d • y ∈ (site.chart i).target →
        let err := fun z ↦ (L.atNativeCenter (z+d • y)).physicalAmplitude t y d -
          ∑ l ∈ Finset.range (q+1), d^l • L.toTaylor.centerAmplitude t l y z
        ContDiffAt ℝ ∞ err x ∧ ∀ j ≤ m, ‖iteratedFDeriv ℝ j err x‖ ≤
          C*(d^(q+1)+(G.radius a d)^N)*Real.exp (-c*‖y‖^2) := by
  classical
  intro L
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  obtain ⟨r,hr,cap,K,hK,cover,buffer,c,hc,floor⟩ := E.exists_buffered_angular_menu centers compact inside
  let body := Kθ ×ˢ (Icc (-r) r ×ˢ K)
  have cb : IsCompact body := G.compactAngle.prod (isCompact_Icc.prod hK)
  let M := GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity body cb c hc floor
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let F := gaussianTensorRead T M
  have sf := gaussianTensorRead_smooth T M
  let J := fun l ↦ materialWidthCoefficient l F
  have sj (l : ℕ) := materialWidthCoefficient_smooth l F sf
  let v : Par × X := ((0,(1,0)),0)
  let B := (ContinuousLinearMap.fst ℝ (P × X) X)
  let incl : (P × X) × X →L[ℝ] Par × X :=
    (((ContinuousLinearMap.fst ℝ P X).comp B).prod
      ((0 : (P × X) × X →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ P X).comp B))).prod
        (ContinuousLinearMap.snd ℝ (P × X) X)
  have hI : ‖incl‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    change ‖((w.1.1,((0:ℝ),w.1.2)),w.2)‖ ≤ 1*‖w‖
    simp [Prod.norm_def]
  have hv : ‖v‖ ≤ 1 := by simp [v,Prod.norm_def]
  have key (w : (P × X) × X) (s : ℝ) : (0:Par × X)+incl w+s • v = ((w.1.1,(s,w.1.2)),w.2) := by
    simp [incl,B,v]
  refine ⟨r,hr,cap,K,hK,cover,c/2,half_pos hc,?_⟩
  intro m q N
  obtain ⟨A₀,hA,full⟩ := gaussianTensorRead_price T M (G.menu a).plateau (m+(q+1))
  obtain ⟨A₁,hB,cut⟩ := E.cutAngularMean_jet_price body cb hc floor m N
  let A₂ := (A₀/(q.factorial:ℝ))*G.law₀.real univ
  have h₂ : 0 ≤ A₂ := mul_nonneg (div_nonneg hA (by positivity)) measureReal_nonneg
  refine ⟨A₁+A₂,add_nonneg hB h₂,?_⟩
  intro d hd hρ x hx y seen err
  let scaled := fun w : (P × X) × X ↦ F ((w.1.1,(d,w.1.2)),w.2) - ∑ l ∈ Finset.range (q+1), d^l • J l w
  have ss : ContDiff ℝ ∞ scaled :=
    (sf.comp (((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)).sub
      (ContDiff.sum (fun l _ ↦ (sj l).const_smul _))
  let avg := angularIntegral G.law₀ ((↑) : Kθ → P) scaled
  have sa := angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val scaled ss
  let ρ := G.radius a d
  let delta := E.cutAngularMean ρ - E.cutAngularMean 0
  have sm (s : ℝ) := angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val _ (E.cutTensor_smooth s)
  have sd : ContDiff ℝ ∞ delta := (sm ρ).sub (sm 0)
  have slab {s : ℝ} (hs : s ∈ Icc 0 d) : (s,x) ∈ Icc (-r) r ×ˢ K := ⟨⟨by linarith [hs.1],hs.2.trans hd.2⟩,hx⟩
  have width := slab ⟨hd.1.le,le_rfl⟩
  have hxD := E.inside (d,x) (buffer width)
  have row (z : X) (hz : z ∈ «D».domain) : E.cutAngularMean 0 ((d,z),y) -
      ∑ l ∈ Finset.range (q+1), d^l • L.toTaylor.centerAmplitude t l y z = avg (z,y) := by
    have center (l : ℕ) : L.toTaylor.centerAmplitude t l y z = ∫ θ : Kθ, J l ((θ.val,z),y) ∂G.law₀ :=
      GaussianSourcePlan.material_centerAmplitude_eq E.smooth E.smoothDensity body cb c hc floor E.openBuffer
        (E.realization (pol := pol)) l z y (E.centers z hz) (Or.inl MeasurableEmbedding.id)
    have intF : Integrable (fun θ : Kθ ↦ F ((θ.val,(d,z)),y)) G.law₀ :=
      (sf.continuous.comp ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    have intJ (l : ℕ) : Integrable (fun θ : Kθ ↦ d^l • J l ((θ.val,z),y)) G.law₀ := by
      have h : Continuous (fun θ : Kθ ↦ J l ((θ.val,z),y)) :=
        (sj l).continuous.comp ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
      have h' : Continuous (fun θ : Kθ ↦ d^l • J l ((θ.val,z),y)) := h.const_smul (d^l)
      exact h'.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    change _ = ∫ θ : Kθ, F ((θ.val,(d,z)),y) - ∑ l ∈ Finset.range (q+1), d^l • J l ((θ.val,z),y) ∂G.law₀
    rw [integral_sub intF (integrable_finsetSum _ (fun l _ ↦ intJ l)),integral_finsetSum _ (fun l _ ↦ intJ l)]
    simp only [center,integral_smul] <;> rfl
  have germ : err =ᶠ[𝓝 x] fun z ↦ delta ((d,z),y) + avg (z,y) := by
    have buf := ((continuous_const.prodMk continuous_id : Continuous (fun z : X ↦ (d,z))).continuousAt.preimage_mem_nhds
      (E.openBuffer.mem_nhds (buffer width)))
    have hit := (continuous_id.add continuous_const : Continuous (fun z : X ↦ z+d • y)).continuousAt.preimage_mem_nhds
      ((site.chart i).open_target.mem_nhds seen)
    filter_upwards [buf,hit] with z hz observed
    change (d,z) ∈ E.buffer at hz
    have eq := E.physicalAmplitude_eq_cut_slots (pol := pol) ⟨hd.1,hd.2.trans cap⟩ (z+d • y) y observed
      (by simpa only [add_sub_cancel_right] using hz)
    simp only [add_sub_cancel_right] at eq
    rw [←row z (E.inside (d,z) hz)]
    change (L.atNativeCenter (z+d • y)).physicalAmplitude t y d - _ =
      (E.cutAngularMean ρ ((d,z),y) - E.cutAngularMean 0 ((d,z),y)) + (_ - _)
    rw [eq,sub_add_sub_cancel]
  have rg₁ : ContDiff ℝ ∞ (fun z : X ↦ delta ((d,z),y)) :=
    sd.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have rg₂ : ContDiff ℝ ∞ (fun z : X ↦ avg (z,y)) := sa.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨(rg₁.add rg₂).contDiffAt.congr_of_eventuallyEq germ,?_⟩
  intro j hj
  let g := Real.exp (-(c/2)*‖y‖^2)
  have atAngle (θ : Kθ) : ‖iteratedFDeriv ℝ j scaled ((θ.val,x),y)‖ ≤ (A₀/(q.factorial:ℝ))*d^(q+1)*g := by
    let w : (P × X) × X := ((θ.val,x),y)
    have major (s : ℝ) (hs : s ∈ Icc 0 d) :
        ‖iteratedFDeriv ℝ (j+(q+1)) F ((0:Par × X)+incl w+s • v)‖ ≤ A₀*g := by
      rw [key]
      exact full (θ.val,(s,x)) ⟨θ.property,slab hs⟩ y (j+(q+1)) (by omega)
    have rem := affine_taylor_center_jet F sf 0 v incl w hd.1 (mul_nonneg hA (Real.exp_pos _).le) major
    have eq : (fun u : (P × X) × X ↦ F ((0:Par × X)+incl u+d • v) -
        ∑ l ∈ Finset.range (q+1), (d^l*(l.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ l F (0+incl u) (fun _ ↦ v)) = scaled := by
      funext u
      rw [key]
      change _ - _ = _ - ∑ l ∈ Finset.range (q+1), d^l • J l u
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [← smul_smul,zero_add] <;> rfl
    rw [eq] at rem
    apply rem.trans
    have contract : ‖v‖^(q+1) * ‖incl‖^j ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (norm_nonneg v) hv) (pow_nonneg (norm_nonneg incl) j)
        (pow_le_one₀ (norm_nonneg incl) hI)
    calc
      _ ≤ (A₀*g)*d^(q+1)/(q.factorial:ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hd.1.le _)
        exact mul_le_of_le_one_left (mul_nonneg hA (Real.exp_pos _).le) contract
      _ = _ := by ring
  have avgJet := angularIntegral_jet_price G.law₀ ((↑) : Kθ → P) continuous_subtype_val scaled ss (x,y) j
    (ae_of_all _ atAngle)
  have cutJet := cut ρ hρ (d,x) (fun θ ↦ ⟨θ.property,width⟩) y j hj
  let Jc : X →L[ℝ] Phase × X := ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)).prod (0 : X →L[ℝ] X)
  have nc : ‖Jc‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖(((0:ℝ),u),(0:X))‖ ≤ 1*‖u‖
    simp [Prod.norm_def]
  have idC (u : X) : ((d,(0:X)),y)+Jc u = ((d,u),y) := by simp [Jc]
  have boundC := material_affine_slice_bound delta sd ((d,0),y) Jc nc x j
  simp only [idC] at boundC
  have idA (u : X) : ((0:X),y)+ContinuousLinearMap.inl ℝ X X u = (u,y) := by simp
  have boundA := material_affine_slice_bound avg sa (0,y) (ContinuousLinearMap.inl ℝ X X)
    (ContinuousLinearMap.norm_inl_le_one ℝ X X) x j
  simp only [idA] at boundA
  rw [((germ.iteratedFDeriv ℝ j).eq_of_nhds)]
  change ‖iteratedFDeriv ℝ j ((fun z ↦ delta ((d,z),y)) + (fun z ↦ avg (z,y))) x‖ ≤ _
  rw [iteratedFDeriv_add_apply
    (rg₁.contDiffAt.of_le (by simp)) (rg₂.contDiffAt.of_le (by simp))]
  apply (norm_add_le _ _).trans ((add_le_add (boundC.trans cutJet) (boundA.trans avgJet)).trans _)
  change (A₁*ρ^N)*g + ((A₀/(q.factorial:ℝ))*d^(q+1)*g)*G.law₀.real univ ≤ _
  calc
    _ = (A₁*ρ^N + A₂*d^(q+1))*g := by dsimp [A₂]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [mul_nonneg hB (pow_nonneg hd.1.le (q+1)),mul_nonneg h₂ (pow_nonneg hρ.1.le N)]

include E in
/-- Expand the true cut physical kernel in width at its transported
source center. The inverse cutoff radius is held fixed in the tail
estimate. Only the uncut Gaussian is differentiated in width. -/
theorem exists_buffered_physical_width_taylor (centers : Set X) (compact : IsCompact centers)
    (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ K : Set X, IsCompact K ∧ centers ⊆ interior K ∧
      ∃ c > 0, ∀ q N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r, G.radius a d ∈ Ioc (0:ℝ) 1 →
        ∀ x ∈ K, ∀ y : X, x+d • y ∈ (site.chart i).target →
          ‖(L.atNativeCenter (x+d • y)).physicalAmplitude t y d -
            ∑ j ∈ Finset.range (q+1), d^j • L.toTaylor.centerAmplitude t j y x‖ ≤
            C*(d^(q+1)+(G.radius a d)^N)*Real.exp (-c*‖y‖^2) := by
  intro L
  obtain ⟨r,hr,cap,K,hK,cover,c,hc,buy⟩ := E.exists_buffered_physical_width_taylor_jets (pol := pol) centers compact inside
  refine ⟨r,hr,cap,K,hK,cover,c,hc,?_⟩
  intro q N
  obtain ⟨C,hC,paid⟩ := buy 0 q N
  refine ⟨C,hC,?_⟩
  intro d hd hρ x hx y seen
  simpa only [norm_iteratedFDeriv_zero] using (paid d hd hρ x hx y seen).2 0 le_rfl

end Coefficients

/-- The native term of the source whose evaluation center is z. This
function is defined on the full chart model so its true observation
derivatives are available at every point of the open physical domain. -/
def nativeReading (a : I) (t : MeanIntensityField A) (j r : ℕ) (y z : X) : Cov :=
  ((G.mother pol a).atNativeCenter z).nativeTerm t j r y

/-- The frozen integral in the physical remainder is exactly the zeroth
native reading after applying the original tensor transport. -/
theorem transport_frozen_nativeReading (a : I) (t : MeanIntensityField A) (z y : X) :
    let L := G.mother pol a
    (G.transport a) (GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t y (0,z)) = G.nativeReading pol a t 0 0 y z := by
  intro L
  change (G.transport a) ((L.siteIntensity t z * L.centerJacobian z) •
      ∫ θ, L.resolved z y θ 0 ∂L.siteLaw z) =
    (G.transport a) (((Nat.factorial 0 : ℝ)⁻¹) •
      iteratedFDeriv ℝ 0 (L.toTaylor.centerAmplitude t 0 y) z (fun _ : Fin 0 ↦ -y))
  simp [iteratedFDeriv_zero_apply,PrimaryTaylorSource.centerAmplitude,MaterialPrimarySource.toTaylor,
    MaterialPrimarySource.kernelCoefficient,iteratedDeriv_zero]

/-- Transport the frozen integral through the original native reading. -/
theorem transport_frozen_integral (a : I) (t : MeanIntensityField A) (z : X) :
    let L := G.mother pol a
    (G.transport a) (∫ y, GaussianSourcePlan.materialAngularIntegrand
      (G.plan a) (G.measureData a) (pol a) G.order (G.shrink a) t y (0,z) ∂L.nativeMeasure) =
      ∫ y, G.nativeReading pol a t 0 0 y z ∂L.nativeMeasure := by
  intro L
  rw [← (G.transport a).integral_comp_comm]
  exact integral_congr_ae (ae_of_all _ (G.transport_frozen_nativeReading pol a t z))

/-- Read the genuine positive-width mother through the original stress
map. Its frozen term is precisely the signed intensity times the
original angular column at the named site. Both are read on the same
open chart before any observing-center derivative is taken. -/
theorem exists_mother_mean_jet_remainder (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t)
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    let stress := normalMeanStressReader «D».stress
    let read := stress.comp (G.transport a).toContinuousLinearMap
    let leading := fun x : X ↦ if hx : x ∈ «D».domain then
      let z : «D».domain := ⟨x,hx⟩
      let label := G.labels z a
      t z label.1 label.2 • ((A z).menu label.1).column label.2 else 0
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight →
        let difference := fun x ↦ read (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure)
          - stress (leading x)
        ∀ z ∈ centers, ContDiffAt ℝ ∞ difference z ∧
          ∀ j ≤ m, ‖iteratedFDeriv ℝ j difference z‖ ≤ C*(d+ρ^N) := by
  classical
  intro L stress read leading
  let F₀ := fun x y : X ↦ GaussianSourcePlan.materialAngularIntegrand (G.plan a) (G.measureData a)
    (pol a) G.order (G.shrink a) t y (0,x)
  have atSite (x : X) (hx : x ∈ «D».domain) :
      (G.transport a) (∫ y, F₀ x y ∂L.nativeMeasure) = leading x := by
    let z : «D».domain := ⟨x,hx⟩
    let label := G.labels z a
    let src := L.atNativeCenter x
    have named : src.site src.center = some ⟨z,label.1,label.2⟩ := by
      change spatialMaterialName G.labels a z.1 = some ⟨z,(G.labels z a).1,(G.labels z a).2⟩
      exact spatialMaterialName_center G.labels z a
    calc
      _ = ∫ y, G.nativeReading pol a t 0 0 y x ∂L.nativeMeasure := G.transport_frozen_integral pol a t x
      _ = src.toTaylor.moment t 0 0 := (src.moment_eq_integral t 0 0).symm
      _ = src.toTaylor.coefficient t 0 :=
        (src.toTaylor.moment_zero t 0).trans (src.toTaylor.coefficient_zero t).symm
      _ = _ := by simpa only [leading,dif_pos hx] using src.zero_coefficient t z label.1 label.2 named
  obtain ⟨r,hr,cap,s,hs,buy⟩ :=
    E.exists_smooth_physicalAmplitude_integral_remainder (pol := pol) centers compact inside
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro m N
  obtain ⟨B,hB,paid⟩ := buy m N
  refine ⟨‖read‖*B,mul_nonneg (norm_nonneg read) hB,?_⟩
  intro d hd ρ hρ fit difference z hz
  let raw := fun x ↦ (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure) -
    ∫ y, F₀ x y ∂L.nativeMeasure
  obtain ⟨_,_,reg,bound⟩ := paid d hd hρ fit z hz
  have germ : difference =ᶠ[𝓝 z] read ∘ raw := by
    filter_upwards [«D».openDomain.mem_nhds (inside hz)] with x hx
    change read _ - stress (leading x) = read (_ - _)
    rw [map_sub]
    change _ - stress (leading x) = _ - stress ((G.transport a) _)
    rw [atSite x hx]
  refine ⟨(read.contDiff.contDiffAt.comp z reg).congr_of_eventuallyEq germ,?_⟩
  intro j hj
  rw [((germ.iteratedFDeriv ℝ j).eq_of_nhds),read.iteratedFDeriv_comp_left reg (by simp)]
  exact (read.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (bound j hj) (norm_nonneg read)).trans_eq (mul_assoc _ _ _).symm)

/-- The signed error on the full material table. All original sources use
the same physical width and keep their own cutoff radii. The leading
term is the grade-zero operator of precisely the table producing them. -/
theorem exists_table_mean_jet_remainder (t : MeanIntensityField A) (E : ∀ a : I, G.Coefficients a t)
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let stress := normalMeanStressReader «D».stress
    let leading := fun x : X ↦ if hx : x ∈ «D».domain then (G.table pol).operator 0 t ⟨x,hx⟩ else 0
    let physical := fun (d : ℝ) (a : I) (x : X) ↦
      let L := G.mother pol a
      (stress.comp (G.transport a).toContinuousLinearMap)
        (∫ y, (L.atNativeCenter x).physicalAmplitude t y d ∂L.nativeMeasure)
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        let difference := fun x ↦ stress (leading x) - ∑ a, physical d a x
        ∀ z ∈ centers, ContDiffAt ℝ ∞ difference z ∧
          ∀ j ≤ m, ‖iteratedFDeriv ℝ j difference z‖ ≤ C*(d+∑ a, (G.radius a d)^N) := by
  classical
  intro stress leading physical
  let column := fun (a : I) (x : X) ↦ if hx : x ∈ «D».domain then
    let z : «D».domain := ⟨x,hx⟩
    let label := G.labels z a
    t z label.1 label.2 • ((A z).menu label.1).column label.2 else 0
  have sumColumns (x : X) (hx : x ∈ «D».domain) : leading x = ∑ a, column a x := by
    let z : «D».domain := ⟨x,hx⟩
    let term := fun u : Slots z ↦ t z u.1 u.2 • ((A z).menu u.1).column u.2
    calc
      _ = (G.table pol).operator 0 t z := dif_pos hx
      _ = (A z).leading (t z) := (G.table pol).operator_zero t z
      _ = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a : I, term (G.labels z a) := ((G.labels z).sum_comp term).symm
      _ = _ := by simp only [column,dif_pos hx,z,term]
  choose rad hr cap travel ht buy using fun a : I ↦
    G.exists_mother_mean_jet_remainder pol a t (E a) centers compact inside
  have common (b : I → ℝ) (positive : ∀ a, 0 < b a) : ∃ s > 0, ∀ a, s ≤ b a := by
    have small : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a, s < b a :=
      eventually_all.2 fun a ↦ (eventually_lt_nhds (positive a)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,hs,each⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and small).exists
    exact ⟨s,hs,fun a ↦ (each a).le⟩
  obtain ⟨r,hr₀,fit⟩ := common rad hr
  obtain ⟨s,hs,flight⟩ := common travel ht
  refine ⟨r,hr₀,fun a ↦ (fit a).trans (cap a),s,hs,?_⟩
  intro m N
  choose fee pos price using fun a : I ↦ buy a m N
  refine ⟨∑ a, fee a,Finset.sum_nonneg (fun a _ ↦ pos a),?_⟩
  intro d hd active difference z hz
  let atom := fun (a : I) (x : X) ↦ physical d a x - stress (column a x)
  have atAtom (a : I) : ContDiffAt ℝ ∞ (atom a) z ∧
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (atom a) z‖ ≤ fee a*(d+(G.radius a d)^N) :=
    price a d ⟨hd.1,hd.2.trans (fit a)⟩ (active a).1 ((active a).2.trans (flight a)) z hz
  have germ : difference =ᶠ[𝓝 z] -(fun x ↦ ∑ a, atom a x) := by
    filter_upwards [«D».openDomain.mem_nhds (inside hz)] with x hx
    simp only [difference,Pi.neg_apply,atom,sumColumns x hx,map_sum,Finset.sum_sub_distrib,neg_sub]
  have smooth : ContDiffAt ℝ ∞ (fun x ↦ ∑ a, atom a x) z :=
    ContDiffAt.sum (fun a _ ↦ (atAtom a).1)
  refine ⟨smooth.neg.congr_of_eventuallyEq germ,?_⟩
  intro j hj
  rw [((germ.iteratedFDeriv ℝ j).eq_of_nhds),iteratedFDeriv_neg_apply,norm_neg,
    iteratedFDeriv_fun_sum_apply (fun a _ ↦ (atAtom a).1.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  apply ((atAtom a).2 j hj).trans
  apply mul_le_mul_of_nonneg_left _ (pos a)
  apply add_le_add le_rfl
  exact Finset.single_le_sum (fun b _ ↦ pow_nonneg (active b).1.1.le N) (Finset.mem_univ a)

private theorem exists_centerAmplitude_model (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t) :
    ∃ b > 0, ∀ j N : ℕ, ∃ H : X × X → Cov, ContDiff ℝ ∞ H ∧
      (∀ z ∈ «D».domain, ∀ y, (G.mother pol a).toTaylor.centerAmplitude t j y z = H (z,y)) ∧
      (∀ r : ℕ, ∀ z ∈ «D».domain, ∀ y, G.nativeReading pol a t j r y z =
        signedSpatialMoment (G.transport a).toContinuousLinearMap r H (z,y)) ∧
      ∃ C ≥ 0, ∀ z ∈ «D».domain, ∀ y k, k ≤ N →
        ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ C*Real.exp (-b*‖y‖^2) := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let K := Kθ ×ˢ ({(0:ℝ)} ×ˢ E.compactCenters)
  have compact : IsCompact K := G.compactAngle.prod (isCompact_singleton.prod E.compact)
  obtain ⟨c,hc,lower⟩ := E.floor
  let A₀ := GaussianSourcePlan.angularMenu (G.menu a) E.raw E.smooth E.density E.smoothDensity K compact c hc lower
  let T := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
  let F₀ := gaussianTensorRead T A₀
  refine ⟨c/2,half_pos hc,?_⟩
  intro j N
  let J₀ := materialWidthCoefficient j F₀
  let H := angularIntegral G.law₀ ((↑) : Kθ → P) J₀
  have smooth := gaussianTensorRead_smooth T A₀
  have smoothJ := materialWidthCoefficient_smooth j F₀ smooth
  have smoothH := angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val J₀ smoothJ
  obtain ⟨C,hC,all⟩ := gaussianTensorRead_price T A₀ (G.menu a).plateau (N+j)
  let fee₀ := ‖widthCoefficientMap (P := P) (n := n) (B := Cov) j‖*C
  let fee₁ := fee₀*G.law₀.real univ
  have hop : 0 ≤ ‖widthCoefficientMap (P := P) (n := n) (B := Cov) j‖ :=
    norm_nonneg (widthCoefficientMap (P := P) (n := n) (B := Cov) j)
  have h₁ : 0 ≤ fee₁ := mul_nonneg (mul_nonneg hop hC) measureReal_nonneg
  have paid (z : X) (hz : z ∈ «D».domain) (y : X) (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ fee₁*Real.exp (-(c/2)*‖y‖^2) := by
    have each (θ : Kθ) : ‖iteratedFDeriv ℝ k J₀ ((θ.val,z),y)‖ ≤ fee₀*Real.exp (-(c/2)*‖y‖^2) := by
      apply (materialWidthCoefficient_price j k F₀ smooth _).trans
      have raw := all (θ.val,((0:ℝ),z)) ⟨θ.property,by simp,E.contains hz⟩ y (k+j) (by omega)
      exact (mul_le_mul_of_nonneg_left raw hop).trans_eq (mul_assoc _ _ _).symm
    have row := angularIntegral_jet_price G.law₀ ((↑) : Kθ → P) continuous_subtype_val J₀ smoothJ
      (z,y) k (ae_of_all _ each)
    simpa only [fee₁,mul_right_comm] using row
  let L := G.mother pol a
  have center (z : X) (hz : z ∈ «D».domain) (y : X) : L.toTaylor.centerAmplitude t j y z = H (z,y) :=
    GaussianSourcePlan.material_centerAmplitude_eq E.smooth E.smoothDensity K compact c hc lower E.openBuffer
      (E.realization (pol := pol)) j z y (E.centers z hz) (Or.inl (MeasurableEmbedding.id))
  have reading (r : ℕ) (z : X) (hz : z ∈ «D».domain) (y : X) :
      G.nativeReading pol a t j r y z = signedSpatialMoment (G.transport a).toContinuousLinearMap r H (z,y) := by
    have «near» : L.toTaylor.centerAmplitude t j y =ᶠ[𝓝 z] fun x ↦ H (x,y) :=
      by
        filter_upwards [«D».openDomain.mem_nhds hz] with x hx
        exact center x hx y
    change (G.transport a) (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (L.toTaylor.centerAmplitude t j y) z
      (fun _ ↦ -y)) = _
    rw [((«near».iteratedFDeriv ℝ r).eq_of_nhds),nativeFreeze H smoothH]
    rfl
  exact ⟨H,smoothH,center,reading,fee₁,h₁,paid⟩

private theorem centerAmplitude_taylor_jet_bounds (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t) :
    let L := G.mother pol a
    ∃ c > 0, ∀ j k m : ℕ, ∃ C ≥ 0, ∀ z ∈ «D».domain, ∀ y : X,
      (ContDiffAt ℝ ∞ (G.nativeReading pol a t j k y) z ∧ ∀ i ≤ m,
        ‖iteratedFDeriv ℝ i (G.nativeReading pol a t j k y) z‖ ≤ C*Real.exp (-c*‖y‖^2)) ∧
      ∀ d > 0, (∀ s ∈ Icc (0:ℝ) d, z-s • y ∈ «D».domain) →
        let err := fun x ↦ (G.transport a) (L.toTaylor.centerAmplitude t j y (x-d • y)) -
            ∑ l ∈ Finset.range (k+1), d^l • G.nativeReading pol a t j l y x
        ContDiffAt ℝ ∞ err z ∧ ∀ i ≤ m, ‖iteratedFDeriv ℝ i err z‖ ≤
          C*d^(k+1)*Real.exp (-c*‖y‖^2) := by
  intro L
  obtain ⟨b,hb,model⟩ := G.exists_centerAmplitude_model pol a t E
  refine ⟨b/2,half_pos hb,?_⟩
  intro j k m
  obtain ⟨H,smooth,center,reading,B,hB,paid⟩ := model j (m+(k+1))
  let T := (G.transport a).toContinuousLinearMap
  let moment := fun l : ℕ ↦ (l.factorial:ℝ)*Real.exp (1+1/(2*b))
  let fee := fun l : ℕ ↦ (‖T‖ * |(k.factorial:ℝ)⁻¹| * B)*moment l
  have positive (l : ℕ) : 0 ≤ fee l := by dsimp [fee,moment]; positivity
  refine ⟨fee k + fee (k+1),add_nonneg (positive _) (positive _),?_⟩
  intro z hz y
  let g := Real.exp (-(b/2)*‖y‖^2)
  have absorb (l : ℕ) : ‖y‖^l * Real.exp (-b*‖y‖^2) ≤ moment l*g :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖y‖ ≤ 1+‖y‖) l)
      (Real.exp_pos _).le).trans (absorb_gaussian_power l hb ‖y‖ (norm_nonneg _))
  let M := signedSpatialMoment T k H
  have regM := signedSpatialMoment_smooth T k H smooth
  have native : G.nativeReading pol a t j k y =ᶠ[𝓝 z] fun x ↦ M (x,y) :=
    by
      filter_upwards [«D».openDomain.mem_nhds hz] with x hx
      exact reading k x hx y
  constructor
  · refine ⟨(regM.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.congr_of_eventuallyEq native,?_⟩
    intro i hi
    rw [((native.iteratedFDeriv ℝ i).eq_of_nhds)]
    apply (signedSpatialMoment_price T k i H smooth z y).trans
    calc
      _ ≤ ((‖T‖*|(k.factorial:ℝ)⁻¹|)*‖y‖^k)*(B*Real.exp (-b*‖y‖^2)) :=
        mul_le_mul_of_nonneg_left (paid z hz y (i+k) (by omega)) (by positivity)
      _ = (‖T‖*|(k.factorial:ℝ)⁻¹| * B)*(‖y‖^k*Real.exp (-b*‖y‖^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (absorb k) (by positivity : 0 ≤ ‖T‖*|(k.factorial:ℝ)⁻¹| * B)).trans
        (by change _ ≤ (fee k + fee (k+1))*g; rw [← mul_assoc];
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (positive _)) (Real.exp_pos _).le)
  · intro d hd path err
    let v : X × X := (-y,0)
    let p : X × X := (0,y)
    let J := ContinuousLinearMap.inl ℝ X X
    have point (x : X) (s : ℝ) : p+J x+s • v = (x-s • y,y) := by simp [p,J,v,sub_eq_add_neg]
    let poly := fun x : X ↦ ∑ l ∈ Finset.range (k+1), (d^l*(l.factorial:ℝ)⁻¹) •
      iteratedFDeriv ℝ l H (p+J x) (fun _ ↦ v)
    let remain := fun x ↦ H (p+J x+d • v) - poly x
    have termReg (l : ℕ) : ContDiff ℝ ∞ (fun x : X ↦ iteratedFDeriv ℝ l H (p+J x) (fun _ ↦ v)) := by
      let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin l ↦ X × X) Cov (fun _ ↦ v)
      have curve : ContDiff ℝ ∞ (fun x ↦ p+J x) := contDiff_const.add J.contDiff
      exact ev.contDiff.comp ((smooth.iteratedFDeriv_right (i := l) (m := ∞) (by simp)).comp curve)
    have regular : ContDiff ℝ ∞ remain :=
      (smooth.comp ((contDiff_const.add J.contDiff).add contDiff_const)).sub
        (ContDiff.sum (fun l _ ↦ (termReg l).const_smul _))
    have endNear := (continuous_id.sub continuous_const : Continuous (fun x : X ↦ x-d • y)).continuousAt.preimage_mem_nhds
      («D».openDomain.mem_nhds (path d ⟨hd.le,le_rfl⟩))
    have germ : err =ᶠ[𝓝 z] T ∘ remain := by
      filter_upwards [«D».openDomain.mem_nhds hz,endNear] with x hx moved
      change T _ - _ = T (_ - poly x)
      change x - d • y ∈ «D».domain at moved
      rw [map_sub,center (x-d • y) moved y,point]
      congr 1
      dsimp only [poly]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [reading l x hx y]
      change d^l • T (((l.factorial:ℝ)⁻¹) • _) = T ((d^l*(l.factorial:ℝ)⁻¹) • _)
      rw [←T.map_smul,smul_smul]
      simp [p,J,v]
    refine ⟨(T.contDiff.comp regular).contDiffAt.congr_of_eventuallyEq germ,?_⟩
    intro i hi
    have bound (s : ℝ) (hs : s ∈ Icc 0 d) : ‖iteratedFDeriv ℝ (i+(k+1)) H (p+J z+s • v)‖ ≤ B*Real.exp (-b*‖y‖^2) := by
      rw [point]
      exact paid _ (path s hs) y _ (by omega)
    have rem := affine_taylor_center_jet H smooth p v J z hd (mul_nonneg hB (Real.exp_pos _).le) bound
    have nv : ‖v‖ = ‖y‖ := by simp [v,Prod.norm_def]
    have contraction : ‖J‖^i ≤ 1 := pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ X X)
    rw [((germ.iteratedFDeriv ℝ i).eq_of_nhds),T.iteratedFDeriv_comp_left regular.contDiffAt (by simp)]
    apply (T.norm_compContinuousMultilinearMap_le _).trans ((mul_le_mul_of_nonneg_left rem (norm_nonneg T)).trans _)
    rw [nv]
    have core : (‖y‖^(k+1)*‖J‖^i)*(B*Real.exp (-b*‖y‖^2)) ≤ B*(moment (k+1)*g) := calc
      _ ≤ ‖y‖^(k+1)*(B*Real.exp (-b*‖y‖^2)) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) contraction) (mul_nonneg hB (Real.exp_pos _).le)
      _ = B*(‖y‖^(k+1)*Real.exp (-b*‖y‖^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb (k+1)) hB
    calc
      _ ≤ ‖T‖*((B*(moment (k+1)*g))*d^(k+1)/(k.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right core (pow_nonneg hd.le _))
          (by positivity)) (norm_nonneg T)
      _ = fee (k+1)*d^(k+1)*g := by dsimp [fee]; rw [abs_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (positive k)) (pow_nonneg hd.le _)) (Real.exp_pos _).le

/-- The signed native rows of total degree at most q approximate the
actual transported physical amplitude. The source width and the cutoff
radius have separate powers. -/
theorem exists_physicalAmplitude_diagonal_jet_remainder (a : I) (t : MeanIntensityField A)
    (E : G.Coefficients a t) (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0, ∃ b > 0,
      ∀ m q N : ℕ, ∃ C ≥ 0, ∀ z ∈ centers, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight → ∀ y : X,
          let err := fun x ↦ (G.transport a) ((L.atNativeCenter x).physicalAmplitude t y d) -
            ∑ j ∈ Finset.range (q+1), d^j • ∑ l ∈ Finset.range (q-j+1), d^l • G.nativeReading pol a t j l y x
          ContDiffAt ℝ ∞ err z ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err z‖ ≤
            C*(d^(q+1)+ρ^N)*Real.exp (-b*‖y‖^2) := by
  classical
  intro L
  obtain ⟨r,hr,cap,K,_,cover,b,hb,width⟩ := E.exists_buffered_physical_width_taylor_jets (pol := pol) centers compact inside
  obtain ⟨c,hc,buy⟩ := G.centerAmplitude_taylor_jet_bounds pol a t E
  let W := tsupport (G.menu a).cutoff ∪ closedBall (0:X) 1
  obtain ⟨tube⟩ := exists_gaussianSourceTube centers W (interior K ∩ «D».domain) compact
    ((G.menu a).compactCutoff.union (isCompact_closedBall _ _)) (isOpen_interior.inter «D».openDomain)
    (fun z hz ↦ ⟨cover hz,inside hz⟩)
  let γ := min b (c/2)
  refine ⟨min r 1,lt_min hr one_pos,(min_le_left ..).trans cap,tube.cap,tube.positive,
    γ,lt_min hb (half_pos hc),?_⟩
  intro m q N
  let T := (G.transport a).toContinuousLinearMap
  obtain ⟨A₀,hA,wide⟩ := width m q N
  choose R pos rows using fun j l ↦ buy j l m
  let Iq := Finset.range (q+1)
  let Lq := fun j : ℕ ↦ Finset.range (q-j+1)
  let H := ∑ j ∈ Iq, R j (q-j)
  let P := ∑ j ∈ Iq, ∑ l ∈ Lq j, R j l
  let M := (N.factorial:ℝ)*Real.exp (1+1/(2*c))
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ ↦ pos _ _)
  have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ pos _ _))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT := mul_nonneg (norm_nonneg T) hA
  let C := (‖T‖*A₀ + H) + P*M
  refine ⟨C,add_nonneg (add_nonneg hT hH) (mul_nonneg hP hM),?_⟩
  intro z hz d hd ρ hρ flight y err
  have dr := hd.2.trans (min_le_left r 1)
  have d1 := hd.2.trans (min_le_right r 1)
  have target := «D».inside (inside hz)
  let gain := d^(q+1)+ρ^N
  have dp := pow_nonneg hd.1.le (q+1)
  have rp := pow_nonneg hρ.1.le N
  have gp : 0 ≤ gain := add_nonneg dp rp
  let g := Real.exp (-γ*‖y‖^2)
  have eg : 0 ≤ g := (Real.exp_pos _).le
  have weak (s : ℝ) (hs : γ ≤ s) : Real.exp (-s*‖y‖^2) ≤ g :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) (sq_nonneg _))
  let coeff := fun j l ↦ G.nativeReading pol a t j l y
  let poly := fun j (x : X) ↦ ∑ l ∈ Lq j, d^l • coeff j l x
  let allPoly := fun x : X ↦ ∑ j ∈ Iq, d^j • poly j x
  have coeffReg (j l : ℕ) : ContDiffAt ℝ ∞ (coeff j l) z := (rows j l z (inside hz) y).1.1
  have polyReg (j : ℕ) : ContDiffAt ℝ ∞ (poly j) z := ContDiffAt.sum (fun l _ ↦ (coeffReg j l).const_smul _)
  have allReg : ContDiffAt ℝ ∞ allPoly z := ContDiffAt.sum (fun j _ ↦ (polyReg j).const_smul _)
  by_cases active : ρ • y ∈ W
  · have path (s : ℝ) (hs : s ∈ Icc 0 d) : z-s • y ∈ interior K ∩ «D».domain := by
      have ratio : |-(s/ρ)| ≤ tube.cap := by
        rw [abs_neg,abs_of_nonneg (div_nonneg hs.1 hρ.1.le)]
        exact (div_le_div_of_nonneg_right hs.2 hρ.1.le).trans ((le_abs_self _).trans flight)
      have moved := tube.flight (-(s/ρ)) ratio z (tube.centers hz) _ active
      have mul : -(s/ρ)*ρ = -s := by field_simp [hρ.1.ne']
      simpa only [smul_smul,mul,neg_smul,sub_eq_add_neg] using moved
    let x₀ := z-d • y
    let thin := fun x : X ↦ (L.atNativeCenter (x+d • y)).physicalAmplitude t y d -
      ∑ j ∈ Iq, d^j • L.toTaylor.centerAmplitude t j y x
    have priceW := wide d ⟨hd.1,dr⟩ hρ x₀ (interior_subset (path d ⟨hd.1.le,le_rfl⟩).1) y
      (by simpa only [x₀,sub_add_cancel] using target)
    let head := fun x : X ↦ T (thin (-(d • y)+x))
    let tail := fun j (x : X) ↦ T (L.toTaylor.centerAmplitude t j y (x-d • y)) - poly j x
    have shift : -(d • y)+z = x₀ := by dsimp [x₀]; abel
    have st : ContDiffAt ℝ ∞ thin (-(d • y)+z) := by rw [shift]; exact priceW.1
    have rs : ContDiffAt ℝ ∞ (fun x ↦ thin (-(d • y)+x)) z :=
      st.comp z (contDiffAt_const.add contDiffAt_id)
    have rh : ContDiffAt ℝ ∞ head z := T.contDiff.contDiffAt.comp z rs
    have rt (j : ℕ) : ContDiffAt ℝ ∞ (tail j) z :=
      ((rows j (q-j) z (inside hz) y).2 d hd.1 (fun s hs ↦ (path s hs).2)).1
    have eq : err = fun x ↦ head x + ∑ j ∈ Iq, d^j • tail j x := by
      funext x
      have moved : -(d • y)+x = x-d • y := by abel
      change T ((L.atNativeCenter x).physicalAmplitude t y d) - (∑ j ∈ Iq, d^j • poly j x) = _
      simp only [head,tail,thin,moved,sub_add_cancel,map_sub,map_sum,map_smul,smul_sub,
        Finset.sum_sub_distrib]
      rw [sub_add_sub_cancel]
    rw [eq]
    refine ⟨rh.add (ContDiffAt.sum (fun j _ ↦ (rt j).const_smul _)),?_⟩
    intro k hk
    have front : ‖iteratedFDeriv ℝ k head z‖ ≤ (‖T‖*A₀)*gain*g := by
      change ‖iteratedFDeriv ℝ k (T ∘ (fun x ↦ thin (-(d • y)+x))) z‖ ≤ _
      rw [T.iteratedFDeriv_comp_left rs (by simp),iteratedFDeriv_comp_add_left,shift]
      apply (T.norm_compContinuousMultilinearMap_le _).trans ((mul_le_mul_of_nonneg_left (priceW.2 k hk) (norm_nonneg T)).trans _)
      calc
        _ ≤ ‖T‖*(A₀*gain*g) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (weak _ (min_le_left ..)) (mul_nonneg hA gp)) (norm_nonneg T)
        _ = _ := by ring
    have rear : ‖iteratedFDeriv ℝ k (fun x ↦ ∑ j ∈ Iq, d^j • tail j x) z‖ ≤ H*d^(q+1)*g := by
      rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ ((rt j).const_smul _).of_le (by simp))]
      apply (norm_sum_le _ _).trans
      simp only [H,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      have le : j ≤ q := by have := Finset.mem_range.mp hj; omega
      have price := ((rows j (q-j) z (inside hz) y).2 d hd.1 (fun s hs ↦ (path s hs).2)).2 k hk
      rw [iteratedFDeriv_const_smul_apply' ((rt j).of_le (by simp)),norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hd.1.le _)]
      have tot : d^j * d^(q-j+1) = d^(q+1) := by rw [←pow_add]; congr 1; omega
      calc
        _ ≤ d^j*(R j (q-j)*d^(q-j+1)*Real.exp (-c*‖y‖^2)) := mul_le_mul_of_nonneg_left price (pow_nonneg hd.1.le j)
        _ = (R j (q-j)*d^(q+1))*Real.exp (-c*‖y‖^2) := by rw [←tot]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (weak c ((min_le_right ..).trans (half_le_self hc.le)))
          (mul_nonneg (pos _ _) dp)
    change ‖iteratedFDeriv ℝ k (head + (fun x : X ↦ ∑ j ∈ Iq, d^j • tail j x)) z‖ ≤ _
    rw [iteratedFDeriv_add_apply (rh.of_le (by simp))
      ((ContDiffAt.sum (fun j _ ↦ (rt j).const_smul (d^j))).of_le (by simp))]
    apply (norm_add_le _ _).trans ((add_le_add front rear).trans _)
    calc
      _ ≤ (‖T‖*A₀)*gain*g + H*gain*g := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right rp) hH) eg)
      _ = (‖T‖*A₀+H)*gain*g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg hP hM)) gp) eg
  · have off : ρ • y ∉ tsupport (G.menu a).cutoff := fun h ↦ active (Or.inl h)
    have zero := (Coefficients.physicalAmplitude_off (pol := pol) (t := t) ⟨hd.1,dr.trans cap⟩ y off).eventuallyEq_of_mem
      ((site.chart i).open_target.mem_nhds target)
    have lost : err =ᶠ[𝓝 z] -allPoly := by
      filter_upwards [zero] with x hx
      change (G.transport a) _ - allPoly x = -allPoly x
      rw [hx,map_zero,zero_sub]
    refine ⟨allReg.neg.congr_of_eventuallyEq lost,?_⟩
    intro k hk
    rw [((lost.iteratedFDeriv ℝ k).eq_of_nhds),iteratedFDeriv_neg_apply,norm_neg]
    have raw : ‖iteratedFDeriv ℝ k allPoly z‖ ≤ P*Real.exp (-c*‖y‖^2) := by
      change ‖iteratedFDeriv ℝ k (fun x ↦ ∑ j ∈ Iq, d^j • poly j x) z‖ ≤ _
      rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ ((polyReg j).const_smul _).of_le (by simp))]
      apply (norm_sum_le _ _).trans
      rw [show P = ∑ j ∈ Iq, ∑ l ∈ Lq j, R j l by rfl,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [iteratedFDeriv_const_smul_apply' ((polyReg j).of_le (by simp)),norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hd.1.le _),Finset.sum_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd.1.le d1)).trans
      change ‖iteratedFDeriv ℝ k (fun x ↦ ∑ l ∈ Lq j, d^l • coeff j l x) z‖ ≤ _
      rw [iteratedFDeriv_fun_sum_apply (fun l _ ↦ ((coeffReg j l).const_smul _).of_le (by simp))]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l _
      rw [iteratedFDeriv_const_smul_apply' ((coeffReg j l).of_le (by simp)),norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hd.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd.1.le d1)).trans ((rows j l z (inside hz) y).1.2 k hk)
    apply raw.trans
    have out : 1 ≤ ρ*‖y‖ := by
      have h : ρ • y ∉ closedBall (0:X) 1 := fun hit ↦ active (Or.inr hit)
      exact le_of_lt (by simpa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ.1] using h)
    have one : 1 ≤ ρ^N*(1+‖y‖)^N := by
      rw [←mul_pow]
      exact one_le_pow₀ (out.trans (mul_le_mul_of_nonneg_left (by linarith) hρ.1.le))
    have gd := absorb_gaussian_power N hc ‖y‖ (norm_nonneg y)
    calc
      _ ≤ (ρ^N*(1+‖y‖)^N)*(P*Real.exp (-c*‖y‖^2)) :=
        le_mul_of_one_le_left (mul_nonneg hP (Real.exp_pos _).le) one
      _ = (P*ρ^N)*((1+‖y‖)^N*Real.exp (-c*‖y‖^2)) := by ring
      _ ≤ (P*ρ^N)*(M*Real.exp (-(c/2)*‖y‖^2)) := mul_le_mul_of_nonneg_left gd (mul_nonneg hP rp)
      _ = (P*M)*ρ^N*Real.exp (-(c/2)*‖y‖^2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (le_add_of_nonneg_left (add_nonneg hT hH)) (le_add_of_nonneg_left dp) rp
        (add_nonneg (add_nonneg hT hH) (mul_nonneg hP hM))) (weak _ (min_le_right ..))
        (Real.exp_pos _).le (mul_nonneg (add_nonneg (add_nonneg hT hH) (mul_nonneg hP hM)) gp)

/-- Value remainder for the original diagonal native terms. -/
theorem exists_physicalAmplitude_diagonal_remainder (a : I) (t : MeanIntensityField A)
    (E : G.Coefficients a t) (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0, ∃ b > 0,
      ∀ q N : ℕ, ∃ C ≥ 0, ∀ z ∈ centers, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight → ∀ y : X,
          ‖(G.transport a) ((L.atNativeCenter z).physicalAmplitude t y d) -
            ∑ j ∈ Finset.range (q+1), d^j • ∑ l ∈ Finset.range (q-j+1), d^l • G.nativeReading pol a t j l y z‖ ≤
            C*(d^(q+1)+ρ^N)*Real.exp (-b*‖y‖^2) := by
  intro L
  obtain ⟨r,hr,cap,s,hs,b,hb,buy⟩ := G.exists_physicalAmplitude_diagonal_jet_remainder pol a t E centers compact inside
  refine ⟨r,hr,cap,s,hs,b,hb,?_⟩
  intro q N
  obtain ⟨C,hC,paid⟩ := buy 0 q N
  refine ⟨C,hC,?_⟩
  intro z hz d hd ρ hρ flight y
  simpa only [norm_iteratedFDeriv_zero] using (paid z hz d hd hρ flight y).2 0 le_rfl

theorem exists_nativeReading_rows (a : I) (t : MeanIntensityField A) (E : G.Coefficients a t) (j r N : ℕ) :
    ∃ fee ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 →
      ∃ rows : MaterialIntegralRows N v «D».domain volume (G.nativeReading pol a t j r), rows.price = fee := by
  obtain ⟨b,hb,buy⟩ := G.exists_centerAmplitude_model pol a t E
  obtain ⟨H,smoothH,_,reading,fee,h₁,paid⟩ := buy j (N+r)
  let rows := fun (v : Pos) (hv : (v:ℝ) ≤ 1) ↦ signedSpatialMoment_rows (G.transport a).toContinuousLinearMap
    N r H smoothH «D».openDomain hb h₁ paid v hv (G.nativeReading pol a t j r) (reading r)
  let first := rows ⟨1,one_pos⟩ le_rfl
  exact ⟨first.price,first.price_nonnegative,fun v hv ↦ ⟨rows v hv,rfl⟩⟩

/-- Reindex the actual dependent menu at the observation. No ordering
or distinctness of the numerical values of angular marks is used. -/
theorem operatorIntegrand_eq (z : «D».domain) (t : MeanIntensityField A) (q : ℕ) (y : X) :
    (G.table pol).operatorIntegrand t q z y = ∑ b : I, ∑ j : Fin (q+1),
      G.nativeReading pol b t j.val (q-j.val) y z.1 := by
  classical
  let f := fun u : Slots z ↦ ∑ j : Fin (q+1),
    ((G.table pol).source z u.1 u.2).nativeTerm t j.val (q-j.val) y
  calc
    _ = ∑ u : Slots z, f u := (Fintype.sum_sigma _).symm
    _ = ∑ b : I, f (G.labels z b) := ((G.labels z).sum_comp f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro j _
      exact centeredSpatialTable_nativeTerm G.labels (G.mother pol) (fun _ ↦ rfl) z b t j.val (q-j.val) y

end SpatialGaussianFamily
end Mothers

section Sums
variable {Z Y Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] [MeasurableSpace Θ] {N : ℕ} {v : {d : ℝ // 0 < d}} {O : Set Z} {μ : Measure Θ}
  {I : Type*} [Fintype I]

/-- Sum the true observation jets on the common open source chart.
Coincidence is needed on that chart only. Its exterior extension never
enters the prices. -/
def MaterialIntegralRows.finiteSum {f : I → Θ → Z → Y} (rows : ∀ i, MaterialIntegralRows N v O μ (f i))
    (op : IsOpen O) (g : Θ → Z → Y) (same : ∀ z ∈ O, ∀ y, g y z = ∑ i, f i y z) :
    MaterialIntegralRows N v O μ g := by
  classical
  have reg : ∀ᵐ y ∂μ, ∀ i, ContDiffOn ℝ ∞ (f i y) O := ae_all_iff.mpr (fun i ↦ (rows i).regular)
  have read (y : Θ) (sr : ∀ i, ContDiffOn ℝ ∞ (f i y) O) (k : ℕ) (z : Z) (hz : z ∈ O) :
      iteratedFDeriv ℝ k (g y) z = ∑ i, iteratedFDeriv ℝ k (f i y) z := by
    have «near» : g y =ᶠ[𝓝 z] fun x ↦ ∑ i, f i y x := by
      filter_upwards [op.mem_nhds hz] with x hx
      exact same x hx y
    rw [((«near».iteratedFDeriv ℝ k).eq_of_nhds),iteratedFDeriv_fun_sum_apply
      (fun i _ ↦ ((sr i).contDiffAt (op.mem_nhds hz)).of_le (by simp))]
  refine {
    openDomain := op
    regular := reg.mono fun y hr ↦ (ContDiffOn.sum (fun i _ ↦ hr i)).congr (fun z hz ↦ same z hz y)
    measurable := ?_
    envelope := fun k y ↦ ∑ i, (rows i).envelope k y
    integrable := fun k hk ↦ integrable_finsetSum _ fun i _ ↦ (rows i).integrable k hk
    nonnegative := ?_
    bound := ?_ }
  · intro k hk z hz
    exact (Finset.aestronglyMeasurable_fun_sum _ (fun i _ ↦ (rows i).measurable k hk z hz)).congr
      (reg.mono (fun y h ↦ (read y h k z hz).symm))
  · intro k hk
    filter_upwards [ae_all_iff.mpr (fun i : I ↦ (rows i).nonnegative k hk)] with y all
    exact Finset.sum_nonneg (fun i _ ↦ all i)
  · intro k hk
    filter_upwards [reg,ae_all_iff.mpr (fun i : I ↦ (rows i).bound k hk)] with y sr costs
    intro z hz
    rw [read y sr k z hz]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le k)).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ costs i z hz

theorem MaterialIntegralRows.finiteSum_price {f : I → Θ → Z → Y} (rows : ∀ i, MaterialIntegralRows N v O μ (f i))
    (op : IsOpen O) (g : Θ → Z → Y) (same : ∀ z ∈ O, ∀ y, g y z = ∑ i, f i y z) :
    (MaterialIntegralRows.finiteSum rows op g same).price = ∑ i, (rows i).price := by
  unfold MaterialIntegralRows.price
  change (∑ k ∈ Finset.range (N+1), ∫ y, ∑ i, (rows i).envelope k y ∂μ) = _
  calc
    _ = ∑ k ∈ Finset.range (N+1), ∑ i, ∫ y, (rows i).envelope k y ∂μ :=
      Finset.sum_congr rfl fun k hk ↦ integral_finsetSum _ (fun i _ ↦
        (rows i).integrable k (by have := Finset.mem_range.mp hk; omega))
    _ = _ := Finset.sum_comm

private def MaterialIntegralRows.linearOn {f : Θ → Z → Y} {U : Set Z}
    (R : MaterialIntegralRows N v U μ f) (op : IsOpen O) (inside : O ⊆ U) (T : Y →L[ℝ] Y) :
    MaterialIntegralRows N v O μ (fun θ x ↦ T (f θ x)) where
  openDomain := op
  regular := R.regular.mono (fun θ hθ ↦ T.contDiff.comp_contDiffOn (hθ.mono inside))
  measurable j hj x hx := by
    let ev := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ Z) Y Y T
    exact (ev.continuous.comp_aestronglyMeasurable (R.measurable j hj x (inside hx))).congr
      (R.regular.mono (fun θ hθ ↦ (T.iteratedFDeriv_comp_left
        (hθ.contDiffAt (R.openDomain.mem_nhds (inside hx))) (by simp)).symm))
  envelope j θ := ‖T‖ * R.envelope j θ
  integrable j hj := (R.integrable j hj).const_mul _
  nonnegative j hj := (R.nonnegative j hj).mono (fun _ h ↦ mul_nonneg (norm_nonneg _) h)
  bound j hj := by
    filter_upwards [R.regular,R.bound j hj] with θ reg price
    intro x hx
    change (v:ℝ)^j*‖iteratedFDeriv ℝ j (T ∘ f θ) x‖ ≤ _
    rw [T.iteratedFDeriv_comp_left (reg.contDiffAt (R.openDomain.mem_nhds (inside hx))) (by simp)]
    calc
      _ ≤ (v:ℝ)^j*(‖T‖*‖iteratedFDeriv ℝ j (f θ) x‖) :=
        mul_le_mul_of_nonneg_left (T.norm_compContinuousMultilinearMap_le _) (pow_nonneg v.property.le _)
      _ = ‖T‖*((v:ℝ)^j*‖iteratedFDeriv ℝ j (f θ) x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (price x (inside hx)) (norm_nonneg _)

theorem MaterialIntegralRows.value_integrable {f : Θ → Z → Y} (row : MaterialIntegralRows N v O μ f)
    {z : Z} (hz : z ∈ O) : Integrable (fun y ↦ f y z) μ := by
  let C := (continuousMultilinearCurryFin0 ℝ Z Y).toContinuousLinearEquiv.toContinuousLinearMap
  exact C.integrable_comp (row.jet_integrable (j := 0) (Nat.zero_le N) hz)

end Sums

section Diagonal
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Pos" => {s : ℝ // 0 < s}
local notation "IM" => 𝓘(ℝ,X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator
local notation "Term" => (q : Fin (degree+1)) × (I × Fin (q.val+1))
local notation "input" => (fun q : Fin (degree+1) ↦ (history (degree-q.val)).2)

/-- All center jets of the integrated, diagonal Taylor remainder of one
original mother. Differentiation is in the native volume integral. -/
theorem exists_mother_continuum_taylor_jet_remainder (a : I) (t : MeanIntensityField A)
    (E : G.Coefficients a t) (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0,
      ∀ m q N : ℕ, ∃ C ≥ 0, ∀ z ∈ centers, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight →
        let src := L.atNativeCenter z
        Integrable (fun y ↦ src.physicalAmplitude t y d) src.nativeMeasure ∧
        let err := fun x : X ↦
          let source := L.atNativeCenter x
          source.transport (∫ y, source.physicalAmplitude t y d ∂source.nativeMeasure) -
            ∑ l ∈ Finset.range (q+1), d^l • source.toTaylor.coefficient t l
        ContDiffAt ℝ ∞ err z ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err z‖ ≤ C*(d^(q+1)+ρ^N) := by
  classical
  intro L
  obtain ⟨r,hr,cap,s,hs,b,hb,purchase⟩ := G.exists_physicalAmplitude_diagonal_jet_remainder pol a t E centers compact inside
  obtain ⟨r₀,hr₀,_,s₀,hs₀,localRows⟩ := E.exists_physicalAmplitude_integral_rows (pol := pol) centers compact inside
  obtain ⟨_,_,getRows⟩ := localRows 0 0
  refine ⟨min r r₀,lt_min hr hr₀,(min_le_left ..).trans cap,min s s₀,lt_min hs hs₀,?_⟩
  intro m q N
  obtain ⟨C,hC,paid⟩ := purchase m q N
  let mass := ∫ y : X, Real.exp (-b*‖y‖^2)
  have hm : 0 ≤ mass := integral_nonneg (fun _ ↦ (Real.exp_pos _).le)
  refine ⟨C*mass,mul_nonneg hC hm,?_⟩
  intro z hz d hd ρ hρ flight src
  obtain ⟨intPhys,_,⟨O,hzO,insideO,patch⟩,_,_⟩ :=
    getRows d ⟨hd.1,hd.2.trans (min_le_right ..)⟩ hρ (flight.trans (min_le_right ..)) z hz
  refine ⟨intPhys,?_⟩
  intro err
  let T := (G.transport a).toContinuousLinearMap
  let phys := fun (y x : X) ↦ (L.atNativeCenter x).physicalAmplitude t y d
  let frozen := fun (y x : X) ↦ GaussianSourcePlan.materialAngularIntegrand (G.plan a) (G.measureData a)
    (pol a) G.order (G.shrink a) t y (0,x)
  let row := fun j l ↦ G.nativeReading pol a t j l
  let poly := fun j (y x : X) ↦ ∑ l ∈ Finset.range (q-j+1), d^l • row j l y x
  let total := fun (y x : X) ↦ ∑ j ∈ Finset.range (q+1), d^j • poly j y x
  let gap := fun (y x : X) ↦ T (phys y x) - total y x
  let Key := Unit ⊕ (Unit ⊕ ((j : Fin (q+1)) × Fin (q-j.val+1)))
  let part : Key → X → X → StrongDual ℝ S
    | .inl _ => fun y x ↦ T (phys y x - frozen y x)
    | .inr (.inl _) => row 0 0
    | .inr (.inr ⟨j,l⟩) => fun y x ↦ (-(d^j.val*d^l.val)) • row j.val l.val y x
  have same (y x : X) : gap y x = ∑ u : Key, part u y x := by
    have base : T (frozen y x) = row 0 0 y x := G.transport_frozen_nativeReading pol a t x y
    let term := fun (j l : ℕ) ↦ (d^j*d^l) • row j l y x
    have byFin : total y x = ∑ j : Fin (q+1), ∑ l : Fin (q-j.val+1), term j.val l.val := by
      change (∑ j ∈ Finset.range (q+1), d^j • poly j y x) = _
      rw [Finset.sum_range (fun j ↦ d^j • poly j y x)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [poly,Finset.smul_sum,smul_smul]
      exact Finset.sum_range (fun l ↦ term j.val l)
    have negTerm (j l : ℕ) : (-(d^j*d^l)) • row j l y x = -term j l :=
      neg_smul (d^j*d^l) (row j l y x)
    simp only [gap,byFin,Key,Fintype.sum_sum_type,Fintype.sum_sigma,Finset.sum_const,
      Finset.card_univ,Fintype.card_unit,one_nsmul,part,map_sub,base,negTerm,
      Finset.sum_neg_distrib]
    abel
  have op : IsOpen O := (patch 0).some.openDomain
  have allRows (l : ℕ) : Nonempty (MaterialIntegralRows l ⟨1,one_pos⟩ O volume gap) := by
    obtain ⟨R⟩ := patch l
    have native (i h : ℕ) : Nonempty (MaterialIntegralRows l ⟨1,one_pos⟩ «D».domain volume (row i h)) := by
      obtain ⟨_,_,buy⟩ := G.exists_nativeReading_rows pol a t E i h l
      obtain ⟨S,_⟩ := buy ⟨1,one_pos⟩ le_rfl
      exact ⟨S⟩
    let piece (u : Key) : MaterialIntegralRows l ⟨1,one_pos⟩ O volume (part u) := by
      rcases u with _ | _ | ⟨j,h⟩
      · exact R.linearOn op Subset.rfl T
      · exact (native 0 0).some.linearOn op insideO (ContinuousLinearMap.id ℝ _)
      · exact (native j.val h.val).some.linearOn op insideO
          ((-(d^j.val*d^h.val)) • ContinuousLinearMap.id ℝ _)
    exact ⟨MaterialIntegralRows.finiteSum piece op gap (fun x _ y ↦ same y x)⟩
  have rowI (j l : ℕ) (x : X) (hx : x ∈ O) : Integrable (fun y ↦ row j l y x) volume := by
    obtain ⟨_,_,buy⟩ := G.exists_nativeReading_rows pol a t E j l 0
    obtain ⟨R,_⟩ := buy ⟨1,one_pos⟩ le_rfl
    exact R.value_integrable (insideO hx)
  have intP (x : X) (hx : x ∈ O) : Integrable (fun y ↦ phys y x) volume := by
    have base : (fun y ↦ frozen y x) = fun y ↦ (G.transport a).symm (row 0 0 y x) := by
      funext y
      apply (G.transport a).injective
      rw [(G.transport a).apply_symm_apply]
      exact G.transport_frozen_nativeReading pol a t x y
    have fi : Integrable (fun y ↦ frozen y x) volume := by
      rw [base]
      exact (G.transport a).symm.toContinuousLinearMap.integrable_comp (rowI 0 0 x hx)
    have ei := (patch 0).some.value_integrable hx
    exact (ei.add fi).congr (ae_of_all _ (fun y ↦ sub_add_cancel _ _))
  have germ : err =ᶠ[𝓝 z] fun x ↦ ∫ y, gap y x := by
    filter_upwards [op.mem_nhds hzO] with x hx
    let srcX := L.atNativeCenter x
    have inn (j : ℕ) : Integrable (fun y ↦ poly j y x) volume :=
      integrable_finsetSum _ (fun l _ ↦ (rowI j l x hx).smul (d^l))
    have out : Integrable (fun y ↦ total y x) volume :=
      integrable_finsetSum _ (fun j _ ↦ (inn j).smul (d^j))
    have integralPoly : (∫ y, total y x) = ∑ l ∈ Finset.range (q+1), d^l • srcX.toTaylor.coefficient t l := by
      rw [←srcX.toTaylor.triangular_center_polynomial t q d]
      change (∫ y, ∑ j ∈ Finset.range (q+1), d^j • poly j y x) = _
      have intJ (j : ℕ) : Integrable (fun y ↦ d^j • poly j y x) volume := (inn j).smul (d^j)
      rw [integral_finsetSum _ (fun j _ ↦ intJ j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_smul]
      apply congrArg (fun v : StrongDual ℝ S ↦ d^j • v)
      change (∫ y, ∑ l ∈ Finset.range (q-j+1), d^l • row j l y x) = _
      have intL (l : ℕ) : Integrable (fun y ↦ d^l • row j l y x) volume := (rowI j l x hx).smul (d^l)
      rw [integral_finsetSum _ (fun l _ ↦ intL l)]
      apply Finset.sum_congr rfl
      intro l _
      rw [integral_smul]
      exact congrArg (fun v : StrongDual ℝ S ↦ d^l • v) (srcX.moment_eq_integral t j l).symm
    change (G.transport a) (∫ y, phys y x) - _ = ∫ y, T (phys y x) - total y x
    rw [←integralPoly,integral_sub (T.integrable_comp (intP x hx)) out,
      T.integral_comp_comm (intP x hx)] <;> rfl
  refine ⟨((materialIntegral_smooth op allRows).contDiffAt (op.mem_nhds hzO)).congr_of_eventuallyEq germ,?_⟩
  intro k hk
  obtain ⟨R⟩ := allRows m
  rw [((germ.iteratedFDeriv ℝ k).eq_of_nhds),R.integral_jet hk hzO]
  have quote := paid z hz d ⟨hd.1,hd.2.trans (min_le_left ..)⟩ hρ (flight.trans (min_le_left ..))
  have point (y : X) : ‖iteratedFDeriv ℝ k (gap y) z‖ ≤
      C*(d^(q+1)+ρ^N)*Real.exp (-b*‖y‖^2) := (quote y).2 k hk
  have bound := norm_integral_le_of_norm_le ((integrable_floor_gaussian n hb).const_mul (C*(d^(q+1)+ρ^N)))
    (ae_of_all _ point)
  simpa only [mass,integral_const_mul,mul_right_comm] using bound

/-- The integrated positive-width mother against its original triangular
Taylor operator, in its original native measure. All signed center
moments of total degree at most q are retained. -/
theorem exists_mother_continuum_taylor_remainder (a : I) (t : MeanIntensityField A)
    (E : G.Coefficients a t) (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let L := G.mother pol a
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ flight > 0,
      ∀ q N : ℕ, ∃ C ≥ 0, ∀ z ∈ centers, ∀ d ∈ Ioc (0:ℝ) r,
        let ρ := G.radius a d
        ρ ∈ Ioc (0:ℝ) 1 → |d/ρ| ≤ flight →
        let src := L.atNativeCenter z
        Integrable (fun y ↦ src.physicalAmplitude t y d) src.nativeMeasure ∧
        ‖src.transport (∫ y, src.physicalAmplitude t y d ∂src.nativeMeasure) -
          ∑ l ∈ Finset.range (q+1), d^l • src.toTaylor.coefficient t l‖ ≤ C*(d^(q+1)+ρ^N) := by
  intro L
  obtain ⟨r,hr,cap,s,hs,buy⟩ := G.exists_mother_continuum_taylor_jet_remainder pol a t E centers compact inside
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro q N
  obtain ⟨C,hC,paid⟩ := buy 0 q N
  refine ⟨C,hC,?_⟩
  intro z hz d hd ρ hρ flight src
  obtain ⟨integrable,_,bound⟩ := paid z hz d hd hρ flight
  exact ⟨integrable,by simpa only [norm_iteratedFDeriv_zero] using bound 0 le_rfl⟩

private theorem finite_history_polynomial (d : ℝ) (z : «D».domain) :
    (∑ h ∈ Finset.range (degree+1), d^h • ∑ l ∈ Finset.range (degree-h+1),
      d^l • (G.table pol).operator l (history h).2 z) =
    «D».readGlobalMeanTensor T z.1 + ∑ l ∈ Finset.range (degree+1),
      d^l • «D».materialMeanDifference A table T C l z.1 := by
  classical
  let f := fun h l : ℕ ↦ d^(h+l) • (G.table pol).operator l (history h).2 z
  let coeff := fun k ↦ ∑ l : Fin (k+1), (G.table pol).operator l.val (history (k-l.val)).2 z
  have group : (∑ h ∈ Finset.range (degree+1), d^h • ∑ l ∈ Finset.range (degree-h+1),
      d^l • (G.table pol).operator l (history h).2 z) = ∑ k ∈ Finset.range (degree+1), d^k • coeff k := by
    calc
      _ = ∑ h ∈ Finset.range (degree+1), ∑ l ∈ Finset.range (degree+1-h), f h l := by
        apply Finset.sum_congr rfl
        intro h hh
        have eq : degree+1-h = degree-h+1 := by have := Finset.mem_range.mp hh; omega
        simp only [eq,f,Finset.smul_sum,smul_smul,pow_add]
      _ = ∑ k ∈ Finset.range (degree+1), ∑ h ∈ Finset.range (k+1), f h (k-h) :=
        (Finset.sum_range_diag_flip (degree+1) f).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        let g := fun l : ℕ ↦ d^k • (G.table pol).operator l (history (k-l)).2 z
        have refl : (∑ h ∈ Finset.range (k+1), f h (k-h)) =
            ∑ h ∈ Finset.range (k+1), g (k+1-1-h) := by
          apply Finset.sum_congr rfl
          intro h hh
          have le : h ≤ k := by have := Finset.mem_range.mp hh; omega
          simp only [f,g,Nat.add_sub_cancel,Nat.sub_sub_self le,Nat.add_sub_of_le le]
        rw [refl,Finset.sum_range_reflect]
        simp only [coeff,Finset.smul_sum]
        exact Finset.sum_range g
  obtain ⟨base,higher⟩ := «D».materialMeanDifference_coefficients A table T C z
  have zero : coeff 0 = «D».readGlobalMeanTensor T z.1 + «D».materialMeanDifference A table T C 0 z.1 := by
    change (∑ l : Fin 1, (G.table pol).operator l.val (history (0-l.val)).2 z) = _
    rw [Fin.sum_univ_one]
    exact sub_eq_iff_eq_add.mp base
  have succ (k : ℕ) : coeff (k+1) = «D».materialMeanDifference A table T C (k+1) z.1 := by
    change (∑ j : Fin ((k+1)+1), (G.table pol).operator j.val (history ((k+1)-j.val)).2 z) = _
    rw [Fin.sum_univ_succ]
    simpa only [Fin.val_zero,Fin.val_succ,Nat.sub_zero] using sub_eq_zero.mp (higher k)
  rw [group,Finset.sum_range_succ',Finset.sum_range_succ' (f := fun l ↦ d^l • «D».materialMeanDifference A table T C l z.1)]
  simp only [zero,succ,pow_zero,one_smul]
  abel

/-- Buy the high-order remainder before combining the signed grades of
the constructed intensity history. The positive-width evaluation uses
one intensity on each original mother. Its Taylor polynomial is the
original target plus the normal material differences of that history. -/
theorem exists_constructed_history_continuum_jet_remainder
    (E : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (input j))
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let packet := fun (d : ℝ) ↦ fun z b l ↦ ∑ j : Fin (degree+1), d^j.val * (history j.val).2 z b l
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ fee ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        let err := fun x : X ↦
          let source := fun a ↦ (G.mother pol a).atNativeCenter x
          (∑ a, (source a).transport (∫ y, (source a).physicalAmplitude (packet d) y d ∂(source a).nativeMeasure)) -
            («D».readGlobalMeanTensor T x + ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A table T C l x)
        ∀ z : «D».domain, z.1 ∈ centers →
        let src := fun a ↦ (G.mother pol a).atNativeCenter z.1
        (∀ a, Integrable (fun y ↦ (src a).physicalAmplitude (packet d) y d) (src a).nativeMeasure) ∧
        ContDiffAt ℝ ∞ err z.1 ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err z.1‖ ≤ fee*(d^(degree+1)+∑ a, (G.radius a d)^N) := by
  classical
  intro packet
  let J := Fin (degree+1)
  let hist := fun (j : J) ↦ (history j.val).2
  have data (j : J) (a : I) : G.Coefficients a (hist j) := by
    let v : Fin (degree+1) := ⟨degree-j.val,by omega⟩
    have eq : degree-v.val = j.val := by dsimp [v]; omega
    simpa only [hist,eq] using E v a
  obtain ⟨K,hK,covered,domain⟩ := exists_compact_between compact «D».openDomain inside
  choose rad hr cap trav ht buy using fun p : J × I ↦
    G.exists_mother_continuum_taylor_jet_remainder pol p.2 (hist p.1) (data p.1 p.2) K hK domain
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p : J × I, s < min (rad p) (trav p) :=
    eventually_all.2 (fun p ↦ (eventually_lt_nhds (lt_min (hr p) (ht p))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs,h⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and small).exists
  have fit (p : J × I) := (h p).le.trans (min_le_left ..)
  have go (p : J × I) := (h p).le.trans (min_le_right ..)
  refine ⟨min s 1,lt_min hs one_pos,fun a ↦ (min_le_left ..).trans ((fit ((0:J),a)).trans (cap _)),s,hs,?_⟩
  intro m N
  choose cost pos price using fun p : J × I ↦ buy p m (degree-p.1.val) N
  refine ⟨∑ a : I, ∑ j : J, cost (j,a),Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ pos _)),?_⟩
  intro d hd bounds err
  let src := fun (a : I) (x : X) ↦ (G.mother pol a).atNativeCenter x
  let f := fun (j : J) (a : I) (x y : X) ↦ (src a x).physicalAmplitude (hist j) y d
  let P := fun (j : J) (a : I) (x : X) ↦ ∑ l ∈ Finset.range (degree-j.val+1),
    d^l • (src a x).toTaylor.coefficient (hist j) l
  let totalValue := fun (j : J) (a : I) (x : X) ↦ (src a x).transport (∫ y, f j a x y ∂(src a x).nativeMeasure)
  let diff := fun (j : J) (a : I) x ↦ totalValue j a x - P j a x
  have paid (x : X) (hx : x ∈ K) (j : J) (a : I) :
      Integrable (f j a x) (src a x).nativeMeasure ∧ ContDiffAt ℝ ∞ (diff j a) x ∧ ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (diff j a) x‖ ≤ cost (j,a)*(d^(degree-j.val+1)+(G.radius a d)^N) :=
    price (j,a) x hx d ⟨hd.1,hd.2.trans ((min_le_left ..).trans (fit _))⟩
      (bounds a).1 ((bounds a).2.trans (go _))
  have intensity (L : MaterialPrimarySource A) (x : X) :
      L.siteIntensity (packet d) x = ∑ j : J, d^j.val * L.siteIntensity (hist j) x := by
    cases hsite : L.site x with
    | none => simp [MaterialPrimarySource.siteIntensity,hsite]
    | some label =>
      rcases label with ⟨w,b,l⟩
      simp [MaterialPrimarySource.siteIntensity,hsite,packet,hist,J]
  have amplitude (a : I) (x y : X) :
      (src a x).physicalAmplitude (packet d) y d = ∑ j : J, d^j.val • f j a x y := by
    simp only [f,MaterialPrimarySource.physicalAmplitude,intensity,Finset.sum_mul,Finset.sum_smul,smul_smul,mul_assoc]
  have int (a : I) (x : X) (hx : x ∈ K) : Integrable (fun y ↦ (src a x).physicalAmplitude (packet d) y d)
      (src a x).nativeMeasure := by
    rw [funext (amplitude a x)]
    exact integrable_finsetSum _ (fun j _ ↦ (paid x hx j a).1.smul (d^j.val))
  have continuum (a : I) (x : X) (hx : x ∈ K) : (src a x).transport
      (∫ y, (src a x).physicalAmplitude (packet d) y d ∂(src a x).nativeMeasure) =
      ∑ j : J, d^j.val • totalValue j a x := by
    have intJ (j : J) : Integrable (fun y ↦ d^j.val • f j a x y) (src a x).nativeMeasure :=
      (paid x hx j a).1.smul (d^j.val)
    rw [funext (amplitude a x),integral_finsetSum _ (fun j _ ↦ intJ j)]
    simp only [integral_smul,map_sum,map_smul,totalValue]
  have tableSum (z : «D».domain) (t : MeanIntensityField A) (l : ℕ) :
      (G.table pol).operator l t z = ∑ a, (src a z.1).toTaylor.coefficient t l := by
    let term := fun u : (b : Fin (A z).count) × Fin ((A z).menu b).count ↦ ((G.table pol).source z u.1 u.2).toTaylor.coefficient t l
    calc
      _ = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a, term (G.labels z a) := ((G.labels z).sum_comp term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        change ((G.mother pol ((G.labels z).symm (G.labels z a))).atNativeCenter z.1).toTaylor.coefficient t l = _
        rw [Equiv.symm_apply_apply]
  have regroup (z : «D».domain) : (∑ a : I, ∑ j : J, d^j.val • P j a z.1) =
      «D».readGlobalMeanTensor T z.1 + ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A table T C l z.1 := by
    rw [←G.finite_history_polynomial pol T C degree d z,Finset.sum_comm]
    dsimp only [P,hist,J]
    rw [Finset.sum_range (fun j ↦ d^j • ∑ l ∈ Finset.range (degree-j+1),
      d^l • (G.table pol).operator l (history j).2 z)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tableSum,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
  intro z hz source
  have hzK := interior_subset (covered hz)
  have germ : err =ᶠ[𝓝 z.1] fun x ↦ ∑ a, ∑ j : J, d^j.val • diff j a x := by
    filter_upwards [isOpen_interior.mem_nhds (covered hz)] with x hx
    have hKx := interior_subset hx
    change (∑ a : I, (src a x).transport (∫ y, (src a x).physicalAmplitude (packet d) y d ∂(src a x).nativeMeasure)) -
      _ = ∑ a : I, ∑ j : J, d^j.val • diff j a x
    rw [←regroup ⟨x,domain hKx⟩]
    simp only [fun a ↦ continuum a x hKx,diff,smul_sub,Finset.sum_sub_distrib]
  have stage (a : I) : ContDiffAt ℝ ∞ (fun x ↦ ∑ j : J, d^j.val • diff j a x) z.1 :=
    ContDiffAt.sum (fun j _ ↦ (paid z.1 hzK j a).2.1.const_smul _)
  refine ⟨fun a ↦ int a z.1 hzK,(ContDiffAt.sum (fun a _ ↦ stage a)).congr_of_eventuallyEq germ,?_⟩
  intro k hk
  rw [((germ.iteratedFDeriv ℝ k).eq_of_nhds),iteratedFDeriv_fun_sum_apply (fun a _ ↦ (stage a).of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ ((paid z.1 hzK j a).2.1.const_smul _).of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [iteratedFDeriv_const_smul_apply' ((paid z.1 hzK j a).2.1.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd.1.le _)]
  have power : d^j.val*d^(degree-j.val+1) = d^(degree+1) := by rw [←pow_add]; congr 1; omega
  have unit : d^j.val ≤ 1 := pow_le_one₀ hd.1.le (hd.2.trans (min_le_right ..))
  have tail : d^j.val*(G.radius a d)^N ≤ ∑ b, (G.radius b d)^N :=
    (mul_le_of_le_one_left (pow_nonneg (bounds a).1.1.le _) unit).trans
      (Finset.single_le_sum (fun b _ ↦ pow_nonneg (bounds b).1.1.le _) (Finset.mem_univ a))
  calc
    _ ≤ d^j.val*(cost (j,a)*(d^(degree-j.val+1)+(G.radius a d)^N)) :=
      mul_le_mul_of_nonneg_left ((paid z.1 hzK j a).2.2 k hk) (pow_nonneg hd.1.le _)
    _ = cost (j,a)*(d^(degree+1)+d^j.val*(G.radius a d)^N) := by rw [←power]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl tail) (pos _)

/-- For a family with its actual power cutoff, the complete signed history
has the physical Taylor order on a single interval of widths. The cutoff
tail order is chosen before purchasing any observation derivatives. -/
theorem exists_power_history_continuum_jet_remainder {ν : ℝ} (positive : 0 < ν) (small : ν < 1)
    (radius : ∀ a (d : ℝ), 0 < d → G.radius a d = d^ν)
    (E : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (input j))
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let packet := fun (d : ℝ) ↦ fun z b l ↦ ∑ j : Fin (degree+1), d^j.val * (history j.val).2 z b l
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∀ m : ℕ, ∃ fee ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
      let err := fun x : X ↦
        let source := fun a ↦ (G.mother pol a).atNativeCenter x
        (∑ a, (source a).transport (∫ y, (source a).physicalAmplitude (packet d) y d ∂(source a).nativeMeasure)) -
          («D».readGlobalMeanTensor T x + ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A table T C l x)
      ∀ z : «D».domain, z.1 ∈ centers →
      let src := fun a ↦ (G.mother pol a).atNativeCenter z.1
      (∀ a, Integrable (fun y ↦ (src a).physicalAmplitude (packet d) y d) (src a).nativeMeasure) ∧
      ContDiffAt ℝ ∞ err z.1 ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err z.1‖ ≤ fee*d^(degree+1) := by
  classical
  intro packet
  obtain ⟨r,hr,cap,s,hs,buy⟩ := G.exists_constructed_history_continuum_jet_remainder pol T C degree E centers compact inside
  have nonzero : ∀ᶠ d in 𝓝[>] (0:ℝ), d^ν ≠ 0 := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with d hd
    exact (Real.rpow_pos_of_pos hd ν).ne'
  obtain ⟨η,hη,flight⟩ := exists_gaussian_radius_width (ρ := fun d : ℝ ↦ d^ν) s hs
    (gaussian_power_effective_radius small) nonzero
  obtain ⟨N,hN⟩ := exists_nat_gt (((degree+1:ℕ):ℝ)/ν)
  have order : ((degree+1:ℕ):ℝ) ≤ ν*(N:ℝ) := by
    simpa only [mul_comm ν] using ((div_lt_iff₀ positive).mp hN).le
  refine ⟨min r (min η 1),lt_min hr (lt_min hη one_pos),fun a ↦ (min_le_left ..).trans (cap a),?_⟩
  intro m
  obtain ⟨fee,hfee,paid⟩ := buy m N
  refine ⟨fee*(1+(Fintype.card I : ℝ)),by positivity,?_⟩
  intro d hd err z hz src
  have limit := hd.2.trans (min_le_right ..)
  have unit : d ≤ 1 := limit.trans (min_le_right ..)
  have reach (a : I) : G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ s := by
    rw [radius a d hd.1]
    exact ⟨⟨Real.rpow_pos_of_pos hd.1 ν,Real.rpow_le_one hd.1.le unit positive.le⟩,
      (flight d ⟨hd.1,limit.trans (min_le_left ..)⟩).2⟩
  have term (a : I) : (G.radius a d)^N ≤ d^(degree+1) := by
    rw [radius a d hd.1]
    simpa only [Real.rpow_mul hd.1.le,Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_ge hd.1 unit order)
  have tail : (∑ a, (G.radius a d)^N) ≤ (Fintype.card I : ℝ)*d^(degree+1) := calc
    _ ≤ ∑ _a : I, d^(degree+1) := Finset.sum_le_sum (fun a _ ↦ term a)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  obtain ⟨integrable,smooth,estimate⟩ := paid d ⟨hd.1,hd.2.trans (min_le_left ..)⟩ reach z hz
  refine ⟨integrable,smooth,fun k hk ↦ (estimate k hk).trans ?_⟩
  calc
    _ ≤ fee*(d^(degree+1)+(Fintype.card I : ℝ)*d^(degree+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl tail) hfee
    _ = _ := by ring

/-- Value remainder for the same full, signed intensity history. -/
theorem exists_constructed_history_continuum_remainder
    (E : ∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (input j))
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let packet := fun (d : ℝ) ↦ fun z b l ↦ ∑ j : Fin (degree+1), d^j.val * (history j.val).2 z b l
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ N : ℕ, ∃ fee ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        ∀ z : «D».domain, z.1 ∈ centers →
        let src := fun a ↦ (G.mother pol a).atNativeCenter z.1
        (∀ a, Integrable (fun y ↦ (src a).physicalAmplitude (packet d) y d) (src a).nativeMeasure) ∧
        ‖(∑ a, (src a).transport (∫ y, (src a).physicalAmplitude (packet d) y d ∂(src a).nativeMeasure)) -
          («D».readGlobalMeanTensor T z.1 + ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A table T C l z.1)‖ ≤
          fee*(d^(degree+1)+∑ a, (G.radius a d)^N) := by
  intro packet
  obtain ⟨r,hr,cap,s,hs,buy⟩ := G.exists_constructed_history_continuum_jet_remainder pol T C degree E centers compact inside
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro N
  obtain ⟨fee,nonneg,paid⟩ := buy 0 N
  refine ⟨fee,nonneg,?_⟩
  intro d hd active z hz src
  obtain ⟨int,_,estimate⟩ := paid d hd active z hz
  exact ⟨int,by simpa only [norm_iteratedFDeriv_zero] using estimate 0 le_rfl⟩

/-- Purchase all native terms of the actual lower-triangular intensity
history. The finite set of physical labels is held fixed when z varies.
The resulting table includes the true outer integrability of each
source, and its total fee precedes the choice of observation radius. -/
theorem exists_diagonal_rows (E : ∀ (q : Fin (degree+1)) (a : I), G.Coefficients a (input q)) (N : ℕ) :
    (G.table pol).DiagonalIntegrable volume T C degree ∧
      ∃ fee ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 → ∃ rows : MaterialIntegralRows N v «D».domain volume
        ((G.table pol).diagonalIntegrand T C degree), rows.price = fee := by
  classical
  let f := fun p : Term ↦ G.nativeReading pol p.2.1 (input p.1) p.2.2.val (p.1.val-p.2.2.val)
  have buy (p : Term) : ∃ fee ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 →
      ∃ rows : MaterialIntegralRows N v «D».domain volume (f p), rows.price = fee :=
    G.exists_nativeReading_rows pol p.2.1 (input p.1) (E p.1 p.2.1) p.2.2.val (p.1.val-p.2.2.val) N
  choose fee pos paid using buy
  have same (z : X) (hz : z ∈ «D».domain) (y : X) :
      (G.table pol).diagonalIntegrand T C degree y z = ∑ p : Term, f p y z := by
    simp only [MaterialPrimaryTable.diagonalIntegrand,dif_pos hz,Fintype.sum_sigma,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    exact G.operatorIntegrand_eq pol ⟨z,hz⟩ (input q) q.val y
  refine ⟨?_,∑ p, fee p,Finset.sum_nonneg (fun _ _ ↦ pos _),?_⟩
  · intro z q b l j
    let a := (G.labels z).symm ⟨b,l⟩
    let p : Term := ⟨q,a,j⟩
    obtain ⟨r,_⟩ := paid p ⟨1,one_pos⟩ le_rfl
    have h := r.value_integrable z.property
    change Integrable (fun y ↦ ((G.table pol).source z b l).nativeTerm (input q) j.val (q.val-j.val) y) volume
    change Integrable (fun y ↦ ((G.mother pol a).atNativeCenter z.1).nativeTerm (input q) j.val (q.val-j.val) y) volume
    exact h
  · intro v hv
    choose rr cost using fun p ↦ paid p v hv
    refine ⟨MaterialIntegralRows.finiteSum rr «D».openDomain _ same,?_⟩
    rw [MaterialIntegralRows.finiteSum_price]
    exact Finset.sum_congr rfl fun p _ ↦ cost p

/-- For positive degree the material target term vanishes. Its actual
difference is smooth and carries the prepaid native jet bound. All
orders refer to the original intensity history and covectors. -/
theorem exists_positive_difference_price (E : ∀ (q : Fin ((degree+1)+1)) (a : I),
      G.Coefficients a ((history ((degree+1)-q.val)).2)) (N : ℕ) :
    ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C (degree+1)) «D».domain ∧
      ∃ fee ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 →
        WeightedJetBound N v «D».domain («D».materialMeanDifference A table T C (degree+1)) fee := by
  let f := (G.table pol).diagonalIntegrand T C (degree+1)
  have purchase := fun m ↦ G.exists_diagonal_rows pol T C (degree+1) E m
  have zero : «D».gradeTarget T (degree+1) = fun _ ↦ 0 := by
    funext x
    simp [NormalMeanChart.gradeTarget]
  have smooth : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C (degree+1)) «D».domain := by
    have reg : ContDiffOn ℝ ∞ (fun x ↦ ∫ y, f y x) «D».domain := by
      apply materialIntegral_smooth «D».openDomain
      intro m
      obtain ⟨_,_,all⟩ := (purchase m).2
      obtain ⟨rows,_⟩ := all ⟨1,one_pos⟩ le_rfl
      exact ⟨rows⟩
    apply reg.congr
    intro z hz
    rw [(G.table pol).difference_eq_nativeIntegral volume T C _ (G.table_native pol) (purchase N).1 z hz,zero,sub_zero]
  obtain ⟨fee,hfee,pay⟩ := (purchase N).2
  refine ⟨smooth,fee,hfee,?_⟩
  intro v hv
  obtain ⟨rows,price⟩ := pay v hv
  rw [← price]
  exact (G.table pol).difference_positive_budget volume T C degree N v (G.table_native pol) (purchase N).1 rows smooth

end SpatialGaussianFamily
end Diagonal

section ContinuumAndLattice
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Pos" => {s : ℝ // 0 < s}
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The continuum spatial-times-angular source on the two actual compact
bodies. The center factor is restricted native volume and the angular
density is the one used by the elected physical column at that center. -/
def continuumLaw (a : I) (K : Set X) : Measure (K × Kθ) :=
  ((compactMaterialHaar K volume).prod G.law₀).withDensity
    (fun p ↦ (G.weights a p.1.val p.2 : ℝ≥0∞))

theorem continuum_integral (a : I) (K : Set X) (ck : IsCompact K) (inside : K ⊆ «D».domain)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (weighted : Continuous (fun p : K × Kθ ↦ G.weights a p.1.val p.2))
    (f : K × Kθ → B) (cf : Continuous f) :
    (∫ p, f p ∂G.continuumLaw a K) = ∫ z, ∫ θ, f (z,θ) ∂(G.mother pol a).siteLaw z.val
      ∂compactMaterialHaar K volume := by
  let η := compactMaterialHaar K volume
  letI : IsFiniteMeasure η := (compactMaterialHaar_spec K volume ck).1
  letI := G.law₀_finite
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let g := fun p : K × Kθ ↦ (G.weights a p.1.val p.2) • f p
  have sg : Continuous g := weighted.smul cf
  have ig : Integrable g (η.prod G.law₀) := sg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  unfold continuumLaw
  rw [integral_withDensity_eq_integral_smul weighted.measurable]
  change (∫ p, g p ∂η.prod G.law₀) = _
  rw [integral_prod _ ig]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  have lawAt : (G.mother pol a).siteLaw z.val = G.law₀.withDensity (fun θ ↦ (G.weights a z.val θ : ℝ≥0∞)) :=
    G.mother_law pol a ⟨z.val,inside z.property⟩
  rw [lawAt,integral_withDensity_eq_integral_smul (G.weightsContinuous a z.val).measurable]

/-- At a real positive-width sample the material placed independently
by the B28 growing-profile constructor is the *same record* as the
selected continuum position. All later affine collar and determinant
readings can therefore use its original frequency and body. -/
theorem growingMaterial_eq_selected {a : I} {t : MeanIntensityField A} (E : G.Coefficients a t)
    {x : X} {d : Pos} (hd : (d:ℝ) ∈ Ioc 0 (G.plan a).cap) (hx : x ∈ (G.plan a).tube.centerWindow)
    (inBuffer : ((d:ℝ),x) ∈ E.buffer) (θ : Kθ) (p : Pos) (radius : (p:ℝ) = G.radius a d)
    (fit : primaryCutoffBody (fun y : X ↦ (G.menu a).cutoff ((p:ℝ) • y)) x d ⊆ (site.chart i).target)
    (win : (site.chart i).symm '' primaryCutoffBody (fun y : X ↦ (G.menu a).cutoff ((p:ℝ) • y)) x d ⊆ site.window i) :
    growingPrimary_material (E.raw (θ.val,((d:ℝ),x))) (G.menu a).cutoff (G.menu a).compactCutoff
      (G.menu a).regularCutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi site i x d p fit win =
      (G.plan a).selected d hd x hx θ := by
  rw [E.marks _ inBuffer θ]
  cases p with
  | mk p hp =>
    change p = G.radius a d at radius
    subst p
    rfl

section Lattice
variable {C Tag V₀ : Type*} [Fintype C] [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] {N : ℕ}
variable (owner : C → I) (tag : C → Tag) (origin : Tag → CriticalEmbedding.E n)
  (mesh : Tag → Pos) (index : C → Fin n → ℤ) (width : C → Pos)
local notation "atCenter" => (fun b : C ↦ nativeGridCenter (origin (tag b)) (mesh (tag b)) (index b))
local notation "label" => spatialPrimaryIndex C N
local notation "count" => Fintype.card (C × Fin N)
local notation "law" => (fun b : C ↦ (G.mother pol (owner b)).siteLaw (atCenter b))
local notation "family" => (fun b : C ↦ (G.plan (owner b)).family (width b) (atCenter b))
variable (fits : ∀ b, ((width b):ℝ) ∈ Ioc 0 (G.plan (owner b)).cap)
  (centers : ∀ b, nativeGridCenter (origin (tag b)) (mesh (tag b)) (index b) ∈
    (G.plan (owner b)).tube.centerWindow)
local notation "placed" => (fun b (θ : Kθ) ↦ (G.plan (owner b)).selected (width b) (fits b) (atCenter b) (centers b) θ)
variable {moment : C → Kθ → V₀} (R : ∀ b, PositiveMomentRule
  ((G.mother pol (owner b)).siteLaw (nativeGridCenter (origin (tag b)) (mesh (tag b)) (index b)))
  (moment b) N)
variable (intensity : C → Kθ → ℝ)
local notation "original" => (fun b : C ↦ (family b).reweight (intensity b))
local notation "spatial" => (fun δ (b : C) ↦ site.amplitude^((n:ℝ)*δ))

/-- Keep the original lattice index in the label even when selected
angular marks coincide. The angular law is that of the same continuum
source evaluated at the unchanged true lattice center. -/
theorem lattice_fields (b : C) :
    (family b).realPosition = (FixedGaussianMaterial.family (placed b)).realPosition ∧
      (family b).imagPosition = (FixedGaussianMaterial.family (placed b)).imagPosition := by
  exact ⟨congrArg (fun T ↦ T.realPosition) ((G.plan (owner b)).family_at (width b) (fits b) (atCenter b) (centers b)),
    congrArg (fun T ↦ T.imagPosition) ((G.plan (owner b)).family_at (width b) (fits b) (atCenter b) (centers b))⟩

theorem lattice_packet_and_mass (δ : ℝ) :
    spatialPrimaryLaw R (spatial δ) univ = ENNReal.ofReal (∑ c : C, spatial δ c) ∧
      (fixedLabelCells count).positions (spatialPrimaryLaw R (spatial δ)) id
        (spatialPrimaryRaw R original) = spatialPrimaryPositions R (spatial δ)
          (fun b : C ↦ (FixedGaussianMaterial.family (placed b)).reweight (intensity b)) := by
  have pos (c : C) : 0 ≤ spatial δ c := (Real.rpow_pos_of_pos site.positive _).le
  refine ⟨spatialPrimaryLaw_total R _ pos,?_⟩
  rw [spatialPrimary_indexed_positions R _ pos]
  have same : family = fun b : C ↦ FixedGaussianMaterial.family (placed b) :=
    funext fun b ↦ (G.plan (owner b)).family_at (width b) (fits b) (atCenter b) (centers b)
  rw [same]

private theorem compact_of_site_atlas (s : Site) : CompactSpace M := by
  let U := s.atlas
  have covers : (⋃ i, U.observationBody i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := U.part.exists_pos_of_mem (mem_univ x)
    have hx : x ∈ tsupport (U.part i) := subset_tsupport (U.part i) hi.ne'
    have one : U.cutoff i (U.chart i x) = 1 := U.plateau i x hx (mem_ball_self U.radius_pos)
    have support : U.chart i x ∈ Function.support (U.cutoff i) := by
      change U.cutoff i (U.chart i x) ≠ 0
      rw [one]
      exact one_ne_zero
    exact mem_iUnion.mpr ⟨i,U.chart i x,subset_tsupport (U.cutoff i) support,
      (U.chart i).left_inv (U.subordinate i hx)⟩
  exact ⟨covers ▸ isCompact_iUnion U.compact_observationBody⟩

/-- The original collared phase on the physical support of each selected
position gives exactly the same complex carrier at its squared width. -/
theorem lattice_collared_carrier (P₀ : MaterialPhaseCollar site.atlas site.window)
    (a : Fin count) (x : M) :
    letI : CompactSpace M := compact_of_site_atlas site
    let b := (label a).1
    let θ := (R b).node (label a).2
    let B₀ := placed b θ
    x ∈ tsupport ((family b).realPosition θ) ∪ tsupport ((family b).imagPosition θ) →
      Complex.exp (Complex.I*((B₀.extension.phase x/(width b:ℝ)^2:ℝ):ℂ)) =
        Complex.exp (Complex.I*((B₀.collaredPhase P₀ x/(width b:ℝ)^2:ℝ):ℂ)) := by
  letI : CompactSpace M := compact_of_site_atlas site
  intro b θ B₀ hx
  exact gaussianSourcePlan_original_carrier P₀ (G.plan (owner b)) (fits b) (centers b) θ x hx

end Lattice
end SpatialGaussianFamily
end ContinuumAndLattice

section SharedParameters
variable {n k : ℕ} {«ι» M I P Z : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Phase" => ℝ × X
local notation "Par" => P × Phase
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

private theorem spatialMark_comp {J : Type*} [Fintype J] {V₁ W : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ W]
    {raw : W → PolynomialMark J n (criticalDim n)} (s : PolynomialMarkSmooth raw)
    {f : V₁ → W} (sf : ContDiff ℝ ∞ f) : PolynomialMarkSmooth (fun z ↦ raw (f z)) :=
  ⟨s.width.comp sf,s.weight.comp sf,s.frequency.comp sf,s.damping.comp sf,s.chirp.comp sf,
    fun j ↦ (s.realCoeff j).comp sf,fun j ↦ (s.imagCoeff j).comp sf⟩

/-- Restrict the same growing menu to the original compact angles. A
material parameter may depend smoothly on the angle, the physical
width and the center. The width entered in a Taylor physical mark is
the actual argument d. -/
def centeredMenuOfGrowing {s : ℕ} (Kθ : Set P) (menu : GrowingPrimaryMenu (Fin s) Z n)
    (plateau : ∀ y : X, ‖y‖ < 1 → menu.cutoff y = 1) (param : Par → Z) (sp : ContDiff ℝ ∞ param) :
    CenteredGaussianMenu Kθ n where
  size := s
  coordinate := menu.coordinate
  grade := menu.grade
  multi := menu.powers
  cutoff := menu.cutoff
  regularCutoff := menu.smoothCutoff
  compactCutoff := menu.compactCutoff
  plateau := plateau
  data θ p := menu.mark (param (θ.val,p))
  smooth θ := spatialMark_comp menu.smoothMark (sp.comp (contDiff_const.prodMk contDiff_id))

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (a : I) (t : MeanIntensityField A)

/-- Use a finite-dimensional common physical parameter for the preselected
menu. The original basis weights, chirp, frequency, and damping are
composed with this single parameter, and positivity comes directly
from its old all-space damping floor. Only the scalar stage intensity,
Jacobian and angular density need their ordinary smooth extensions. -/
def coefficientsOfGrowing (menu : GrowingPrimaryMenu (Fin (G.menu a).size) Z n)
    (param : Par → Z) (sp : ContDiff ℝ ∞ param)
    (identity : ∀ z : Phase, z.2 ∈ «D».domain → ∀ θ : Kθ, (G.menu a).data θ z = menu.mark (param (θ.val,z)))
    (compactBody : Set X) (compact : IsCompact compactBody) (closedIn : «D».domain ⊆ compactBody)
    (reached : ∀ θ ∈ Kθ, ∀ x ∈ compactBody, param (θ,((0:ℝ),x)) ∈ menu.parameters)
    (placed : «D».domain ⊆ (G.plan a).tube.centerWindow)
    (intensity : X → ℝ) (regularI : ContDiff ℝ ∞ intensity)
    (signedInput : ∀ z : «D».domain, intensity z.1 = t z (G.labels z a).1 (G.labels z a).2)
    (smoothJ : ContDiff ℝ ∞ (G.jacobian a))
    (weight : P × X → ℝ) (smoothW : ContDiff ℝ ∞ weight)
    (originalWeight : ∀ θ : Kθ, ∀ x ∈ «D».domain, weight (θ.val,x) = (G.weights a x θ : ℝ)) :
    G.Coefficients a t := by
  let raw := fun p : Par ↦ {menu.mark (param p) with width := p.2.1}
  have reg := spatialMark_comp menu.smoothMark sp
  refine {
    buffer := univ ×ˢ «D».domain
    openBuffer := isOpen_univ.prod «D».openDomain
    centers := fun _ hx ↦ ⟨trivial,hx⟩
    inside := fun _ h ↦ h.2
    placed := fun _ h ↦ placed h.2
    raw := raw
    smooth := ⟨contDiff_fst.comp contDiff_snd,reg.weight,reg.frequency,reg.damping,reg.chirp,reg.realCoeff,reg.imagCoeff⟩
    marks := ?_
    density := fun p ↦ (intensity p.2.2 * G.jacobian a p.2.2) * weight (p.1,p.2.2)
    smoothDensity := ?_
    certified := ?_
    compactCenters := compactBody
    compact := compact
    contains := closedIn
    definite := ?_ }
  · intro z hz θ
    simp only [CenteredGaussianMenu.mark,raw,identity z hz.2 θ]
  · have c : ContDiff ℝ ∞ (fun p : Par ↦ p.2.2) := contDiff_snd.comp contDiff_snd
    exact ((regularI.comp c).mul (smoothJ.comp c)).mul (smoothW.comp (contDiff_fst.prodMk c))
  · intro z hz θ
    rw [signedInput ⟨z.2,hz.2⟩,originalWeight θ z.2 hz.2]
  · intro θ hθ x hx y hy
    apply (mul_pos menu.positive (sq_pos_of_pos (norm_pos_iff.mpr hy))).trans_le
    exact menu.coercive _ (reached θ hθ x hx) y

end SpatialGaussianFamily
end SharedParameters

section BufferedPositions
variable {n : ℕ} {«ι» M J : Type*} [Fintype «ι»] [Fintype J] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => E n
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Pos" => {s : ℝ // 0 < s}

private theorem gaussianMaterial_ext {site : Site} (A B : FixedGaussianMaterial site)
    (s : A.source = B.source) (c : A.center = B.center) (d : A.width = B.width)
    (f : A.frequency = B.frequency) (χ : A.cutoff = B.cutoff)
    (r : A.cosine = B.cosine) (i : A.sine = B.sine) : A = B := by
  cases A
  cases B
  congr <;> assumption

/-- The common material source uses physical width d, while a normalized
B28 polynomial may be parameterized by d/b. Moving the powers of b
to its actual coefficients gives the same complete selected record,
including the physical Gaussian positions and scalar phase. -/
theorem bufferedGrowingMaterial_same (m : PolynomialMark J n (criticalDim n)) (b : Pos)
    (χ : X → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (g : J → ℕ) (multi : J → Fin n → ℕ)
    (site : Site) (i : «ι») (x : X) (d ρ : Pos)
    (target : primaryCutoffBody (fun y ↦ χ ((ρ:ℝ) • y)) x d ⊆ (site.chart i).target)
    (window : (site.chart i).symm '' primaryCutoffBody (fun y ↦ χ ((ρ:ℝ) • y)) x d ⊆ site.window i) :
    let normalized := {m with width := m.width/(b:ℝ)}
    let physical := {m with
      realCoeff := fun j ↦ (b:ℝ)⁻¹^(g j) • m.realCoeff j
      imagCoeff := fun j ↦ (b:ℝ)⁻¹^(g j) • m.imagCoeff j}
    growingPrimary_material normalized χ hc hs coord g multi site i x d ρ target window =
      growingPrimary_material physical χ hc hs coord g multi site i x d ρ target window := by
  intro normalized physical
  apply gaussianMaterial_ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · funext y
    exact congrArg (fun v ↦ relativeFactor (fun z ↦ m.damping z z) y • v)
      (polynomialMark_buffer_reading m b coord g multi false y)
  · funext y
    exact congrArg (fun v ↦ relativeFactor (fun z ↦ m.damping z z) y • v)
      (polynomialMark_buffer_reading m b coord g multi true y)

end BufferedPositions
end CriticalEmbedding.Endpoint

#print axioms CriticalEmbedding.Endpoint.SpatialGaussianFamily.law₀_finite
