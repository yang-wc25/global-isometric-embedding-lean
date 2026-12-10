import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Endpoint.GaussianMaterialCoefficients

/-!
# The normal position of a material Taylor coefficient

All derivatives measured here are derivatives in the actual observing
coordinate. Within the integrand the native center derivative, angular
law, signed intensity, Jacobian, and tensor transport remain those of
the particular material source. A common native outer measure permits
differentiation under the finite sums without trivializing the angular
laws or the dependent menus. Integrable envelopes are charged at the
radius at which later velocities are actually read.
-/
noncomputable section
open Filter Set MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators Classical
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
@[reducible] private local instance mnpChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance mnpChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance mnpFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

section IntegratedRows
variable {X Y Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [MeasurableSpace Θ]
local notation "Pos" => {s : ℝ // 0 < s}

/-- Actual spatial jets of the integrand and integrable bounds in the
original measure. The open buffer is needed to differentiate. A radius
belongs to this table before any individual observation is picked. -/
structure MaterialIntegralRows (J : ℕ) (v : Pos) (O : Set X) (μ : Measure Θ) (f : Θ → X → Y) where
  openDomain : IsOpen O
  regular : ∀ᵐ θ ∂μ, ContDiffOn ℝ ∞ (f θ) O
  measurable : ∀ j ≤ J, ∀ x ∈ O, AEStronglyMeasurable (fun θ ↦ iteratedFDeriv ℝ j (f θ) x) μ
  envelope : ℕ → Θ → ℝ
  nonnegative : ∀ j ≤ J, ∀ᵐ θ ∂μ, 0 ≤ envelope j θ
  integrable : ∀ j ≤ J, Integrable (envelope j) μ
  bound : ∀ j ≤ J, ∀ᵐ θ ∂μ, ∀ x ∈ O, (v:ℝ)^j * ‖iteratedFDeriv ℝ j (f θ) x‖ ≤ envelope j θ

namespace MaterialIntegralRows
variable {J : ℕ} {v : Pos} {O : Set X} {μ : Measure Θ} {f : Θ → X → Y}
  (T : MaterialIntegralRows J v O μ f)

private theorem unweighted {j : ℕ} (hj : j ≤ J) :
    ∀ᵐ θ ∂μ, ∀ x ∈ O, ‖iteratedFDeriv ℝ j (f θ) x‖ ≤ ((v:ℝ)^j)⁻¹ * T.envelope j θ := by
  filter_upwards [T.bound j hj] with θ h
  intro x hx
  have p : 0 < (v:ℝ)^j := pow_pos v.property j
  calc
    _ = ((v:ℝ)^j)⁻¹ * ((v:ℝ)^j * ‖iteratedFDeriv ℝ j (f θ) x‖) := by rw [← mul_assoc,inv_mul_cancel₀ p.ne',
      one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h x hx) (inv_nonneg.mpr p.le)

include T in
theorem jet_integrable {j : ℕ} (hj : j ≤ J) {x : X} (hx : x ∈ O) :
    Integrable (fun θ ↦ iteratedFDeriv ℝ j (f θ) x) μ := by
  apply ((T.integrable j hj).const_mul (((v:ℝ)^j)⁻¹)).mono' (T.measurable j hj x hx)
  filter_upwards [T.unweighted hj] with θ h using h x hx

include T in
private theorem integral_fderiv {j : ℕ} (hj : j < J) {x : X} (hx : x ∈ O) :
    HasFDerivAt (fun y ↦ ∫ θ, iteratedFDeriv ℝ j (f θ) y ∂μ)
      (∫ θ, fderiv ℝ (iteratedFDeriv ℝ j (f θ)) x ∂μ) x := by
  let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ X) Y
  have next : j+1 ≤ J := hj
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := O)
    (bound := fun θ ↦ ((v:ℝ)^(j+1))⁻¹ * T.envelope (j+1) θ) (T.openDomain.mem_nhds hx)
  · filter_upwards [T.openDomain.mem_nhds hx] with y hy
    exact T.measurable j hj.le y hy
  · exact T.jet_integrable hj.le hx
  · exact c.continuous.comp_aestronglyMeasurable (T.measurable (j+1) next x hx)
  · filter_upwards [T.unweighted next] with θ all
    intro y hy
    rw [norm_fderiv_iteratedFDeriv]
    exact all y hy
  · exact (T.integrable _ next).const_mul _
  · filter_upwards [T.regular] with θ smooth
    intro y hy
    apply DifferentiableAt.hasFDerivAt
    apply (smooth.contDiffAt (T.openDomain.mem_nhds hy)).differentiableAt_iteratedFDeriv
    exact lt_of_lt_of_le (show (j : ℕ∞ω) < ↑(j+1) by exact_mod_cast Nat.lt_succ_self j) (by simp)

private theorem uncurry_integral {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) (a : Θ → A) :
    e (∫ θ, a θ ∂μ) = ∫ θ, e (a θ) ∂μ :=
  (e.toContinuousLinearEquiv.integral_comp_comm a).symm

include T in
theorem integral_jet {j : ℕ} (hj : j ≤ J) {x : X} (hx : x ∈ O) :
    iteratedFDeriv ℝ j (fun y ↦ ∫ θ, f θ y ∂μ) x = ∫ θ, iteratedFDeriv ℝ j (f θ) x ∂μ := by
  induction j generalizing x with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ X Y).symm
    exact (L.toContinuousLinearEquiv.integral_comp_comm (fun θ ↦ f θ x)).symm
  | succ j ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ X) Y).symm
    have same : iteratedFDeriv ℝ j (fun z ↦ ∫ θ, f θ z ∂μ) =ᶠ[𝓝 x]
        (fun z ↦ ∫ θ, iteratedFDeriv ℝ j (f θ) z ∂μ) := by
      filter_upwards [T.openDomain.mem_nhds hx] with z hz
      exact ih (by omega) hz
    have deriv := (T.integral_fderiv (j := j) (by omega) hx).congr_of_eventuallyEq same
    change L (fderiv ℝ (iteratedFDeriv ℝ j (fun z ↦ ∫ θ, f θ z ∂μ)) x) = _
    rw [deriv.fderiv]
    exact uncurry_integral (μ := μ) L (fun θ ↦ fderiv ℝ (iteratedFDeriv ℝ j (f θ)) x)

/-- One early, explicit number for all rows through J. A sum also works
when the native measure is infinite or supported on the empty set. -/
def price := ∑ j ∈ Finset.range (J+1), ∫ θ, T.envelope j θ ∂μ

theorem price_nonnegative : 0 ≤ T.price := by
  apply Finset.sum_nonneg
  intro j hj
  exact integral_nonneg_of_ae (T.nonnegative j (by have := Finset.mem_range.mp hj; omega))

theorem weighted : WeightedJetBound J v O (fun z ↦ ∫ θ, f θ z ∂μ) T.price := by
  refine ⟨T.price_nonnegative,?_⟩
  intro j hj x hx
  rw [T.integral_jet hj hx]
  have point : ∀ᵐ θ ∂μ, ‖iteratedFDeriv ℝ j (f θ) x‖ ≤ ((v:ℝ)^j)⁻¹ * T.envelope j θ :=
    (T.unweighted hj).mono fun _ h ↦ h x hx
  have h := norm_integral_le_of_norm_le ((T.integrable j hj).const_mul (((v:ℝ)^j)⁻¹)) point
  have scaled := mul_le_mul_of_nonneg_left h (pow_nonneg v.property.le j)
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero j v.property.ne'),one_mul] at scaled
  apply scaled.trans
  apply Finset.single_le_sum (f := fun i ↦ ∫ θ, T.envelope i θ ∂μ)
  · intro i hi
    exact integral_nonneg_of_ae (T.nonnegative i (by have := Finset.mem_range.mp hi; omega))
  · exact Finset.mem_range.mpr (by omega)

end MaterialIntegralRows
end IntegratedRows

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
section Position
variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "V" => E k
local notation "IM" => 𝓘(ℝ,X)
local notation "Cov" => StrongDual ℝ S
local notation "Pos" => {s : ℝ // 0 < s}
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} {«D» : NormalMeanChart S k F e σ}
local notation "Fc" => (F ∘ (e.symm : X → M))

/-- The original row is onto on the full symmetric-square stress fiber.
Consequently its adjoint synthesized on all ordered tangent slot pairs
is injective, even in rank zero. No quantitative inverse price is
deduced from this pointwise statement. -/
theorem NormalMeanChart.entry_injective («D» : NormalMeanChart S k F e σ) {z : X} (hz : z ∈ «D».domain) :
    Function.Injective (normalRowEntryMap σ Fc (fun j y ↦ «D».frame y (EuclideanSpace.single j 1)) z) := by
  let col := fun (j : Fin k) (y : X) ↦ «D».frame y (EuclideanSpace.single j 1)
  intro a b slots
  have forms : normalRowSynthesis σ Fc col z a = normalRowSynthesis σ Fc col z b :=
    bilinearEntries_injective n slots
  let l := fun u : V ↦ (InnerProductSpace.toDual ℝ V u).comp («D».row z)
  have raw : l a = l b := by
    apply «D».nativeSlotMap_injective
    funext j
    let v := nativeSlotBasis n j.1
    let w := nativeSlotBasis n j.2
    change inner ℝ a («D».row z («D».stress.symm (symmetricSquareProduct X v w))) =
      inner ℝ b («D».row z («D».stress.symm (symmetricSquareProduct X v w)))
    rw [← RealizedNormalMean.synthesis_pair «D» z hz a v w,← RealizedNormalMean.synthesis_pair «D» z hz b v w]
    exact congrArg (fun t : X →L[ℝ] X →L[ℝ] ℝ ↦ t v w) forms
  apply (InnerProductSpace.toDual ℝ V).injective
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨q,rfl⟩ := «D».onto z hz u
  exact congrArg (fun c : Cov ↦ c q) raw

variable {Ω : Type*} [MeasurableSpace Ω] {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}

theorem NormalMeanChart.material_position_eq («D» : NormalMeanChart S k F e σ)
    (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω) (table : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (a : ℕ) (cut : X → ℝ)
    (smooth : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C a) «D».domain)
    (hc : ContDiffOn ℝ ∞ cut «D».domain) (outside : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0)
    {z : X} (hz : z ∈ «D».domain) :
    let N := «D».withPrimaryDifference («D».materialMeanDifference A table T C a) cut smooth hc outside
    N.position z = inImageNormalDisplacement σ Fc (fun j y ↦ «D».frame y (EuclideanSpace.single j 1))
      (RealizedNormalMean.signedForm N) z := by
  intro N
  apply RealizedNormalMean.position_eq_inImage N z hz _ (N.entry_injective hz)
  intro q hq
  change -(cut z * «D».materialMeanDifference A table T C a z q) = 0
  rw [«D».materialMeanDifference_kills_kernel A table T C a z hz q hq,mul_zero,neg_zero]

namespace MaterialPrimarySource

variable (L : MaterialPrimarySource A)

/-- One physical summand of a coefficient before its *outer* spatial
integral. Its inner law stays at the true native center. Both the
negative offset and the kernel-width factorial are retained. -/
def nativeTerm (t : MeanIntensityField A) (j r : ℕ) (y : X) : Cov :=
  L.transport (((r.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ r
    (L.toTaylor.centerAmplitude t j y) L.center (fun _ ↦ -y))

theorem moment_eq_integral (t : MeanIntensityField A) (j r : ℕ) :
    L.toTaylor.moment t j r = ∫ y, L.nativeTerm t j r y ∂L.nativeMeasure := by
  unfold nativeTerm PrimaryTaylorSource.moment
  rw [L.transport.integral_comp_comm,integral_smul] <;> rfl

end MaterialPrimarySource

namespace MaterialPrimaryTable
variable (table : MaterialPrimaryTable A)

/-- Every menu and every summand can depend on the actual
observation. Their sums are formed at that observation, before one
differentiates the resulting physical integrand. -/
def operatorIntegrand (t : MeanIntensityField A) (a : ℕ) (z : «D».domain) (y : X) : Cov :=
  ∑ i, ∑ l, ∑ j : Fin (a+1), (table.source z i l).nativeTerm t j.val (a-j.val) y

def NativeTermsIntegrable (μ : Measure X) (t : MeanIntensityField A) (a : ℕ) (z : «D».domain) : Prop :=
  ∀ i l (j : Fin (a+1)), Integrable ((table.source z i l).nativeTerm t j.val (a-j.val)) μ

private theorem integrable_rows {I : Type*} [Fintype I] {μ : Measure X} (f : I → X → Cov)
    (paid : ∀ i, Integrable (f i) μ) : Integrable (fun y ↦ ∑ i, f i y) μ := by
  exact integrable_finsetSum (μ := μ) (f := f) Finset.univ (fun i _ ↦ paid i)

theorem operatorIntegrable {μ : Measure X} {t : MeanIntensityField A} {a : ℕ} {z : «D».domain}
    (h : table.NativeTermsIntegrable μ t a z) : Integrable (table.operatorIntegrand t a z) μ := by
  unfold operatorIntegrand
  apply integrable_rows
  intro i
  apply integrable_rows
  intro l
  exact integrable_rows (fun j : Fin (a+1) ↦ (table.source z i l).nativeTerm t j.val (a-j.val)) (h i l)

/-- Only the outer measure is common. The very same conditional law
and tensor transport of each original patch remain in every native
summand. -/
theorem operator_eq_integral {μ : Measure X} (t : MeanIntensityField A) (a : ℕ) (z : «D».domain)
    (native : ∀ i l, (table.source z i l).nativeMeasure = μ)
    (h : table.NativeTermsIntegrable μ t a z) :
    table.operator a t z = ∫ y, table.operatorIntegrand t a z y ∂μ := by
  have light (i) (l) : Integrable (fun y ↦ ∑ j : Fin (a+1),
      (table.source z i l).nativeTerm t j.val (a-j.val) y) μ :=
    integrable_rows (fun j : Fin (a+1) ↦ (table.source z i l).nativeTerm t j.val (a-j.val)) (h i l)
  have patch (i) : Integrable (fun y ↦ ∑ l, ∑ j : Fin (a+1),
      (table.source z i l).nativeTerm t j.val (a-j.val) y) μ := by
    apply integrable_rows
    exact light i
  unfold operatorIntegrand operator
  rw [integral_finsetSum _ (fun i _ ↦ patch i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun l _ ↦ light i l)]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_finsetSum _ (fun j _ ↦ h i l j)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [native i l] using (table.source z i l).moment_eq_integral t j.val (a-j.val)

/-- The full signed intensity history in the observation fiber.
There is one term for each possible grade of the kernel at the
already chosen intensity stage of complementary degree. -/
def diagonalIntegrand (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (a : ℕ) (y z : X) : Cov :=
  if hz : z ∈ «D».domain then
    let stages := constructedMeanGrade A (fun x ↦ «D».readGlobalMeanTensor T x.1) C table.operator
    ∑ q : Fin (a+1), table.operatorIntegrand (stages (a-q.val)).2 q.val ⟨z,hz⟩ y
  else 0

def DiagonalIntegrable (μ : Measure X) (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (a : ℕ) : Prop :=
  let stages := constructedMeanGrade A (fun x ↦ «D».readGlobalMeanTensor T x.1) C table.operator
  ∀ z (q : Fin (a+1)), table.NativeTermsIntegrable μ (stages (a-q.val)).2 q.val z

/-- Integration of the diagonal uses the actual finite material table,
including all lower recursive intensity fields. -/
theorem diagonal_integral (μ : Measure X) (T : SymmetricTensorSection (I := IM) (M := M))
    (C : ℝ) (a : ℕ) (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C a) (z : X) (hz : z ∈ «D».domain) :
    let stages := constructedMeanGrade A (fun x ↦ «D».readGlobalMeanTensor T x.1) C table.operator
    (∫ y, table.diagonalIntegrand T C a y z ∂μ) =
      ∑ q : Fin (a+1), table.operator q.val (stages (a-q.val)).2 ⟨z,hz⟩ := by
  intro stages
  simp only [diagonalIntegrand,dif_pos hz]
  rw [integral_finsetSum _ (fun q _ ↦ table.operatorIntegrable (h ⟨z,hz⟩ q))]
  apply Finset.sum_congr rfl
  intro q _
  exact (table.operator_eq_integral _ _ _ (native ⟨z,hz⟩) (h ⟨z,hz⟩ q)).symm

end MaterialPrimaryTable

/-- The original tensor is subtracted only in degree zero. It is not
silently placed inside a spatial integral of possibly infinite mass. -/
def NormalMeanChart.gradeTarget («D» : NormalMeanChart S k F e σ)
    (T : SymmetricTensorSection (I := IM) (M := M)) (a : ℕ) (z : X) : Cov :=
  if a=0 then «D».readGlobalMeanTensor T z else 0

namespace MaterialPrimaryTable
variable (table : MaterialPrimaryTable A)

theorem difference_eq_nativeIntegral (μ : Measure X) (T : SymmetricTensorSection (I := IM) (M := M))
    (C : ℝ) (a : ℕ) (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C a) (z : X) (hz : z ∈ «D».domain) :
    «D».materialMeanDifference A table T C a z = (∫ y, table.diagonalIntegrand T C a y z ∂μ) - «D».gradeTarget T a z := by
  let x : «D».domain := ⟨z,hz⟩
  let stages := constructedMeanGrade A (fun w ↦ «D».readGlobalMeanTensor T w.1) C table.operator
  rw [table.diagonal_integral μ T C a native h z hz]
  have cancellations := «D».materialMeanDifference_coefficients A table T C x
  cases a with
  | zero =>
    change _ = (∑ q : Fin 1, table.operator q.val (stages (0-q.val)).2 x) - «D».gradeTarget T 0 z
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero,Nat.sub_zero,NormalMeanChart.gradeTarget,if_true]
    have eq := cancellations.1
    change table.operator 0 (stages 0).2 x - «D».materialMeanDifference A table T C 0 z = «D».readGlobalMeanTensor T z at eq
    exact eq_sub_of_add_eq (by rw [← eq]; abel)
  | succ b =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,NormalMeanChart.gradeTarget,Nat.succ_ne_zero,if_false,sub_zero]
    have eq := cancellations.2 b
    exact (sub_eq_zero.mp eq).symm

/-- Derive every observation derivative of the uncut material
difference at exactly the supplied positive radius. For the source
integral, only raw observation derivatives with L¹ envelopes enter
the price. There is no price hypothesis on the integral itself. -/
theorem difference_native_budget (μ : Measure X) (T : SymmetricTensorSection (I := IM) (M := M))
    (C : ℝ) (a N : ℕ) (v : Pos) (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C a)
    (rows : MaterialIntegralRows N v «D».domain μ (table.diagonalIntegrand T C a))
    (smooth : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C a) «D».domain)
    (target : ContDiffOn ℝ N («D».gradeTarget T a) «D».domain) {targetFee : ℝ}
    (price : WeightedJetBound N v «D».domain («D».gradeTarget T a) targetFee) :
    WeightedJetBound N v «D».domain («D».materialMeanDifference A table T C a) (rows.price+targetFee) := by
  let w := «D».materialMeanDifference A table T C a
  let mean := fun z ↦ ∫ y, table.diagonalIntegrand T C a y z ∂μ
  let goal := «D».gradeTarget T a
  have equal (x : X) (hx : x ∈ «D».domain) : w =ᶠ[𝓝 x] (mean - goal) := by
    filter_upwards [«D».openDomain.mem_nhds hx] with z hz
    exact table.difference_eq_nativeIntegral μ T C a native h z hz
  have add (x : X) (hx : x ∈ «D».domain) : mean =ᶠ[𝓝 x] (fun z ↦ w z+goal z) := by
    filter_upwards [equal x hx] with z hz
    change w z = mean z - goal z at hz
    rw [hz,sub_add_cancel]
  refine ⟨add_nonneg rows.price_nonnegative price.1,?_⟩
  intro j hj z hz
  have og := «D».openDomain.mem_nhds hz
  have hj' : (j:ℕ∞ω) ≤ N := by exact_mod_cast hj
  have reg : ContDiffAt ℝ j mean z :=
    ((((smooth.of_le (by simp)).add target).contDiffAt og).of_le hj').congr_of_eventuallyEq (add z hz)
  have tg : ContDiffAt ℝ j goal z := (target.contDiffAt og).of_le hj'
  rw [((equal z hz).iteratedFDeriv ℝ j).eq_of_nhds,iteratedFDeriv_sub_apply reg tg]
  have est := mul_le_mul_of_nonneg_left (norm_sub_le (iteratedFDeriv ℝ j mean z) (iteratedFDeriv ℝ j goal z))
    (pow_nonneg v.property.le j)
  exact est.trans (by rw [mul_add]; exact add_le_add (rows.weighted.2 j hj z hz) (price.2 j hj z hz))

/-- Higher-degree targets vanish identically, so no derivative price
for the original comparison tensor is charged in those degrees. -/
theorem difference_positive_budget (μ : Measure X) (T : SymmetricTensorSection (I := IM) (M := M))
    (C : ℝ) (a N : ℕ) (v : Pos) (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C (a+1))
    (rows : MaterialIntegralRows N v «D».domain μ (table.diagonalIntegrand T C (a+1)))
    (smooth : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C (a+1)) «D».domain) :
    WeightedJetBound N v «D».domain («D».materialMeanDifference A table T C (a+1)) rows.price := by
  have zero : «D».gradeTarget T (a+1) = fun _ ↦ 0 := by funext z; simp [NormalMeanChart.gradeTarget]
  have reg : ContDiffOn ℝ N («D».gradeTarget T (a+1)) «D».domain := by rw [zero]; exact contDiffOn_const
  have fee : WeightedJetBound N v «D».domain («D».gradeTarget T (a+1)) 0 := by
    rw [zero]
    refine ⟨le_rfl,?_⟩
    intro j hj x hx
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  simpa only [add_zero] using table.difference_native_budget μ T C (a+1) N v native h rows smooth reg fee

end MaterialPrimaryTable

/-- The original finite material table discharges the forcing row of
the in-image source prices. Row conditioning and the strength-bearing
frame retain their separate actual costs. For J=grade+2, every raw
integral and mask is required through grade+3. -/
def materialNormalSourcePrices (table : MaterialPrimaryTable A) (μ : Measure X)
    (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (a J : ℕ) (v : Pos) (cut : X → ℝ)
    (hw : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C a) «D».domain)
    (hc : ContDiffOn ℝ ∞ cut «D».domain) (outside : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0)
    (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C a)
    (data : MaterialIntegralRows (J+1) v «D».domain μ (table.diagonalIntegrand T C a))
    (targetReg : ContDiffOn ℝ (J+1) («D».gradeTarget T a) «D».domain)
    (targetFee cutFee upper lower frameFee : ℝ) (rowFee : Fin k → ℝ)
    (target : WeightedJetBound (J+1) v «D».domain («D».gradeTarget T a) targetFee)
    (mask : WeightedJetBound (J+1) v «D».domain cut cutFee)
    (positive : 0 < lower)
    (shape : ∀ i : Fin k, ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc
      (fun x ↦ «D».frame x (EuclideanSpace.single i 1))) «D».domain)
    (guard : ∀ z ∈ «D».domain, normalRowEntryMap σ Fc
      (fun i x ↦ «D».frame x (EuclideanSpace.single i 1)) z ∈ FirstJetClass.firstJets upper lower)
    (geometry : ∀ i : Fin k, WeightedJetBound (J+1) v «D».domain (normalizedNormalShapeRow σ Fc
      (fun x ↦ «D».frame x (EuclideanSpace.single i 1))) (rowFee i))
    (columns : JetBudget (J+1) v «D».domain «D».domain «D».frame frameFee) :
    RealizedNormalMean.SourcePrices
      («D».withPrimaryDifference («D».materialMeanDifference A table T C a) cut hw hc outside) J v :=
  normalMeanSourcePrices_of_primaryDifference «D» _ cut hw hc outside upper lower cutFee
    (data.price+targetFee) frameFee rowFee positive shape guard geometry mask
    (table.difference_native_budget μ T C a (J+1) v native h data hw targetReg target) columns

end Position

section GaussianRows

variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Exact pullback of an observation derivative with the native
integration offset held fixed. The two inclusions have operator norm
at most one also on the zero-dimensional Euclidean space. -/
private theorem observed_gaussian_slice (f : X × X → B) (smooth : ContDiff ℝ ∞ f)
    (z y : X) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x ↦ f (x,y)) z =
      (iteratedFDeriv ℝ j f (z,y)).compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inl ℝ X X) := by
  let T := ContinuousLinearMap.inl ℝ X X
  let base : X × X := (0,y)
  let g := fun w : X × X ↦ f (base+w)
  have h (x : X) : base+T x = (x,y) := by simp [base,T]
  have same : (fun x ↦ f (x,y)) = g ∘ T := funext fun x ↦ congrArg f (h x).symm
  have sg : ContDiff ℝ ∞ g := smooth.comp (contDiff_const.add contDiff_id)
  rw [same,T.iteratedFDeriv_comp_right sg z (by simp)]
  change (iteratedFDeriv ℝ j (fun w ↦ f (base+w)) (T z)).compContinuousLinearMap _ = _
  rw [iteratedFDeriv_comp_add_left,h]

private theorem observed_gaussian_slice_le (f : X × X → B) (smooth : ContDiff ℝ ∞ f)
    (z y : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun x ↦ f (x,y)) z‖ ≤ ‖iteratedFDeriv ℝ j f (z,y)‖ := by
  rw [observed_gaussian_slice f smooth]
  apply ((iteratedFDeriv ℝ j f (z,y)).norm_compContinuousLinearMap_le _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    pow_le_one₀ (n := j) (norm_nonneg (ContinuousLinearMap.inl ℝ X X)) (ContinuousLinearMap.norm_inl_le_one ℝ X X)

/-- A genuinely finite sum of Gaussian times temperate coefficients.
The vector directions may be arbitrary fixed covectors; the scalar
coefficients may already include all derivatives of transported
densities, center shifts, and chirps. -/
def finiteGaussianNormalIntegrand {«ι» : Type*} [Fintype «ι»] (dir : «ι» → ℝ →L[ℝ] B)
    (A Q : «ι» → X × X → ℝ) (z : X × X) : B :=
  ∑ i, dir i (A i z * Real.exp (-(Q i z)))

/-- Prepay the original Lebesgue integral over the unbounded native
offset. The fee precedes any particular radius v≤1 or observing
point. No angular quadrature or compact offset cutoff is used. -/
theorem exists_finiteGaussian_normal_rows {«ι» : Type*} [Fintype «ι»] (dir : «ι» → ℝ →L[ℝ] B)
    (A Q : «ι» → X × X → ℝ) (amp : ∀ i, Function.HasTemperateGrowth (A i))
    (quad : ∀ i, Function.HasTemperateGrowth (Q i)) {«λ₀» : ℝ} («hλ» : 0 < «λ₀»)
    (K : Set X) (hK : IsCompact K) (floor : ∀ i, ∀ z ∈ K, ∀ y, «λ₀»*‖y‖^2 ≤ Q i (z,y))
    (J : ℕ) :
    ∃ fee ≥ 0, ∀ (v : Pos), (v:ℝ) ≤ 1 → ∀ (O : Set X), IsOpen O → O ⊆ K →
      ∀ f : X → X → B,
        (∀ x ∈ O, ∀ y, f y x = finiteGaussianNormalIntegrand dir A Q (x,y)) →
        ∃ rows : MaterialIntegralRows J v O volume f, rows.price = fee := by
  classical
  let φ := fun i (s : X × X) ↦ A i s * Real.exp (-(Q i s))
  let H := finiteGaussianNormalIntegrand dir A Q
  have reg (i : «ι») : ContDiff ℝ ∞ (φ i) := (amp i).1.mul (quad i).1.neg.exp
  have sH : ContDiff ℝ ∞ H := ContDiff.sum fun i _ ↦ (dir i).contDiff.comp (reg i)
  choose c positive paid using fun i ↦
    GaussianPrimary.gaussian_mixed_moment (A i) (Q i) (amp i) (quad i) K hK «hλ» (floor i) J 0
  let coeff := ∑ i, ‖dir i‖*c i
  have nonneg : 0 ≤ coeff := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (positive i).le)
  let density := fun y : X ↦ coeff*Real.exp (-(«λ₀»/2)*‖y‖^2)
  have integrable : Integrable density := (GaussianPrimary.integrable_floor_gaussian n (half_pos «hλ»)).const_mul coeff
  have point {z : X} (hz : z ∈ K) (y : X) {j : ℕ} (hj : j ≤ J) :
      ‖iteratedFDeriv ℝ j H (z,y)‖ ≤ density y := by
    have expand : iteratedFDeriv ℝ j H (z,y) = ∑ i, (dir i).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (φ i) (z,y)) := by
      change iteratedFDeriv ℝ j (fun t ↦ ∑ i, ((dir i) ∘ φ i) t) (z,y) = _
      rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ ((dir i).contDiff.comp (reg i)).contDiffAt.of_le (by simp))]
      apply Finset.sum_congr rfl
      intro i _
      exact (dir i).iteratedFDeriv_comp_left (reg i).contDiffAt (by simp)
    rw [expand]
    apply (norm_sum_le _ _).trans
    change _ ≤ (∑ i, ‖dir i‖*c i)*_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have bound : ‖iteratedFDeriv ℝ j (φ i) (z,y)‖ ≤ c i*Real.exp (-(«λ₀»/2)*‖y‖^2) := by
      simpa only [pow_zero,one_mul] using paid i z hz y j hj
    exact ((dir i).norm_compContinuousMultilinearMap_le _).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bound (norm_nonneg (dir i)))
  let fee := ∑ j ∈ Finset.range (J+1), ∫ y : X, density y
  have dpos (y : X) : 0 ≤ density y := mul_nonneg nonneg (Real.exp_pos _).le
  refine ⟨fee,Finset.sum_nonneg (fun _ _ ↦ integral_nonneg dpos),?_⟩
  intro v small O op inside f actual
  have equal (y x : X) (hx : x ∈ O) : f y =ᶠ[𝓝 x] fun z ↦ H (z,y) := by
    filter_upwards [op.mem_nhds hx] with z hz
    exact actual z hz y
  have jet (j : ℕ) (x : X) (hx : x ∈ O) (y : X) :
      iteratedFDeriv ℝ j (f y) x = iteratedFDeriv ℝ j (fun z ↦ H (z,y)) x :=
    ((equal y x hx).iteratedFDeriv ℝ j).eq_of_nhds
  let T : MaterialIntegralRows J v O volume f := {
    openDomain := op
    regular := ae_of_all _ (fun y ↦ ((sH.comp (contDiff_id.prodMk contDiff_const)).contDiffOn).congr
      (fun x hx ↦ actual x hx y))
    measurable := by
      intro j hj x hx
      let C : ((X × X) [×j]→L[ℝ] B) →L[ℝ] (X [×j]→L[ℝ] B) :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j ↦ ContinuousLinearMap.inl ℝ X X)
      have read : (fun y ↦ iteratedFDeriv ℝ j (f y) x) =
          fun y ↦ C (iteratedFDeriv ℝ j H (x,y)) :=
        funext (fun y ↦ (jet j x hx y).trans (observed_gaussian_slice H sH x y j))
      rw [read]
      exact (C.continuous.comp ((sH.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    envelope := fun _ ↦ density
    nonnegative := fun _ _ ↦ ae_of_all _ dpos
    integrable := fun _ _ ↦ integrable
    bound := by
      intro j hj
      apply ae_of_all
      intro y x hx
      rw [jet j x hx y]
      apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le small)).trans
      exact (observed_gaussian_slice_le H sH x y j).trans (point (inside hx) y hj) }
  exact ⟨T,rfl⟩

end GaussianRows
end CriticalEmbedding.Endpoint
end
