import CriticalEmbedding.Endpoint.MeanModeAssembly
import GlobalEmbedding.Paper.MatrixExponentialMomentSmoothInverse
import GlobalEmbedding.Paper.SymmetricBilinearDescendEvaluation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Compatibility of the continuous primary mean with the actual shape kernel

The projection is taken in the material stress metric. Each menu first
projects its angularly averaged physical columns to the true row kernel,
then chooses coordinates on that kernel. The positive intensities and
the right inverse are computed from these same named columns. Full
signed means and all higher forcing coefficients live in the observation
fiber before a menu reads them.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]


variable {F : M → EuclideanSpace ℝ (Fin (criticalDim n))}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {σ : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Read the input global symmetric tensor in the material stress
coordinates. Both directions are pulled forward by this actual chart,
and symmetry permits descent to the same symmetric-square quotient
used by the shape row. -/
def NormalMeanChart.readGlobalMeanTensor (D : NormalMeanChart (n := n) S k F e σ)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (z : (E n)) : (StrongDual ℝ S) :=
  let β := (T.val (e.symm z)).compl₁₂ (inverseChartTangent e z).toLinearMap (inverseChartTangent e z).toLinearMap
  let hβ : ∀ u v, β u v = β v u := fun u v ↦
    (T.property (e.symm z)).eq (inverseChartTangent e z u) (inverseChartTangent e z v)
  ((symmetricBilinearDescend β hβ).comp D.stress.toLinearMap).toContinuousLinearMap

theorem NormalMeanChart.readGlobalMeanTensor_slot (D : NormalMeanChart (n := n) S k F e σ)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (z u v : (E n)) :
    D.readGlobalMeanTensor T z (D.stress.symm (symmetricSquareProduct (E n) u v)) =
      quarticPacketComponent e u v T.val z := by
  let β := (T.val (e.symm z)).compl₁₂ (inverseChartTangent e z).toLinearMap
    (inverseChartTangent e z).toLinearMap
  have hβ (p q : E n) : β p q = β q p :=
    (T.property (e.symm z)).eq (inverseChartTangent e z p) (inverseChartTangent e z q)
  change symmetricBilinearDescend β hβ (D.stress (D.stress.symm (symmetricSquareProduct (E n) u v))) = _
  rw [D.stress.apply_symm_apply, symmetricBilinearDescend_product] <;> rfl

/-- Test a full physical covector against the actual shape kernel, after
raising its index with the chosen stress metric. The codomain is the
kernel itself, before choosing any coordinates on it. -/
def NormalMeanChart.projectMean (D : NormalMeanChart (n := n) S k F e σ) (z : (E n)) (hz : z ∈ D.domain) :
    (StrongDual ℝ S) →ₗ[ℝ] (D.row z).ker :=
  ((metricKernelProjection (D.metric z) (D.row z)).toLinearMap.comp
    (D.metric z).symm.toContinuousLinearMap.toLinearMap).codRestrict (D.row z).ker
    (fun H ↦ metricKernelProjection_mem (D.metric z) (D.positive z hz) (D.row z)
      (D.onto z hz) ((D.metric z).symm H))

/-- Projecting a difference to zero is exactly the missing covector
annihilation needed by the row solver. This direction only uses
orthogonality in the chosen stress metric. -/
theorem NormalMeanChart.annihilates_of_projectMean_zero (D : NormalMeanChart (n := n) S k F e σ)
    (z : (E n)) (hz : z ∈ D.domain) (H : (StrongDual ℝ S)) (zero : D.projectMean z hz H = 0)
    (q : S) (hq : q ∈ (D.row z).ker) : H q = 0 := by
  have p := congrArg (fun t : (D.row z).ker ↦ (t : S)) zero
  change metricKernelProjection (D.metric z) (D.row z) ((D.metric z).symm H) = 0 at p
  have h := metricKernelProjection_orthogonal (D.metric z) (D.row z) ((D.metric z).symm H) q hq
  simpa only [p, sub_zero, ContinuousLinearEquiv.apply_symm_apply] using h

/-- Physical mark of a leading primary. Its polarization and direction
can both vary with angle. The scalar mass is the Gaussian mass in its
own source coordinates; the angular law is attached to each menu label. -/
structure MeanAngularMark (n : ℕ) where
  direction : StrongDual ℝ (E n)
  polarization : StrongDual ℝ (E n)
  mass : ℝ

/-- The physical leading amplitude is the original normal frame applied
to the metric-row coefficient of the same symmetric mixed covector. -/
def NormalMeanChart.primaryVector (D : NormalMeanChart (n := n) S k F e σ) (z : (E n))
    (m : MeanAngularMark n) : (E (criticalDim n)) :=
  D.frame z ((InnerProductSpace.toDual ℝ (E k)).symm
    (metricRowCoefficient (D.metric z) (D.row z) (mixedStressCovector D.stress m.direction m.polarization)))

def NormalMeanChart.primaryIntegrand (D : NormalMeanChart (n := n) S k F e σ) (z : (E n)) (m : MeanAngularMark n) : (StrongDual ℝ S) :=
  (m.mass * (1/2 : ℝ) * ‖D.primaryVector z m‖^2) • mixedStressCovector D.stress m.direction m.direction

/-- The leading rank-one tensor is evaluated in two independent chart
directions. In particular its scalar factor is the squared norm after
the actual frame, including the strength of that frame. -/
theorem NormalMeanChart.primaryIntegrand_slot (D : NormalMeanChart (n := n) S k F e σ) (z : (E n))
    (m : MeanAngularMark n) (u v : (E n)) :
    D.primaryIntegrand z m (D.stress.symm (symmetricSquareProduct (E n) u v)) =
      m.mass * (1/2 : ℝ) * ‖D.primaryVector z m‖^2 * (m.direction u * m.direction v) := by
  have mixed : mixedStressCovector D.stress m.direction m.direction
      (D.stress.symm (symmetricSquareProduct (E n) u v)) = m.direction u * m.direction v := by
    rw [mixedStressCovector_apply, D.stress.apply_symm_apply, contractionKernelCovectorEval_apply,
      contractionKernelQuotientMap_product]
    change m.direction ((1/2 : ℝ) • (m.direction u • v + m.direction v • u)) = _
    simp only [map_smul, map_add, smul_eq_mul]
    ring
  change _ * mixedStressCovector D.stress m.direction m.direction _ = _
  rw [mixed]

def NormalMeanChart.primaryColumn (D : NormalMeanChart (n := n) S k F e σ) (z : (E n))
    (law : Measure Ω) (mark : Ω → MeanAngularMark n) : (StrongDual ℝ S) :=
  ∫ θ, D.primaryIntegrand z (mark θ) ∂law

theorem NormalMeanChart.primaryColumn_slot (D : NormalMeanChart (n := n) S k F e σ) (z : (E n))
    (law : Measure Ω) (mark : Ω → MeanAngularMark n)
    (hi : Integrable (fun θ ↦ D.primaryIntegrand z (mark θ)) law) (u v : (E n)) :
    D.primaryColumn z law mark (D.stress.symm (symmetricSquareProduct (E n) u v)) =
      ∫ θ, (mark θ).mass * (1/2 : ℝ) * ‖D.primaryVector z (mark θ)‖^2 *
        ((mark θ).direction u * (mark θ).direction v) ∂law := by
  rw [NormalMeanChart.primaryColumn, ContinuousLinearMap.integral_apply hi]
  simp only [D.primaryIntegrand_slot]

/-- A finite selected menu at an observation. Its coordinates refer to
the true kernel of this chart's actual shape row. Integrability is
required for each actual leading tensor of the selected angular law. -/
structure PhysicalMeanMenu (D : NormalMeanChart (n := n) S k F e σ) (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ D.domain)
    (Ω : Type*) [MeasurableSpace Ω] where
  count : ℕ
  count_pos : 0 < count
  dim : ℕ
  coordinates : (D.row z).ker ≃L[ℝ] E dim
  law : Fin count → Measure Ω
  mark : Fin count → Ω → MeanAngularMark n
  integrable : ∀ j, Integrable (fun θ ↦ D.primaryIntegrand z (mark j θ)) (law j)

namespace PhysicalMeanMenu

variable {D : NormalMeanChart (n := n) S k F e σ} {z : EuclideanSpace ℝ (Fin n)} {hz : z ∈ D.domain}
variable (P : CriticalEmbedding.Endpoint.PhysicalMeanMenu (n := n) D z hz Ω)

/-- Full, unprojected averaged column in the observation fiber. -/
def column (j : Fin P.count) : (StrongDual ℝ S) := D.primaryColumn z (P.law j) (P.mark j)

/-- The true projected and then trivialized versions of the very same
named columns. A separate coordinate system may be used on each patch. -/
def vector (j : Fin P.count) : E P.dim := P.coordinates (D.projectMean z hz (P.column j))

def Signed : Prop := ∀ u : E P.dim, u ≠ 0 → ∃ j, 0 < inner ℝ (P.vector j) u

def positiveWeight (j : Fin P.count) : ℝ :=
  Real.exp (inner ℝ (P.vector j) (matrixExponentialMomentInverse P.vector 0))

theorem positiveWeight_pos (j : Fin P.count) : 0 < P.positiveWeight j := Real.exp_pos _

/-- The actual exponential zero-moment weights keep every named label. -/
theorem positiveWeight_moment (sign : P.Signed) : ∑ j, P.positiveWeight j • P.vector j = 0 := by
  letI : Nonempty (Fin P.count) := ⟨⟨0, P.count_pos⟩⟩
  exact matrixExponentialMomentInverse_moment P.vector sign 0

/-- For these same columns the Hessian at multiplier zero is the Gram
operator. Its inverse gives the indicated coefficient of the Euclidean
minimum-norm right inverse on the whole finite menu. -/
def gramCoefficient (y : E P.dim) (j : Fin P.count) : ℝ :=
  inner ℝ (P.vector j) ((matrixExponentialHessian P.vector 0).inverse y)

theorem gramCoefficient_moment (sign : P.Signed) (y : E P.dim) :
    ∑ j, P.gramCoefficient y j • P.vector j = y := by
  let H := matrixExponentialHessian P.vector (0 : E P.dim)
  have gram (u : E P.dim) : H u = ∑ j, inner ℝ (P.vector j) u • P.vector j := by
    simp [H, matrixExponentialHessian, ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply]
  calc
    ∑ j, P.gramCoefficient y j • P.vector j = H (H.inverse y) := (gram (H.inverse y)).symm
    _ = y := (matrixExponentialHessian_isInvertible P.vector sign 0).self_apply_inverse y

/-- On the leading grade the broad positive kernel is added to the
signed solve. Higher grades use only the mask-weighted right inverse. -/
def intensity (base mask : ℝ) (target : (StrongDual ℝ S)) (j : Fin P.count) : ℝ :=
  base * P.positiveWeight j + mask^2 * P.gramCoefficient (P.coordinates (D.projectMean z hz target)) j

def fullMean (t : Fin P.count → ℝ) : (StrongDual ℝ S) := ∑ j, t j • P.column j

/-- An integral form of the signed leading operator. No square root or
positivity is needed to evaluate an individual Taylor coefficient. -/
theorem fullMean_eq_integrals (t : Fin P.count → ℝ) :
    P.fullMean t = ∑ j, ∫ θ, t j • D.primaryIntegrand z (P.mark j θ) ∂(P.law j) := by
  simp only [fullMean, column, NormalMeanChart.primaryColumn, integral_smul]

theorem fullMean_slot (t : Fin P.count → ℝ) (u v : (E n)) :
    P.fullMean t (D.stress.symm (symmetricSquareProduct (E n) u v)) =
      ∑ j, t j * ∫ θ, (P.mark j θ).mass * (1/2 : ℝ) * ‖D.primaryVector z (P.mark j θ)‖^2 *
        ((P.mark j θ).direction u * (P.mark j θ).direction v) ∂(P.law j) := by
  rw [fullMean, ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun a : ℝ ↦ t j * a)
    (D.primaryColumn_slot _ (P.law j) (P.mark j) (P.integrable j) u v)

theorem project_fullMean (t : Fin P.count → ℝ) :
    P.coordinates (D.projectMean z hz (P.fullMean t)) = ∑ j, t j • P.vector j := by
  simp only [fullMean, map_sum, map_smul, vector]

theorem projected_intensity (sign : P.Signed) (base mask : ℝ) (target : (StrongDual ℝ S)) :
    D.projectMean z hz (P.fullMean (P.intensity base mask target)) = mask^2 • D.projectMean z hz target := by
  apply P.coordinates.injective
  rw [P.project_fullMean, map_smul]
  simp only [intensity, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    P.positiveWeight_moment sign, P.gramCoefficient_moment sign, smul_zero, zero_add]

end PhysicalMeanMenu

/-- All menus at a single observation are measured against the same
comparison row and the same target tensor. The list only contains
active broad patches, so their coordinates are never requested outside
their domains. -/
structure PhysicalMeanCover (D : NormalMeanChart (n := n) S k F e σ) (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ D.domain)
    (Ω : Type*) [MeasurableSpace Ω] where
  count : ℕ
  menu : Fin count → CriticalEmbedding.Endpoint.PhysicalMeanMenu (n := n) D z hz Ω
  signed : ∀ i, (menu i).Signed
  mask : Fin count → ℝ
  «guard» : Fin count → ℝ
  partition : ∑ i, mask i ^ 2 = 1

/-- Positive moment coefficients are smooth on their actual open
material window. Smooth columns and the strict signs only need to hold
on that window. This does not assert uniform material derivative prices. -/
theorem positive_mean_weights_smooth_on {d l : ℕ} [Nonempty (Fin l)]
    (O : Set (E n)) (hO : IsOpen O) (V : (E n) → Fin l → E d)
    (smooth : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ V z j) O)
    (signed : ∀ z ∈ O, ∀ u : E d, u ≠ 0 → ∃ j, 0 < inner ℝ (V z j) u) (j : Fin l) :
    ContDiffOn ℝ ∞ (fun z ↦ Real.exp (inner ℝ (V z j) (matrixExponentialMomentInverse (V z) 0))) O := by
  have h := matrixExponentialMomentInverse_contDiffOn O hO V (fun _ ↦ (0 : E d)) smooth contDiffOn_const signed
  exact ((smooth j).inner ℝ h).exp

namespace PhysicalMeanCover

variable {D : NormalMeanChart (n := n) S k F e σ} {z : EuclideanSpace ℝ (Fin n)} {hz : z ∈ D.domain}
variable (A : CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z hz Ω)

abbrev Intensities := (i : Fin A.count) → Fin (A.menu i).count → ℝ

def selected (a : ℕ) (C : ℝ) (target : (StrongDual ℝ S)) : A.Intensities :=
  fun i ↦ (A.menu i).intensity (if a = 0 then C * (A.guard i)^2 else 0) (A.mask i) target

def leading (t : A.Intensities) : (StrongDual ℝ S) := ∑ i, (A.menu i).fullMean (t i)

/-- The full unprojected mean is first added across all patches in
one fiber. Only then is its projection taken. -/
theorem project_selected (a : ℕ) (C : ℝ) (target : (StrongDual ℝ S)) :
    D.projectMean z hz (A.leading (A.selected a C target)) = D.projectMean z hz target := by
  calc
    _ = ∑ i, (A.mask i)^2 • D.projectMean z hz target := by
      rw [leading, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (A.menu i).projected_intensity (A.signed i) _ _ target
    _ = _ := by rw [← Finset.sum_smul, A.partition, one_smul]

theorem selected_kills_kernel (a : ℕ) (C : ℝ) (target : (StrongDual ℝ S)) (q : S) (hq : q ∈ (D.row z).ker) :
    (A.leading (A.selected a C target) - target) q = 0 := by
  apply D.annihilates_of_projectMean_zero z hz _ _ q hq
  rw [map_sub, A.project_selected, sub_self]

theorem selected_reading (a : ℕ) (C : ℝ) (target : (StrongDual ℝ S)) (q : S) (hq : q ∈ (D.row z).ker) :
    A.leading (A.selected a C target) q = target q := sub_eq_zero.mp (A.selected_kills_kernel a C target q hq)

/-- Positive entries on a plateau follow from the actual named
minimum and the actual signed right-inverse correction at this point. -/
theorem selected_initial_pos (C : ℝ) (target : (StrongDual ℝ S)) (i : Fin A.count) (j : Fin (A.menu i).count)
    (plateau : A.guard i = 1)
    (reserve : |A.mask i^2 * (A.menu i).gramCoefficient
      ((A.menu i).coordinates (D.projectMean z hz target)) j| < C * (A.menu i).positiveWeight j) :
    0 < A.selected 0 C target i j := by
  simp only [selected, if_pos rfl, ite_true, plateau, one_pow, mul_one, PhysicalMeanMenu.intensity]
  linarith [neg_abs_le (A.mask i^2 * (A.menu i).gramCoefficient
    ((A.menu i).coordinates (D.projectMean z hz target)) j)]

end PhysicalMeanCover

section GlobalCoefficients

variable {D : NormalMeanChart (n := n) S k F e σ}
variable (A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω)

/-- The intensity field may have different active menus at different
points. A higher mean reads the whole field, and may consequently
differentiate or integrate coefficients coming from a different patch. -/
abbrev MeanIntensityField := (z : D.domain) → (A z).Intensities

/-- The global coefficient on the observation domain, signed in every
grade. Its zero-order operator always uses the explicit full columns. -/
def leadingMeanField (t : MeanIntensityField A) (z : D.domain) : (StrongDual ℝ S) := (A z).leading (t z)

def fitMeanField (a : ℕ) (C : ℝ) (H : D.domain → (StrongDual ℝ S)) : MeanIntensityField A :=
  fun z ↦ (A z).selected a C (H z)

variable (T : D.domain → (StrongDual ℝ S)) (C : ℝ)
variable (higher : ℕ → MeanIntensityField A → D.domain → (StrongDual ℝ S))

private def constructedMeanStep (a : ℕ)
    (previous : (b : ℕ) → b < a → (D.domain → (StrongDual ℝ S)) × MeanIntensityField A) :
    (D.domain → (StrongDual ℝ S)) × MeanIntensityField A :=
  let target : D.domain → (StrongDual ℝ S) :=
    if a = 0 then T else
      fun z ↦ -(∑ j : Fin a, higher (j.val+1) (previous (a-(j.val+1)) (by have := j.isLt; omega)).2 z)
  (target, fitMeanField A a C target)

/-- First form the full higher forcing on the common observation
domain. All patches then fit that same already constructed covector.
The recurrence uses strictly earlier intensity fields. -/
def constructedMeanGrade (a : ℕ) : (D.domain → (StrongDual ℝ S)) × MeanIntensityField A :=
  Nat.strongRecOn a (constructedMeanStep A T C higher)

private theorem constructedMeanGrade_eq (a : ℕ) :
    constructedMeanGrade A T C higher a =
      constructedMeanStep A T C higher a (fun j _ ↦ constructedMeanGrade A T C higher j) :=
  Nat.strongRecOn_eq (constructedMeanStep A T C higher) a

theorem constructedMeanGrade_initial :
    (constructedMeanGrade A T C higher 0).1 = T ∧
    (constructedMeanGrade A T C higher 0).2 = fitMeanField A 0 C T := by
  rw [constructedMeanGrade_eq A T C higher 0]
  exact ⟨rfl, rfl⟩

theorem constructedMeanGrade_higher (a : ℕ) (z : D.domain) :
    (constructedMeanGrade A T C higher (a+1)).1 z =
      -(∑ j : Fin (a+1), higher (j.val+1)
        (constructedMeanGrade A T C higher ((a+1)-(j.val+1))).2 z) := by
  have h := congrArg (fun p : (D.domain → (StrongDual ℝ S)) × MeanIntensityField A ↦ p.1 z)
    (constructedMeanGrade_eq A T C higher (a+1))
  simpa only [constructedMeanStep, Nat.succ_ne_zero, if_false] using h

theorem constructedMeanGrade_intensity (a : ℕ) :
    (constructedMeanGrade A T C higher a).2 =
      fitMeanField A a C (constructedMeanGrade A T C higher a).1 := by
  rw [constructedMeanGrade_eq A T C higher a]
  rfl

def meanGradeDifference (a : ℕ) (z : D.domain) : (StrongDual ℝ S) :=
  let stage := constructedMeanGrade A T C higher a
  leadingMeanField A stage.2 z - stage.1 z

/-- This is the projection identity of the primary expansion at every
grade, including the extra positive broad term at grade zero. -/
theorem constructedMeanGrade_projection (a : ℕ) (z : D.domain) :
    D.projectMean z.1 z.2 (leadingMeanField A (constructedMeanGrade A T C higher a).2 z) =
      D.projectMean z.1 z.2 ((constructedMeanGrade A T C higher a).1 z) := by
  rw [constructedMeanGrade_intensity]
  exact (A z).project_selected a C _

theorem meanGradeDifference_kills_kernel (a : ℕ) (z : D.domain) (q : S) (hq : q ∈ (D.row z.1).ker) :
    meanGradeDifference A T C higher a z q = 0 := by
  apply D.annihilates_of_projectMean_zero z.1 z.2 _ _ q hq
  rw [meanGradeDifference, map_sub, constructedMeanGrade_projection, sub_self]

/-- The actual metric right inverse recovers the full row data for this
coefficient of the mean. Consequently the paper's positive half
coefficient gives exactly minus the difference in divided strain. -/
theorem meanGradeDifference_coefficient (a : ℕ) (z : D.domain) (q : S) :
    let w : StrongDual ℝ S := meanGradeDifference A T C higher a z;
    (-2 : ℝ) * (((1/2 : ℝ) • metricRowCoefficient (D.metric z.1) (D.row z.1) w) (D.row z.1 q)) =
      -w q := by
  intro w
  have full := metricRowCoefficient_comp (D.metric z.1) (D.positive z.1 z.2) (D.row z.1)
    (D.onto z.1 z.2) w (meanGradeDifference_kills_kernel A T C higher a z)
  have slot := congrArg (fun f : (StrongDual ℝ S) ↦ f q) full
  change metricRowCoefficient (D.metric z.1) (D.row z.1) w (D.row z.1 q) = w q at slot
  change -2 * ((1/2 : ℝ) * metricRowCoefficient (D.metric z.1) (D.row z.1) w (D.row z.1 q)) = _
  rw [slot]
  ring

/-- Summing the already computed coefficients at a fixed material width
preserves compatibility in the same true kernel. This involves no
fresh choice of basis, menu or comparison map at any grade. -/
theorem weighted_meanGradeDifference_kills_kernel (N : ℕ) (d : ℝ) (z : D.domain) (q : S)
    (hq : q ∈ (D.row z.1).ker) :
    (∑ a ∈ Finset.range (N+1), d^a • meanGradeDifference A T C higher a z) q = 0 := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    meanGradeDifference_kills_kernel A T C higher _ z q hq, mul_zero, Finset.sum_const_zero]

end GlobalCoefficients

section TaylorMoments

/-- A source's signed coefficient is integrated in its native center
coordinates. The transport of tensors into the observation reading
takes place after the center derivatives. The angular law may depend
on the center. -/
structure PrimaryTaylorSource (Θ Ω : Type*) [MeasurableSpace Ω]
    (S X : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] where
  native : X
  intensity : Θ → X → ℝ
  jacobian : X → ℝ
  measure : Measure X
  angularLaw : X → Measure Ω
  kernel : ℕ → X → X → Ω → StrongDual ℝ S
  observe : StrongDual ℝ S →L[ℝ] StrongDual ℝ S

namespace PrimaryTaylorSource

variable {Θ : Type*} (L : PrimaryTaylorSource Θ Ω S (E n))

/-- An iterated derivative contracted repeatedly with `-Y` retains
the sign of the center substitution `z=x-dY`. Division by the
factorial gives the summed homogeneous Taylor coefficient. -/
def moment (t : Θ) (j r : ℕ) : (StrongDual ℝ S) :=
  L.observe (((r.factorial : ℝ)⁻¹) •
    ∫ y, iteratedFDeriv ℝ r
      (fun x ↦ (L.intensity t x * L.jacobian x) •
        ∫ θ, L.kernel j x y θ ∂(L.angularLaw x)) L.native (fun _ ↦ -y) ∂L.measure)

/-- Positive homogeneous degrees mix the individual kernel orders and
center derivatives. The outer source is retained so its absolute
Jacobian stays inside the differentiated expression. -/
def coefficient (t : Θ) (a : ℕ) : (StrongDual ℝ S) :=
  ∑ j : Fin (a+1), L.moment t j.val (a-j.val)

theorem moment_zero (t : Θ) (j : ℕ) :
    L.moment t j 0 = L.observe (∫ y, (L.intensity t L.native * L.jacobian L.native) •
      (∫ θ, L.kernel j L.native y θ ∂(L.angularLaw L.native)) ∂L.measure) := by
  simp [moment, iteratedFDeriv_zero_apply]

theorem coefficient_zero (t : Θ) :
    L.coefficient t 0 = L.observe (∫ y, (L.intensity t L.native * L.jacobian L.native) •
      (∫ θ, L.kernel 0 L.native y θ ∂(L.angularLaw L.native)) ∂L.measure) := by
  simpa [coefficient] using L.moment_zero t 0

end PrimaryTaylorSource

/-- Half the sum of the induced metrics of the selected real and
imaginary positions is the physical Hermitian mean. Demodulation by
a unit carrier preserves this tensor. In particular the whole spatial
differential of each selected field is used. -/
def physicalHermitianMeanTensor (Pr Pi : M → (E (criticalDim n))) : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M) := by
  refine ⟨fun x ↦ (1/2 : ℝ) • (inducedMetric (I := 𝓘(ℝ, E n)) Pr x + inducedMetric (I := 𝓘(ℝ, E n)) Pi x),
    fun x ↦ ⟨?_⟩⟩
  intro v w
  have sym (P : M → (E (criticalDim n))) := (LinearMap.BilinForm.isPosSemidef_def.mp
    (inducedMetric_isPosSemidef (I := 𝓘(ℝ, E n)) P x)).1
  change (1/2 : ℝ) * (inducedMetric (I := 𝓘(ℝ, E n)) Pr x v w + inducedMetric (I := 𝓘(ℝ, E n)) Pi x v w) =
    (1/2 : ℝ) * (inducedMetric (I := 𝓘(ℝ, E n)) Pr x w v + inducedMetric (I := 𝓘(ℝ, E n)) Pi x w v)
  rw [(sym Pr).eq v w, (sym Pi).eq v w]

/-- The source obtains the signed input and the angular law by naming
the same active menu and label at a center. At inactive centers the
input vanishes. The higher kernels are derivatives of a single smooth
width germ of the actual normalized physical Hermitian Gram. -/
structure MaterialPrimarySource {D : NormalMeanChart (n := n) S k F e σ}
    (A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω) where
  center : (E n)
  site : (E n) → Option ((z : D.domain) × (i : Fin (A z).count) × Fin ((A z).menu i).count)
  centerJacobian : (E n) → ℝ
  nativeMeasure : Measure (E n)
  observation : ℝ → (E n) → (E n) → (E n)
  scalar : ℝ → (E n) → (E n) → Ω → ℝ
  realPosition : ℝ → (E n) → Ω → M → (E (criticalDim n))
  imagPosition : ℝ → (E n) → Ω → M → (E (criticalDim n))
  realSmooth : ∀ d > 0, ∀ x θ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (realPosition d x θ)
  imagSmooth : ∀ d > 0, ∀ x θ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (imagPosition d x θ)
  order : ℕ
  resolved : (E n) → (E n) → Ω → ℝ → (StrongDual ℝ S)
  regular : ∀ x y θ, ContDiffAt ℝ order (resolved x y θ) 0
  transport : (StrongDual ℝ S) ≃L[ℝ] (StrongDual ℝ S)
  physical : ∀ x y θ, resolved x y θ =ᶠ[𝓝[>] (0 : ℝ)] (fun d ↦ transport.symm (scalar d x y θ •
    D.readGlobalMeanTensor (physicalHermitianMeanTensor (realPosition d x θ) (imagPosition d x θ)) (observation d x y)))
  profile : (E n) → (E n) → Ω → ℝ
  leading : ∀ x (z : D.domain) (i : Fin (A z).count) (j : Fin ((A z).menu i).count),
    site x = some ⟨z, i, j⟩ → ∀ y θ,
    Tendsto (fun d ↦ scalar d x y θ • D.readGlobalMeanTensor
      (physicalHermitianMeanTensor (realPosition d x θ) (imagPosition d x θ)) (observation d x y))
      (𝓝[>] (0 : ℝ)) (𝓝 (profile x y θ • D.primaryIntegrand z.1 (((A z).menu i).mark j θ)))
  profileMass : ∀ x (z : D.domain) (i : Fin (A z).count) (j : Fin ((A z).menu i).count),
    site x = some ⟨z, i, j⟩ → ∀ θ, centerJacobian x * (∫ y, profile x y θ ∂nativeMeasure) = 1
  productIntegrable : ∀ x (z : D.domain) (i : Fin (A z).count) (j : Fin ((A z).menu i).count),
    site x = some ⟨z, i, j⟩ → Integrable (fun p : (E n) × Ω ↦
      profile x p.1 p.2 • D.primaryIntegrand z.1 (((A z).menu i).mark j p.2))
        (nativeMeasure.prod (((A z).menu i).law j))
  sigmaNative : SFinite nativeMeasure
  sigmaAngular : ∀ z i j, SFinite (((A z).menu i).law j)

namespace MaterialPrimarySource

variable {D : NormalMeanChart (n := n) S k F e σ}
variable {A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω} (L : MaterialPrimarySource A)

def siteIntensity (t : MeanIntensityField A) (x : (E n)) : ℝ :=
  match L.site x with
  | none => 0
  | some ⟨z, i, j⟩ => t z i j

def siteLaw (x : (E n)) : Measure Ω :=
  match L.site x with
  | none => 0
  | some ⟨z, i, j⟩ => ((A z).menu i).law j

def kernelCoefficient (j : ℕ) (x y : (E n)) (θ : Ω) : (StrongDual ℝ S) :=
  ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (L.resolved x y θ) 0

/-- The zero grade agrees with the actual primary leading tensor if the
positive-width physical family has the indicated leading limit. This
requires just the physical limit and continuity of the resolved germ;
its value at zero is never independently selected. -/
theorem kernelCoefficient_zero_of_limit (x y : (E n)) (θ : Ω) (z : D.domain)
    (i : Fin (A z).count) (j : Fin ((A z).menu i).count) (profile : ℝ)
    (limit : Tendsto (fun d ↦ L.scalar d x y θ • D.readGlobalMeanTensor
      (physicalHermitianMeanTensor (L.realPosition d x θ) (L.imagPosition d x θ)) (L.observation d x y))
      (𝓝[>] (0 : ℝ)) (𝓝 (profile • D.primaryIntegrand z.1 (((A z).menu i).mark j θ)))) :
    L.kernelCoefficient 0 x y θ = L.transport.symm (profile • D.primaryIntegrand z.1 (((A z).menu i).mark j θ)) := by
  have h : Tendsto (L.resolved x y θ) (𝓝[>] (0 : ℝ)) (𝓝 (L.resolved x y θ 0)) :=
    (L.regular x y θ).continuousAt.continuousWithinAt
  have lifted := (L.transport.symm.continuous.tendsto _).comp limit
  have eq := tendsto_nhds_unique h (lifted.congr' (L.physical x y θ).symm)
  simpa [kernelCoefficient, iteratedDeriv_zero] using eq

/-- Every signed intensity is the one chosen by the recurrence at an
actual named site, and each kernel jet comes from the given physical
real and imaginary fields. -/
def toTaylor : PrimaryTaylorSource (MeanIntensityField A) Ω S (E n) where
  native := L.center
  intensity := L.siteIntensity
  jacobian := L.centerJacobian
  measure := L.nativeMeasure
  angularLaw := L.siteLaw
  kernel := L.kernelCoefficient
  observe := L.transport.toContinuousLinearMap

/-- Integrate the leading physical profile in the native center measure.
The absolute Jacobian cancels its stated mass. The angular law stays
outside this cancellation, including when the profile depends on angle. -/
theorem zero_coefficient (t : MeanIntensityField A) (z : D.domain) (i : Fin (A z).count)
    (j : Fin ((A z).menu i).count) (site : L.site L.center = some ⟨z, i, j⟩) :
    L.toTaylor.coefficient t 0 = t z i j • ((A z).menu i).column j := by
  letI : SFinite L.nativeMeasure := L.sigmaNative
  letI : SFinite (((A z).menu i).law j) := L.sigmaAngular z i j
  let P := (A z).menu i
  let col := fun θ ↦ D.primaryIntegrand z.1 (P.mark j θ)
  let f := fun y θ ↦ L.profile L.center y θ • col θ
  let u := t z i j
  let J := L.centerJacobian L.center
  have coef (y θ) : L.kernelCoefficient 0 L.center y θ = L.transport.symm (f y θ) :=
    L.kernelCoefficient_zero_of_limit L.center y θ z i j _ (L.leading L.center z i j site y θ)
  have he : L.siteIntensity t L.center = u := by simp [siteIntensity, site, u]
  have hm : L.siteLaw L.center = P.law j := by simp [siteLaw, site, P]
  rw [PrimaryTaylorSource.coefficient_zero]
  change L.transport (∫ y, (L.siteIntensity t L.center * J) •
    (∫ θ, L.kernelCoefficient 0 L.center y θ ∂(L.siteLaw L.center)) ∂L.nativeMeasure) = _
  rw [he, hm, ← L.transport.integral_comp_comm]
  calc
    _ = ∫ y, (u*J) • (∫ θ, f y θ ∂(P.law j)) ∂L.nativeMeasure := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp_rw [coef]
      rw [L.transport.symm.integral_comp_comm, map_smul, L.transport.apply_symm_apply]
    _ = (u*J) • (∫ θ, ∫ y, f y θ ∂L.nativeMeasure ∂(P.law j)) := by
      rw [integral_smul, integral_integral_swap (f := f) (L.productIntegrable L.center z i j site)]
    _ = u • (∫ θ, col θ ∂(P.law j)) := by
      rw [← integral_smul, ← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with θ
      change (u*J) • (∫ y, L.profile L.center y θ • col θ ∂L.nativeMeasure) = _
      rw [integral_smul_const, smul_smul, mul_assoc, L.profileMass L.center z i j site θ, mul_one]
    _ = _ := rfl

end MaterialPrimarySource

/-- One actual material source for each active menu entry at the
observation. The index is dependent so the size of the active list
can vary across observations without extending menus outside a patch. -/
structure MaterialPrimaryTable {D : NormalMeanChart (n := n) S k F e σ}
    (A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω) where
  source : (z : D.domain) → (i : Fin (A z).count) → Fin ((A z).menu i).count → MaterialPrimarySource A
  elected : ∀ z i j, (source z i j).site (source z i j).center = some ⟨z, i, j⟩

def MaterialPrimaryTable.operator {D : NormalMeanChart (n := n) S k F e σ}
    {A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω} (P : MaterialPrimaryTable A)
    (a : ℕ) (t : MeanIntensityField A) (z : D.domain) : (StrongDual ℝ S) :=
  ∑ i, ∑ j, (P.source z i j).toTaylor.coefficient t a

/-- The grade-zero Taylor operator of this very source family is the
full signed leading mean used by every projection and normal solve. -/
theorem MaterialPrimaryTable.operator_zero {D : NormalMeanChart (n := n) S k F e σ}
    {A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω} (P : MaterialPrimaryTable A)
    (t : MeanIntensityField A) (z : D.domain) : P.operator 0 t z = leadingMeanField A t z := by
  unfold MaterialPrimaryTable.operator leadingMeanField PhysicalMeanCover.leading
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (P.source z i j).zero_coefficient t z i j (P.elected z i j)

theorem MaterialPrimaryTable.grade_projection {D : NormalMeanChart (n := n) S k F e σ}
    {A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω} (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (C : ℝ) (a : ℕ) (z : D.domain) :
    let stage := constructedMeanGrade A (fun y ↦ D.readGlobalMeanTensor T y.1) C P.operator a
    D.projectMean z.1 z.2 (P.operator 0 stage.2 z) = D.projectMean z.1 z.2 (stage.1 z) := by
  intro stage
  rw [P.operator_zero]
  exact constructedMeanGrade_projection A _ C P.operator a z

end TaylorMoments

namespace NormalMeanChart

variable (D : NormalMeanChart (n := n) S k F e σ)

/-- Insert one computed, localized global difference in the existing
normal geometry. The sign makes the displacement coefficient positive
one half of the coefficient of `w = H₀(tₐ)-Hₐ`. The physical row,
stress metric, frame, comparison map and support remain the same. -/
def withPrimaryDifference (w : (E n) → (StrongDual ℝ S)) (cut : (E n) → ℝ)
    (hw : ContDiffOn ℝ ∞ w D.domain) (hc : ContDiffOn ℝ ∞ cut D.domain)
    (outside : ∀ z ∈ D.domain, z ∉ D.support → cut z = 0) : NormalMeanChart (n := n) S k F e σ :=
  { D with
    forcing := fun z ↦ -(cut z • w z)
    forcingSmooth := (hc.smul hw).neg
    vanishes := fun z hz off ↦ by rw [outside z hz off, zero_smul, neg_zero] }

/-- The same full material table provides every coefficient, including
the exact leading operator. At positive grade the forcing averages are
computed from the already selected lower intensity fields. -/
def materialMeanDifference (A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω)
    (P : MaterialPrimaryTable A) (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (C : ℝ) (a : ℕ) (z : (E n)) : (StrongDual ℝ S) := by
  classical
  exact if hz : z ∈ D.domain then
    let stage := constructedMeanGrade A (fun y ↦ D.readGlobalMeanTensor T y.1) C P.operator a
    P.operator 0 stage.2 ⟨z, hz⟩ - stage.1 ⟨z, hz⟩
    else 0

theorem materialMeanDifference_kills_kernel
    (A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω) (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (C : ℝ) (a : ℕ)
    (z : (E n)) (hz : z ∈ D.domain) (q : S) (hq : q ∈ (D.row z).ker) :
    D.materialMeanDifference A P T C a z q = 0 := by
  classical
  apply D.annihilates_of_projectMean_zero z hz _ _ q hq
  simp only [materialMeanDifference, dif_pos hz, map_sub]
  exact sub_eq_zero.mpr (P.grade_projection T C a ⟨z, hz⟩)

/-- The full signed operator and the corresponding linear normal cancel
coefficient by coefficient. The constant term is the original target
read in this stress fiber. Every higher term uses the same previously
elected intensity fields and vanishes as a full covector. -/
theorem materialMeanDifference_coefficients
    (A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω) (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (C : ℝ) (z : D.domain) :
    let stages := constructedMeanGrade A (fun y ↦ D.readGlobalMeanTensor T y.1) C P.operator
    P.operator 0 (stages 0).2 z - D.materialMeanDifference A P T C 0 z.1 = D.readGlobalMeanTensor T z.1 ∧
    ∀ a, P.operator 0 (stages (a+1)).2 z +
      (∑ j : Fin (a+1), P.operator (j.val+1) (stages ((a+1)-(j.val+1))).2 z) -
      D.materialMeanDifference A P T C (a+1) z.1 = 0 := by
  classical
  intro stages
  have diff (a : ℕ) : D.materialMeanDifference A P T C a z.1 =
      P.operator 0 (stages a).2 z - (stages a).1 z := by
    simp only [materialMeanDifference, dif_pos z.property, stages]
  constructor
  · rw [diff 0, sub_sub_cancel]
    exact congrFun (constructedMeanGrade_initial A (fun y ↦ D.readGlobalMeanTensor T y.1) C P.operator).1 z
  · intro a
    have rhs := constructedMeanGrade_higher A (fun y ↦ D.readGlobalMeanTensor T y.1) C P.operator a z
    change (stages (a+1)).1 z = _ at rhs
    rw [diff, rhs]
    abel

/-- The continuous primary correction on the literal physical table.
This yields the smooth supported global displacement, its actual chart
germ, a reading for the finite-mean assembler, and the signed strain
identity in all chart directions. The geometric sign menu, physical
leading limit, integrability and smoothness of the computed difference
remain requirements on those selected physical fields. -/
theorem exists_placed_continuousPrimaryMean [T2Space M]
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F) (hσ : σ ≠ 0)
    (A : (z : D.domain) → CriticalEmbedding.Endpoint.PhysicalMeanCover (n := n) D z.1 z.2 Ω) (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (C : ℝ) (a : ℕ) (cut : (E n) → ℝ)
    (hw : ContDiffOn ℝ ∞ (D.materialMeanDifference A P T C a) D.domain)
    (hc : ContDiffOn ℝ ∞ cut D.domain) (outside : ∀ z ∈ D.domain, z ∉ D.support → cut z = 0) :
    let w := D.materialMeanDifference A P T C a
    let row := fun u v z ↦ -(cut z * w z (D.stress.symm (symmetricSquareProduct (E n) u v)))
    ∃ V : QuarticMeanField n M, tsupport V.field ⊆ e.symm '' D.support ∧
      (∀ z ∈ D.domain, V.field ∘ (e.symm : (E n) → M) =ᶠ[𝓝 z]
        (D.withPrimaryDifference w cut hw hc outside).position) ∧
      NormalMeanReading F e σ V D.domain row ∧
      ∀ z ∈ D.domain, ∀ u v : (E n), quarticPacketComponent e u v (linearStrain (I := 𝓘(ℝ, E n)) σ F V.field) z =
        row u v z := by
  intro w row
  let N := D.withPrimaryDifference w cut hw hc outside
  obtain ⟨V, support, germ⟩ := N.exists_placed chart
  have reading : NormalMeanReading F e σ V D.domain row := by
    apply NormalMeanReading.active N Subset.rfl (fun z hz ↦ (germ z hz).self_of_nhds)
    intro z hz q hq
    change -(cut z * D.materialMeanDifference A P T C a z q) = 0
    rw [D.materialMeanDifference_kills_kernel A P T C a z hz q hq, mul_zero, neg_zero]
  exact ⟨V, support, germ, reading, reading.eq_strain smooth chart hσ D.openDomain⟩

end NormalMeanChart

end CriticalEmbedding.Endpoint

end

