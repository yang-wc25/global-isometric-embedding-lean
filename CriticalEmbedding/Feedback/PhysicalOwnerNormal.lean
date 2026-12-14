import CriticalEmbedding.Feedback.FrozenPair
import CriticalEmbedding.Feedback.DivideNormalChart

/-! Normality of both actual velocities at their original lattice site.
The centre stays fixed as the observation varies. There is no derivative
of any discrete choice of site or angular label. -/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation
open CriticalEmbedding.Installation.PolarGap Endpoint.GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_derivative_mem (K : Submodule ℝ Y) (f : X → Y) (fixed : ∀ x, f x ∈ K) (x u : X) :
    fderiv ℝ f x u ∈ K := by
  by_cases reg : DifferentiableAt ℝ f x
  · have eq : K.starProjection ∘ f = f :=
      funext (fun t => Submodule.starProjection_eq_self_iff.mpr (fixed t))
    have derivative := (K.starProjection.hasFDerivAt.comp x reg.hasFDerivAt).fderiv
    rw [eq] at derivative
    apply Submodule.starProjection_eq_self_iff.mp
    exact DFunLike.congr_fun derivative.symm u
  · rw [fderiv_zero_of_not_differentiableAt reg,ContinuousLinearMap.zero_apply]
    exact K.zero_mem

#print axioms owner_derivative_mem

theorem owner_gaussian_normal {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F e σ)
    (m : PolynomialMark (Fin 1) n (criticalDim n))
    (z : X) (hz : z ∈ N.domain) (β : Fin 2 → StrongDual ℝ X)
    (left : m.realCoeff 0 = N.groundVector z m.frequency (β 0))
    (right : m.imagCoeff 0 = N.groundVector z m.frequency (β 1))
    (cut : X → ℝ) (coord : Fin n → StrongDual ℝ X) (w : Pos) (x u : X) :
    let amp := fun side => cut • m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
    let K := firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) z)
    fderiv ℝ (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w) x u ∈ K ∧
    fderiv ℝ (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w) x u ∈ K := by
  intro amp K
  have a : m.realCoeff 0 ∈ K := by rw [left]; exact N.groundVector_normal hz _ _
  have b : m.imagCoeff 0 ∈ K := by rw [right]; exact N.groundVector_normal hz _ _
  have same (A B : Y) (aa : A ∈ K) (bb : B ∈ K) (c s : X → ℝ) (t : X) :
      registeredMovingPosition c s z A B 0 t ∈ K := by
    simp only [registeredMovingPosition,ContinuousLinearMap.zero_apply,smul_zero,add_zero]
    exact K.add_mem (K.smul_mem _ aa) (K.smul_mem _ bb)
  have frozen := registered_moving_frozen m cut coord 1 w z
  let mask := fun side => (fun y : X => cut ((1:ℝ) • y)) •
    m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
  have eq : amp = mask := by funext side; simp only [amp,mask,one_smul]
  rw [eq]
  change fderiv ℝ (GaussianPrimary.realPosition m.frequency (mask false) (mask true) z w) x u ∈ K ∧
    fderiv ℝ (GaussianPrimary.imagPosition m.frequency (mask false) (mask true) z w) x u ∈ K
  have re : GaussianPrimary.realPosition m.frequency (mask false) (mask true) z w =
      registeredMovingPosition (registeredGroundCarrier m cut 1 w z false)
        (-(registeredGroundCarrier m cut 1 w z true)) z (m.realCoeff 0) (m.imagCoeff 0) 0 := frozen.1
  have im : GaussianPrimary.imagPosition m.frequency (mask false) (mask true) z w =
      registeredMovingPosition (registeredGroundCarrier m cut 1 w z false)
        (registeredGroundCarrier m cut 1 w z true) z (m.imagCoeff 0) (m.realCoeff 0) 0 := frozen.2
  rw [re,im]
  exact ⟨owner_derivative_mem K _ (same _ _ a b _ _) x u,
    owner_derivative_mem K _ (same _ _ b a _ _) x u⟩

#print axioms owner_gaussian_normal
end CriticalEmbedding.Feedback.PhysicalBand
