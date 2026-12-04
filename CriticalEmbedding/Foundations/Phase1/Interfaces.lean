import CriticalEmbedding.Foundations.Target
import GlobalEmbedding.Paper.SymmetricSquareFinrank
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Separation.Hausdorff

/-! Phase 1 proposals for Foundations. No public module imports this file.
The declarations below describe elementary consequences of the manuscript's
hypotheses. The existence of the global nonempty witness is a separate step. -/

noncomputable section
open Set Manifold Bundle Topology
open scoped ContDiff ENNReal

namespace CriticalEmbedding.Phase1

universe u

/-- TeX 37, 3720. A finite family of verified arithmetic tails has a common
threshold, including when the family is empty. -/
theorem common_dimension_tail {k : ℕ} (P : Fin k → ℕ → Prop)
    (h : ∀ i, ∃ a : ℕ, ∀ n : ℕ, a ≤ n → P i n) :
    ∃ a : ℕ, ∀ n : ℕ, a ≤ n → ∀ i, P i n := by
  choose bound hbound using h
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro n hn i
  exact hbound i n ((Finset.le_sup (f := bound) (Finset.mem_univ i)).trans hn)

/-- TeX 35, 48–50. Both accounts use the same finite ambient dimension. -/
theorem dimension_split (n : ℕ) (hn : 2 ≤ n) :
    (2 * n - 1) + (n - 1) * (n - 2) / 2 = criticalDim n ∧
    n + (n - 1) * (n - 2) / 2 + (n - 1) = criticalDim n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hm : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have hh : k + 2 - 1 = k + 1 := by omega
  have hq : k + 2 - 2 = k := by omega
  have hN : (k + 2) * (k + 2 + 1) = (k + 1) * k + 2 * (2 * k + 3) := by ring
  unfold criticalDim
  rw [hm, hh, hq, hN]
  constructor <;> omega

/-- TeX 50, 60–69. Seven suffices for the preliminary vertical-height inventory. -/
theorem vertical_height_room (n : ℕ) (hn : 7 ≤ n) :
    2 * n + 1 ≤ (n - 1) * (n - 2) / 2 ∧ 2 ≤ n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 7 := ⟨n - 7, by omega⟩
  have hh : k + 7 - 1 = k + 6 := by omega
  have hq : k + 7 - 2 = k + 5 := by omega
  have hprod : (k + 6) * (k + 5) = k * k + 11 * k + 30 := by ring
  rw [hh, hq, hprod]
  constructor <;> omega

/-- TeX 29, 35, 772–775 and 2523–2527. On a single fiber, surjectivity of
the actual row map and a count of its target determine the rank of its kernel.
Taking `r = q` gives the held kernel; `r = N-n` gives the final stress kernel. -/
theorem stress_kernel_finrank {n r : ℕ} {V Y : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup Y] [Module ℝ Y]
    (hV : Module.finrank ℝ V = n) (hY : Module.finrank ℝ Y = r)
    (B : GlobalEmbedding.Paper.SymmetricSquare V →ₗ[ℝ] Y) (hB : Function.Surjective B) :
    Module.finrank ℝ (LinearMap.ker B) = criticalDim n - r := by
  have h := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB, finrank_top,
    GlobalEmbedding.Paper.symmetricSquare_finrank, hV, hY] at h
  unfold criticalDim
  omega

/-- TeX 51–52, 3701–3711. Every closed source has finitely many components,
including when the type of components is empty. -/
theorem finite_components (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (E n) M] [CompactSpace M] : Finite (ConnectedComponents M) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E n) M
  infer_instance

/-- Countability needed for the chartwise arguments (TeX 85–89) follows
from the compact source and the finite-dimensional Euclidean model. -/
theorem second_countable_source (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (E n) M] [CompactSpace M] : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (E n) M

section Gram

variable {n N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- TeX 25. Pair the two Euclidean-valued differentials of the same map. -/
theorem inducedMetric_eq_inner_mvfderiv (F : M → E N) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x v w =
      inner ℝ (mvfderiv 𝓘(ℝ, E n) F x v) (mvfderiv 𝓘(ℝ, E n) F x w) := rfl

/-- TeX 2575–2586, 3678–3685. The exact change on the actual comparison map
contains both mixed terms and the complete quadratic term. -/
theorem inducedMetric_add_apply (P U : M → E N) (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x)
    (hP : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) P x)
    (hU : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E N) U x) :
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (P + U) x v w =
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) P x v w +
      inner ℝ (mvfderiv 𝓘(ℝ, E n) P x v) (mvfderiv 𝓘(ℝ, E n) U x w) +
      inner ℝ (mvfderiv 𝓘(ℝ, E n) U x v) (mvfderiv 𝓘(ℝ, E n) P x w) +
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) U x v w := by
  simp only [inducedMetric_eq_inner_mvfderiv, mvfderiv_add hP hU, add_apply,
    inner_add_left, inner_add_right]
  abel

end Gram

section AtOneManifold

variable {n N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- TeX 3670–3676. Once convergence of the physical differentials to those
of `F` and decay of the original metric residual have both been established,
the limiting map satisfies the exact metric equation. -/
theorem prescribed_metric_of_derivative_limit
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) (seq : ℕ → M → E N) (F : M → E N)
    (hD : ∀ x (v : TangentSpace 𝓘(ℝ, E n) x),
      Filter.Tendsto (fun j => mvfderiv 𝓘(ℝ, E n) (seq j) x v) Filter.atTop
        (𝓝 (mvfderiv 𝓘(ℝ, E n) F x v)))
    (herr : ∀ x (v w : TangentSpace 𝓘(ℝ, E n) x),
      Filter.Tendsto (fun j => GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n))
        (seq j) x v w - g.inner x v w) Filter.atTop (𝓝 0)) :
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F =
      fun x => (g.inner x).toLinearMap₁₂ := by
  funext x
  apply LinearMap.BilinForm.ext
  intro v w
  have hGram : Filter.Tendsto
      (fun j => GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (seq j) x v w)
      Filter.atTop (𝓝 (GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x v w)) := by
    simp only [inducedMetric_eq_inner_mvfderiv]
    exact (hD x v).inner (𝕜 := ℝ) (hD x w)
  change GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x v w = g.inner x v w
  exact sub_eq_zero.mp (tendsto_nhds_unique (hGram.sub_const (g.inner x v w)) (herr x v w))

/-- TeX 25 and 3673–3676. The original positive metric and its equality with
the Gram of the given map yield injectivity on each tangent space. -/
theorem mfderiv_injective_of_prescribed_metric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) (F : M → E N)
    (hGram : GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F =
      fun x => (g.inner x).toLinearMap₁₂) (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x) := by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hD : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hval : GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x (v - w) (v - w) =
      g.inner x (v - w) (v - w) :=
    congrArg (fun B : (y : M) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E n) y) =>
      B x (v - w) (v - w)) hGram
  have hz : GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x (v - w) (v - w) = 0 := by
    simp [GlobalEmbedding.Paper.inducedMetric_apply, hD]
  have hp := g.pos x (v - w) hne
  rw [← hval, hz] at hp
  exact (lt_irrefl (0 : ℝ)) hp

variable [CompactSpace M]

/-- TeX 3673–3676, 3711–3715. Assemble the endpoint properties of a specified
smooth injective map. Producing such a map is the convergence argument. -/
theorem embedding_and_injective_mfderiv_of_prescribed_metric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) (F : M → E N)
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ F) (hinj : Function.Injective F)
    (hGram : GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F =
      fun x => (g.inner x).toLinearMap₁₂) :
    IsEmbedding F ∧ ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) F x) :=
  ⟨(hF.continuous.isClosedEmbedding hinj).isEmbedding,
    mfderiv_injective_of_prescribed_metric g F hGram⟩

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- TeX 51 and 3711. On any empty source the same zero map satisfies the
whole conclusion, for each supplied metric and in the exact target. -/
theorem empty_witness [IsEmpty M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _)) :
    ∃ F : M → E (criticalDim n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F =
        fun x => (g.inner x).toLinearMap₁₂ := by
  let F : M → E (criticalDim n) := fun _ => 0
  have hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F := contMDiff_const
  have hi : Function.Injective F := fun {x _} _ => isEmptyElim x
  exact ⟨F, hF, (hF.continuous.isClosedEmbedding hi).isEmbedding,
    fun x => isEmptyElim x, funext fun x => isEmptyElim x⟩

end AtOneManifold

section TensorCoordinates

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- TeX 25. Push the arguments of a covariant symmetric form through the
inverse change of tangent coordinates. -/
theorem symmetric_congr (e : V ≃ₗ[ℝ] W) (b : LinearMap.BilinForm ℝ V) (hb : b.IsSymm) :
    (LinearMap.BilinForm.congr e b).IsSymm :=
  ⟨fun v w => hb.eq (e.symm v) (e.symm w)⟩

/-- TeX 25. Specialize `V,W` to symmetric covariant tensor fibers and `e`
to their change of coordinates. The transported functional acts on the
transported covariant tensor by the original contraction. -/
theorem contraction_after_transport (e : V ≃ₗ[ℝ] W) (Q : V →ₗ[ℝ] ℝ) (b : V) :
    (Q.comp e.symm.toLinearMap) (e b) = Q b := by simp

/-- TeX 25, 1939, 2514–2519. For a coordinate change on stress fibers,
conjugating a fiber endomorphism transports its action. Orthogonality itself
requires the transported fiber metric. -/
theorem endomorphism_after_transport (e : V ≃ₗ[ℝ] W) (P : V →ₗ[ℝ] V) (v : V) :
    ((e.toLinearMap.comp P).comp e.symm.toLinearMap) (e v) = e (P v) := by simp

end TensorCoordinates

end CriticalEmbedding.Phase1
