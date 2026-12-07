import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Installation.FourPartMeanInitialGraph

open Bundle Manifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.SlowDebit
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Stress

noncomputable section

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "RawCol" m:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin m))

/-- Decode the four energy coordinates into the physical cosine and sine acceleration pairs. -/
private theorem weighted_four_columns {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : Fin 4 → V) :
    (∑ k : Fin 2,
      (‖(Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v (![0, 2] k)‖ ^ 2 +
       ‖(Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v (![1, 3] k)‖ ^ 2) /
        (TerminalFourierData.harmonicOrder k : ℝ) ^ 2) = 2 * ∑ a : Fin 4, ‖v a‖ ^ 2 := by
  norm_num [Fin.sum_univ_succ, TerminalFourierData.harmonicOrder, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring

/-- Every raw parameter and every reading of the old pulse give the same installed H5 data
as the prescribed seed. With the elected row separation they give the same physical mean
on both tangent arguments of the already selected initial graph. -/
theorem referenceNormalSprayGlobalFamily_preserves_fourier_install
    {n : ℕ} {M Pulse Res P O Ax Mode Site : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [Fintype P]
    (fRef : M → EuclideanSpace ℝ (Fin (2 * n - 1)))
    (T : TerminalFourierData P Res Mode M (fun x ↦ normalSpace
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef x))
    (D : FourPartData O Res Ax Mode Site M)
    (R χ : Res → M × Pulse → ℝ)
    (A : Res → M × Pulse → RawCol (2 * n - 1))
    (hn : ∀ y i v, A i y v ∈ normalSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef y.1)
    (hR : ∀ i y, 0 < R i y)
    (hseed : ∀ i y, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2)
    (hpaid : ∀ i (y : M × Pulse), (T.install D).residualEnergy i y.1 = R i y ^ 2) :
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      fRef (Prod.fst : M × Pulse → M) R χ A
    ∃ hΩ : ∀ ρ y i v, Ω ρ y i v ∈ normalSpace
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef y.1,
      ∀ (ρ : Res → RawCol (2 * n - 1)) (d : M → Pulse),
        let v := fun (i : Res) (x : M) (a : Fin 4) ↦
          (⟨Ω ρ (x, d x) i (EuclideanSpace.single a 1), hΩ ρ (x, d x) i _⟩ :
            normalSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef x)
        let C := fun i x (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v i x (![0, 2] k)
        let B := fun i x (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) • v i x (![1, 3] k)
        let T' := { T with cosAccel := C, sinAccel := B }
        T.PreservesEnergy C B ∧ T'.install D = T.install D ∧
          (T.RowSeparation D → ∀ a x (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
            T'.meanValue D a x v w = T.meanValue D a x v w) := by
  intro Ω
  have hev (ρ : Res → RawCol (2 * n - 1)) (y : M × Pulse) (i : Res) (v : D₄) :
      Ω ρ y i v = referenceNormalSphereSpray (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1 y v := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) v
  have hΩ (ρ : Res → RawCol (2 * n - 1)) (y : M × Pulse) (i : Res) (v : D₄) :
      Ω ρ y i v ∈ normalSpace (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) fRef y.1 := by
    rw [hev]
    exact referenceNormalSphereSpray_normal (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1 y (hn y i) v
  refine ⟨hΩ, ?_⟩
  intro ρ d v C B T'
  have he : T.PreservesEnergy C B := by
    intro i x
    have hsum : (∑ k : Fin 4, ‖v i x k‖ ^ 2) = R i (x, d x) ^ 2 := by
      change (∑ k : Fin 4, ‖Ω ρ (x, d x) i (EuclideanSpace.single k 1)‖ ^ 2) = _
      simp only [hev]
      exact referenceNormalSphereSpray_energy (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        fRef Prod.fst (R i) (χ i) (A i) (ρ i) 1 (x, d x) (hR i _) (hseed i _)
    have hbase := hpaid i (x, d x)
    change (1/2 : ℝ) * (∑ k : Fin 2,
      (‖T.cosAccel i x k‖ ^ 2 + ‖T.sinAccel i x k‖ ^ 2) /
        (TerminalFourierData.harmonicOrder k : ℝ) ^ 2) = R i (x, d x) ^ 2 at hbase
    exact (weighted_four_columns (v i x)).trans (by rw [hsum, ← hbase]; ring)
  exact ⟨he, T.install_eq_of_preserved_energy D C B he,
    fun hs a x v w ↦ T.meanValue_eq_of_preserved_energy D hs C B he a x v w⟩

end

end CriticalEmbedding.Stress
