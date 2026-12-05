import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil
import CriticalEmbedding.NewBatch01.SchurNormalTransport.Transport
import CriticalEmbedding.Stress.KernelSurjectivityPersistence

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 Module Set Filter Topology

namespace CriticalEmbedding.NewBatch01

set_option maxSynthPendingDepth 4 in
/-- The same neighborhood works for every later angular anchor. Its recentered Schur
equation has onto vertical derivative and reads the local physical corank stratum. -/
theorem exists_mixedStress_recentered_schur_neighborhood
    {V S Y E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j C (e (1, 0)))).comp
        (mixedStressRieszPencil j C))) :
    let A := fun θ : E => mixedStressRieszPencil j C (e (1, θ))
    let κ := fun θ : E => finrank ℝ (mixedStressPencil j C (e (1, θ))).ker
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ ∀ θ ∈ U,
      let Rθ := fun y : E => rankQSchur (A θ) (A y)
      Function.Surjective (fderiv ℝ Rθ θ) ∧
        ∀ᶠ y in 𝓝 θ, (Rθ y = 0 ↔ κ y = κ θ) := by
  intro A κ
  let L := mixedStressRieszPencil j C
  let D := (L.comp e.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hparam (y : E) : A y = A 0 + D y := by
    change L (e (1, y)) = L (e (1, 0)) + L (e (0, y))
    rw [← map_add, ← map_add]
    simp
  have hA (y : E) : HasFDerivAt A D y := by
    have haff : HasFDerivAt (fun t : E => A 0 + D t) D y := D.hasFDerivAt.const_add (A 0)
    exact haff.congr_of_eventuallyEq (show A =ᶠ[𝓝 y] (fun t : E => A 0 + D t) from
      Eventually.of_forall hparam)
  let T := (rankQNormalBlock (A 0)).comp L
  have hrad : T (e (1, 0)) = 0 := rankQBlockD_self (A 0)
  have hD : Function.Surjective ((rankQNormalBlock (A 0)).comp D) :=
    surjective_affine_tangent_of_radial_zero e T hn hrad
  have hs : IsOpen {f : E →L[ℝ] ((A 0).ker →L[ℝ] (A 0).rangeᗮ) | Function.Surjective f} :=
    CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have hcont : ContinuousAt
      (fun y : E => (fderiv ℝ (rankQSchur (A 0)) (A y)).comp D) 0 :=
    ((rankQSchur_continuousAt_fderiv (A 0)).comp (hA 0).continuousAt).clm_comp continuousAt_const
  have hbase : Function.Surjective ((fderiv ℝ (rankQSchur (A 0)) (A 0)).comp D) := by
    rw [rankQSchur_fderiv_self]
    exact hD
  have hpivot : ∀ᶠ y in 𝓝 (0 : E), (rankQBlockA (A 0) (A y)).IsInvertible :=
    (hA 0).continuousAt (rankQBlockA_eventually_isInvertible (A 0))
  have hsurj : ∀ᶠ y in 𝓝 (0 : E),
      Function.Surjective ((fderiv ℝ (rankQSchur (A 0)) (A y)).comp D) :=
    hcont (hs.mem_nhds hbase)
  have hnear := hpivot.and hsurj
  obtain ⟨U, hUsub, hU, hU0⟩ := mem_nhds_iff.mp hnear
  refine ⟨U, hU, hU0, ?_⟩
  intro θ hθ Rθ
  have hθ' : (rankQBlockA (A 0) (A θ)).IsInvertible ∧
      Function.Surjective ((fderiv ℝ (rankQSchur (A 0)) (A θ)).comp D) := hUsub hθ
  have hnormal := surjective_normalBlock_comp_of_surjective_schur_fderiv_comp
    (A 0) (A θ) D hθ'.1 hθ'.2
  constructor
  · have hd : HasFDerivAt Rθ ((rankQNormalBlock (A θ)).comp D) θ :=
      (rankQSchur_hasFDerivAt_self (A θ)).comp θ (hA θ)
    rwa [hd.fderiv]
  · have hker (y : E) : finrank ℝ (A y).ker = κ y :=
      congrArg (fun K : Submodule ℝ (StrongDual ℝ V) => finrank ℝ K)
        (mixedStressRieszPencil_ker j C (e (1, y)))
    filter_upwards [(hA θ).continuousAt (rankQBlockA_eventually_isInvertible (A θ))] with y hy
    change rankQSchur (A θ) (A y) = 0 ↔ κ y = κ θ
    rw [rankQSchur_eq_zero_iff_rank (A θ) (A y) hy, ← hker y, ← hker θ]
    have hy' := (A y).toLinearMap.finrank_range_add_finrank_ker
    have hθ'' := (A θ).toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ (A y).range + finrank ℝ (A y).ker = _ at hy'
    change finrank ℝ (A θ).range + finrank ℝ (A θ).ker = _ at hθ''
    omega

end CriticalEmbedding.NewBatch01
