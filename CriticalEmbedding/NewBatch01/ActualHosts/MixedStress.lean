import CriticalEmbedding.NewBatch01.ActualHosts.Projective
import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil

/-!
# Ordinary hosts for the actual mixed-stress pencil at a fixed material mark

The target subtypes use the existing mixed contraction. The chart sends every
test back to the original angular covectors and retains the closed-ball guard.
-/

noncomputable section

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade Set
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation

namespace CriticalEmbedding.NewBatch01

variable {V S W P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Produce actual corank-two angular hosts, including their ambient dimension and their
uniform finite jet test for the normalized quadratics on the original angular covectors. -/
theorem exists_physical_mixed_stress_host_jet_floor {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 5 = finrank ℝ V ∧
      (0 : P) ∈ closure {p : P | finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (e (1,x))).ker = 2 →
        ∃ (H : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
              {p : P // finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2})
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ H.source ∧ (H z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ H.source ∧
          (∀ w ∈ Metric.closedBall z δ, (H w).val ∈ U) ∧
          AnalyticOnNhd ℝ (fun w => (H w).val) H.source ∧ 0 < c ∧
          ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun v => Q (e (1,(H v).val))) w (fun _ => j.2)| := by
  let dualEquiv : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
  have hdual : finrank ℝ (StrongDual ℝ V) = finrank ℝ V :=
    dualEquiv.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hc : finrank ℝ C.range = finrank ℝ W := by
    rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr hC, finrank_top]
  have hnull := C.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S at hnull
  have hsquare : finrank ℝ (StrongDual ℝ V) = finrank ℝ C.ker := by omega
  have hk (ξ : StrongDual ℝ V) :
      finrank ℝ (mixedStressRieszPencil j C ξ).ker = finrank ℝ (mixedStressPencil j C ξ).ker :=
    congrArg (fun K : Submodule ℝ (StrongDual ℝ V) => finrank ℝ K) (mixedStressRieszPencil_ker j C ξ)
  let A := {p : P | finrank ℝ (mixedStressRieszPencil j C (e (1,p))).ker = 2}
  let A' := {p : P | finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2}
  have haa : A = A' := by
    ext p
    change (finrank ℝ (mixedStressRieszPencil j C (e (1,p))).ker = 2) ↔
      finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2
    exact ⟨fun hp => (hk _).symm.trans hp,fun hp => (hk _).trans hp⟩
  obtain ⟨d,U,hU,hU0,hsize,hacc,hosts⟩ := exists_homogeneous_pencil_host_jet_floor hr
    (mixedStressRieszPencil j C) e hsquare ((hk _).trans hrank) hn
  refine ⟨d,U,hU,hU0,hsize.trans hdual,
    (congrArg (fun s : Set P => (0 : P) ∈ closure s) haa).mp hacc,?_⟩
  intro x hx hxk
  obtain ⟨G,z,δ,s,N,c,hδ,hz,hGz,hK,hsub,hguard,han,hpos,hfloor⟩ :=
    hosts x hx ((hk _).trans hxk)
  let H := G.transHomeomorph (Homeomorph.setCongr haa)
  exact ⟨H,z,δ,s,N,c,hδ,hz,hGz,hK,hsub,hguard,han,hpos,hfloor⟩

end CriticalEmbedding.NewBatch01
