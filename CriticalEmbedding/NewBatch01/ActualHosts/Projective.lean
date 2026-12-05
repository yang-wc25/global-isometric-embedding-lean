import CriticalEmbedding.NewBatch01.Continuation.PencilHostProduction
import CriticalEmbedding.NewBatch01.Continuation.ProjectivePencil
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Ordinary hosts for the original homogeneous pencil

The center operator and its affine family come from the same linear pencil.
The rank predicate and all quadratic readings below use its original angular
covectors. The normalization is in the specified projective coordinates.
-/

noncomputable section

open Module GlobalEmbedding.Upgrade Set
open CriticalEmbedding.Coefficients.Continuation

namespace CriticalEmbedding.NewBatch01

variable {X P V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- On every nearby original ordinary direction, produce the chart, its compact guard,
and a single finite jet menu before choosing a quadratic on the original covectors. -/
theorem exists_homogeneous_pencil_host_jet_floor {r : ℕ} (hr : 4 ≤ r)
    (L : X →L[ℝ] (V →L[ℝ] W)) (e : (ℝ × P) ≃L[ℝ] X)
    (hsquare : finrank ℝ V = finrank ℝ W)
    (hcorank : finrank ℝ (L (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (L (e (1,0)))).comp L)) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 5 = finrank ℝ X ∧
      (0 : P) ∈ closure {p : P | finrank ℝ (L (e (1,p))).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (L (e (1,x))).ker = 2 →
        ∃ (H : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
              {p : P // finrank ℝ (L (e (1,p))).ker = 2})
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ H.source ∧ (H z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ H.source ∧
          (∀ w ∈ Metric.closedBall z δ, (H w).val ∈ U) ∧
          AnalyticOnNhd ℝ (fun w => (H w).val) H.source ∧ 0 < c ∧
          ∀ Q : QuadraticForm ℝ X, homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun v => Q (e (1,(H v).val))) w (fun _ => j.2)| := by
  let B : V →L[ℝ] W := L (e (1,0))
  let D := (L.comp e.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ ℝ P)
  let T : X →L[ℝ] (B.ker →L[ℝ] B.rangeᗮ) := (rankQNormalBlock B).comp L
  have hrad : T (e (1,0)) = 0 := rankQBlockD_self B
  have htan := surjective_affine_tangent_of_radial_zero (X := X) (P := P)
    (Y := B.ker →L[ℝ] B.rangeᗮ) e T hn hrad
  have hD : Function.Surjective ((rankQNormalBlock B).comp D) := by
    intro M
    obtain ⟨p,hp⟩ := htan M
    exact ⟨p,hp⟩
  have hparam (p : P) : L (e (1,p)) = B + D p := by
    have hp : ((1 : ℝ),p) = (1,0) + (0,p) := by simp
    calc
      _ = L (e ((1,0) + (0,p))) := congrArg (fun z => L (e z)) hp
      _ = L (e (1,0)) + L (e (0,p)) := by rw [map_add,map_add]
      _ = _ := rfl
  have hk (p : P) : finrank ℝ (L (e (1,p))).ker = finrank ℝ (B + D p).ker :=
    congrArg (fun A : V →L[ℝ] W => finrank ℝ A.ker) (hparam p)
  let A := {p : P | finrank ℝ (B + D p).ker = 2}
  let A' := {p : P | finrank ℝ (L (e (1,p))).ker = 2}
  have haa : A = A' := by
    ext p
    change (finrank ℝ (B + D p).ker = 2) ↔ finrank ℝ (L (e (1,p))).ker = 2
    exact ⟨fun hp => (hk p).trans hp,fun hp => (hk p).symm.trans hp⟩
  obtain ⟨d,U,hU,hU0,hdim,hacc,hosts⟩ := exists_square_pencil_host_jet_floor hr B hsquare hcorank D hD
  have he := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at he
  refine ⟨d,U,hU,hU0,by omega,(congrArg (fun s : Set P => (0 : P) ∈ closure s) haa).mp hacc,?_⟩
  intro x hx hxk
  obtain ⟨G,z,δ,s,N,c,hδ,hz,hGz,hK,hsub,hguard,han,hc,hfloor⟩ :=
    hosts x hx ((hk x).symm.trans hxk)
  let H := G.transHomeomorph (Homeomorph.setCongr haa)
  refine ⟨H,z,δ,s,N,c,hδ,hz,hGz,hK,hsub,hguard,han,hc,?_⟩
  intro Q hQ w hw
  exact hfloor (Q.comp e.toLinearMap) hQ w hw

end CriticalEmbedding.NewBatch01
