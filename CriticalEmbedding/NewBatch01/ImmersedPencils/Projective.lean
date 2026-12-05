import CriticalEmbedding.NewBatch01.ImmersedPencils.Ordinary
import CriticalEmbedding.NewBatch01.Continuation.ProjectivePencil
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Immersed angular hosts for a homogeneous square pencil

The affine angular slice carries a single chart and ambient left inverse on
which the derivative floor and Haar sublevel estimates hold.
-/

noncomputable section

open Module GlobalEmbedding.Upgrade Set Filter Topology MeasureTheory Measure
open CriticalEmbedding.Coefficients.Continuation

namespace CriticalEmbedding.NewBatch01

variable {X P V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The homogeneous pencil has an immersed angular chart with both uniform estimates
on the same compact coordinate ball. -/
theorem exists_immersed_homogeneous_pencil_host_estimates {r : ℕ} (hr : 4 ≤ r)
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
          (Ψ : P → RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ H.source ∧ (H z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ H.source ∧
          (∀ w ∈ Metric.closedBall z δ, (H w).val ∈ U) ∧
          (∀ u ∈ H.source,
            AnalyticAt ℝ (fun w => (H w).val) u ∧ AnalyticAt ℝ Ψ (H u).val ∧
            (Ψ ∘ (fun w => (H w).val) =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ψ (H u).val).comp (fderiv ℝ (fun w => (H w).val) u) =
              ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ (fun w => (H w).val) u)) ∧ 0 < c ∧
          (∀ Q : QuadraticForm ℝ X, homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun v => Q (e (1,(H v).val))) w (fun _ => j.2)|) ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)), IsAddHaarMeasure μ →
            ∃ (C₀ ε : ℝ) (A : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < A ∧
              ∀ Q : QuadraticForm ℝ X, homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {w ∈ Metric.closedBall z δ | |Q (e (1, (H w).val))| ≤ t} ≤
                    ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹)) := by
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
  obtain ⟨d,U,hU,hU0,hdim,hacc,hosts⟩ := exists_immersed_square_pencil_host_estimates hr B hsquare hcorank D hD
  have he := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,Module.finrank_self] at he
  refine ⟨d,U,hU,hU0,by omega,(congrArg (fun s : Set P => (0 : P) ∈ closure s) haa).mp hacc,?_⟩
  intro x hx hxk
  obtain ⟨G, Ψ, z, δ, s, N, c, hδ, hz, hGz, hK, hsub, hguard, hreg, hc, hfloor, hμbound⟩ :=
    hosts x hx ((hk x).symm.trans hxk)
  let H := G.transHomeomorph (Homeomorph.setCongr haa)
  refine ⟨H, Ψ, z, δ, s, N, c, hδ, hz, hGz, hK, hsub, hguard, hreg, hc, ?_, ?_⟩
  · intro Q hQ w hw
    exact hfloor (Q.comp e.toLinearMap) hQ w hw
  · intro μ hμ
    obtain ⟨C₀, ε, A, hC₀, hε, hA, hbound⟩ := hμbound μ hμ
    exact ⟨C₀, ε, A, hC₀, hε, hA, fun Q hQ => hbound (Q.comp e.toLinearMap) hQ⟩

end CriticalEmbedding.NewBatch01
