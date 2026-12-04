import CriticalEmbedding.Coefficients.Continuation.VerticalFiberCodimension
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull

/-! Null projection of the actual pulled-back stratum at manuscript lines
1212–1230. A normal chart and the tangent fiber dimensions are supplied locally.
Neither the marked zero subset nor its projection needs to be measurable. -/

namespace CriticalEmbedding.Coefficients.Continuation

open MeasureTheory Set
open scoped ContDiff

/-- In an actual parameter-by-source chart, a normal equation for a single
stratum yields a null parameter projection whenever its vertical tangent fiber
has codimension greater than the source dimension. Operative lifts use parameter
directions alone, and leave ancillary coefficients fixed to first order. -/
theorem ancillaryIncidenceProjectionNull {p c : ℕ} {X A J F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (V : Set (A × J)) (hV : IsOpen V)
    (anc : (Fin p → ℝ) × X → A) (jet : (Fin p → ℝ) × X → J) (eqn : A × J → F)
    (ha : ContDiffOn ℝ ∞ anc U) (hj : ContDiffOn ℝ ∞ jet U) (he : ContDiffOn ℝ ∞ eqn V)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ (anc z, jet z) ∈ V ∧ eqn (anc z, jet z) = 0)
    (T : (Fin p → ℝ) × X → Submodule ℝ (A × J))
    (htangent : ∀ z ∈ R, (fderiv ℝ eqn (anc z, jet z)).ker = T z)
    (hcodim : ∀ z ∈ R, c + Module.finrank ℝ ((T z).comap (LinearMap.inr ℝ A J)) ≤
      Module.finrank ℝ J)
    (hlift : ∀ z ∈ R, ∀ u : J, ∃ v : Fin p → ℝ,
      fderiv ℝ anc z (v, 0) = 0 ∧ fderiv ℝ jet z (v, 0) = u)
    (hdim : Module.finrank ℝ X < c) :
    volume (Prod.fst '' R) = 0 := by
  let pair := fun z => (anc z, jet z)
  let W := U ∩ pair ⁻¹' V
  have hpair : ContDiffOn ℝ ∞ pair U := ha.prodMk hj
  have hW : IsOpen W := hpair.continuousOn.isOpen_inter_preimage hU hV
  let D := fun z => eqn (anc z, jet z)
  have hD : ContDiffOn ℝ ∞ D W :=
    he.comp (hpair.mono inter_subset_left) (fun _ hz => hz.2)
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzu, hzv, hzero⟩ := hrelevant z hz
  have hzw : z ∈ W := ⟨hzu, hzv⟩
  have hr := finrank_pullback_of_tangentFiberCodimension anc jet eqn z
    ((ha.contDiffAt (hU.mem_nhds hzu)).differentiableAt (by simp))
    ((hj.contDiffAt (hU.mem_nhds hzu)).differentiableAt (by simp))
    ((he.contDiffAt (hV.mem_nhds hzv)).differentiableAt (by simp))
    (T z) (htangent z hz) c (hcodim z hz) (by
      intro u
      obtain ⟨v, hva, hvj⟩ := hlift z hz u
      exact ⟨(v, 0), hva, hvj⟩)
  have hdim' : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ D z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    exact Nat.add_lt_add_left (hdim.trans_le hr) p
  obtain ⟨N, hN, hzn, _, hnull⟩ :=
    GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hW hD contDiff_fst.contDiffOn hzw hzero hdim'
  refine ⟨N, hN, hzn, measure_mono_null ?_ hnull⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, ⟨hw.2, (hrelevant w hw.1).2.2⟩, rfl⟩

#print axioms ancillaryIncidenceProjectionNull

end CriticalEmbedding.Coefficients.Continuation
