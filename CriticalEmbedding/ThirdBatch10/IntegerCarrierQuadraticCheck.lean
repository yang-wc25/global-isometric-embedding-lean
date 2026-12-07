import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets
import CriticalEmbedding.SignedPencils.P04.QuadraticPhase
import Mathlib.Analysis.Complex.OperatorNorm

namespace CriticalEmbedding.ThirdBatch10

theorem quadratic_real_carrier_formula_and_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ)
    (hSymm : ∀ u v : E, H u v = H v u) (p : E) {d : ℝ} (hd : 0 < d) :
    let a : E → ℂ := fun x => Complex.exp (Complex.I *
      (((CriticalEmbedding.SignedPencils.P04.quadraticPhase ξ H (x - p)).re / d ^ 2 : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun x =>
      (-Complex.I * ((d ^ 2 : ℝ) : ℂ) * (a x)⁻¹) • fderiv ℝ a x
    (∀ x : E, κ x = Complex.ofRealCLM.comp (ξ + Complex.reCLM.comp (H (x - p)))) ∧
      ∀ x y : E, ‖κ x - κ y‖ ≤ ‖H‖ * dist x y
 := by
  classical
  intro a κ
  let u (x : E) : ℝ := (CriticalEmbedding.SignedPencils.P04.quadraticPhase ξ H (x - p)).re
  have hqreg : ContDiff ℝ (1 : ℕ) (CriticalEmbedding.SignedPencils.P04.quadraticPhase ξ H) :=
    (CriticalEmbedding.SignedPencils.P04.quadraticPhase_contDiff ξ H).of_le (mod_cast le_top)
  have hureg : ContDiff ℝ (1 : ℕ) u :=
    Complex.reCLM.contDiff.comp (hqreg.comp (contDiff_id.sub contDiff_const))
  have hDu (x : E) : fderiv ℝ u x = ξ + Complex.reCLM.comp (H (x - p)) := by
    have hq := (CriticalEmbedding.SignedPencils.P04.quadraticPhase_hasFDerivAt
      ξ H hSymm (x - p)).comp x ((hasFDerivAt_id x).sub_const p)
    calc
      fderiv ℝ u x = Complex.reCLM.comp
          ((Complex.ofRealCLM.comp ξ + H (x - p)).comp (ContinuousLinearMap.id ℝ E)) :=
        (Complex.reCLM.hasFDerivAt.comp x hq).fderiv
      _ = _ := by ext v; simp
  let m : Unit →₀ ℤ := Finsupp.single () 1
  have hsupp : m.support = {()} := Finsupp.support_single () one_ne_zero
  have hm : m () = 1 := Finsupp.single_eq_same
  have hd₂ : 0 < d ^ 2 := sq_pos_of_pos hd
  have hκ (x : E) : κ x = Complex.ofRealCLM.comp (ξ + Complex.reCLM.comp (H (x - p))) := by
    have hN := (normalized_carrier_fderiv_and_jet_bound m (fun _ => u) (fun _ => d ^ 2)
      hd₂ (fun _ _ => le_rfl) 0 x (fun _ _ => hureg.contDiffAt)).1
    have hcore : κ x = Complex.ofRealCLM.comp (fderiv ℝ u x) := by
      simpa only [hsupp, Finset.sum_singleton, hm, Int.cast_one, one_mul, div_self hd₂.ne', one_smul]
        using hN
    rw [hcore, hDu]
  refine ⟨hκ, ?_⟩
  intro x y
  have hsub : κ x - κ y = Complex.ofRealCLM.comp (Complex.reCLM.comp (H (x - y))) := by
    rw [hκ x, hκ y, ← ContinuousLinearMap.comp_sub, add_sub_add_left_eq_sub,
      ← ContinuousLinearMap.comp_sub, ← H.map_sub]
    rw [show (x - p) - (y - p) = x - y by abel]
  calc
    ‖κ x - κ y‖ = ‖Complex.reCLM.comp (H (x - y))‖ := by
      rw [hsub]
      exact Complex.ofRealLI.norm_toContinuousLinearMap_comp
    _ ≤ ‖Complex.reCLM‖ * ‖H (x - y)‖ := Complex.reCLM.opNorm_comp_le _
    _ = ‖H (x - y)‖ := by rw [Complex.reCLM_norm, one_mul]
    _ ≤ ‖H‖ * dist x y := by
      rw [dist_eq_norm]
      exact H.le_opNorm _

end CriticalEmbedding.ThirdBatch10
