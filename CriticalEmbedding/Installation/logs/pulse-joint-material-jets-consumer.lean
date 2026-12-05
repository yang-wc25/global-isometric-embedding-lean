import CriticalEmbedding.Installation.PulseJointMaterialJets
noncomputable section
open scoped ContDiff
open CriticalEmbedding.Installation
open PulseJointMaterialJets PulseMaterialHessian
local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 2)

-- One actual weak window, arbitrary angular reading and radius. All
-- material derivatives vanish while the angular derivatives need not.
example (J : ℕ) (R : ℝ) : ∃ H>0, ∀ (u v:V) (a:ℝ) (c:X) (r:{t:ℝ//0<t}) (q:X×ℝ),
    ‖(u,(fun _:Fin 1 => (1:ℝ)),(fun _:Fin 1 => v),a)‖ ≤ R →
    ∀ j≤J, ‖iteratedFDeriv ℝ j (jointAtRadius (2*Real.pi)
      (fun z:X×ℝ => PulseWindowAcceleration.acceleration u (fun _:Fin 1=>1) (fun _=>v) z.2)
      (fun _=>a) c r) q‖≤H := by
  obtain ⟨H,hH,price⟩ := exists_joint_material_budget (n:=1) (N:=2) (m:=1) J R
  refine ⟨H,hH,?_⟩
  intro u v a c r q hu
  let b := (u,(fun _:Fin 1 => (1:ℝ)),(fun _:Fin 1 => (1:ℝ) • v),a)
  have bR : ‖b‖≤R := by simpa only [b,one_smul] using hu
  have hR := (norm_nonneg b).trans bR
  apply price (fun _=>u) (fun _ _=>1) (fun _ _=>v) (fun _=>a) c r q contDiffAt_const
  intro i hi
  by_cases h : i=0
  · subst i
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using bR
  · change (r:ℝ)^i * ‖iteratedFDeriv ℝ i (fun _:X=>b) _‖ ≤ R
    simpa only [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero,mul_zero] using hR

#print axioms CriticalEmbedding.Installation.PulseJointMaterialJets.exists_joint_material_budget
