import CriticalEmbedding.Installation.NativeCircleAcceleration

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleAcceleration

local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- The material covector vanishes at the origin for phi=k², yet its Hessian
-- leaves the nonzero sine-column acceleration at every positive width.
example (k : D →L[ℝ] ℝ) (e p : V) (μ : ℝ) (s : {r : ℝ // 0<r}) (v w : D) :
    let θ := nativePhase (fun y : D => k y*k y) 0 s
    hessian (circlePosition (fun _ => 1) θ (fun _ => e) (fun _ => p) μ) 0 v w =
      (-μ*((s:ℝ)*(2*k v*k w))) • p := by
  intro θ
  let φ := fun y : D => k y*k y
  have hf : ContDiff ℝ 2 φ := k.contDiff.mul k.contDiff
  have hθ : ContDiff ℝ 2 θ := by
    change ContDiff ℝ 2 (fun y : D => ((s:ℝ)⁻¹) • φ (0+(s:ℝ) • y))
    exact (hf.comp (contDiff_const.add (contDiff_id.const_smul (s:ℝ)))).const_smul _
  have hflat : fderiv ℝ (k : D → ℝ) = fun _ => k := funext (fun _ => k.fderiv)
  have hk : hessian φ 0 v w = 2*k v*k w := by
    have z := hessian_smul (k:D→ℝ) (k:D→ℝ) Set.univ isOpen_univ k.contDiff.contDiffOn
      k.contDiff.contDiffOn 0 v w (Set.mem_univ _)
    change hessian φ 0 v w = _ at z
    rw [z]
    simp [hessian,hflat,smul_eq_mul]
    ring
  have zeroD : fderiv ℝ θ 0 = 0 := by
    rw [show fderiv ℝ θ 0 = _ from fderiv_nativePhase φ 0 s 0
      (hf.differentiable (by norm_num) _)]
    simp [φ, fderiv_fun_mul k.differentiableAt k.differentiableAt]
  have dd : hessian θ 0 v w = (s:ℝ)*(2*k v*k w) := by
    have h := nativePhase_hessian φ 0 s Set.univ isOpen_univ hf.contDiffOn 0 v w (Set.mem_univ _)
    simpa only [smul_zero, add_zero,hk] using h
  have hθ0 : θ 0 = 0 := by simp [θ,nativePhase]
  have h := circle_hessian (fun _ => 1) θ (fun _ => e) (fun _ => p) μ
    Set.univ isOpen_univ contDiffOn_const hθ.contDiffOn contDiffOn_const contDiffOn_const
    0 v w (Set.mem_univ _)
  rw [h]
  simp [angularSlow,zeroD,dd,hθ0,hessian,smul_smul]

#print axioms CriticalEmbedding.Installation.NativeCircleAcceleration.hessian
#print axioms CriticalEmbedding.Installation.NativeCircleAcceleration.hessian_smul
#print axioms CriticalEmbedding.Installation.NativeCircleAcceleration.angularSlow
#print axioms CriticalEmbedding.Installation.NativeCircleAcceleration.circle_hessian
#print axioms CriticalEmbedding.Installation.NativeCircleAcceleration.nativePhase_hessian
#print axioms CriticalEmbedding.Installation.NativeCircleAcceleration.native_angularSlow
