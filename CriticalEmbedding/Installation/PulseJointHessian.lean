import CriticalEmbedding.Installation.NativeShapeJetIdentity
import CriticalEmbedding.Installation.PulseStage

/-! Second derivative of a vector-valued pulse read along its material
and angular variables. Both ordered mixed Hessians are retained. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.PulseJointHessian
variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev second (f : X → V) (x v w : X) : V := fderiv ℝ (fderiv ℝ f) x v w

/-- The extra derivative of the inner map is retained even when it is
not in a tangent space annihilated by the eventual shape projection. -/
theorem second_comp (f : Y → V) (g : X → Y) (x v w : X)
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    second (f ∘ g) x v w = second f (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (second g x v w) := by
  have hf' := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hg' := (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hg0 := hg.differentiableAt (by norm_num)
  have heq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by norm_num),hg.continuousAt.eventually (hf.eventually (by norm_num))] with y hh hy
    exact fderiv_comp y (hy.differentiableAt (by norm_num)) (hh.differentiableAt (by norm_num))
  unfold second
  rw [heq.fderiv_eq,fderiv_clm_comp (c:=fun y => fderiv ℝ f (g y)) (hf'.comp x hg0) hg',fderiv_fun_comp x hf' hg0]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply]
  abel

private theorem apply_second (L : Y →L[ℝ] V) (g : X → Y) (x v w : X) (hg : ContDiffAt ℝ 2 g x) :
    L (second g x v w) = second (L ∘ g) x v w := by
  have h := second_comp (L:Y→V) g x v w L.contDiff.contDiffAt hg
  have hL : fderiv ℝ (L:Y→V) = fun _=>L := funext (fun _=>L.fderiv)
  simpa [second,hL] using h.symm

/-- Every term except the pure angular second derivative. -/
def slowHessian (u : X × ℝ → V) (θ : X → ℝ) (x v w : X) : V :=
  let z := (x,θ x)
  let k := fderiv ℝ θ x
  second u z (v,0) (w,0) +
    k w • second u z (v,0) (0,1) +
    k v • second u z (0,1) (w,0) +
    second θ x v w • fderiv ℝ u z (0,1)

theorem reading_second (u : X × ℝ → V) (θ : X → ℝ) (x v w : X)
    (hu : ContDiffAt ℝ 2 u (x,θ x)) (hθ : ContDiffAt ℝ 2 θ x) :
    second (fun y => u (y,θ y)) x v w =
      (fderiv ℝ θ x v*fderiv ℝ θ x w) • second u (x,θ x) (0,1) (0,1) + slowHessian u θ x v w := by
  let g := fun y => (y,θ y)
  have hg : ContDiffAt ℝ 2 g x := contDiffAt_id.prodMk hθ
  have first (v : X) : fderiv ℝ g x v = (v,0)+(fderiv ℝ θ x v) • (0,1) := by
    have h := ((hasFDerivAt_id x).prodMk (hθ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ g x = _ at h
    rw [h]
    simp
  have hess : second g x v w = (0,second θ x v w) := by
    apply Prod.ext
    · have h := apply_second (ContinuousLinearMap.fst ℝ X ℝ) g x v w hg
      change (second g x v w).1 = second (id:X→X) x v w at h
      have fl : fderiv ℝ (id:X→X) = fun _ => ContinuousLinearMap.id ℝ X := funext (fun y=>(hasFDerivAt_id y).fderiv)
      simpa [second,fl] using h
    · exact apply_second (ContinuousLinearMap.snd ℝ X ℝ) g x v w hg
  have h := second_comp u g x v w hu hg
  rw [first,first,hess] at h
  have split : (0,second θ x v w) = second θ x v w • ((0:X),(1:ℝ)) := by ext <;> simp
  rw [split] at h
  change second (u ∘ g) x v w = _
  rw [h]
  simp only [slowHessian,second,g,map_add,map_smul,add_apply,smul_apply,smul_add,smul_smul]
  rw [mul_comm (fderiv ℝ θ x w) (fderiv ℝ θ x v)]
  abel

/-- A pure vertical slice tests the actual joint Hessian at (0,1) twice. -/
theorem vertical_second (u : X × ℝ → V) (x : X) (t : ℝ) (hu : ContDiffAt ℝ 2 u (x,t)) :
    second u (x,t) (0,1) (0,1) = second (fun r => u (x,r)) t 1 1 := by
  let g : ℝ → X × ℝ := fun r => (x,r)
  have first : fderiv ℝ g = fun _=>ContinuousLinearMap.inr ℝ X ℝ := by
    funext r
    exact ((hasFDerivAt_const x r).prodMk (hasFDerivAt_id r)).fderiv
  have h := second_comp u g t 1 1 hu (contDiffAt_const.prodMk contDiffAt_id)
  simpa [second,first,g,Function.comp_def] using h.symm

end CriticalEmbedding.Installation.PulseJointHessian
