import CriticalEmbedding.Installation.NativePhysicalShapePolar
noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation.NativeTangentialLeakageJets CriticalEmbedding.Installation.NativeCircleLeakage
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleAcceleration
open CriticalEmbedding.Installation.PolarGap
local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- An actual nonlinear old line chart and a genuine sinusoidal update.
-- The old raw Hessian is tangential and nonzero. Its projection onto
-- the new normal space is nonzero for every positive native width.
example (k : D →L[ℝ] ℝ) (v : D) (kv : k v = 1) (E e p : V)
    (hE : E≠0) (perp : inner ℝ E p=0) (hp : inner ℝ p p=1)
    (s : {t:ℝ // 0<t}) :
    let A := k.smulRight E
    let F := fun y : D => (1+k y) • A y
    let Z := circlePosition (fun _=>1) (k:D→ℝ) (fun _=>e) (fun _=>p) 1
    leakage F Z 0 s 1 0 v v ≠ 0 := by
  intro A F Z
  let a := fun y : D => (1:ℝ)+k y
  have ha : ContDiff ℝ ∞ a := contDiff_const.add k.contDiff
  have hF : ContDiff ℝ ∞ F := ha.smul A.contDiff
  have hda (x : D) : fderiv ℝ a x = k := (k.hasFDerivAt.const_add (1:ℝ)).fderiv
  have hB : fderiv ℝ F 0 = A := by
    rw [show F = fun y => a y • A y from rfl, fderiv_fun_smul (ha.differentiable (by simp) _) A.differentiableAt]
    simp [a,A.fderiv]
  have ha' : fderiv ℝ a = fun _ => k := funext hda
  have hA' : fderiv ℝ (A:D→V) = fun _ => A := funext (fun _=>A.fderiv)
  have hh := hessian_smul a (A:D→V) Set.univ isOpen_univ (ha.of_le (by simp)).contDiffOn
    A.contDiff.contDiffOn 0 v v (Set.mem_univ _)
  have hH : hessian F 0 v v = E+E := by
    change hessian (fun y => a y • A y) 0 v v = _
    rw [hh]
    simp [hessian,ha',hA',A,kv]
  have hmem : E+E ∈ LinearMap.range (fderiv ℝ F 0).toLinearMap := by
    rw [hB]
    exact ⟨v+v, by simp [A,kv,add_smul]⟩
  have ht : oldTangential F 0 v v = E+E := by
    rw [oldTangential,hH,Submodule.starProjection_eq_self_iff.mpr hmem]
  let P := nativePosition F 0 s
  let Q := P+(1*(s:ℝ)) • Z
  have hA0 : fderiv ℝ P 0 = A := by
    have h := nativePosition_fderiv F 0 s 0 (hF.differentiable (by simp) _)
    simpa only [smul_zero,zero_add,hB] using h
  have hPs : ContDiff ℝ ∞ P :=
    (((hF.comp (contDiff_const.add (contDiff_id.const_smul (s:ℝ)))).sub contDiff_const).const_smul ((s:ℝ)⁻¹))
  have hP : DifferentiableAt ℝ P 0 := hPs.differentiable (by simp) _
  have hZ : DifferentiableAt ℝ Z 0 :=
    (differentiableAt_const (-1*1:ℝ)).smul ((k.differentiableAt.cos.smul (differentiableAt_const e)).add
      (k.differentiableAt.sin.smul (differentiableAt_const p)))
  have df (w : D) : fderiv ℝ Q 0 w = k w • E + (s:ℝ) • (-(k w • p)) := by
    change fderiv ℝ (P+(1*(s:ℝ)) • Z) 0 w = _
    rw [fderiv_add hP (hZ.const_smul _),fderiv_const_smul hZ,hA0]
    change A w+(1*(s:ℝ)) • fderiv ℝ Z 0 w = _
    rw [show fderiv ℝ Z 0 w = _ from circle_velocity (fun _=>1) (k:D→ℝ) (fun _=>e) (fun _=>p) 1 0 w
      (differentiableAt_const _) k.differentiableAt (differentiableAt_const _) (differentiableAt_const _)]
    simp [A,principal,remainder,primitiveTangent,primitiveRemainder,k.fderiv]
  rw [leakage_apply]
  simp only [smul_zero,zero_add,ht,inv_one,one_smul]
  change (firstJetNormal (fderiv ℝ Q 0)).starProjection (E+E) ≠ 0
  intro hn
  rw [Submodule.starProjection_orthogonal_val,sub_eq_zero] at hn
  have hm := Submodule.starProjection_apply_mem (LinearMap.range (fderiv ℝ Q 0).toLinearMap) (E+E)
  rw [←hn] at hm
  obtain ⟨w,hw⟩ := hm
  change fderiv ℝ Q 0 w = E+E at hw
  rw [df] at hw
  have h := congrArg (fun z => inner ℝ z p) hw
  simp only [inner_add_left,real_inner_smul_left,inner_neg_left,perp,hp,mul_zero,mul_one,zero_add] at h
  have kw : k w=0 := by rcases mul_eq_zero.mp h with h0 | h0; exact False.elim (s.property.ne' h0); linarith
  simp only [kw,zero_smul,neg_zero,smul_zero,add_zero] at hw
  have hnz := congrArg (fun u : V => (1/2:ℝ) • u) hw
  rw [←two_smul ℝ E,smul_smul] at hnz
  norm_num at hnz
  exact hE hnz.symm
