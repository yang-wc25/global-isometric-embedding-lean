import CriticalEmbedding.Installation.PulseMaterialCost

/-! The normal acceleration estimate uses only local material regularity.
A fixed angular slice is smooth for the whole circle and is integrated
literally, regardless of the availability of a global material extension. -/
noncomputable section
open scoped ContDiff
namespace CriticalEmbedding.Installation.PulseLocalMaterialCost
open PulseJointHessian PulseMaterialCost PulseMaterialHessian PulseAcceleration PulsePrimitive

variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

theorem vertical_slice (U : E×ℝ → V) (z : E) (t T A : ℝ) (hT : T≠0) (K : ℝ→V)
    (hu : ContDiffAt ℝ 2 U (z,t)) (hk : ContDiff ℝ ∞ K)
    (h : ∀ b, U (z,b) = A • twicePrimitive T K b)
    (hp : Function.Periodic K T) (hm : periodMean T K=0) :
    second U (z,t) (0,1) (0,1) = A • K t := by
  let K' : E×ℝ → V := K ∘ Prod.snd
  let a : E→ℝ := fun _=>A
  have hK' : ContDiff ℝ ∞ K' := hk.comp contDiff_snd
  have hU' := weighted_contDiff T hT K' hK' a contDiff_const
  have he : (fun b => U (z,b)) = fun b => weighted T K' a (z,b) := funext h
  rw [vertical_second U z t hu,he,← vertical_second (weighted T K' a) z t ((hU'.of_le (by simp)).contDiffAt)]
  exact vertical_acceleration T hT K' hK' a contDiff_const z t hp hm

/-- A single old point and a single angular slice suffice for this
full-operator price. Material derivatives are local joint derivatives in
the previous-radius units; the phase uses its physical weighted jets. -/
theorem local_normal_price (T : ℝ) (hT : T≠0) (K : E×ℝ → V) (a φ : E → ℝ)
    (c : E) (s r : {t:ℝ // 0<t}) (hsr : (s:ℝ)≤r) (y : E) (B D : ℝ) (hB : 0≤B) (hD : 0≤D) :
    let δ := (s:ℝ)/(r:ℝ)
    let x := c+(s:ℝ) • y
    let θ := nativePhase φ c s
    let q := (δ • y,θ y)
    let U := jointAtRadius T K a c r
    let k := fderiv ℝ φ x
    let Z := PulseStage.normalPosition T (fun p => K (c+(s:ℝ) • p.1,p.2))
      (fun z => a (c+(s:ℝ) • z)) θ
    ContDiffAt ℝ 2 U q → ContDiff ℝ ∞ (fun t=>K (x,t)) → ContDiffAt ℝ 2 φ x →
    Function.Periodic (fun t=>K (x,t)) T → periodMean T (fun t=>K (x,t))=0 →
    ‖fderiv ℝ U q‖≤B → ‖fderiv ℝ (fderiv ℝ U) q‖≤B →
    ‖k‖≤D → (r:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖≤D →
    ‖fderiv ℝ (fderiv ℝ Z) y-k.smulRight (k.smulRight (a x • K (x,θ y)))‖ ≤ δ*(B*(1+3*D)) := by
  intro δ x θ q U k Z hU hK hφ hp hm h1 h2 hk hd
  have hδ : 0≤δ := div_nonneg s.property.le r.property.le
  have hδ1 : δ≤1 := (div_le_one r.property).2 hsr
  have rs : (r:ℝ)*δ = s := by dsimp [δ]; field_simp [r.property.ne']
  have zoom (z : E) : c+(r:ℝ) • δ • z = c+(s:ℝ) • z := by rw [smul_smul,rs]
  have hZ : (fun z => U (δ • z,θ z)) = Z := by
    funext z
    simp only [U,Z,jointAtRadius,weighted,PulseStage.normalPosition,PulseStage.profile,zoom]
  have hθ : ContDiffAt ℝ 2 θ y := (hφ.comp y (contDiffAt_const.add (contDiffAt_id.const_smul _))).const_smul _
  have d1θ : fderiv ℝ θ y = k := fderiv_nativePhase φ c s y (hφ.differentiableAt (by norm_num))
  have d2θ (v w : E) : second θ y v w = (s:ℝ) • second φ x v w := by
    have h := congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ => B ![v,w])
      (iteratedFDeriv_nativePhase_succ φ c s 1 y hφ)
    simpa [second,θ,x,iteratedFDeriv_two_apply] using h
  have hD2 : ‖fderiv ℝ (fderiv ℝ θ) y‖≤δ*D := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hδ hD)
    intro v hv
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hδ hD)
    intro w hw
    change ‖second θ y v w‖≤_
    rw [d2θ,norm_smul,Real.norm_of_nonneg s.property.le]
    have bh := (((fderiv ℝ (fderiv ℝ φ) x v).unit_le_opNorm w hw.le).trans
      ((fderiv ℝ (fderiv ℝ φ) x).unit_le_opNorm v hv.le))
    calc
      _ ≤ (s:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖ := mul_le_mul_of_nonneg_left bh s.property.le
      _ = δ*((r:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖) := by rw [← mul_assoc,mul_comm δ (r:ℝ),rs]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hδ
  have vv := vertical_slice U (δ • y) (θ y) T (a x) hT (fun t=>K (x,t)) hU hK
    (fun b=>by simp only [U,jointAtRadius,weighted,PulseStage.profile,zoom,x]) hp hm
  have rhs : 0≤δ*(B*(1+3*D)) := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm rhs
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm rhs
  intro w hw
  have he := dilated_reading U θ δ y v w hU hθ
  rw [hZ,d1θ,vv] at he
  change ‖second Z y v w-k v • k w • a x • K (x,θ y)‖ ≤ _
  rw [he,smul_smul (k v) (k w) _,add_sub_cancel_left]
  exact slow_le U q δ B D hδ hδ1 hD k _ h1 h2 hk hD2 v w hv.le hw.le

end CriticalEmbedding.Installation.PulseLocalMaterialCost
