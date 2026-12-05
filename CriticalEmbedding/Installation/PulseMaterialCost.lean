import CriticalEmbedding.Installation.PulseMaterialHessian

/-! Full operator norm of the native normal acceleration error. The
constants measure the joint primitive in previous material units and the
physical phase in first and radius-weighted second order. -/
noncomputable section
open scoped ContDiff
namespace CriticalEmbedding.Installation.PulseMaterialCost
open PulseJointHessian PulseMaterialHessian PulsePrimitive

variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

theorem slow_le (U : E×ℝ → V) (q : E×ℝ) (δ B D : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hD : 0≤D) (k : E →L[ℝ] ℝ) (d : E →L[ℝ] E →L[ℝ] ℝ)
    (hu1 : ‖fderiv ℝ U q‖≤B) (hu2 : ‖fderiv ℝ (fderiv ℝ U) q‖≤B)
    (hk : ‖k‖≤D) (hd : ‖d‖≤δ*D) (v w : E) (hv : ‖v‖≤1) (hw : ‖w‖≤1) :
    ‖slow U q δ k d v w‖ ≤ δ*(B*(1+3*D)) := by
  have vert : ‖((0:E),(1:ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hor (p : E) (hp : ‖p‖≤1) : ‖(p,(0:ℝ))‖≤1 := by simpa [Prod.norm_def] using hp
  have hb (p u : E×ℝ) (hp : ‖p‖≤1) (hu : ‖u‖≤1) : ‖second U q p u‖≤B :=
    (((fderiv ℝ (fderiv ℝ U) q p).unit_le_opNorm u hu).trans
      ((fderiv ℝ (fderiv ℝ U) q).unit_le_opNorm p hp)).trans hu2
  have nk (p : E) (hp : ‖p‖≤1) := (k.unit_le_opNorm p hp).trans hk
  have nd := (((d v).unit_le_opNorm w hw).trans (d.unit_le_opNorm v hv)).trans hd
  have df := ((fderiv ℝ U q).unit_le_opNorm _ vert).trans hu1
  have hh : ‖δ^2 • second U q (v,0) (w,0)‖ ≤ δ*B := by
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg δ)]
    exact mul_le_mul (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ1)]) (hb _ _ (hor v hv) (hor w hw)) (norm_nonneg _) hδ
  have hm (p : E) (hp : ‖p‖≤1) (b : V) (h : ‖b‖≤B) : ‖(δ*k p) • b‖ ≤ δ*D*B := by
    rw [norm_smul,norm_mul,Real.norm_of_nonneg hδ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (nk p hp) hδ) h (norm_nonneg _) (mul_nonneg hδ hD)
  have hf : ‖d v w • fderiv ℝ U q (0,1)‖ ≤ δ*D*B := by
    rw [norm_smul]
    exact mul_le_mul nd df (norm_nonneg _) (mul_nonneg hδ hD)
  have sum {a b : V} {A C : ℝ} (ha : ‖a‖≤A) (hc : ‖b‖≤C) := (norm_add_le a b).trans (add_le_add ha hc)
  have res := sum (sum (sum hh (hm w hw _ (hb _ _ (hor v hv) vert)))
    (hm v hv _ (hb _ _ vert (hor w hw)))) hf
  rw [show δ*B+δ*D*B+δ*D*B+δ*D*B = δ*(B*(1+3*D)) by ring] at res
  exact res

/-- The current native radius s, previous radius r, and both actual fields
are quantified after the numerical class. The true Hessian is compared to
the actual angular purchase in the full bilinear operator norm. -/
theorem exists_normal_price (B D : ℝ) (hB : 0≤B) (hD : 0≤D) :
    ∃ C ≥ 0, ∀ (T : ℝ) (_ : T ≠ 0) (K : E×ℝ → V) (_ : ContDiff ℝ ∞ K) (a φ : E → ℝ)
      (_ : ContDiff ℝ ∞ a) (c : E) (s r : {t : ℝ // 0<t}) (_ : (s:ℝ) ≤ r) (y : E),
      let δ := (s:ℝ)/(r:ℝ)
      let x := c+(s:ℝ) • y
      let θ := nativePhase φ c s
      let q := (δ • y,θ y)
      let U := jointAtRadius T K a c r
      let k := fderiv ℝ φ x
      let Z := PulseStage.normalPosition T (fun p => K (c+(s:ℝ) • p.1,p.2))
        (fun z => a (c+(s:ℝ) • z)) θ
      ContDiffAt ℝ 2 φ x → Function.Periodic (fun t => K (x,t)) T →
      periodMean T (fun t => K (x,t)) = 0 →
      ‖fderiv ℝ U q‖≤B → ‖fderiv ℝ (fderiv ℝ U) q‖≤B →
      ‖k‖≤D → (r:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖≤D →
      ‖fderiv ℝ (fderiv ℝ Z) y - k.smulRight (k.smulRight (a x • K (x,θ y)))‖ ≤ δ*C := by
  refine ⟨B*(1+3*D),by positivity,?_⟩
  intro T hT K hK a φ ha c s r hs y δ x θ q U k Z hφ hp hm h1 h2 hk hd
  have hδ : 0≤δ := div_nonneg s.property.le r.property.le
  have hδ1 : δ≤1 := (div_le_one r.property).2 hs
  have d2 : ‖(s:ℝ) • fderiv ℝ (fderiv ℝ φ) x‖≤δ*D := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hδ hD)
    intro v hv
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hδ hD)
    intro w hw
    change ‖(s:ℝ) • second φ x v w‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg s.property.le]
    have hb := (((fderiv ℝ (fderiv ℝ φ) x v).unit_le_opNorm w hw.le).trans
      ((fderiv ℝ (fderiv ℝ φ) x).unit_le_opNorm v hv.le))
    calc
      _ ≤ (s:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖ := mul_le_mul_of_nonneg_left hb s.property.le
      _ = δ*((r:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖) := by rw [← mul_assoc,div_mul_cancel₀ _ r.property.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hδ
  have rhs : 0≤δ*(B*(1+3*D)) := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm rhs
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm rhs
  intro w hw
  have h := native_normal_second T hT K hK a φ ha c s r y v w hφ hp hm
  change second Z y v w = (a x*k v*k w) • K (x,θ y) + _ at h
  have e := slow_le U q δ B D hδ hδ1 hD k _ h1 h2 hk d2 v w hv.le hw.le
  change ‖second Z y v w - k v • k w • a x • K (x,θ y)‖ ≤ _
  rw [h,smul_smul,smul_smul,show (k v*k w)*a x=a x*k v*k w by ring,add_sub_cancel_left]
  exact e

end CriticalEmbedding.Installation.PulseMaterialCost
