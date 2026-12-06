import CriticalEmbedding.Installation.NativeCircleShapeStep

/-! # The ordinary pointwise shape update at the two actual material widths -/

noncomputable section
open Filter GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.NativeCircleAcceleration CriticalEmbedding.Installation.NativeCircleLeakage
open CriticalEmbedding.Installation.NativeCircleShapeStep CriticalEmbedding.Installation.PolarGap

namespace CriticalEmbedding.Installation.NativePhysicalCircleShape

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem applied {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : D →L[ℝ] G)
    (v : D) (hv : ‖v‖ ≤ 1) : ‖f v‖ ≤ ‖f‖ :=
  (f.le_opNorm v).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_one _))

private theorem hessian_norm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : D → G) (x v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖hessian f x v w‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h := (applied (fderiv ℝ (fderiv ℝ f) x v) w hw).trans (applied (fderiv ℝ (fderiv ℝ f) x) v hv)
  exact h.trans_eq (((norm_iteratedFDeriv_one (𝕜:=ℝ) (fderiv ℝ f)).symm).trans
    (norm_iteratedFDeriv_fderiv (n:=1)))

/-- The very same previous-width 2-jet, measured at the material point,
controls the two native velocity slots and the two-slot native Hessian. -/
theorem native_column_bounds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : D → G) (c x v w : D) (s r : {b : ℝ // 0<b}) (hs : (s:ℝ) ≤ r) (U : ℝ)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (B : WeightedJetBound 2 r {c+(s:ℝ) • x} f U) :
    let g := fun y : D => f (c+(s:ℝ) • y)
    let t := (s:ℝ)/(r:ℝ)
    ‖g x‖ ≤ U ∧ (∀ u ∈ ({v,w}:Set D), ‖fderiv ℝ g x u‖ ≤ t*U) ∧ ‖hessian g x v w‖ ≤ t*U := by
  intro g t
  have hp := previous_width_positiveJets 1 {x} f c s r hs U B.1 (fun j hj y hy => by
    have eq : y = x := Set.mem_singleton_iff.mp hy
    exact eq ▸ B.2 (j+1) (by omega) _ (Set.mem_singleton _))
  have hp1 := hp.2 0 (by decide) x (Set.mem_singleton _)
  have hp2 := hp.2 1 (by decide) x (Set.mem_singleton _)
  change ‖iteratedFDeriv ℝ 1 g x‖ ≤ t*U at hp1
  have hd : ‖fderiv ℝ g x‖ ≤ t*U := by simpa only [norm_iteratedFDeriv_one] using hp1
  refine ⟨?_,?_,(hessian_norm g x v w hv hw).trans hp2⟩
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using B.2 0 (by decide) _ (Set.mem_singleton _)
  · intro u hu
    rcases (Set.mem_insert_iff.mp hu) with eq | eq
    · exact (applied _ u (eq ▸ hv)).trans hd
    · exact (applied _ u (Set.mem_singleton_iff.mp eq ▸ hw)).trans hd

/-- All radius and phase dependences in the radial shape update come from
physical derivatives and the actual affine chart. The old physical tangential
Hessian has its own previous-width allowance. -/
theorem physical_circle_shape (F : D → V) (a φ : D → ℝ) (e p : D → V)
    (c x v w : D) (s r : {b : ℝ // 0<b}) (hs : (s:ℝ) ≤ r) (Ω O : Set D)
    (hΩ : IsOpen Ω) (hO : IsOpen O) (hx : x ∈ O) (hwO : ∀ y ∈ O, c+(s:ℝ) • y ∈ Ω)
    (hF : ContDiffOn ℝ 2 F Ω) (ha : ContDiffOn ℝ 2 a Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (he : ContDiffOn ℝ 2 e Ω) (hp : ContDiffOn ℝ 2 p Ω) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (L b R H old U A : ℝ) (hL : 0 < L) (hb : 0 < b) (hR : 0 ≤ R) (M : V) :
    let point := fun y : D => c+(s:ℝ) • y
    let z := point x
    let μ := L*(s:ℝ)
    let t := (s:ℝ)/(r:ℝ)
    let P := nativePosition F c s
    let θ := nativePhase φ c s
    let aₙ := a ∘ point
    let eₙ := e ∘ point
    let pₙ := p ∘ point
    let Z := circlePosition aₙ θ eₙ pₙ μ
    let K := firstJetNormal (fderiv ℝ P x)
    let N := firstJetNormal (fderiv ℝ (P+Z) x)
    let B := (μ*a z*fderiv ℝ φ z v*fderiv ℝ φ z w) • primitiveCircle (θ x) (e z) (p z)
    (∀ u, b*‖u‖ ≤ ‖fderiv ℝ F z u‖) →
    ‖fderiv ℝ (circlePosition aₙ θ eₙ pₙ 1) x‖ ≤ R → μ*R ≤ b/6 →
    (r:ℝ)*‖oldTangential F z v w‖ ≤ H →
    M ∈ K → e z ∈ K → p z ∈ K → ‖oldProjected P x v w-M‖ ≤ μ*old → ‖M‖ ≤ μ*A →
    WeightedJetBound 2 r {z} a U → WeightedJetBound 2 r {z} e U → WeightedJetBound 2 r {z} p U →
    ‖fderiv ℝ φ z‖ ≤ U → (r:ℝ)*‖iteratedFDeriv ℝ 2 φ z‖ ≤ U →
    ∃ (hclose : ‖N.starProjection-K.starProjection‖ < 1) (hmem : M+B ∈ K),
      ‖oldProjected (P+Z) x v w - (actualNormalPolarEquiv N K hclose ⟨M+B,hmem⟩ : V)‖ / μ ≤
        (3/b)*R*H*t+old+(10*U^3+8*U^2)*t+(4/b)*R*(A+2*U^4)*μ := by
  intro point z μ t P θ aₙ eₙ pₙ Z K N B floor vel small hT hM hE hQ hOld hSize ba be bp dk ddk
  have az := native_column_bounds a c x v w s r hs U hv hw ba
  have ez := native_column_bounds e c x v w s r hs U hv hw be
  have pz := native_column_bounds p c x v w s r hs U hv hw bp
  dsimp only at az ez pz
  have hpt : ContDiffOn ℝ 2 point O := (contDiff_const.add (contDiff_id.const_smul (s:ℝ))).contDiffOn
  have hθ : ContDiffOn ℝ 2 θ O := (hφ.comp hpt hwO).const_smul ((s:ℝ)⁻¹)
  have hzO := hwO x hx
  have kd : fderiv ℝ θ x = fderiv ℝ φ z := fderiv_nativePhase φ c s x
    ((hφ.contDiffAt (hΩ.mem_nhds hzO)).differentiableAt (by norm_num))
  have dθ u (hu : u ∈ ({v,w}:Set D)) : |fderiv ℝ θ x u| ≤ U := by
    have un : ‖u‖ ≤ 1 := by
      rcases Set.mem_insert_iff.mp hu with eq | eq
      · exact eq ▸ hv
      · exact Set.mem_singleton_iff.mp eq ▸ hw
    rw [kd]
    simpa only [Real.norm_eq_abs] using (applied (fderiv ℝ φ z) u un).trans dk
  have ddθ : |hessian θ x v w| ≤ t*U := by
    rw [show hessian θ x v w = _ from nativePhase_hessian φ c s Ω hΩ hφ x v w hzO,
      abs_mul, abs_of_pos s.property]
    have h₂ : |hessian φ z v w| ≤ ‖iteratedFDeriv ℝ 2 φ z‖ := hessian_norm φ z v w hv hw
    calc
      _ ≤ (s:ℝ)*‖iteratedFDeriv ℝ 2 φ z‖ := mul_le_mul_of_nonneg_left h₂ s.property.le
      _ = t*((r:ℝ)*‖iteratedFDeriv ℝ 2 φ z‖) := by dsimp only [t]; field_simp [r.property.ne']
      _ ≤ t*U := mul_le_mul_of_nonneg_left ddk (div_nonneg s.property.le r.property.le)
  have out := physical_radial_shape_step F c s r hs Ω hΩ hF x v w hzO aₙ θ eₙ pₙ O hO hx hwO
    (ha.comp hpt hwO) hθ (he.comp hpt hwO) (hp.comp hpt hwO) L b R H old U A hL hb hR M
    floor vel small hT hM hE hQ hOld hSize az.1 ez.1 pz.1 az.2.1 ez.2.1 pz.2.1
    az.2.2 ez.2.2 pz.2.2 dθ ddθ
  rw [kd] at out
  exact out

end CriticalEmbedding.Installation.NativePhysicalCircleShape
