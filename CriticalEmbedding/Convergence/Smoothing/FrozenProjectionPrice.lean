import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! Uniform derivative prices for actual right inverses and normal projections. -/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Set Function Bundle Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.FirstJetClass
  CriticalEmbedding.Installation.NativeAccelerationJets GlobalEmbedding.NormalPolar

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- The actual weighted right inverse and all its derivatives with respect
to the entire shape operator at this point. -/
def FullMetricRowJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  Surjective F ∧ Function.RightInverse (metricRowRightInverse metric F) F ∧
  ‖metricRowRightInverse metric F‖≤price ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (metricRowRightInverse metric : (S₁→L[ℝ] N₁)→N₁→L[ℝ] S₁) F‖≤price

theorem norm_material_dilated_jet {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (x : X) (v : {s : ℝ // 0<s}) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun t : X => f (x + (v:ℝ) • t)) 0‖ =
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖ := by
  have eq := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f x
    (T:=(v:ℝ)⁻¹) (inv_ne_zero v.property.ne') k (0:X)
  simpa only [inv_inv,smul_zero,add_zero,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg v.property.le k)] using congrArg norm eq

theorem bounded_material_dilated_jet {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) {B : Set X} {x : X} (obs : x ∈ B) {v : {s : ℝ // 0<s}} {J : ℕ} {A : ℝ}
    (jets : WeightedJetBound J v B f A) (l : ℕ) (hl : l ≤ J) :
    ‖iteratedFDeriv ℝ l (fun t : X => f (x + (v:ℝ) • t)) 0‖ ≤ A :=
  (norm_material_dilated_jet f x v l).trans_le (jets.2 l hl x obs)

/-- The first-jet coercivity and the weighted price of the *actual first
derivative* buy the normal projector before either the width or the frozen
normal frame is chosen. The samples need not be open. -/
theorem exists_weighted_frozen_projection_price (n₁ p₁ J : ℕ) (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    ∃ C>0,∀ (v : {s:ℝ // 0<s}) (Ω B : Set (E n₁)) (opened : IsOpen Ω) (inside : B⊆Ω)
      (F : E n₁ → E p₁), ContDiffOn ℝ ∞ F Ω →
      (∀ z∈Ω,Injective (fderiv ℝ F z)) →
      (∀ z∈B,∀ t:E n₁,a*‖t‖≤‖fderiv ℝ F z t‖) →
      WeightedJetBound J v B (fderiv ℝ F) P →
      JetBudget J v Ω B (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection) C := by
  classical
  let proj := fun A : E n₁ →L[ℝ] E p₁ => (firstJetNormal A).starProjection
  let family : Set (E n₁ →L[ℝ] E p₁) := firstJets P a
  have compact : IsCompact family := isCompact_firstJets P a
  have each (k : ℕ) : ∃ C>0,∀ A∈family,‖iteratedFDeriv ℝ k proj A‖ ≤ C := by
    have continuous : ContinuousOn (iteratedFDeriv ℝ k proj) family := by
      intro A haA
      exact ((UniformPolar.contDiffAt_normalProjection A a ha haA.2).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    obtain ⟨C,bound⟩ := compact.exists_bound_of_continuousOn continuous
    exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun A h => (bound A h).trans (le_max_left _ _)⟩
  choose c positive bound using each
  let total := ∑ i ∈ Finset.range (J+1),c i
  have term {i : ℕ} (hi : i ≤ J) : c i ≤ total :=
    Finset.single_le_sum (fun i _ => (positive i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have ht : 0<total := (positive 0).trans_le (term (Nat.zero_le J))
  let H := 1+P
  have hH : 1≤H := le_add_of_nonneg_right hP
  have hH₀ : 0<H := zero_lt_one.trans_le hH
  refine ⟨(J.factorial:ℝ)*total*H^J,by positivity,?_⟩
  intro v Ω B opened inside F sF inject lower budget
  let A := fderiv ℝ F
  have smooth : ContDiffOn ℝ ∞ A Ω := sF.fderiv_of_isOpen opened (m:=∞) (by simp)
  have sProj : ContDiffOn ℝ ∞ (proj ∘ A) Ω := smooth_normed_frame_normal_projection A smooth inject
  refine ⟨sProj.of_le (by simp),by positivity,?_⟩
  intro k hk x hx
  have xΩ := inside hx
  have atA : A x ∈ family := ⟨by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using budget.2 0 (Nat.zero_le J) x hx, lower x hx⟩
  let φ := fun t : E n₁ => x + (v:ℝ) • t
  have center : φ 0=x := by simp [φ]
  have sφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have inner : ContDiffAt ℝ k (A ∘ φ) 0 := by
    have h : ContDiffAt ℝ ∞ A (φ 0) := by rw [center]; exact smooth.contDiffAt (opened.mem_nhds xΩ)
    exact (h.comp 0 sφ.contDiffAt).of_le (by simp)
  have outer : ContDiffAt ℝ k proj ((A ∘ φ) 0) := by
    rw [comp_apply,center]
    exact (UniformPolar.contDiffAt_normalProjection _ a ha atA.2).of_le (by simp)
  have op (i : ℕ) (hi : i≤k) : ‖iteratedFDeriv ℝ i proj ((A ∘ φ) 0)‖≤total := by
    rw [comp_apply,center]
    exact (bound i _ atA).trans (term (hi.trans hk))
  have jet (i : ℕ) (pos : 1 ≤ i) (hi : i≤k) : ‖iteratedFDeriv ℝ i (A ∘ φ) 0‖≤H^i := by
    have paid := bounded_material_dilated_jet A hx budget i (hi.trans hk)
    have step : H≤H^i := by simpa only [pow_one] using (pow_le_pow_right₀ hH pos)
    exact paid.trans ((le_add_of_nonneg_left zero_le_one : P≤H).trans step)
  have comp := NativeJointFrameJets.local_comp_bound k proj (A ∘ φ) 0 total H outer inner op jet
  calc
    _ = ‖iteratedFDeriv ℝ k (proj ∘ (A ∘ φ)) 0‖ :=
      (norm_material_dilated_jet (proj ∘ A) x v k).symm
    _ ≤ (k.factorial:ℝ)*total*H^k := comp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) ht.le)
      (pow_le_pow_right₀ hH hk) (pow_nonneg hH₀.le _) (by positivity)

/-- A first-order output calibration has no terms of order two or above.
On the original ball its zeroth and first terms, including their scale
factors, give a price for the complete calibrated row. -/
theorem weighted_affine_output_row {X E Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ref : X → E →L[ℝ] Y)
    (y : X) (L : X →L[ℝ] Y →L[ℝ] Y) {Ω B : Set X} (opened : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ ref Ω) (v : {s : ℝ // 0<s}) (J : ℕ) {R Λ : ℝ}
    (inside : B ⊆ Ω) (ball : B ⊆ Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound J v B ref R) (slope : (v:ℝ)*‖L‖ ≤ Λ) :
    WeightedJetBound J v B
      (fun z => (ContinuousLinearMap.id ℝ Y + L (z-y)).comp (ref z))
      ((1+((J:ℝ)+1)*Λ)*R) := by
  classical
  let A := fun z : X => ContinuousLinearMap.id ℝ Y + L (z-y)
  have hΛ : 0 ≤ Λ := (mul_nonneg v.property.le (norm_nonneg L)).trans slope
  have hR := price.1
  have vpos : 0 < (v:ℝ) := v.property
  have aSmooth : ContDiff ℝ ∞ A :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have da : fderiv ℝ A = fun _ => L := by
    funext z
    have hd : HasFDerivAt (fun t : X => t-y) (ContinuousLinearMap.id ℝ X) z :=
      (hasFDerivAt_id z).sub_const y
    have h := (L.hasFDerivAt.comp z hd).const_add (ContinuousLinearMap.id ℝ Y)
    simpa only [A,Function.comp_def,ContinuousLinearMap.comp_id] using h.fderiv
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  have xΩ := inside hx
  have dx : ‖x-y‖ ≤ (v:ℝ) := by simpa only [Metric.mem_closedBall, dist_eq_norm] using ball hx
  have vL : ‖L‖*(v:ℝ) ≤ Λ := by rw [mul_comm]; exact slope
  have a0 : ‖iteratedFDeriv ℝ 0 A x‖ ≤ 1+Λ := by
    rw [norm_iteratedFDeriv_zero]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left dx (norm_nonneg L)).trans
        vL)))
  have a1 : (v:ℝ)^1 * ‖iteratedFDeriv ℝ 1 A x‖ ≤ Λ := by
    simpa only [norm_iteratedFDeriv_one, da, pow_one] using slope
  have az (i : ℕ) (hi : 2 ≤ i) : ‖iteratedFDeriv ℝ i A x‖=0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
    rw [← norm_iteratedFDeriv_fderiv, da, iteratedFDeriv_const_of_ne (by omega : m≠0), Pi.zero_apply, norm_zero]
  have prod := (ContinuousLinearMap.compL ℝ E Y Y).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    aSmooth.contDiffOn smooth opened.uniqueDiffOn xΩ (by simp : (k:ℕ∞ω) ≤ ∞)
    (ContinuousLinearMap.norm_compL_le ℝ E Y Y)
  rw [iteratedFDerivWithin_of_isOpen k opened xΩ] at prod
  let fee0 := (1+Λ)*R
  let fee1 := (k:ℝ)*Λ*R
  calc
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z => (A z).comp (ref z)) x‖
        ≤ (v:ℝ)^k * _ := mul_le_mul_of_nonneg_left prod (pow_nonneg v.property.le _)
    _ ≤ ∑ i ∈ Finset.range (k+1), ((if i=0 then fee0 else 0)+(if i=1 then fee1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hmem
      have ik := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
      rw [iteratedFDerivWithin_of_isOpen i opened xΩ, iteratedFDerivWithin_of_isOpen (k-i) opened xΩ]
      have split : (v:ℝ)^k=(v:ℝ)^i*(v:ℝ)^(k-i) := by
        rw [←pow_add, show i+(k-i)=k by omega]
      rw [split]
      calc
        _ = (k.choose i:ℝ)*((v:ℝ)^i * ‖iteratedFDeriv ℝ i A x‖) *
            ((v:ℝ)^(k-i)*‖iteratedFDeriv ℝ (k-i) ref x‖) := by ring
        _ ≤ _ := by
          by_cases zero : i=0
          · subst i
            simpa [fee0] using mul_le_mul a0 (price.2 k hk x hx) (by positivity) (by positivity)
          by_cases one : i=1
          · subst i
            simpa [fee1] using mul_le_mul
              (mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg k))
              (price.2 (k-1) ((Nat.sub_le _ _).trans hk) x hx) (by positivity) (by positivity)
          · simp [zero,one,az i (by omega)]
    _ = fee0+(if 1∈Finset.range (k+1) then fee1 else 0) := by
      simp [Finset.sum_add_distrib]
    _ ≤ fee0+fee1 := by
      apply add_le_add_right
      split
      · exact le_rfl
      · dsimp [fee1]; positivity
    _ ≤ (1+((J:ℝ)+1)*Λ)*R := by
      have bigger : (k:ℝ)*Λ ≤ (J:ℝ)*Λ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hΛ
      calc
        _ = (1+Λ+(k:ℝ)*Λ)*R := by dsimp [fee0,fee1]; ring
        _ ≤ (1+Λ+(J:ℝ)*Λ)*R := mul_le_mul_of_nonneg_right (add_le_add_right bigger _) hR
        _ = _ := by ring

/-- A calibrated row determines the entire affine slope via the right inverse
of the reference row. Only first derivatives of the measured row at the
center occur here. The higher spatial jets are those of the actual reference. -/
theorem weighted_calibrated_row_of_measured_jet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (ref measured : X → S₁ →L[ℝ] N₁) (y : X) (L : X →L[ℝ] N₁ →L[ℝ] N₁)
    {Ω B : Set X} (opened : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ ref Ω)
    (v : {s : ℝ // 0<s}) (J : ℕ) {K R M : ℝ} (hy : y∈B)
    (inside : B⊆Ω) (ball : B⊆Metric.closedBall y (v:ℝ))
    (price : WeightedJetBound (max 1 J) v B ref R)
    (early : FullMetricRowJetPrice metric J K (ref y))
    (first : (v:ℝ)*‖fderiv ℝ measured y‖ ≤ M)
    (jets : fderiv ℝ (fun z => (ContinuousLinearMap.id ℝ N₁ + L (z-y)).comp (ref z)) y =
      fderiv ℝ measured y) :
    let inv := metricRowRightInverse metric (ref y)
    (∀ ξ, L ξ = ((fderiv ℝ measured y - fderiv ℝ ref y) ξ).comp inv) ∧
    WeightedJetBound J v B (fun z => (ContinuousLinearMap.id ℝ N₁ + L (z-y)).comp (ref z))
      ((1+((J:ℝ)+1)*((M+R)*K))*R) := by
  intro inv
  let A := fun z : X => ContinuousLinearMap.id ℝ N₁ + L (z-y)
  let D₁ := fderiv ℝ measured y - fderiv ℝ ref y
  have idy : A y = ContinuousLinearMap.id ℝ N₁ := by simp [A]
  have dy : HasFDerivAt (fun z : X => z-y) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const y
  have aJet : HasFDerivAt A L y := by
    simpa only [A,Function.comp_def,ContinuousLinearMap.comp_id] using
      (L.hasFDerivAt.comp y dy).const_add (ContinuousLinearMap.id ℝ N₁)
  have refJet := (smooth.contDiffAt (opened.mem_nhds (inside hy))).differentiableAt (by simp)
  have deriv := (aJet.clm_comp refJet.hasFDerivAt).fderiv
  have exactSlope (ξ : X) : L ξ = (D₁ ξ).comp inv := by
    ext w
    have atVector := congrArg (fun m : X →L[ℝ] S₁ →L[ℝ] N₁ => m ξ (inv w))
      (jets.symm.trans deriv)
    change fderiv ℝ measured y ξ (inv w) =
      A y (fderiv ℝ ref y ξ (inv w)) + L ξ (ref y (inv w)) at atVector
    rw [idy,ContinuousLinearMap.id_apply,early.2.1 w] at atVector
    change L ξ w=fderiv ℝ measured y ξ (inv w)-fderiv ℝ ref y ξ (inv w)
    rw [atVector]
    abel
  refine ⟨exactSlope,?_⟩
  have bound : ‖L‖ ≤ ‖D₁‖ * ‖inv‖ := by
    apply L.opNorm_le_bound (by positivity)
    intro ξ
    calc
      ‖L ξ‖ = ‖(D₁ ξ).comp inv‖ := congrArg norm (exactSlope ξ)
      _ ≤ ‖D₁ ξ‖*‖inv‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖D₁‖*‖ξ‖)*‖inv‖ := mul_le_mul_of_nonneg_right (D₁.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have refFirst : (v:ℝ)*‖fderiv ℝ ref y‖ ≤ R := by
    simpa only [pow_one, norm_iteratedFDeriv_one] using price.2 1 (le_max_left _ J) y hy
  have ds : (v:ℝ)*‖D₁‖ ≤ M+R := by
    calc
      _ ≤ (v:ℝ)*(‖fderiv ℝ measured y‖+‖fderiv ℝ ref y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le (fderiv ℝ measured y) (fderiv ℝ ref y)) v.property.le
      _ ≤ _ := by rw [mul_add]; exact add_le_add first refFirst
  apply weighted_affine_output_row ref y L opened smooth v J inside ball
    ⟨price.1,fun k hk => price.2 k (hk.trans (le_max_right 1 J))⟩
  calc
    _ ≤ (v:ℝ)*(‖D₁‖*‖inv‖) := mul_le_mul_of_nonneg_left bound v.property.le
    _ = ((v:ℝ)*‖D₁‖)*‖inv‖ := (mul_assoc _ _ _).symm
    _ ≤ (M+R)*K := mul_le_mul ds early.2.2.1 (norm_nonneg _) ((mul_nonneg v.property.le (norm_nonneg D₁)).trans ds)

#print axioms weighted_calibrated_row_of_measured_jet
#print axioms weighted_affine_output_row
#print axioms FullMetricRowJetPrice
#print axioms norm_material_dilated_jet
#print axioms bounded_material_dilated_jet
#print axioms exists_weighted_frozen_projection_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
