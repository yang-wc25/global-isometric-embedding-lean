import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! Uniform derivative prices for actual right inverses and normal projections. -/

noncomputable section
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

#print axioms FullMetricRowJetPrice
#print axioms norm_material_dilated_jet
#print axioms bounded_material_dilated_jet
#print axioms exists_weighted_frozen_projection_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
