import CriticalEmbedding.Installation.NativeAccelerationJets

/-! A slope derivative pays the difference of all spatial jets by a
mean-value estimate on an actual parameter segment. -/
noncomputable section
open Set
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.NativeSlopeJetDifference
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restriction of a finite joint jet to its fixed-parameter spatial
slice. The finite regularity is measured on a local open buffer. -/
theorem spatial_slice (j : ℕ) (F : ℝ × X → V) (U : Set (ℝ × X)) (hU : IsOpen U)
    (hF : ContDiffOn ℝ j F U) (t : ℝ) (x : X) (hx : (t,x)∈U) :
    iteratedFDeriv ℝ j (fun y => F (t,y)) x =
      (iteratedFDeriv ℝ j F (t,x)).compContinuousLinearMap (fun _ : Fin j => ContinuousLinearMap.inr ℝ ℝ X) := by
  let S := (fun z : ℝ × X => (t,0)+z) ⁻¹' U
  have hS : IsOpen S := hU.preimage (continuous_const.add continuous_id)
  have h : ContDiffOn ℝ j (fun y : ℝ × X => F ((t,0)+y)) S :=
    hF.comp (contDiffOn_const.add contDiffOn_id) (fun _ hy => hy)
  let i := ContinuousLinearMap.inr ℝ ℝ X
  have ho : IsOpen (i ⁻¹' S) := hS.preimage i.continuous
  have hxS : i x ∈ S := by simpa [S,i] using hx
  have w := i.iteratedFDerivWithin_comp_right h hS.uniqueDiffOn ho.uniqueDiffOn hxS (i:=j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j ho hxS,iteratedFDerivWithin_of_isOpen j hS hxS] at w
  simpa only [i,Function.comp_def,ContinuousLinearMap.inr_apply,iteratedFDeriv_comp_add_left,
    Prod.mk_add_mk,add_zero,zero_add] using w

/-- Only the next joint derivative on the real slope segment is required.
The resulting bound concerns the full spatial multilinear map. -/
theorem norm_spatial_slice_sub (j : ℕ) (F : ℝ × X → V) (U : Set (ℝ × X)) (hU : IsOpen U)
    (hF : ContDiffOn ℝ (j+1 : ℕ) F U) (μ C : ℝ) (hμ : 0≤μ) (x : X)
    (hx : ∀ t ∈ Icc 0 μ, (t,x) ∈ U)
    (hb : ∀ t ∈ Icc 0 μ, ‖iteratedFDeriv ℝ (j+1) F (t,x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun y => F (μ,y)) x - iteratedFDeriv ℝ j (fun y => F (0,y)) x‖ ≤ C*μ := by
  let S := Icc 0 μ ×ˢ ({x} : Set X)
  have hs : Convex ℝ S := (convex_Icc (0:ℝ) μ).prod (convex_singleton x)
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (iteratedFDeriv ℝ j F) z := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    obtain rfl : y=x := hy
    exact (hF.contDiffAt (hU.mem_nhds (hx _ ht))).differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self j))
  have hbound : ∀ z ∈ S, ‖fderiv ℝ (iteratedFDeriv ℝ j F) z‖ ≤ C := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    obtain rfl : y=x := hy
    rw [norm_fderiv_iteratedFDeriv]
    exact hb _ ht
  have h0 : (0,x)∈S := ⟨⟨le_rfl,hμ⟩,rfl⟩
  have h1 : (μ,x)∈S := ⟨⟨hμ,le_rfl⟩,rfl⟩
  have b := hs.norm_image_sub_le_of_norm_fderiv_le hdiff hbound h0 h1
  change _ ≤ C * ‖(μ-0,x-x)‖ at b
  have bd : ‖iteratedFDeriv ℝ j F (μ,x)-iteratedFDeriv ℝ j F (0,x)‖ ≤ C*μ := by
    simpa only [sub_zero,sub_self,Prod.norm_mk,Real.norm_eq_abs,abs_of_nonneg hμ,norm_zero,max_eq_left hμ] using b
  have hj := hF.of_le (m:=(j:ℕ∞ω)) (by simp)
  rw [spatial_slice j F U hU hj μ x (hx _ h1.1), spatial_slice j F U hU hj 0 x (hx _ h0.1)]
  let B := iteratedFDeriv ℝ j F (μ,x)-iteratedFDeriv ℝ j F (0,x)
  let i := ContinuousLinearMap.inr ℝ ℝ X
  change ‖B.compContinuousLinearMap (fun _ : Fin j => i)‖ ≤ _
  apply (B.norm_compContinuousLinearMap_le _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) _).trans bd
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg i) (ContinuousLinearMap.norm_inr_le_one (𝕜:=ℝ) (E:=ℝ) (F:=X))

end CriticalEmbedding.Installation.NativeSlopeJetDifference
