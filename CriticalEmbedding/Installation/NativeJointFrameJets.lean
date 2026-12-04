import CriticalEmbedding.Installation.NativeSlopeJetDifference

/-! Quantitative joint jets of (A(y),t W(y)), with the slope kept as
a genuine independent variable. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
namespace CriticalEmbedding.Installation.NativeJointFrameJets

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Compositional derivative bound at an ambient point with genuinely
local regularity of both maps. -/
theorem local_comp_bound (j : ℕ) (g : Y → Z) (f : X → Y) (x : X) (C D : ℝ)
    (hg : ContDiffAt ℝ j g (f x)) (hf : ContDiffAt ℝ j f x)
    (hc : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hd : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ D^i) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ j.factorial*C*D^j := by
  obtain ⟨T,hT,hgT⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨t,htT,hto,hxt⟩ := mem_nhds_iff.mp hT
  obtain ⟨S,hS,hfS⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨s,hsS,hso,hxs⟩ := mem_nhds_iff.mp (inter_mem hS (hf.continuousAt (hto.mem_nhds hxt)))
  have hm : MapsTo f s t := fun _ hy => (hsS hy).2
  have h := norm_iteratedFDerivWithin_comp_le (hgT.mono htT) (hfS.mono (fun y hy => (hsS hy).1)) le_rfl
    hto.uniqueDiffOn hso.uniqueDiffOn hm hxs
    (fun i hi => by simpa only [iteratedFDerivWithin_of_isOpen i hto hxt] using hc i hi)
    (fun i hi hij => by simpa only [iteratedFDerivWithin_of_isOpen i hso hxs] using hd i hi hij)
  rwa [iteratedFDerivWithin_of_isOpen j hso hxs] at h

private theorem lift_budget (J : ℕ) (O : Set X) (hO : IsOpen O) (I : Set ℝ)
    (f : X → Y) (hf : ContDiffOn ℝ ∞ f O) (M : ℝ) (bf : WeightedJetBound J nativeScale O f M) :
    JetBudget J nativeScale (I ×ˢ O) (I ×ˢ O) (fun q : ℝ × X => f q.2) M := by
  let P := ContinuousLinearMap.snd ℝ ℝ X
  refine ⟨(hf.comp contDiffOn_snd (fun _ h => h.2)).of_le (by simp),bf.1,?_⟩
  intro j hj q hq
  have ho := hO.preimage P.continuous
  have he := P.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn ho.uniqueDiffOn hq.2 (i:=j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j ho hq.2,iteratedFDerivWithin_of_isOpen j hO (show P q ∈ O from hq.2)] at he
  change (1:ℝ)^j*‖iteratedFDeriv ℝ j (f ∘ P) q‖ ≤ M
  rw [one_pow,one_mul,he]
  apply ((iteratedFDeriv ℝ j f (P q)).norm_compContinuousLinearMap_le _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (by simpa only [P,ContinuousLinearMap.coe_snd',one_pow,one_mul] using bf.2 j hj q.2 hq.2)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg P) (ContinuousLinearMap.norm_snd_le ℝ ℝ X)

/-- All joint derivatives are paid by old and unit-increment jets on the
unperturbed spatial window. Neither slopes nor cross derivatives are
postulated as extra data. -/
theorem joint_frame_jets (J : ℕ) (O : Set X) (hO : IsOpen O) (I : Set ℝ) (hI : IsOpen I)
    (ht : ∀ t ∈ I, |t| ≤ 1) (A W : X → Y) (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O)
    (M : ℝ) (bA : WeightedJetBound J nativeScale O A M) (bW : WeightedJetBound J nativeScale O W M) :
    JetBudget J nativeScale (I ×ˢ O) (I ×ˢ O) (fun q : ℝ × X => (A q.2,q.1 • W q.2)) (M+2^J*M) := by
  let P := ContinuousLinearMap.fst ℝ ℝ X
  have bp : JetBudget J nativeScale (I ×ˢ O) (I ×ˢ O) (P : ℝ × X → ℝ) 1 := by
    refine ⟨P.contDiff.contDiffOn,zero_le_one,?_⟩
    intro j _ q hq
    have fl : fderiv ℝ (P : ℝ × X → ℝ) = fun _ => P := funext (fun _ => P.fderiv)
    cases j with
    | zero => simpa [P] using ht q.1 hq.1
    | succ j =>
      rw [←norm_iteratedFDeriv_fderiv,fl]
      cases j with
      | zero => simpa only [one_pow,one_mul,norm_iteratedFDeriv_zero] using ContinuousLinearMap.norm_fst_le ℝ ℝ X
      | succ j => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  have a := lift_budget J O hO I A hA M bA
  have w := JetBudget.smul (hI.prod hO) Set.Subset.rfl bp (lift_budget J O hO I W hW M bW)
  have hM := bA.1
  have hm : 0 ≤ M+2^J*M := by positivity
  refine ⟨a.1.prodMk w.1,hm,?_⟩
  intro j hj q hq
  have hx := (hI.prod hO).mem_nhds hq
  change (1:ℝ)^j*‖iteratedFDeriv ℝ j (fun q : ℝ × X => (A q.2,P q • W q.2)) q‖ ≤ _
  rw [iteratedFDeriv_prodMk (a.1.contDiffAt hx) (w.1.contDiffAt hx) (by exact_mod_cast hj)]
  simp only [one_pow,one_mul]
  apply ContinuousMultilinearMap.opNorm_le_bound hm
  intro m
  rw [ContinuousMultilinearMap.prod_apply,Prod.norm_mk]
  have ha' : ‖iteratedFDeriv ℝ j (fun q : ℝ × X => A q.2) q‖ ≤ M := by
    simpa only [one_mul,one_pow] using a.2.2 j hj q hq
  have hw' : ‖iteratedFDeriv ℝ j (fun q : ℝ × X => q.1 • W q.2) q‖ ≤ 2^J*M := by
    simpa only [P,ContinuousLinearMap.coe_fst',one_mul,one_pow,mul_one] using w.2.2 j hj q hq
  apply max_le
  · exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (ha'.trans (le_add_of_nonneg_right (by positivity))) (by positivity))
  · exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hw'.trans (le_add_of_nonneg_left hM)) (by positivity))

end CriticalEmbedding.Installation.NativeJointFrameJets
