import CriticalEmbedding.Convergence.NativeHarmonicSampling
import CriticalEmbedding.Convergence.NativeHarmonicKernelInput
import CriticalEmbedding.SignedPencils.P04.PhysicalShapeContinuation

/-!
# One physical moment bound for all four signed harmonic widths

A projection bought at the mesh works at every smaller scale. Its product
with the complex stress is restricted to the original kernel at the
center. The price of the initial Schwartz moment uses one common radius
even when the center lies outside the cutoff ball.
-/

noncomputable section
open Set Function Metric Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths SignedPencils.P04

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {d : ℝ // 0 < d}

/-- The radial moments transfer from the largest profile to all four
physical scales. Only the first harmonic enlarges the fine jet width,
and the enlargement is bounded by two independently of the state. -/
theorem native_harmonic_profile_widths
    (d : Pos) (k : ℕ) (hk : 0 < k) (upper : k ≤ 4) :
    let scale := nativeHarmonicWidth d k hk
    let B : ℝ := if k = 1 then 2 else 1
    1 ≤ B ∧ (registeredPrimaryWidth d:ℝ) ≤ 2*(scale:ℝ) ∧ (scale:ℝ) ≤ B*(d:ℝ) := by
  intro scale B
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have limit : (k:ℝ) ≤ 4 := by exact_mod_cast upper
  have width : (registeredPrimaryWidth d:ℝ) ≤ 2*(scale:ℝ) := by
    apply (sq_le_sq₀ (registeredPrimaryWidth d).2.le (mul_nonneg (by norm_num) scale.2.le)).mp
    calc
      _ = (k:ℝ)*(scale:ℝ)^2 := by
        change (registeredPrimaryWidth d:ℝ)^2 = (k:ℝ)*(nativeHarmonicWidth d k hk:ℝ)^2
        rw [registeredPrimaryWidth_sq,native_harmonic_width_sq,mul_div_cancel₀ _ pos.ne']
      _ ≤ 4*(scale:ℝ)^2 := mul_le_mul_of_nonneg_right limit (sq_nonneg _)
      _ = _ := by ring
  refine ⟨?_,width,?_⟩
  · dsimp only [B]
    split <;> norm_num
  · by_cases single : k = 1
    · rw [show B = 2 from if_pos single]
      apply (native_harmonic_width_le_primary d k hk).trans
      apply (sq_le_sq₀ (registeredPrimaryWidth d).2.le (mul_nonneg (by norm_num) d.2.le)).mp
      rw [registeredPrimaryWidth_sq]
      nlinarith [sq_nonneg (d:ℝ)]
    · have two : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      rw [show B = 1 from if_neg single,one_mul]
      apply (sq_le_sq₀ scale.2.le d.2.le).mp
      change (nativeHarmonicWidth d k hk:ℝ)^2 ≤ (d:ℝ)^2
      rw [native_harmonic_width_sq]
      exact (div_le_iff₀ pos).mpr
        ((mul_le_mul_of_nonneg_right two (sq_nonneg (d:ℝ))).trans_eq (mul_comm _ _))

/-- The registered width for the first harmonic is at most twice any
one of the four allowed widths. The same ball pays all the pullbacks. -/
theorem native_harmonic_moment_radius
    (d : Pos) (k : ℕ) (hk : 0 < k) (upper : k ≤ 4)
    (c z : X) (radius : ℝ) :
    let scale := nativeHarmonicWidth d k hk
    let R := 2 * max 1 ((radius + dist z c)/(registeredPrimaryWidth d : ℝ))
    ∀ y : X, c+(scale:ℝ) • y ∈ ball z radius → ‖y‖ ≤ R := by
  intro scale R y hit
  have width : (registeredPrimaryWidth d:ℝ) ≤ 2*(scale:ℝ) :=
    (native_harmonic_profile_widths d k hk upper).2.1
  have length : (scale:ℝ)*‖y‖ ≤ radius+dist z c := by
    calc
      _ = dist (c+(scale:ℝ) • y) c := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg scale.2.le]
      _ ≤ _ := (dist_triangle _ z _).trans (add_le_add (mem_ball.mp hit).le le_rfl)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (registeredPrimaryWidth d).2).mpr
  calc
    _ ≤ ‖y‖*(2*(scale:ℝ)) := mul_le_mul_of_nonneg_left width (norm_nonneg _)
    _ = 2*((scale:ℝ)*‖y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left length (by norm_num)

theorem native_harmonic_projection_scale
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set X} {f : X → V} {fee : ℝ} {m : ℕ} {mesh : Pos}
    (jet : ForcingJet m mesh U U f fee) (c : X) (v : Pos) (fit : (v:ℝ) ≤ mesh) :
    let x := fun y : X ↦ c+(v:ℝ) • y
    ForcingJet m ⟨1,one_pos⟩ (x ⁻¹' U) (x ⁻¹' U) (f ∘ x) fee := by
  intro x
  have affine : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (v:ℝ))
  have regular : ContDiffOn ℝ ∞ (f ∘ x) (x ⁻¹' U) := jet.smooth.comp affine.contDiffOn (fun _ h ↦ h)
  refine ⟨regular,regular.of_le (by simp),jet.budget.2.1,?_⟩
  intro i hi y hy
  have scale := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero v.property.ne') i y
  simp only [inv_inv] at scale
  change (1:ℝ)^i*‖iteratedFDeriv ℝ i (fun t ↦ f (c+(v:ℝ) • t)) y‖ ≤ fee
  rw [one_pow,one_mul,scale,norm_smul,Real.norm_of_nonneg (pow_nonneg v.2.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2.le fit i) (norm_nonneg _)).trans
    (jet.budget.2.2 i hi (x y) hy)

private theorem native_harmonic_contract
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} {O : Set X} {price : ℝ} {f : X → V}
    (op : IsOpen O) (L : V →L[ℝ] W) (short : ∀ x : V, ‖L x‖ ≤ ‖x‖)
    (jet : ForcingJet m ⟨1,one_pos⟩ O O f price) :
    ForcingJet m ⟨1,one_pos⟩ O O (L ∘ f) price := by
  have bound : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one (fun x ↦ by rw [one_mul]; exact short x)
  exact (ForcingJet.linear op Subset.rfl L jet).increase
    (mul_le_of_le_one_left jet.budget.2.1 bound)

private theorem native_harmonic_half_restrict
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (K : Submodule ℝ S) {m : ℕ} {O : Set X} {price : ℝ} {f : X → S →L[ℝ] ℂ}
    (op : IsOpen O) (g : X → K →L[ℝ] ℂ)
    (jet : ForcingJet m ⟨1,one_pos⟩ O O f price)
    (read : ∀ y (q : K), g y q = f y q.val/2) :
    ForcingJet m ⟨1,one_pos⟩ O O g (price/2) := by
  let restrict : (S →L[ℝ] ℂ) →L[ℝ] (K →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ K S ℂ).flip K.subtypeL
  have short (a : S →L[ℝ] ℂ) : ‖restrict a‖ ≤ ‖a‖ :=
    (a.opNorm_comp_le K.subtypeL).trans
      (mul_le_of_le_one_right (norm_nonneg _) K.norm_subtypeL_le)
  have lifted : ForcingJet m ⟨1,one_pos⟩ O O (restrict ∘ f) price := by
    refine @native_harmonic_contract n (S →L[ℝ] ℂ) (K →L[ℝ] ℂ)
      (ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := S) (F := ℂ))
      (ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := S) (F := ℂ))
      (ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := K) (F := ℂ))
      (ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := K) (F := ℂ))
      m O price f op restrict ?_ jet
    exact short
  have half := ForcingJet.scale op Subset.rfl (1/2:ℝ) lifted
  have cost : |(1/2:ℝ)| * price ≤ price/2 := by
    apply le_of_eq
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),one_div,inv_mul_eq_div]
  apply ForcingJet.congr op Subset.rfl (half.increase cost)
  intro y _
  apply ContinuousLinearMap.ext
  intro q
  change g y q = (1/2:ℝ) • f y q.val
  rw [read,Complex.real_smul]
  push_cast
  ring

/-- Restrict after applying the moving projection. The one-half factor
belongs to the physical seed, before either of the two tests is read. -/
theorem native_harmonic_projected_seed_jet
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (K : Submodule ℝ S) (c : X) (U : Set X) (opened : IsOpen U)
    (v mesh : Pos) (fit : (v:ℝ) ≤ mesh)
    (raw : X → S →L[ℝ] ℂ) (proj : X → S →L[ℝ] S)
    (seed : SchwartzMap X (K →L[ℝ] ℂ)) {m : ℕ} {price fee : ℝ} :
    let x := fun y : X ↦ c+(v:ℝ) • y
    let O := x ⁻¹' U
    ForcingJet m ⟨1,one_pos⟩ O O (raw ∘ x) price →
    ForcingJet m mesh U U proj fee →
    (∀ y (q : K), seed y q = raw (x y) (proj (x y) q.val)/2) →
    ForcingJet m ⟨1,one_pos⟩ O O (seed : X → K →L[ℝ] ℂ) ((2:ℝ)^m*price*fee/2) := by
  intro x O rows moving read
  have cont : Continuous x := continuous_const.add (continuous_id.const_smul (v:ℝ))
  have op : IsOpen O := opened.preimage cont
  let compose := ContinuousLinearMap.compL ℝ S S ℂ
  have unit := ContinuousLinearMap.norm_compL_le ℝ S S ℂ
  have joined := ForcingJet.bilinear op Subset.rfl compose unit rows
    (native_harmonic_projection_scale moving c v fit)
  exact native_harmonic_half_restrict K op (seed : X → K →L[ℝ] ℂ) joined read

/-- The initial rectangular estimate can be used with any one of
the fixed tests, including the real and imaginary section maps. -/
theorem native_harmonic_seed_rectangle
    {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : Pos) (k : ℕ) (hk : 0 < k) (upper : k ≤ 4)
    (c z : X) (radius : ℝ) (seed : SchwartzMap X V)
    {m : ℕ} {C : ℝ} (rect : Finset (ℕ × ℕ)) (grade : rect.sup Prod.snd ≤ m)
    (test : V →L[ℝ] Y) :
    let scale := nativeHarmonicWidth d k hk
    let x := fun y : X ↦ c+(scale:ℝ) • y
    let O := x ⁻¹' ball z radius
    let R := 2 * max 1 ((radius+dist z c)/(registeredPrimaryWidth d:ℝ))
    tsupport seed ⊆ O →
    ForcingJet m ⟨1,one_pos⟩ O O (seed : X → V) C →
    (rect.sup (schwartzSeminormFamily ℝ X Y)) (SchwartzMap.postcompCLM test seed) ≤
      ‖test‖ * (R^(rect.sup Prod.fst)*C) := by
  intro scale x O R support jet
  have large : 1 ≤ R :=
    (by norm_num : (1:ℝ) ≤ 2*1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have nn := mul_nonneg (pow_nonneg (zero_le_one.trans large) (rect.sup Prod.fst)) jet.budget.2.1
  apply Seminorm.finset_sup_apply_le (mul_nonneg (norm_nonneg _) nn)
  intro i hi
  apply (schwartz_seminorm_postcompCLM_le test seed i.1 i.2).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply SchwartzMap.seminorm_le_bound ℝ i.1 i.2 seed nn
  intro y
  change ‖y‖^i.1 * ‖iteratedFDeriv ℝ i.2 (seed : X → V) y‖ ≤ _
  by_cases hit : y ∈ O
  · have order : i.2 ≤ m := (Finset.le_sup (f:=Prod.snd) hi).trans grade
    have power : i.1 ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) hi
    have bound := jet.budget.2.2 i.2 order y hit
    change (1:ℝ)^i.2 * _ ≤ _ at bound
    rw [one_pow,one_mul] at bound
    have norm : ‖y‖ ≤ R := native_harmonic_moment_radius d k hk upper c z radius y hit
    have weight := (pow_le_pow_left₀ (norm_nonneg y) norm i.1).trans (pow_le_pow_right₀ large power)
    exact mul_le_mul weight bound (norm_nonneg _) (pow_nonneg (zero_le_one.trans large) _)
  · have vanish : (seed : X → V) =ᶠ[𝓝 y] (fun _ ↦ (0:V)) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hit (support h))
    rw [(vanish.iteratedFDeriv ℝ i.2).eq_of_nhds]
    have zero (l : ℕ) : ‖iteratedFDeriv ℝ l (fun _ : X ↦ (0:V)) y‖ = 0 := by
      cases l with
      | zero => rw [norm_iteratedFDeriv_zero,norm_zero]
      | succ l =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:V),Pi.zero_apply,norm_zero]
    rw [zero,mul_zero]
    exact nn

#print axioms native_harmonic_profile_widths
#print axioms native_harmonic_moment_radius
#print axioms native_harmonic_projection_scale
#print axioms native_harmonic_projected_seed_jet
#print axioms native_harmonic_seed_rectangle

end CriticalEmbedding.Convergence
end
