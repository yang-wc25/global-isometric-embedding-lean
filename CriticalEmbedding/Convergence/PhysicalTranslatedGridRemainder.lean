import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass

/-! Spatial quadrature on the actual integer centers.  Only the Schwartz
approximant is differentiated at high order.  The Gaussian discrepancy
is charged independently on the *whole* lattice and in the continuum. -/

noncomputable section
open Set Function Filter MeasureTheory GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

universe uTranslated
local notation "Pos" => {d : ℝ // 0 < d}

private theorem compact_grid_sums {n : ℕ} {B : Type uTranslated} [NormedAddCommGroup B]
    (step d : Pos) (x : E n) (g : E n → B) (body : HasCompactSupport g) :
    Summable (fun m : Fin n → ℤ => g (siteOffset (d:ℝ) x (physicalLatticeSite (step:ℝ) m))) := by
  let K := (fun y => x-(d:ℝ) • y) '' (tsupport g)
  have compact : IsCompact K := IsCompact.image (show IsCompact (tsupport g) from body)
    (show Continuous (fun y : E n => x-(d:ℝ) • y) by fun_prop)
  apply summable_of_ne_finset_zero (s:=physicalLatticeSites K compact step)
  intro m hm
  apply image_eq_zero_of_notMem_tsupport
  intro hit
  exact hm ((mem_physicalLatticeSites K compact step m).mpr
    ⟨_,hit,offset_original_site d.property.ne' _ _⟩)

/-- No derivative bound or derivative extension on the actual source
is required. The two error charges do not gain a power of the mesh. -/
theorem translated_grid_remainder (n N : ℕ) {rate : ℝ} (hr : 0 < rate) :
    ∃ C > (0:ℝ), ∃ lattice > (0:ℝ),
    ∀ (B : Type uTranslated) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (g : E n → B), Continuous g → HasCompactSupport g →
    ∀ (p : SchwartzMap (E n) B) (step d : Pos) (x : E n) (K : ℝ),
      0 ≤ K → (step:ℝ) ≤ d → (∀ y, ‖g y-p y‖ ≤ K*Real.exp (-rate*‖y‖^2)) →
      let δ := (step:ℝ)/(d:ℝ)
      let t := (d:ℝ)⁻¹ • x
      ‖δ^n • (∑' m : Fin n → ℤ, g (t + δ • nativeIntegerPoint m)) - ∫ y, g y‖ ≤
        C*δ^N*(∑ j ∈ Finset.range (N+n+1+1), ∫ y, ‖iteratedFDeriv ℝ j (p : E n → B) y‖) +
        K*(lattice + ∫ y : E n, Real.exp (-rate*‖y‖^2)) := by
  obtain ⟨C,hC,priced⟩ := exists_translated_lattice_quadrature_bound_banach.{uTranslated} n N
  obtain ⟨lattice,pos,whole⟩ := exists_original_gaussian_grid_mass n rate hr
  refine ⟨C,hC,lattice,pos,?_⟩
  intro B _ _ _ g reg body p step d x K k0 fine bound δ t
  let loc := fun m : Fin n → ℤ => t + δ • nativeIntegerPoint m
  let gauss := fun y : E n => Real.exp (-rate*‖y‖^2)
  let err := fun y => g y - p y
  have dp : 0 < δ := div_pos step.property d.property
  have one : δ ≤ 1 := (div_le_one d.property).2 fine
  have mass : Summable (fun m => gauss (loc m)) ∧
      δ^n*(∑' m, gauss (loc m)) ≤ lattice := by
    obtain ⟨hs,lim,_⟩ := whole step d x d.property fine
    simpa only [gauss,loc,t,δ,siteOffset_grid] using And.intro hs lim
  have sg : Summable (fun m => g (loc m)) := by
    simpa only [loc,t,δ,siteOffset_grid] using compact_grid_sums step d x g body
  have se : Summable (fun m => err (loc m)) :=
    (mass.1.mul_left K).of_norm_bounded (fun m => bound (loc m))
  have sp : Summable (fun m => p (loc m)) := by
    simpa only [err,sub_sub_cancel] using sg.sub se
  have absolute : Summable (fun m => ‖err (loc m)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => bound (loc m)) (mass.1.mul_left K)
  have grid : ‖δ^n • (∑' m, err (loc m))‖ ≤ K*lattice := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos dp _)]
    have cost : ‖∑' m, err (loc m)‖ ≤ K*(∑' m, gauss (loc m)) :=
      (norm_tsum_le_tsum_norm absolute).trans ((absolute.tsum_le_tsum
        (fun m => bound (loc m)) (mass.1.mul_left K)).trans_eq (mass.1.tsum_mul_left K))
    exact (mul_le_mul_of_nonneg_left cost (pow_pos dp n).le).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left mass.2 k0)
  have plain : ‖∫ y, err y‖ ≤ K*(∫ y, gauss y) := by
    have major : Integrable gauss := integrable_floor_gaussian n hr
    apply (norm_integral_le_of_norm_le (major.const_mul K) (ae_of_all _ bound)).trans_eq
    rw [integral_const_mul]
  have osc := priced B p δ t dp one
  have grid_eq : (∑' m, err (loc m)) = (∑' m, g (loc m)) - (∑' m, p (loc m)) :=
    sg.tsum_sub sp
  have int_eq : (∫ y, err y) = (∫ y, g y) - (∫ y, p y) :=
    integral_sub (reg.integrable_of_hasCompactSupport body)
      (p.integrable : Integrable (p : E n → B))
  change ‖δ^n • (∑' m, g (loc m)) - ∫ y, g y‖ ≤ _
  rw [show δ^n • (∑' m, g (loc m)) - (∫ y, g y) =
      (δ^n • (∑' m, p (loc m)) - (∫ y, p y)) +
      (δ^n • (∑' m, err (loc m)) - (∫ y, err y)) by
    rw [grid_eq,int_eq,smul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add osc
    ((norm_sub_le _ _).trans ((add_le_add grid plain).trans_eq (mul_add K lattice _).symm)))
#print axioms translated_grid_remainder

/-- Same constants and no enlargement of the compact packet. The
Schwartz approximation is made only after the shift. -/
theorem translated_grid_physical (n N : ℕ) {rate : ℝ} (hr : 0 < rate) :
    ∃ C > (0:ℝ), ∃ lattice > (0:ℝ),
    ∀ (B : Type uTranslated) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (H : E n × E n → B) (A : Set (E n)) (ca : IsCompact A), (∀ z ∉ A, ∀ y, H (z,y) = 0) →
    ∀ (p : SchwartzMap (E n) B) (step d : Pos) (x : E n) (K : ℝ),
      let g := shiftedBanachSource H (d:ℝ) x
      Continuous g → 0 ≤ K → (step:ℝ) ≤ d → (∀ y, ‖g y-p y‖ ≤ K*Real.exp (-rate*‖y‖^2)) →
      let δ := (step:ℝ)/(d:ℝ)
      ‖δ^n • (∑ m ∈ physicalLatticeSites A ca step,
          H (physicalLatticeSite (step:ℝ) m,siteOffset (d:ℝ) x (physicalLatticeSite (step:ℝ) m))) -
        ((d:ℝ)^n)⁻¹ • (∫ z, H (z,siteOffset (d:ℝ) x z))‖ ≤
        C*δ^N*(∑ j ∈ Finset.range (N+n+1+1), ∫ y, ‖iteratedFDeriv ℝ j (p : E n → B) y‖) +
        K*(lattice + ∫ y : E n, Real.exp (-rate*‖y‖^2)) := by
  obtain ⟨C,hC,lattice,hL,paid⟩ := translated_grid_remainder.{uTranslated} n N hr
  refine ⟨C,hC,lattice,hL,?_⟩
  intro B _ _ _ H A ca off p step d x K g cont k0 fine bound δ
  rw [← shiftedBanachSource_finite H A ca off step d x,← shiftedBanachSource_original_volume H d.property]
  exact paid B g cont (shiftedBanachSource_compact H ca off d.property.ne' x) p step d x K k0 fine bound
#print axioms translated_grid_physical
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
