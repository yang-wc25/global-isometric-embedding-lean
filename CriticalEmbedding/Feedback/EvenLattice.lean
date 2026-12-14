import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.Endpoint.MaterialNormalPosition

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ContDiff
namespace CriticalEmbedding.Feedback
open Endpoint
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {r : ℝ // 0 < r}

universe uEven
/-! Centre differences of operator-valued fields retaining every derivative slot. -/

section SecondDifference

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Apply the mean value estimate to the first difference. The same
direction is used for the two translations, including at order zero. -/
theorem centralDifference_jet (F : A → Y) (smooth : ContDiff ℝ ∞ F)
    (k : ℕ) (x v : A) {C : ℝ}
    (bound : ∀ z, ‖iteratedFDeriv ℝ (k+2) F z‖ ≤ C) :
    let G := iteratedFDeriv ℝ k F
    ‖(G (x+v) - G x) - (G x - G (x-v))‖ ≤ C * ‖v‖^2 := by
  intro G
  have sm : ContDiff ℝ ∞ G := smooth.iteratedFDeriv_right (by simp)
  have diff : Differentiable ℝ G := sm.differentiable (by simp)
  have second : Differentiable ℝ (iteratedFDeriv ℝ (k+1) F) :=
    (smooth.iteratedFDeriv_right (m:=∞) (i:=k+1) (by simp)).differentiable (by simp)
  have slope (z : A) : ‖fderiv ℝ G (z+v) - fderiv ℝ G z‖ ≤ C * ‖v‖ := by
    have est : ‖iteratedFDeriv ℝ (k+1) F (z+v) - iteratedFDeriv ℝ (k+1) F z‖ ≤
        C * ‖z+v-z‖ := by
      refine (convex_univ : Convex ℝ (univ : Set A)).norm_image_sub_le_of_norm_fderiv_le
        (fun a _ => second a) (fun a _ => ?_) (mem_univ z) (mem_univ (z+v))
      rw [norm_fderiv_iteratedFDeriv]
      exact bound a
    rw [iteratedFDeriv_succ_eq_comp_left, comp_apply, comp_apply, ← dist_eq_norm,
      LinearIsometryEquiv.dist_map, dist_eq_norm, add_sub_cancel_left] at est
    exact est
  let Dv := fun z => G (z+v) - G z
  have move : Differentiable ℝ (fun z => G (z+v)) :=
    diff.comp (differentiable_id.add_const v)
  have priced (z : A) : ‖fderiv ℝ Dv z‖ ≤ C * ‖v‖ := by
    dsimp only [Dv]
    rw [fderiv_fun_sub (move z) (diff z), fderiv_comp_add_right]
    exact slope z
  have result : ‖Dv x - Dv (x-v)‖ ≤ C * ‖v‖ * ‖x-(x-v)‖ :=
    (convex_univ : Convex ℝ (univ : Set A)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (move z).sub (diff z)) (fun z _ => priced z) (mem_univ (x-v)) (mem_univ x)
  simpa only [Dv, sub_add_cancel, sub_sub_cancel, sq, mul_assoc] using result

end SecondDifference

/-- Observe the centre of the actual kernel. All differential slots
move together under the same isometric inclusion. -/
theorem centreSlot_norm (H : X × X → B) (sm : ContDiff ℝ ∞ H) (k : ℕ) (z y : X) :
    ‖iteratedFDeriv ℝ k (fun w => H (w,y)) z‖ ≤ ‖iteratedFDeriv ℝ k H (z,y)‖ := by
  let L := ContinuousLinearMap.inl ℝ X X
  have shift (w : X) : ((0:X),y) + L w = (w,y) := by simp [L]
  have h := material_affine_slice_jet H sm ((0:X),y) L z k
  simp only [shift] at h
  rw [h]
  apply ((iteratedFDeriv ℝ k H (z,y)).norm_compContinuousLinearMap_le _).trans
  have one : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    simp [L,Prod.norm_def]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) one)

def centreIntegralRows (H : X × X → B) (sm : ContDiff ℝ ∞ H) (J : ℕ)
    (g : X → ℝ) (hg : Integrable g)
    (bound : ∀ z y, ∀ k ≤ J, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) (d : ℝ) :
    MaterialIntegralRows J ⟨1,one_pos⟩ univ volume (fun y x => H (x - d • y,y)) where
  openDomain := isOpen_univ
  regular := Eventually.of_forall fun y =>
    (sm.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)).contDiffOn
  measurable := by
    intro k _ x _
    have swapped : ContDiff ℝ ∞ (H ∘ Prod.swap) :=
      sm.comp (contDiff_snd.prodMk contDiff_fst)
    have contMap : Continuous (fun y : X => (y,x - d • y)) := by fun_prop
    have hh := ((spatial_slice_jet_continuous _ swapped k).comp contMap).aestronglyMeasurable
      (μ := volume)
    have translate : (fun y : X => iteratedFDeriv ℝ k (fun t => H (t-d • y,y)) x) =
        fun y => iteratedFDeriv ℝ k (fun t => H (t,y)) (x-d • y) := by
      funext y
      exact iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=fun z => H (z,y)) k (d • y) x
    rw [translate]
    exact hh
  envelope := fun _ => g
  nonnegative := fun _ _ => Eventually.of_forall fun y =>
    (norm_nonneg _).trans (bound 0 y 0 (Nat.zero_le J))
  integrable := fun _ _ => hg
  bound := by
    intro k hk
    apply Eventually.of_forall
    intro y x _
    rw [one_pow, one_mul]
    change ‖iteratedFDeriv ℝ k (fun z => (fun w => H (w,y)) (z-d • y)) x‖ ≤ _
    rw [iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=fun w => H (w,y)) k (d • y) x]
    exact (centreSlot_norm H sm k _ _).trans (bound _ _ k hk)

/-- Differentiation under the original offset measure. -/
theorem centreIntegral_jet (H : X × X → B) (sm : ContDiff ℝ ∞ H) (J : ℕ)
    (g : X → ℝ) (hg : Integrable g)
    (bound : ∀ z y, ∀ k ≤ J, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y)
    (d : ℝ) (x : X) {k : ℕ} (hk : k ≤ J) :
    let R := fun y : X => iteratedFDeriv ℝ k (fun z => H (z,y)) (x-d • y)
    Integrable R ∧ iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-d • y,y)) x = ∫ y, R y := by
  intro R
  let rows := centreIntegralRows H sm J g hg bound d
  have eq : (fun y : X => iteratedFDeriv ℝ k (fun t => H (t-d • y,y)) x) = R := by
    funext y
    exact iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=fun z => H (z,y)) k (d • y) x
  rw [← eq]
  exact ⟨rows.jet_integrable hk (mem_univ x), rows.integral_jet hk (mem_univ x)⟩

/-- Evenness is used at the level of the original integral. There is no
symmetry assumption on the translated finite lattice of centres. -/
theorem even_centre_integral (H : X × X → B) (sm : ContDiff ℝ ∞ H)
    (even : ∀ z y, H (z,-y) = H (z,y))
    (J : ℕ) (g : X → ℝ) (hg : Integrable g)
    (moment : Integrable fun y => g y * ‖y‖^2)
    (bound : ∀ z y, ∀ k ≤ J+2, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y)
    (d : ℝ) (x : X) {k : ℕ} (hk : k ≤ J) :
    ‖iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-d • y,y)) x -
      iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t,y)) x‖ ≤
      d^2 / 2 * ∫ y, g y * ‖y‖^2 := by
  let G := fun y : X => iteratedFDeriv ℝ k (fun z => H (z,y))
  let U := fun (b : ℝ) (y : X) => G y (x-b • y)
  let A := fun b => ∫ y, U b y
  have hk' : k ≤ J+2 := by omega
  have ing (b : ℝ) : Integrable (U b) :=
    (centreIntegral_jet H sm (J+2) g hg bound b x hk').1
  have integral (b : ℝ) :
      iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-b • y,y)) x = A b :=
    (centreIntegral_jet H sm (J+2) g hg bound b x hk').2
  have same : A (-d) = A d := by
    have swap : U (-d) = fun y => U d (-y) := by
      funext y
      have h : G (-y) = G y := by
        unfold G
        rw [show (fun z => H (z,-y)) = (fun z => H (z,y)) from funext fun z => even z y]
      simp only [U, h, neg_smul, smul_neg]
    unfold A
    rw [swap, integral_neg_eq_self]
  let W := fun y => (U (-d) y - U 0 y) - (U 0 y - U d y)
  have tight (y : X) : ‖W y‖ ≤ d^2 * (g y * ‖y‖^2) := by
    have smooth : ContDiff ℝ ∞ (fun z : X => H (z,y)) :=
      sm.comp (contDiff_id.prodMk contDiff_const)
    have major (z : X) : ‖iteratedFDeriv ℝ (k+2) (fun w => H (w,y)) z‖ ≤ g y :=
      (centreSlot_norm H sm _ z y).trans (bound z y _ (by omega))
    have est := centralDifference_jet (fun z => H (z,y)) smooth k x (d • y) major
    change ‖(G y (x+d • y) - G y x) - (G y x - G y (x-d • y))‖ ≤
      g y * ‖d • y‖^2 at est
    simp only [W,U,neg_smul,sub_neg_eq_add,zero_smul,sub_zero]
    apply est.trans
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact le_of_eq (by ring)
  have main : (∫ y, W y) = (2:ℝ) • (A d - A 0) := by
    unfold W
    have left : Integrable (fun y => U (-d) y - U 0 y) := (ing (-d)).sub (ing 0)
    have right : Integrable (fun y => U 0 y - U d y) := (ing 0).sub (ing d)
    rw [integral_sub left right,
      integral_sub (ing (-d)) (ing 0), integral_sub (ing 0) (ing d)]
    change (A (-d) - A 0) - (A 0 - A d) = _
    rw [same,two_smul]
    abel
  have est := norm_integral_le_of_norm_le (moment.const_mul (d^2)) (Eventually.of_forall tight)
  rw [main,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
    integral_const_mul] at est
  have atZero : iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t,y)) x = A 0 := by
    simpa only [zero_smul, sub_zero] using integral 0
  rw [integral d, atZero]
  linarith only [est]

/-- A single finite lattice of actual centres, with the same Jacobian
as physicalLatticeError. -/
def packetLattice (S : Finset (Fin n → ℤ)) (r d : ℝ) (H : X × X → B) (x : X) : B :=
  (r/d)^n • (∑ m ∈ S, H (physicalLatticeSite r m, siteOffset d x (physicalLatticeSite r m)))

theorem packetLattice_jet_difference (K : Set X) (compact : IsCompact K)
    (H : X × X → B) (sm : ContDiff ℝ ∞ H) (off : ∀ z ∉ K, ∀ y, H (z,y) = 0)
    (S : Finset (Fin n → ℤ)) (r : ℝ) (d : Pos) (k : ℕ) (x : X) :
    iteratedFDeriv ℝ k (packetLattice S r d H) x -
      iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-(d:ℝ) • y,y)) x =
    iteratedFDeriv ℝ k (physicalLatticeError S r d H) x := by
  let F := fun p : X × X => H (p.1, siteOffset d p.2 p.1)
  have sf : ContDiff ℝ ∞ F := sm.comp
    (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul (d:ℝ)⁻¹))
  have row (z : X) : ContDiff ℝ ∞ (fun q => F (z,q)) := sf.comp (contDiff_const.prodMk contDiff_id)
  have table : ContDiff ℝ ∞ (packetLattice S r d H) :=
    (ContDiff.sum (s:=S) (fun m _ => row (physicalLatticeSite r m))).const_smul _
  have old := (compact_center_integral_jet K compact F sf (fun z hz q => off z hz _)).1
  have shift : (fun t => ∫ y : X, H (t-(d:ℝ) • y,y)) =
      fun t => (((d:ℝ)^n)⁻¹) • (∫ z : X, F (z,t)) :=
    funext fun t => shiftedBanachSource_original_volume H d.property t
  rw [shift]
  exact (iteratedFDeriv_sub_apply (i:=k) (x:=x)
    (table.contDiffAt.of_le (by simp))
    ((old.const_smul (((d:ℝ)^n)⁻¹)).contDiffAt.of_le (by simp))).symm

/-- Second order centre error for an even packet. The mesh error is
separate, so no symmetry of the signed integer sample is needed. -/
theorem even_packet_lattice_price (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set X) (compact : IsCompact K) (r : Pos),
      let S := physicalLatticeSites K compact r
      ∀ (B : Type uEven) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
        (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, H (z,-y) = H (z,y)) →
        ∀ (J : ℕ) (g : X → ℝ), Integrable g → Integrable (fun y => g y * ‖y‖^2) →
        (∀ z y, ∀ k ≤ J+N+n+2, ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
        ∀ d : Pos, (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → ∀ v ≥ (0:ℝ), ∀ k ≤ J, ∀ x,
          v^k * ‖iteratedFDeriv ℝ k (packetLattice S r d H) x -
            iteratedFDeriv ℝ k (fun z => ∫ y : X, H (z,y)) x‖ ≤
          (v/(d:ℝ))^k * (C*((r:ℝ)/(d:ℝ))^N) * ((N+n+1+1:ℕ):ℝ) * (∫ y,g y) +
            v^k * ((d:ℝ)^2 / 2 * ∫ y, g y * ‖y‖^2) := by
  obtain ⟨C,hC,price⟩ := exists_physicalLattice_mixed_price.{uEven} n N
  refine ⟨C,hC,?_⟩
  intro K compact r S V instN instS instC H sm off even J g hg moment bound d fine unit v nonneg k hk x
  let A := iteratedFDeriv ℝ k (packetLattice S r d H) x
  let L := iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-(d:ℝ) • y,y)) x
  let M := iteratedFDeriv ℝ k (fun z => ∫ y : X, H (z,y)) x
  have triangle : ‖A-M‖ ≤ ‖A-L‖ + ‖L-M‖ := by
    simpa only [dist_eq_norm] using dist_triangle A L M
  apply (mul_le_mul_of_nonneg_left triangle (pow_nonneg nonneg k)).trans
  rw [mul_add]
  apply add_le_add
  · unfold A L
    rw [packetLattice_jet_difference K compact H sm off]
    exact price K compact r V H sm off J g hg (fun z y i hi => bound z y i (by omega))
      d fine unit v nonneg k hk x
  · exact mul_le_mul_of_nonneg_left
      (even_centre_integral H sm even J g hg moment (fun z y i hi => bound z y i (by omega))
        (d:ℝ) x hk) (pow_nonneg nonneg k)

#print axioms centralDifference_jet
#print axioms centreSlot_norm
#print axioms centreIntegral_jet
#print axioms even_centre_integral

#print axioms packetLattice_jet_difference
#print axioms even_packet_lattice_price

end CriticalEmbedding.Feedback
