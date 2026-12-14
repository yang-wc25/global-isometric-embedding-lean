import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature

/-! Charge only the labels active at the actual observation point.
The mesh power cancels against the quadrature mass, even at a
strictly intermediate physical width. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Metric Convergence Endpoint Installation
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

-- Keeping the fractional part in the floor estimate saves two
-- endpoints in each coordinate, including the outer cutoff.
private theorem registered_primary_shift {t R : ℝ} {m : ℤ}
    (close : |t-(m:ℝ)| ≤ R) : m-⌊t⌋ ∈ primaryGridIntegerWindow ⌊R⌋₊ := by
  obtain ⟨lo,hi⟩ := abs_le.mp close
  have lower : -(⌊R⌋₊:ℝ)-2 < (m:ℝ) - (⌊t⌋:ℝ) := by
    linarith only [hi,Int.floor_le t,Nat.lt_floor_add_one R]
  have upper : (m:ℝ) - (⌊t⌋:ℝ) < (⌊R⌋₊:ℝ)+2 := by
    linarith only [lo,Int.lt_floor_add_one t,Nat.lt_floor_add_one R]
  have low : -(⌊R⌋₊:ℤ)-2 < m-⌊t⌋ := by exact_mod_cast lower
  have high : m-⌊t⌋ < (⌊R⌋₊:ℤ)+2 := by exact_mod_cast upper
  apply Finset.mem_Icc.mpr
  omega

private theorem registered_primary_box {A J : Type*} [Fintype J]
    (I : Finset A) (tag : A → J) (index : A → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (coordinate : J → Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R)
    («near» : ∀ a ∈ I, ∀ j, |coordinate (tag a) j - (index a j : ℝ)| ≤ R) :
    (I.card : ℝ) ≤ Fintype.card J * (2 * R + 3) ^ n := by
  classical
  let shift (a : A) : J × (Fin n → ℤ) :=
    (tag a, fun j ↦ index a j - ⌊coordinate (tag a) j⌋)
  have injective : Injective shift := by
    intro a b equal
    have tagEq : tag a = tag b := congrArg Prod.fst equal
    apply unique
    apply Prod.ext tagEq
    funext j
    have h := congrArg (fun p : J × (Fin n → ℤ) ↦ p.2 j) equal
    change index a j - ⌊coordinate (tag a) j⌋ =
      index b j - ⌊coordinate (tag b) j⌋ at h
    rw [tagEq] at h
    change index a j = index b j
    omega
  have contains : I.image shift ⊆ Finset.univ ×ˢ primaryGridIntegerBox n ⌊R⌋₊ := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro j
    exact registered_primary_shift («near» b hb j)
  have count : I.card ≤ Fintype.card J * (2 * ⌊R⌋₊ + 3) ^ n := by
    rw [← primaryGridIntegerBox_card,← Finset.card_univ,← Finset.card_product,
      ← Finset.card_image_of_injective I injective]
    exact Finset.card_le_card contains
  have cast : (I.card:ℝ) ≤ Fintype.card J * (2*(⌊R⌋₊:ℝ)+3)^n := by exact_mod_cast count
  exact cast.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [Nat.floor_le hr]) n) (Nat.cast_nonneg _))

theorem registered_site_count {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    («near» : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 3)^n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e)
          (congrArg (fun p : (↥kept × Fin sheets × Fin angles) × (Fin n → ℤ) ↦ p.2) e)))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := registered_primary_box (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => «near» a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

#print axioms registered_site_count

theorem layer_mass_occupancy {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a,sheet a,angle a,index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ i ∈ S, room i ∈ kept)
    (hs : ∀ i ∈ S, sheet i < sheets) (ha : ∀ i ∈ S, angle i < angles)
    (coord : Room → X) (step d : Pos) (narrow : (step:ℝ) ≤ d)
    {R h β B : ℝ} (nn : 0 ≤ R) (hp : 0 < h) (unit : h ≤ 1) (bp : 0 ≤ β) (bn : 0 ≤ B)
    (close : ∀ i ∈ S, ∀ l, |(coord (room i) - physicalLatticeSite (step:ℝ) (index i)) l| ≤
      (d:ℝ) * (R/h^β))
    (mass : A → ℝ)
    (atom : ∀ i ∈ S, |mass i| ≤ ((step:ℝ)/d)^n*B) :
    (∑ i ∈ S, |mass i|) ≤ (((rooms*sheets*angles:ℕ):ℝ)*(2*R+3)^n*B)*h^(-(n:ℝ)*β) := by
  have sp := step.property
  have dp := d.property
  let t := (step:ℝ)/d
  let rad := (d:ℝ)/step * (R/h^β)
  have tp : 0 < t := div_pos sp dp
  have ts : t ≤ 1 := (div_le_one dp).mpr narrow
  have rp : 0 ≤ rad := by unfold rad;positivity
  have ident : (d:ℝ)*(R/h^β) = (step:ℝ)*rad := by
    unfold rad
    rw [← mul_assoc,mul_div_cancel₀ _ sp.ne']
  let center := fun a : Room => fun j : Fin n => ((step:ℝ)⁻¹ • (coord a-(0:X))) j
  have inj : Injective (fun a => (room a,sheet a,angle a,-index a)) := by
    intro i j eq
    apply unique
    simpa using eq
  have points := registered_site_count S kept room sheet angle (fun i => -index i)
    inj rooms sheets angles size active hs ha center rp (by
      intro i hi
      apply primaryGrid_coordinate_bound (0:X) (coord (room i)) step (-index i)
      intro l
      rw [← physicalLatticeSite_original step]
      exact (close i hi l).trans_eq ident)
  have scale : (2*rad+3)*t ≤ (2*R+3)*h^(-β) := by
    have q : rad*t = R*h^(-β) := by
      unfold rad t
      rw [Real.rpow_neg hp.le,div_eq_mul_inv R]
      field_simp
    have one : 1 ≤ h^(-β) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp unit (neg_nonpos.mpr bp)
    linarith only [q,ts,one]
  let N : ℝ := ↑(rooms*sheets*angles)
  calc
    _ ≤ ∑ _i ∈ S, t^n*B := Finset.sum_le_sum atom
    _ = (S.card:ℝ)*(t^n*B) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ N*(2*rad+3)^n * (t^n*B) :=
      mul_le_mul_of_nonneg_right points (by positivity)
    _ = N * ((2*rad+3)*t)^n * B := by rw [mul_pow];ring
    _ ≤ N * ((2*R+3)*h^(-β))^n * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) scale n) (Nat.cast_nonneg _)) bn
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le,
        show -β*(n:ℝ) = -(n:ℝ)*β by ring]
      unfold N
      ring

#print axioms layer_mass_occupancy

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
