import CriticalEmbedding.Feedback.ScaledFreezing

/-! A lattice operator for signed smooth inputs. The derivative orders
are counted on the whole centre and offset pair, with no loss for a
change of the physical grid origin or the compact set of sites. -/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ContDiff
namespace CriticalEmbedding.Feedback
open Endpoint Convergence Installation
universe uOp
variable {n : ℕ} {B : Type uOp} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {r : ℝ // 0 < r}
set_option maxHeartbeats 1800000

def latticeOperatorCost (n J : ℕ) (C : ℝ) (g : E n → ℝ) :=
  (C * ((J+n+1+1:ℕ):ℝ) + 1) * (∫ y, g y)

/-- The observer ratio is paid by the lattice order. The integral part
uses only centre derivatives. The exact order here is two J plus n plus one. -/
theorem lattice_unit_price (J : ℕ) :
    ∃ C > (0:ℝ), ∀ (g : X → ℝ), Integrable g →
    ∀ (K : Set X) (compact : IsCompact K) (r d : Pos),
      (r:ℝ) ≤ d → (d:ℝ) ≤ 1 → (r:ℝ)/d ≤ d →
    ∀ (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
      (∀ z y, ∀ k ≤ J+(J+n+1), ‖iteratedFDeriv ℝ k H (z,y)‖ ≤ g y) →
      ForcingJet J ⟨1,one_pos⟩ univ univ
        (packetLattice (physicalLatticeSites K compact r) r d H) (latticeOperatorCost n J C g) := by
  obtain ⟨C,hC,grid⟩ := exists_physicalLattice_mixed_price.{uOp} n J
  refine ⟨C,hC,?_⟩
  intro g hg K compact r d thin small ratio H sm off rows
  let S := physicalLatticeSites K compact r
  have ig : 0 ≤ ∫ y, g y :=
    integral_nonneg (fun y => (norm_nonneg _).trans (rows 0 y 0 (Nat.zero_le _)))
  have smooth := packetLattice_smooth S (r:ℝ) (d:ℝ) sm
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),?_,?_⟩
  · unfold latticeOperatorCost
    positivity
  intro k hk x _
  have pd := d.property
  have cost : (1/(d:ℝ))^k * ((r:ℝ)/d)^J ≤ 1 := by
    have scale : ((r:ℝ)/d)^J ≤ (d:ℝ)^k :=
      (pow_le_pow_left₀ (div_nonneg r.property.le pd.le) ratio _).trans
        (pow_le_pow_of_le_one pd.le small hk)
    rw [one_div,inv_pow,inv_mul_le_iff₀ (pow_pos pd k),mul_one]
    exact scale
  let L := iteratedFDeriv ℝ k (fun t => ∫ y : X, H (t-(d:ℝ) • y,y)) x
  have integral : ‖L‖ ≤ ∫ y, g y := by
    unfold L
    rw [(centreIntegral_jet H sm J g hg (fun z y j hj => rows z y j (by omega)) d x hk).2]
    exact norm_integral_le_of_norm_le hg (ae_of_all _ fun y =>
      (centreSlot_norm H sm k _ y).trans (rows _ _ k (by omega)))
  have price := grid K compact r B H sm off J g hg
    (fun z y i hi => rows z y i (by omega)) d thin small 1 zero_le_one k hk x
  rw [one_pow,one_mul] at price ⊢
  have deviation : ‖iteratedFDeriv ℝ k (packetLattice S r d H) x - L‖ ≤
      C * ((J+n+1+1:ℕ):ℝ) * (∫ y,g y) := by
    unfold L
    rw [packetLattice_jet_difference K compact H sm off]
    apply price.trans
    apply mul_le_mul_of_nonneg_right _ ig
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hC.le cost
  have triangle := norm_add_le (iteratedFDeriv ℝ k (packetLattice S r d H) x - L) L
  rw [sub_add_cancel] at triangle
  exact triangle.trans ((add_le_add deviation integral).trans_eq (by unfold latticeOperatorCost; ring))

#print axioms lattice_unit_price

/-- A mesh of spacing at most d²/v neutralizes every factor v/d by
the corresponding order of the lattice rule. -/
theorem lattice_observer_price (J : ℕ) :
    ∃ C > (0:ℝ), ∀ (g : X → ℝ), Integrable g →
    ∀ (K : Set X) (compact : IsCompact K) (r d v : Pos),
      (r:ℝ) ≤ d → (d:ℝ) ≤ v → (r:ℝ)/d ≤ (d:ℝ)/v →
    ∀ (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
      (∀ z y, ∀ k ≤ J+(J+n+1), ‖iteratedFDeriv ℝ k
        (fun p : X × X => H ((v:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
      ForcingJet J v univ univ (packetLattice (physicalLatticeSites K compact r) r d H)
        (latticeOperatorCost n J C g) := by
  obtain ⟨C,hC,paid⟩ := lattice_unit_price (n:=n) (B:=B) J
  refine ⟨C,hC,?_⟩
  intro g hg K compact r d v fine thin ratio H sm off rows
  let scale := fun z : X => (v:ℝ)⁻¹ • z
  let O := scale '' K
  have cc : IsCompact O := compact.image (show Continuous scale by unfold scale; fun_prop)
  let G := fun p : X × X => H ((v:ℝ) • p.1,p.2)
  have sg : ContDiff ℝ ∞ G :=
    sm.comp ((contDiff_fst.const_smul (v:ℝ)).prodMk contDiff_snd)
  have outside : ∀ z ∉ O, ∀ y, G (z,y) = 0 := by
    intro z hz y
    apply off _ _ y
    intro h
    exact hz ⟨_,h,inv_smul_smul₀ v.property.ne' z⟩
  let r' := relativeWidth r v
  let d' := relativeWidth d v
  have rat : (r':ℝ)/d' ≤ (d':ℝ) :=
    (div_div_div_cancel_right₀ v.property.ne' (r:ℝ) (d:ℝ)).trans_le ratio
  have out := paid g hg O cc r' d' (relativeWidth_thin r d v fine)
    (relativeWidth_unit d v thin) rat G sg outside rows
  let S := physicalLatticeSites K compact r
  have sites : physicalLatticeSites O cc r' = S := physical_stencil_rescale K compact r v
  rw [sites] at out
  apply forcingJet_rescale v v J
  have width : relativeWidth v v = ⟨1,one_pos⟩ := Subtype.ext (div_self v.property.ne')
  have scaled : (fun z => packetLattice S r d H ((v:ℝ) • z)) = packetLattice S r' d' G :=
    funext fun z => (packetLattice_rescale S r d v H z).symm
  rw [width,scaled]
  exact out

#print axioms lattice_observer_price

/-- Smooth signed gains are sampled *at the very same nodes*. The
price is linear in the size of the gain, including for gain zero. -/
theorem smooth_lattice_action (J : ℕ) (g : X → ℝ) (hg : Integrable g)
    {P : ℝ} (positive : 0 ≤ P) :
    let m := J+(J+n+1)
    ∃ price ≥ (0:ℝ), ∀ (K : Set X) (compact : IsCompact K) (r d v : Pos),
      (r:ℝ) ≤ d → (d:ℝ) ≤ v → (r:ℝ)/d ≤ (d:ℝ)/v →
    ∀ (H : X × X → B), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
      (∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k
        (fun p : X × X => H ((v:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
    ∀ (A u : X → ℝ) (U : ℝ), ForcingJet m v univ univ A P → ForcingJet m v univ univ u U →
      let S := physicalLatticeSites K compact r
      ForcingJet J v univ univ (freezeDifference S r d A (centreWeighted u H)) (price * U) := by
  intro m
  obtain ⟨C,hC,grid⟩ := lattice_observer_price (B:=B) (n:=n) J
  let price := ((2:ℝ)^J * P + 2^m * P) * 2^m * latticeOperatorCost n J C g
  refine ⟨max 0 price,le_max_left _ _,?_⟩
  intro K compact r d v fine thin ratio H sm off bound A u U weight gain S
  let f := centreWeighted u H
  let g₁ := fun y => (2:ℝ)^m * U * g y
  have sg := (contDiffOn_univ.mp gain.smooth)
  have sa := (contDiffOn_univ.mp weight.smooth)
  have sf : ContDiff ℝ ∞ f := (sg.comp contDiff_fst).smul sm
  have empty : ∀ z ∉ K, ∀ y, f (z,y) = 0 := by
    intro z hz y
    simp only [f,centreWeighted,off z hz y,smul_zero]
  have paid : ∀ z y, ∀ k ≤ m, ‖iteratedFDeriv ℝ k
      (fun p : X × X => f ((v:ℝ) • p.1,p.2)) (z,y)‖ ≤ g₁ y :=
    centreWeighted_bound _ (sg.comp (contDiff_id.const_smul (v:ℝ)))
      (weightedJetBound_dilate v u gain.budget.2) _
      (sm.comp ((contDiff_fst.const_smul (v:ℝ)).prodMk contDiff_snd)) g bound
  have ig : Integrable g₁ := hg.const_mul _
  have table := grid g₁ ig K compact r d v fine thin ratio f sf empty paid
  have reduce : ForcingJet J v univ univ A P := by
    have order : J ≤ m := by unfold m; omega
    simpa only [div_self v.property.ne',max_self,one_pow,one_mul] using
      weight.change_width (v:=v) order Subset.rfl Subset.rfl
  have left := ForcingJet.product isOpen_univ (subset_univ _) reduce table
  have second : ContDiff ℝ ∞ (centreWeighted A f) := (sa.comp contDiff_fst).smul sf
  have right := grid (fun y => (2:ℝ)^m * P * g₁ y) (ig.const_mul _) K compact r d v
    fine thin ratio (centreWeighted A f) second
    (fun z hz y => by simp only [centreWeighted, empty z hz y,smul_zero])
    (centreWeighted_bound _ (sa.comp (contDiff_id.const_smul (v:ℝ)))
      (weightedJetBound_dilate v A weight.budget.2) _
      (sf.comp ((contDiff_fst.const_smul (v:ℝ)).prodMk contDiff_snd)) g₁ paid)
  have budget := ForcingJet.sub isOpen_univ (subset_univ _) left right
  apply budget.increase
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 0 price) gain.budget.2.1)
  unfold price latticeOperatorCost g₁
  simp only [integral_const_mul]
  exact le_of_eq (by ring)

#print axioms smooth_lattice_action

end CriticalEmbedding.Feedback
