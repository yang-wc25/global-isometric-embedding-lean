import CriticalEmbedding.Feedback.CovectorJets
import CriticalEmbedding.NewBatch08.SchwartzPacketJets

/-! # The unequal leading and complementary profile prices

A forced solve pays only for the width times each complementary
Schwartz profile. Keep that width in the small covector term. The
two leading profiles instead enter through the two right columns.
Neither estimate changes the actual scale or any of the profiles.
-/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Endpoint Correction.IntegerCarriers Convergence.Smoothing CriticalEmbedding.NewBatch08
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n J : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_profile_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : X) (v : Pos) (Ω : Set X) (f : SchwartzMap X V) (N : ℕ) :
    ForcingJet N v Ω Ω (centeredProfile (v:ℝ) c f) (schwartzPacketPrice 0 N f) := by
  have smooth : ContDiff ℝ ∞ (centeredProfile (v:ℝ) c f) :=
    f.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have bound (i : ℕ) (hi : i ≤ N) (x : X) :
      (v:ℝ)^i*‖iteratedFDeriv ℝ i (centeredProfile (v:ℝ) c f) x‖ ≤ schwartzPacketPrice 0 N f := by
    simpa only [pow_zero,one_mul] using centeredProfile_jet_le v.property c x f 0 N i hi
  exact ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),
    (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)).trans (bound 0 (Nat.zero_le _) c),
    fun i hi x _ => bound i hi x⟩

def historyCovectorFactor (J : ℕ) (mask right lead tail : ℝ) : ℝ :=
  let Q := (2:ℝ)^(J+1)
  let H := max ‖Complex.reCLM‖ ‖Complex.imCLM‖
  Q*mask*(2*(Q*(H*lead)*right)+tail)

theorem history_harmonic_profiles (c : X) (v : Pos)
    (β : Fin 2 → StrongDual ℝ X) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X))
    {Ω : Set X} (op : IsOpen Ω) (χ : X → ℝ)
    {mask right lead tail seed : ℝ} (hb : ‖β‖ ≤ right)
    (cut : ForcingJet (J+1) v Ω Ω χ mask)
    (large : schwartzPacketPrice 0 (J+1) A+schwartzPacketPrice 0 (J+1) B ≤ lead*seed)
    (first : (v:ℝ)*schwartzPacketPrice 0 (J+1) a ≤ tail*seed)
    (second : (v:ℝ)*schwartzPacketPrice 0 (J+1) b ≤ tail*seed) :
    let cov := ordinaryReturnCovectors c v β (fun _ => 1) A B a b
    let C := historyCovectorFactor J mask right lead tail
    ForcingJet (J+1) v Ω Ω (fun x => χ x • (cov x).1) (C*(v:ℝ)*seed) ∧
    ForcingJet (J+1) v Ω Ω (fun x => χ x • (cov x).2) (C*(v:ℝ)*seed) := by
  intro cov C
  let Q := (2:ℝ)^(J+1)
  let H := max ‖Complex.reCLM‖ ‖Complex.imCLM‖
  let p := Q*(H*(lead*seed))*right
  let y := fun x : X => (v:ℝ)⁻¹ • (x-c)
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have A₀ := history_profile_jet c v Ω A (J+1)
  have B₀ := history_profile_jet c v Ω B (J+1)
  have plus := (ForcingJet.add op Subset.rfl A₀ B₀).increase large
  have minus := (ForcingJet.sub op Subset.rfl A₀ B₀).increase large
  have project (L : ℂ →L[ℝ] ℝ) (bound : ‖L‖ ≤ H) {f : X → ℂ}
      (jet : ForcingJet (J+1) v Ω Ω f (lead*seed)) (i : Fin 2) :
      ForcingJet (J+1) v Ω Ω (fun x => L (f x) • sharp (β i)) p := by
    have vec : ForcingJet (J+1) v Ω Ω (fun _ => sharp (β i)) right :=
      (ForcingJet.const _).increase ((sharp.norm_map _).trans_le ((norm_le_pi_norm β i).trans hb))
    exact ForcingJet.product op Subset.rfl ((ForcingJet.linear op Subset.rfl L jet).increase
      (mul_le_mul_of_nonneg_right bound jet.budget.2.1)) vec
  have small (t : SchwartzMap X (StrongDual ℝ X))
      (cost : (v:ℝ)*schwartzPacketPrice 0 (J+1) t ≤ tail*seed) :
      ForcingJet (J+1) v Ω Ω (fun x => (v:ℝ) • sharp (t (y x))) (tail*seed) := by
    have scaled := ForcingJet.scale op Subset.rfl (v:ℝ) (history_profile_jet c v Ω t (J+1))
    rw [abs_of_pos v.property] at scaled
    apply registered_fine_covector_vector op
    refine ForcingJet.congr op Subset.rfl (scaled.increase cost) ?_
    intro x _
    dsimp only [sharp,Pi.smul_apply,centeredProfile,y]
    rw [map_smul,LinearIsometryEquiv.apply_symm_apply]
  have real := ForcingJet.add op Subset.rfl (ForcingJet.sub op Subset.rfl
    (project Complex.reCLM (le_max_left _ _) plus 0)
    (project Complex.imCLM (le_max_right _ _) minus 1)) (small a first)
  have imag := ForcingJet.add op Subset.rfl (ForcingJet.add op Subset.rfl
    (project Complex.imCLM (le_max_right _ _) plus 0)
    (project Complex.reCLM (le_max_left _ _) minus 1)) (small b second)
  have price : Q*mask*(|(v:ℝ)|*(p+p+tail*seed)) ≤ C*(v:ℝ)*seed := by
    rw [abs_of_pos v.property]
    unfold C historyCovectorFactor p Q H
    exact le_of_eq (by ring)
  constructor
  · refine ForcingJet.congr op Subset.rfl ((ForcingJet.product op Subset.rfl cut
      (ForcingJet.scale op Subset.rfl (v:ℝ) real)).increase price) ?_
    intro x _
    dsimp only [cov,ordinaryReturnCovectors,sharp,centeredProfile,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,y]
    simp [Complex.mul_re,Complex.reCLM_apply,Complex.imCLM_apply] <;> module
  · refine ForcingJet.congr op Subset.rfl ((ForcingJet.product op Subset.rfl cut
      (ForcingJet.scale op Subset.rfl (v:ℝ) imag)).increase price) ?_
    intro x _
    dsimp only [cov,ordinaryReturnCovectors,sharp,centeredProfile,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,y]
    simp [Complex.mul_im,Complex.reCLM_apply,Complex.imCLM_apply] <;> module

#print axioms history_profile_jet
#print axioms historyCovectorFactor
#print axioms history_harmonic_profiles

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
