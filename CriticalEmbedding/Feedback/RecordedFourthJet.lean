import CriticalEmbedding.Feedback.RecordedWeightWidth

/-!
# A large jet of the actual fourth forcing

Append a specific zero fourth weight to a registered split prefix. It
pays no movement, so a bound on the fourth forcing at one observation
pays every slot there. At the finest admissible width the failed
receipt therefore exhibits a large jet. Widening the scale increases
the same weighted jet, keeping its order, point and both directions.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

/-- The specific proposed last weight. Its mean and displacement are
zero and it has no Fourier modes in either quadrature. -/
def zeroFourthWeight : QuarticWeight n M where
  count := 0
  mean := 0
  realField := fun j ↦ Fin.elim0 j
  imagField := fun j ↦ Fin.elim0 j
  meanSmooth := contMDiff_const
  realSmooth := fun j ↦ Fin.elim0 j
  wavelength := fun j ↦ Fin.elim0 j

private theorem zero_strain (F : M → Y) (σ : ℝ) :
    linearStrain (I:=IM) σ F (0 : M → Y) = 0 := by
  have cross : metricCrossTerm (I:=IM) F (0 : M → Y) = 0 := by
    funext x
    ext a d
    have vanish : actualVelocity (I:=IM) (0 : M → Y) x = 0 := by
      unfold actualVelocity
      simp only [Pi.zero_def,mfderiv_const,ContinuousLinearMap.comp_zero]
    change inner ℝ _ (actualVelocity (I:=IM) (0 : M → Y) x d) +
      inner ℝ (actualVelocity (I:=IM) (0 : M → Y) x a) _ = 0
    simp only [vanish,ContinuousLinearMap.zero_apply,inner_zero_right,inner_zero_left,add_zero]
  change σ⁻¹ • metricCrossTerm (I:=IM) F (0 : M → Y) = 0
  rw [cross,smul_zero]

private theorem zero_slot (e : OpenPartialHomeomorph M X) (H : TensorSection (I:=IM) (M:=M))
    (F : M → Y) (σ w price : ℝ) (a d z : X) (inside : z ∈ e.target) (k : ℕ)
    (reg : ContDiffWithinAt ℝ k (quarticPacketComponent e a d H) e.target z)
    (bound : w^k * ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d H) z‖ ≤ price*(‖a‖*‖d‖)) :
    Nonempty (QuarticWeightSlot zeroFourthWeight H F σ w e a d z k price) := by
  let none : Fin 0 → X → ℂ := fun j ↦ Fin.elim0 j
  have same : (fun y ↦ quarticPacketComponent e a d H y -
      quarticPacketComponent e a d (linearStrain (I:=IM) σ F (0 : M → Y)) y -
      ∑ j : Fin 0, (none j y * none j y).re) = quarticPacketComponent e a d H := by
    funext y
    have void : quarticPacketComponent e a d (0 : TensorSection (I:=IM) (M:=M)) y = 0 := rfl
    simp only [zero_strain,void,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  rw [← iteratedFDerivWithin_of_isOpen k e.open_target inside,← same] at bound
  rw [← same] at reg
  exact ⟨⟨e.target,e.open_target,inside,none,none,none,
    fun j ↦ Fin.elim0 j,fun _ _ j ↦ Fin.elim0 j,
    price*(‖a‖*‖d‖),fun _ ↦ 0,reg,fun j ↦ Fin.elim0 j,bound,fun j ↦ Fin.elim0 j,
    by rw [Finset.sum_const_zero,add_zero]⟩⟩

private theorem fourth_regular (A B C : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (a d : X) :
    ContDiffOn ℝ ∞ (quarticPacketComponent e a d (quarticFourthForcing A B C)) e.target := by
  have smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0
  have crossed := metricCrossTerm_chart_contDiffOn e he A.field C.field (smooth A) (smooth C) a d
  have gram := inducedMetric_chart_contDiffOn e he B.field (smooth B) a d
  exact (crossed.add gram).neg

/-- The fourth power of the actual displacement multiplier pays the
entire comparison fee. There is no price for the empty mode list. -/
theorem fourth_weight_of_small_jets
    (A B C : QuarticWeight n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (inside : z ∈ e.target) (m : ℕ)
    (σ h w : ℝ) (hp : 0 < h) (wp : 0 < w)
    (small : ∀ k ≤ m, ∀ a d : X, w^k * ‖iteratedFDeriv ℝ k
      (quarticPacketComponent e a d (quarticFourthForcing A B C)) z‖ ≤
        (16*h^(1/8:ℝ))*(‖a‖*‖d‖)) :
    Nonempty (QuarticWeightPrices 3 (quarticFourthForcing A B C) zeroFourthWeight F
      e z m (Real.sqrt h) σ h w 16 16) := by
  let price := 16*h^(1/8:ℝ)
  refine ⟨⟨0,fun _ ↦ 0,fun _ ↦ price,⟨?_,?_⟩,fun j ↦ Fin.elim0 j,?_,?_,?_⟩⟩
  · change ‖(0:Y)‖ ≤ 0
    rw [norm_zero]
  · intro j _
    change w^j * ‖iteratedFDerivWithin ℝ (j+1) (0 : X → Y) e.target z‖ ≤ 0
    rw [iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
  · rw [Finset.sum_const_zero,add_zero,mul_zero]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg wp.le _))
  · intro k _
    change |Real.sqrt h|^4 * (16*h^(1/8:ℝ)) ≤ 16*h^(2+1/8:ℝ)
    rw [abs_of_nonneg (Real.sqrt_nonneg _),show (Real.sqrt h)^4 = ((Real.sqrt h)^2)^2 by ring,
      Real.sq_sqrt hp.le,Real.rpow_add hp,Real.rpow_two]
    exact le_of_eq (by ring)
  intro k hk a d
  exact zero_slot e (quarticFourthForcing A B C) F σ w price a d z inside k
    ((fourth_regular A B C e he a d z inside).of_le (by simp)) (small k hk a d)

private theorem live_slots {e : OpenPartialHomeomorph M X} {H : TensorSection (I:=IM) (M:=M)}
    {a d z : X} {w price : ℝ} {k : ℕ} (pn : 0 ≤ price)
    (big : price*(‖a‖*‖d‖) < w^k * ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d H) z‖) :
    a ≠ 0 ∧ d ≠ 0 := by
  have nonzero : quarticPacketComponent e a d H ≠ fun _ ↦ (0:ℝ) := by
    intro vanish
    rw [vanish,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero] at big
    exact not_lt_of_ge (mul_nonneg pn (mul_nonneg (norm_nonneg _) (norm_nonneg _))) big
  constructor
  · rintro rfl
    apply nonzero
    funext y
    change chartTensorField e H y 0 d = 0
    rw [map_zero,ContinuousLinearMap.zero_apply]
  rintro rfl
  apply nonzero
  funext y
  change chartTensorField e H y a 0 = 0
  rw [map_zero]

/-- Test at the finest admissible width first. Increasing the width
then only increases the size of this fixed jet. -/
theorem fourth_jet_of_blocked_weight
    (A B C : QuarticWeight n M) (F : M → Y)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (inside : z ∈ e.target) (m r : ℕ)
    (σ h : ℝ) (hp : 0 < h) (unit : h ≤ 1)
    (blocked : ¬ Nonempty (QuarticWeightPrices 3 (quarticFourthForcing A B C)
      zeroFourthWeight F e z m (Real.sqrt h) σ h
      (h^(blockExponent r+2*(blockExponent r/8192))) 16 16)) :
    ∃ k ≤ m, ∃ a d : X, a ≠ 0 ∧ d ≠ 0 ∧ ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
      (16*h^(1/8:ℝ))*(‖a‖*‖d‖) < (h^(blockExponent r+2*β))^k *
        ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d (quarticFourthForcing A B C)) z‖ := by
  let w := h^(blockExponent r+2*(blockExponent r/8192))
  have wp : 0 < w := Real.rpow_pos_of_pos hp _
  obtain ⟨k,hk,a,d,big⟩ : ∃ k ≤ m, ∃ a d : X,
      (16*h^(1/8:ℝ))*(‖a‖*‖d‖) < w^k *
        ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d (quarticFourthForcing A B C)) z‖ := by
    by_contra none
    apply blocked
    exact fourth_weight_of_small_jets A B C F e he z inside m σ h w hp wp
      (fun k hk a d ↦ le_of_not_gt (fun loud ↦ none ⟨k,hk,a,d,loud⟩))
  obtain ⟨left,right⟩ := live_slots (price:=16*h^(1/8:ℝ))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hp.le _)) big
  refine ⟨k,hk,a,d,left,right,?_⟩
  intro β fine
  have narrow : w ≤ h^(blockExponent r+2*β) :=
    Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [fine])
  exact big.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wp.le narrow k)
    (norm_nonneg _))

variable {idx : Type v} [Fintype idx] {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}

section Split
variable {κ : Type*} [DecidableEq κ]

variable [DecidableEq idx] [T2Space M] [CompactSpace M]
  {J S F C₂ C₃ : Type*} {q : ℕ} [Fintype J] [DecidableEq J] [Fintype C₂] [Fintype C₃]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The two registered returns supply the second and third fields
without electing new prices or averages. Only the proposed fourth
weight is set to zero. The same chart, point and jet work for every
allowed purchase width. -/
theorem fourth_jet_after_registered_split
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (raw : Fin 3 → MixedInverseRates)
    (cost₂ cost₃ : NativeGridSeedCosts)
    (budget : 4*(16:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*16+(2:ℝ)^(blocks.block (r+1)).grade*(10*16^2) ≤ (blocks.block r).comparisonPrice)
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r
      (blockExponent r/8192) p) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r+1)).grade
    let live := site.withMaterialPhases phase wave
    ∀ (primary : PrimaryFeedbackComponents live m 1 1)
      (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost₂
        primary.selected primary.selected primary.selected 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost₃
        primary.selected second.output primary.selected 1 C₃),
      ∃ i z, z ∈ live.obs i ∧ ∃ k ≤ m, ∃ a d : X, a ≠ 0 ∧ d ≠ 0 ∧
        ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
          (16*live.amplitude^(1/8:ℝ))*(‖a‖*‖d‖) <
            (live.amplitude^(blockExponent r+2*β))^k *
              ‖iteratedFDeriv ℝ k (quarticPacketComponent (live.chart i) a d
                (quarticFourthForcing primary.selected.weight second.output.weight
                  third.output.weight)) z‖ := by
  intro site m live primary second third
  obtain ⟨i,z,seen,blocked⟩ := blocked_fourth_after_registered_split
    (q:=q) tensor dual basis blocks smooth μ hμ unit sampling windows phase wave
    raw cost₂ cost₃ budget missing primary second third zeroFourthWeight
  have target : z ∈ (live.chart i).target :=
    nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff i) (live.center i) live.scale seen
  exact ⟨i,z,seen,fourth_jet_of_blocked_weight primary.selected.weight second.output.weight
    third.output.weight live.reference (live.chart i)
    (nativeChart_mem_maximalAtlas (live.atlas.smoothChart i) (live.center i) live.scale)
    z target m r live.σ live.amplitude live.positive live.small
    (blocked (blockExponent r/8192) (by linarith))⟩

end Split

#print axioms zeroFourthWeight
#print axioms fourth_weight_of_small_jets
#print axioms fourth_jet_of_blocked_weight
#print axioms fourth_jet_after_registered_split

end CriticalEmbedding.Convergence
end
