import CriticalEmbedding.Feedback.RecordedFourthTerms

/-!
# Actual products in an unpaid fourth slot

At the finest width choose one summand of the chart Leibniz bound.
Its two derivative orders add to the original order plus two. Keep
those orders, the observation and the selected fields when widening.

The separate movement budgets of the first three weights do not
supply a joint bound at this scale. After the powers of the step
cancel, their factors permit a loss of h^(-1/20) times width^(-3)
in each product. The lower bounds below do not contradict that loss.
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

private theorem large_summand (k r : ℕ) (h R : ℝ) (hp : 0 < h) (unit : h ≤ 1)
    (A B : ℕ → ℝ) (nonneg : ∀ j, 0 ≤ A j * B (k-j))
    (big : R < (h^(blockExponent r+2*(blockExponent r/8192)))^k *
      ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) * A j * B (k-j)) :
    ∃ j ≤ k, ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
      let w := h^(blockExponent r+2*β)
      R < 2^k * ((w^j * A j) * (w^(k-j) * B (k-j))) := by
  let w := h^(blockExponent r+2*(blockExponent r/8192))
  have wp : 0 < w := Real.rpow_pos_of_pos hp _
  obtain ⟨j,hj,best⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun i ↦ A i * B (k-i)) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have order : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have bound : (∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * A i * B (k-i)) ≤
      2^k * (A j * B (k-j)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * (A j * B (k-j)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (best i hi) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]; norm_num
  refine ⟨j,order,?_⟩
  intro β fine v
  have narrow : w ≤ v :=
    Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [fine])
  calc
    R < w^k * (2^k * (A j * B (k-j))) :=
      big.trans_le (mul_le_mul_of_nonneg_left bound (pow_nonneg wp.le _))
    _ ≤ v^k * (2^k * (A j * B (k-j))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wp.le narrow k)
        (mul_nonneg (by positivity) (nonneg j))
    _ = _ := by
      rw [show v^k = v^j * v^(k-j) by rw [← pow_add,Nat.add_sub_of_le order]]
      ring

open scoped Topology

private theorem gram_jet (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target)
    (P : M → Y) (smooth : ContMDiff IM IY ∞ P) (a d : X) (k : ℕ) :
    let F := P ∘ (e.symm : X → M)
    ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d (inducedMetric (I:=IM) P)) z‖ ≤
      (‖a‖ * ‖d‖) * ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) *
        ‖iteratedFDeriv ℝ (j+1) F z‖ * ‖iteratedFDeriv ℝ (k-j+1) F z‖ := by
  intro F
  have regular : ContDiffOn ℝ ∞ F e.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have same : quarticPacketComponent e a d (inducedMetric (I:=IM) P) =ᶠ[𝓝 z]
      fun y ↦ inner ℝ (fderiv ℝ F y a) (fderiv ℝ F y d) := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    dsimp only [F]
    simp only [fderiv_chart_repr_apply P e he hy (smooth.contMDiffAt.mdifferentiableAt (by simp))]
    rfl
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  exact gramPair_jet_le e.open_target hz F F regular regular a d k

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

/-- The split order is selected once for the same observation, original
fourth forcing and large term, before varying the purchase exponent. -/
theorem fourth_product_after_registered_split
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
        let loud := fun (L : ℝ) (H : TensorSection (I:=IM) (M:=M)) ↦
          ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
            (L*live.amplitude^(1/8:ℝ))*(‖a‖*‖d‖) <
              (live.amplitude^(blockExponent r+2*β))^k *
                ‖iteratedFDeriv ℝ k (quarticPacketComponent (live.chart i) a d H) z‖
        let speed := fun (W : QuarticWeight n M) (j : ℕ) ↦
          ‖iteratedFDeriv ℝ (j+1) (W.field ∘ ((live.chart i).symm : X → M)) z‖
        let hit := fun (L : ℝ) (P Q : QuarticWeight n M) ↦
          ∃ j ≤ k, ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
            let w := live.amplitude^(blockExponent r+2*β)
            L*live.amplitude^(1/8:ℝ) < 2^k*((w^j*speed P j)*(w^(k-j)*speed Q (k-j)))
        let A := primary.selected.weight
        let B := second.output.weight
        let C := third.output.weight
        loud 16 (quarticFourthForcing A B C) ∧
        ((loud 8 (metricCrossTerm (I:=IM) A.field C.field) ∧ hit 4 A C) ∨
         (loud 8 (inducedMetric (I:=IM) B.field) ∧ hit 8 B B)) := by
  intro site m live primary second third
  obtain ⟨i,z,seen,k,hk,a,d,left,right,big,term⟩ := fourth_term_after_registered_split
    (q:=q) tensor dual basis blocks smooth μ hμ unit sampling windows phase wave
    raw cost₂ cost₃ budget missing primary second third
  refine ⟨i,z,seen,k,hk,a,d,left,right,?_⟩
  intro loud speed hit A B C
  refine ⟨big,?_⟩
  let e := live.chart i
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff i) (live.center i) live.scale seen
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (live.atlas.smoothChart i) (live.center i) live.scale
  have regular (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0
  let h := live.amplitude
  let w := h^(blockExponent r+2*(blockExponent r/8192))
  have wn : 0 ≤ w^k := pow_nonneg (Real.rpow_nonneg live.positive.le _) k
  let total := fun (P Q : QuarticWeight n M) ↦
    ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) * speed P j * speed Q (k-j)
  rcases term with cross | gram
  · refine Or.inl ⟨cross,large_summand k r h (4*h^(1/8:ℝ)) live.positive live.small
      (speed A) (speed C) (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_⟩
    have up := metricCrossTerm_chart_jet_le e he A.field C.field (regular A) (regular C)
      z a d target k
    have charge := (cross (blockExponent r/8192) (by linarith)).trans_le
      (mul_le_mul_of_nonneg_left up wn)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(‖a‖*‖d‖) by positivity)
    change 2*(‖a‖*‖d‖)*(4*h^(1/8:ℝ)) < 2*(‖a‖*‖d‖)*(w^k*total A C)
    rw [mul_left_comm (2*(‖a‖*‖d‖)) (w^k),
      show 2*(‖a‖*‖d‖)*(4*h^(1/8:ℝ)) = (8*h^(1/8:ℝ))*(‖a‖*‖d‖) by ring]
    exact charge
  refine Or.inr ⟨gram,large_summand k r h (8*h^(1/8:ℝ)) live.positive live.small
    (speed B) (speed B) (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_⟩
  have up := gram_jet e he z target B.field (regular B) a d k
  have charge := (gram (blockExponent r/8192) (by linarith)).trans_le
    (mul_le_mul_of_nonneg_left up wn)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ‖a‖*‖d‖ by positivity)
  change (‖a‖*‖d‖)*(8*h^(1/8:ℝ)) < (‖a‖*‖d‖)*(w^k*total B B)
  rw [mul_left_comm (‖a‖*‖d‖) (w^k),mul_comm (‖a‖*‖d‖) (8*h^(1/8:ℝ))]
  exact charge

end Split

#print axioms fourth_product_after_registered_split

end CriticalEmbedding.Convergence
end
