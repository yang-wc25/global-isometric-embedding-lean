import CriticalEmbedding.Feedback.RecordedFourthJet

/-!
# The two terms of the fourth forcing

At the finest allowed width the prescribed jet is the negative sum of
the cross term of the first and third positions and the Gram term of
the second. Split its lower bound here, then widen the scale with the
same term and same directions.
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

/-- At a specified point and order, either the cross term works at
all purchase exponents or the Gram term does. -/
theorem fourth_term_of_large_jet
    (A B C : QuarticWeight n M) (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (inside : z ∈ e.target)
    (k r : ℕ) (a d : X) (h : ℝ) (hp : 0 < h) (unit : h ≤ 1)
    (big : (16*h^(1/8:ℝ))*(‖a‖*‖d‖) <
      (h^(blockExponent r+2*(blockExponent r/8192)))^k *
        ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d (quarticFourthForcing A B C)) z‖) :
    let loud := fun H : TensorSection (I:=IM) (M:=M) ↦
      ∀ β : ℝ, 2*β ≤ blockExponent r/4096 →
        (8*h^(1/8:ℝ))*(‖a‖*‖d‖) < (h^(blockExponent r+2*β))^k *
          ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d H) z‖
    loud (metricCrossTerm (I:=IM) A.field C.field) ∨
    loud (inducedMetric (I:=IM) B.field) := by
  intro loud
  let cross := metricCrossTerm (I:=IM) A.field C.field
  let gram := inducedMetric (I:=IM) B.field
  let w := h^(blockExponent r+2*(blockExponent r/8192))
  let jet := fun H : TensorSection (I:=IM) (M:=M) ↦
    ‖iteratedFDeriv ℝ k (quarticPacketComponent e a d H) z‖
  have wp : 0 < w := Real.rpow_pos_of_pos hp _
  have smooth (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0
  have left : ContDiffAt ℝ k (quarticPacketComponent e a d cross) z :=
    ((metricCrossTerm_chart_contDiffOn e he A.field C.field (smooth A) (smooth C) a d
      z inside).contDiffAt (e.open_target.mem_nhds inside)).of_le (by simp)
  have right : ContDiffAt ℝ k (quarticPacketComponent e a d gram) z :=
    ((inducedMetric_chart_contDiffOn e he B.field (smooth B) a d
      z inside).contDiffAt (e.open_target.mem_nhds inside)).of_le (by simp)
  have total : jet (quarticFourthForcing A B C) ≤ jet cross + jet gram := by
    change ‖iteratedFDeriv ℝ k (-(quarticPacketComponent e a d cross +
      quarticPacketComponent e a d gram)) z‖ ≤ _
    rw [iteratedFDeriv_neg_apply,norm_neg,iteratedFDeriv_add_apply left right]
    exact norm_add_le _ _
  have widen (H : TensorSection (I:=IM) (M:=M))
      (large : (8*h^(1/8:ℝ))*(‖a‖*‖d‖) < w^k * jet H) : loud H := by
    intro β fine
    have narrow : w ≤ h^(blockExponent r+2*β) :=
      Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [fine])
    exact large.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wp.le narrow k)
      (norm_nonneg _))
  have both : (16*h^(1/8:ℝ))*(‖a‖*‖d‖) < w^k * (jet cross + jet gram) :=
    big.trans_le (mul_le_mul_of_nonneg_left total (pow_nonneg wp.le k))
  by_cases first : (8*h^(1/8:ℝ))*(‖a‖*‖d‖) < w^k * jet cross
  · exact Or.inl (widen cross first)
  exact Or.inr (widen gram (by linarith only [both,not_lt.mp first]))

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

/-- Retain the original fourth jet as well as the single large term.
Both bounds concern the very same outputs of the two registered
returns, on the original observation of their physical site. -/
theorem fourth_term_after_registered_split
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
        loud 16 (quarticFourthForcing primary.selected.weight second.output.weight
          third.output.weight) ∧
        (loud 8 (metricCrossTerm (I:=IM) primary.selected.weight.field third.output.weight.field) ∨
          loud 8 (inducedMetric (I:=IM) second.output.weight.field)) := by
  intro site m live primary second third
  obtain ⟨i,z,seen,k,hk,a,d,left,right,big⟩ := fourth_jet_after_registered_split
    (q:=q) tensor dual basis blocks smooth μ hμ unit sampling windows phase wave
    raw cost₂ cost₃ budget missing primary second third
  have target : z ∈ (live.chart i).target :=
    nativeOuterCutoff_support_in_chart (live.atlas.supportCutoff i) (live.center i) live.scale seen
  refine ⟨i,z,seen,k,hk,a,d,left,right,big,?_⟩
  exact fourth_term_of_large_jet primary.selected.weight second.output.weight third.output.weight
    (live.chart i)
    (nativeChart_mem_maximalAtlas (live.atlas.smoothChart i) (live.center i) live.scale)
    z target k r a d live.amplitude live.positive live.small
    (big (blockExponent r/8192) (by linarith))

end Split

#print axioms fourth_term_of_large_jet
#print axioms fourth_term_after_registered_split

end CriticalEmbedding.Convergence
end
