import CriticalEmbedding.Feedback.FundedInverseFailure
import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Convergence.PhysicalNormalMeanSourcePrices

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailJets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M idx κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [Fintype idx] [DecidableEq κ]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
local notation "Pos" => {v : ℝ // 0 < v}

/-- The paid width is the physical smoothing width, before the transition
to the coarser of the two oscillatory observation bands. -/
def fundedTailWidth (p : State) (B : TransferBlock) : Pos :=
  ⟨p.width * p.amplitude^B.ε, mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)⟩

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → X} {s : Pos} {g : Reference.Draft.Metric n M} {F : M → Y}
  {μ L α guard : ℝ} {r N : ℕ} {p : State}

theorem PhysicalIterationStandard.funded_tail_width {hs : (s:ℝ) ≤ 1}
    (std : PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ) r p)
    (exp : (blocks.block r).ε = blockExponent r/2048) :
    let b := (fundedTailWidth p (blocks.block r) : ℝ)
    b ≤ 1 ∧ Real.sqrt (p.amplitude^(blockExponent r)) / b ≤
      p.amplitude^(physicalFeedbackMargin r) := by
  intro b
  have hh := p.positive
  have gap := std.feedback_margin exp
  have eq : b = p.amplitude^(p.incomingExponent + (blocks.block r).ε) :=
    (Real.rpow_add hh _ _).symm
  rw [eq,Real.sqrt_eq_rpow,← Real.rpow_mul hh.le,← Real.rpow_sub hh]
  exact ⟨Real.rpow_le_one hh.le p.small.le
    (add_nonneg p.nonnegativeExponent (blocks.block r).ε_pos.le),
    Real.rpow_le_rpow_of_exponent_ge hh p.small.le (by linarith only [gap])⟩

/-- Once the installation is fixed, the tail may buy any finite grade
Q here, even if the correction reader itself was purchased at order N < Q.
The bound does not depend on the later state or the forcing. -/
def fundedTailReferenceLimit (ag : BufferedScalarAtlas idx n M) (c : idx → X)
    (s : Pos) (hs : (s:ℝ) ≤ 1) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (B : TransferBlock) (guard : ℝ) (hg : 0 < guard) (Q : ℕ) : Pos :=
  let buy := exists_physicalComparisonFirstArray_cap ag c s hs F smooth B.grade (Q+1)
    B.ε_pos hg.le
  ⟨buy.choose,buy.choose_spec.1⟩

theorem PhysicalCorrectionOrderAt.funded_tail_reference
    (hs : (s:ℝ) ≤ 1) (smooth : ContMDiff IM IY ∞ F) (hm : 0 < μ) (hu : μ ≤ 1)
    (hg : 0 < guard) (P : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (source : PhysicalCorrectionOrderAt ag c s blocks.block g F μ L α guard r N p)
    (low : ‖p.low ag c s‖ ≤ guard) (Q : ℕ)
    (entry : p.amplitude ≤ (fundedTailReferenceLimit ag c s hs F smooth
      (blocks.block r) guard hg Q : ℝ)) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hm hu r P p windows
    let b := fundedTailWidth p (blocks.block r)
    ∀ i : idx,
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let U := (site.chart i).target
      let Z := site.obs i
      ForcingJet Q b U Z (fderiv ℝ G) (max L 1) ∧
      ForcingJet Q b U Z (fderiv ℝ (fderiv ℝ G)) (max L 1) := by
  intro site b i G U Z
  let B := blocks.block r
  let D := originalTransferDemand g (installedPosition F p.position ((s:ℝ)*μ))
    ((s:ℝ)*μ) p.amplitude
  let T := physicalComparisonFirstArray ag c s B.grade (b:ℝ) μ F p.position D i
  have cap := exists_physicalComparisonFirstArray_cap ag c s hs F smooth B.grade (Q+1)
    B.ε_pos hg.le
  have high := cap.choose_spec.2.2 p.amplitude p.width p.positive entry p.width_pos p.width_le_one
    μ hm.le hu p.position p.smooth low D
  have actual := physicalMixedSite_sourceComparison ag windows.geometry c s hs B g F smooth μ hm hu
    r P.β P.beta_pos.le P.fine_width p windows.phase windows.wavelength
  have ref : site.reference = physicalSourceComparison ag s B g F μ p := actual.1
  have sF : ContMDiff IM IY ∞ (physicalSourceComparison ag s B g F μ p) := by
    rw [← ref]
    exact site.smooth
  have atPoint (z : X) (hz : z ∈ Z) (k : ℕ) :
      ‖iteratedFDeriv ℝ k (fderiv ℝ G) z‖ = ‖iteratedFDeriv ℝ k T z‖ := by
    have same : G = nativeReferenceMap ag c s (physicalSourceComparison ag s B g F μ p) i :=
      actual.2 i
    dsimp only [T,physicalComparisonFirstArray]
    rw [same,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet ag c s _ sF i z hz (k+1) (Nat.succ_ne_zero _)] <;> rfl
  have lowG (z : X) (hz : z ∈ Z) (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 3) :
      ‖iteratedFDeriv ℝ l G z‖ ≤ L :=
    (source.global_comparison_jets hs i z hz).2.1 l hl hl'
  have smoothG : ContMDiff IM IY ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have maximal : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have sg : ContDiffOn ℝ ∞ G U :=
    (smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas maximal)).contDiffOn
  have op : IsOpen U := (site.chart i).open_target
  have s₁ := sg.fderiv_of_isOpen op (m:=∞) (by simp)
  have s₂ := s₁.fderiv_of_isOpen op (m:=∞) (by simp)
  have one : (1:ℝ) ≤ max L 1 := le_max_right _ _
  have nn := zero_le_one.trans one
  have ub : (b:ℝ) ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le B.ε) p.width_le_one).trans
      (Real.rpow_le_one p.positive.le p.small.le B.ε_pos.le)
  have jet (k : ℕ) (hk : k ≤ Q) (z : X) (hz : z ∈ Z) :
      (b:ℝ)^k * ‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ G)) z‖ ≤ max L 1 := by
    rw [norm_iteratedFDeriv_fderiv]
    by_cases zero : k = 0
    · subst k
      rw [pow_zero,one_mul,norm_iteratedFDeriv_fderiv]
      exact (lowG z hz 2 (by decide) (by decide)).trans (le_max_left _ _)
    rw [atPoint z hz]
    exact (high (k+1) (by omega) (by omega) i z hz).trans one
  refine ⟨⟨s₁,s₁.of_le (by simp),nn,?_⟩,⟨s₂,s₂.of_le (by simp),nn,jet⟩⟩
  intro k hk z hz
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_fderiv]
    exact (lowG z hz 1 le_rfl (by decide)).trans (le_max_left _ _)
  | succ k =>
    have prev := jet k (by omega) z hz
    rw [norm_iteratedFDeriv_fderiv] at prev
    rw [pow_succ',mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg b.property.le _) (norm_nonneg _))
      ub).trans prev

#print axioms PhysicalIterationStandard.funded_tail_width
#print axioms PhysicalCorrectionOrderAt.funded_tail_reference

/-- This cut pays a prescribed jet price K from the lower estimate
on the width discrepancy. There is no dependence on the state. -/
def fundedTailJetLimit (r : ℕ) (K : ℝ) (ε : Pos) : Pos :=
  ⟨fixedSourceThreshold |K| (physicalFeedbackMargin r) ε,
    (fixedSourceThreshold_spec (abs_nonneg K) (physicalFeedbackMargin_pos r) ε.property).1⟩

theorem ForcingJet.funded_tail_gain
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {U Z : Set X} {K : ℝ} {b : Pos}
    (jet : ForcingJet N b U Z f K)
    {h d : ℝ} (hp : 0 < h) (hd : 0 ≤ d)
    (ratio : d/(b:ℝ) ≤ h^(physicalFeedbackMargin r))
    (ε : Pos) (cap : h ≤ (fundedTailJetLimit r K ε : ℝ))
    (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ N) (x : X) (hx : x ∈ Z) :
    d^k * ‖iteratedFDeriv ℝ k f x‖ ≤
      (h^(physicalFeedbackMargin r))^(k-1) * (ε:ℝ) := by
  have pay := (fixedSourceThreshold_spec (abs_nonneg K) (physicalFeedbackMargin_pos r)
    ε.property).2.2 h 1 hp cap zero_lt_one le_rfl 1 le_rfl |K| (abs_nonneg K) le_rfl
  simp only [one_mul,pow_one] at pay
  have hn := Real.rpow_nonneg hp.le (physicalFeedbackMargin r)
  calc
    _ = (d/(b:ℝ))^k * ((b:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖) := by
      rw [div_pow]; field_simp [b.property.ne'] <;> ring
    _ ≤ (h^(physicalFeedbackMargin r))^k * |K| :=
      mul_le_mul (pow_le_pow_left₀ (div_nonneg hd b.property.le) ratio k)
        ((jet.budget.2.2 k kn x hx).trans (le_abs_self _))
        (mul_nonneg (pow_nonneg b.property.le _) (norm_nonneg _)) (pow_nonneg hn k)
    _ = (h^(physicalFeedbackMargin r))^(k-1) * (h^(physicalFeedbackMargin r)*|K|) := by
      rw [← mul_assoc,← pow_succ, Nat.sub_add_cancel hk]
    _ ≤ _ := mul_le_mul_of_nonneg_left pay (pow_nonneg hn _)

theorem PhysicalIterationStandard.funded_tail_small
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {U Z : Set X} {K : ℝ} {hs : (s:ℝ) ≤ 1}
    (std : PhysicalIterationStandard ag c s hs blocks.block g F ((s:ℝ)*μ) r p)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (jet : ForcingJet N (fundedTailWidth p (blocks.block r)) U Z f K)
    (ε : Pos) (cap : p.amplitude ≤ (fundedTailJetLimit r K ε : ℝ))
    {d : ℝ} (hd : 0 ≤ d) (band : d ≤ Real.sqrt (p.amplitude^(blockExponent r)))
    (k : ℕ) (hk : 1 ≤ k) (kn : k ≤ N) (x : X) (hx : x ∈ Z) :
    d^k * ‖iteratedFDeriv ℝ k f x‖ ≤ (ε:ℝ) := by
  have paid := std.funded_tail_width (blocks:=blocks) exp
  have ratio := (div_le_div_of_nonneg_right band
    (fundedTailWidth p (blocks.block r)).property.le).trans paid.2
  exact (jet.funded_tail_gain p.positive hd ratio ε cap k hk kn x hx).trans
    (mul_le_of_le_one_left ε.property.le
      (pow_le_one₀ (Real.rpow_nonneg p.positive.le _)
        (Real.rpow_le_one p.positive.le p.small.le (physicalFeedbackMargin_pos r).le)))

#print axioms ForcingJet.funded_tail_gain
#print axioms PhysicalIterationStandard.funded_tail_small
end FundedTailJets
end CriticalEmbedding.Convergence
end
