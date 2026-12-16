import CriticalEmbedding.Feedback.MeasuredMaterialGeometry
import CriticalEmbedding.Feedback.DivideNormalChart

/-! At the chosen physical state the chart used for the Hermite
synthesis already has the required geometry. The inverse can be
bought at a single centre metric throughout the occupied set. -/

noncomputable section
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)


variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

theorem measured_first_row {Z : Set X} {v : Pos} {J : ℕ} {C : ℝ}
    {f : X → S →L[ℝ] CriticalEmbedding.E k}
    (rows : WeightedJetBound J v Z f C)
    (slope : WeightedJetBound J v Z (fderiv ℝ f) C) :
    WeightedJetBound 1 ⟨1,one_pos⟩ Z f C := by
  refine ⟨rows.1,?_⟩
  intro i hi x hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with e|e <;> subst i
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using reader_zero_le rows x hx
  · change (1:ℝ)^1 * ‖iteratedFDeriv ℝ 1 f x‖ ≤ C
    rw [one_pow,one_mul,norm_iteratedFDeriv_one]
    exact reader_zero_le slope x hx

#print axioms measured_first_row


theorem reached_owner_geometry_at_source_order
    (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
    (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
    (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (par : PhysicalFeedbackParameters n r)
    (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ)
    (high ord : ℕ) (ord_le : ord≤high)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r high p) :
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z O : Set X),
    IsOpen O → O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i →
    ∀ t B K : ℝ, PurchasedNormalRowBounds N met ord Z t B K →
    ∀ v : Pos, (v:ℝ) ≤ 2*t → (v:ℝ) ≤ p.width*p.amplitude^(blocks r).ε →
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead N.stress j‖
    PhysicalSourceRowGeometry N.stress site.slope G N.frame str O O v 1 ord
      (α^2) (max L 1) (fee*B) (1+K) 2 1 := by
  intro site i N met Z O op sub dom seen t B K purchased v fit window G str fee
  have mapPrice := source.carrier_map_prices hs floor i O O Subset.rfl seen (v:ℝ)
    v.property.le window
  change ContDiffOn ℝ ∞ G O ∧ (∀ x ∈ O,Injective (fderiv ℝ G x)) ∧
    (∀ x ∈ O,∀ u : X, α^2*‖u‖^2 ≤ ‖fderiv ℝ G x u‖^2) ∧
    (∀ j ≤ high,∀ x ∈ O,(v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) G x‖ ≤ max L 1) at mapPrice
  have ref : site.reference = (scale:ℝ) • site.G := by
    funext x
    exact (smul_inv_smul₀ scale.property.ne' (site.reference x)).symm
  let D₁ := divideNormalChart (G:=site.G) (τ:=site.slope) N (scale:ℝ) scale.property.ne' ref rfl
  obtain ⟨rows,der,frame⟩ := purchased.2 v fit O sub
  have low := measured_first_row rows der
  have sections (x : X) (hx : x ∈ O) : ∃ R : CriticalEmbedding.E k →L[ℝ] S,
      Function.RightInverse R (D₁.row x) ∧ ‖R‖ ≤ K := by
    have price := purchased.1 x (sub hx)
    exact ⟨_,price.2.1,price.2.2.1⟩
  have paid := geometry_of_measured_sections D₁ O O op (sub.trans dom) Subset.rfl ord v v 1
    (α^2) (max L 1) B B 2 K v.property.le le_rfl ((div_le_one v.property).mpr le_rfl)
    low rows frame sections mapPrice.1 mapPrice.2.1 mapPrice.2.2.1 (fun j hj↦mapPrice.2.2.2 j (hj.trans ord_le))
  exact paid.2.2

theorem reached_owner_geometry
    (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
    (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F₀)
    (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (par : PhysicalFeedbackParameters n r)
    (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ)
    (ord : ℕ)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r ord p) :
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (Z O : Set X),
    IsOpen O → O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i →
    ∀ t B K : ℝ, PurchasedNormalRowBounds N met ord Z t B K →
    ∀ v : Pos, (v:ℝ) ≤ 2*t → (v:ℝ) ≤ p.width*p.amplitude^(blocks r).ε →
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead N.stress j‖
    PhysicalSourceRowGeometry N.stress site.slope G N.frame str O O v 1 ord
      (α^2) (max L 1) (fee*B) (1+K) 2 1 :=
  reached_owner_geometry_at_source_order atlas win centers scale hs blocks g F₀ sm μ L α ρ positive unit floor r p
    par phase tune ord ord le_rfl source

#print axioms reached_owner_geometry
#print axioms reached_owner_geometry_at_source_order

/-- The precise wide observation receipt for the native tape. The position
comes from the same reached correction source, but the row reduction uses
the already purchased derivative rather than paying the row values again.
In particular the row scale and the small factor are both `v`. -/
theorem reached_reference_wide_geometry_at_source_order
    (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
    (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ, Y) ∞ F₀)
    (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (par : PhysicalFeedbackParameters n r)
    (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ)
    (high ord : ℕ) (ord_le : ord≤high)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r high p) :
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (room O Z : Set X),
    IsOpen O → Z ⊆ O → O ⊆ room → room ⊆ N.domain → O ⊆ site.obs i →
    ∀ t B K : ℝ, PurchasedNormalRowBounds N met ord room t B K →
    ∀ v : Pos, (v:ℝ) ≤ 2*t → (v:ℝ) ≤ p.width*p.amplitude^(blocks r).ε →
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead N.stress j‖
    PhysicalSourceRowGeometry N.stress site.σ F N.frame str O Z v v ord
      ((scale:ℝ)^2*α^2) ((scale:ℝ)*max L 1) (fee*B) (1+K) 2 1 := by
  intro site i N met room O Z op sampled sub dom seen t B K purchased v fit window F str fee
  let G := site.G ∘ ((site.chart i).symm : X → M)
  have mapPrice := source.carrier_map_prices hs floor i O Z sampled seen (v:ℝ)
    v.property.le window
  change ContDiffOn ℝ ∞ G O ∧ (∀ x ∈ O,Injective (fderiv ℝ G x)) ∧
    (∀ x ∈ Z,∀ u : X, α^2*‖u‖^2 ≤ ‖fderiv ℝ G x u‖^2) ∧
    (∀ j ≤ high,∀ x ∈ Z,(v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) G x‖ ≤ max L 1) at mapPrice
  let s := (scale:ℝ)
  have sp : 0 < s := scale.property
  have same : F = s • G := by
    funext x
    exact (smul_inv_smul₀ sp.ne' (F x)).symm
  have deriv (x : X) : fderiv ℝ F x = s • fderiv ℝ G x := by
    rw [same,fderiv_const_smul_field]
    all_goals rfl
  have regular : ContDiffOn ℝ ∞ F O := by
    rw [same]
    exact mapPrice.1.const_smul s
  have immersion (x : X) (hx : x ∈ O) : Injective (fderiv ℝ F x) := by
    intro a b eq
    rw [deriv,smul_apply,smul_apply] at eq
    apply mapPrice.2.1 x hx
    simpa only [inv_smul_smul₀ sp.ne'] using congrArg (fun y : Y => s⁻¹ • y) eq
  have gram (x : X) (hx : x ∈ Z) (a : X) :
      s^2*α^2*‖a‖^2 ≤ ‖fderiv ℝ F x a‖^2 := by
    rw [deriv,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg sp.le,
      mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mapPrice.2.2.1 x hx a) (sq_nonneg _)
  have position (j : ℕ) (hj : j ≤ ord) (x : X) (hx : x ∈ Z) :
      (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F x‖ ≤ s*max L 1 := by
    have smooth := mapPrice.1.contDiffAt (op.mem_nhds (sampled hx))
    rw [same,iteratedFDeriv_const_smul_apply (smooth.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg sp.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mapPrice.2.2.2 j (hj.trans ord_le) x hx) sp.le
  obtain ⟨rows,der,frame⟩ := purchased.2 v fit Z (sampled.trans sub)
  have sections (x : X) (hx : x ∈ Z) : ∃ R : CriticalEmbedding.E k →L[ℝ] S,
      Function.RightInverse R (N.row x) ∧ ‖R‖ ≤ K := by
    have price := purchased.1 x (sub (sampled hx))
    exact ⟨_,price.2.1,price.2.2.1⟩
  have original := geometry_of_measured_sections N O Z op (sub.trans dom) sampled ord v v 1
    (s^2*α^2) (s*max L 1) B B 2 K v.property.le le_rfl ((div_le_one v.property).mpr le_rfl)
    (measured_first_row rows der) rows frame sections regular immersion gram position
  exact measured_geometry_from_row_slope N op (sub.trans dom) sampled ord v der original.2.2


/-- The equal-order purchased chart is the original special case. -/
theorem reached_reference_wide_geometry
    (atlas : BufferedScalarAtlas ι₀ n M) (win : MixedPriceGeometry atlas)
    (centers : ι₀ → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff IM 𝓘(ℝ, Y) ∞ F₀)
    (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (par : PhysicalFeedbackParameters n r)
    (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ)
    (ord : ℕ)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ L α ρ r ord p) :
    let site := physicalMixedSite atlas win centers scale hs (blocks r) g F₀ sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    ∀ (i : ι₀) (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (met : S ≃L[ℝ] StrongDual ℝ S) (room O Z : Set X),
    IsOpen O → Z ⊆ O → O ⊆ room → room ⊆ N.domain → O ⊆ site.obs i →
    ∀ t B K : ℝ, PurchasedNormalRowBounds N met ord room t B K →
    ∀ v : Pos, (v:ℝ) ≤ 2*t → (v:ℝ) ≤ p.width*p.amplitude^(blocks r).ε →
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let fee := ∑ j : Fin k, ‖physicalNormalColumnRead N.stress j‖
    PhysicalSourceRowGeometry N.stress site.σ F N.frame str O Z v v ord
      ((scale:ℝ)^2*α^2) ((scale:ℝ)*max L 1) (fee*B) (1+K) 2 1 := by
  exact reached_reference_wide_geometry_at_source_order atlas win centers scale hs blocks g F₀ sm
    μ L α ρ positive unit floor r p par phase tune ord ord le_rfl source
#print axioms reached_reference_wide_geometry_at_source_order
#print axioms reached_reference_wide_geometry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
