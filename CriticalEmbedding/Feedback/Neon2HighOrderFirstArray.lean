import CriticalEmbedding.Feedback.Neon2FirstArrayBudget
import CriticalEmbedding.Coefficients.NativeMeasuredProjectionPrices
import CriticalEmbedding.Installation.PolarGap
import CriticalEmbedding.Coefficients.NativeElectedBlockProgram

/-!
# First-Array-Only Arbitrary-Order Row & Frame Jet Bounds (Stage-0 Caps & Later-Stage Band Jets)

Modular zero-blocker slice extracted from `Neon2HighOrderRoomJets.lean`:
- `stage0_firstArrayOrderAt_of_positiveRows`
- `later_firstArrayOrderAt_of_cap`
- `later_highOrder_affine_row_frame_on_band`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedVariables false

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2HighOrderRoomJets

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Endpoint.InvoicePrimitives

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

private theorem clm_norm_le_of_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a b : ℝ} (hxy : ‖x - y‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a + b := by
  have hx : x = (x - y) + y := by
    apply ContinuousLinearMap.ext
    intro v
    exact (sub_add_cancel (x v) (y v)).symm
  calc ‖x‖ = ‖(x - y) + y‖ := congrArg (fun f : E →L[ℝ] F => ‖f‖) hx
       _ ≤ ‖x - y‖ + ‖y‖ := ContinuousLinearMap.opNorm_add_le (x - y) y
       _ ≤ a + b := add_le_add hxy hy

private theorem clm_norm_le_of_dist_le_and_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a b : ℝ} (hxy : _root_.Dist.dist x y ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ ≤ a + b := by
  have h1 : ‖x - y‖ ≤ a := by
    have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
    exact hd.symm ▸ hxy
  exact clm_norm_le_of_sub_le h1 hy

universe u v

section FirstArrayHighOrderRowFrame

/-- At `stage = 0`, combine `OriginalInstalledPositiveRows` (order `G ≥ order`) with
`exists_physicalComparisonFirstArray_perturbation_cap` (cap independent of `Fout`!) to obtain
`FirstArrayOrderAt` up to ANY `order ≤ G`. -/
theorem stage0_firstArrayOrderAt_of_positiveRows
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»]
    (atlas : BufferedScalarAtlas «ι» n M) (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (order : ℕ) {guard : ℝ} (hguard : 0 ≤ guard) :
    ∃ cap > (0 : ℝ), cap < 1 ∧
      ∀ (centers : «ι» → E n) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
        (Fout : M → E (criticalDim n)) (hFout : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fout)
        (μ L α : ℝ), 0 ≤ μ → μ ≤ 1 →
        (∀ i y, y ∈ atlas.observationSet centers s i → ∀ j : ℕ, 1 ≤ j → j ≤ order →
          ‖iteratedFDeriv ℝ (j + 1) (nativePosition (Fout ∘ ((atlas.chart i).symm : E n → M)) (centers i) s) y‖ ≤ 1 / 2) →
        ∀ (state : PhysicalIterationState (n := n) (M := M)),
          PhysicalAnalyticState atlas centers s blocks g Fout μ L α guard 0 state →
          state.amplitude ≤ cap →
          ‖state.low atlas centers s‖ ≤ guard →
          FirstArrayOrderAt atlas centers s blocks g Fout μ L α guard 0 order state := by
  obtain ⟨_, cap, _, hcapPos, hcapLt1, hPerturb⟩ :=
    exists_physicalComparisonFirstArray_perturbation_cap atlas (blocks 0).grade order (blocks 0).ε_pos hguard
  refine ⟨cap, hcapPos, hcapLt1, ?_⟩
  intro centers s hs Fout hFout μ L α hμ0 hμ1 hPosRows state hAnalytic hAmp hLow
  refine ⟨hAnalytic, ?_⟩
  intro i z hz j hj2 hjOrd
  obtain ⟨_, hb1, _, hRows⟩ := hPerturb state.amplitude state.width state.positive hAmp state.width_pos state.width_le_one
  have hRef : (state.width * state.amplitude ^ (blocks 0).ε) ^ (j - 1) *
      ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap atlas centers s Fout i)) z‖ ≤ 1 / 2 := by
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet atlas centers s Fout hFout i z hz (j + 1) (Nat.succ_ne_zero j)]
    have hPow1 : (state.width * state.amplitude ^ (blocks 0).ε) ^ (j - 1) ≤ 1 :=
      pow_le_one₀ (mul_nonneg state.width_pos.le (Real.rpow_nonneg state.positive.le _)) hb1
    exact (mul_le_of_le_one_left (norm_nonneg _) hPow1).trans (hPosRows i z hz j (by omega) hjOrd)
  have hLowPos : ‖atlas.lowPosition centers s state.position state.smooth‖ ≤ guard := hLow
  exact (hRows centers s hs μ hμ0 hμ1 state.position state.smooth hLowPos).2 Fout hFout _ i j hj2 hjOrd z hz hRef

/-- At ANY `stage ≥ 1` (after `Fout`, `centers`, `s` are fixed), `exists_physicalComparisonFirstArray_cap`
immediately gives `FirstArrayOrderAt` up to ANY `order : ℕ`. -/
theorem later_firstArrayOrderAt_of_cap
    {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»]
    (atlas : BufferedScalarAtlas «ι» n M) (centers : «ι» → E n) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (Fout : M → E (criticalDim n)) (hFout : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fout)
    (stage order : ℕ) {guard : ℝ} (hguard : 0 ≤ guard) :
    ∃ cap > (0 : ℝ), cap < 1 ∧
      ∀ (μ L α : ℝ), 0 ≤ μ → μ ≤ 1 →
        ∀ (state : PhysicalIterationState (n := n) (M := M)),
          PhysicalAnalyticState atlas centers s blocks g Fout μ L α guard stage state →
          state.amplitude ≤ cap →
          ‖state.low atlas centers s‖ ≤ guard →
          FirstArrayOrderAt atlas centers s blocks g Fout μ L α guard stage order state := by
  obtain ⟨cap, hcapPos, hcapLt1, hCap⟩ :=
    exists_physicalComparisonFirstArray_cap atlas centers s hs Fout hFout (blocks stage).grade order
      (blocks stage).ε_pos hguard
  refine ⟨cap, hcapPos, hcapLt1, ?_⟩
  intro μ L α hμ0 hμ1 state hAnalytic hAmp hLow
  refine ⟨hAnalytic, ?_⟩
  intro i z hz j hj2 hjOrd
  exact hCap state.amplitude state.width state.positive hAmp state.width_pos state.width_le_one
    μ hμ0 hμ1 state.position state.smooth hLow _ j hj2 hjOrd i z hz

private theorem starProjection_eq_of_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K₁ K₂ : Submodule ℝ V} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by
  subst h; rfl

private theorem scaled_normal_space_eq {n : ℕ} {O : Set (E n)} (opened : IsOpen O)
    (F f₁ : E n → E (criticalDim n)) (hF : ContDiffOn ℝ ∞ F O)
    (s : ℝ) (hs : 0 < s) (offset : E (criticalDim n)) (centered : ∀ z, f₁ z = s⁻¹ • F z - offset) :
    ∀ z ∈ O, firstJetNormal (fderiv ℝ f₁ z) = firstJetNormal (fderiv ℝ F z) := by
  have all : f₁ = fun z => s⁻¹ • F z - offset := funext centered
  have first : EqOn (fderiv ℝ f₁) (fun z => s⁻¹ • fderiv ℝ F z) O := by
    intro z hz
    have hd := ((hF.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    rw [all]
    exact ((hd.const_smul s⁻¹).sub_const offset).fderiv
  intro z hz
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨s⁻¹ • v, map_smul _ _ _⟩
  · rintro ⟨v, rfl⟩
    refine ⟨s • v, ?_⟩
    change s⁻¹ • (fderiv ℝ F z) (s • v) = _
    rw [map_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rfl

private theorem scaled_shape_row_eq {n qFrame : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    {O : Set (E n)} (opened : IsOpen O)
    (F f₁ : E n → E (criticalDim n)) (hF : ContDiffOn ℝ ∞ F O)
    (s : ℝ) (hs : 0 < s) (μ : ℝ) (offset : E (criticalDim n)) (centered : ∀ z, f₁ z = s⁻¹ • F z - offset)
    (U : E qFrame →L[ℝ] E (criticalDim n)) :
    let normRef := fun z => (firstJetNormal (fderiv ℝ f₁ z)).starProjection.comp U
    let physRef := fun z => (firstJetNormal (fderiv ℝ F z)).starProjection.comp U
    let id₀ := fun _ : E n => ContinuousLinearMap.id ℝ (E qFrame)
    EqOn (physicalMaterialShapeRow tensor μ f₁ normRef id₀)
      (physicalMaterialShapeRow tensor (s * μ) F physRef id₀) O := by
  intro normRef physRef id₀ z hz
  have all : f₁ = fun z => s⁻¹ • F z - offset := funext centered
  have smooth : ContDiffOn ℝ ∞ f₁ O := by
    rw [all]; exact (hF.const_smul s⁻¹).sub contDiffOn_const
  have first : EqOn (fderiv ℝ f₁) (fun z => s⁻¹ • fderiv ℝ F z) O := by
    intro y hy
    have hd := ((hF.contDiffAt (opened.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    rw [all]; exact ((hd.const_smul s⁻¹).sub_const offset).fderiv
  have secondReg : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF.fderiv_of_isOpen opened (m := ∞) (by simp)
  have second := (first.eventuallyEq_of_mem (opened.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
  have hd := ((secondReg.contDiffAt (opened.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have two : fderiv ℝ (fderiv ℝ f₁) z = s⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    second.trans (hd.const_smul s⁻¹).fderiv
  have same := scaled_normal_space_eq opened F f₁ hF s hs offset centered z hz
  have hRead : PhysicalRowReading tensor (s * μ) F physRef id₀
      (physicalMaterialShapeRow tensor μ f₁ normRef id₀) z := by
    intro u w
    rw [physicalMaterialShapeRow_read tensor μ f₁ normRef id₀ (smooth.contDiffAt (opened.mem_nhds hz)) u w]
    change μ⁻¹ • ((normRef z).comp (id₀ z)).adjoint
        ((firstJetNormal (fderiv ℝ f₁ z)).starProjection (fderiv ℝ (fderiv ℝ f₁) z u w)) =
      (s * μ)⁻¹ • ((physRef z).comp (id₀ z)).adjoint
        ((firstJetNormal (fderiv ℝ F z)).starProjection (fderiv ℝ (fderiv ℝ F) z u w))
    have hRefEq : normRef z = physRef z := by dsimp only [normRef, physRef]; simp only [same]
    rw [hRefEq]; simp only [same]; rw [two]
    simp only [smul_apply, map_smul, smul_smul, mul_inv_rev]
  exact hRead.eq_material (hF.contDiffAt (opened.mem_nhds hz))

private theorem chart_immersion_of_contMDiff {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (F : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F)
    (imm : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) :
    ContDiffOn ℝ ∞ (F ∘ (e.symm : E n → M)) e.target ∧
    ∀ z ∈ e.target, Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) z) := by
  refine ⟨fun z hz => (((smooth (e.symm z)).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas he hz)).contDiffAt).contDiffWithinAt, ?_⟩
  intro z hz
  have chart : e.MDifferentiable 𝓘(ℝ, E n) 𝓘(ℝ, E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have inv : Injective (inverseChartTangent e z) :=
    (chart.symm.mfderiv_injective hz).comp (tangentSpaceCastModel 𝓘(ℝ, E n) z).symm.injective
  intro v w eq
  rw [fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) v,
    fderiv_chart_repr_apply F e he hz ((smooth _).mdifferentiableAt (by simp)) w] at eq
  exact inv ((imm (e.symm z)) ((tangentSpaceCastModel 𝓘(ℝ, E (criticalDim n)) (F (e.symm z))).injective eq))

private theorem jet_bound_of_positive_jets_and_center {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) {Ω B : Set X} (opened : IsOpen Ω) (sub : B ⊆ Ω) (conv : Convex ℝ B)
    (reg : ContDiffOn ℝ ∞ f Ω) {y : X} (center : y ∈ B) (unit : B ⊆ Metric.closedBall y 1)
    {baseBound firstBound highBound : ℝ} (atCenter : ‖f y‖ ≤ baseBound)
    (first : ∀ z ∈ B, ‖fderiv ℝ f z‖ ≤ firstBound) (J : ℕ) (v : {r : ℝ // 0 < r})
    (positiveJets : ∀ k, 0 < k → k ≤ J → ∀ z ∈ B, (v : ℝ) ^ k * ‖iteratedFDeriv ℝ k f z‖ ≤ highBound) :
    WeightedJetBound J v B f (max (baseBound + firstBound) highBound) := by
  have hbase : 0 ≤ baseBound := (norm_nonneg _).trans atCenter
  have hfirst : 0 ≤ firstBound := (norm_nonneg _).trans (first y center)
  have upper : baseBound + firstBound ≤ max (baseBound + firstBound) highBound := le_max_left _ _
  refine ⟨(add_nonneg hbase hfirst).trans upper, ?_⟩
  intro k hk z hz
  cases k with
  | zero =>
    have along := conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (reg.contDiffAt (opened.mem_nhds (sub hx))).differentiableAt (by simp))
      first center hz
    have short : ‖z - y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using unit hz
    have delta : ‖f z - f y‖ ≤ firstBound := along.trans (mul_le_of_le_one_right hfirst short)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact (calc
      ‖f z‖ = ‖f z - f y + f y‖ := by rw [sub_add_cancel]
      _ ≤ ‖f z - f y‖ + ‖f y‖ := norm_add_le _ _
      _ ≤ baseBound + firstBound := by linarith only [delta, atCenter]).trans upper
  | succ k => exact (positiveJets _ (by omega) hk z hz).trans (le_max_right _ _)

private theorem jet_bound_of_eqOn {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {Ω Z : Set (E n)} {f₁ f₂ : E n → Y} {v : {r : ℝ // 0 < r}} {order : ℕ} {price : ℝ}
    (opened : IsOpen Ω) (inside : Z ⊆ Ω) (agree : EqOn f₁ f₂ Ω)
    (bound : WeightedJetBound order v Z f₂ price) :
    WeightedJetBound order v Z f₁ (1 + price) := by
  have larger : price ≤ 1 + price := by linarith
  refine ⟨bound.1.trans larger, ?_⟩
  intro k hk z hz
  rw [((agree.eventuallyEq_of_mem (opened.mem_nhds (inside hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (bound.2 k hk z hz).trans larger


section LaterStageHighOrder

variable {n : ℕ} {M «ι» : Type u} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- **Later-Stage (`stage ≥ 1`) Arbitrary-Order `J₂` Row & Frame Jets on the Sampled Band**:
Replays `reached_affine_row_on_sampled_band` + `reached_mtj_frame_on_sampled_band_with_orders` taking
ONLY `FirstArrayOrderAt` (no `chartComparisonDemand` beyond `quarticFeedbackOrder`!) at ANY `stage`
and ANY `J₂ ≥ 1`. Since `Fout, αt` are already fixed, its amplitude threshold `entry > 0` goes
straight into `extraCap stage`. -/
theorem later_highOrder_affine_row_frame_on_band
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {hpos : 0 < n} {«D» : NativeInventory 𝓘(ℝ, E n) M n hpos}
    {raw : «D».Inputs → M → ℝ} {z : NativeInteger n hpos (fun _ => 0)}
    {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E := E n) f}
    {g g₀ : Reference.Draft.Metric n M} {h₇ : 7 ≤ n}
    {height : M → E ((n - 2) * (n - 1) / 2)} {hh : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E ((n - 2) * (n - 1) / 2)) ∞ height}
    {s : ℝ} {dist : M → M → ℝ} {cb db : ℝ} {lim : M → ReferenceAmbient n}
    {χ : RetainedSite n («D».beforePulse + 1) → M → ℝ}
    {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
    {fields : ReferencePulseFields (f := f) weight weak}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B}
    {q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {ratios : Fin «D».beforePulse → ℝ} {rp rt strength A fee ηp : ℝ} {u : M → ReferenceAmbient n}
    {place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
      ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A fee ηp u}
    {width : Fin «D».beforePulse → {r : ℝ // 0 < r}} {pulseWidth terminalWidth : {r : ℝ // 0 < r}}
    {doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n := n)
      ((realize (n := n)
        (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
        (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u
          (inventoryHeight «D» height) s place.immersive place.door weak (fun _ _ _ => fields.2.2.2.1 _ _))
        (referenceGraph u (inventoryHeight «D» height) s) width (fun i => A * ratios i) pulseWidth (A * rp)) k).F
      ((realize (n := n)
        (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
        (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u
          (inventoryHeight «D» height) s place.immersive place.door weak (fun _ _ _ => fields.2.2.2.1 _ _))
        (referenceGraph u (inventoryHeight «D» height) s) width (fun i => A * ratios i) pulseWidth (A * rp)) (k + 1)).F}
    {rawSmooth : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (raw j)}
    {core : RetainedSite n («D».beforePulse + 1) → Set M}
    {copies : ClosedCopyPrograms «D».name core d ds}
    {atlas : BufferedScalarAtlas «ι» n M}
    {U : PrefixChartCollars atlas «D».beforePulse}
    {names : Fin (criticalDim n - n) ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {rooms : FundedPolarChartCover atlas U (referencePolarPatch f)}
    {seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
      place.smooth hh place.immersive place.door rooms names}
    {fund cap τ : ℝ} {blocks : PhysicalTransferBlocks atlas}
    (basis₀ : Module.Basis (Fin n) ℝ (E n)) (chart : «ι» → M)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (solve : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1 ≤ strength) (rangeχ : ∀ h, Set.range (χ h) ⊆ Icc 0 1)
    (marked : ∀ h, tsupport (d h) ⊆ interior {x | χ h x = 1})
    (imm : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ReferenceAmbient n) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε
      (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B imm q)
    (hd : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (d h))
    (hsf : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (sf h))
    (hds : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (ds h))
    (hw : ∀ h, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (weight h))
    (L α₀ : ℝ) (hα : 0 < α₀) :
    let H₁ := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength
    let innerData := innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
    let member₄ := fun (i : Fin 4) (x : M) (_ : innerData.weight i x ≠ 0) => fields.2.2.2.1 i x
    let physicalHeight := inventoryHeight «D» height
    let columns := actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
    let valid := actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    let α := fun i : Fin «D».beforePulse => A * ratios i
    let αp := A * rp
    let αt := A * rt
    let st := realize (n := n) innerData columns (referenceGraph u physicalHeight s) width α pulseWidth αp
    let carry := realize_carries innerData columns (referenceGraph u physicalHeight s) width α pulseWidth αp valid doors «D».beforePulse
    let speed := incomingPulseMark innerData columns (referenceGraph u physicalHeight s) (st «D».beforePulse) valid carry pulseWidth
    let time := fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x)
    let table := SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed (materialPulseInterval 4).2.1.le (fun _ _ => (1 : ℝ)) B spray (materialRawDecode q) time
    let lastLift := fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
        width α pulseWidth αp doors x)
    let ψ := originalPaidCopyWeight core copies
    let paidPhase := fun i : Fin («D».beforePulse + 1) => Fin.lastCases innerData.pulsePhase innerData.phase i
    let paidStrength := fundedHistoryStrength «D» χ strength (fun x => (speed x).val)
    let invoice := nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ table lastLift paidPhase paidStrength
    let paid := criticalHistoryColumns «D» h₇ columns
    let physical := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    let pre := historyMap (n := n) innerData paid physical width α pulseWidth αp («D».beforePulse + 1)
    let Fout := terminalInstalledMap table H₁ (fun x => fundedTerminalWeakReader (lastLift x))
      (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength
    let Local := _root_.CriticalEmbedding.Installation.TerminalMetricBudget.Window (ElectedHarmonics.Register n)
      (physicalTerminalLabels H₁) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)
    ∃ Kfast > (0 : ℝ), ∀ (J₂ : ℕ), 1 ≤ J₂ → ∀ (stage : ℕ) (K tol η b : ℝ), 0 < η → 0 < b →
      ∃ entry > (0 : ℝ), ∀ (a : M), a ∈ rooms.centers →
        ∀ (centers : «ι» → E n) (start : Local)
          (small : (terminalWidth : ℝ) ≤ 1) (state : PhysicalIterationState (n := n) (M := M))
          (low : ℝ) (order : ℕ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth : ℝ) * αt) stage state →
        FirstArrayOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage order state →
        (blocks.block stage).ε = blockExponent stage / 2048 →
        J₂ + 514 ≤ order → state.amplitude ≤ entry →
        let i := rooms.chart a
        let pull := fun j : «ι» => ((atlas.chart j).symm : E n → M)
        let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
        let e := native.chart i
        let β := state.width * state.amplitude ^ (blocks.block stage).ε
        let σ := (terminalWidth : ℝ) * αt
        let Fn := installedPosition Fout state.position σ
        let Din := originalTransferDemand g Fn σ state.amplitude
        let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
          native.cutoff state.position Din
        let Fbar := installedPosition Fout pair.1 σ
        let prepared := alignNativeWindow ({start with t := τ, eOld := cap} : Local)
          (centers i) terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
        let startAt := withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ z m raw ε ψ
          (pull i) prepared (fun _ => fund) (fun _ => pulseWidth)
        let w₀ := jetWithNativeTangentLift
          (receiptCarriedWindow (terminalFourierChartData table (pull i)) (terminalDebitChartData H₁ (pull i))
            (fun y => lastLift (pull i y)) id id (fun j => paidPhase j ∘ pull i)
            (fun j => paidStrength j ∘ pull i) (pre ∘ pull i) startAt)
        let V := w₀.point ⁻¹' Metric.ball (atlas.chart i a) (rooms.radius a / 8)
        let w := workingShapeWindow w₀ V V
        let frame := measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
          place.smooth hh place.immersive place.door rooms names seeds width α pulseWidth αp doors a (pull i) w.point
        let f₀ := nativePosition (Fout ∘ pull i) (centers i) terminalWidth
        let f₁ := nativePosition (Fbar ∘ pull i) (centers i) terminalWidth
        let base := terminalCarrierFrame w frame
        let strength₁ := terminalHeldStrength frame w.C
        let moved := carrierTransportedFrame f₀ f₁ base
        let actual := fun z => (moved z).comp (strength₁ z)
        let field := originalSmoothedPolarOperator (width := width) (pulseWidth := pulseWidth)
          (names := names) (rooms := rooms) (seed := seed) (hh := hh) (place := place) (doors := doors)
          (spray := spray) (q := q) (seeds := seeds) (rawSmooth := rawSmooth) (core := core)
          (copies := copies) (U := U) (fund := fund) (cap := cap) (τ := τ)
          (terminalWidth := terminalWidth) tensor blocks a centers start small stage state
        OriginalPolarColumnsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
          (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds)
          (doors := doors) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
          (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a (centers i) start →
        OriginalPolarInitialNormalsAt (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms)
          (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q) (seeds := seeds)
          (doors := doors) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
          (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) i a (centers i) start →
        ∀ y : E n, y ∈ V → ∀ (N : NormalMeanChart S (criticalDim n - n) Fbar e σ), y ∈ N.domain →
          AffineMeasuredShapeChart tensor Fbar e σ y actual N →
          N.row y = field y → fderiv ℝ N.row y = fderiv ℝ field y →
        ∀ metric : S ≃L[ℝ] StrongDual ℝ S, FullMetricRowJetPrice metric (J₂ + 513) K (field y) →
        let old := originalPolarTerminalModel (width := width) (pulseWidth := pulseWidth) (names := names)
          (rooms := rooms) (U := U) (seed := seed) (hh := hh) (place := place) (doors := doors)
          (spray := spray) (q := q) (seeds := seeds) (terminalWidth := terminalWidth) tensor i a (centers i) y
        let fast := originalPolarFastOperator (width := width) (pulseWidth := pulseWidth) (names := names)
          (rooms := rooms) (U := U) (hh := hh) (place := place) (doors := doors)
          (spray := spray) (q := q) (seeds := seeds) (terminalWidth := terminalWidth) tensor basis₀ (chart i) a (centers i) y
        Dist.dist (physicalShapeJetAt field y) (old, fast) < tol →
        ∀ (par : PhysicalFeedbackParameters n stage) (x : ℝ),
          sampledFeedbackBand true par x →
          let t := b * Real.sqrt (state.amplitude ^ x)
          let B₁ := Metric.closedBall y t
          ∃ ht : 0 < t,
            WeightedJetBound J₂ ⟨t, ht⟩ B₁ N.row (tol + Kfast + η) ∧
            WeightedJetBound J₂ ⟨t, ht⟩ B₁ (fderiv ℝ N.row) (tol + Kfast + η) ∧
            WeightedJetBound J₂ ⟨t, ht⟩ B₁ N.frame 2 := by
  classical
  intro H₁ innerData member₄ physicalHeight columns valid α αp αt st carry speed time table lastLift
    ψ paidPhase paidStrength invoice paid physical pre Fout Local
  let qFrame := criticalDim n - n
  let P := max L 1
  have hP : 0 ≤ P := zero_le_one.trans (le_max_right _ _)
  obtain ⟨Kfast, kp, priced⟩ := original_complete_first_pair_price (width := width) (pulseWidth := pulseWidth)
    (names := names) (rooms := rooms) (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q)
    (seeds := seeds) (doors := doors) (rawSmooth := rawSmooth) (U := U) (tensor := tensor)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw
  obtain ⟨Kfast₂, _, buyUnscaled⟩ := reached_unscaled_affine_frame_price (width := width) (pulseWidth := pulseWidth)
    (names := names) (rooms := rooms) (hh := hh) (place := place) (seed := seed) (spray := spray) (q := q)
    (seeds := seeds) (doors := doors) (rawSmooth := rawSmooth) (core := core) (copies := copies) (U := U)
    (fund := fund) (cap := cap) (τ := τ) (terminalWidth := terminalWidth) (tensor := tensor) (blocks := blocks)
    basis₀ chart charts solve hs rangeχ marked imm rad geom rot hd hsf hds hw L α₀ hα
  obtain ⟨gap, hgap, geometry⟩ := rooms.native_interpolation_collars
  refine ⟨max Kfast Kfast₂, kp.trans_le (le_max_left _ _), ?_⟩
  intro J₂ hJ₂ stage K tol η b hη hb
  let Kmax := max Kfast Kfast₂
  obtain ⟨C₁, _, buyRow₁⟩ := AffineMeasuredShapeChart.normalized_weighted_row (n := n) (qFrame := qFrame) (M := M)
    tensor 1 α₀ P hα hP
  obtain ⟨C₂, _, buyRow₂⟩ := AffineMeasuredShapeChart.normalized_weighted_row (n := n) (qFrame := qFrame) (M := M)
    tensor (J₂ + 513) α₀ P hα hP
  obtain ⟨Cf, hCfPos, frameBudget⟩ := exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame J₂ α₀ P hα hP
  obtain ⟨Λ, hΛpos, Q₁, hQ, atState⟩ := buyUnscaled K tol
  let rowPrice := fun (j : ℕ) (p : ℝ) =>
    let V := ∑ i : Fin qFrame, ‖materialRowInsertion tensor i‖ *
      (2 ^ (max 1 j) * (((qFrame : ℝ) * 2) * p) * (|αt⁻¹| * P))
    (1 + ((j : ℝ) + 1) * ((tol + Kmax + V) * K)) * V
  let kernel := fixedSmoothingKernel (volume : Measure (E n)) 1 zero_lt_one 511
  let M₁ := rowPrice 1 C₁ * kernelGainConstant volume kernel J₂ +
    rowPrice (J₂ + 513) C₂ * kernelTailConstant volume kernel 512
  let fee := 1 + |M₁| + |rowPrice (J₂ + 513) C₂|
  let U₀ : ℝ := (qFrame : ℝ) * 2
  let Wf : ℝ := (1 + ((J₂ : ℝ) + 1) * Λ) * (U₀ * Cf)
  have hWf : 0 ≤ Wf := by
    have hΛnn : 0 ≤ Λ := hΛpos.le
    dsimp only [Wf, U₀]
    positivity
  let αexp := blockExponent stage / 1024
  let gain := physicalFeedbackMargin stage - αexp - blockExponent stage / 512
  have aPos : 0 < αexp := div_pos (blockExponent_pos stage) (by norm_num)
  have gPos : 0 < gain := by dsimp only [gain, αexp, physicalFeedbackMargin]; linarith only [blockExponent_pos stage]
  have hFee : 0 ≤ fee := by dsimp only [fee]; positivity
  let roomFee := min (gap / 4) (1 / 4)
  have roomPos : 0 < roomFee := lt_min (by linarith only [hgap]) (by norm_num)
  have targetPos : 0 < min 1 η := lt_min zero_lt_one hη
  have hMf : 0 ≤ b * (1 + Wf) := mul_nonneg hb.le (by linarith)
  obtain ⟨radCap, hRadCap, radiusFee⟩ := feedback_flight_radius_cap stage b Q₁ gap (min 1 η) hb hQ.le hgap targetPos
  let entryRow := min (fixedSourceThreshold 1 αexp roomFee) (fixedSourceThreshold (b * fee) gain (min η 1))
  let entryFrame := min radCap (fixedSourceThreshold (b * (1 + Wf)) gain (min 1 η))
  have hEntryRowPos : 0 < entryRow :=
    lt_min (fixedSourceThreshold_spec (by norm_num : 0 ≤ (1 : ℝ)) aPos roomPos).1
      (fixedSourceThreshold_spec (mul_nonneg hb.le hFee) gPos (lt_min hη zero_lt_one)).1
  have hEntryFramePos : 0 < entryFrame :=
    lt_min hRadCap (fixedSourceThreshold_spec hMf gPos targetPos).1
  refine ⟨min entryRow entryFrame, lt_min hEntryRowPos hEntryFramePos, ?_⟩
  intro a ha centers start small state low order standard source expEq gradeOK smallH
    i pull native e β σ Fn Din pair Fbar prepared startAt w₀ V w frame f₀ f₁ base strength₁ moved actual field
    column initial y inner N yN affine value deriv metric early old fast «near» par x label t B₁
  have smallRowH : state.amplitude ≤ entryRow := smallH.trans (min_le_left _ _)
  have smallFrameH : state.amplitude ≤ entryFrame := smallH.trans (min_le_right _ _)
  let u_sc := β * state.amplitude ^ αexp
  obtain ⟨bw, bu, uh, ub, rootPos, _, _, _, power, pay⟩ :=
    native_flight_interpolation_window standard expEq par x label.floor
  have th : 0 < t := mul_pos hb rootPos
  have qfee₁ : fee * (t / u_sc) ≤ min η 1 := by
    calc _ = (b * fee) * (Real.sqrt (state.amplitude ^ x) / u_sc) := by dsimp only [t]; ring
      _ ≤ _ := pay (b * fee) (mul_nonneg hb.le hFee) (min η 1) (lt_min hη zero_lt_one)
        (smallRowH.trans (min_le_right _ _))
  have oneFee : 1 ≤ fee := by
    dsimp only [fee]
    linarith only [abs_nonneg M₁, abs_nonneg (rowPrice (J₂ + 513) C₂)]
  have tu : t ≤ u_sc := (div_le_one uh).mp <|
    (le_mul_of_one_le_left (div_nonneg th.le uh.le) oneFee).trans (qfee₁.trans (min_le_right _ _))
  have single := native_interpolation_buffer_fee (w := 1) state.positive le_rfl (blockExponent_pos stage)
    roomPos (smallRowH.trans (min_le_left _ _))
  have feas : state.amplitude ^ αexp ≤ roomFee := by simpa only [one_mul] using single
  have smallRatio : state.amplitude ^ αexp ≤ 1 / 4 := feas.trans (min_le_right _ _)
  have smallRun : 4 * u_sc ≤ β := by
    have h := mul_le_mul_of_nonneg_left smallRatio bw.le
    dsimp only [u_sc]; linarith only [h]
  have shifted : u_sc ≤ gap / 4 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le αexp) bu).trans (feas.trans (min_le_left _ _))
  have reach : 4 * u_sc ≤ gap := by linarith only [shifted]
  obtain ⟨_, opCol, roomOK, collar⟩ := geometry a ha centers terminalWidth small
  let O := Metric.ball y (4 * u_sc)
  have target : O ⊆ atlas.observationSet centers terminalWidth i ∩ e.target :=
    fun _ hz => roomOK (collar (4 * u_sc) reach y inner (Metric.ball_subset_closedBall hz))
  have hy : y ∈ O := Metric.mem_ball_self (by linarith only [uh])
  have window : O ⊆ Metric.closedBall y β := fun _ hz => Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hz).le.trans smallRun)
  have wunit : O ⊆ Metric.closedBall y 1 := window.trans (Metric.closedBall_subset_closedBall bu)
  have fastCost : ‖fast‖ ≤ Kmax := ((priced terminalWidth a (centers i) y inner).2).trans (le_max_left _ _)
  have cost : ‖fderiv ℝ field y‖ ≤ tol + Kmax :=
    clm_norm_le_of_dist_le_and_norm_le ((le_max_right (Dist.dist (field y) old) _).trans «near».le) fastCost
  -- Build `lower : WeightedJetBound 1 ⟨1, _⟩ O N.row (rowPrice 1 C₁)` and
  -- `upper : WeightedJetBound (J₂ + 513) ⟨β, bw⟩ O N.row (rowPrice (J₂ + 513) C₂)` from `FirstArrayOrderAt.shape_budget`!
  have tables := source.1.native_tables small
  have hSmoothFbar : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fbar := tables.1
  have hImmFbar : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) Fbar x) := tables.2.1
  obtain ⟨hsF, injF⟩ := chart_immersion_of_contMDiff Fbar hSmoothFbar hImmFbar e (native.maximal i)
  let G := Fbar ∘ (e.symm : E n → M)
  let off := (terminalWidth : ℝ)⁻¹ • Fbar ((atlas.chart i).symm (centers i))
  have centered : (fun z => (terminalWidth : ℝ)⁻¹ • (Fbar ∘ (e.symm : E n → M)) z - off) = f₁ := by
    funext z; exact (smul_sub (terminalWidth : ℝ)⁻¹ _ _).symm
  have hBud1 := source.shape_budget small 1 (by omega) ⟨1, zero_lt_one⟩ le_rfl (Or.inl le_rfl) i O (fun _ hz => (target hz).1)
  have hBudHi := source.shape_budget small (J₂ + 513) (by omega) ⟨β, bw⟩ bu (Or.inr le_rfl) i O (fun _ hz => (target hz).1)
  have injF1 : ∀ z ∈ O, Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (hBud1.1 z hz).2 (u₁ - u₂)
    change α₀ * ‖u₁ - u₂‖ ≤ ‖fderiv ℝ f₁ z (u₁ - u₂)‖ at bound
    rw [map_sub, eq, sub_self, norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  let baseAt := (base y).comp (strength₁ y)
  have col (k : Fin qFrame) : ‖baseAt (EuclideanSpace.single k (1 : ℝ))‖ ≤ 2 := (column k y inner).2.2.1
  have through := transported_frozen_columns (firstJetNormal (fderiv ℝ f₁ y))
    (firstJetNormal (fderiv ℝ f₀ y)) baseAt (fun _ => 2) col
  have capActual : ‖actual y‖ ≤ U₀ := by
    have same : actual y = (GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection
      (firstJetNormal (fderiv ℝ f₀ y)).starProjection).comp baseAt := by ext v; rfl
    rw [same]
    simpa only [U₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using through.2
  have hHnn : 0 ≤ |αt⁻¹| * P := mul_nonneg (abs_nonneg _) hP
  have early₁ : FullMetricRowJetPrice metric 1 K (field y) :=
    ⟨early.1, early.2.1, early.2.2.1, fun j hj => early.2.2.2 j (by omega)⟩
  have lower : WeightedJetBound 1 ⟨1, zero_lt_one⟩ O N.row (rowPrice 1 C₁) := by
    have p := buyRow₁ ⟨1, zero_lt_one⟩ terminalWidth αt Fbar e off O O Metric.isOpen_ball Subset.rfl
      (hsF.mono (fun _ hz => (target hz).2)) (by rw [centered]; exact injF1)
      (by rw [centered]; exact fun z hz => (hBud1.1 z hz).2)
      (by rw [centered, max_self]; exact hBud1.2.1) (|αt⁻¹| * P) hHnn
      (by rw [centered, max_self]; exact hBud1.2.2) y hy wunit actual U₀ capActual N affine metric K
      (value.symm ▸ early₁) field (tol + Kmax) deriv (by simpa only [one_mul] using cost)
    simpa only [rowPrice, max_self, U₀] using p
  have upper : WeightedJetBound (J₂ + 513) ⟨β, bw⟩ O N.row (rowPrice (J₂ + 513) C₂) := by
    have hMaxEq : max 1 (J₂ + 513) = J₂ + 513 := by omega
    have p := buyRow₂ ⟨β, bw⟩ terminalWidth αt Fbar e off O O Metric.isOpen_ball Subset.rfl
      (hsF.mono (fun _ hz => (target hz).2)) (by rw [centered]; exact injF1)
      (by rw [centered]; exact fun z hz => (hBudHi.1 z hz).2)
      (by rw [centered, hMaxEq]; exact hBudHi.2.1) (|αt⁻¹| * P) hHnn
      (by rw [centered, hMaxEq]; exact hBudHi.2.2) y hy window actual U₀ capActual N affine metric K
      (value.symm ▸ early) field (tol + Kmax) deriv
      ((mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ field y)) bu).trans cost)
    simpa only [rowPrice, U₀] using p
  -- Row & derivative bounds via `normal_row_price_on_refined_ball` + `normal_derivative_on_feedback_ball`
  have smRow : ContDiffOn ℝ ∞ N.row O :=
    (AffineMeasuredShapeChart.row_smooth_of_immersion tensor Fbar e σ y actual N affine hsF injF).mono
      (fun _ hz => (target hz).2)
  have valFirst (z : E n) (hz : z ∈ O) : ‖fderiv ℝ N.row z‖ ≤ rowPrice 1 C₁ := by
    simpa only [one_pow, one_mul, norm_iteratedFDeriv_one] using lower.2 1 le_rfl z hz
  have qfee := qfee₁.trans (min_le_left _ _)
  have denom₁ : 1 + M₁ ≤ fee := by
    dsimp only [fee]; linarith only [le_abs_self M₁, abs_nonneg (rowPrice (J₂ + 513) C₂)]
  have fine : (1 + M₁) * (t / u_sc) ≤ η :=
    (mul_le_mul_of_nonneg_right denom₁ (div_nonneg th.le uh.le)).trans qfee
  let Rhi := rowPrice (J₂ + 513) C₂
  have oldFee : ‖old‖ ≤ Kmax := ((priced terminalWidth a (centers i) y inner).1).trans (le_max_left _ _)
  have atY : ‖N.row y‖ ≤ tol + Kmax := by
    rw [value]
    exact clm_norm_le_of_dist_le_and_norm_le ((le_max_left _ (Dist.dist (fderiv ℝ field y) fast)).trans «near».le) oldFee
  have inO : Metric.closedBall y u_sc ⊆ O := fun z hz => show Dist.dist z y < 4 * u_sc from
    lt_of_le_of_lt hz (by linarith only [uh])
  have paidRow : WeightedJetBound (max 1 J₂) ⟨β, bw⟩ (Metric.closedBall y u_sc) N.row Rhi :=
    ⟨upper.1, fun j hj z hz => upper.2 j (by omega) z (inO hz)⟩
  have dF := fun z (hz : z ∈ Metric.closedBall y u_sc) =>
    (smRow.contDiffAt (Metric.isOpen_ball.mem_nhds (inO hz))).differentiableAt (by simp)
  have rr := normal_row_price_on_refined_ball N.row y J₂ ⟨β, bw⟩ u_sc uh Rhi paidRow dF (tol + Kmax) η atY hη
  have ok : 1 + Rhi ≤ fee := by
    dsimp only [fee, Rhi]; linarith only [abs_nonneg M₁, le_abs_self (rowPrice (J₂ + 513) C₂)]
  have smallRow : (1 + Rhi) * (t / β) ≤ η :=
    ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left th.le uh ub) (by linarith only [upper.1] : 0 ≤ 1 + Rhi)).trans
      (mul_le_mul_of_nonneg_right ok (div_nonneg th.le uh.le))).trans qfee
  have smallMul : t * (1 + Rhi) ≤ η * β := (div_le_iff₀ bw).mp (by
    calc t * (1 + Rhi) / β = (1 + Rhi) * (t / β) := by ring
      _ ≤ η := smallRow)
  have rowResult := rr.2 ⟨t, th⟩ (le_min tu (le_min (tu.trans ub)
    ((le_div_iff₀ (by linarith only [upper.1] : 0 < 1 + Rhi)).mpr smallMul)))
  have derivResult := normal_derivative_on_feedback_ball N.row y J₂ hJ₂ ⟨β, bw⟩ ⟨u_sc, uh⟩ ⟨t, th⟩ tu power
    (rowPrice 1 C₁) (tol + Kmax) Rhi η hη smRow valFirst lower.1 (deriv.symm ▸ cost) upper fine
  -- Frame bound `WeightedJetBound J₂ ⟨t, th⟩ B₁ N.frame 2` via `frameBudget` + `reached_unscaled_affine_frame_price`
  let O_col := (fun z : E n => centers i + (terminalWidth : ℝ) • z) ⁻¹'
    Metric.ball (atlas.chart i a) (rooms.radius a / 4)
  have yOcol : y ∈ O_col := collar 0 hgap.le y inner (Metric.mem_closedBall_self le_rfl)
  obtain ⟨l_aff, _, frameEq, slopeL, _, around⟩ := atState a centers start small stage state low
    source.1 column O_col opCol roomOK y inner yOcol N affine value deriv metric early₁ «near»
  obtain ⟨_, unitT, withinT, feeFrame⟩ :=
    radiusFee state.positive state.small.le (smallFrameH.trans (min_le_left _ _)) label.floor
  have retain : B₁ ⊆ O_col := collar t withinT y inner
  obtain ⟨_, lipFrame⟩ := around t th.le unitT retain
  have oscFrame (z : E n) (hz : z ∈ B₁) : ‖N.frame z - N.frame y‖ ≤ min 1 η :=
    (lipFrame z hz).trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) hQ.le).trans feeFrame)
  have paidF : (1 + Wf) * (t / u_sc) ≤ min 1 η := by
    calc _ = (b * (1 + Wf)) * (Real.sqrt (state.amplitude ^ x) / u_sc) := by dsimp only [t]; ring
      _ ≤ _ := pay (b * (1 + Wf)) hMf (min 1 η) targetPos (smallFrameH.trans (min_le_right _ _))
  have wholeF : (1 + Wf) * (t / β) ≤ min 1 η :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left th.le uh ub) (by linarith only [hWf])).trans paidF
  have ratioF : t / β ≤ 1 :=
    (le_mul_of_one_le_left (div_nonneg th.le bw.le) (by linarith only [hWf] : 1 ≤ 1 + Wf)).trans
      (wholeF.trans (min_le_left _ _))
  have fitsF : t ≤ β := (div_le_one bw).mp ratioF
  have hBudJ := source.shape_budget small J₂ (by omega) ⟨β, bw⟩ bu (Or.inr le_rfl) i O_col (fun _ hz => (roomOK hz).1)
  have sfCol : ContDiffOn ℝ ∞ f₁ O_col := by
    rw [← centered]
    exact ((hsF.mono (fun _ hz => (roomOK hz).2)).const_smul _).sub contDiffOn_const
  have injCol : ∀ z ∈ O_col, Injective (fderiv ℝ f₁ z) := by
    intro z hz u₁ u₂ eq
    by_contra ne
    have bound := (hBudJ.1 z hz).2 (u₁ - u₂)
    change α₀ * ‖u₁ - u₂‖ ≤ ‖fderiv ℝ f₁ z (u₁ - u₂)‖ at bound
    rw [map_sub, eq, sub_self, norm_zero] at bound
    exact (not_lt_of_ge bound) (mul_pos hα (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  let refN := fun z => (firstJetNormal (fderiv ℝ f₁ z)).starProjection.comp (actual y)
  let A_aff := fun z => (ContinuousLinearMap.id ℝ (E qFrame) + l_aff (z - y)).adjoint
  have sameFrame : EqOn N.frame (fun z => (refN z).comp (A_aff z)) O_col := by
    intro z hz
    rw [frameEq]
    have plane := scaled_normal_space_eq opCol (Fbar ∘ (e.symm : E n → M)) f₁ (hsF.mono (fun _ h => (roomOK h).2))
      terminalWidth terminalWidth.property off (fun w => congrFun centered.symm w) z hz
    exact congrArg (fun P => (P.comp (actual y)).comp (A_aff z)) (starProjection_eq_of_eq plane.symm)
  have fullF := frameBudget ⟨β, bw⟩ O_col B₁ opCol retain f₁ sfCol injCol
    (fun z hz v => (hBudJ.1 z (retain hz)).2 v)
    ⟨hBudJ.2.1.1, fun k hk z hz => hBudJ.2.1.2 k hk z (retain hz)⟩
    (actual y) U₀ capActual y (Metric.closedBall_subset_closedBall fitsF) l_aff Λ
    ((mul_le_of_le_one_left (norm_nonneg l_aff) bu).trans slopeL)
  obtain ⟨_, centerUpper, _⟩ := reached_polar_normal_frame_two_sided
    (width := width) (pulseWidth := pulseWidth) (names := names) (rooms := rooms) (hh := hh) (place := place)
    (seed := seed) (spray := spray) (q := q) (seeds := seeds) (doors := doors) (rawSmooth := rawSmooth)
    (core := core) (copies := copies) (U := U) (fund := fund) (cap := cap) (τ := τ)
    (terminalWidth := terminalWidth) (tensor := tensor) a centers start Fbar hSmoothFbar hImmFbar
    small y initial inner σ N yN affine
  have frameBound : WeightedJetBound J₂ ⟨t, th⟩ B₁ N.frame 2 := by
    refine ⟨by norm_num, ?_⟩
    intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      have hle := clm_norm_le_of_sub_le ((oscFrame z hz).trans (min_le_left _ _)) centerUpper
      linarith only [hle]
    | succ k =>
      have hβ : β ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) N.frame z‖ ≤ Wf := by
        rw [((sameFrame.eventuallyEq_of_mem (opCol.mem_nhds (retain hz))).iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
        exact fullF.2 (k + 1) hk z hz
      have smaller : (t / β) ^ (k + 1) ≤ t / β := by
        simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg th.le bw.le) ratioF (Nat.zero_lt_succ k)
      have hstep : t ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) N.frame z‖ ≤ min 1 η := by
        calc _ = (t / β) ^ (k + 1) * (β ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) N.frame z‖) := by
              rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ bw.ne']
          _ ≤ (t / β) ^ (k + 1) * Wf := mul_le_mul_of_nonneg_left hβ (pow_nonneg (div_nonneg th.le bw.le) _)
          _ ≤ (t / β) * Wf := mul_le_mul_of_nonneg_right smaller hWf
          _ ≤ (1 + Wf) * (t / β) := by nlinarith only [div_nonneg th.le bw.le]
          _ ≤ min 1 η := wholeF
      exact (hstep.trans (min_le_left _ _)).trans (by norm_num)
  exact ⟨th, rowResult.2, derivResult.2, frameBound⟩

end LaterStageHighOrder

end FirstArrayHighOrderRowFrame

end CriticalEmbedding.Feedback.Neon2HighOrderRoomJets
