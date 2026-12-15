import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-!
# Slopes above the physical correction order

The source supplies the low first-array table. For higher derivatives
the observation is instead on the originally elected map and on the
difference made by the actual smoothing.  Both costs use the same scale.
-/

noncomputable section

open Set Function Filter Bundle Manifold IsManifold Matrix
open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_slope_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {now prior : V} {w μ A B : ℝ} {l : ℕ}
    (wp : 0 < w) (wu : w ≤ 1) (hp : 0 < μ) (hu : μ ≤ 1)
    (original : w^l * ‖μ⁻¹ • prior‖ ≤ A)
    (moved : w^(l-1) * ‖μ⁻¹ • (now-prior)‖ ≤ B) :
    w^(l+1) * ‖now‖ ≤ A+B := by
  have first : ‖now‖ ≤ ‖μ⁻¹ • now‖ := by
    calc
      ‖now‖ = ‖μ • (μ⁻¹ • now)‖ := by rw [smul_inv_smul₀ hp.ne']
      _ = μ * ‖μ⁻¹ • now‖ := by rw [norm_smul,Real.norm_of_nonneg hp.le]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hu
  have split : ‖μ⁻¹ • now‖ ≤ ‖μ⁻¹ • prior‖ + ‖μ⁻¹ • (now-prior)‖ := by
    rw [smul_sub]
    calc
      _ = ‖μ⁻¹ • prior + (μ⁻¹ • now - μ⁻¹ • prior)‖ := congrArg norm (by abel)
      _ ≤ _ := norm_add_le _ _
  apply (mul_le_mul_of_nonneg_left (first.trans split) (pow_nonneg wp.le (l+1))).trans
  rw [mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one wp.le wu (Nat.le_succ l))
      (norm_nonneg _)).trans original)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one wp.le wu (show l-1 ≤ l+1 by omega))
      (norm_nonneg _)).trans moved)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {qFrame : ℕ} {idx : Type*} [Fintype idx]
  (atlas : BufferedScalarAtlas idx n M)
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- The high price is fixed before the original installation and before
the reached center. The correction order may be strictly less than J. -/
theorem registered_native_slope_price (m J : ℕ) (L bill guard : ℝ) :
    ∃ P > (0:ℝ), max L 1 ≤ P ∧
    ∀ (c : idx → Model) (s : Scale) (unit : (s:ℝ) ≤ 1) (block : ℕ → TransferBlock)
      (g : Reference.Draft.Metric n M) (F : M → Target) (μ a : ℝ),
      ContMDiff IM 𝓘(ℝ,Target) ∞ F → 0 < μ → μ ≤ 1 →
    ∀ (r order : ℕ) (state : State),
      (block r).grade = m → ‖state.low atlas c s‖ ≤ guard →
      PhysicalCorrectionOrderAt atlas c s block g F μ L a guard r order state →
      let w := state.width*state.amplitude^(block r).ε
      ∀ wp : 0 < w, w ≤ 1 → 2*w ≤ atlas.radius →
      let native := TransferAtlas.ofBufferedScalarAtlas atlas c s unit
      let σ := (s:ℝ)*μ
      let demand := originalTransferDemand g (installedPosition F state.position σ) σ state.amplitude
      let pair := smoothedCorrectionPair (block r).grade w native.part native.chart native.cutoff
        state.position demand
      let Fbar := installedPosition F pair.1 σ
      ∀ i, let K := atlas.observationSet c s i
        let prior := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : Model → M)) (c i) s
        (∀ l, 0 < l → l ≤ J → ∀ z ∈ K,
          w^l * ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior z‖ ≤ bill+2) →
        WeightedJetBound 1 ⟨1,zero_lt_one⟩ K (fderiv ℝ fn) P ∧
        WeightedJetBound J ⟨w,wp⟩ K (fderiv ℝ fn) P := by
  obtain ⟨C,hC,changeAt⟩ := exists_normalized_comparison_displacement_price atlas m J
  let P := max (max L 1) (bill+2+C*guard)
  have hL : max L 1 ≤ P := le_max_left _ _
  have pos : 0 < P := zero_lt_one.trans_le ((le_max_right _ _).trans hL)
  refine ⟨P,pos,hL,?_⟩
  intro c s unit block g F μ a smooth hp hu r order state grade low source w wp wu radius
    native σ demand pair Fbar i K prior fn base
  have raw := source.native_source unit
  have first (k : ℕ) (hk : k ≤ 1) (z : Model) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ k (fderiv ℝ fn) z‖ ≤ P :=
    ((raw.2.2 i z hz).2.1 k (hk.trans (by decide))).trans ((le_max_left _ _).trans hL)
  refine ⟨⟨pos.le,?_⟩,⟨pos.le,?_⟩⟩
  · intro k hk z hz
    simpa only [one_pow,one_mul] using first k hk z hz
  intro k hk z hz
  by_cases small : k ≤ 1
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ wp.le wu)).trans (first k small z hz)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have positive : 0 < l := by omega
  have covered : l ≤ J := by omega
  let physical := smoothedCorrectionPair (block r).grade ((s:ℝ)*w) atlas.part atlas.chart
    atlas.cutoff state.position demand
  have same : pair = physical :=
    smoothedCorrectionPair_eq_physical atlas c s (block r).grade wp state.position demand
  have delta : w^(l-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn z-
      iteratedFDeriv ℝ (l+2) prior z)‖ ≤ C*guard := by
    rw [← grade] at changeAt
    dsimp only [fn,Fbar]
    rw [same]
    exact (changeAt c s unit w wp wu radius μ hp F state.position smooth state.smooth demand
      i z hz l covered).trans (mul_le_mul_of_nonneg_left low hC.le)
  rw [norm_iteratedFDeriv_fderiv]
  exact (registered_slope_sum wp wu hp hu (base l positive covered z hz) delta).trans (le_max_right _ _)

/-- Adding back the origin changes none of the derivatives used by the
position receipt. This is the exact native reference of the mixed site. -/
theorem registered_offset_jets (c : idx → Model) (s : Scale) (unit : (s:ℝ) ≤ 1)
    (F : M → Target) (i : idx) (a P : ℝ) (J : ℕ) (w : Scale)
    (smooth : ContMDiff IM 𝓘(ℝ,Target) ∞ F)
    (full : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Target) F x)) (positive : 0 < a) :
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s unit
    let e := native.chart i
    let fn := nativePosition (F ∘ ((atlas.chart i).symm : Model → M)) (c i) s
    let G := ((s:ℝ)⁻¹ • F) ∘ (e.symm : Model → M)
    let K := atlas.observationSet c s i
    (∀ z ∈ K, ∀ v : Model, a*‖v‖ ≤ ‖fderiv ℝ fn z v‖) →
    WeightedJetBound J w K (fderiv ℝ fn) P →
    ∀ O ⊆ K ∩ e.target, ∀ b : Scale, (b:ℝ) ≤ w →
      ContDiffOn ℝ ∞ G O ∧ (∀ z ∈ O, Injective (fderiv ℝ G z)) ∧
      (∀ z ∈ O, ∀ v : Model, a^2*‖v‖^2 ≤ ‖fderiv ℝ G z v‖^2) ∧
      ∀ l ≤ J, ∀ z ∈ O, (b:ℝ)^l*‖iteratedFDeriv ℝ (l+1) G z‖ ≤ P := by
  intro native e fn G K lower bound O inside b width
  let origin := (s:ℝ)⁻¹ • F ((atlas.chart i).symm (c i))
  have same : fderiv ℝ fn = fderiv ℝ G := by
    funext z
    have around : fn =ᶠ[𝓝 z] (fun y ↦ G y-origin) :=
      Filter.Eventually.of_forall (fun y ↦ smul_sub (s:ℝ)⁻¹ _ _)
    exact around.fderiv_eq.trans (fderiv_sub_const origin)
  have reg := (prepaid_physical_chart_immersion F smooth full e (native.maximal i)).1
  have regular : ContDiffOn ℝ ∞ G O :=
    (reg.const_smul ((s:ℝ)⁻¹)).mono (fun _ hz ↦ (inside hz).2)
  have floor (z : Model) (hz : z ∈ O) (v : Model) : a*‖v‖ ≤ ‖fderiv ℝ G z v‖ := by
    rw [←same]
    exact lower z (inside hz).1 v
  refine ⟨regular,?_,?_,?_⟩
  · intro z hz v u eq
    by_contra diff
    have nonzero := (mul_pos positive (norm_pos_iff.mpr (sub_ne_zero.mpr diff))).trans_le
      (floor z hz (v-u))
    rw [map_sub,eq,sub_self,norm_zero] at nonzero
    exact (lt_irrefl _) nonzero
  · intro z hz v
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg positive.le (norm_nonneg _)) (floor z hz v) 2
  · intro l hl z hz
    rw [← norm_iteratedFDeriv_fderiv, ←same]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.property.le width l)
      (norm_nonneg _)).trans (bound.2 l hl z (inside hz).1)

/-- A full measured shape row at the center detects every original
column, including when the large a priori size of those columns would
not by itself give the unit frame bound. -/
theorem registered_projected_frame_injective
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (μ : ℝ) (fn : Model → Target)
    (U : ObsOut →L[ℝ] Target) (y : Model) (smooth : ContDiffAt ℝ ∞ fn y) :
    let ref := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
    let row := physicalMaterialShapeRow tensor μ fn ref (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut)
    Surjective (row y) → Injective U := by
  intro ref row onto
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have vanishes : ref y v = 0 := by simp only [ref,ContinuousLinearMap.comp_apply,hv,map_zero]
  let l := InnerProductSpace.toDual ℝ ObsOut v
  let test := (l.comp (row y)).toLinearMap.comp tensor.symm.toLinearMap
  have zero : test.comp (symmetricSquareQuotient Model) = 0 := by
    apply TensorProduct.ext'
    intro a b
    have shape := physicalMaterialShapeRow_read tensor μ fn ref
      (fun _ ↦ ContinuousLinearMap.id ℝ ObsOut) smooth a b
    change inner ℝ v (row y (tensor.symm (symmetricSquareProduct Model a b))) = 0
    change row y (tensor.symm (symmetricSquareProduct Model a b)) = _ at shape
    rw [shape,ContinuousLinearMap.comp_id,real_inner_smul_right,
      (ref y).adjoint_inner_right,vanishes,inner_zero_left,mul_zero]
  have all (t : SymmetricSquare Model) : test t = 0 := by
    induction t using Submodule.Quotient.induction_on with
    | _ t => exact DFunLike.congr_fun zero t
  obtain ⟨x,hx⟩ := onto v
  have z := all (tensor x)
  change inner ℝ v (row y (tensor.symm (tensor x))) = 0 at z
  rw [tensor.symm_apply_apply,hx] at z
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp z

/-- Calibration prices using positive-order comparison rows and the
weighted slope of this very map.  In particular, no order of the
physical correction table enters their selection. -/
theorem registered_affine_table_prices
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (J : ℕ)
    (a P valueCost firstCost K low high : ℝ) (positive : 0 < a) (p0 : 0 ≤ P)
    (hf : 0 ≤ firstCost) (hk : 0 ≤ K) (hl : 0 ≤ low) (hh : 0 ≤ high) :
    ∃ rowLow > (0:ℝ), ∃ rowHigh > (0:ℝ), ∃ frameHigh > (0:ℝ),
    ∀ (s w : Scale), (w:ℝ) ≤ 1 →
    ∀ (μ : ℝ) (Fbar : M → Target) (e : OpenPartialHomeomorph M Model)
      (fn : Model → Target) (offset : Target) (y : Model) (O : Set Model),
    IsOpen O → Convex ℝ O → y ∈ O → O ⊆ e.target → O ⊆ Metric.closedBall y (w:ℝ) →
    let G := Fbar ∘ (e.symm : Model → M)
    ContDiffOn ℝ ∞ G e.target → (∀ z ∈ e.target, Injective (fderiv ℝ G z)) →
    (∀ z, fn z = (s:ℝ)⁻¹ • G z - offset) →
    (∀ z ∈ O, ∀ v : Model, a*‖v‖ ≤ ‖fderiv ℝ fn z v‖) →
    WeightedJetBound J w O (fderiv ℝ fn) P →
    ∀ actual : Model → ObsOut →L[ℝ] Target, ‖actual y‖ ≤ 1 →
    let normRef := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp (actual y)
    let id₀ := fun _ : Model ↦ ContinuousLinearMap.id ℝ ObsOut
    let normRow := physicalMaterialShapeRow tensor μ fn normRef id₀
    (∀ z ∈ O, ‖iteratedFDeriv ℝ 1 normRow z‖ ≤ low ∧
      ∀ k, 0 < k → k ≤ J → (w:ℝ)^k * ‖iteratedFDeriv ℝ k normRow z‖ ≤ high) →
    let σ := (s:ℝ)*μ
    ∀ N : NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y actual N →
    ∀ metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre, FullMetricRowJetPrice metric 1 K (N.row y) →
    ‖N.row y‖ ≤ valueCost → ‖fderiv ℝ N.row y‖ ≤ firstCost →
    ‖N.frame y‖ ≤ 1 ∧ ContDiffOn ℝ ∞ N.row O ∧ ContDiffOn ℝ ∞ N.frame O ∧
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ O N.row rowLow ∧
    WeightedJetBound J w O N.row rowHigh ∧ WeightedJetBound J w O N.frame frameHigh := by
  obtain ⟨C,hC,frame⟩ :=
    exists_weighted_frozen_affine_frame_price n (criticalDim n) qFrame J a P positive p0
  let r₁ := max (valueCost+low) low
  let rJ := max (valueCost+low) high
  have hr₁ : 0 ≤ r₁ := hl.trans (le_max_right _ _)
  have hrJ : 0 ≤ rJ := hh.trans (le_max_right _ _)
  let Λ := (firstCost+r₁)*K
  have hΛ : 0 ≤ Λ := mul_nonneg (add_nonneg hf hr₁) hk
  let rate (d : ℕ) : ℝ := 1+((d:ℝ)+1)*Λ
  have rateNN (d : ℕ) : 0 ≤ rate d := by dsimp only [rate]; positivity
  let fee (d : ℕ) (r : ℝ) : ℝ := 1+rate d*r
  have feePos (d : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 < fee d r :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (rateNN d) hr)
  refine ⟨fee 1 r₁,feePos _ hr₁,fee J rJ,feePos _ hrJ,
    fee J (1*C),feePos _ (mul_nonneg zero_le_one hC.le),?_⟩
  intro s w wu μ Fbar e fn offset y O opened convex hy inside window G
    smooth imm centered lower slopes actual column normRef id₀ normRow paid σ N affine
    metric inverse atCenter firstAt
  let one : Scale := ⟨1,zero_lt_one⟩
  have reg := smooth.mono inside
  have normReg : ContDiffOn ℝ ∞ fn O := by
    rw [show fn = fun z ↦ (s:ℝ)⁻¹ • G z - offset from funext centered]
    exact (reg.const_smul _).sub contDiffOn_const
  have inj : ∀ z ∈ O, Injective (fderiv ℝ fn z) := by
    intro z hz u v heq
    by_contra hne
    have h := lower z hz (u-v)
    rw [map_sub,heq,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos positive (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have smoothRef : ContDiffOn ℝ ∞ normRef O :=
    (prepaid_normal_projector_smooth fn opened normReg inj).clm_comp contDiffOn_const
  have smoothNorm : ContDiffOn ℝ ∞ normRow O :=
    prepaid_physical_shape_row_smooth tensor μ fn opened normReg normRef smoothRef
      (fun z _ v ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have aligned := prepaid_scaled_terminal_shape_reading tensor opened G fn reg s s.property μ offset
    centered normRef id₀
  let ref := fun z ↦ (firstJetNormal (fderiv ℝ G z)).starProjection.comp (actual y)
  let rawRow := physicalMaterialShapeRow tensor σ G ref id₀
  have sameRow : EqOn normRow rawRow O := by
    intro z hz
    obtain ⟨same,read⟩ := aligned z hz
    have here : PhysicalRowReading tensor σ G ref id₀ normRow z := by
      intro u v
      have h := read u v
      change normRow z (tensor.symm (symmetricSquareProduct Model u v)) =
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray G z u v) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u v)) =
        σ⁻¹ • ((ref z).comp (id₀ z)).adjoint (nativeSecondFormArray G z u v)
      simpa only [normRef,ref,id₀,ContinuousLinearMap.comp_id,same] using h
    exact here.eq_material (reg.contDiffAt (opened.mem_nhds hz))
  have rowSmooth := (AffineMeasuredShapeChart.row_smooth_of_immersion tensor Fbar e σ y actual N
    affine smooth imm).mono inside
  have frameSmooth := (AffineMeasuredShapeChart.frame_smooth_of_immersion tensor Fbar e σ y actual N
    affine smooth imm).mono inside
  obtain ⟨change,field,frameEq⟩ := affine
  let mat := fun z : Model ↦ ContinuousLinearMap.id ℝ ObsOut+change (z-y)
  have rowEq : EqOn N.row (fun z ↦ (mat z).comp (normRow z)) O := by
    intro z hz
    rw [field]
    change (mat z).comp (rawRow z) = (mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn : EqOn N.frame (fun z ↦ (normRef z).comp (mat z).adjoint) O := by
    intro z hz
    rw [frameEq]
    change (ref z).comp (mat z).adjoint = (normRef z).comp (mat z).adjoint
    have plane := (aligned z hz).1
    simp only [normRef,ref,plane]
  have N0 : N.row y = normRow y := by
    simpa only [mat,sub_self,map_zero,add_zero,ContinuousLinearMap.id_comp] using rowEq hy
  have frameBound : ‖N.frame y‖ ≤ 1 := by
    have atY : N.frame y = (firstJetNormal (fderiv ℝ G y)).starProjection.comp (actual y) := by
      rw [frameEq]
      simp only [sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id,G]
    rw [atY]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (firstJetNormal (fderiv ℝ G y)).starProjection_norm_le
        (norm_nonneg _)).trans ((one_mul _).le.trans column))
  have lowJet (k : ℕ) (hp : 0 < k) (hk : k ≤ 1) (z : Model) (hz : z ∈ O) :
      (one:ℝ)^k * ‖iteratedFDeriv ℝ k normRow z‖ ≤ low := by
    obtain rfl : k = 1 := by omega
    simpa only [one,one_pow,one_mul] using (paid z hz).1
  have highJet (k : ℕ) (hp : 0 < k) (hk : k ≤ J) (z : Model) (hz : z ∈ O) :=
    (paid z hz).2 k hp hk
  have firstRef (z : Model) (hz : z ∈ O) : ‖fderiv ℝ normRow z‖ ≤ low := by
    simpa only [norm_iteratedFDeriv_one] using (paid z hz).1
  have ball₁ := window.trans (Metric.closedBall_subset_closedBall wu)
  have c0 : ‖normRow y‖ ≤ valueCost := N0 ▸ atCenter
  have sub : O ⊆ O := Subset.rfl
  have bounds₁ : WeightedJetBound 1 one O normRow r₁ :=
    prepaid_positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef 1 one lowJet
  have boundsJ : WeightedJetBound J w O normRow rJ :=
    prepaid_positive_row_jets_with_center normRow opened sub convex smoothNorm hy ball₁ c0 firstRef J w highJet
  have calibrated : ‖change‖ ≤ Λ := by
    have jets : fderiv ℝ (fun z ↦ (mat z).comp (normRow z)) y = fderiv ℝ N.row y :=
      (rowEq.eventuallyEq_of_mem (opened.mem_nhds hy)).fderiv_eq.symm
    have p := weighted_affine_slope_from_measured_jet (M₀:=firstCost) (K:=K) (R:=r₁)
      metric normRow N.row y change opened smoothNorm one 1 hy sub ball₁ bounds₁
      (N0 ▸ inverse) (by simpa only [one,one_mul] using firstAt) jets
    simpa only [one,one_mul,Λ] using p
  have slopeJ : (w:ℝ)*‖change‖ ≤ Λ :=
    (mul_le_of_le_one_left (norm_nonneg change) wu).trans calibrated
  have slope₁ : (one:ℝ)*‖change‖ ≤ Λ := by simpa only [one,one_mul] using calibrated
  have frJ := frame w O O opened sub fn normReg inj lower slopes (actual y) 1 column y window change Λ slopeJ
  have ro₁ := weighted_affine_output_row normRow y change opened smoothNorm one 1 sub ball₁ bounds₁ slope₁
  have roJ := weighted_affine_output_row normRow y change opened smoothNorm w J sub window boundsJ slopeJ
  exact ⟨frameBound,rowSmooth,frameSmooth,
    prepaid_affine_jet_bound_of_eqOn opened sub rowEq ro₁,
    prepaid_affine_jet_bound_of_eqOn opened sub rowEq roJ,
    prepaid_affine_jet_bound_of_eqOn opened sub frameOn frJ⟩

#print axioms registered_projected_frame_injective
#print axioms registered_affine_table_prices

#print axioms registered_native_slope_price
#print axioms registered_offset_jets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
