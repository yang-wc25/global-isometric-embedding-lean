import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import GlobalEmbedding.Offline.LocalKernelGain
import GlobalEmbedding.Offline.LocalSmoothingEstimates
import GlobalEmbedding.Offline.FixedSmoothingKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Comparison estimates for the normalized shape budget and feedback scale. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle Manifold
open MeasureTheory
open scoped MeasureTheory
open CriticalEmbedding.Installation CriticalEmbedding.SignedPencils.P04
open Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open CriticalEmbedding.ThirdBatch06

set_option synthInstance.maxHeartbeats 280000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

section NativeComparisonPrices

open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
  CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation.PolarGap
  CriticalEmbedding.Installation.FirstJetClass GlobalEmbedding.Offline GlobalEmbedding.NormalPolar

/-- The tables of the same reached state pay, on every admitted observation,
the normalized first array and normalized higher curvature. The purchased
grade must include the order one above the desired row order. -/
theorem normalized_native_shape_budget_at_source_order {n₁ : ℕ} {X₁ ι₁ : Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas : BufferedScalarAtlas ι₁ n₁ X₁) (c : ι₁ → E n₁) (s : {r:ℝ // 0<r}) (small : (s:ℝ)≤1)
    (blocks : ℕ→TransferBlock) (g : Reference.Draft.Metric n₁ X₁) (F : X₁→E (criticalDim n₁))
    (μ L α low : ℝ) (stage : ℕ) (state : PhysicalIterationState (n:=n₁) (M:=X₁))
    (order : ℕ) (paid : PhysicalCorrectionOrderAt atlas c s blocks g F μ L α low stage order state)
    (m : ℕ) (grade : m+1 ≤ order) (v : {r:ℝ // 0<r})
    (unit : (v:ℝ) ≤ 1) (fit : m≤1 ∨ (v:ℝ) ≤ state.width*state.amplitude^(blocks stage).ε)
    (i : ι₁) (B : Set (E n₁)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x∈B,T x∈firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k≤m,∀ x∈B,(v:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| *P) := by
  intro w σ current demand native pair Fbar fn T P
  have tables := paid.native_source small
  have atSample (x : E n₁) (hx : x∈B) := tables.2.2 i x (observed hx)
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  have source {t : ℕ} (ord : t≤m+1) (ht : t ≤ order) (x : E n₁) (hx : x∈B) :
      (v:ℝ)^(t-1)*‖iteratedFDeriv ℝ t T x‖ ≤ P := by
    by_cases smallOrder : t≤2
    · have bound : ‖iteratedFDeriv ℝ t T x‖≤L := (atSample x hx).2.1 t smallOrder
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le unit)).trans
        (bound.trans (le_max_left _ _))
    · have within : (v:ℝ) ≤ w := fit.resolve_left (by omega)
      have bound := (atSample x hx).2.2.1 t (by omega) ht
      exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le within (t-1))
        (norm_nonneg _)).trans bound).trans (le_max_right _ _)
  refine ⟨fun x hx => (atSample x hx).1,⟨hP,?_⟩,?_⟩
  · intro k hk x hx
    have exponent : (v:ℝ)^k ≤ (v:ℝ)^(k-1) :=
      pow_le_pow_of_le_one v.property.le unit (Nat.sub_le _ _)
    exact (mul_le_mul_of_nonneg_right exponent (norm_nonneg _)).trans
      (source (by omega) (by omega : k ≤ order) x hx)
  · intro k hk x hx
    have fromTable := source (by omega) (by omega : k+1 ≤ order) x hx
    have h : (v:ℝ)^k*‖iteratedFDeriv ℝ (k+2) fn x‖ ≤ P := by
      simpa only [T,norm_iteratedFDeriv_fderiv,Nat.add_sub_cancel] using fromTable
    calc
      _ = |μ⁻¹| *((v:ℝ)^k*‖iteratedFDeriv ℝ (k+2) fn x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The analytic comparison already contains the correction-order table through the next
output grade. The two stored components are in the reverse order. -/
theorem analytic_correction_order_at_exit {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    {atlas:BufferedScalarAtlas ι₁ n₁ X₁} {c:ι₁→E n₁} {s:{r:ℝ // 0<r}}
    {blocks:ℕ→TransferBlock} {g:Reference.Draft.Metric n₁ X₁} {F:X₁→E (criticalDim n₁)}
    {μ L α low:ℝ} {stage:ℕ} {state:PhysicalIterationState (n:=n₁) (M:=X₁)}
    (data:PhysicalAnalyticState atlas c s blocks g F μ L α low stage state) :
    PhysicalCorrectionOrderAt atlas c s blocks g F μ L α low stage (blocks (stage+1)).grade state :=
  ⟨data,fun i z hz=>⟨(data.2.2 i z hz).2,(data.2.2 i z hz).1⟩⟩

/-- The quartic input pays the extra moment orders for the raw geometry actually read in
the MTJ source table. Its third feedback band has all the required room in derivative order. -/
theorem native_quartic_moment_orders (n r m:ℕ) :
    let L := nativeGridFeedbackDepth n r
    let N := quarticFeedbackBase m L (0:Fin 2).castSucc+3
    1≤N ∧ N+514≤quarticFeedbackOrder m L := by
  intro L N
  have depth := (nativeGridFeedbackDepth_spec n r).1
  have e := blockExponent_le r
  have small : physicalFeedbackMargin r≤(1:ℝ)/1024 := by
    unfold physicalFeedbackMargin
    linarith only [e]
  have room : 514≤L := by
    by_contra! h
    have lim : (((L+1:ℕ):ℝ))≤514 := by exact_mod_cast (show L+1≤514 by omega)
    have bound := mul_le_mul lim small (physicalFeedbackMargin_pos r).le (by norm_num : 0≤(514:ℝ))
    change 4<((L+1:ℕ):ℝ)*physicalFeedbackMargin r at depth
    linarith only [depth,bound]
  dsimp only [N,quarticFeedbackBase,quarticFeedbackOrder,Fin.val_castSucc,Fin.val_zero]
  omega

theorem normalized_native_shape_budget_of_low_or_width {n₁ : ℕ} {X₁ ι₁ : Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas : BufferedScalarAtlas ι₁ n₁ X₁) (c : ι₁ → E n₁) (s : {r:ℝ // 0<r}) (small : (s:ℝ)≤1)
    (blocks : ℕ→TransferBlock) (g : Reference.Draft.Metric n₁ X₁) (F : X₁→E (criticalDim n₁))
    (μ L α low : ℝ) (stage : ℕ) (state : PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic : PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (m : ℕ) (grade : m+1 ≤ (blocks (stage+1)).grade) (v : {r:ℝ // 0<r})
    (unit : (v:ℝ) ≤ 1) (fit : m≤1 ∨ (v:ℝ) ≤ state.width*state.amplitude^(blocks stage).ε)
    (i : ι₁) (B : Set (E n₁)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x∈B,T x∈firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k≤m,∀ x∈B,(v:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| *P) :=
  normalized_native_shape_budget_at_source_order atlas c s small blocks g F μ L α low stage state
    _ (analytic_correction_order_at_exit analytic) m grade v unit fit i B observed


/-- On a scale bounded by the smoothed width the same estimate holds in any funded order. -/
theorem normalized_native_shape_budget {n₁ : ℕ} {X₁ ι₁ : Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas : BufferedScalarAtlas ι₁ n₁ X₁) (c : ι₁ → E n₁) (s : {r:ℝ // 0<r}) (small : (s:ℝ)≤1)
    (blocks : ℕ→TransferBlock) (g : Reference.Draft.Metric n₁ X₁) (F : X₁→E (criticalDim n₁))
    (μ L α low : ℝ) (stage : ℕ) (state : PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic : PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (m : ℕ) (grade : m+1 ≤ (blocks (stage+1)).grade) (v : {r:ℝ // 0<r})
    (unit : (v:ℝ) ≤ 1) (fit : (v:ℝ) ≤ state.width*state.amplitude^(blocks stage).ε)
    (i : ι₁) (B : Set (E n₁)) (observed : B ⊆ atlas.observationSet c s i) :
    let w := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let demand := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff state.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let T := fderiv ℝ fn
    let P := max L 1
    (∀ x∈B,T x∈firstJets L α) ∧ WeightedJetBound m v B T P ∧
    (∀ k≤m,∀ x∈B,(v:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| *P) :=
  normalized_native_shape_budget_of_low_or_width atlas c s small blocks g F μ L α low stage state
    analytic m grade v unit (Or.inr fit) i B observed

open GlobalEmbedding.NormalPolar in
theorem actualPolarOperator_eq_zero_of_gap
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : Submodule ℝ V) (gap : ¬ ‖K.starProjection-L.starProjection‖<1) :
    actualPolarOperator K.starProjection L.starProjection=0 := by
  classical
  let A := K.starProjection-L.starProjection
  let «D» := A^2
  let b (n : ℕ) := Ring.choose (-1/2 : ℝ) n • (-«D»)^n
  have nonsum : ¬Summable b := by
    intro hs
    have conv (n : ℕ) : ∑ kl ∈ Finset.antidiagonal n, b kl.1 * b kl.2 = «D»^n := by
      dsimp only [b]
      calc
        _ = (∑ kl ∈ Finset.antidiagonal n,
          Ring.choose (-1/2 : ℝ) kl.1 * Ring.choose (-1/2 : ℝ) kl.2) • (-«D»)^n := by
            rw [Finset.sum_smul]
            apply Finset.sum_congr rfl
            intro kl hkl
            rw [smul_mul_smul_comm, ←pow_add, Finset.mem_antidiagonal.mp hkl]
        _ = (-1 : ℝ)^n • (-«D»)^n := by rw [minus_half_choose_convolution]
        _ = «D»^n := by rw [←neg_one_smul ℝ «D», smul_pow, smul_smul, ←mul_pow]; norm_num
    have hg : Summable (fun n : ℕ => ‖«D»^n‖) := by
      simpa only [conv] using (summable_norm_sum_mul_antidiagonal_of_summable_norm hs.norm hs.norm)
    have ev : ∀ᶠ n : ℕ in Filter.atTop, ‖«D»^n‖ < 1 :=
      hg.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ev
    have small := hN (2^N) (Nat.le_of_lt (Nat.lt_two_pow_self (n := N)))
    have ha : IsSelfAdjoint A := (isStarProjection_starProjection (U:=K)).isSelfAdjoint.sub
      (isStarProjection_starProjection (U:=L)).isSelfAdjoint
    have hD : IsSelfAdjoint «D» := ha.pow 2
    have dnorm : ‖«D»‖ = ‖A‖^2 := by simpa only [«D», pow_one] using ha.norm_pow_two_pow 1
    rw [hD.norm_pow_two_pow N, dnorm] at small
    exact (not_lt_of_ge (one_le_pow₀ (one_le_pow₀ (le_of_not_gt gap)))) small

  change actualInvSqrt «D» * K.starProjection * L.starProjection = 0
  rw [actualInvSqrt_eq_tsum,tsum_eq_zero_of_not_summable nonsum,zero_mul,zero_mul]

open GlobalEmbedding.NormalPolar in
private theorem norm_actualPolarOperator_le_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K L : Submodule ℝ V) :
    ‖actualPolarOperator K.starProjection L.starProjection‖ ≤ 1 := by
  classical
  let A := K.starProjection - L.starProjection
  let «D» := A ^ 2
  by_cases gap : ‖A‖ < 1
  · rw [← actualNormalPolarEquiv_operator K L gap]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖actualNormalPolarEquiv K L gap (L.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
    exact L.norm_orthogonalProjectionOnto_apply_le x
  · rw [actualPolarOperator_eq_zero_of_gap K L gap,norm_zero]
    exact zero_le_one


open GlobalEmbedding.NormalPolar in
/-- A nondegenerate transported frame keeps its entire source norm.
The total polar series gives zero outside the projection-gap chart; that
branch can satisfy the injectivity premise only on a zero source. -/
theorem actualPolar_preserves_injective_columns
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (K L : Submodule ℝ V) (U : W→L[ℝ]V)
    (inside : ∀ w,U w∈L)
    (inject : Injective ((actualPolarOperator K.starProjection L.starProjection).comp U)) :
    ∀ w,actualPolarOperator K.starProjection L.starProjection (U w)∈K ∧
      ‖actualPolarOperator K.starProjection L.starProjection (U w)‖=‖U w‖ := by
  intro w
  by_cases gap : ‖K.starProjection-L.starProjection‖<1
  · let u : L := ⟨U w,inside w⟩
    rw [←actualNormalPolarEquiv_operator K L gap]
    change (actualNormalPolarEquiv K L gap (L.orthogonalProjectionOnto u):V)∈K ∧
      ‖(actualNormalPolarEquiv K L gap (L.orthogonalProjectionOnto u):V)‖=‖(u:V)‖
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact ⟨Subtype.property _,(actualNormalPolarEquiv K L gap).norm_map u⟩
  · have bad := actualPolarOperator_eq_zero_of_gap K L gap
    have vanish : w=0 := inject (by simp only [bad,ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.zero_apply])
    subst w
    exact ⟨by simpa only [map_zero] using K.zero_mem,by simp only [map_zero]⟩

open Installation.TerminalShapeBudget in
/-- At the held strength, the least gain in the complete physical frame
is at least the reciprocal strength. Both pulse and spare have gain one.
Parseval gives the bound without a loss depending on the number of slots. -/
theorem terminalHeldStrength_norm_floor {n₁ p₁ q₁ : ℕ}
    (frame : OldFrame n₁ p₁ q₁) (C : ℝ) (strength : 1≤C) (y : E n₁)
    (range : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) :
    ∀ v:E q₁,C⁻¹*‖v‖≤‖terminalHeldStrength frame C y v‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin q₁) ℝ
  let G := terminalHeldStrength frame C y
  have hc : 0<C := zero_lt_one.trans_le strength
  have hi : C⁻¹≤1 := by rw [inv_le_one₀ hc]; exact strength
  have gain (i:Fin q₁) : C⁻¹≤frame.gain C i y := by
    cases t : frame.kind i with
    | ordinary =>
      obtain ⟨_,one⟩ := range i t
      simp only [OldFrame.gain,t,div_eq_mul_inv]
      nlinarith [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr hi)]
    | pulse => simpa only [OldFrame.gain,t] using hi
    | spare => simpa only [OldFrame.gain,t] using hi
  intro v
  have read : inner ℝ v (G v)=∑ i,frame.gain C i y*‖inner ℝ (b i) v‖^2 := by
    change inner ℝ v ((∑ i:Fin q₁,(innerSL ℝ (b i)).smulRight (frame.gain C i y • b i)) v)=_
    rw [_root_.sum_apply,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ v (inner ℝ (b i) v • (frame.gain C i y • b i))=_
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm v (b i),Real.norm_eq_abs,sq_abs]
    ring
  have floor : C⁻¹*‖v‖^2 ≤ inner ℝ v (G v) := by
    rw [read,←b.sum_sq_norm_inner_right v,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (gain i) (sq_nonneg _)
  have bound := floor.trans (real_inner_le_norm v (G v))
  by_cases hv : v=0
  · simp [hv]
  · apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hv)).mp
    calc
      ‖v‖*(C⁻¹*‖v‖)=C⁻¹*‖v‖^2 := by ring
      _ ≤ ‖v‖*‖G v‖ := bound

open Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar in
/-- In the terminal and the smoothed polar transport, the middle normal
is the target of the first map and the source of the second. Injectivity
of the final frame suffices for the exact norm identity on every held
vector and hence the same reciprocal-strength floor at the end. -/
theorem twice_polar_held_frame_floor {n₁ q₁ p₁ : ℕ}
    (frame : OldFrame n₁ p₁ q₁) (C : ℝ) (strength : 1≤C) (y : E n₁)
    (K₀ K₁ K₂ : Submodule ℝ (E p₁))
    (inside : ∀ v:E q₁,frame.frame y v∈K₀)
    (range : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) :
    let G := terminalHeldStrength frame C y
    let U := (frame.frame y).toContinuousLinearMap.comp G
    let P := actualPolarOperator K₁.starProjection K₀.starProjection
    let Q := actualPolarOperator K₂.starProjection K₁.starProjection
    let V := Q.comp (P.comp U)
    Injective V → ∀ v:E q₁, V v∈K₂ ∧ ‖V v‖=‖G v‖ ∧ C⁻¹*‖v‖≤‖V v‖ := by
  intro G U P Q V inject
  have inject₁ : Injective (P.comp U) := fun _ _ eq => inject (congrArg Q eq)
  have old := actualPolar_preserves_injective_columns K₁ K₀ U (fun w => inside (G w)) inject₁
  have post := actualPolar_preserves_injective_columns K₂ K₁ (P.comp U) (fun w => (old w).1) inject
  intro v
  have norm : ‖V v‖=‖G v‖ :=
    (post v).2.trans ((old v).2.trans ((frame.frame y).norm_map (G v)))
  refine ⟨(post v).1,norm,?_⟩
  rw [norm]
  exact terminalHeldStrength_norm_floor frame C strength y range v

open Endpoint Installation Installation.PolarGap
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget GlobalEmbedding.NormalPolar in
/-- At an actual funded observation the old isometry and both polar
operators in the measured frame are the operators of this very window.
Subtracting the native centering constant leaves the middle normal
unchanged. -/
theorem physical_terminal_frame_norm_floor {n₁ q₁ p₁ d₁ J : ℕ}
    {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
    {K Ω : Set (E n₁)} {initial : MainPacket.Event La d₁→ℝ}
    {p : ShapePrices} {w : Window Reg La Do Co n₁ d₁ p₁}
    {frame : OldFrame n₁ p₁ q₁}
    (inputs : ShapeInputs J K Ω initial p w frame)
    (f₀ f₁ : E n₁→E p₁) (y : E n₁) (hy : y∈w.domain) (b : E p₁)
    (centered : f₀=ᶠ[𝓝 y] (fun z=>(w.old+w.Z) z-b)) :
    let G := terminalHeldStrength frame w.C y
    let V := (carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) y).comp G
    Injective V → ∀ v:E q₁,‖V v‖=‖G v‖ ∧ w.C⁻¹*‖v‖≤‖V v‖ := by
  intro G V inject
  have mid : fderiv ℝ f₀ y=fderiv ℝ (w.old+w.Z) y := by
    exact centered.fderiv_eq.trans (fderiv_sub_const b)
  let K₀ := firstJetNormal (fderiv ℝ w.old y)
  let K₁ := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  let K₂ := firstJetNormal (fderiv ℝ f₁ y)
  have inside (v:E q₁) : frame.frame y v∈K₀ := by
    rw [show K₀=LinearMap.range (frame.frame y).toLinearMap from (inputs.frameImage y hy).symm]
    exact ⟨v,rfl⟩
  have same : V=
      (actualPolarOperator K₂.starProjection K₁.starProjection).comp
        ((actualPolarOperator K₁.starProjection K₀.starProjection).comp
          ((frame.frame y).toContinuousLinearMap.comp G)) := by
    ext v
    simp only [V,carrierTransportedFrame,terminalCarrierFrame,ContinuousLinearMap.comp_apply,mid,K₀,K₁,K₂]
  have funded := twice_polar_held_frame_floor frame w.C inputs.valid.C_ge y K₀ K₁ K₂ inside
    (fun i kind => inputs.cutoff_range i y hy kind) (same ▸ inject)
  intro v
  simpa only [same] using (funded v).2


open Installation.TerminalShapeBudget in
/-- The actual diagonal gains form a contraction in the orthonormal
held basis, also at the two ends of each physical cutoff. -/
theorem terminalHeldStrength_contraction {n₁ p₁ q₁ : ℕ}
    (frame : OldFrame n₁ p₁ q₁) (C : ℝ) (strength : 1≤C) (y : E n₁)
    (range : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) :
    ∀ v:E q₁,‖terminalHeldStrength frame C y v‖≤‖v‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin q₁) ℝ
  let G := terminalHeldStrength frame C y
  have hc : 0<C := zero_lt_one.trans_le strength
  have hi : C⁻¹≤1 := (inv_le_one₀ hc).mpr strength
  have gain (i:Fin q₁) : ‖frame.gain C i y‖≤1 := by
    cases t : frame.kind i with
    | ordinary =>
      obtain ⟨hz,ho⟩ := range i t
      rw [Real.norm_eq_abs,abs_le]
      simp only [OldFrame.gain,t,div_eq_mul_inv]
      have pos := mul_nonneg hz (inv_nonneg.mpr hc.le)
      have up := mul_le_mul_of_nonneg_left hi hz
      constructor <;> linarith
    | pulse => simp [OldFrame.gain,t]
    | spare => simp [OldFrame.gain,t]
  intro v
  have coord (i:Fin q₁) : inner ℝ (b i) (G v)=inner ℝ (b i) v * frame.gain C i y := by
    change inner ℝ (b i) ((∑ j:Fin q₁,(innerSL ℝ (b j)).smulRight (frame.gain C j y • b j)) v)=_
    rw [_root_.sum_apply,inner_sum,Finset.sum_eq_single i]
    · change inner ℝ (b i) (inner ℝ (b i) v • (frame.gain C i y • b i))=_
      rw [real_inner_smul_right,real_inner_smul_right,b.inner_eq_ite,if_pos rfl,mul_one]
    · intro j _ ne
      change inner ℝ (b i) (inner ℝ (b j) v • (frame.gain C j y • b j))=0
      rw [real_inner_smul_right,real_inner_smul_right,b.inner_eq_ite,if_neg (Ne.symm ne),mul_zero,mul_zero]
    · simp
  have sq : ‖G v‖^2≤‖v‖^2 := calc
    _ = ∑ i,‖inner ℝ (b i) (G v)‖^2 := (b.sum_sq_norm_inner_right _).symm
    _ ≤ ∑ i,‖inner ℝ (b i) v‖^2 := Finset.sum_le_sum fun i _ => by
      rw [coord,norm_mul]
      apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ 2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (gain i) (norm_nonneg (inner ℝ (b i) v))
    _ = _ := b.sum_sq_norm_inner_right _
  change ‖G v‖≤‖v‖
  nlinarith [norm_nonneg v,norm_nonneg (G v)]

open Endpoint Installation Installation.PolarGap
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget GlobalEmbedding.NormalPolar in
/-- Read the normal space, gain range and centered derivative from the
same funded initial window. The later map is arbitrary. When its actual
frame is injective both polar maps preserve the complete gained norm. -/
theorem terminal_frame_from_funded_normals {n₁ q₁ p₁ d₁ : ℕ}
    {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
    (w : Window Reg La Do Co n₁ d₁ p₁) (frame : OldFrame n₁ p₁ q₁)
    (f₀ f₁ : E n₁→E p₁) (y : E n₁) (hC : 1≤w.C)
    (image : LinearMap.range (frame.frame y).toLinearMap=firstJetNormal (fderiv ℝ w.old y))
    (cut : ∀ i:Fin q₁,frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1)
    (middle : fderiv ℝ f₀ y=fderiv ℝ (w.old+w.Z) y) :
    let G := terminalHeldStrength frame w.C y
    let V := (carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame) y).comp G
    Injective V → ‖V‖≤1 ∧ ∀ v:E q₁,w.C⁻¹*‖v‖≤‖V v‖ ∧ ‖V v‖=‖G v‖ := by
  intro G V inject
  let K₀ := firstJetNormal (fderiv ℝ w.old y)
  let K₁ := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  let K₂ := firstJetNormal (fderiv ℝ f₁ y)
  have inside (v:E q₁) : frame.frame y v∈K₀ := by
    rw [show K₀=LinearMap.range (frame.frame y).toLinearMap from image.symm]
    exact ⟨v,rfl⟩
  have same : V=
      (actualPolarOperator K₂.starProjection K₁.starProjection).comp
        ((actualPolarOperator K₁.starProjection K₀.starProjection).comp
          ((frame.frame y).toContinuousLinearMap.comp G)) := by
    ext v
    simp only [V,carrierTransportedFrame,terminalCarrierFrame,ContinuousLinearMap.comp_apply,middle,K₀,K₁,K₂]
  have bound := twice_polar_held_frame_floor frame w.C hC y K₀ K₁ K₂ inside cut (same ▸ inject)
  have all (v:E q₁) : w.C⁻¹*‖v‖≤‖V v‖ ∧ ‖V v‖=‖G v‖ := by
    rw [same]
    exact ⟨(bound v).2.2,(bound v).2.1⟩
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_),all⟩
  rw [(all v).2,one_mul]
  exact terminalHeldStrength_contraction frame w.C hC y cut v

/-- The admissible complete frames form a closed part of a finite
operator ball. Its lower bound survives limits throughout the compact
family, including limits along a change of material chart. -/
theorem compact_held_normal_frames {q₁ p₁ : ℕ} (C B : ℝ) :
    IsCompact {L:E q₁→L[ℝ]E p₁ | ‖L‖≤B ∧ ∀ v:E q₁,C⁻¹*‖v‖≤‖L v‖} := by
  let H : Set (E q₁→L[ℝ]E p₁) := ⋂ v:E q₁,{L | C⁻¹*‖v‖≤‖L v‖}
  have closed : IsClosed H := isClosed_iInter fun v =>
    isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ (E p₁) v).continuous.norm)
  have eq : {L:E q₁→L[ℝ]E p₁ | ‖L‖≤B ∧ ∀ v:E q₁,C⁻¹*‖v‖≤‖L v‖}=
      Metric.closedBall 0 B∩H := by
    ext L
    simp only [Metric.mem_closedBall,dist_zero_right,H,mem_inter_iff,mem_iInter,mem_setOf_eq]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right closed

/-- Transporting an already bounded family of named columns through the
actual polar operator preserves each column bound. The full operator
has the sum of these finite coordinate bounds. -/
theorem transported_frozen_columns {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q₁ : ℕ} (K L : Submodule ℝ V) (U : E q₁→L[ℝ] V)
    (c : Fin q₁→ℝ) (cols : ∀ i,‖U (EuclideanSpace.single i (1:ℝ))‖≤c i) :
    let out := (actualPolarOperator K.starProjection L.starProjection).comp U
    (∀ i,‖out (EuclideanSpace.single i (1:ℝ))‖≤c i) ∧ ‖out‖≤∑ i,c i := by
  intro out
  have each (i : Fin q₁) : ‖out (EuclideanSpace.single i (1:ℝ))‖≤c i := by
    let z := U (EuclideanSpace.single i (1:ℝ))
    calc
      _ ≤ ‖actualPolarOperator K.starProjection L.starProjection‖*‖z‖ :=
        (actualPolarOperator K.starProjection L.starProjection).le_opNorm z
      _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right (norm_actualPolarOperator_le_one K L) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using cols i
  refine ⟨each,?_⟩
  apply out.opNorm_le_bound (Finset.sum_nonneg (fun i _ => (norm_nonneg _).trans (cols i)))
  intro w
  let b₁ := EuclideanSpace.basisFun (Fin q₁) ℝ
  have eq := congrArg out (b₁.sum_repr w)
  simp only [map_sum,map_smul] at eq
  calc
    ‖out w‖ = ‖∑ i,b₁.repr w i • out (b₁ i)‖ := congrArg norm eq.symm
    _ ≤ ∑ i,‖b₁.repr w i • out (b₁ i)‖ := norm_sum_le _ _
    _ ≤ ∑ i,c i*‖w‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,mul_comm]
      exact mul_le_mul (by simpa only [b₁,EuclideanSpace.basisFun_apply] using each i)
        (by simpa only [b₁,EuclideanSpace.basisFun_repr] using PiLp.norm_apply_le w i)
        (norm_nonneg _) ((norm_nonneg _).trans (cols i))
    _ = _ := (Finset.sum_mul ..).symm

/-- On an adjustable material ball, the purchased coarse row price sets an explicit
upper bound on the new radius. Positive jets and the oscillation then cost at most
the chosen tolerance, and the zeroth jet uses the measured center value. -/
theorem normal_row_price_on_refined_ball {X S T:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (row:X→S→L[ℝ]T) (y:X) (J:ℕ)
    (w:{r:ℝ // 0<r}) (d:ℝ) (hd:0<d) (C:ℝ)
    (coarse:WeightedJetBound (max 1 J) w (Metric.closedBall y d) row C)
    (diff:∀ z∈Metric.closedBall y d,DifferentiableAt ℝ row z)
    (A η:ℝ) (center:‖row y‖≤A) (positive:0<η) :
    let radius := min d (min (w:ℝ) (η*(w:ℝ)/(1+C)))
    0<radius ∧ ∀ v:{r:ℝ // 0<r},(v:ℝ)≤radius →
      (∀ z∈Metric.closedBall y (v:ℝ),‖row z-row y‖≤η) ∧
      WeightedJetBound J v (Metric.closedBall y (v:ℝ)) row (A+η) := by
  intro radius
  have hC:=coarse.1
  have denom : 0<1+C := by linarith
  have hA : 0≤A := (norm_nonneg _).trans center
  refine ⟨lt_min hd (lt_min w.property (div_pos (mul_pos positive w.property) denom)),?_⟩
  intro v hv
  have vd : (v:ℝ)≤d := hv.trans (min_le_left _ _)
  have vrest := hv.trans (min_le_right d _)
  have vw : (v:ℝ)≤(w:ℝ) := vrest.trans (min_le_left _ _)
  have paid : (v:ℝ)*(1+C)≤η*(w:ℝ) :=
    (le_div_iff₀ denom).mp (vrest.trans (min_le_right _ _))
  have fee : (v:ℝ)*C≤η*(w:ℝ) := by nlinarith only [paid,v.property.le]
  have ratio : (v:ℝ)/(w:ℝ)≤1 := (div_le_iff₀ w.property).mpr (by simpa only [one_mul] using vw)
  have scaled : ((v:ℝ)/(w:ℝ))*C≤η := by
    calc
      _ = ((v:ℝ)*C)/(w:ℝ) := by ring
      _ ≤ η := (div_le_iff₀ w.property).mpr fee
  have sub : Metric.closedBall y (v:ℝ)⊆Metric.closedBall y d := Metric.closedBall_subset_closedBall vd
  have gradient (z:X) (hz:z∈Metric.closedBall y (v:ℝ)) : ‖fderiv ℝ row z‖≤C/(w:ℝ) := by
    apply (le_div_iff₀ w.property).2
    simpa only [pow_one,norm_iteratedFDeriv_one,mul_comm _ (w:ℝ)] using
      coarse.2 1 (le_max_left _ _) z (sub hz)
  have oscillation (z:X) (hz:z∈Metric.closedBall y (v:ℝ)) : ‖row z-row y‖≤η := by
    have bound := (convex_closedBall y (v:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => diff t (sub ht)) gradient (Metric.mem_closedBall_self v.property.le) hz
    have distance : ‖z-y‖≤(v:ℝ) := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    calc
      _ ≤ C/(w:ℝ)*‖z-y‖ := bound
      _ ≤ C/(w:ℝ)*(v:ℝ) := mul_le_mul_of_nonneg_left distance (div_nonneg hC w.property.le)
      _ = ((v:ℝ)/(w:ℝ))*C := by ring
      _ ≤ η := scaled
  refine ⟨oscillation,add_nonneg hA positive.le,?_⟩
  intro k hk z hz
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    calc
      _ = ‖(row z-row y)+row y‖ := by rw [sub_add_cancel]
      _ ≤ ‖row z-row y‖+‖row y‖ := norm_add_le _ _
      _ ≤ A+η := by linarith only [oscillation z hz,center]
  | succ l =>
    have nonneg : 0≤(v:ℝ)/(w:ℝ) := div_nonneg v.property.le w.property.le
    have loss : ((v:ℝ)/(w:ℝ))^(l+1)≤(v:ℝ)/(w:ℝ) := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one nonneg ratio (Nat.succ_le_succ (Nat.zero_le l)))
    have price := coarse.2 (l+1) (hk.trans (le_max_right _ _)) z (sub hz)
    calc
      (v:ℝ)^(l+1)*‖iteratedFDeriv ℝ (l+1) row z‖ =
        ((v:ℝ)/(w:ℝ))^(l+1)*((w:ℝ)^(l+1)*‖iteratedFDeriv ℝ (l+1) row z‖) := by
          rw [←mul_assoc,←mul_pow,show (v:ℝ)/(w:ℝ)*(w:ℝ)=(v:ℝ) by field_simp [w.property.ne']]
      _ ≤ ((v:ℝ)/(w:ℝ))^(l+1)*C := mul_le_mul_of_nonneg_left price (pow_nonneg nonneg _)
      _ ≤ ((v:ℝ)/(w:ℝ))*C := mul_le_mul_of_nonneg_right loss hC
      _ ≤ η := scaled
      _ ≤ A+η := le_add_of_nonneg_left hA

/-- The comparison radius stays fixed when measuring on a smaller scale.
Taking one spatial derivative costs its reciprocal; order k also gains
the kth power of the ratio of the two scales. -/
theorem native_next_spatial_jet {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f₁:X→Y) {S:Set X}
    (w v:{r:ℝ // 0<r}) (J:ℕ) (R:ℝ) (price:WeightedJetBound (J+1) w S f₁ R) :
    (∀ k≤J,∀ x∈S,(v:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ f₁) x‖≤
      ((v:ℝ)/(w:ℝ))^k*(R/(w:ℝ))) ∧
    ((v:ℝ)≤w → WeightedJetBound J v S f₁ R ∧
      WeightedJetBound J v S (fderiv ℝ f₁) (R/(w:ℝ))) := by
  have next (k:ℕ) (hk:k≤J) (x:X) (hx:x∈S) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ f₁) x‖≤
        ((v:ℝ)/(w:ℝ))^k*(R/(w:ℝ)) := by
    have paid := price.2 (k+1) (Nat.add_le_add_right hk 1) x hx
    calc
      _ = ((v:ℝ)/(w:ℝ))^k*
          (((w:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) f₁ x‖)/(w:ℝ)) := by
            rw [norm_iteratedFDeriv_fderiv,div_pow,pow_succ]
            field_simp [w.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right paid w.property.le)
        (pow_nonneg (div_nonneg v.property.le w.property.le) _)
  refine ⟨next,?_⟩
  intro small
  have bounded : (v:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  refine ⟨⟨price.1,?_⟩,⟨div_nonneg price.1 w.property.le,?_⟩⟩
  · intro k hk x hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le small k) (norm_nonneg _)).trans
      (price.2 k (hk.trans (Nat.le_succ _)) x hx)
  · intro k hk x hx
    exact (next k hk x hx).trans ((mul_le_mul_of_nonneg_right
      (pow_le_one₀ (div_nonneg v.property.le w.property.le) bounded)
      (div_nonneg price.1 w.property.le)).trans_eq (one_mul _))


/-- The value of the derivative row uses the original first reading at y.
Its variation and positive weighted orders can then be made small on the
same material subball. Only the subball radius depends on the loss R/w. -/
theorem native_derivative_row_on_subball {X S T:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (row:X→S→L[ℝ]T)
    (y:X) (J:ℕ) (w:{r:ℝ // 0<r}) (d:ℝ) (hd:0<d) (R:ℝ)
    (coarse:WeightedJetBound (max 1 J+1) w (Metric.closedBall y d) row R)
    (diff:∀ x∈Metric.closedBall y d,DifferentiableAt ℝ (fderiv ℝ row) x)
    (A η:ℝ) (center:‖fderiv ℝ row y‖≤A) (pos:0<η) :
    let cost := R/(w:ℝ)
    let δloc := min d (min (w:ℝ) (η*(w:ℝ)/(1+cost)))
    0<δloc ∧ ∀ v:{r:ℝ // 0<r},(v:ℝ)≤δloc →
      (∀ x∈Metric.closedBall y (v:ℝ),‖fderiv ℝ row x-fderiv ℝ row y‖≤η) ∧
      WeightedJetBound J v (Metric.closedBall y (v:ℝ)) (fderiv ℝ row) (A+η) := by
  intro cost δloc
  have paid := (native_next_spatial_jet row w w (max 1 J) R coarse).2 le_rfl
  exact normal_row_price_on_refined_ball (fderiv ℝ row) y J w d hd cost paid.2
    diff A η center pos


/-- In the actual native chart one more order in the position table
controls the derivative of its normalized curvature. The bigger radius
w stays below the original state.width times state.amplitude^ε. -/
theorem normalized_native_shape_next_order {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas:BufferedScalarAtlas ι₁ n₁ X₁) (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
    (μ L α low:ℝ) (stage:ℕ) (state:PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic:PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (J:ℕ) (grade:J+2≤(blocks (stage+1)).grade) (w:{r:ℝ // 0<r})
    (unit:(w:ℝ)≤1) (fit:(w:ℝ)≤state.width*state.amplitude^(blocks stage).ε)
    (i:ι₁) (S:Set (E n₁)) (observed:S⊆atlas.observationSet c s i) :
    let β := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let T₀ := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade β native.part native.chart native.cutoff
      state.position T₀
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let P := max L 1
    (∀ x∈S,fderiv ℝ fn x∈firstJets L α) ∧
    WeightedJetBound (J+1) w S (fderiv ℝ fn) P ∧
    (∀ k≤J+1,∀ x∈S,(w:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| *P) ∧
    ∀ v:{r:ℝ // 0<r},∀ k≤J,∀ x∈S,
      (v:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn x‖)≤
        ((v:ℝ)/(w:ℝ))^k*((|μ⁻¹| *P)/(w:ℝ)) := by
  intro β σ current T₀ native pair Fbar fn P
  obtain ⟨first,slopes,curvature⟩ := normalized_native_shape_budget atlas c s small blocks g F μ L α
    low stage state analytic (J+1) grade w unit fit i S observed
  refine ⟨first,slopes,curvature,?_⟩
  intro v k hk x hx
  have price := curvature (k+1) (Nat.add_le_add_right hk 1) x hx
  change (w:ℝ)^(k+1)*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn x‖)≤|μ⁻¹| *P at price
  calc
    _ = ((v:ℝ)/(w:ℝ))^k*
        (((w:ℝ)^(k+1)*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn x‖))/(w:ℝ)) := by
          rw [div_pow,pow_succ]
          field_simp [w.property.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right price w.property.le)
      (pow_nonneg (div_nonneg v.property.le w.property.le) _)


/-- On the original analytic state the second derivative of the first array
already has an unweighted price. For positive differentiated orders the square
of the native smoothing width absorbs the single reciprocal width from
differentiating the curvature. This bound holds on the whole observation set. -/
theorem normalized_native_curvature_on_squared_scale {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (atlas:BufferedScalarAtlas ι₁ n₁ X₁) (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
    (μ L α low:ℝ) (stage:ℕ) (state:PhysicalIterationState (n:=n₁) (M:=X₁))
    (analytic:PhysicalAnalyticState atlas c s blocks g F μ L α low stage state)
    (J:ℕ) (grade:J+2≤(blocks (stage+1)).grade)
    (i:ι₁) (S:Set (E n₁)) (observed:S⊆atlas.observationSet c s i) :
    let β := state.width*state.amplitude^(blocks stage).ε
    let σ := (s:ℝ)*μ
    let current := installedPosition F state.position σ
    let T₀ := originalTransferDemand g current σ state.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas atlas c s small
    let pair := smoothedCorrectionPair (blocks stage).grade β native.part native.chart native.cutoff
      state.position T₀
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((atlas.chart i).symm : E n₁→X₁)) (c i) s
    let P := max L 1
    let w := min 1 β
    (∀ x∈S,fderiv ℝ fn x∈firstJets L α) ∧
    ∀ v:{r:ℝ // 0<r},(v:ℝ)≤w^2 →
      WeightedJetBound (J+1) v S (fderiv ℝ fn) P ∧
      (∀ k≤J+1,∀ x∈S,(v:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+2) fn x‖)≤|μ⁻¹| *P) ∧
      ∀ k≤J,∀ x∈S,(v:ℝ)^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn x‖)≤|μ⁻¹| *P := by
  intro β σ current T₀ native pair Fbar fn P w
  have βpos : 0<β := by
    dsimp only [β]
    have amp := state.positive
    have base := state.width_pos
    positivity
  let s₁ : {r:ℝ // 0<r} := ⟨w,lt_min zero_lt_one βpos⟩
  have unit : (s₁:ℝ)≤1 := min_le_left _ _
  have fit : (s₁:ℝ)≤β := min_le_right _ _
  obtain ⟨first,_,_,third⟩ := normalized_native_shape_next_order atlas c s small blocks g F μ L α low
    stage state analytic J grade s₁ unit fit i S observed
  refine ⟨first,?_⟩
  intro v vsq
  have wpos : 0<w := s₁.property
  have wone : w≤1 := unit
  have vw : (v:ℝ)≤w := vsq.trans (by simpa only [pow_two,one_mul] using
    (mul_le_mul_of_nonneg_right wone wpos.le))
  obtain ⟨_,firstRow,second⟩ := normalized_native_shape_budget atlas c s small blocks g F μ L α low
    stage state analytic (J+1) grade v (vw.trans unit) (vw.trans fit) i S observed
  refine ⟨firstRow,second,?_⟩
  intro k hk x hx
  cases k with
  | zero =>
    have atX := (analytic.native_tables small).2.2 i x (observed hx)
    have lowJet : ‖iteratedFDeriv ℝ 2 (fderiv ℝ fn) x‖≤L := atX.2.1 2 le_rfl
    have third₀ : ‖iteratedFDeriv ℝ 3 fn x‖≤P :=
      (show ‖iteratedFDeriv ℝ 3 fn x‖≤L by
        simpa only [norm_iteratedFDeriv_fderiv] using lowJet).trans (le_max_left _ _)
    simpa only [pow_zero,one_mul] using mul_le_mul_of_nonneg_left third₀ (abs_nonneg μ⁻¹)
  | succ l =>
    have ratio : (v:ℝ)/w≤w := (div_le_iff₀ wpos).mpr (by simpa only [pow_two] using vsq)
    have nonneg : 0≤(v:ℝ)/w := div_nonneg v.property.le wpos.le
    have power : ((v:ℝ)/w)^(l+1)≤w :=
      (show ((v:ℝ)/w)^(l+1)≤(v:ℝ)/w by
        simpa only [pow_one] using
          pow_le_pow_of_le_one nonneg (ratio.trans wone) (Nat.succ_le_succ (Nat.zero_le l))).trans ratio
    have Hpos : 0≤|μ⁻¹| *P := mul_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_right _ _))
    calc
      _ ≤ ((v:ℝ)/w)^(l+1)*((|μ⁻¹| *P)/w) := third v (l+1) hk x hx
      _ ≤ w*((|μ⁻¹| *P)/w) := mul_le_mul_of_nonneg_right power (div_nonneg Hpos wpos.le)
      _ = _ := by field_simp [wpos.ne'] <;> ring

/-- A terminal length may be prescribed before this test is applied.
The size inequality displays the reciprocal smoothing width of the first
derivative. The admissible material ball is kept as a separate condition. -/
theorem spatial_row_pair_at_prescribed_scale {X S T:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (row:X→S→L[ℝ]T)
    (J:ℕ) (w t:{r:ℝ // 0<r}) (unit:(w:ℝ)≤1) (y:X) (d:ℝ) (hd:0<d) (R:ℝ)
    (coarse:WeightedJetBound (max 1 J+1) w (Metric.closedBall y d) row R)
    (smooth₀:∀ x∈Metric.closedBall y d,DifferentiableAt ℝ row x)
    (smooth₁:∀ x∈Metric.closedBall y d,DifferentiableAt ℝ (fderiv ℝ row) x)
    (B η:ℝ) (value:‖row y‖≤B) (first:‖fderiv ℝ row y‖≤B) (pos:0<η)
    (inside:(t:ℝ)≤d) (smaller:(t:ℝ)≤w) (fee:(t:ℝ)*(1+R/(w:ℝ))≤η*(w:ℝ)) :
    (∀ x∈Metric.closedBall y (t:ℝ),‖row x-row y‖≤η ∧ ‖fderiv ℝ row x-fderiv ℝ row y‖≤η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) row (B+η) ∧
    WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ row) (B+η) := by
  have hR := coarse.1
  have step : R≤R/(w:ℝ) := (le_div_iff₀ w.property).mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left unit hR)
  have valueFee : (t:ℝ)*(1+R)≤η*(w:ℝ) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right step 1) t.property.le).trans fee
  have room₀ : (t:ℝ)≤min d (min (w:ℝ) (η*(w:ℝ)/(1+R))) :=
    le_min inside (le_min smaller ((le_div_iff₀ (by linarith : 0<1+R)).mpr valueFee))
  have loss : 0≤R/(w:ℝ) := div_nonneg hR w.property.le
  have room₁ : (t:ℝ)≤min d (min (w:ℝ) (η*(w:ℝ)/(1+R/(w:ℝ)))) :=
    le_min inside (le_min smaller ((le_div_iff₀ (by linarith : 0<1+R/(w:ℝ))).mpr fee))
  have low : WeightedJetBound (max 1 J) w (Metric.closedBall y d) row R :=
    ⟨hR,fun k hk x hx=>coarse.2 k (hk.trans (Nat.le_succ _)) x hx⟩
  obtain ⟨osc₀,val⟩ := (normal_row_price_on_refined_ball row y J w d hd R low smooth₀ B η value pos).2 t room₀
  obtain ⟨osc₁,jet⟩ :=
    (native_derivative_row_on_subball row y J w d hd R coarse smooth₁ B η first pos).2 t room₁
  exact ⟨fun x hx=>⟨osc₀ x hx,osc₁ x hx⟩,val,jet⟩

/-- This form can be checked directly with a state-width power estimate,
without dividing the prescribed terminal length by the smoothing width. -/
theorem spatial_squared_width_fee {t w η R:ℝ} (positive:0<w) (unit:w≤1) (ht:0≤t)
    (paid:t*(1+R)≤η*w^2) : t*(1+R/w)≤η*w := by
  apply (mul_le_mul_iff_of_pos_right positive).mp
  calc
    t*(1+R/w)*w = t*(w+R) := by field_simp [positive.ne'] <;> ring
    _ ≤ t*(1+R) := mul_le_mul_of_nonneg_left (add_le_add_left unit R) ht
    _ ≤ η*w^2 := paid
    _ = η*w*w := by ring

/-- Both original feedback bands at their prescribed wavelength. The auxiliary
moment radius is strictly larger than that wavelength. The 512th power of
its ratio to the native width pays one reciprocal native width. -/
theorem native_feedback_interpolation_window {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    {A:BufferedScalarAtlas ι₁ n₁ X₁} {c:ι₁→E n₁} {s:{r:ℝ // 0<r}} {small:(s:ℝ)≤1}
    {blocks:ℕ→TransferBlock} {g:Reference.Draft.Metric n₁ X₁} {F:X₁→E (criticalDim n₁)}
    {μ:ℝ} {stage:ℕ} {p:PhysicalIterationState (n:=n₁) (M:=X₁)}
    (standard:PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p)
    (exp:(blocks stage).ε=blockExponent stage/2048) (par:PhysicalFeedbackParameters n₁ stage)
    (x:ℝ) (label:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) :
    let h := p.amplitude
    let w := p.width*h^(blocks stage).ε
    let a := blockExponent stage/1024
    let u := w*h^a
    let t := Real.sqrt (h^x)
    let gain := physicalFeedbackMargin stage-a
    0<w ∧ w≤1 ∧ 0<u ∧ u≤w ∧ 0<t ∧ t≤u ∧ 0<gain ∧ t/u≤h^gain ∧
      (∀ k:ℕ,(u/w)^(512+k)≤w) ∧ ∀ M₁:ℝ,0≤M₁ → ∀ η:ℝ,0<η →
        h≤fixedSourceThreshold M₁ gain η → M₁*(t/u)≤η := by
  intro h w a u t gain
  have hh : 0<h := p.positive
  have h1 : h≤1 := p.small.le
  have aa := blockExponent_pos stage
  have gap := standard.feedback_margin exp
  have hg : 0<gain := by
    dsimp only [gain,a,physicalFeedbackMargin]
    linarith only [aa]
  have width : w=h^(p.incomingExponent+(blocks stage).ε) := (Real.rpow_add hh _ _).symm
  have hw : 0<w := by rw [width]; exact Real.rpow_pos_of_pos hh _
  have hw1 : w≤1 := by
    rw [width]
    exact Real.rpow_le_one hh.le h1 (add_nonneg p.nonnegativeExponent (blocks stage).ε_pos.le)
  have ha : 0<a := div_pos aa (by norm_num)
  have unit := Real.rpow_le_one hh.le h1 ha.le
  have hu : 0<u := mul_pos hw (Real.rpow_pos_of_pos hh _)
  have uw : u≤w := mul_le_of_le_one_right hw.le unit
  have frac : u/w=h^a := by dsimp only [u]; field_simp [hw.ne']
  have ht : 0<t := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have root : t=h^(x/2) := by
    rw [show t=Real.sqrt (h^x) from rfl,Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have rangeX : blockExponent stage≤x := by rcases label with e | e <;> rw [e] <;> linarith [par.beta_pos]
  have scale : u=h^(p.incomingExponent+(blocks stage).ε+a) := by
    exact (congrArg (fun z:ℝ=>z*h^a) width).trans (Real.rpow_add hh _ _).symm
  have fine : t/u≤h^gain := by
    rw [root,scale,←Real.rpow_sub hh]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    dsimp only [gain]
    linarith only [gap,rangeX]
  have tu : t≤u := (div_le_one hu).mp (fine.trans (Real.rpow_le_one hh.le h1 hg.le))
  have power : (u/w)^512≤w := by
    rw [frac,width]
    calc
      (h^a)^(512:ℕ) = (h^a)^((512:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ = h^(a*(512:ℝ)) := (Real.rpow_mul hh.le _ _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_ge hh h1
        dsimp only [a]
        linarith only [gap,physicalFeedbackMargin_pos stage]
  refine ⟨hw,hw1,hu,uw,ht,tu,hg,fine,?_,?_⟩
  · intro k
    have rat : 0≤u/w := div_nonneg hu.le hw.le
    have rat₁ : u/w≤1 := (div_le_one hw).mpr uw
    exact (pow_le_pow_of_le_one rat rat₁ (Nat.le_add_right 512 k)).trans power
  · intro M₁ hM η hη paid
    obtain ⟨_,_,allowed⟩ := fixedSourceThreshold_spec hM hg hη
    have bound := allowed h 1 hh paid zero_lt_one le_rfl 1 le_rfl M₁ hM le_rfl
    exact (mul_le_mul_of_nonneg_left fine hM).trans
      (by simpa only [one_mul,pow_one,mul_comm M₁] using bound)

open MeasureTheory in
/-- A moment kernel recovers the intermediate derivatives on the actual inner
observation set from the bounded field and the paid top derivatives on its
collar. The convolution is used only inside this estimate. -/
theorem native_intermediate_material_jets {n₁:ℕ} {Y:Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (m J:ℕ) (u:E n₁→Y) (U V:Set (E n₁))
    (ou:IsOpen U) (ov:IsOpen V) (smooth:ContDiffOn ℝ ∞ u V)
    (w:{r:ℝ // 0<r}) (collar:∀ x∈U,Metric.closedBall x (w:ℝ)⊆V)
    (L B:ℝ) (hL:0≤L) (hB:0≤B)
    (low:∀ x∈V,‖u x‖≤L)
    (high:∀ j≤J,∀ x∈V,(w:ℝ)^(m+1+j)*‖iteratedFDeriv ℝ (m+1+j) u x‖≤B) :
    let K := fixedSmoothingKernel (volume:Measure (E n₁)) 1 zero_lt_one m
    WeightedJetBound J w U u
      (L*kernelGainConstant volume K J+B*kernelTailConstant volume K (m+1)) := by
  intro K
  let base := normalizedSmoothingBase (volume:Measure (E n₁)) 1 zero_lt_one
  have ks := fixedSmoothingKernel_spec (volume:Measure (E n₁)) 1 zero_lt_one m
  have bs := normalizedSmoothingBase_spec (volume:Measure (E n₁)) 1 zero_lt_one
  have sm : ContDiff ℝ ∞ K := ks.1
  have cc : HasCompactSupport K := ks.2.1
  have keep : tsupport K⊆Metric.ball (0:E n₁) 1 := ks.2.2.1
  have sub : U⊆V := fun x hx => collar x hx (Metric.mem_closedBall_self w.property.le)
  have seg (x:E n₁) (hx:x∈U) (y:E n₁) (hy:y∈tsupport K) (t:ℝ) (ht:t∈Set.Icc (0:ℝ) 1) :
      x-t • ((w:ℝ) • y)∈V := by
    apply collar x hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    rw [show x-t • ((w:ℝ) • y)-x=-(t • ((w:ℝ) • y)) by abel]
    simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_pos w.property]
    have vy : ‖y‖≤1 := (show ‖y‖<1 by simpa only [Metric.mem_ball,dist_zero_right] using keep hy).le
    exact (mul_le_of_le_one_left (mul_nonneg w.property.le (norm_nonneg y)) ht.2).trans
      (mul_le_of_le_one_right w.property.le vy)
  have window (x:E n₁) (hx:x∈U) (y:E n₁) (hy:y∈tsupport K) : x-(w:ℝ)•y∈V := by
    simpa only [one_smul] using seg x hx y hy 1 (by simp)
  have gain := kernelGainConstant_nonneg (volume:Measure (E n₁)) K J
  have tail := kernelTailConstant_nonneg (volume:Measure (E n₁)) K (m+1)
  refine ⟨add_nonneg (mul_nonneg hL gain) (mul_nonneg hB tail),?_⟩
  intro j hj x hx
  let f₀ := signedSmoothing volume K (w:ℝ) u
  let weight := (w:ℝ)^(m+1+j)
  have wp : 0<weight := pow_pos w.property _
  have sampler := signedSmoothing_local_derivative_gain volume sm cc ou ov smooth.continuousOn
    w.property window L hL low j hx
  have atTop (y:E n₁) (hy:y∈Function.support K) (t:ℝ) (ht:t∈Set.Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (m+1+j) u (x-t • ((w:ℝ) • y))‖≤B/weight := by
    apply (le_div_iff₀ wp).mpr
    simpa only [weight,mul_comm _ ((w:ℝ)^(m+1+j))] using high j hj _ (seg x hx y (subset_tsupport K hy) t ht)
  have error := signedSmoothing_derivative_error_le volume bs.1 bs.2.1 bs.2.2.1 m m j le_rfl
    ou ov sub smooth (w:ℝ) seg hx (B/weight) atTop
  have Ssmooth := signedSmoothing_contDiffOn volume sm cc ou ov smooth (w:ℝ) window
  change ‖iteratedFDeriv ℝ j (f₀-u) x‖≤_ at error
  rw [iteratedFDeriv_sub_apply ((Ssmooth.contDiffAt (ou.mem_nhds hx)).of_le (by simp))
    ((smooth.contDiffAt (ov.mem_nhds (sub hx))).of_le (by simp))] at error
  have sj : 0≤(w:ℝ)^j := pow_nonneg w.property.le _
  have price₀ : (w:ℝ)^j*‖iteratedFDeriv ℝ j f₀ x‖≤L*kernelGainConstant volume K J := by
    calc
      _ ≤ (w:ℝ)^j*((L*((w:ℝ)⁻¹)^j)*∫ y,‖iteratedFDeriv ℝ j K y‖) :=
        mul_le_mul_of_nonneg_left sampler sj
      _ = L*∫ y,‖iteratedFDeriv ℝ j K y‖ := by rw [inv_pow]; field_simp [w.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (kernelDerivative_L1_le_gainConstant volume K hj) hL
  have price₁ : (w:ℝ)^j*‖iteratedFDeriv ℝ j f₀ x-iteratedFDeriv ℝ j u x‖≤
      B*kernelTailConstant volume K (m+1) := by
    let mom := ∫ y,|K y| *‖y‖^(m+1)
    calc
      _ ≤ (w:ℝ)^j*((B/weight*|(w:ℝ)|^(m+1)/(m.factorial:ℝ))*mom) :=
        mul_le_mul_of_nonneg_left error sj
      _ = B*(mom/(m.factorial:ℝ)) := by
        dsimp only [weight]
        rw [abs_of_pos w.property,pow_add _ (m+1) j]
        have fact : (m.factorial:ℝ)≠0 := by positivity
        field_simp [w.property.ne',fact] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (moment_le_kernelTailConstant volume K (Nat.lt_succ_self m)) hB
  have triangle : ‖iteratedFDeriv ℝ j u x‖ ≤
      ‖iteratedFDeriv ℝ j f₀ x‖+‖iteratedFDeriv ℝ j f₀ x-iteratedFDeriv ℝ j u x‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le (iteratedFDeriv ℝ j f₀ x) (iteratedFDeriv ℝ j f₀ x-iteratedFDeriv ℝ j u x)
  exact (mul_le_mul_of_nonneg_left triangle sj).trans (by rw [mul_add]; exact add_le_add price₀ price₁)

open MeasureTheory in
/-- On either prescribed grid band, the wavelength and the interior collar
are read at the same state. The top table is consulted only through the
displayed grade. The numerical price is independent of that state. -/
theorem normalized_native_curvature_on_feedback_bands {n₁:ℕ} {X₁ ι₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype ι₁]
    (A:BufferedScalarAtlas ι₁ n₁ X₁) (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
    (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
    (μ L α low:ℝ) (stage:ℕ) (p:PhysicalIterationState (n:=n₁) (M:=X₁))
    (standard:PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p)
    (data:PhysicalAnalyticState A c s blocks g F μ L α low stage p)
    (exp:(blocks stage).ε=blockExponent stage/2048) (par:PhysicalFeedbackParameters n₁ stage)
    (x:ℝ) (label:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (J:ℕ) (grade:J+514≤(blocks (stage+1)).grade) (i:ι₁) :
    let h := p.amplitude
    let w := p.width*h^(blocks stage).ε
    let u := w*h^(blockExponent stage/1024)
    let t := Real.sqrt (h^x)
    let σ := (s:ℝ)*μ
    let current := installedPosition F p.position σ
    let demand := originalTransferDemand g current σ p.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas A c s small
    let pair := smoothedCorrectionPair (blocks stage).grade w native.part native.chart native.cutoff p.position demand
    let Fbar := installedPosition F pair.1 σ
    let fn := nativePosition (Fbar ∘ ((A.chart i).symm : E n₁→X₁)) (c i) s
    let P := max L 1
    let K := fixedSmoothingKernel (volume:Measure (E n₁)) 1 zero_lt_one 511
    let price := P*kernelGainConstant volume K J + kernelTailConstant volume K 512
    ∀ (U V:Set (E n₁)),IsOpen U → IsOpen V → V⊆A.observationSet c s i∩(native.chart i).target →
      (∀ y∈U,Metric.closedBall y u⊆V) →
      (∀ k≤J,∀ y∈U,t^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn y‖)≤|μ⁻¹| *price) ∧
      ∀ η:ℝ,0<η →
        h≤fixedSourceThreshold (|μ⁻¹| *price) (physicalFeedbackMargin stage-blockExponent stage/1024) η →
        ∀ k≤J,0<k → ∀ y∈U,t^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn y‖)≤η := by
  intro h w u t σ current demand native pair Fbar fn P K price U V ou ov observed collar
  obtain ⟨hw,_,hu,_,ht,tu,hgain,fine,absorbed,threshold⟩ :=
    native_feedback_interpolation_window standard exp par x label
  let field := iteratedFDeriv ℝ 3 fn
  have package := data.native_tables small
  have smoothG : ContDiffOn ℝ ∞ (Fbar ∘ ((native.chart i).symm : E n₁→X₁)) V := by
    intro z hz
    exact (((package.1 ((native.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (native.maximal i) (observed hz).2)).contDiffAt).contDiffWithinAt
  have smoothFn : ContDiffOn ℝ ∞ fn V := by
    change ContDiffOn ℝ ∞ (fun z=> (s:ℝ)⁻¹ • ((Fbar ∘ ((native.chart i).symm : E n₁→X₁)) z -
      Fbar ((A.chart i).symm (c i)))) V
    exact (smoothG.sub (contDiffOn_const (c := Fbar ((A.chart i).symm (c i))))).const_smul (s:ℝ)⁻¹
  have smoothField : ContDiffOn ℝ ∞ field V := fun z hz =>
    ((smoothFn.contDiffAt (ov.mem_nhds hz)).iteratedFDeriv_right (by simp)).contDiffWithinAt
  have val (z:E n₁) (hz:z∈V) : ‖field z‖≤P := by
    have paid := (package.2.2 i z (observed hz).1).2.1 2 le_rfl
    exact (show ‖field z‖≤L by simpa only [field,norm_iteratedFDeriv_fderiv] using paid).trans (le_max_left _ _)
  have highest (k:ℕ) (hk:k≤J) (z:E n₁) (hz:z∈V) :
      u^(511+1+k)*‖iteratedFDeriv ℝ (511+1+k) field z‖≤1 := by
    have nativeOrder := (package.2.2 i z (observed hz).1).2.2.1 (512+k+2) (by omega) (by omega)
    have weighted : w^(512+k+1)*‖iteratedFDeriv ℝ (512+k) field z‖≤1 := by
      rw [show 512+k+2-1=512+k+1 by omega] at nativeOrder
      simpa only [field,norm_iteratedFDeriv_iteratedFDeriv,norm_iteratedFDeriv_fderiv] using nativeOrder
    have coeff : 0≤(u/w)^(512+k)/w := div_nonneg (pow_nonneg (div_nonneg hu.le hw.le) _) hw.le
    calc
      _ = ((u/w)^(512+k)/w)*(w^(512+k+1)*‖iteratedFDeriv ℝ (512+k) field z‖) := by
        rw [div_pow,pow_succ w (512+k),←mul_assoc,←mul_assoc,mul_right_comm _ (w^(512+k)) w,div_mul_cancel₀ _ hw.ne',
          div_mul_cancel₀ _ (pow_ne_zero _ hw.ne')]
      _ ≤ ((u/w)^(512+k)/w)*1 := mul_le_mul_of_nonneg_left weighted coeff
      _ ≤ 1 := by rw [mul_one]; exact (div_le_one hw).mpr (absorbed k)
  have hP : 0≤P := zero_le_one.trans (le_max_right _ _)
  have bnd := native_intermediate_material_jets 511 J field U V ou ov smoothField
    ⟨u,hu⟩ collar P 1 hP zero_le_one val highest
  have paid : WeightedJetBound J ⟨u,hu⟩ U field price := by simpa only [one_mul] using bnd
  have hf : 0≤|μ⁻¹| *price := mul_nonneg (abs_nonneg _) paid.1
  have ratio : t/u≤1 := (div_le_one hu).mpr tu
  have ratio₀ : 0≤t/u := div_nonneg ht.le hu.le
  have scaled (k:ℕ) (hk:k≤J) (y:E n₁) (hy:y∈U) :
      t^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn y‖)≤(t/u)^k*(|μ⁻¹| *price) := by
    have now : u^k*‖iteratedFDeriv ℝ (k+3) fn y‖≤price := by
      simpa only [field,norm_iteratedFDeriv_iteratedFDeriv] using paid.2 k hk y hy
    calc
      _ = (t/u)^k*(|μ⁻¹| *(u^k*‖iteratedFDeriv ℝ (k+3) fn y‖)) := by
        symm
        rw [div_pow,←mul_assoc,←mul_assoc,mul_right_comm _ |μ⁻¹| (u^k),
          div_mul_cancel₀ _ (pow_ne_zero _ hu.ne'),mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left now (abs_nonneg _)) (pow_nonneg ratio₀ _)
  refine ⟨?_,?_⟩
  · intro k hk y hy
    exact (scaled k hk y hy).trans ((mul_le_mul_of_nonneg_right
      (pow_le_one₀ ratio₀ ratio) hf).trans_eq (one_mul _))
  · intro η hη fit k hk positive y hy
    have pow : (t/u)^k≤t/u := by
      simpa only [pow_one] using pow_le_pow_of_le_one ratio₀ ratio positive
    exact (scaled k hk y hy).trans ((mul_le_mul_of_nonneg_right pow hf).trans
      (by simpa only [mul_comm (|μ⁻¹| *price)] using threshold (|μ⁻¹| *price) hf η hη fit))


/-- On the original finite polar cover, the gap from the one-eighth room
to its one-quarter observation collar is chosen before the terminal width,
center coordinates and feedback state. -/
theorem FundedPolarChartCover.native_interpolation_collars {n₁ m₁:ℕ} {X₁ ι₁ Z:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁]
    [T2Space X₁] [CompactSpace X₁] [BoundarylessManifold 𝓘(ℝ,E n₁) X₁] [Fintype ι₁]
    {A:BufferedScalarAtlas ι₁ n₁ X₁} {collars:PrefixChartCollars A m₁} {patch:Z→Set X₁}
    (rooms:FundedPolarChartCover A collars patch) :
    ∃ gap>0,∀ a∈rooms.centers,∀ (centers:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1),
      let i := rooms.chart a
      let point := fun z:E n₁=>centers i+(s:ℝ) • z
      let outer := point ⁻¹' Metric.ball (A.chart i a) (rooms.radius a/4)
      let inner := point ⁻¹' Metric.ball (A.chart i a) (rooms.radius a/8)
      let native := TransferAtlas.ofBufferedScalarAtlas A centers s small
      IsOpen inner ∧ IsOpen outer ∧ outer⊆A.observationSet centers s i∩(native.chart i).target ∧
      ∀ u:ℝ,u≤gap → ∀ x∈inner,Metric.closedBall x u⊆outer := by
  classical
  obtain ⟨gap,hgap,paid⟩ := positive_floor_on_finset (fun a:X₁=>rooms.radius a/8)
    (fun a=>div_pos (rooms.positive a) (by norm_num)) rooms.centers
  refine ⟨gap,hgap,?_⟩
  intro a ha centers s small i point outer inner native
  have continuous : Continuous point := continuous_const.add (continuous_id.const_smul (s:ℝ))
  refine ⟨Metric.isOpen_ball.preimage continuous,Metric.isOpen_ball.preimage continuous,?_,?_⟩
  · intro z hz
    have rpos := rooms.positive a
    have big : point z∈Metric.closedBall (A.chart i a) (rooms.radius a) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (show rooms.radius a/4≤rooms.radius a by linarith) hz)
    have supported := rooms.supported a _ big
    refine ⟨?_,collars.patch_target i supported.1⟩
    change z∈tsupport (nativeOuterCutoff (A.cutoff i) (centers i) s)
    rw [nativeOuterCutoff_tsupport]
    exact subset_tsupport _ (supported.2.1.trans_ne one_ne_zero)
  · intro u bound y hy z hz
    have movement : _root_.Dist.dist (point z) (point y)≤gap := by
      have dst : ‖z-y‖≤u := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
      calc
        _ = (s:ℝ)*‖z-y‖ := by
          rw [dist_eq_norm,show point z-point y=(s:ℝ) • (z-y) by dsimp only [point]; rw [smul_sub]; abel,
            norm_smul,Real.norm_eq_abs,abs_of_pos s.property]
        _ ≤ ‖z-y‖ := mul_le_of_le_one_left (norm_nonneg _) small
        _ ≤ _ := dst.trans bound
    have close : _root_.Dist.dist (point y) (A.chart i a)<rooms.radius a/8 := hy
    have step := dist_triangle (point z) (point y) (A.chart i a)
    change _root_.Dist.dist (point z) (A.chart i a)<rooms.radius a/4
    linarith only [step,movement,close,paid a ha]

/-- At the unchanged state, the fixed-source entry cap pays the entire
spatial moment radius inside an earlier material collar. -/
theorem native_interpolation_buffer_fee {h w x gap:ℝ} (hh:0<h) (hw:w≤1) (hx:0<x)
    (positive:0<gap) (entry:h≤fixedSourceThreshold 1 (x/1024) gap) :
    w*h^(x/1024)≤gap := by
  obtain ⟨_,_,pay⟩ := fixedSourceThreshold_spec (show 0≤(1:ℝ) by norm_num)
    (div_pos hx (by norm_num) : 0<x/1024) positive
  have paid := pay h 1 hh entry zero_lt_one le_rfl 1 le_rfl 1 (by norm_num) le_rfl
  have fits : h^(x/1024)≤gap := by simpa only [one_mul,mul_one,pow_one] using paid
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hw).trans fits

open MeasureTheory in
/-- Before the state and both wavelength bands, one entry cap pays both
the original spatial collar and all positive curvature jets through J.
The statement can be applied to an already prescribed h exactly when that
entry inequality is available for it. -/
theorem FundedPolarChartCover.feedback_curvature_on_original_rooms {n₁ m₁:ℕ} {X₁ ι₁ Z:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁]
    [T2Space X₁] [CompactSpace X₁] [BoundarylessManifold 𝓘(ℝ,E n₁) X₁] [Fintype ι₁]
    {A:BufferedScalarAtlas ι₁ n₁ X₁} {collars:PrefixChartCollars A m₁} {patch:Z→Set X₁}
    (rooms:FundedPolarChartCover A collars patch) :
    ∃ gap>0,∀ (stage J:ℕ) (μ L η:ℝ),0<η →
      let K := fixedSmoothingKernel (volume:Measure (E n₁)) 1 zero_lt_one 511
      let price := (max L 1)*kernelGainConstant volume K J+kernelTailConstant volume K 512
      let gain := physicalFeedbackMargin stage-blockExponent stage/1024
      let cap := min (fixedSourceThreshold 1 (blockExponent stage/1024) gap)
        (fixedSourceThreshold (|μ⁻¹| *price) gain η)
      0<cap ∧ ∀ (a:X₁),a∈rooms.centers → ∀ (c:ι₁→E n₁) (s:{r:ℝ // 0<r}) (small:(s:ℝ)≤1)
        (blocks:ℕ→TransferBlock) (g:Reference.Draft.Metric n₁ X₁) (F:X₁→E (criticalDim n₁))
        (α low:ℝ) (p:PhysicalIterationState (n:=n₁) (M:=X₁)),
        PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p →
        PhysicalAnalyticState A c s blocks g F μ L α low stage p →
        (blocks stage).ε=blockExponent stage/2048 → J+514≤(blocks (stage+1)).grade → p.amplitude≤cap →
        ∀ (par:PhysicalFeedbackParameters n₁ stage) (x:ℝ),
          (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          let i := rooms.chart a
          let U := (fun z:E n₁=>c i+(s:ℝ)•z) ⁻¹' Metric.ball (A.chart i a) (rooms.radius a/8)
          let β := p.width*p.amplitude^(blocks stage).ε
          let σ := (s:ℝ)*μ
          let current := installedPosition F p.position σ
          let demand := originalTransferDemand g current σ p.amplitude
          let nat := TransferAtlas.ofBufferedScalarAtlas A c s small
          let pair := smoothedCorrectionPair (blocks stage).grade β nat.part nat.chart nat.cutoff p.position demand
          let Fbar := installedPosition F pair.1 σ
          let fn := nativePosition (Fbar ∘ ((A.chart i).symm : E n₁→X₁)) (c i) s
          let t := Real.sqrt (p.amplitude^x)
          (∀ k≤J,∀ y∈U,t^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn y‖)≤|μ⁻¹| *price) ∧
          ∀ k≤J,0<k → ∀ y∈U,t^k*(|μ⁻¹| *‖iteratedFDeriv ℝ (k+3) fn y‖)≤η := by
  obtain ⟨gap,hgap,room⟩ := rooms.native_interpolation_collars
  refine ⟨gap,hgap,?_⟩
  intro stage J μ L η hη K price gain cap
  have x₀ := blockExponent_pos stage
  have gainPos : 0<gain := by dsimp only [gain,physicalFeedbackMargin]; linarith only [x₀]
  have Ppos : 0≤max L 1 := zero_le_one.trans (le_max_right _ _)
  have pricePos : 0≤price := add_nonneg (mul_nonneg Ppos (kernelGainConstant_nonneg volume K J))
    (kernelTailConstant_nonneg volume K 512)
  refine ⟨lt_min (fixedSourceThreshold_spec (by norm_num : 0≤(1:ℝ)) (div_pos x₀ (by norm_num)) hgap).1
    (fixedSourceThreshold_spec (mul_nonneg (abs_nonneg μ⁻¹) pricePos) gainPos hη).1,?_⟩
  intro a ha c s small blocks g F α low p standard data exp grade entry par x label
    i U β σ current demand nat pair Fbar fn t
  obtain ⟨ou,ov,observed,collar⟩ := room a ha c s small
  have width := native_feedback_interpolation_window standard exp par x label
  have fit := native_interpolation_buffer_fee p.positive width.2.1 x₀ hgap (entry.trans (min_le_left _ _))
  obtain ⟨bounded,decay⟩ := normalized_native_curvature_on_feedback_bands A c s small blocks g F
    μ L α low stage p standard data exp par x label J grade i U _ ou ov observed (collar _ fit)
  exact ⟨bounded,decay η hη (entry.trans (min_le_right _ _))⟩

open MeasureTheory GlobalEmbedding.Offline in
/-- At the feedback length the original complete derivative of the row has the
center price up to η. The fourth intermediate ball is used for the actual
smooth row and its low and high derivatives. The conclusion uses the closed
ball of the prescribed fine length and does not use a radius from continuity. -/
theorem normal_derivative_on_feedback_ball {d:ℕ} {S Y:Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y]
    (F:E d→S→L[ℝ]Y) (y:E d) (J:ℕ) (ord:1≤J) (w u t:{r:ℝ // 0<r})
    (tu:(t:ℝ)≤u) (gain:∀ k:ℕ,((u:ℝ)/(w:ℝ))^(512+k)≤w)
    (B A C η:ℝ) (hη:0<η)
    (smooth:ContDiffOn ℝ ∞ F (Metric.ball y (4*(u:ℝ))))
    (low:∀z∈Metric.ball y (4*(u:ℝ)),‖fderiv ℝ F z‖≤B)
    (hB:0≤B) (center:‖fderiv ℝ F y‖≤A)
    (high:WeightedJetBound (J+513) w (Metric.ball y (4*(u:ℝ))) F C) :
    let kernel := fixedSmoothingKernel (volume:Measure (E d)) 1 zero_lt_one 511
    let R := B*kernelGainConstant volume kernel J+C*kernelTailConstant volume kernel 512
    (1+R)*((t:ℝ)/(u:ℝ))≤η →
      (∀z∈Metric.closedBall y (t:ℝ),‖fderiv ℝ F z-fderiv ℝ F y‖≤η) ∧
      WeightedJetBound J t (Metric.closedBall y (t:ℝ)) (fderiv ℝ F) (A+η) := by
  intro kernel R entry
  let U := Metric.ball y (2*(u:ℝ))
  let V := Metric.ball y (4*(u:ℝ))
  have opU : IsOpen U := Metric.isOpen_ball
  have opV : IsOpen V := Metric.isOpen_ball
  have collar (z:E d) (hz:z∈U) : Metric.closedBall z (u:ℝ)⊆V := by
    intro p hp
    have near₀ : _root_.Dist.dist p z≤(u:ℝ) := hp
    have old : _root_.Dist.dist z y<2*(u:ℝ) := hz
    change _root_.Dist.dist p y<4*(u:ℝ)
    linarith only [dist_triangle p z y,near₀,old,u.property]
  have fine (k:ℕ) (hk:k≤J) (z:E d) (hz:z∈V) :
      (u:ℝ)^(511+1+k)*‖iteratedFDeriv ℝ (511+1+k) (fderiv ℝ F) z‖≤C := by
    have fee := high.2 (512+k+1) (by omega) z hz
    have inv := gain k
    rw [div_pow] at inv
    have p := (div_le_iff₀ (pow_pos w.property (512+k))).mp inv
    have step : (u:ℝ)^(512+k)≤(w:ℝ)^(512+k+1) := by
      rw [pow_succ]
      simpa only [mul_comm (w:ℝ) ((w:ℝ)^(512+k))] using p
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_mul_of_nonneg_right step (norm_nonneg _)).trans fee
  have df := smooth.fderiv_of_isOpen opV (m:=∞) (by simp)
  have interp := native_intermediate_material_jets 511 J (fderiv ℝ F) U V opU opV
    df u collar B C hB high.1 low fine
  have into : Metric.closedBall y (u:ℝ)⊆U := fun z hz =>
    show _root_.Dist.dist z y<2*(u:ℝ) from lt_of_le_of_lt hz (by linarith only [u.property])
  have coarse : WeightedJetBound (max 1 J) u (Metric.closedBall y (u:ℝ)) (fderiv ℝ F) R :=
    ⟨interp.1,fun k hk z hz=>interp.2 k (hk.trans (max_le ord le_rfl)) z (into hz)⟩
  have hv (z:E d) (hz:z∈Metric.closedBall y (u:ℝ)) : z∈V :=
    collar z (into hz) (Metric.mem_closedBall_self u.property.le)
  have diff := fun z (hz:z∈Metric.closedBall y (u:ℝ)) =>
    (df.contDiffAt (opV.mem_nhds (hv z hz))).differentiableAt (by simp)
  have buy := normal_row_price_on_refined_ball (fderiv ℝ F) y J u (u:ℝ) u.property R
    coarse diff A η center hη
  apply buy.2 t
  refine le_min tu (le_min tu ?_)
  have denom : 0<1+R := by linarith only [coarse.1]
  apply (le_div_iff₀ denom).mpr
  have paid := (div_le_iff₀ u.property).mp
    (show ((t:ℝ)*(1+R))/(u:ℝ)≤η from by
      calc _ = (1+R)*((t:ℝ)/(u:ℝ)) := by ring
           _ ≤ η := entry)
  exact paid


/-- The same scalar entrance pays the radius and the variation of a field with a
fixed unweighted first-derivative price. It applies to either physical band,
also when the closed ball is enlarged by a fixed factor. -/
theorem feedback_frame_radius_cap (stage:ℕ) (b Q gap η:ℝ)
    (hb:0<b) (hQ:0≤Q) (hg:0<gap) (hη:0<η) :
    ∃ entry>0,∀ {h x:ℝ},0<h → h≤1 → h≤entry → blockExponent stage≤x →
      let d:=b*Real.sqrt (h^x)
      0<d ∧ d≤1 ∧ d≤gap ∧ Q*d≤η := by
  let K:=b*(1+Q)
  let e:=blockExponent stage/2
  let ε:=min 1 (min gap η)
  have hK : 0≤K := mul_nonneg hb.le (by linarith)
  have he : 0<e := half_pos (blockExponent_pos stage)
  have eps : 0<ε := lt_min zero_lt_one (lt_min hg hη)
  obtain ⟨positive,_,pay⟩ := fixedSourceThreshold_spec hK he eps
  refine ⟨fixedSourceThreshold K e ε,positive,?_⟩
  intro h x hh unit enter bigger d
  have a := pay h 1 hh enter zero_lt_one le_rfl 1 le_rfl K hK le_rfl
  have fee : h^e*K≤ε := by simpa only [one_mul,mul_one,pow_one] using a
  have root : Real.sqrt (h^x)=h^(x/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have cash : Real.sqrt (h^x)≤h^e := by
    rw [root]
    exact Real.rpow_le_rpow_of_exponent_ge hh unit (by dsimp only [e]; linarith)
  have hd : 0<d := mul_pos hb (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _))
  have joint : (1+Q)*d≤ε := by
    calc _ = Real.sqrt (h^x)*K := by dsimp only [d,K]; ring
         _ ≤ h^e*K := mul_le_mul_of_nonneg_right cash hK
         _ ≤ ε := fee
  have radius : d≤ε := (le_mul_of_one_le_left hd.le (by linarith : 1≤1+Q)).trans joint
  have both : ε≤min gap η := min_le_right _ _
  exact ⟨hd,radius.trans (min_le_left _ _),radius.trans (both.trans (min_le_left _ _)),
    (mul_le_mul_of_nonneg_right (by linarith : Q≤1+Q) hd.le).trans (joint.trans (both.trans (min_le_right _ _)))⟩


/-- Both Gaussian displacement bands, including the coarse flight and an
additional loss through twice the sampled eta, fit one common exponent. -/
theorem gaussian_flight_exponent {n₁ stage:ℕ} (par:PhysicalFeedbackParameters n₁ stage)
    {x loss:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (lossPaid:loss≤2*par.η) :
    blockExponent stage-blockExponent stage/256≤x-2*par.β-2*loss := by
  have e := blockExponent_pos stage
  have nβ : 0≤(n₁:ℝ)*par.β := mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le
  have det := par.determinant_loss
  dsimp only [physicalFeedbackMargin] at det
  have lower : blockExponent stage≤x := by rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos]
  nlinarith only [par.fine_width,lower,lossPaid,det,nβ,e]

/-- The fixed wavelengths and the interval of squared exponents used for
Gaussian displacement share the same finite moment estimate. -/
def sampledFeedbackBand {n₁ stage:ℕ} (flight:Bool) (par:PhysicalFeedbackParameters n₁ stage)
    (z:ℝ) : Prop := if flight then blockExponent stage-blockExponent stage/256≤z
    else z=blockExponent stage ∨ z=blockExponent stage+2*par.β

theorem sampledFeedbackBand.floor {n₁ stage:ℕ} {flight:Bool} {par:PhysicalFeedbackParameters n₁ stage}
    {z:ℝ} (hz:sampledFeedbackBand flight par z) : blockExponent stage-blockExponent stage/256≤z := by
  cases flight with
  | true => exact hz
  | false =>
    change z=blockExponent stage ∨ z=blockExponent stage+2*par.β at hz
    obtain h | h := hz <;> rw [h] <;> linarith only [blockExponent_pos stage,par.beta_pos]

theorem gaussian_flight_wavelength {h x β loss:ℝ} (positive:0<h) :
    Real.sqrt (h^(x-2*β-2*loss))=h^(x/2-β-loss) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul positive.le]
  congr 1
  ring

/-- The complete moment estimate on the enlarged material flight. Its entrance
uses one exponent for both angular bands and for all permitted Gaussian losses. -/
theorem native_flight_interpolation_window {n₁:ℕ} {X₁ i₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype i₁]
    {A:BufferedScalarAtlas i₁ n₁ X₁} {c:i₁→E n₁} {s:{r:ℝ // 0<r}} {small:(s:ℝ)≤1}
    {blocks:ℕ→TransferBlock} {g:Reference.Draft.Metric n₁ X₁} {F:X₁→E (criticalDim n₁)}
    {μ:ℝ} {stage:ℕ} {p:PhysicalIterationState (n:=n₁) (M:=X₁)}
    (standard:PhysicalIterationStandard A c s small blocks g F ((s:ℝ)*μ) stage p)
    (exp:(blocks stage).ε=blockExponent stage/2048) (par:PhysicalFeedbackParameters n₁ stage)
    (z:ℝ) (paid:blockExponent stage-blockExponent stage/256≤z) :
    let h:=p.amplitude
    let w:=p.width*h^(blocks stage).ε
    let a:=blockExponent stage/1024
    let u:=w*h^a
    let t:=Real.sqrt (h^z)
    let gain:=physicalFeedbackMargin stage-a-blockExponent stage/512
    0<w ∧ w≤1 ∧ 0<u ∧ u≤w ∧ 0<t ∧ t≤u ∧ 0<gain ∧ t/u≤h^gain ∧
      (∀ k:ℕ,(u/w)^(512+k)≤w) ∧ ∀ M₁:ℝ,0≤M₁ → ∀ η:ℝ,0<η →
        h≤fixedSourceThreshold M₁ gain η → M₁*(t/u)≤η := by
  intro h w a u t gain
  obtain ⟨hw,hwu,hu,huw,_,_,_,_,moments,_⟩ :=
    native_feedback_interpolation_window standard exp par (blockExponent stage) (Or.inl rfl)
  have hh:0<h:=p.positive
  have h1:h≤1:=p.small.le
  have hg:0<gain:=by
    dsimp only [gain,a,physicalFeedbackMargin]
    linarith only [blockExponent_pos stage]
  have wEq : w=h^(p.incomingExponent+(blocks stage).ε) := (Real.rpow_add hh _ _).symm
  have uEq : u=h^(p.incomingExponent+(blocks stage).ε+a) :=
    (congrArg (fun r:ℝ=>r*h^a) wEq).trans (Real.rpow_add hh _ _).symm
  have rt:t=h^(z/2) := by
    dsimp only [t]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have ht:0<t := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have gap:=standard.feedback_margin exp
  have ratio:t/u≤h^gain:=by
    rw [rt,uEq,←Real.rpow_sub hh]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    dsimp only [gain]
    linarith only [gap,paid]
  have tu:t≤u:=(div_le_one hu).mp (ratio.trans (Real.rpow_le_one hh.le h1 hg.le))
  refine ⟨hw,hwu,hu,huw,ht,tu,hg,ratio,moments,?_⟩
  intro M₁ hM η hη booked
  obtain ⟨_,_,pay⟩:=fixedSourceThreshold_spec hM hg hη
  exact (mul_le_mul_of_nonneg_left ratio hM).trans (by
    simpa only [one_mul,mul_one,pow_one,mul_comm M₁] using
      pay h 1 hh booked zero_lt_one le_rfl 1 le_rfl M₁ hM le_rfl)

/-- The value and the unweighted first-derivative fee on the same larger ball. -/
theorem feedback_flight_radius_cap (stage:ℕ) (b Q gap η:ℝ)
    (hb:0<b) (hQ:0≤Q) (hg:0<gap) (hη:0<η) :
    ∃ entry>0,∀ {h z:ℝ},0<h → h≤1 → h≤entry →
      blockExponent stage-blockExponent stage/256≤z →
      let d:=b*Real.sqrt (h^z)
      0<d ∧ d≤1 ∧ d≤gap ∧ Q*d≤η := by
  let a:ℝ:=(blockExponent stage-blockExponent stage/256)/2
  have ha:0<a:=by dsimp only [a]; linarith only [blockExponent_pos stage]
  let fee:=b*(1+Q)
  have pos:0≤fee:=mul_nonneg hb.le (by linarith)
  let eps:=min 1 (min gap η)
  have hep:0<eps:=lt_min zero_lt_one (lt_min hg hη)
  obtain ⟨p,_,pay⟩:=fixedSourceThreshold_spec pos ha hep
  refine ⟨fixedSourceThreshold fee a eps,p,?_⟩
  intro h z hh one threshold hz d
  have cash:h^a*fee≤eps := by
    simpa only [one_mul,mul_one,pow_one] using pay h 1 hh threshold zero_lt_one le_rfl 1 le_rfl fee pos le_rfl
  have root:Real.sqrt (h^z)=h^(z/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have small:Real.sqrt (h^z)≤h^a := by
    rw [root]
    exact Real.rpow_le_rpow_of_exponent_ge hh one (by dsimp only [a]; linarith only [hz])
  have hd:0<d := mul_pos hb (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _))
  have both:(1+Q)*d≤eps:=by
    calc _ = Real.sqrt (h^z)*fee := by dsimp only [d,fee]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right small pos).trans cash
  have radius:d≤eps := (le_mul_of_one_le_left hd.le (by linarith : 1≤1+Q)).trans both
  exact ⟨hd,radius.trans (min_le_left _ _),radius.trans ((min_le_right _ _).trans (min_le_left _ _)),
    (mul_le_mul_of_nonneg_right (by linarith : Q≤1+Q) hd.le).trans
      (both.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

/-- A positive-order receipt through N+1 supplies the Hessian row at N, as
well as the original first-derivative reference rows on the same map.
The initial amplitude is kept fixed. -/
theorem funded_feedback_reference_tables {n₁:ℕ} {X₁ i₁:Type*}
    [TopologicalSpace X₁] [ChartedSpace (E n₁) X₁] [IsManifold 𝓘(ℝ,E n₁) ∞ X₁] [Fintype i₁]
    (A:BufferedScalarAtlas i₁ n₁ X₁) (c:i₁→E n₁) (s:{r:ℝ // 0<r}) (F:X₁→E (criticalDim n₁))
    (smooth:ContMDiff 𝓘(ℝ,E n₁) 𝓘(ℝ,E (criticalDim n₁)) ∞ F) {N:ℕ} {h₀ ε₀:ℝ}
    (unit:h₀≤1) (exp:0≤ε₀)
    (rows:∀ i z,z∈A.observationSet c s i → ∀ j:ℕ,1≤j → j≤N+1 →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm:E n₁→X₁)) (c i) s) z‖≤1/2) :
    FeedbackReferenceTables A c s F h₀ ε₀ N := by
  intro h u hp bound hu hu1 i z hz j hj
  have w : 0≤u*h^ε₀:=mul_nonneg hu.le (Real.rpow_nonneg hp.le _)
  have w1 : u*h^ε₀≤1 := mul_le_one₀ hu1 (Real.rpow_nonneg hp.le ε₀)
    (Real.rpow_le_one hp.le (bound.trans unit) exp)
  have factor : (u*h^ε₀)^(j-1)≤1:=pow_le_one₀ w w1
  constructor
  · intro two
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet A c s F smooth i z hz (j+1) (by omega)]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans
      (rows i z hz j (by omega) (by omega))
  · change (u*h^ε₀)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ (nativePosition (F ∘ ((A.chart i).symm:E n₁→X₁)) (c i) s))) z‖≤_
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans
      (rows i z hz (j+1) (by omega) (by omega))

end NativeComparisonPrices

#print axioms normalized_native_shape_budget
#print axioms transported_frozen_columns
#print axioms normal_row_price_on_refined_ball
#print axioms native_next_spatial_jet
#print axioms native_derivative_row_on_subball
#print axioms normalized_native_shape_next_order
#print axioms normalized_native_curvature_on_squared_scale
#print axioms spatial_row_pair_at_prescribed_scale
#print axioms spatial_squared_width_fee
#print axioms native_feedback_interpolation_window
#print axioms native_intermediate_material_jets
#print axioms normalized_native_curvature_on_feedback_bands
#print axioms FundedPolarChartCover.native_interpolation_collars
#print axioms native_interpolation_buffer_fee
#print axioms FundedPolarChartCover.feedback_curvature_on_original_rooms
#print axioms feedback_frame_radius_cap
#print axioms native_quartic_moment_orders
#print axioms normalized_native_shape_budget_at_source_order
#print axioms normalized_native_shape_budget_of_low_or_width
#print axioms normal_derivative_on_feedback_ball
#print axioms sampledFeedbackBand.floor
#print axioms gaussian_flight_wavelength
#print axioms gaussian_flight_exponent
#print axioms native_flight_interpolation_window
#print axioms feedback_flight_radius_cap
#print axioms funded_feedback_reference_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
