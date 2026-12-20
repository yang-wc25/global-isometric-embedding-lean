import CriticalEmbedding.Coefficients.NativeIntegratedGramReadings
import CriticalEmbedding.Convergence.PhysicalChargedDouble
import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import CriticalEmbedding.NewBatch07.Sublevel.UniformRadialSublevel
import CriticalEmbedding.NewBatch07.Sublevel.AffineDensity
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Sum

/-!
# Reached Target Core Jets & Sheet Damping

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

private def materialEntryEncode {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) :
    StrongDual ℝ S →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  (bilinearEntries n).comp (normalMeanStressReader j)

def materialEntryDecode {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] StrongDual ℝ S :=
  (materialEntryEncode j).toLinearMap.leftInverse.toContinuousLinearMap

private theorem materialEntryDecode_left {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) (a : StrongDual ℝ S) :
    materialEntryDecode j (materialEntryEncode j a) = a := by
  let A := materialEntryEncode j
  have inj : Function.Injective A := by
    intro u v h
    have h' : normalMeanStressReader j u = normalMeanStressReader j v :=
      bilinearEntries_injective n h
    apply mean_stress_read_ext j
    intro x y
    exact congrArg (fun f : ChartForm Model => f x y) h'
  exact LinearMap.leftInverse_apply_of_inj
    (f:=A.toLinearMap) (LinearMap.ker_eq_bot.mpr inj) a

private theorem normal_entry_recovers_dual {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    (D:NormalMeanChart S h F e σ) (z:Model) (hz:z∈D.domain) (b:CriticalEmbedding.E h) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun j : Fin h => fun x : Model => D.frame x (EuclideanSpace.single j 1)
    materialEntryDecode D.stress (normalRowEntryMap σ Fc cols z b) =
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp (D.row z) := by
  intro Fc cols
  let H := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp (D.row z)
  have form : normalRowSynthesis σ Fc cols z b = normalMeanStressReader D.stress H := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact RealizedNormalMean.synthesis_pair D z hz b u v
  change materialEntryDecode D.stress (bilinearEntries n (normalRowSynthesis σ Fc cols z b)) = H
  rw [form]
  exact materialEntryDecode_left D.stress H

private theorem actual_normal_entry_lower {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    (D:NormalMeanChart S h F e σ) (z:Model) (hz:z∈D.domain) (K:ℝ)
    (right : Function.RightInverse (metricRowRightInverse (D.metric z) (D.row z)) (D.row z))
    (normRI : ‖metricRowRightInverse (D.metric z) (D.row z)‖≤K) (b:CriticalEmbedding.E h) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun j : Fin h => fun x : Model => D.frame x (EuclideanSpace.single j 1)
    (1+‖materialEntryDecode D.stress‖*K)⁻¹*‖b‖ ≤ ‖normalRowEntryMap σ Fc cols z b‖ := by
  intro Fc cols
  let E := normalRowEntryMap σ Fc cols z
  let L₀ := materialEntryDecode D.stress
  let I₀ := metricRowRightInverse (D.metric z) (D.row z)
  let b₀ := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b
  have pos : 0<1+‖L₀‖*K := by
    have hK := (norm_nonneg I₀).trans normRI
    positivity
  have rc : (L₀ (E b)).comp I₀ = b₀ := by
    rw [show L₀ (E b) = b₀.comp (D.row z) from normal_entry_recovers_dual D z hz b]
    apply ContinuousLinearMap.ext
    intro u
    change b₀ (D.row z (I₀ u))=b₀ u
    rw [right u]
  have h : ‖b‖ ≤ (‖L₀‖*K)*‖E b‖ := calc
    ‖b‖ = ‖(L₀ (E b)).comp I₀‖ := by
      rw [rc]
      exact ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).norm_map b).symm
    _ ≤ ‖L₀ (E b)‖*‖I₀‖ := (L₀ (E b)).opNorm_comp_le I₀
    _ ≤ (‖L₀‖*‖E b‖)*K :=
      mul_le_mul (L₀.le_opNorm _) normRI (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring
  rw [←div_eq_inv_mul,div_le_iff₀ pos]
  exact h.trans (by nlinarith only [norm_nonneg (E b)])

def physicalNormalColumnRead {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {h:ℕ} (tensor:S≃ₗ[ℝ] SymmetricSquare Model) (i:Fin h) :
    (S→L[ℝ] CriticalEmbedding.E h) →L[ℝ] ChartForm Model :=
  (normalMeanStressReader tensor).comp ((ContinuousLinearMap.compL ℝ S (CriticalEmbedding.E h) ℝ)
    (PiLp.proj 2 (fun _ : Fin h => ℝ) i))

theorem actual_normal_nb09_fields {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    (D:NormalMeanChart S h F e σ) (J ν:ℕ) (v:{s:ℝ // 0<s}) (rFee frameFee K:ℝ) (hK:0≤K)
    (raw:WeightedJetBound (J+1) v D.domain D.row rFee)
    (frame:WeightedJetBound (J+1) v D.domain D.frame frameFee)
    (inverse:∀ z∈D.domain,FullMetricRowJetPrice (D.metric z) ν K (D.row z)) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun i : Fin h => fun z:Model => D.frame z (EuclideanSpace.single i 1)
    let price := fun i : Fin h => ‖physicalNormalColumnRead D.stress i‖*rFee
    let upper := ‖bilinearEntries n‖*∑ i,price i
    let lower := (1+‖materialEntryDecode D.stress‖*K)⁻¹
    0<lower ∧ (∀ i,ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc (cols i)) D.domain) ∧
    (∀ z∈D.domain,normalRowEntryMap σ Fc cols z ∈ FirstJetClass.firstJets upper lower) ∧
    (∀ i,WeightedJetBound (J+1) v D.domain (normalizedNormalShapeRow σ Fc (cols i)) (price i)) ∧
    JetBudget (J+1) v D.domain D.domain D.frame frameFee := by
  intro Fc cols price upper lower
  have rawJet : ForcingJet (J+1) v D.domain D.domain D.row rFee :=
    ⟨D.rowSmooth,D.rowSmooth.of_le (by simp),raw⟩
  have geom (i:Fin h) : ForcingJet (J+1) v D.domain D.domain
      (normalizedNormalShapeRow σ Fc (cols i)) (price i) := by
    apply ForcingJet.congr D.openDomain Subset.rfl
      (ForcingJet.linear D.openDomain Subset.rfl (physicalNormalColumnRead D.stress i) rawJet)
    intro z hz
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro t
    let ident := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    have val := normalizedNormalShapeRow_frame_apply σ Fc D.frame ident i z u t
    change normalizedNormalShapeRow σ Fc (cols i) z u t =
      (((ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)).adjoint)
        ((D.frame z).adjoint (nativeSecondFormArray Fc z u t))) i / σ at val
    change normalizedNormalShapeRow σ Fc (cols i) z u t =
      (D.row z (D.stress.symm (symmetricSquareProduct Model u t))) i
    symm
    rw [D.shape z hz u t,val]
    simp only [ContinuousLinearMap.adjoint_id]
    change σ⁻¹*(((D.frame z).adjoint (nativeSecondFormArray Fc z u t)) i) = _
    rw [div_eq_mul_inv,mul_comm]
  have all := normalRowEntryMap_weightedJetBound σ Fc cols D.openDomain (J+1) v price
    (fun i => (geom i).budget.1) (fun i => (geom i).budget.2)
  refine ⟨by dsimp only [lower]; positivity,fun i => (geom i).smooth,?_,
    fun i => (geom i).budget.2,D.frameSmooth.of_le (by simp),frame⟩
  intro z hz
  refine ⟨?_,fun b => actual_normal_entry_lower D z hz K
    (inverse z hz).2.1 (inverse z hz).2.2.1 b⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using all.2 0 (Nat.zero_le _) z hz


theorem measured_riesz_section_price {S₁ : Type*} {h : ℕ}
    [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (B₀ : S₁ →L[ℝ] CriticalEmbedding.E h) (R₁ : CriticalEmbedding.E h →L[ℝ] S₁) (right : Function.RightInverse R₁ B₀)
    {K : ℝ} (budget : ‖R₁‖ ≤ K) :
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S₁).toContinuousLinearEquiv B₀‖ ≤ 1+K := by
  have nonnegative : 0 ≤ K := (norm_nonneg _).trans budget
  have pos : 0 < 1+K := by linarith only [nonnegative]
  have gain (u : CriticalEmbedding.E h) : (1+K)⁻¹*‖u‖ ≤ ‖B₀.adjoint u‖ := by
    by_cases zero : u=0
    · simp only [zero,norm_zero,map_zero,mul_zero,le_refl]
    have npos := norm_pos_iff.mpr zero
    have self : ‖u‖^2 = inner ℝ (B₀.adjoint u) (R₁ u) := by
      rw [B₀.adjoint_inner_left, right, real_inner_self_eq_norm_sq]
    have lower : ‖u‖*‖u‖ ≤ (‖B₀.adjoint u‖*K)*‖u‖ := calc
      _ = inner ℝ (B₀.adjoint u) (R₁ u) := by simpa only [pow_two] using self
      _ ≤ ‖B₀.adjoint u‖*‖R₁ u‖ := real_inner_le_norm _ _
      _ ≤ ‖B₀.adjoint u‖*(K*‖u‖) := mul_le_mul_of_nonneg_left
        ((R₁.le_opNorm u).trans (mul_le_mul_of_nonneg_right budget (norm_nonneg _))) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
    rw [←div_eq_inv_mul,div_le_iff₀ pos]
    exact ((mul_le_mul_iff_of_pos_right npos).mp lower).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have bound := CriticalEmbedding.Correction.IntegerCarriers.mixed_carrier_riesz_row_inverse_norm_le B₀ right.surjective (inv_pos.mpr pos) gain
  simpa only [inv_inv] using bound

theorem measured_column_jet_on {S₁ : Type} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
    [FiniteDimensional ℝ S₁] {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
    (chart₀ : NormalMeanChart S₁ h F e σ) {O Z : Set Model} (opened : IsOpen O)
    (domain : O ⊆ chart₀.domain) (body : Z ⊆ O) (v : {s : ℝ // 0<s}) (N : ℕ) {fee : ℝ}
    (rows : WeightedJetBound N v Z chart₀.row fee) (l : Fin h) :
    let Fc := F ∘ (e.symm : Model→M)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    ForcingJet N v O Z (normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l))
      (‖physicalNormalColumnRead chart₀.stress l‖*fee) := by
  intro Fc identity
  have smooth := chart₀.rowSmooth.mono domain
  have jets : ForcingJet N v O Z chart₀.row fee := ⟨smooth,smooth.of_le (by simp),rows⟩
  apply ForcingJet.congr opened body (ForcingJet.linear opened body (physicalNormalColumnRead chart₀.stress l) jets)
  intro z hz
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  have reading := normalizedNormalShapeRow_frame_apply σ Fc chart₀.frame identity l z a b
  change normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l) z a b =
    (chart₀.row z (chart₀.stress.symm (symmetricSquareProduct Model a b))) l
  rw [reading,chart₀.shape z (domain hz),show (identity z).adjoint =
    ContinuousLinearMap.id ℝ (CriticalEmbedding.E h) by simp only [identity,ContinuousLinearMap.adjoint_id]]
  change (((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l) / σ =
    σ⁻¹*(((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l)
  rw [div_eq_mul_inv,mul_comm]


/-- The lower bound on the samples gives an open immersion domain containing
all of them. Only the derivative of the actual map is continued off the
closed sample set. -/
theorem measured_grid_immersion_open
    (Fc : Model→Target) (V Z : Set Model) (opened : IsOpen V) (inside : Z⊆V)
    (smooth : ContDiffOn ℝ ∞ Fc V) (α₀ : ℝ) (positive : 0<α₀)
    (gram : ∀z∈Z,∀a:Model,α₀^2*‖a‖^2 ≤ ‖fderiv ℝ Fc z a‖^2) :
    ∃ O : Set Model, IsOpen O ∧ Z⊆O ∧ O⊆V ∧ ∀y∈O,Injective (fderiv ℝ Fc y) := by
  let dF := fderiv ℝ Fc
  let W := ⋃z:Z,Metric.ball (dF z.val) (α₀/2)
  let O := V ∩ dF ⁻¹' W
  have dw : IsOpen W := isOpen_iUnion fun _ => Metric.isOpen_ball
  have continuous : ContinuousOn dF V :=
    (smooth.fderiv_of_isOpen opened (m:=∞) (by simp)).continuousOn
  refine ⟨O,continuous.isOpen_inter_preimage opened dw,?_,inter_subset_left,?_⟩
  · intro z hz
    exact ⟨inside hz,mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (half_pos positive)⟩⟩
  intro y hy u v equal
  obtain ⟨z,hz⟩ := mem_iUnion.mp hy.2
  have small : ‖dF z.val-dF y‖ < α₀/2 := by
    rw [←dist_eq_norm,dist_comm]
    exact Metric.mem_ball.mp hz
  by_contra ne
  have npos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have atY : dF y (u-v)=0 := by rw [map_sub,equal,sub_self]
  have estimate := (dF z.val-dF y).le_opNorm (u-v)
  rw [ContinuousLinearMap.sub_apply,atY,sub_zero] at estimate
  have floor : α₀*‖u-v‖ ≤ ‖dF z.val (u-v)‖ := by
    apply (sq_le_sq₀ (mul_nonneg positive.le (norm_nonneg _)) (norm_nonneg _)).mp
    simpa only [mul_pow] using gram z.val z.property (u-v)
  have lt := mul_lt_mul_of_pos_right (small.trans (half_lt_self positive)) npos
  exact (not_lt_of_ge (floor.trans estimate)) lt

/-- Use the actual reached comparison on an occupied grid cell. The original
correction order supplies its Gram and position bounds, and the same measured
normal chart supplies its rows and frame on the full closed ball. The open
solving set is selected here and contains the entire ball. -/
theorem reached_measured_grid_geometry
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {h : ℕ} (atlas₀ : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas₀)
    (centers : L→Model) (terminal : {t : ℝ // 0<t}) (small : (terminal:ℝ)≤1)
    (blocks₀ : ℕ→TransferBlock) (stage N : ℕ) (g₁ : Reference.Draft.Metric n M)
    (F : M→Target) (regular : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (μ L₀ α₀ low : ℝ)
    (hμ : 0<μ) (one : μ≤1) (hα : 0<α₀) (fine : ℝ) (hn : 0≤fine)
    (hf : 2*fine≤blockExponent stage/4096)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (source : PhysicalCorrectionOrderAt atlas₀ centers terminal blocks₀ g₁ F μ L₀ α₀ low stage N state)
    (phase : L→(ℕ⊕ℕ)→Model→ℝ) (wavelength : L→(ℕ⊕ℕ)→ℝ) (origins : L→Model)
    (b : {t : ℝ // 0<t}) (o:L) (idx:Fin n→ℤ)
    (occupied : (physicalGridSourceBody atlas₀ centers terminal origins b o idx).Nonempty)
    (observed : 2*materialGridRadius n b≤atlas₀.radius)
    (v : {t : ℝ // 0<t}) (ell Δ rowLow rowHigh frameFee K : ℝ)
    (ellNN : 0≤ell) (within : ell≤v) (gain : ell/(v:ℝ)≤Δ)
    (smoothing : ell≤state.width*state.amplitude^(blocks₀ stage).ε) :
    let site₀ := physicalMixedSite atlas₀ windows centers terminal small (blocks₀ stage) g₁ F regular μ hμ one
      stage fine hn hf state phase wavelength
    let ob := site₀.chart o
    let Fc := site₀.G ∘ (ob.symm : Model→M)
    let Z := Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    ∀ chart₀ : NormalMeanChart S₁ h site₀.G ob site₀.slope, Z⊆chart₀.domain →
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ Z chart₀.row rowLow →
    WeightedJetBound N v Z chart₀.row rowHigh → WeightedJetBound N v Z chart₀.frame frameFee →
    (∀z∈Z,FullMetricRowJetPrice (chart₀.metric z) 0 K (chart₀.row z)) →
    let cost := ∑l:Fin h,‖physicalNormalColumnRead chart₀.stress l‖
    ∃ O : Set Model, IsOpen O ∧ Z⊆O ∧ O⊆ob.target ∧
      (∀z∈O,chart₀.row z=physicalMaterialShapeRow chart₀.stress site₀.slope Fc chart₀.frame identity z) ∧
      (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow site₀.slope Fc (physicalShapeColumns chart₀.frame identity l)) z‖)≤cost*rowLow) ∧
      PhysicalSourceRowGeometry chart₀.stress site₀.slope Fc chart₀.frame identity O Z ell Δ N
        (α₀^2) (max L₀ 1) (cost*rowHigh) (1+K) frameFee 1 := by
  intro site₀ ob Fc Z identity chart₀ withinChart lows highs frames inverses cost
  have seen : Z⊆site₀.obs o := physicalGrid_closedBall_observed site₀ origins b o idx occupied observed
  have maps := source.carrier_map_prices small hα o Z Z Subset.rfl seen ell ellNN smoothing
  change ContDiffOn ℝ ∞ Fc Z ∧ (∀z∈Z,Injective (fderiv ℝ Fc z)) ∧
    (∀z∈Z,∀a:Model,α₀^2*‖a‖^2≤‖fderiv ℝ Fc z a‖^2) ∧
    (∀k≤N,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖≤max L₀ 1) at maps
  have rg : ContMDiff IM 𝓘(ℝ,Target) ∞ site₀.G :=
    (show ContDiff ℝ ∞ (fun z:Target=>(site₀.scale:ℝ)⁻¹ • z) from
      contDiff_id.const_smul _).contMDiff.comp site₀.smooth
  have smooth : ContDiffOn ℝ ∞ Fc chart₀.domain :=
    ((rg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (original_mixed_chart_maximal (site:=site₀) o))).contDiffOn).mono chart₀.inside
  obtain ⟨O,opened,body,domain,imm⟩ := measured_grid_immersion_open Fc chart₀.domain Z
    chart₀.openDomain withinChart smooth α₀ hα maps.2.2.1
  exact ⟨O,opened,body,domain.trans chart₀.inside,measured_material_grid_geometry chart₀ O Z opened
    domain body N v ell Δ (α₀^2) (max L₀ 1) rowLow rowHigh frameFee K ellNN within gain lows highs
    frames inverses (smooth.mono domain) imm maps.2.2.1 maps.2.2.2⟩



variable (H₁:ReachedGaussianTarget R E₀)

/-- The polynomial being compared to the genuinely placed positions
is exactly the intrinsic contribution already used to choose the
next global target. The equality holds for every truncation order,
including the orders smaller than three and four. -/
theorem ReachedGaussianTarget.truncated_contribution (order history grade:ℕ) (C d:ℝ)
    (i:↥E₀.labels) (z:(E₀.equation R i).domain) (p₀ p₁:Fin n) :
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let u:=nativeSlotBasis n p₀
    let v:=nativeSlotBasis n p₁
    ∑a,truncatedMaskedSlot (E₀.gaussian R order i) a (H₁.coefficient R E₀ order history C i a)
      α u v grade d z.val=
      ∑j∈Finset.range (grade+1),d^j*chartTensorField (site.chart (owner i.val))
        (H₁.contribution R E₀ order history j C i).val z.val u v := by
  classical
  intro α u v
  let G:=E₀.gaussian R order i
  let E':=H₁.coefficient R E₀ order history C i
  have room (a) : closure (E₀.equation R i).domain ⊆interior (E' a).compactCenters :=
    H₁.thick R E₀ order history C i a
  simp_rw [truncatedMaskedSlot_coefficients]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum]
  apply congrArg (d^j*·)
  rw [H₁.contribution_slot R E₀ order history j C i z p₀ p₁]
  exact material_table_masked_coefficient G (E₀.energy R order i) E' α p₀ p₁ room j z

theorem material_fee_le_sum {I₁:Type*} [Fintype I₁] (f:I₁→ℝ) (nf:∀i,0≤f i) (i:I₁):
    f i≤∑j,f j := Finset.single_le_sum (fun j _=>nf j) (Finset.mem_univ i)


/-- Read one selected coefficient in its actual Haar template. Both
the divided and original tables use the same covector, enumeration and
two mask values. -/
theorem ReachedGaussianTarget.densityRead_template (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (a:Fin m₀) :
    EqOn (H₁.densityRead R E₀ order j C i (slots a))
      (fun z=>materialSheetReader a ((R i.val).packet.templateRaw slots z)
        (if j=0 then C else 0,H₁.chartRead i z)) (E₀.equation R i).domain := by
  intro z hz
  let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
  let Nd:=(R i.val).dividedEquation part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let Ad:=(R i.val).dividedCover part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let G:=(R i.val).dividedGaussian part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order
  let readings:=(R i.val).divided_template_readings part (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order
  let p:MaterialSelectorHost (StrongDual ℝ S) n m₀:=(R i.val).packet.templateRaw slots z
  let x:Nd.domain:=⟨z,hz⟩
  let b:=(G.labels x (slots a)).1
  let Q:=(Ad x).menu b
  let H:=H₁.chartRead i z
  let u:=fun k:Fin m₀=>readings.coordinate x
    (Nd.projectMean z hz (Q.column (readings.enumeration x a k)))
  have rows:u=sheetVector a p:=by
    funext k
    exact ((readings.read x a ((p a).1 k)).trans
      (congrArg (fun T:StrongDual ℝ S=>readings.coordinate x (Nd.projectMean z hz T))
        (readings.column x a k))).symm
  let base:=if j=0 then C*(p a).2.2.2^2 else 0
  let mask:=(p a).2.2.1
  have ht:=Q.intensity_eq_in_coordinates ((Ad x).signed b) (readings.enumeration x a)
    (readings.coordinate x) base mask H a
  change Q.intensity base mask H (readings.enumeration x a a)=
      base*Real.exp (inner ℝ (u a) (matrixExponentialMomentInverse u 0))+
      mask^2*inner ℝ (u a) ((matrixExponentialHessian u 0).inverse
        (readings.coordinate x (Nd.projectMean z hz H))) at ht
  rw [rows,←readings.read x a H,readings.label x a] at ht
  rw [(H₁.densityRead_spec R E₀ order j C i (slots a)).2 ⟨z,hz⟩]
  change (Ad x).selected j C ((E₀.equation R i).readGlobalMeanTensor H₁.tensorField z)
    b (G.labels x (slots a)).2=_
  rw [←H₁.same i hz]
  change Q.intensity (if j=0 then C*((Ad x).guard b)^2 else 0) ((Ad x).mask b) H
      (G.labels x (slots a)).2=materialSheetReader a p (if j=0 then C else 0,H)
  rw [←readings.guard x a,←readings.mask x a,ht]
  change base*_+mask^2*_ =
    ((p a).2.2.2^2*Real.exp (inner ℝ (sheetVector a p a)
      (matrixExponentialMomentInverse (sheetVector a p) 0)))*(if j=0 then C else 0)+mask^2*_
  by_cases lead:j=0 <;> simp only [base,lead,if_true,if_false] <;> ring

/-- Every value of the original signed table can be read in arbitrary
point-dependent kernel coordinates. This is an equality on the whole
chosen room, so it also identifies the germs and their spatial jets. -/
theorem ReachedGaussianTarget.densityRead_in_moving_coordinates (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (a:Fin m₀) (changeBasis:Model→Model≃L[ℝ]Model) :
    EqOn (H₁.densityRead R E₀ order j C i (slots a))
      (fun z=>materialSheetReader a (materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z))
        (if j=0 then C else 0,H₁.chartRead i z)) (E₀.equation R i).domain := by
  intro z hz
  let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
  let Nd:=(R i.val).dividedEquation part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let Ad:=(R i.val).dividedCover part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let G:=(R i.val).dividedGaussian part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order
  let readings:=(R i.val).divided_template_readings part (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order
  let p₀:MaterialSelectorHost (StrongDual ℝ S) n m₀:=(R i.val).packet.templateRaw slots z
  let A₀:=changeBasis z
  let p:=materialReaderCoordinates A₀ p₀
  let x:Nd.domain:=⟨z,hz⟩
  let b:=(G.labels x (slots a)).1
  let Q:=(Ad x).menu b
  let H:=H₁.chartRead i z
  let coord:=(readings.coordinate x).trans A₀
  let u:=fun k:Fin m₀=>coord (Nd.projectMean z hz (Q.column (readings.enumeration x a k)))
  have rows:u=sheetVector a p:=by
    funext k
    apply congrArg A₀
    exact ((readings.read x a ((p₀ a).1 k)).trans
      (congrArg (fun T:StrongDual ℝ S=>readings.coordinate x (Nd.projectMean z hz T))
        (readings.column x a k))).symm
  let base:=if j=0 then C*(p a).2.2.2^2 else 0
  let mask:=(p a).2.2.1
  have ht:=Q.intensity_eq_in_coordinates ((Ad x).signed b) (readings.enumeration x a)
    coord base mask H a
  change Q.intensity base mask H (readings.enumeration x a a)=
      base*Real.exp (inner ℝ (u a) (matrixExponentialMomentInverse u 0))+
      mask^2*inner ℝ (u a) ((matrixExponentialHessian u 0).inverse
        (coord (Nd.projectMean z hz H))) at ht
  have pairing:coord (Nd.projectMean z hz H)=(p a).2.1 H:=by
    change A₀ (readings.coordinate x (Nd.projectMean z hz H))=A₀ ((p₀ a).2.1 H)
    exact congrArg A₀ (readings.read x a H).symm
  rw [rows,pairing,readings.label x a] at ht
  rw [(H₁.densityRead_spec R E₀ order j C i (slots a)).2 ⟨z,hz⟩]
  change (Ad x).selected j C ((E₀.equation R i).readGlobalMeanTensor H₁.tensorField z)
    b (G.labels x (slots a)).2=_
  rw [←H₁.same i hz]
  change Q.intensity (if j=0 then C*((Ad x).guard b)^2 else 0) ((Ad x).mask b) H
      (G.labels x (slots a)).2=materialSheetReader a p (if j=0 then C else 0,H)
  rw [←readings.guard x a,←readings.mask x a,ht]
  change base*_+mask^2*_ =
    ((p a).2.2.2^2*Real.exp (inner ℝ (sheetVector a p a)
      (matrixExponentialMomentInverse (sheetVector a p) 0)))*(if j=0 then C else 0)+mask^2*_
  by_cases lead:j=0 <;> simp only [base,lead,if_true,if_false] <;> ring

/-- Price the extended selected density on the original open equation
domain. The bound is uniform over all subsets of the early label bank.
Only a first power of the new target's own jet budget is charged. -/
theorem ReachedGaussianTarget.densityRead_paid (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (Z:Set Model)
    (inside:Z⊆(E₀.equation R i).domain) (slow targetFee:ℝ) (one:1≤slow)
    (value:∀z∈(E₀.equation R i).domain,‖(R i.val).packet.templateRaw slots z‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw slots z a
      ∃k,γ≤ inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v Z ((R i.val).packet.templateRaw slots) slow)
    (targetPrice:WeightedJetBound J v Z (H₁.chartRead i) targetFee) :
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v Z (H₁.densityRead R E₀ order j C i a)
      (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)*
       max ‖if j=0 then C else 0‖ targetFee) := by
  intro label
  let a:=slots.symm label
  let raw:=(R i.val).packet.templateRaw slots
  let base:=if j=0 then C else 0
  let U:=(E₀.equation R i).domain
  have hU:IsOpen U:=(E₀.equation R i).openDomain
  have source:U⊆(R i.val).packet.window:=(R i.val).subset
  have fee:=material_sheet_weight_jets a M₀ γ positive J hU inside raw
    (((R i.val).packet.templateRaw_smooth slots).mono source)
    (fun z hz=>⟨value z hz,margin z hz a⟩) v slow targetFee base one rawPrice
    (H₁.chartRead i) (H₁.smooth i).contDiffOn targetPrice
  have uniform:=materialSheetJetFee_le (StrongDual ℝ S) n maxCount m₀ hm M₀ γ positive J
  have slowNN:0≤slow:=zero_le_one.trans one
  have last:0≤max ‖base‖ targetFee:=(norm_nonneg _).trans (le_max_left _ _)
  have enlarge:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uniform (Nat.cast_nonneg _))
      (pow_nonneg slowNN J)) (by positivity : 0≤(2:ℝ)^J)) last
  refine ⟨fee.1.trans enlarge,?_⟩
  intro k hk z hz
  have eqn:=H₁.densityRead_template R E₀ order j C i slots a
  have germ:(H₁.densityRead R E₀ order j C i label)=ᶠ[𝓝 z]
      (fun y=>materialSheetReader a (raw y) (base,H₁.chartRead i y)):=by
    filter_upwards [hU.mem_nhds (inside hz)] with y hy
    simpa only [a,slots.apply_symm_apply] using eqn hy
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (fee.2 k hk z hz).trans enlarge

/-- Prices in a common reparametrization of the true room read the
actual table with its original density. Bounds on that reparametrized
field can therefore be supplied directly at the observation scale. -/
theorem ReachedGaussianTarget.densityRead_paid_in_moving_coordinates (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (Z:Set Model)
    (inside:Z⊆(E₀.equation R i).domain) (slow targetFee:ℝ) (one:1≤slow)
    (changeBasis:Model→Model≃L[ℝ]Model)
    (regular:ContDiffOn ℝ ∞ (fun z=>materialReaderCoordinates (changeBasis z)
      ((R i.val).packet.templateRaw slots z)) (E₀.equation R i).domain)
    (value:∀z∈(E₀.equation R i).domain,
      ‖materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z)‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z) a
      ∃k,γ≤ inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v Z (fun z=>materialReaderCoordinates (changeBasis z)
      ((R i.val).packet.templateRaw slots z)) slow)
    (targetPrice:WeightedJetBound J v Z (H₁.chartRead i) targetFee) :
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v Z (H₁.densityRead R E₀ order j C i a)
      (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)*
       max ‖if j=0 then C else 0‖ targetFee) := by
  intro label
  let a:=slots.symm label
  let raw:=fun z=>materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z)
  let base:=if j=0 then C else 0
  let U:=(E₀.equation R i).domain
  have hU:IsOpen U:=(E₀.equation R i).openDomain
  have source:U⊆(R i.val).packet.window:=(R i.val).subset
  have fee:=material_sheet_weight_jets a M₀ γ positive J hU inside raw
    regular
    (fun z hz=>⟨value z hz,margin z hz a⟩) v slow targetFee base one rawPrice
    (H₁.chartRead i) (H₁.smooth i).contDiffOn targetPrice
  have uniform:=materialSheetJetFee_le (StrongDual ℝ S) n maxCount m₀ hm M₀ γ positive J
  have slowNN:0≤slow:=zero_le_one.trans one
  have last:0≤max ‖base‖ targetFee:=(norm_nonneg _).trans (le_max_left _ _)
  have enlarge:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uniform (Nat.cast_nonneg _))
      (pow_nonneg slowNN J)) (by positivity : 0≤(2:ℝ)^J)) last
  refine ⟨fee.1.trans enlarge,?_⟩
  intro k hk z hz
  have eqn:=H₁.densityRead_in_moving_coordinates R E₀ order j C i slots a changeBasis
  have germ:(H₁.densityRead R E₀ order j C i label)=ᶠ[𝓝 z]
      (fun y=>materialSheetReader a (raw y) (base,H₁.chartRead i y)):=by
    filter_upwards [hU.mem_nhds (inside hz)] with y hy
    simpa only [a,slots.apply_symm_apply] using eqn hy
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (fee.2 k hk z hz).trans enlarge

/-- The covector read by the new global stage, expressed entirely in
terms of the earlier material tensors in their actual charts. -/
def ReachedGaussianPartition.previousMaterialRows (order:ℕ) (C:ℝ) (j:ℕ) (i:↥E₀.labels) (z:Model) :
    StrongDual ℝ S :=
  let stage:=E₀.sharedTargets R order C
  -∑b:Fin (j+1),∑l:↥E₀.labels,
    integerFeedbackStressRead (E₀.equation R i).stress
      (chartTensorField (site.chart (owner i.val))
        ((stage ((j+1)-(b.val+1))).contribution R E₀ order ((j+1)-(b.val+1)) (b.val+1) C l).val z)

theorem ReachedGaussianPartition.succ_read_previous (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {z:Model} (hz:z∈(E₀.equation R i).domain) :
    (E₀.sharedTargets R order C (j+1)).chartRead i z=E₀.previousMaterialRows R order C j i z := by
  classical
  rw [(E₀.sharedTargets R order C (j+1)).same i hz,
    (E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,E₀.sharedTargets_succ R order j C]
  simp only [Function.comp_apply,ReachedGaussianPartition.previousMaterialRows,materialTensorSum_chart,
    ReachedGaussianTarget.totalCoefficient,one_smul,neg_one_smul,map_neg,map_sum]

/-- The matrix response is the very one used by the elected label at
every positive stage. Its offset occurs only in the zeroth intensity. -/
def ReachedGaussianPartition.actualResponse (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (z:Model) : StrongDual ℝ S →L[ℝ] ℝ :=
  ((R i.val).selectedGeometry (materialChartPart (site.chart (owner i.val)) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedResponse z

theorem ReachedGaussianPartition.succ_intensity_previous (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    (E₀.sharedTargets R order C (j+1)).intensities R E₀ (j+1) C i z ((G.labels z a).1) ((G.labels z a).2)=
      E₀.actualResponse R order i a z.val (E₀.previousMaterialRows R order C j i z.val) := by
  intro G
  let H₁:=E₀.sharedTargets R order C (j+1)
  rw [←((H₁.densityRead_spec R E₀ order (j+1) C i a).2 z)]
  simp only [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
    Nat.succ_ne_zero,ite_false,zero_mul,zero_add,ReachedGaussianPartition.actualResponse,H₁,
    E₀.succ_read_previous R order j C i z.property]

/-- The automatic prices supplied by the reached finite source bound
the actual positive-stage tensor sums on all its compact collars. They
are quantified after this partition and its material fields. -/
theorem ReachedGaussianPartition.attained_previous_prices (order p J:ℕ) (C:ℝ) :
    ∃b:Fin p→ℝ,(∀j,0≤b j) ∧ ∀(i:↥E₀.labels) (j:Fin p) (k:ℕ),k≤J→
      ∀z∈closedBall (R i.val).center (E₀.width i.val),
      ‖iteratedFDeriv ℝ k (E₀.previousMaterialRows R order C j.val i) z‖≤b j := by
  classical
  let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
  let H₁:=E₀.sharedTargets R order C
  choose b pos paid using fun (j:Fin p)=>
    exists_compact_coefficient_jet_price K (fun i=>isCompact_closedBall _ _)
      ((H₁ (j.val+1)).chartRead) (fun i z _=>((H₁ (j.val+1)).smooth i).contDiffAt) 0 J
  refine ⟨b,pos,?_⟩
  intro i j k hk z hz
  have inside:(E₀.equation R i).domain∈𝓝 z:=
    (show IsOpen (E₀.equation R i).domain from isOpen_ball).mem_nhds (((E₀.buffer i.val).2 hz).1)
  have same:(H₁ (j.val+1)).chartRead i=ᶠ[𝓝 z] E₀.previousMaterialRows R order C j.val i:=
    eventuallyEq_of_mem inside fun w hw=>E₀.succ_read_previous R order j.val C i hw
  rw [←(same.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa only [Nat.add_zero] using paid j i k hk z hz

/-- A single bound for all actual linear label responses on the
already chosen closed rooms, independently of the history degree. -/
theorem ReachedGaussianPartition.attained_response_price (order:ℕ) :
    ∃L₀>0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:Model),
    z∈closedBall (R i.val).center (E₀.width i.val)→‖E₀.actualResponse R order i a z‖≤L₀ := by
  classical
  have reg (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
      Continuous (E₀.actualResponse R order i a):=
    ((R i.val).selectedGeometry (materialChartPart (site.chart (owner i.val)) (E₀.part i)) (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedResponse_smooth.continuous
  choose b high using fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>
    (isCompact_closedBall (R i.val).center (E₀.width i.val)).exists_bound_of_continuousOn (reg i a).continuousOn
  let c:=fun i:↥E₀.labels=>∑a:Fin (R i.val).packet.count,|b i a|
  have nc (i):0≤c i:=Finset.sum_nonneg fun a _=>abs_nonneg _
  have total:0≤∑i,c i:=Finset.sum_nonneg fun i _=>nc i
  refine ⟨1+∑i,c i,by linarith,?_⟩
  intro i a z hz
  exact (high i a z hz).trans ((le_abs_self _).trans
    ((material_fee_le_sum _ (fun j=>abs_nonneg (b i j)) a).trans
      ((material_fee_le_sum c nc i).trans (by linarith))))

/-- A fixed zeroth scalar gives one actual lower bound simultaneously
over all retained labels and compact physical center collars. -/
theorem ReachedGaussianPartition.attained_initial_floor (order:ℕ) (C:ℝ) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(N i).domain),z.val∈K i→0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃m>0,∀i a (z:(N i).domain),z.val∈K i→ m≤(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro N G stages K leading
  let v (i:↥E₀.labels) (a:Fin (R i.val).packet.count):=(stages 0).densityRead R E₀ order 0 C i a
  have each (i:↥E₀.labels) (a:Fin (R i.val).packet.count):
      ∃m:ℝ,0<m ∧ ∀w∈K i,m≤v i a w:=by
    have ne:(K i).Nonempty:=⟨(R i.val).center,Metric.mem_closedBall_self (E₀.buffer i.val).1.le⟩
    have spec:=(stages 0).densityRead_spec R E₀ order 0 C i a
    obtain ⟨w,hw,low⟩:=(isCompact_closedBall (R i.val).center (E₀.width i.val)).exists_isMinOn ne
      spec.1.continuous.continuousOn
    let z:(N i).domain:=⟨w,((E₀.buffer i.val).2 hw).1⟩
    exact ⟨v i a w,(leading i a z hw).trans_eq (spec.2 z).symm,fun y hy=>low hy⟩
  choose u pos lower using each
  have all:∀ᶠ d:ℝ in 𝓝[>] 0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),d<u i a:=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (pos i a)).filter_mono nhdsWithin_le_nhds
  have pos₀ : ∀ᶠ d:ℝ in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨m,hm,small⟩:=(pos₀.and all).exists
  refine ⟨m,hm,?_⟩
  intro i a z hz
  exact ((small i a).le.trans (lower i a z.val hz)).trans_eq
    (((stages 0).densityRead_spec R E₀ order 0 C i a).2 z)

theorem ReachedGaussianPartition.intensity_polynomial_response (order p:ℕ) (C d:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let k₀:=(G.labels z a).1
    let k₁:=(G.labels z a).2
    ∑k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z k₀ k₁=
      (stages 0).intensities R E₀ 0 C i z k₀ k₁+
      E₀.actualResponse R order i a z.val
        (∑j:Fin p,d^(j.val+1) • E₀.previousMaterialRows R order C j.val i z.val) := by
  intro G stages k₀ k₁
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,map_sum,map_smul,smul_eq_mul]
  apply congrArg (_+·)
  exact Finset.sum_congr rfl fun j _=>congrArg (d^(j.val+1)*·)
    (E₀.succ_intensity_previous R order j.val C i a z)

private theorem physical_material_finite_tail
    {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (K : Set Z) (U : Fin p → Z → E) (B loss : Fin p → ℝ)
    {h e s d : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (hd : 0 ≤ d) (hwidth : d ≤ Real.sqrt (h ^ e))
    (hB : ∀ j, 0 ≤ B j)
    (gap : ∀ j : Fin p, loss j + s ≤ ((j.val + 1 : ℕ) : ℝ) * e / 2)
    (cost : ∀ z ∈ K, ∀ j, ‖U j z‖ ≤ B j * h ^ (-loss j)) :
    ∀ z ∈ K, ‖∑ j : Fin p, d ^ (j.val + 1) • U j z‖ ≤ h ^ s * ∑ j : Fin p, B j := by
  have root : Real.sqrt (h ^ e) = h ^ (e / 2) := calc
    Real.sqrt (h ^ e) = (h ^ e) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
    _ = h ^ (e * (1 / (2 : ℝ))) := (Real.rpow_mul hh.le e _).symm
    _ = h ^ (e / 2) := congrArg (fun t : ℝ => h ^ t) (by ring)
  have hd' : d ≤ h ^ (e / 2) := by simpa only [root] using hwidth
  intro z hz
  have term (j : Fin p) : ‖d ^ (j.val + 1) • U j z‖ ≤ h ^ s * B j := by
    let k : ℕ := j.val + 1
    have gain : s ≤ (e / 2) * (k : ℝ) + (-loss j) := calc
      s ≤ ((j.val + 1 : ℕ) : ℝ) * e / 2 - loss j := by linarith only [gap j]
      _ = (e / 2) * (k : ℝ) + (-loss j) := by dsimp only [k]; ring
    calc
      ‖d ^ (j.val + 1) • U j z‖ = d ^ k * ‖U j z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd _)]
      _ ≤ (h ^ (e / 2)) ^ k * (B j * h ^ (-loss j)) :=
        mul_le_mul (pow_le_pow_left₀ hd hd' k) (cost z hz j) (norm_nonneg _)
          (pow_nonneg (Real.rpow_nonneg hh.le _) k)
      _ = h ^ ((e / 2) * (k : ℝ) + (-loss j)) * B j := by
        rw [Real.rpow_add hh, Real.rpow_mul_natCast hh.le]; ring
      _ ≤ h ^ s * B j := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hh h₁ gain) (hB j)
  calc
    ‖∑ j : Fin p, d ^ (j.val + 1) • U j z‖ ≤ ∑ j : Fin p, ‖d ^ (j.val + 1) • U j z‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin p, h ^ s * B j := Finset.sum_le_sum (fun j _ => term j)
    _ = h ^ s * ∑ j : Fin p, B j := by rw [Finset.mul_sum]

/-- Spend an already purchased growth bound on the earlier physical
tensor contributions. One use of the original fixed-source threshold
pays the common response term of every real label, for both band widths.
Neither the scalar C nor the amplitude h is chosen in this result. -/
theorem ReachedGaussianPartition.positive_at_fixed_source_threshold (order p stage:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) (loss B:Fin p→ℝ) {m L₀ s h₀:ℝ}
    (mpos:0<m) (lp:0<L₀) (sp:0<s) (hh:0<h₀) (nb:∀j,0≤B j)
    (gap:∀j:Fin p,loss j+s≤((j.val+1:ℕ):ℝ)*blockExponent stage/2) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→ m≤(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀) →
    (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤B j*h₀^(-loss j)) →
    h₀≤fixedSourceThreshold (L₀*∑j,B j) s (m/2) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      m/2≤∑k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro G stages K initial bound prices entry x band d hd i a z hz
  have nsum:0≤∑j,B j:=Finset.sum_nonneg fun j _=>nb j
  have hs:=fixedSourceThreshold_spec (mul_nonneg lp.le nsum) sp (half_pos mpos)
  have one:h₀≤1:=entry.trans hs.2.1.le
  have expo:blockExponent stage≤x:=by rcases band with rfl|rfl <;> linarith only [P.beta_pos]
  have usable:d≤Real.sqrt (h₀^blockExponent stage):=
    hd.2.trans (Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hh one expo))
  have cash:h₀^s*(L₀*∑j,B j)≤m/2:=by
    simpa only [one_mul,pow_one] using hs.2.2 h₀ 1 hh entry zero_lt_one le_rfl 1 le_rfl
      (L₀*∑j,B j) (mul_nonneg lp.le nsum) le_rfl
  let sumV:=∑j:Fin p,d^(j.val+1) • E₀.previousMaterialRows R order C j.val i z.val
  let f:=E₀.actualResponse R order i a z.val
  have size:‖sumV‖≤h₀^s*∑j,B j:=physical_material_finite_tail (K i)
    (fun j:Fin p=>E₀.previousMaterialRows R order C j.val i) B loss hh one hd.1 usable nb gap
      (fun y hy j=>prices i j y hy) z.val hz
  have amount:‖f sumV‖≤m/2:=calc
    _ ≤ ‖f‖*‖sumV‖:=f.le_opNorm sumV
    _ ≤ L₀*‖sumV‖:=mul_le_mul_of_nonneg_right (bound i a z.val hz) (norm_nonneg _)
    _ ≤ L₀*(h₀^s*∑j,B j):=mul_le_mul_of_nonneg_left size lp.le
    _ = h₀^s*(L₀*∑j,B j):=by ring
    _ ≤ m/2:=cash
  rw [E₀.intensity_polynomial_response R order p C d i a z]
  have absBound:|f sumV|≤m/2:=by simpa only [Real.norm_eq_abs] using amount
  have low:-(m/2)≤f sumV:=(abs_le.mp absBound).1
  change m/2≤(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2+f sumV
  linarith only [low,initial i a z hz]

/-- For fixed material data, the explicit threshold is computed from
their attained previous rows, the common response and the original
leading density floor. No subsequent positive width or new scalar is
selected. In families where the rooms themselves depend on h, the
preceding theorem permits independent earlier prices with losses. -/
theorem ReachedGaussianPartition.attained_fixed_density_threshold (order p stage:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃m>0,∃L₀>0,∃b:Fin p→ℝ,(∀j,0≤b j) ∧
    (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀) ∧
    (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤b j) ∧
    ∀h₀:ℝ,0<h₀→ h₀≤fixedSourceThreshold (L₀*∑j,b j) (blockExponent stage/4) (m/2)→
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      m/2≤∑k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro G stages K leading
  obtain ⟨m,mp,hm⟩:=E₀.attained_initial_floor R order C leading
  obtain ⟨L₀,lp,response⟩:=E₀.attained_response_price R order
  obtain ⟨b,nonneg,jet⟩:=E₀.attained_previous_prices R order p 0 C
  have value (i:↥E₀.labels) (j:Fin p) (z:Model) (hz:z∈K i):
      ‖E₀.previousMaterialRows R order C j.val i z‖≤b j:=by
    simpa only [norm_iteratedFDeriv_zero] using jet i j 0 le_rfl z hz
  refine ⟨m,mp,L₀,lp,b,nonneg,response,value,?_⟩
  intro h₀ hh paid
  have e:=blockExponent_pos stage
  have gap (j:Fin p): (0:ℝ)+blockExponent stage/4≤((j.val+1:ℕ):ℝ)*blockExponent stage/2:=by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) e.le]
  apply E₀.positive_at_fixed_source_threshold R order p stage C P (fun _=>0) b mp lp
    (by positivity) hh nonneg gap hm response _ paid
  intro i j z hz
  simpa only [neg_zero,Real.rpow_zero,mul_one] using value i j z hz

/-- All intensities of the reached history are multiples of this same
unit-density source. Its two original positions, raw marks and Haar
law are unchanged by passage to later Taylor stages. -/
def ReachedGaussianPartition.unitPacket (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    (E₀.gaussian R order i).Coefficients a SpatialGaussianFamily.unitIntensity :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose

theorem ReachedGaussianTarget.coefficient_unit_density (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (θ) (d:ℝ) (z:Model) :
    (H₁.coefficient R E₀ order j C i a).density (θ,(d,z)) =
      H₁.densityRead R E₀ order j C i a z*(E₀.unitPacket R order i a).density (θ,(d,z)) := rfl

def ReachedGaussianPartition.actualStrength (order p:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d:ℝ) (z:Model) : ℝ:=
  ∑j:Fin (p+1),d^j.val*(E₀.sharedTargets R order C j.val).densityRead R E₀ order j.val C i a z

theorem ReachedGaussianPartition.actualStrength_eq (order p:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (d:ℝ) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    E₀.actualStrength R order p C i a d z.val=∑j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀
      j.val C i z (G.labels z a).1 (G.labels z a).2:=by
  intro G stages
  exact Finset.sum_congr rfl fun j _=>congrArg (d^j.val*·) (((stages j.val).densityRead_spec R E₀ order j.val C i a).2 z)

def ReachedGaussianPartition.positiveBandMean (order p:ℕ) (C:ℝ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (u v:Model) (d:ℝ) (z:Model) : ℝ:=
  let G:=E₀.gaussian R order i
  let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
  let U₀:=powerGaussianCoefficients G (2*P.β/x) (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (E₀.unitPacket R order i a)
  ∫y:Model,∫θ,reachedPositiveHermitianRead Q a U₀ (E₀.actualStrength R order p C i a d)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z y θ ∂Q.law₀

/-- The difference actually observed at positive width, with the
positive real/imaginary pair placed once per source and the shared
global coefficient tensors read in the same standard matrix entry. -/
def ReachedGaussianPartition.physicalBandDifference (order p q:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (p₀ p₁:Fin n) (h₀:ℝ) (z:Model) : ℝ:=
  let d:=Real.sqrt (h₀^x)
  let u:=nativeSlotBasis n p₀
  let v:=nativeSlotBasis n p₁
  let stages:=E₀.sharedTargets R order C
  (∑a:Fin (R i.val).packet.count,E₀.positiveBandMean R order p C P band i a u v d z)-
    ∑j:Fin (p+1),d^j.val*∑l∈Finset.range (q+4+1),d^l*chartTensorField (site.chart (owner i.val))
      ((stages j.val).contribution R E₀ order j.val l C i).val z u v

/-- All signed Taylor stages retain the same Gaussian mark on the
extended compact set. Changing the signed intensity changes only
the density. Each angle has its own purchased frequency and ground pair. -/
theorem ReachedGaussianTarget.coefficient_original_parameters (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    (∀θ:P.commonBody,∀z∈row.compactCenters,∀d:ℝ,
      row.raw =ᶠ[𝓝 (θ.val,(d,z))] fun w=>repeatGroundCoefficient (G.menu a).size
        (P.sheetPolynomial a 1 (w.2.2,(P.original a).offset w.2.2+P.samplingRadius • w.1 a) w.2.1)) ∧
    ∀rate value:ℝ,P.PolynomialGaussianBounds r rate value→∀θ:P.commonBody,∀z∈row.compactCenters,∀d:ℝ,
      let mark:=row.raw (θ.val,(d,z))
      (∀u:Model,rate*‖u‖^2≤mark.damping u u) ∧ ∀l,
        ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  intro G P row
  exact ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.2.2.2.2

/-- The complete compact extension used by every Taylor coefficient
lies in the first purchased material window. -/
theorem ReachedGaussianTarget.coefficient_compact_centers (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    (H₁.coefficient R E₀ order j C i a).compactCenters⊆(R i.val).packet.window :=
  ((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec.2.2.2.1

/-- On the signed material cylinder the normalized weight is the
actual stage density divided by its purchased price. The Gaussian
tuple keeps the joint angle/width/space price. The Gaussian price
does not acquire a power of the magnitude of the signed density. -/
theorem ReachedGaussianTarget.paid_ground_host (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (N:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let X:=Θ×(ℝ×Model)
    let A:GrowingPrimaryMenu (Fin 1) X n:=originalPositionMenu G a row
    let gaussian:=fun x:X=>
      let mark:=row.raw x
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))
    ∀Z:Set X,(∀p∈Z,p.1∈P.commonBody ∧ |p.2.1|≤1 ∧ p.2.2∈row.compactCenters) →
      WeightedJetBound N v Z row.density densityFee →
      (∀K⊆P.window,P.JointCoefficientPrice N v K jointFee) →
      let gain:=max 1 densityFee
      WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) (max 1 jointFee) ∧
      ∀p∈Z,|(A.mark p).width|≤1 ∧ |(A.mark p).weight|≤gain ∧
        ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
          ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤value ∧
        ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y := by
  intro G P row Θ X A gaussian Z whereZ densityPrice allCenters gain
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have actual:=H₁.coefficient_original_parameters R E₀ order j C i a
  have originalJoint:=(allCenters row.compactCenters (H₁.coefficient_compact_centers R E₀ order j C i a))
    a (G.menu a).size row.raw (fun θ hθ z hz d=>actual.1 ⟨θ,hθ⟩ z hz d) 0
  have jointPrice:WeightedJetBound N v Z gaussian jointFee:=
    ⟨originalJoint.1,fun k hk x hx=>originalJoint.2 k hk x ⟨(whereZ x hx).1,(whereZ x hx).2.2⟩⟩
  let widthL:X→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Model).comp
    (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  have widNorm:‖widthL‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by
    simpa only [one_mul] using (le_max_left ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ ‖x.2‖))
  have widthPaid:WeightedJetBound N v Z widthL 1:=by
    simpa only [max_self] using weighted_jet_linear_map widthL Z v small N 1 1 zero_le_one
      (fun p hp=>by simpa only [Real.norm_eq_abs] using (whereZ p hp).2.1) widNorm
  have densityPaid:=normalized_density_jets row.density row.smoothDensity Z v N densityFee densityPrice
  have split:=weighted_jet_pair widthL (fun p=>row.density p/gain) isOpen_univ
    widthL.contDiff.contDiffOn (row.smoothDensity.div_const gain).contDiffOn (subset_univ Z)
    v N widthPaid densityPaid
  have gaussianSmooth:ContDiff ℝ ∞ gaussian:=row.smooth.frequency.prodMk
    (row.smooth.damping.prodMk (row.smooth.chirp.prodMk
      ((row.smooth.realCoeff 0).prodMk (row.smooth.imagCoeff 0))))
  have combined:=weighted_jet_pair (fun p:X=>(widthL p,row.density p/gain)) gaussian isOpen_univ
    (widthL.contDiff.prodMk (row.smoothDensity.div_const gain)).contDiffOn
    gaussianSmooth.contDiffOn (subset_univ Z) v N split jointPrice
  have hostEq (p:X) (hp:p∈Z):
      (fun x=>normalizedGroundParameter gain (A.mark x)) =ᶠ[𝓝 p]
        (fun x:X=>((widthL x,row.density x/gain),gaussian x)):=by
    obtain ⟨theta,wid,center⟩:=whereZ p hp
    have germ:=actual.1 ⟨p.1,theta⟩ p.2.2 center p.2.1
    filter_upwards [germ] with x hx
    change (( (row.raw x).width,(row.density x*(row.raw x).weight)/gain),gaussian x)=_
    rw [hx]
    simp only [widthL,one_smul,mul_one] <;> rfl
  have host:WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) (max 1 jointFee):=by
    refine ⟨zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk p hp
    rw [((hostEq p hp).iteratedFDeriv ℝ k).eq_of_nhds]
    simpa only [max_self] using combined.2 k hk p hp
  have point(p:X)(hp:p∈Z) :
      |(A.mark p).width|≤1 ∧ |(A.mark p).weight|≤gain ∧
      ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
        ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤value ∧
      ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y:=by
    obtain ⟨theta,wid,center⟩:=whereZ p hp
    have param:=(actual.2 rate value early ⟨p.1,theta⟩ p.2.2 center p.2.1)
    have eqn:=(actual.1 ⟨p.1,theta⟩ p.2.2 center p.2.1).self_of_nhds
    have w:(A.mark p).width=p.2.1:=congrArg PolynomialMark.width eqn
    have wt:(row.raw p).weight=1:=congrArg PolynomialMark.weight eqn
    have absWeight:|row.density p|≤gain:=by
      have zeroCost:|row.density p|≤densityFee:=by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
          using densityPrice.2 0 (Nat.zero_le N) p hp
      exact zeroCost.trans (le_max_right _ _)
    refine ⟨by simpa only [w] using wid,?_,param.2 0,param.1⟩
    change |row.density p*(row.raw p).weight|≤gain
    simpa only [wt,mul_one] using absWeight
  exact ⟨host,point⟩

theorem ReachedGaussianTarget.paid_ground_slot (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let X:=Θ×(ℝ×Model)
    let A:GrowingPrimaryMenu (Fin 1) X n:=originalPositionMenu G a row
    let gaussian:=fun x:X=>
      let mark:=row.raw x
      (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))
    ∀Z:Set X,(∀p∈Z,p.1∈P.commonBody ∧ |p.2.1|≤1 ∧ p.2.2∈row.compactCenters) →
      WeightedJetBound N v Z row.density densityFee →
      (∀K⊆P.window,P.JointCoefficientPrice N v K jointFee) →
      let gain:=max 1 densityFee
      let B:=gain*((N.factorial:ℝ)*groundParameterPrice rate value positive ν posν test slot N q*(max 1 jointFee)^N)
      ∀p∈Z,∀y:Model,∀k≤N,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot A slot) (p,y)‖≤
        B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^k*‖iteratedFDeriv ℝ k
        (cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot) (p,y)‖≤
        d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro G P row Θ X A gaussian Z whereZ densityPrice allCenters gain B
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨host,point⟩:=H₁.paid_ground_host R E₀ order j C i a rate value positive early N v small
    densityFee jointFee Z whereZ densityPrice allCenters
  have bound:=physical_ground_slot_price A rate value positive cut rfl rfl rfl ν posν test slot N q
    v small gain (max 1 jointFee) gp host point
  simpa only [max_assoc,max_left_comm,max_comm,max_self] using bound

/-- Every width belongs to the certified native buffer above the same
original center domain. The unit density still is the original
constant material sheet density, even at nonzero width. -/
theorem ReachedGaussianPartition.unitPacket_cylinder (order:ℕ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) :
    let u:=E₀.unitPacket R order i a
    u.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain ∧
        u.density=(fun _=>((R i.val).packet.density a:ℝ)) := by
  have spec:=((R i.val).gaussian_unit_with_prices (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).choose_spec
  exact ⟨spec.2.1,spec.2.2.1⟩

/-- The actual ground Hessian on a sheet depends on its material
point and angular translation, and is constant in its width. The
same width-zero lower bound therefore holds at every real width. -/
theorem ReachedGaussianTarget.coefficient_damping_all_widths (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let unit:=E₀.unitPacket R order i a
    let row:=H₁.coefficient R E₀ order j C i a
    row.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain ∧
    row.raw=unit.raw ∧ ∀θ:(R i.val).packet.commonBody,∀z:(E₀.equation R i).domain,∀d:ℝ,
      (row.raw (θ.val,(d,z.val))).damping=(row.raw (θ.val,(0,z.val))).damping ∧
      ∀y:Model,row.floor.choose*‖y‖^2≤(row.raw (θ.val,(d,z.val))).damping y y := by
  intro G unit row
  have cylinder:row.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' (E₀.equation R i).domain :=
    (E₀.unitPacket_cylinder R order i a).1
  refine ⟨cylinder,rfl,?_⟩
  intro θ z d
  have buf (s:ℝ):(s,z.val)∈row.buffer:=by rw [cylinder]; exact z.property
  have mark (s:ℝ):
      (row.raw (θ.val,(s,z.val))).damping=((G.menu a).mark θ (s,z.val)).damping:=
    congrArg PolynomialMark.damping (row.marks (s,z.val) (buf s) θ)
  have actual:((G.menu a).mark θ (d,z.val)).damping=((G.menu a).mark θ (0,z.val)).damping:=rfl
  have same:=(mark d).trans (actual.trans (mark 0).symm)
  refine ⟨same,?_⟩
  intro y
  rw [same]
  exact row.floor.choose_spec.2 (θ.val,((0:ℝ),z.val)) ⟨θ.property,rfl,row.contains z.property⟩ y

/-- A lower bound for the actual sheet at zero width holds on the full
signed coefficient cylinder at every width. This uses the charged
angular mark itself, independently of the auxiliary coefficient floor. -/
theorem ReachedGaussianTarget.coefficient_sheet_damping (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (rate:ℝ)
    (floor:∀ θ:(R i.val).packet.commonBody,∀ z:(E₀.equation R i).domain,∀ y:Model,
      rate*‖y‖^2≤(((E₀.gaussian R order i).menu a).mark θ (0,z.val)).damping y y) :
    let row:=H₁.coefficient R E₀ order j C i a
    ∀ θ:(R i.val).packet.commonBody,∀ z:(E₀.equation R i).domain,∀d:ℝ,∀y:Model,
      rate*‖y‖^2≤(row.raw (θ.val,(d,z.val))).damping y y := by
  intro row θ z d y
  obtain ⟨buffer,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  have zero:((0:ℝ),z.val)∈row.buffer:=by rw [buffer];exact z.property
  rw [(damp θ z d).1,congrArg PolynomialMark.damping (row.marks (0,z.val) zero θ)]
  exact floor θ z y

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
