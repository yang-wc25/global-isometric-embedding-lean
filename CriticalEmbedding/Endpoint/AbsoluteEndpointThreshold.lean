import CriticalEmbedding.Endpoint.ComplexOrdinaryDimension
import CriticalEmbedding.Endpoint.FeedbackSourceEndpoint
import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint
import CriticalEmbedding.Installation.TerminalSampledShape
import CriticalEmbedding.Endpoint.ManifoldCases
import CriticalEmbedding.Coefficients.NativeEmbeddedMetricStart
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Reference.H2Approximation
import CriticalEmbedding.Convergence.PhysicalInitialClass
import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Coefficients.NativeFixedCopyFirsts

/-!
# A single absolute threshold for the material, pencil and reference endpoints

The numerical sparse projection uses the total size of the trimmed funded
graph. This is larger than its maximum degree. The dimension is fixed
before choosing its actual funded layout, a chart, any scalar name, or a
price for a later regularity block. We elect numerical registers for every
support pattern at once and then use one scalar tuple in the prescribed
material window. The restricted rank concerns the image of the
actual basic firsts at that same material parameter and point.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 100000

namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Matrix Module Manifold Bundle Coefficients Coefficients.Continuation Incidence
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology AtlasParameterInstances TensorProduct

universe u v

/-- No point or component is chosen to establish the dimension bound.
At a positive target dimension the componentwise and general endpoint use
exactly the same tail. -/
theorem absoluteEndpoint_connected_iff {n : ℕ} (hn : absoluteEndpointThreshold ≤ n) :
    PrescribedMetricAt.{u} n ↔ PrescribedMetricAtConnected.{u} n :=
  prescribedMetricAt_iff_connected (absoluteEndpointThreshold_coordinate hn)

theorem prescribedMetricTarget_of_absoluteEndpointConnected
    (connected : ∀ n ≥ absoluteEndpointThreshold, PrescribedMetricAtConnected.{u} n) :
    PrescribedMetricTarget.{u} :=
  ⟨absoluteEndpointThreshold, fun n hn => (absoluteEndpoint_connected_iff hn).mpr (connected n hn)⟩

section Reference

open Convergence Convergence.Smoothing Installation Correction.Phase1 GlobalEmbedding.Offline Topology
open scoped NNReal

section FiniteEntrance

open Reference

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

/-- The protected height fixes a positive Gram lower bound before the atlas,
physical slope and first amplitude. A finite primitive correction in the
complementary coordinates gives the requested residual on the same closed embedding. -/
theorem absoluteEndpoint_finiteEmbeddingEntrance {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (R : E (criticalDim n) →L[ℝ] E (2*n+1)) (cb db κ : ℝ), 0 < cb ∧ 0 < db ∧ 0 < κ ∧
      ∀ {«ι» : Type v} [Fintype «ι»] (A : BufferedScalarAtlas «ι» n M) (μ h : ℝ), 0 < μ → 0 < h →
      ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
        IsClosedEmbedding F ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
        (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ,E n)) F x v v) ∧
        (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h) ∧
        Draft.heightMargins (R ∘ F) (fun x y ↦ (riemannianEDist 𝓘(ℝ,E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let k := 2*n+1
  let pad := criticalDim n - (k+k)
  have large := absoluteEndpointThreshold_source hn
  have room : k+k ≤ criticalDim n := by
    have hm := Nat.mul_le_mul_left n (show 9 ≤ n+1 by omega)
    dsimp [k,criticalDim]
    omega
  let J : E ((k+k)+pad) ≃ₗᵢ[ℝ] E (criticalDim n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (show (k+k)+pad = criticalDim n by dsimp [pad]; omega))
  let L := J.toLinearIsometry.comp (graphLeft (k+k) pad)
  let R := (graphHeight k k).comp ((graphHorizontal (k+k) pad).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have read (z : E (k+k)) : R (L z) = graphHeight k k z := by
    change graphHeight k k (graphHorizontal (k+k) pad (J.symm (J (graphLeft (k+k) pad z)))) = _
    simp
  obtain ⟨b,hb,embed,imm⟩ := heightExists_of_compact (n := n) (M := M)
  obtain ⟨κ,hκ,lower⟩ := exists_uniform_immersion_gram_lower g b hb imm
  obtain ⟨cb,db,margins⟩ := exists_heightMargins_of_injective_immersion g b (hb.of_le (by simp)) embed.injective imm
  obtain ⟨δ,hδ,g₁,first,_⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t,ht,g₂,second,_⟩ := exists_reserved_height_metric g₁ b hb
  let P : M → E k := fun x ↦ t • b x
  have smoothP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E k) ∞ P :=
    ((t • ContinuousLinearMap.id ℝ (E k)).contMDiff (n := ∞)).comp hb
  have immP (x : M) : Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E k) P x) := by
    intro v w hvw
    change mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x v = mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x w at hvw
    rw [mvfderiv_const_scale b t hb x] at hvw
    exact imm x ((smul_right_inj ht.ne').mp hvw)
  have gramP (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      inducedMetric (I := 𝓘(ℝ,E n)) P x v v = t^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v v := by
    change inner ℝ (mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x v) (mvfderiv 𝓘(ℝ,E n) (fun y ↦ t • b y) x v) =
      t^2 * inner ℝ (mvfderiv 𝓘(ℝ,E n) b x v) (mvfderiv 𝓘(ℝ,E n) b x v)
    rw [mvfderiv_const_scale b t hb x, smul_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  obtain ⟨ρ,C,hρ,_,correct⟩ := exists_fixed_metric_correction_scheme_of_dimension
    (show n+2 ≤ k by dsimp [k]; omega) g₂
  have close (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      |g₂.inner x v v - g₂.inner x v v| ≤ ρ * g₂.inner x v v := by
    rw [sub_self,abs_zero]
    apply mul_nonneg hρ.le
    by_cases hv : v = 0
    · simp [hv]
    · exact (g₂.pos x v hv).le
  refine ⟨R,δ*cb,δ*db,δ^2*κ,mul_pos hδ margins.1,mul_pos hδ margins.2.1,
    mul_pos (sq_pos_of_pos hδ) hκ,?_⟩
  intro «ι» _ A μ h hμ hh
  obtain ⟨B,hB,price⟩ := exists_initial_physical_metric_price A g
  let η := h / B^2
  have hη : 0 < η := div_pos hh (sq_pos_of_pos hB)
  obtain ⟨Q,hQ,hQi,_,error,_⟩ := correct g₂.inner ⟨fun x ↦ ⟨g₂.symm x⟩,g₂.contMDiff⟩ close
    P smoothP immP 1 zero_le_one (η*μ^2) (mul_pos hη (sq_pos_of_pos hμ))
  let «G» := referenceGraph Q b δ
  have smoothG := contMDiff_referenceGraph hQ hb δ
  have smoothF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L ∘ «G») :=
    L.toContinuousLinearMap.contMDiff.comp smoothG
  have fullGram (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      inducedMetric (I := 𝓘(ℝ,E n)) (L ∘ «G») x v v = inducedMetric (I := 𝓘(ℝ,E n)) Q x v v +
        δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v v := by
    rw [inducedMetric_linear_isometry L (smoothG.mdifferentiableAt (by simp))]
    exact inducedMetric_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) δ v v
  refine ⟨L ∘ «G»,smoothF,smoothF.continuous.isClosedEmbedding
    (L.injective.comp (injective_referenceGraph Q embed.injective hδ.ne')),?_,?_,?_,?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry L (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (hQi x) δ)
  · intro x v
    rw [fullGram,mul_assoc]
    have nonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ,E n)) Q x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ,E n) Q x v) (mvfderiv 𝓘(ℝ,E n) Q x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_left (lower x v) (sq_nonneg δ)).trans (le_add_of_nonneg_left nonneg)
  · apply price _ μ η h hη.le hh.le (le_of_eq (div_mul_cancel₀ _ (sq_pos_of_pos hB).ne'))
    intro x v
    have gramNonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ,E n)) b x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ,E n) b x v) (mvfderiv 𝓘(ℝ,E n) b x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have order : g₂.inner x v v ≤ g.inner x v v := by
      rw [second,first]
      linarith [mul_nonneg (sq_nonneg δ) gramNonneg,mul_nonneg (sq_nonneg t) gramNonneg]
    have err := (error x v).trans
      (mul_le_mul_of_nonneg_left order (mul_nonneg hη.le (sq_nonneg μ)))
    rw [one_pow,one_mul,gramP x v,second x v v,first x v v] at err
    change |(g.inner x v v - inducedMetric (I := 𝓘(ℝ,E n)) (L ∘ «G») x v v) / μ^2| ≤ η*g.inner x v v
    rw [fullGram,abs_div,abs_of_pos (sq_pos_of_pos hμ)]
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    rw [abs_le] at err ⊢
    constructor <;> linarith only [err.1,err.2]
  · have same : R ∘ (L ∘ «G») = graphHeight k k ∘ «G» := funext fun x ↦ read («G» x)
    rw [same]
    exact (heightMargins_referenceGraph Q margins hδ).1

/-- Restrict the embedding entrance to the two measurements used by the
fixed-scale quartic endpoint. -/
theorem absoluteEndpoint_finiteEntrance {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (R : E (criticalDim n) →L[ℝ] E (2*n+1)) (cb db : ℝ), 0 < cb ∧ 0 < db ∧
      ∀ {«ι» : Type v} [Fintype «ι»] (A : BufferedScalarAtlas «ι» n M) (μ h : ℝ), 0 < μ → 0 < h →
      ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
        (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h) ∧
        Draft.heightMargins (R ∘ F) (fun x y ↦ (riemannianEDist 𝓘(ℝ,E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨R,cb,db,κ,hcb,hdb,hκ,select⟩ := absoluteEndpoint_finiteEmbeddingEntrance.{u,v} hn g
  refine ⟨R,cb,db,hcb,hdb,?_⟩
  intro «ι» _ A μ h hμ hh
  obtain ⟨F,hF,_,_,_,residual,height⟩ := select A μ h hμ hh
  exact ⟨F,hF,residual,height⟩

/-- The block prices and initial amplitude can be committed before the
entrance map. At every sufficiently small scale the actual packet solves
on that map produce the fixed-scale quartic series realizing the metric. -/
theorem absoluteEndpoint_fixedScale_of_packets {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
    (g : Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ reserve : ℝ, 0 < reserve ∧ ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
      QuarticBlockPrices B comparison velocity ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
      ∀ (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r), (∀ r, 0 ≤ β r) →
        (∀ r, 2*β r ≤ blockExponent r/4096) → ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
        let cap := finiteExitCap A B analytic ρ hρ
        let h := installedQuarticAmplitude A B analytic ρ hρ
        let seed := installedQuarticAmplitude_spec A B analytic positive ρ hρ
        ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
          ∀ upper : ℝ, 0 < upper → ∃ δ : ℝ, 0 < δ ∧ δ ≤ upper ∧ δ ≤ 1 ∧
            ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ δ → ∀ (c : «ι» → E n) (hs : (s : ℝ) ≤ 1),
              QuarticReturnAvailable A c s hs B.block g F ((s : ℝ)*μ) β cap ρ →
              FixedScaleQuarticResult A B.block g F c s hs μ β cap ρ h seed.1 seed.2.1 := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨R,cb,db,hcb,hdb,select⟩ := absoluteEndpoint_finiteEntrance.{u,v} hn g
  obtain ⟨price,_,fixed⟩ := exists_fixed_scale_quartic_endpoint g g A hA
  obtain ⟨reserve,hr,_,_,blocks⟩ := fixed R hcb hdb
  refine ⟨reserve,hr,?_⟩
  intro comparison velocity
  obtain ⟨B,prices,use⟩ := blocks comparison velocity
  refine ⟨B,prices,?_⟩
  intro ρ hρ within analytic β positive hβ₀ hβ μ hμ hμ₁ cap h seed
  obtain ⟨F,hF,zeroOrder,height⟩ := select A μ h hμ seed.1
  refine ⟨F,hF,?_⟩
  intro upper hupper
  obtain ⟨δ,hδ,hupper',hδ₁,enter⟩ := exists_radius_physicalBlockEntrance A B.block g F hF μ h
    hμ seed.1 seed.2.1 cap ρ seed.2.2 (B.block 0).grade le_rfl zeroOrder upper hupper
  refine ⟨δ,hδ,hupper',hδ₁,?_⟩
  intro s hsδ c hs packets
  exact use ρ hρ within analytic β positive hβ₀ hβ F hF c s hs μ hμ hμ₁ h seed.1 seed.2.1
    (enter s hsδ c hs).entrance.1 seed.2.2 packets height

/-- The protected initial embedding and every later displacement belong to
the same recorded run. Only the prices of the four actual returned weights
are requested on reachable prefixes; no component decomposition is recovered
from those prices. The initial Gram floor is fixed before every block fee. -/
theorem absoluteEndpoint_recordedEntrance {n : ℕ} (hn : absoluteEndpointThreshold ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
    (g : Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ reserve κ : ℝ, 0 < reserve ∧ 0 < κ ∧ ∀ K fee : ℕ → Fin 4 → ℝ≥0,
      ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
          (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
          ∀ (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r), (∀ r, 0 ≤ β r) →
            (∀ r, 2*β r ≤ blockExponent r/4096) → ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
            let cap := finiteExitCap A B analytic ρ hρ
            let h := installedQuarticAmplitude A B analytic ρ hρ
            let seed := installedQuarticAmplitude_spec A B analytic positive ρ hρ
            ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧
              IsClosedEmbedding F ∧
              (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
              (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ,E n)) F x v v) ∧
              ∀ upper : ℝ, 0 < upper → ∃ δ : ℝ, 0 < δ ∧ δ ≤ upper ∧ δ ≤ 1 ∧
                ∀ (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ δ → ∀ (c : «ι» → E n) (hs : (s : ℝ) ≤ 1),
                  ReachablePricedQuarticWeights A c s hs B.block g F ((s : ℝ)*μ) K fee β cap ρ
                    (PhysicalIterationState.first h seed.1 seed.2.1) →
                  RecordedWeightResult A c s hs B.block g F K fee β cap ρ μ h seed.1 seed.2.1 := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨R,cb,db,κ,hcb,hdb,hκ,select⟩ := absoluteEndpoint_finiteEmbeddingEntrance.{u,v} hn g
  obtain ⟨price,_,fixed⟩ := exists_fixed_priced_weight_endpoint g g A hA
  obtain ⟨reserve,hr,_,_,blocks⟩ := fixed R hcb hdb
  refine ⟨reserve,κ,hr,hκ,?_⟩
  intro K fee
  obtain ⟨B,prices,use⟩ := blocks K fee
  refine ⟨B,prices,?_⟩
  intro ρ hρ within analytic β positive hβ₀ hβ μ hμ hμ₁ cap h seed
  obtain ⟨F,hF,closed,immersed,gram,zeroOrder,height⟩ := select A μ h hμ seed.1
  refine ⟨F,hF,closed,immersed,gram,?_⟩
  intro upper hupper
  obtain ⟨δ,hδ,hupper',hδ₁,enter⟩ := exists_radius_physicalBlockEntrance A B.block g F hF μ h
    hμ seed.1 seed.2.1 cap ρ seed.2.2 (B.block 0).grade le_rfl zeroOrder upper hupper
  refine ⟨δ,hδ,hupper',hδ₁,?_⟩
  intro s hsδ c hs weights
  exact use ρ hρ within analytic β positive hβ₀ hβ F hF c s hs μ hμ hμ₁ h seed.1 seed.2.1
    (enter s hsδ c hs).entrance.1 seed.2.2 weights height

/-- Run the recorded continuation at the terminal width of an already
installed metric start. The finite installation witness and the initial
block entrance come from that start at the chosen chart centers. -/
theorem absoluteEndpoint_run_of_installed_start {n : ℕ} (h₇ : 7 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
    {g : Draft.Metric n M} {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {height₀ : M → E ((n-2)*(n-1)/2)} {cb db reserve ρ : ℝ} {K fee : ℕ → Fin 4 → ℝ≥0}
    (evaluator : WaveformPricedEvaluator A B g g (criticalHeightReadout n h₇) (cb/2) (db/2) reserve K fee)
    (hρ : 0 < ρ) (within : ρ ≤ reserve) (analytic β : ℕ → ℝ) (positive : ∀ r, 0 < analytic r)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    {F : M → E (criticalDim n)} {e : {s : ℝ // 0 < s}} {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (installed : Coefficients.FlagStarRows.SmallPaths.EmbeddedMetricStart (g:=g) (h₇:=h₇)
      (blocks:=B) (analytic:=analytic) (hα:=positive) (guard:=ρ) (hg:=hρ) height₀ cb db F e μ) :
    let h := installedQuarticAmplitude A B analytic ρ hρ
    let seed := installedQuarticAmplitude_spec A B analytic positive ρ hρ
    ∃ I : FiniteInstallationTo g height₀ (criticalHeightReadout n h₇) F (cb/2) (db/4),
      2 ≤ I.K ∧ ∀ c : «ι» → E n, ∃ narrow : (e : ℝ) ≤ 1,
        ReachablePricedQuarticWeights A c e narrow B.block g F ((e : ℝ)*μ) K fee β
          (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h seed.1 seed.2.1) →
        RecordedWeightResult A c e narrow B.block g F K fee β
          (finiteExitCap A B analytic ρ hρ) ρ μ h seed.1 seed.2.1 := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h seed
  obtain ⟨smooth, _, height, ⟨I, length⟩, atCenters⟩ := installed
  refine ⟨I, length, ?_⟩
  intro c
  obtain ⟨narrow, _, entrance, _⟩ := atCenters c
  exact ⟨narrow, fun weights ↦ evaluator ρ hρ within analytic β positive hβ₀ hβ F smooth c e narrow
    μ hμ hμ₁ h seed.1 seed.2.1 entrance height weights⟩


/-- On the same normalized map the feedback Hessian of order k is a position
derivative of order k+2. The original second and third rows handle k=0,1. -/
private theorem native_feedback_hessian_of_position {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] {«ι» : Type v} [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (e : {r : ℝ // 0 < r})
    (F : M → E (criticalDim n)) (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    {h ε : ℝ} (hunit : h ≤ 1) (hε : 0 ≤ ε) {N «G» : ℕ} (enough : N+1 ≤ «G»)
    (low : NativeReferenceSecondThird A c e (1/2) F)
    (positiveRows : ∀ i, ∀ y ∈ A.observationSet c e i, ∀ j : ℕ, 1 ≤ j → j ≤ «G» →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) e) y‖ ≤ 1/2) :
    FeedbackReferenceTables A c e F h ε N := by
  intro a w ha small hw hw1 i y hy j hj
  have unit : w*a^ε ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg ha.le _) hw1).trans
    (Real.rpow_le_one ha.le (small.trans hunit) hε)
  have factor : (w*a^ε)^(j-1) ≤ 1 := pow_le_one₀ (mul_nonneg hw.le (Real.rpow_nonneg ha.le _)) unit
  constructor
  · intro htwo
    rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet A c e F smooth i y hy (j+1) (by omega)]
    exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans (positiveRows i y hy j (by omega) (by omega))
  · change (w*a^ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ
        (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) e))) y‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    apply (mul_le_of_le_one_left (norm_nonneg _) factor).trans
    rcases lt_or_ge j 2 with smaller | _
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact (low i y hy).1
      · exact (low i y hy).2
    · exact positiveRows i y hy (j+1) (by omega) (by omega)

end FiniteEntrance

/-- Choose the dimension before the manifold, metric, finite atlas and
arbitrary sequence of later feedback orders. Both the critical readout
and the priced native derivatives here belong to the same raw reference. -/
theorem absoluteEndpoint_reference_orders :
    ∃ n₀ : ℕ, n₀ = absoluteEndpointThreshold ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n), EndpointDimensionData n ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
        (g : Reference.Draft.Metric n M),
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
        ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (raw : M → E (criticalDim n)),
          (∀ i z, |A.cutoff i z| ≤ 1) ∧ ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ raw ∧
          IsClosedEmbedding raw ∧ (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) raw x)) ∧
          (∀ x v, (1/4 : ℝ)*g.inner x v v ≤ g.inner x v v -
            GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ,E n)) raw x v v) ∧
          ∃ (h7 : 7 ≤ n) (cb db : ℝ), Reference.Draft.heightMargins (Reference.criticalHeightReadout n h7 ∘ raw)
            (fun x y ↦ (riemannianEDist 𝓘(ℝ,E n) x y).toReal) cb db ∧
          ∀ (returns : ℕ → ℕ) (K fee : ℕ → Fin 4 → ℝ≥0), ∃ B : PhysicalTransferBlocks A,
            QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
              (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
              (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
            (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3+returns r)) ∧
            ∀ (c : I → E n) (s : {r : ℝ // 0 < r}) (initial : ℕ → ℝ), (∀ r, 0 < initial r) →
              ∀ (ρ : ℝ) (hρ : 0 < ρ), ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r) ∧
                analytic 0 = initial 0 ∧ (∀ r, analytic r ≤ initial r) ∧
                installedQuarticAmplitude A B analytic ρ hρ = installedQuarticAmplitude A B initial ρ hρ ∧
                EndpointReferenceTable A B c s raw analytic ρ hρ := by
  refine ⟨absoluteEndpointThreshold,rfl,?_⟩
  intro n hn
  have dimensions := absoluteEndpointDimensionData hn
  refine ⟨dimensions,?_⟩
  intro M _ _ _ _ _ g
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h7 : 7 ≤ n := by have h := dimensions.source; omega
  obtain ⟨raw,smooth,closed,injective,short,cb,db,height,_⟩ :=
    Reference.exists_strictly_short_critical_embedding h7 g
  obtain ⟨I,A,hA⟩ := exists_unit_bufferedScalarAtlas (n := n) (M := M)
  refine ⟨I,A,raw,hA,smooth,closed,injective,short,h7,cb,db,height,?_⟩
  intro returns K fee
  obtain ⟨B,prices,observed⟩ := exists_feedback_quartic_blocks A returns K fee
  exact ⟨B,prices,observed,fun c s initial hinit ρ hρ =>
    exists_refined_endpoint_reference_tail A B c s raw smooth initial hinit ρ hρ⟩

end Reference

end CriticalEmbedding.Endpoint

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
open DirectedMasterFunding CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.NewBatch09
open Installation.TerminalShapeBudget Installation.PulseStageMetricBudget

private theorem endpoint_nominal_bound {«ι» : Type*} {A : Type*} {U : Type*} [Fintype «ι»]
    [TopologicalSpace A] [NormedAddCommGroup U]
    (K : «ι» → Set A) (f : «ι» → A → U)
    (compact : ∀ i, IsCompact (K i)) (cont : ∀ i, ContinuousOn (f i) (K i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, x ∈ K i → ‖f i x‖ ≤ B := by
  classical
  choose per bounded using fun i ↦ (compact i).exists_bound_of_continuousOn (cont i)
  refine ⟨∑ i : «ι», max 0 (per i), Finset.sum_nonneg (fun i _ ↦ le_max_left 0 (per i)), ?_⟩
  intro i x hx
  exact (bounded i x hx).trans ((le_max_right 0 (per i)).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (per j)) (Finset.mem_univ i)))

private theorem endpoint_joint_history {J H : Prop} {receipt : J → H → Prop}
    (spent : ∃ j : J, ∃ h : H, receipt j h) : J ∧ H := by
  obtain ⟨j,h,_⟩ := spent
  exact ⟨j,h⟩

private theorem endpoint_row_price {X : Type*} {Y : Type*} {Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : X →L[ℝ] Y} {t b : X →L[ℝ] Z} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (model : ‖b‖ ≤ B) (close : ‖t-b‖ < min δ δ)
    (same : ∀ v, ‖a v‖ = ‖t v‖) : ‖a‖ ≤ B+δ := by
  have bound : ‖t‖ ≤ B+δ := calc
    ‖t‖ = ‖(t-b)+b‖ := by rw [sub_add_cancel]
    _ ≤ ‖t-b‖+‖b‖ := norm_add_le _ _
    _ ≤ δ+B := add_le_add (close.le.trans (min_le_left _ _)) model
    _ = _ := add_comm _ _
  apply ContinuousLinearMap.opNorm_le_bound a (add_nonneg hB hδ)
  intro v
  rw [same v]
  exact (t.le_opNorm v).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

@[reducible] private local instance (priority := 2500) absoluteEndpointRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

open MeasureTheory
open scoped MeasureTheory


local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "endpointRetainedSite" => RetainedSite n («D».beforePulse+1)

local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (materialRawDecode (n:=n) q) pulse

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le
    (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength

local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t

variable {«D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
    ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

local notation "innerData" => CriticalEmbedding.Endpoint.innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors :
    let recipe := CriticalEmbedding.Endpoint.innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
    let h := inventoryHeight «D» height
    let cols := actualGraphColumns recipe f u h s place.immersive place.door weak
      (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
    let states := realize (n := n) recipe cols (referenceGraph u h s) width
      (fun i : Fin «D».beforePulse => A*ratios i) pulseWidth (A*rp)
    ∀ j≤«D».beforePulse,ProjectionDoor (n := n) (states j).F (states (j+1)).F)

local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speed x))
local notation "endpointFourierTable" => Th time

local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width α pulseWidth αp doors x))

variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse+1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)

local notation "ψ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => (speed x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ z m raw rawSmooth ε ψ
  endpointFourierTable lastLift paidPhase paidStrength

open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "pre" => historyMap (n := n) innerData paid physical width α pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap endpointFourierTable H₁ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice pre terminalWidth αt strength

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)

variable {atlas place width pulseWidth terminalWidth doors rawSmooth core copies}
open scoped NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable
  {blocks : PhysicalTransferBlocks atlas} {analytic : ℕ → ℝ} {hα : ∀ r, 0 < analytic r}
  {guard : ℝ} {hg : 0 < guard} {L₀ α₀ : ℝ} {κ : Type*} [DecidableEq κ]
  (hA : ∀ i y, |atlas.cutoff i y| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
  (K fee : ℕ → Fin 4 → ℝ≥0) (requestedJ : ℕ)
  (ticket : ObservedQuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
    ∀ r, CorrectionSourceObservation atlas (blocks.block r)
      (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r)))

local notation "NativeSelectedEndpointData" =>
  let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  let j := max 1 (max requestedJ (need+1))
  let «G» := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
  NativeInstalledEndpointData (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed)
    (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg «G» L₀ α₀

variable (data :
  let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  let j := max 1 (max requestedJ (need+1))
  let «G» := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
  NativeInstalledEndpointData (atlas:=atlas) (hh:=hh) (place:=place) (seed:=seed)
    (q:=q) (spray:=spray) (ratios:=ratios) (rp:=rp) (rt:=rt) (strength:=strength)
    (width:=width) (pulseWidth:=pulseWidth) (terminalWidth:=terminalWidth) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) blocks analytic hα guard hg «G» L₀ α₀)
  (hμ : 0 < A*rt) (hμ₁ : A*rt ≤ 1) (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
  (within : guard ≤ ((exists_uniform_waveform_priced_evaluator g g atlas hA).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose)

include ticket data within hμ hμ₁

/-- The refinement and the four-field continuation refer to the same native
terminal map and the same first amplitude. The reserve precedes the choice
of installed blocks and the numerically preordered derivative depth. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_continuation :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ I : FiniteInstallationTo g (fun x ↦ s • height x) (criticalHeightReadout n h₇) Fout (cb/2) (db/4),
      2 ≤ I.K ∧ ∀ c : «ι» → Model, ∃ narrow : (terminalWidth : ℝ) ≤ 1,
        UniformFeedbackPricedContinuation atlas blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n))
          g Fout αt c terminalWidth narrow K fee analytic (fun r ↦ (sampling r).β) hα guard hg L₀ α₀ := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd
  let h := installedQuarticAmplitude atlas blocks analytic guard hg
  let spec := installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
  let depth := nativeGridFeedbackDepth n
  let F := Fout
  obtain ⟨smooth,_,margin,⟨install,length⟩,entrances⟩ := data.embedded_start hd
  refine ⟨install,length,?_⟩
  intro c
  obtain ⟨narrow,refinement⟩ := data.feedback.2 c
  refine ⟨narrow,?_⟩
  let need := physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)
  let j := max 1 (max requestedJ (need+1))
  let «G» := max (j+1) (max 2 (max (blocks.block 0).grade (blocks.block 1).grade))
  have extra : allQuarticOrders blocks depth 0+1 ≤ «G» := by
    change quarticFeedbackOrder (blocks.block 1).grade (nativeGridFeedbackDepth n 0)+1 ≤ «G»
    rw [(ticket.1.prices 1).1]
    change need+1 ≤ «G»
    have hj : need+1 ≤ j := (le_max_right requestedJ (need+1)).trans (le_max_right 1 _)
    exact (hj.trans (Nat.le_succ j)).trans (le_max_left _ _)
  have hessian : FeedbackReferenceTables atlas c terminalWidth F h (blocks.block 0).ε
      (allQuarticOrders blocks depth 0) :=
    Endpoint.native_feedback_hessian_of_position atlas c terminalWidth F smooth spec.2.1.le
      (blocks.block 0).ε_pos.le extra (data.firstTable c).1 (data.feedback.1 c)
  have prepared : FeedbackPricedSourcePreparation atlas blocks (allQuarticOrders blocks depth) g F αt
      c terminalWidth narrow K fee analytic (fun r ↦ (sampling r).β) hα guard hg L₀ α₀ := by
    obtain ⟨budget,under,atZero,same,reference,order⟩ :=
      refinement.at_quartic_order ((Nat.le_succ _).trans extra)
    have reader : EndpointCorrectionOrderReader atlas blocks (allQuarticOrders blocks depth)
        c terminalWidth narrow g F αt L₀ α₀ h budget guard hg := order
    obtain ⟨rowPrice,nonneg,measured⟩ := exists_measured_installed_reference_rows atlas blocks.block
      c terminalWidth F smooth spec.1.le spec.2.1.le
    refine ⟨budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,?_⟩
    intro weights
    obtain ⟨_,_,entered,_⟩ := entrances c
    have entered' : BlockEntrance (PhysicalIterationStandard atlas c terminalWidth narrow blocks.block g F
        ((terminalWidth : ℝ)*αt)) PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c terminalWidth)
        0 (finiteExitCap atlas blocks budget guard hg) guard 0 (PhysicalIterationState.first h spec.1 spec.2.1) := by
      refine ⟨entered.1,entered.2.1,entered.2.2.1,?_,entered.2.2.2.2⟩
      rw [finiteExitCap_congr_at atlas blocks budget analytic guard hg 0 atZero]
      exact entered.2.2.2.1
    have use := ((exists_uniform_waveform_priced_evaluator g g atlas hA).choose_spec.2
      (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose_spec.2.2.2
      K fee blocks ticket.1.prices (fun r c' e he i y hy ↦
        (ticket.2 r c' e he i y hy).lower_grade (by unfold quarticFeedbackOrder; omega))
    have recorded := use guard hg within budget (fun r ↦ (sampling r).β) (fun r ↦ (under r).1)
      (fun r ↦ (sampling r).beta_pos.le) (fun r ↦ (sampling r).fine_width) F smooth c terminalWidth narrow
      αt hμ hμ₁ h spec.1 spec.2.1 entered' margin weights
    obtain ⟨H,W,prices,moves,witness⟩ := RecordedWeightResult.packetSeries atlas c terminalWidth narrow
      blocks.block g F recorded
    refine ⟨H,W,?_,moves,witness⟩
    intro r
    exact ⟨reader.on_run (β:=fun r ↦ (sampling r).β) (hp:=spec.1) (hsmall:=spec.2.1) H r,
      reference.full_on_weight_run (hs:=narrow) (g:=g) (σ:=(terminalWidth : ℝ)*αt)
        (β:=fun r ↦ (sampling r).β) (hp:=spec.1) (hsmall:=spec.2.1) measured H r,prices r⟩
  exact uniformFeedbackPricedContinuation_of_preparation prepared hessian

local notation:max "NativePricedExitAt" saved:arg slopePos:arg slopeBound:arg outcome:arg =>
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    let h := installedQuarticAmplitude atlas blocks analytic guard hg
    let spec := installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
    let depth := nativeGridFeedbackDepth n
    let F := Fout
    ∃ I : FiniteInstallationTo g (fun x ↦ s • height x) (criticalHeightReadout n h₇) F (cb/2) (db/4),
      2 ≤ I.K ∧ ∀ c : «ι» → Model, ∃ narrow : (terminalWidth : ℝ) ≤ 1,
      ∃ (budget : ℕ → ℝ) (rowPrice : ℝ), (∀ r, 0 < budget r ∧ budget r ≤ analytic r) ∧
        budget 0 = analytic 0 ∧ installedQuarticAmplitude atlas blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
        EndpointReferenceTable atlas blocks c terminalWidth F budget guard hg ∧
        InstalledReferenceRows atlas blocks.block c terminalWidth F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
        EndpointCorrectionOrderReader atlas blocks (allQuarticOrders blocks depth) c terminalWidth narrow
          g F αt L₀ α₀ h budget guard hg ∧
        FeedbackReferenceTables atlas c terminalWidth F h (blocks.block 0).ε (allQuarticOrders blocks depth 0) ∧
        outcome
          (ReachedPaidFeedbackStages (κ:=κ) atlas blocks depth g F (saved).installedHeight.1 αt slopePos slopeBound
          c terminalWidth narrow K fee budget sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)
          (ReachedFeedbackComponents (κ:=κ) atlas blocks depth g F (saved).installedHeight.1 αt slopePos slopeBound
          c terminalWidth narrow K fee budget sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)
          (UniformFeedbackPhysicalSeries atlas blocks (allQuarticOrders blocks depth) g F αt c terminalWidth narrow
            K fee budget (fun r ↦ (sampling r).β) guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice)

/-- The component and paid-stage producers may be evaluated at the very same
displayed budget, measured reference and original first amplitude. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_components :
    NativePricedExitAt data hμ hμ₁ (fun P C R : Prop ↦ (P → R) ∧ (C → R)) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd h spec depth F
  obtain ⟨I,length,ready⟩ := Endpoint.absoluteEndpoint_native_priced_continuation
    (K:=K) (fee:=fee) (data:=data) (ticket:=ticket) (requestedJ:=requestedJ) (hA:=hA)
    (hcb:=hcb) (hdb:=hdb) (within:=within) (hμ:=hμ) (hμ₁:=hμ₁) (sampling:=sampling) hd
  refine ⟨I,length,?_⟩
  intro c
  obtain ⟨narrow,installed⟩ := ready c
  obtain ⟨budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,hessian,run⟩ := installed
  refine ⟨narrow,budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,?_,?_,?_⟩
  · rw [← same]
    exact hessian
  · intro stages
    exact run (finiteFeedbackPricedQuarticProvider_of_paid_stages (κ:=κ) (sampling:=sampling) stages)
  · intro components
    exact run (finiteFeedbackPricedQuarticProvider_of_components (κ:=κ) (sampling:=sampling) components)

/-- Execute the paid stages on the tail exposed by the native installation. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_paid_stages :
    NativePricedExitAt data hμ hμ₁ (fun P _ R : Prop ↦ P → R) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hd h spec depth F
  obtain ⟨I,length,ready⟩ := Endpoint.absoluteEndpoint_native_components (κ:=κ)
    (K:=K) (fee:=fee) (data:=data) (ticket:=ticket) (requestedJ:=requestedJ) (hA:=hA)
    (hcb:=hcb) (hdb:=hdb) (within:=within) (hμ:=hμ) (hμ₁:=hμ₁) (sampling:=sampling) hd
  refine ⟨I,length,?_⟩
  intro c
  obtain ⟨narrow,budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,hessian,run,_⟩ := ready c
  exact ⟨narrow,budget,rowPrice,under,atZero,same,nonneg,reference,measured,reader,hessian,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_continuation
#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_components
#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_paid_stages

omit data hμ hμ₁

/-- The final receipt of the grouped history is
`(native_installed_stage_data … ∧ spent) ∧ NativeInstalledEndpointData …`.
Read the slope bounds and the height of the same terminal map from that receipt.
The chart index is allowed to be the grouped atlas's own `Tg.ids`. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_selected_components
    {spent : Prop}
    (selected :
      (((terminalWidth : ℝ) ≤ 1 ∧ 0 < αt ∧ αt ≤ 1 ∧
          ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout ∧
          ∀ i, ∀ z ∈ tsupport (atlas.cutoff i), ‖chartHistoryTensor g αt Fout (atlas.chart i) z‖ ≤
            installedQuarticAmplitude atlas blocks analytic guard hg) ∧ spent) ∧ NativeSelectedEndpointData) :
    NativePricedExitAt (selected.2) (selected.1.1.2.1) (selected.1.1.2.2.1)
      (fun P C R : Prop ↦ (P → R) ∧ (C → R)) :=
  Endpoint.absoluteEndpoint_native_components (κ:=κ) (K:=K) (fee:=fee) (data:=selected.2)
    (ticket:=ticket) (requestedJ:=requestedJ) (hA:=hA) (hcb:=hcb) (hdb:=hdb) (within:=within)
    (hμ:=selected.1.1.2.1) (hμ₁:=selected.1.1.2.2.1) (sampling:=sampling)

omit ticket within

/-- Specialize the guard continuation of the grouped native history before
it elects blocks or allowances. Its remaining installation program is
returned for precisely these blocks, allowance and guard. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_guard
    (radius : ℝ) (hradius : 0 < radius)
    {remaining : (guard : ℝ) → 0 < guard → PhysicalTransferBlocks atlas → (mc : ℝ) → 0 < mc → Prop}
    (atGuard : ∀ guard : ℝ, ∀ hg : 0 < guard, guard ≤ radius →
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ blocks : PhysicalTransferBlocks atlas,
        (ObservedQuarticBlockPrices blocks comparison velocity ∧ ∀ r,
          CorrectionSourceObservation atlas (blocks.block r)
            (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
        ∃ mc : ℝ, ∃ mcPos : 0 < mc, WeightMetricAllowance g atlas mc ∧ remaining guard hg blocks mc mcPos) :
    let reserve := (exists_uniform_waveform_priced_evaluator g g atlas hA).choose_spec.2
      (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)
    let guard := min radius reserve.choose
    let hg := lt_min hradius reserve.choose_spec.1
    guard ≤ reserve.choose ∧ ∃ blocks : PhysicalTransferBlocks atlas,
      (ObservedQuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
        (fun r ↦ quarticBlockVelocityPrice (K r)) ∧ ∀ r,
          CorrectionSourceObservation atlas (blocks.block r)
            (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      ∃ mc : ℝ, ∃ mcPos : 0 < mc, WeightMetricAllowance g atlas mc ∧ remaining guard hg blocks mc mcPos := by
  intro reserve guard hg
  exact ⟨min_le_right _ _, atGuard guard hg (min_le_left _ _) _ _⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_selected_components
#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_native_priced_guard

section GroupedInstallation

open SignedPencils SignedPencils.P03 SignedPencils.P04 Correction.IntegerCarriers
open Installation.FirstJetClass Installation.PolarGap Installation.TerminalShapeBudget CriticalEmbedding.NewBatch09
open GlobalEmbedding.Upgrade GlobalEmbedding.NormalPolar SignedPencilScratch
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "Rnormal" => Fin ((2*n-1)-n)

/-- The original room charts and all of their performed updates, priced on
the domains covering the funded partition. The slope and terminal map are
the ones used to construct each smoothed comparison. -/
def _root_.CriticalEmbedding.Endpoint.FundedUpdatedRoomRows
    {idx : Type*} [Fintype idx] (ag : BufferedScalarAtlas idx n M)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (jg : S ≃ₗ[ℝ] SymmetricSquare Model) (q : ℕ)
    (F : M → CriticalEmbedding.E (criticalDim n)) (e : Installation.FiniteInstallationFamily.Scale) (μ guard B : ℝ) : Prop :=
  ∃ (rooms : Finset M) (chart : ↥rooms → idx)
    (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
    (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
    ∀ (mOrd : ℕ) (c : idx → Model) (l : ↥rooms),
      let i := chart l
      let ep := ag.nativeCharts c e i
      let f₀ := nativeReferenceMap ag c e F i
      ∃ (old : Endpoint.NormalMeanChart S q F ep ((e:ℝ)*μ))
        (ef : Model → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E (criticalDim n))
        (gainF : Model → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
        old.support = ep '' tsupport (part l) ∧ old.stress = jg ∧
        old.frame = (fun z ↦ (ef z).comp (gainF z)) ∧
        old.row = physicalMaterialShapeRow jg μ f₀ ef gainF ∧
        ∀ (state : PhysicalIterationState (n:=n) (M:=M)), ‖state.low ag c e‖ ≤ guard →
        ∀ β : ℝ, 0 < β → β ≤ 1 → 2*β ≤ ag.radius → ∀ D₀ : SymmetricTensorSection (I:=IM) (M:=M),
        let pair := smoothedCorrectionPair mOrd ((e:ℝ)*β) ag.part ag.chart ag.cutoff state.position D₀
        let Fbar := installedPosition F pair.1 ((e:ℝ)*μ)
        let fbar := nativeReferenceMap ag c e Fbar i
        let moved := carrierTransportedFrame f₀ fbar ef
        ∃ upd : Endpoint.NormalMeanChart S q Fbar ep ((e:ℝ)*μ),
          upd.domain = old.domain ∧ upd.support = old.support ∧ upd.metric = old.metric ∧
          upd.stress = old.stress ∧ upd.frame = (fun z ↦ (moved z).comp (gainF z)) ∧
          upd.row = physicalMaterialShapeRow jg μ fbar moved gainF ∧ ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ B

/-- Evaluate a retained receipt on the same terminal map and the same run. -/
def _root_.CriticalEmbedding.Endpoint.NativePricedComponentRunWith
    {idx : Type*} [Fintype idx] (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (chord gap L₀ α₀ guard : ℝ) (hg : 0 < guard)
    (labels : Type*) [DecidableEq labels] (velocity errorFee : ℕ → Fin 4 → ℝ≥0)
    (sampling : (r : ℕ) → PhysicalFeedbackParameters n r)
    (retain : (M → CriticalEmbedding.E (criticalDim n)) → Installation.FiniteInstallationFamily.Scale → ℝ → Prop → Prop) : Prop :=
  ∃ blocks : PhysicalTransferBlocks ag,
      (ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice
        (Convergence.Checks.outputGrade (blockExponent (r+1))) (velocity r) (errorFee r)) (fun r ↦ quarticBlockVelocityPrice (velocity r)) ∧
        ∀ r, CorrectionSourceObservation ag (blocks.block r)
          (quarticFeedbackOrder (blocks.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
    ∃ (mc : ℝ) (mcPos : 0 < mc), WeightMetricAllowance g ag mc ∧ ∀ request : ℕ → ℝ, ∀ req : ∀ j, 0 < request j,
      let analytic := weightInitialAllowance request mc
      let h := installedQuarticAmplitude ag blocks analytic guard hg
      let spec := installedQuarticAmplitude_spec ag blocks analytic (weightInitialAllowance_pos req mcPos) guard hg
      let depth := nativeGridFeedbackDepth n
      ∃ (F : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
        (e : Installation.FiniteInstallationFamily.Scale) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
        (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) F (chord/2) (gap/4)),
        2 ≤ I.K ∧ retain F e μ (∀ c : idx → Model, ∃ narrow : (e:ℝ) ≤ 1, ∃ (budget : ℕ → ℝ) (rowPrice : ℝ),
          (∀ r, 0 < budget r ∧ budget r ≤ analytic r) ∧ budget 0 = analytic 0 ∧
          installedQuarticAmplitude ag blocks budget guard hg = h ∧ 0 ≤ rowPrice ∧
          EndpointReferenceTable ag blocks c e F budget guard hg ∧
          InstalledReferenceRows ag blocks.block c e F h (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) ∧
          EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c e narrow g F μ L₀ α₀ h budget guard hg ∧
          FeedbackReferenceTables ag c e F h (blocks.block 0).ε (allQuarticOrders blocks depth 0) ∧
          (ReachedFeedbackComponents (κ:=labels) ag blocks depth g F smooth μ hμ hμ₁ c e narrow velocity errorFee budget
            sampling guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice →
            UniformFeedbackPhysicalSeries ag blocks (allQuarticOrders blocks depth) g F μ c e narrow velocity errorFee budget
              (fun r ↦ (sampling r).β) guard hg h spec.1 spec.2.1 L₀ α₀ rowPrice))

/-- The native blocks, concrete terminal installation and reached component
consumer bought by the four prices on an already elected atlas and guard. -/
abbrev _root_.CriticalEmbedding.Endpoint.NativePricedComponentRun
    {idx : Type*} [Fintype idx] (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (chord gap L₀ α₀ guard : ℝ) (hg : 0 < guard)
    (labels : Type*) [DecidableEq labels] (velocity errorFee : ℕ → Fin 4 → ℝ≥0)
    (sampling : (r : ℕ) → PhysicalFeedbackParameters n r) : Prop :=
  Endpoint.NativePricedComponentRunWith ag g h7 heightMap chord gap L₀ α₀ guard hg labels velocity errorFee
    sampling (fun _ _ _ run ↦ run)

local notation:max "GroupedNativeComponentExitBy" inventory:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg buy:arg =>
    ∃ (Tg : NativeCompactMarkAtlas (inventory).atlas n lowerₚ upperₚ)
      (ag : BufferedScalarAtlas Tg.ids n M) (unitCut : ∀ i y, |ag.cutoff i y| ≤ 1),
    ∃ (L₀ α₀ guard : ℝ) (hg : 0 < guard), 0 < L₀ ∧ 0 < α₀ ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
        (criticalHeightReadout n dimBound) (half_pos (bounds).1) (half_pos (bounds).2.1)).choose ∧
    buy (fun (K fee : ℕ → Fin 4 → ℝ≥0) (schedule : (r : ℕ) → PhysicalFeedbackParameters n r) ↦
      Endpoint.NativePricedComponentRun ag g dimBound protectedHeight chord gap L₀ α₀ guard hg κ K fee schedule)

local notation:max "GroupedNativeComponentExitAt" inventory:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg =>
  GroupedNativeComponentExitBy inventory dimBound protectedHeight chord gap bounds
    (fun (run : (ℕ → Fin 4 → ℝ≥0) → (ℕ → Fin 4 → ℝ≥0) → ((r : ℕ) → PhysicalFeedbackParameters n r) → Prop) ↦ run K fee sampling)

local notation:max "GroupedNativeAllPrices" inventory:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg =>
  GroupedNativeComponentExitBy inventory dimBound protectedHeight chord gap bounds
    (fun (run : (ℕ → Fin 4 → ℝ≥0) → (ℕ → Fin 4 → ℝ≥0) → ((r : ℕ) → PhysicalFeedbackParameters n r) → Prop) ↦ ∀ K fee, run K fee sampling)

local notation:max "GroupedNativeAllSchedules" inventory:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg =>
  GroupedNativeComponentExitBy inventory dimBound protectedHeight chord gap bounds
    (fun (run : (ℕ → Fin 4 → ℝ≥0) → (ℕ → Fin 4 → ℝ≥0) → ((r : ℕ) → PhysicalFeedbackParameters n r) → Prop) ↦ ∀ K fee schedule, run K fee schedule)

local notation:max "GroupedNativeComponentExit" inventory:arg bounds:arg =>
  GroupedNativeComponentExitAt inventory h₇ (fun x ↦ s • height x) cb db bounds

local notation:max "GroupedFundedRowSchedulesAt" inventory:arg basis:arg dimBound:arg protectedHeight:arg chord:arg gap:arg bounds:arg =>
    ∃ (Tg : NativeCompactMarkAtlas (inventory).atlas n lowerₚ upperₚ)
      (ag : BufferedScalarAtlas Tg.ids n M) (unitCut : ∀ i y, |ag.cutoff i y| ≤ 1),
    ∃ (L₀ α₀ guard : ℝ) (hg : 0 < guard), 0 < L₀ ∧ 0 < α₀ ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
        (criticalHeightReadout n dimBound) (half_pos (bounds).1) (half_pos (bounds).2.1)).choose ∧
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ K fee schedule,
        Endpoint.NativePricedComponentRunWith ag g dimBound protectedHeight chord gap L₀ α₀ guard hg κ K fee schedule
          (fun F e μ run ↦ Endpoint.FundedUpdatedRoomRows ag (NativeStress.coordinateEquiv basis).toLinearEquiv.symm
            (Fintype.card (Fin (inventory).beforePulse ⊕ (Unit ⊕ Rnormal))) F e μ guard B₀ ∧ run)

local notation:max "GroupedFundedRowSchedules" inventory:arg basis:arg bounds:arg =>
  GroupedFundedRowSchedulesAt inventory basis h₇ (fun x ↦ s • height x) cb db bounds

private theorem specialize_grouped_native_schedule
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db)
    (late : GroupedNativeAllSchedules «D» h₇ (fun x ↦ s • height x) cb db margins) :
    GroupedNativeAllPrices «D» h₇ (fun x ↦ s • height x) cb db margins := by
  obtain ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,buy⟩ := late
  exact ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,fun K fee ↦ buy K fee sampling⟩

private theorem specialize_grouped_native_prices
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db)
    (late : GroupedNativeAllPrices «D» h₇ (fun x ↦ s • height x) cb db margins) :
    GroupedNativeComponentExit «D» margins := by
  obtain ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,buy⟩ := late
  exact ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,buy K fee⟩

include rawSmooth hh requestedJ in
/-- The grouped sectors supply their own unit cutoff and physical readers.
At a common reserve the grouped installation elects the priced blocks, then
realizes every requested allowance on a single terminal map. Its four
component weights enter the series at the displayed measured budget. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_row_price
    (b : Module.Basis (Fin n) ℝ Model)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : endpointRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (rankWindow : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x=1})
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | χ i x=1} ∧ tsupport (χ i) ⊆ interior {x | ds i x=1})
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ upper : ℝ, 0 < upper ∧ ∀ ε ∈ Ioc 0 upper,
      WholePaymentFirsts «D» z m raw sf d ds C code ψ ε (solvedScalarFamily (CriticalEmbedding.Endpoint.nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) →
      SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε →
      GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields →
      BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm →
    GroupedFundedRowSchedules «D» b margins := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨upper,scoreFloor,posUpper,_,atMaterial⟩ :=
    Installation.GroupedTerminalMarkAtlas.exists_grouped_registered_window_with_physical_readers
      (Reg:=Register n) (Lab:=Fin (4*n)) (Donor:=Fin bCount) (Copy:=Fin 2)
      (S:=StressCoordinateModel n) (F:=CriticalEmbedding.E (criticalDim n))
      (q₁:=n) (m₁:=n) (s₁:=n) (v₁:=n) (d₁:=n) (p₁:=n)
      («D»:=«D») (raw:=raw) (z:=z) (b:=b) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
      (δ:=δ) (C:=C) (code:=code) (lo:=lowerₚ) (hi:=upperₚ) (f:=f) (hr:=rawSmooth)
      (bandOrdered:=orderₚ) (hlarge:=hlarge) (hN:=by change 2*n-1=n+(n-1); omega)
      (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
      (metric:=g) (hw:=rankWindow) (hf:=refSmooth) (hinj:=refImm)
  refine ⟨upper,posUpper,?_⟩
  intro ε hε firsts solved debits program
  obtain ⟨_,baseRows,centG,groups,Tg,H₀,_,_,anchors,_,terms,ag,pad,frame,unitCut,frameSmooth,geom,sectors,_⟩ :=
    atMaterial ε hε
  let names := (Fintype.equivFin (Fin bCount ⊕ (Unit ⊕ Rnormal))).symm
  let preordered := max requestedJ (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
  have installed := native_grouped_cell_book_and_funded_history_with_entrance (b:=b)
    (GReg:=Register n) (GLab:=Fin (4*n)) (GDon:=Fin bCount) (GCopy:=Fin 2)
    (GS:=StressCoordinateModel n) (GF:=CriticalEmbedding.E (criticalDim n))
    (q₁:=n) (m₁:=n) (s₁:=n) (v₁:=n) (d₁:=n) (p₁:=n)
    (names:=names) (refSmooth:=refSmooth) (refImm:=refImm) (Tg:=Tg) (ag:=ag)
    (jg:=(NativeStress.coordinateEquiv b).toLinearEquiv.symm)
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (hlarge:=hlarge) (sw:=sw) (choices:=choices) (K₀:=K₀) (O₀:=O₀) (dw:=dw) (sites:=sites)
    (H₀:=H₀) (primal:=fun _ ↦ b) (terms:=terms (fun _ ↦ b)) (baseRows:=baseRows) (centG:=centG) (anchors:=anchors)
    (chartDesc:=fun i ↦ (geom i).1)
    (sectors:=fun i x hx v ↦ by
      obtain ⟨j,hj,chart,_,_,inside⟩ := sectors i x hx v
      exact ⟨j,hj,chart,inside⟩)
    (ord:=fun _ ↦ names) (frame:=fun i ↦ frame i.val.1) (frameOn:=fun i ↦ frameSmooth i.val.1)
    (padM:=pad) (compactPad:=fun i ↦ (geom i).2.1) (inChartPad:=fun i ↦ (geom i).2.2.2.1)
    (seenPad:=fun i z hz ↦ interior_subset ((geom i).2.2.1 (Or.inl hz)))
    (requestedJ:=preordered) (gain:=1) (gainTol:=1) (hGain:=zero_lt_one) (unitCut:=unitCut)
    (regular:=regular) (ranged:=ranged) (hsf:=hsf) (hds:=hds) (hd:=hd) (outer:=outer)
    (layer:=layer) (firsts:=(@firsts)) (hn:=hn) (hz:=hz) (solved:=solved) (debits:=debits) (program:=program) (saveNormal:=false)
  obtain ⟨_,_,_,_,Lbook,aBook,rBase,_,haBook,hrBase,hrOne,lowBook,_,elect⟩ := installed
  obtain ⟨ep,V,B₁,_,_,_,_,_,sp,Bg,O,_,_,_,_,_,_,hΩ,equiv,_,r₀,_,pick⟩ := elect
  obtain ⟨q₀,_,p,_,_,_,_,_,nom,regOpen,ontoNom,_,_,_,_,_,_,_,_,_,atOrder⟩ :=
    pick (fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial)) Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨r₁,κ₁,cap₁,_,_,_,_,ids,patch,baseAt,subsetAt,_,_,bought,atCell⟩ := atOrder preordered
  obtain ⟨L₀,α₀,radius,hL₀,hα₀,hradius,_,radiusLow,atGuard⟩ := atCell
  obtain ⟨nominalPrice,hNom,normNom⟩ := endpoint_nominal_bound Tg.K nom Tg.compactK
    (fun i ↦ (regOpen i).continuousOn.mono (Tg.K_subset_smoothDomain i))
  let radii := bought.choose_spec.choose_spec.choose_spec.choose_spec
  let tol := min radii.choose radii.choose_spec.2.choose / 2
  have hTol : 0 ≤ tol := (half_pos (lt_min radii.choose_spec.1 radii.choose_spec.2.choose_spec.1)).le
  let reserve := (exists_uniform_waveform_priced_evaluator g g ag unitCut).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos margins.1) (half_pos margins.2.1)
  let guard := min radius reserve.choose
  have hg : 0 < guard := lt_min hradius reserve.choose_spec.1
  refine ⟨Tg,ag,unitCut,L₀,α₀,guard,hg,hL₀,hα₀,min_le_right _ _,nominalPrice+tol,add_nonneg hNom hTol,?_⟩
  intro K fee schedule
  obtain ⟨within,blocks,ticket,mc,mcPos,metric,atRequest⟩ :=
    Endpoint.absoluteEndpoint_native_priced_guard (K:=K) (fee:=fee) (g:=g) (h₇:=h₇)
      (hA:=unitCut) (hcb:=margins.1) (hdb:=margins.2.1) radius hradius atGuard
  refine ⟨blocks,ticket,mc,mcPos,metric,?_⟩
  intro request req analytic h spec depth
  obtain ⟨UG,RG,charge,posCharge,minimum,_,atStrength⟩ := atRequest request req
  obtain ⟨ax,_,initialPrice,_,B₀,low,hl,stages,_,col,_,fund,_,hist,fees,bill,_,τ,_,_,t,_,maxA,maxPos,price,_,atAmplitude⟩ :=
    atStrength minimum le_rfl
  let A := maxA/2
  obtain ⟨η,_,u,pl,sg,atCeiling⟩ := atAmplitude A ⟨half_pos maxPos,half_lt_self maxPos⟩
  obtain ⟨base,_,_,_,widths,pulse,e,_,_,_,_,doors,oldCap,_,starts,selected⟩ := atCeiling 1 zero_lt_one
  obtain ⟨I,length,ready⟩ := Endpoint.absoluteEndpoint_native_selected_components (κ:=κ)
    (place:=pl) (seed:=seed) (spray:=sp) (q:=p) (hh:=hh) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    (u:=u) (A:=A) (η:=η) (price:=price) (strength:=minimum) (ratios:=fun k ↦ prefixRatio t k.castSucc)
    (rp:=prefixRatio t (Fin.last bCount)) (rt:=totalRatio τ t)
    (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
    (atlas:=ag) (blocks:=blocks) (analytic:=analytic) (hα:=weightInitialAllowance_pos req mcPos)
    (guard:=guard) (hg:=hg) (L₀:=L₀) (α₀:=α₀)
    (K:=K) (fee:=fee) (requestedJ:=requestedJ) (hA:=unitCut) (hcb:=margins.1) (hdb:=margins.2.1)
    (sampling:=schedule) (ticket:=ticket) (within:=within) selected hdist
  refine ⟨_,selected.2.installedHeight.1,e,_,selected.1.1.2.1,selected.1.1.2.2.1,I,length,?_,?_⟩
  · obtain ⟨joint,history⟩ := endpoint_joint_history selected.1.2
    obtain ⟨part,sub,sums,atRoom⟩ := history
    refine ⟨RG.centers,(fun l ↦ RG.chart l.val),part,sums,?_,?_⟩
    · intro l x hx
      exact (sub.1 l hx).1
    intro mOrd c l i ep f₀
    obtain ⟨_,_,_,atForce⟩ := atRoom mOrd 0 c l
    obtain ⟨old,_,_,_,_,inV,hSupport,hStress,_,_,_,hFrame,hRow,_,_,_,_,_,_,_,updates⟩ :=
      atForce (fun _ ↦ 0) contDiffOn_const
    refine ⟨old,_,_,hSupport,hStress,hFrame,hRow,?_⟩
    intro state low β hβ unitβ small D₀ pair Fbar fbar moved
    obtain ⟨upd,inUpd,toOld,sSupport,sStress,sMetric,_,_,sFrame,sRow,atX⟩ :=
      updates state ((low.trans (min_le_left _ _)).trans radiusLow) β hβ unitβ small D₀
    refine ⟨upd,toOld.antisymm (inV.trans inUpd),sSupport,sMetric,sStress,sFrame,sRow,?_⟩
    intro x hx
    have inRoom := inV (toOld hx)
    obtain ⟨gi,key,lift,_,_,_,_,_,inK,_,_,_,_,_,_,fit,_,whole⟩ :=
      ((atX x inRoom).2.2 (le_max_left 1 preordered)).2
    refine endpoint_row_price (a:=upd.row x) hNom hTol (normNom gi key inK)
      (fit tol tol (le_min joint joint)).1 ?_
    intro v
    rw [(whole x inRoom).2.1 v, LinearIsometryEquiv.norm_map]
  intro c
  obtain ⟨narrow,budget,rowPrice,under,zero,same,nonneg,reference,measured,reader,hessian,_,run⟩ := ready c
  exact ⟨narrow,budget,rowPrice,under,zero,same,nonneg,reference,measured,reader,hessian,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_row_price

include rawSmooth hh requestedJ in
/-- Project the component run from the same installation used to price the updated rows. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_schedules
    (b : Module.Basis (Fin n) ℝ Model)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : endpointRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (rankWindow : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x=1})
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | χ i x=1} ∧ tsupport (χ i) ⊆ interior {x | ds i x=1})
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ upper : ℝ, 0 < upper ∧ ∀ ε ∈ Ioc 0 upper,
      WholePaymentFirsts «D» z m raw sf d ds C code ψ ε (solvedScalarFamily (CriticalEmbedding.Endpoint.nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) →
      SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε →
      GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields →
      BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm →
    GroupedNativeAllSchedules «D» h₇ (fun x ↦ s • height x) cb db margins := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨upper,positive,atMaterial⟩ := Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_row_price (κ:=κ)
    (requestedJ:=requestedJ) (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (g₀:=g₀) (g:=g) (lim:=lim) (weak:=weak) (fields:=fields)
    b hlarge sw choices K₀ O₀ dw sites rankWindow refSmooth refImm regular ranged hsf hds hd outer layer hn hz margins hdist
  refine ⟨upper,positive,?_⟩
  intro ε hε firsts solved debits program
  obtain ⟨Tg,ag,unitCut,L₀,α₀,guard,hg,hL,hα,within,B₀,hB,buy⟩ := atMaterial ε hε (@firsts) solved debits program
  refine ⟨Tg,ag,unitCut,L₀,α₀,guard,hg,hL,hα,within,?_⟩
  intro K fee sampling
  obtain ⟨blocks,ticket,mc,mcPos,allowance,perform⟩ := buy K fee sampling
  refine ⟨blocks,ticket,mc,mcPos,allowance,?_⟩
  intro request req analytic h spec depth
  obtain ⟨F,smooth,e,μ,hμ,unit,I,length,_,run⟩ := perform request req
  exact ⟨F,smooth,e,μ,hμ,unit,I,length,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_schedules

include rawSmooth hh requestedJ in
/-- Keep all four prices free on the elected atlas for a previously specified sampling schedule. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_prices
    (b : Module.Basis (Fin n) ℝ Model)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : endpointRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (rankWindow : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x=1})
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | χ i x=1} ∧ tsupport (χ i) ⊆ interior {x | ds i x=1})
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ upper : ℝ, 0 < upper ∧ ∀ ε ∈ Ioc 0 upper,
      WholePaymentFirsts «D» z m raw sf d ds C code ψ ε (solvedScalarFamily (CriticalEmbedding.Endpoint.nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) →
      SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε →
      GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields →
      BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm →
    GroupedNativeAllPrices «D» h₇ (fun x ↦ s • height x) cb db margins := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨upper,positive,atMaterial⟩ := Endpoint.absoluteEndpoint_grouped_native_atlas_schedules (κ:=κ)
    (requestedJ:=requestedJ) (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (g₀:=g₀) (g:=g) (lim:=lim) (weak:=weak) (fields:=fields)
    b hlarge sw choices K₀ O₀ dw sites rankWindow refSmooth refImm regular ranged hsf hds hd outer layer hn hz margins hdist
  refine ⟨upper,positive,?_⟩
  intro ε hε firsts solved debits program
  exact specialize_grouped_native_schedule (κ:=κ) (sampling:=sampling) margins
    (atMaterial ε hε (@firsts) solved debits program)

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_atlas_prices

include rawSmooth hh requestedJ in
/-- Specialize the tariffs of the actual grouped atlas to the supplied four-slot prices. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_components
    (b : Module.Basis (Fin n) ℝ Model)
    (hlarge : exactNativeGroupThreshold ≤ n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : endpointRetainedSite → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (rankWindow : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i, range (χ i) ⊆ Icc 0 1)
    (hsf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i, tsupport (d i) ⊆ interior {x | ds i x=1})
    (layer : ∀ i, tsupport (d i) ⊆ interior {x | χ i x=1} ∧ tsupport (χ i) ⊆ interior {x | ds i x=1})
    (hn : 100 ≤ n) (hz : z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    ∃ upper : ℝ, 0 < upper ∧ ∀ ε ∈ Ioc 0 upper,
      WholePaymentFirsts «D» z m raw sf d ds C code ψ ε (solvedScalarFamily (CriticalEmbedding.Endpoint.nativeMeasuring «D») ds
        (fun x i => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε) →
      SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε →
      GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields →
      BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields refImm →
    GroupedNativeComponentExit «D» margins := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨upper,positive,atMaterial⟩ := Endpoint.absoluteEndpoint_grouped_native_atlas_prices (κ:=κ)
    (requestedJ:=requestedJ) (sampling:=sampling) (seed:=seed) (hh:=hh) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (g₀:=g₀) (g:=g) (lim:=lim) (weak:=weak) (fields:=fields)
    b hlarge sw choices K₀ O₀ dw sites rankWindow refSmooth refImm regular ranged hsf hds hd outer layer hn hz margins hdist
  refine ⟨upper,positive,?_⟩
  intro ε hε firsts solved debits program
  exact specialize_grouped_native_prices (K:=K) (fee:=fee) (κ:=κ) (sampling:=sampling) margins
    (atMaterial ε hε (@firsts) solved debits program)

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_grouped_native_components

include hh requestedJ in
/-- The same integer candidate supplies the rank window and the copy-first
payment. Elect its pulse only after the grouped readers announce their upper
bound, and pass the resulting program and debit prices to that installation. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_schedules_with_row_price
    (hlarge : exactNativeGroupThreshold ≤ n) (b : Module.Basis (Fin n) ℝ Model)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim refImm)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    GroupedFundedRowSchedules «D» b margins := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  let raw' := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  have smoothRaw (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  let baseCoords : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ ↦ 1),initialMasterChoices n)
  obtain ⟨ρ,_,sf,_,θ,hθ,sw,_,prog,tubes,_,core,outerSet,d,ds,dw,sites,copies,χ,inner,layer,_,
    code,_,_,pick⟩ := fiber
  obtain ⟨z,m,_,candidate,main,_,_,coupled,_,_⟩ :=
    pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have window := NativeMainlineWindow.basic «D» raw' z m ρ sf θ d ds b g lowerₚ upperₚ 1 C code main
  obtain ⟨upper,positive,install⟩ := Endpoint.absoluteEndpoint_grouped_native_atlas_schedules_with_row_price (κ:=κ)
    (requestedJ:=requestedJ)
    (seed:=seed) (hh:=hh) (rawSmooth:=smoothRaw) (core:=core) (copies:=copies)
    (g₀:=g₀) (g:=g) (lim:=lim) (weak:=weak) (fields:=fields)
    (b:=b) (hlarge:=hlarge) (sw:=sw) (choices:=baseCoords) (K₀:=core) (O₀:=outerSet) (dw:=dw)
    (sites:=sites) (rankWindow:=window) (refSmooth:=refSmooth) (refImm:=refImm)
    (regular:=fun i ↦ (inner i).1) (ranged:=fun i ↦ (inner i).2) (hsf:=prog.switch_smooth)
    (hds:=sites.layout.selector_smooth) (hd:=sites.layout.donor_smooth) (outer:=sites.layout.selector_plateau)
    (layer:=layer) (hn:=hn) (hz:=hz) (margins:=margins) hdist
  have buy := original_copy_firsts_and_election.{_,0,0} «D» z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
    baseCoords dw lowerₚ upperₚ 1 sites tubes (library.1 θ hθ) code C candidate copies coupled
  obtain ⟨ε,hε,⟨solved,_,program,debits⟩,firsts⟩ := buy upper positive
  exact install ε ⟨hε.1,hε.2.le⟩ (@firsts) solved debits program

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_schedules_with_row_price

include hh requestedJ in
/-- Forget only the row estimate when the consumer asks for the series. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_schedules
    (hlarge : exactNativeGroupThreshold ≤ n) (b : Module.Basis (Fin n) ℝ Model)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim refImm)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    GroupedNativeAllSchedules «D» h₇ (fun x ↦ s • height x) cb db margins := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  obtain ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,_,_,buy⟩ :=
    Endpoint.absoluteEndpoint_buffered_fiber_atlas_schedules_with_row_price (κ:=κ) (requestedJ:=requestedJ)
      (hh:=hh) (seed:=seed) (C:=C) (g:=g) (g₀:=g₀) (weight:=weight) (weak:=weak) (fields:=fields)
      hlarge b refSmooth refImm r Nmin f₀ hf₀ t old bank library w region fiber margins hdist
  refine ⟨Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,?_⟩
  intro K fee sampling
  obtain ⟨blocks,ticket,mc,mcPos,allowance,perform⟩ := buy K fee sampling
  refine ⟨blocks,ticket,mc,mcPos,allowance,?_⟩
  intro request req analytic h spec depth
  obtain ⟨F,smooth,e,μ,hμ,unit,I,length,_,run⟩ := perform request req
  exact ⟨F,smooth,e,μ,hμ,unit,I,length,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_schedules

include hh requestedJ in
/-- Keep all four prices free on the elected atlas for a previously specified sampling schedule. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_prices
    (hlarge : exactNativeGroupThreshold ≤ n) (b : Module.Basis (Fin n) ℝ Model)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim refImm)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    GroupedNativeAllPrices «D» h₇ (fun x ↦ s • height x) cb db margins := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  apply specialize_grouped_native_schedule (κ:=κ) (sampling:=sampling) margins
  exact Endpoint.absoluteEndpoint_buffered_fiber_atlas_schedules (κ:=κ) (requestedJ:=requestedJ)
    (hh:=hh) (seed:=seed) (C:=C) (g:=g) (g₀:=g₀) (weight:=weight) (weak:=weak) (fields:=fields)
    hlarge b refSmooth refImm r Nmin f₀ hf₀ t old bank library w region fiber margins hdist

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_atlas_prices

include hh requestedJ in
/-- Specialize the tariffs of the actual grouped atlas to the supplied four-slot prices. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_components
    (hlarge : exactNativeGroupThreshold ≤ n) (b : Module.Basis (Fin n) ℝ Model)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (library : BankCutoffLibrary (I:=IM) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (fiber : NamedBufferedGaussianGraphFiber «D» seed r Nmin f₀ t b g old bank w region C weight weak fields
      g₀ h₇ height s dist cb db lim refImm)
    (margins : Reference.Draft.heightMargins (fun x ↦ s • height x) dist cb db) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    dist = (fun x y : M ↦ (riemannianEDist IM x y).toReal) →
    GroupedNativeComponentExit «D» margins := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro hdist
  apply specialize_grouped_native_prices (K:=K) (fee:=fee) (κ:=κ) (sampling:=sampling) margins
  exact Endpoint.absoluteEndpoint_buffered_fiber_atlas_prices (κ:=κ) (sampling:=sampling) (requestedJ:=requestedJ)
    (hh:=hh) (seed:=seed) (C:=C) (g:=g) (g₀:=g₀) (weight:=weight) (weak:=weak) (fields:=fields)
    hlarge b refSmooth refImm r Nmin f₀ hf₀ t old bank library w region fiber margins hdist

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_buffered_fiber_components

include requestedJ in
/-- The closed source supplies the horizontal immersion and the exact C¹
realization of the reserved metric on the original prescribed manifold. The resulting smooth approximation
supplies the material and its full-measure code region for the grouped run. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos),
      ∃ b : Module.Basis (Fin n) ℝ Model,
        GroupedFundedRowSchedulesAt inventory b h7 (fun x ↦ scale • heightMap x) chord gap bounds := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hlarge : exactNativeGroupThreshold ≤ n := (le_max_left _ _).trans dimension
  have hg : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hg))
  obtain ⟨b₀,smoothHeight,_,scale,posScale,reserved,chord,gap,_,_,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg g (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let heightMap := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ heightMap :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ := Reference.exists_c1_reference (by omega) reserved
  obtain ⟨P,a,_,_,smooth,imm,_,_,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,r,_,hpos,inventory,_,C,_,_,old,_,bank,_,library,w,t,_,_,atRegion⟩ := material
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex
    (finCongr (show Module.finrank ℝ (CriticalEmbedding.E n) = n by simp [CriticalEmbedding.E]))
  refine ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,b,?_⟩
  exact Endpoint.absoluteEndpoint_buffered_fiber_atlas_schedules_with_row_price (κ:=κ)
    (requestedJ:=requestedJ) («D»:=inventory)
    (seed:=seed) (C:=C) (weight:=weight) (weak:=weak) (fields:=fields) (g:=g) (g₀:=reserved)
    (h₇:=h7) (height:=heightMap) (s:=scale) (dist:=distance) (cb:=chord) (db:=gap) (lim:=lim) (hh:=hh)
    (hlarge:=hlarge) (b:=b) (refSmooth:=smooth) (refImm:=imm) (r:=r) (Nmin:=fun _ ↦ 0)
    (f₀:=fun _ _ ↦ 0) (hf₀:=fun _ ↦ contMDiff_const) (t:=t) (old:=old) (bank:=bank)
    (library:=library) (w:=w) (region:=univ) (fiber:=atRegion univ room) (margins:=bounds) rfl

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price

include requestedJ in
/-- Keep the installed schedule on the original metric. The stronger result
above also records its basis and a row bound independent of the schedule. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos),
      GroupedNativeAllSchedules inventory h7 (fun x ↦ scale • heightMap x) chord gap bounds := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,_,Tg,ag,cut,L₀,α₀,
    guard,hg,hL,hα,within,_,_,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price
      (κ:=κ) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L₀,α₀,guard,hg,hL,hα,within,?_⟩
  intro K fee sampling
  obtain ⟨blocks,ticket,mc,mcPos,allowance,perform⟩ := buy K fee sampling
  refine ⟨blocks,ticket,mc,mcPos,allowance,?_⟩
  intro request req analytic h spec depth
  obtain ⟨F,smooth,e,μ,hμ,unit,I,length,_,run⟩ := perform request req
  exact ⟨F,smooth,e,μ,hμ,unit,I,length,run⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_schedules

include requestedJ in
/-- Keep all four prices free on the elected atlas for a previously specified sampling schedule. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_prices
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos),
      GroupedNativeAllPrices inventory h7 (fun x ↦ scale • heightMap x) chord gap bounds := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,late⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules (κ:=κ) (g:=g)
      (requestedJ:=requestedJ) dimension
  refine ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,?_⟩
  exact specialize_grouped_native_schedule (κ:=κ) (sampling:=sampling)
    («D»:=inventory) (h₇:=h7) (height:=heightMap) (s:=scale) bounds late

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_atlas_prices

include requestedJ in
/-- Specialize the tariffs of the actual grouped atlas to the supplied four-slot prices. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_components
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E Q) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap),
    ∃ (hpos : 0 < n) (inventory : NativeInventory IM M n hpos),
      GroupedNativeComponentExitAt inventory h7 (fun x ↦ scale • heightMap x) chord gap bounds := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,late⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_prices (κ:=κ) (g:=g) (sampling:=sampling)
      (requestedJ:=requestedJ) dimension
  refine ⟨h7,heightMap,scale,posScale,chord,gap,bounds,hpos,inventory,?_⟩
  exact specialize_grouped_native_prices (K:=K) (fee:=fee) (κ:=κ) (sampling:=sampling)
    («D»:=inventory) (h₇:=h7) (height:=heightMap) (s:=scale) bounds late

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_components

end GroupedInstallation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold IsManifold GlobalEmbedding.Offline GlobalEmbedding.Paper
  Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
  Installation.TerminalSampledShape CriticalEmbedding.NewBatch09 Correction.Phase1
open GlobalEmbedding.NormalPolar Correction.IntegerCarriers
open Installation.DonorGramJets (nativeScale)
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section FundedOriginalOperators

variable {n k q : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E k
local notation "Q" => CriticalEmbedding.E q

private theorem native_paid_linear {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℕ} {O Z : Set X}
    (op : IsOpen O) (sub : Z ⊆ O) (L : U →L[ℝ] V) {f : X → U} {C : ℝ}
    (paid : JetBudget J nativeScale O Z f C) :
    JetBudget J nativeScale O Z (L ∘ f) (‖L‖*C) := by
  refine ⟨L.contDiff.comp_contDiffOn paid.1,mul_nonneg (norm_nonneg _) paid.2.1,?_⟩
  intro i hi x hx
  have take := L.norm_iteratedFDeriv_comp_left (paid.1.contDiffAt (op.mem_nhds (sub hx)))
    (by exact_mod_cast hi : (i:ℕ∞ω) ≤ J)
  have paidNorm : ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
    simpa only [nativeScale,one_pow,one_mul] using paid.2.2 i hi x hx
  simpa only [nativeScale,one_pow,one_mul] using take.trans (mul_le_mul_of_nonneg_left paidNorm (norm_nonneg L))

/-- The measured terminal reader and the ordinary cutoff jets pay both
factors of the original frame. Multiplication by the actual held gain
undoes the reciprocal in the terminal synthesis operator. -/
theorem funded_terminal_frame_strength_jets (n k q J : ℕ) (C cut read : ℝ)
    (large : 1 ≤ C) (cutNN : 0 ≤ cut) (readNN : 0 ≤ read) :
    ∃ F₀ E₀ : ℝ, 0 ≤ F₀ ∧ 0 ≤ E₀ ∧
    ∀ {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy] {d : ℕ}
      (w : Window Reg Id Donor Copy n d k) (fr : OldFrame n k q), w.C = C →
      IsOpen w.domain → w.observations ⊆ w.domain → 0 < w.μ →
      (∀ i y, y ∈ w.domain → fr.kind i = .ordinary → 0 ≤ fr.cutoff i y ∧ fr.cutoff i y ≤ 1) →
      (∀ i, fr.kind i = .ordinary → JetBudget J nativeScale w.domain w.observations (fr.cutoff i) cut) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w fr) read →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierFrame w fr) F₀ ∧
        JetBudget J nativeScale w.domain w.observations (terminalHeldStrength fr w.C) E₀ := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let ins := fun i : Fin q ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (terminalColumnInsertion q i (e i))
  let E₀ := ∑ i, ‖ins i‖*(1+cut)
  let back := nativeTerminalSynthesisJetPrice n k q J C cut read large
  have hE : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hBack : 0 ≤ back := by
    have hInv := (OldFrame.exists_gain_inverse_jet_price (n:=n) J C (1+cut) large).choose_spec.1
    unfold back nativeTerminalSynthesisJetPrice OldFrame.synthesisJetPrice
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) hInv)
        (mul_nonneg (mul_nonneg (by positivity) hInv) readNN))
  refine ⟨(2:ℝ)^J*back*E₀,E₀,by positivity,hE,?_⟩
  intro Reg Id Donor Copy _ _ _ d w fr fixed op sub positive cutRange cutoff reader
  have one : 1 ≤ w.C := fixed.symm ▸ large
  have gains (i : Fin q) := oldFrame_gain_budget (J:=J) fr w.C one i op sub cutNN (cutoff i)
  have parts (i : Fin q) := native_paid_linear op sub (ins i) (gains i)
  have diag : terminalHeldStrength fr w.C =
      fun y ↦ ∑ i, ins i (fr.gain w.C i y) := by
    funext y
    ext v : 1
    have expand : (∑ i : Fin q, v i • e i) = v := by
      simpa only [e,EuclideanSpace.basisFun_repr] using e.sum_repr v
    calc
      _ = ∑ i : Fin q, v i • terminalHeldStrength fr w.C y (e i) := by
        simpa only [map_sum,map_smul] using (congrArg (terminalHeldStrength fr w.C y) expand).symm
      _ = _ := by
        rw [ContinuousLinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [terminalHeldStrength_basis]
        change v i • (fr.gain w.C i y • e i) = fr.gain w.C i y • (v i • e i)
        exact smul_comm _ _ _
  have held : JetBudget J nativeScale w.domain w.observations (terminalHeldStrength fr w.C) E₀ := by
    rw [diag]
    refine ⟨ContDiffOn.sum (s := Finset.univ)
      (fun i _ ↦ (parts i).1),hE,?_⟩
    intro l hl y hy
    rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ ((parts i).1.contDiffAt (op.mem_nhds (sub hy))).of_le
      (by exact_mod_cast hl : (l:ℕ∞ω) ≤ J))]
    simp only [nativeScale,one_pow,one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa only [nativeScale,one_pow,one_mul] using (parts i).2.2 l hl y hy)
  have undo := native_terminal_synthesis_jet_budget (J:=J) C cut read large cutNN w fr fixed
    op sub positive cutRange cutoff reader
  let comp := ContinuousLinearMap.compL ℝ (CriticalEmbedding.E q) (CriticalEmbedding.E q) (CriticalEmbedding.E k)
  have restored := JetBudget.bilinear op sub comp (ContinuousLinearMap.norm_compL_le ..) undo held
  have same : EqOn (terminalCarrierFrame w fr) (fun y ↦ comp
      ((terminalCarrierFrame w fr y).comp (nativeHeldReciprocal fr w.C y)) (terminalHeldStrength fr w.C y))
      w.domain := by
    intro y hy
    ext v : 1
    change terminalCarrierFrame w fr y v =
      terminalCarrierFrame w fr y (nativeHeldReciprocal fr w.C y (terminalHeldStrength fr w.C y v))
    rw [native_held_strength_reciprocal fr w.C one y (fun i ↦ cutRange i y hy)]
  refine ⟨⟨restored.1.congr (fun _ hy ↦ same hy),restored.2.1,?_⟩,held⟩
  intro l hl y hy
  rw [((same.eventuallyEq_of_mem (op.mem_nhds (sub hy))).iteratedFDeriv ℝ l).eq_of_nhds]
  exact restored.2.2 l hl y hy

end FundedOriginalOperators

#print axioms funded_terminal_frame_strength_jets

section FundedMaterialGeometry

variable {n q : ℕ} {«ι» M S : Type*} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
local notation "Pos" => {v : ℝ // 0 < v}

/-- The old mean chart, its measured terminal reader, ordinary cutoffs and
the full second form determine the material geometry on every sampled
subset. The first correction state has zero displacement, so all four
position estimates belong to the very same installed reference. -/
theorem funded_terminal_material_row_geometry (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (N : ℕ) (C cut read fullPrice : ℝ) (large : 1 ≤ C) (hc : 0 ≤ cut) (hr : 0 ≤ read)
    (hp : 0 ≤ fullPrice) :
    ∃ R₀ F₀ E₀ : ℝ, 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧
    ∀ (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (Fout : M → Y)
      (μ L a ρ h : ℝ) (ha : 0 < a) (hh : 0 < h) (small : h < 1),
      let p := PhysicalIterationState.first (n:=n) (M:=M) h hh small
      ∀ J : ℕ, N ≤ J → PhysicalCorrectionOrderAt A c s blocks g Fout μ L a ρ 0 J p →
      ∀ {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy] {d : ℕ}
      (w : Window Reg Id Donor Copy n d (criticalDim n)) (fr : OldFrame n (criticalDim n) q),
      w.C = C → w.μ = μ → 0 < μ → IsOpen w.domain → w.observations ⊆ w.domain →
      (∀ l y, y ∈ w.domain → fr.kind l = .ordinary → 0 ≤ fr.cutoff l y ∧ fr.cutoff l y ≤ 1) →
      (∀ l, fr.kind l = .ordinary → JetBudget N nativeScale w.domain w.observations (fr.cutoff l) cut) →
      JetBudget N nativeScale w.domain w.observations (terminalCarrierReader w fr) read →
      ∀ (i : «ι») (O Z : Set X) (b : Pos), (b:ℝ) ≤ 1 → (b:ℝ) ≤ p.width*p.amplitude^(blocks 0).ε →
      IsOpen O → Z ⊆ O → O ⊆ w.observations → O ⊆ A.observationSet c s i →
      let «G» := nativeReferenceMap A c s Fout i
      let frame := terminalCarrierFrame w fr
      let strength := terminalHeldStrength fr w.C
      ∀ (old : NormalMeanChart S q Fout (A.nativeCharts c s i) ((s:ℝ)*μ)), O ⊆ old.domain →
      old.frame=(fun y ↦ (frame y).comp (strength y)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      NativeFundedFullNormalRoomJet N w.observations μ «G» fullPrice →
      ∀ α : ℝ, PhysicalShapeRowSource μ α «G» frame strength O →
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b N
        (a^2) (max L 1) R₀ (physicalShapeRieszPrice j/α) F₀ E₀ := by
  obtain ⟨F₀,E₀,hF,hE,operators⟩ :=
    funded_terminal_frame_strength_jets n (criticalDim n) q N C cut read large hc hr
  let fee := (2:ℝ)^N*read*fullPrice
  have hFee : 0 ≤ fee := by dsimp [fee]; positivity
  refine ⟨∑ _ : Fin q, fee,F₀,E₀,Finset.sum_nonneg (fun _ _ ↦ hFee),hF,hE,?_⟩
  intro A c s hs blocks g Fout μ L a ρ h ha hh small p J grade source Reg Id Donor Copy _ _ _ d
    w fr fixed slope positive openW within cutRange cutoff reader i O Z b hb narrow op sub inRoom observed
    «G» frame strength old inOld oldFrame smoothF smoothE full α shape
  have hw : 0 < w.μ := slope.symm ▸ positive
  obtain ⟨frameJets,strengthJets⟩ := operators w fr fixed openW within hw cutRange cutoff reader
  let σ := (s:ℝ)*μ
  let debit := originalTransferDemand g (installedPosition Fout p.position σ) σ p.amplitude
  let T := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let width := p.width*p.amplitude^(blocks 0).ε
  let pair := smoothedCorrectionPair (blocks 0).grade width T.part T.chart T.cutoff p.position debit
  let kernel := scaledMomentKernel width (smoothingKernel n (blocks 0).grade)
  have zero : chartSmoothing MeasureTheory.volume kernel T.part T.chart T.cutoff (0 : M → Y) = 0 := by
    simpa only [zero_smul] using chartSmoothing_const_smul MeasureTheory.volume kernel T.part T.chart T.cutoff 0 (0 : M → Y)
  have zp : pair.1 = 0 := zero
  have same : installedPosition Fout pair.1 σ = Fout := by simp only [zp,installedPosition,smul_zero,add_zero]
  let H := nativeReferenceMap A c s (installedPosition Fout pair.1 σ) i
  have measured : ContDiffOn ℝ ∞ H O ∧ (∀ x ∈ O, Injective (fderiv ℝ H x)) ∧
      (∀ x ∈ Z, ∀ v : X, a^2*‖v‖^2 ≤ ‖fderiv ℝ H x v‖^2) ∧
      ∀ l ≤ J, ∀ x ∈ Z, (b:ℝ)^l*‖iteratedFDeriv ℝ (l+1) H x‖ ≤ max L 1 :=
    source.carrier_map_prices hs ha i O Z sub observed b b.property.le narrow
  have equal : H = «G» := congrArg (fun f ↦ nativeReferenceMap A c s f i) same
  rw [equal] at measured
  have normal (x : X) (hx : x ∈ O) (v : Q) : frame x (strength x v) ∈ firstJetNormal (fderiv ℝ «G» x) := by
    let actual := Fout ∘ ((A.nativeCharts c s i).symm : X → M)
    have oldN := old.normal x (inOld hx) v
    rw [oldFrame] at oldN
    change frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ actual x).toLinearMap)ᗮ at oldN
    change frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ ((s:ℝ)⁻¹ • actual) x).toLinearMap)ᗮ
    rw [fderiv_const_smul_field]
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨z,rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp oldN _ ⟨(s:ℝ)⁻¹ • z,(fderiv ℝ actual x).map_smul _ _⟩
  have columns := terminal_carrier_column_budget w fr N hw openW within reader
  have compReg (i : Fin q) : ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i)) O := by
    apply contDiffOn_infty.mpr
    intro l
    exact contDiffOn_normalizedNormalShapeRow μ «G» _ op l (measured.1.of_le (by simp))
      ((smoothF.clm_apply (smoothE.clm_apply contDiffOn_const)).of_le (by simp)) (fun x hx ↦ normal x hx _)
  have fullOn : JetBudget N nativeScale O Z (fun y ↦ μ⁻¹ • nativeSecondFormArray «G» y) fullPrice :=
    ⟨full.1.mono inRoom,full.2.1,fun l hl x hx ↦ full.2.2 l hl x (inRoom (sub hx))⟩
  have component (i : Fin q) :
      JetBudget N nativeScale O Z (normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i)) fee := by
    let pair := normalHessianPair («X»:=X) (H:=Y)
    have column : JetBudget N nativeScale O Z (physicalShapeColumns frame strength i) read :=
      ⟨(columns i).1.mono (inRoom.trans within),(columns i).2.1,
        fun l hl x hx ↦ (columns i).2.2 l hl x (inRoom (sub hx))⟩
    have prod := JetBudget.bilinear op sub pair (norm_normalHessianPair_le_one («X»:=X) (H:=Y)) column fullOn
    have identity : normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i) =
        fun x ↦ pair (physicalShapeColumns frame strength i x) (μ⁻¹ • nativeSecondFormArray «G» x) := by
      funext x
      exact ((pair (physicalShapeColumns frame strength i x)).map_smul μ⁻¹ _).symm
    rw [identity]
    exact prod
  refine ⟨measured.1,measured.2.1,measured.2.2.1,(fun l hl ↦ measured.2.2.2 l (hl.trans grade)),
    physicalMaterialShapeRow_smooth j μ «G» frame strength compReg,shape.material_onto j,
    (fun y hy ↦ physicalMaterialShapeRow_read j μ «G» frame strength (shape.regular y hy)),normal,compReg,?_,
    smoothF,smoothE,(fun x hx ↦ (shape.riesz_inverse (sub hx)
      (physicalMaterialShapeRow_read j μ «G» frame strength (shape.regular x (sub hx)))).2.2),?_⟩
  · intro l pos hl x hx
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have measured := (component i).2.2 l hl x hx
    simp only [nativeScale,one_pow,one_mul] at measured
    have pow : (b:ℝ)^l ≤ b := (pow_le_pow_of_le_one b.property.le hb pos).trans_eq (pow_one _)
    exact (mul_le_mul pow measured (norm_nonneg _) b.property.le).trans_eq (mul_comm _ _)
  · intro l hl x hx
    have a := frameJets.2.2 l hl x (inRoom (sub hx))
    have e := strengthJets.2.2 l hl x (inRoom (sub hx))
    simp only [nativeScale,one_pow,one_mul] at a e
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.property.le hb)).trans a,
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.property.le hb)).trans e⟩


private theorem endpoint_scaled_normal (Gref : X → Y) {s : ℝ} (hs : 0 < s) (x : X) :
    firstJetNormal (fderiv ℝ (s • Gref) x) = firstJetNormal (fderiv ℝ Gref x) := by
  rw [fderiv_const_smul_field]
  change (LinearMap.range (s • (fderiv ℝ Gref x).toLinearMap))ᗮ =
    (LinearMap.range (fderiv ℝ Gref x).toLinearMap)ᗮ
  rw [LinearMap.range_smul _ s hs.ne']

private theorem endpoint_scaled_component (Gref U : X → Y) (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    normalizedNormalShapeRow (s*μ) (s • Gref) U = normalizedNormalShapeRow μ Gref U := by
  funext x
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change (s*μ)⁻¹ * inner ℝ (U x) ((firstJetNormal (fderiv ℝ (s • Gref) x)).starProjection
    (fderiv ℝ (fderiv ℝ (s • Gref)) x a b)) =
    μ⁻¹ * inner ℝ (U x) ((firstJetNormal (fderiv ℝ Gref x)).starProjection
    (fderiv ℝ (fderiv ℝ Gref) x a b))
  rw [endpoint_scaled_normal Gref hs x, fderiv_const_smul_field, fderiv_const_smul_field]
  simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, map_smul, real_inner_smul_right]
  rw [mul_inv_rev, mul_assoc, ← mul_assoc s⁻¹ s, inv_mul_cancel₀ hs.ne', one_mul]

/-- Restore the unscaled chart and put the held strength inside the normal
frame. Both changes preserve the actual normalized row at every point. -/
theorem physical_row_geometry_in_original_chart
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {Gref : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {O Z : Set X}
    {ell : Pos} {Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry j μ Gref frame strength O Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen O) (inside : Z ⊆ O) (hf : 0 ≤ F₀) (he : 0 ≤ E₀) (s : ℝ) (hs : 0 < s) :
    let actual := fun x ↦ (frame x).comp (strength x)
    let unit := fun _ : X ↦ ContinuousLinearMap.id ℝ Q
    physicalMaterialShapeRow j (s*μ) (s • Gref) actual unit =
      physicalMaterialShapeRow j μ Gref frame strength ∧
    PhysicalSourceRowGeometry j (s*μ) (s • Gref) actual unit O Z ell Δ N
      (s^2*cG) (s*G₀) R₀ R_B (2^N*F₀*E₀) 1 := by
  intro actual unit
  have rows (i : Fin q) :
      normalizedNormalShapeRow (s*μ) (s • Gref) (physicalShapeColumns actual unit i) =
      normalizedNormalShapeRow μ Gref (physicalShapeColumns frame strength i) :=
    endpoint_scaled_component Gref (physicalShapeColumns frame strength i) μ hs
  have same : physicalMaterialShapeRow j (s*μ) (s • Gref) actual unit =
      physicalMaterialShapeRow j μ Gref frame strength := by
    funext x
    unfold physicalMaterialShapeRow
    simp_rw [rows]
  obtain ⟨smooth, price⟩ := geo.strengthenedFrame_jets op inside hf he
  have scaled : ContDiffOn ℝ ∞ (s • Gref) O := geo.smooth.const_smul s
  refine ⟨same, scaled, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, smooth, contDiffOn_const, ?_, ?_⟩
  · intro x hx
    rw [fderiv_const_smul_field]
    exact (smul_right_injective Y hs.ne').comp (geo.immersion x hx)
  · intro x hx v
    rw [fderiv_const_smul_field]
    change s^2*cG*‖v‖^2 ≤ ‖s • fderiv ℝ Gref x v‖^2
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (geo.gram x hx v) (sq_nonneg s)
  · intro i hi x hx
    have reg : ContDiffAt ℝ (i+1 : ℕ) Gref x :=
      (geo.smooth.contDiffAt (op.mem_nhds (inside hx))).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply reg, norm_smul, Real.norm_of_nonneg hs.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (geo.position i hi x hx) hs.le
  · rw [same]
    exact geo.rowSmooth
  · rw [same]
    exact geo.onto
  · intro x hx
    exact physicalMaterialShapeRow_read j (s*μ) (s • Gref) actual unit (scaled.contDiffAt (op.mem_nhds hx))
  · intro x hx v
    rw [endpoint_scaled_normal Gref hs x]
    exact geo.normal x hx v
  · intro i
    rw [rows]
    exact geo.components i
  · intro d hd hn x hx
    simp_rw [rows]
    exact geo.rows d hd hn x hx
  · rw [same]
    exact geo.inverse
  · intro d hd x hx
    exact ⟨price.2.2 d hd x hx,
      (RealizedNormalMean.id_strength_budget (n := n) (k := q) O N ell).2.2 d hd x (inside hx)⟩


/-- Read the comparison at the same smoothed state in the original chart.
No identity between the selected affine normal frame and the initial one
is needed for these four estimates. -/
theorem original_chart_carrier_prices {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r N : ℕ} {p : PhysicalIterationState (n := n) (M := M)} (hα : 0 < α)
    (source : PhysicalCorrectionOrderAt A c s B g F μ L α ρ r N p) (i : «ι») (Ω Z : Set X)
    (op : IsOpen Ω) (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ A.observationSet c s i) (ell : ℝ) (hell : 0 ≤ ell)
    (window : ell ≤ p.width*p.amplitude^(B r).ε) :
    let b := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let pair := smoothedCorrectionPair (B r).grade b atlas.part atlas.chart atlas.cutoff p.position «D»
    let Fbar := installedPosition F pair.1 σ
    let original := Fbar ∘ ((atlas.chart i).symm : X → M)
    ContDiffOn ℝ ∞ original Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ original z)) ∧
      (∀ z ∈ Z, ∀ v : X, ((s:ℝ)^2*α^2)*‖v‖^2 ≤ ‖fderiv ℝ original z v‖^2) ∧
      ∀ j ≤ N, ∀ z ∈ Z, ell^j*‖iteratedFDeriv ℝ (j+1) original z‖ ≤ (s:ℝ)*max L 1 := by
  intro b σ «D» atlas pair Fbar original
  let localG := ((s:ℝ)⁻¹ • Fbar) ∘ ((atlas.chart i).symm : X → M)
  have bought : ContDiffOn ℝ ∞ localG Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ localG z)) ∧
      (∀ z ∈ Z, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ localG z v‖^2) ∧
      ∀ j ≤ N, ∀ z ∈ Z, ell^j*‖iteratedFDeriv ℝ (j+1) localG z‖ ≤ max L 1 :=
    source.carrier_map_prices hs hα i Ω Z hZ hΩ ell hell window
  have restore : original = (s:ℝ) • localG := by
    funext z
    change Fbar ((atlas.chart i).symm z) = (s:ℝ) • ((s:ℝ)⁻¹ • Fbar ((atlas.chart i).symm z))
    exact (smul_inv_smul₀ s.property.ne' _).symm
  rw [restore]
  refine ⟨bought.1.const_smul _, ?_, ?_, ?_⟩
  · intro x hx
    rw [fderiv_const_smul_field]
    exact (smul_right_injective Y s.property.ne').comp (bought.2.1 x hx)
  · intro x hx v
    simpa only [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.smul_apply,
      norm_smul, Real.norm_of_nonneg s.property.le, mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (bought.2.2.1 x hx v) (sq_nonneg (s:ℝ))
  · intro j hj x hx
    have reg : ContDiffAt ℝ (j+1 : ℕ) localG x :=
      (bought.1.contDiffAt (op.mem_nhds (hZ hx))).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply reg, norm_smul,
      Real.norm_of_nonneg s.property.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bought.2.2.2 j hj x hx) s.property.le

end FundedMaterialGeometry

#print axioms funded_terminal_material_row_geometry
#print axioms physical_row_geometry_in_original_chart
#print axioms original_chart_carrier_prices

section FundedMarkedMaterial

open PrimaryGaussianTransport GaussianPrimary SignedPencils.P04 NewBatch06 Matrix MvPolynomial
open scoped Matrix ComplexOrder
variable {n q : ℕ} {«ι» M S τ P : Type*} [Fintype «ι»] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Pos" => {v : ℝ // 0 < v}

/-- Purchase all marked rows before the grouped installation is realized.
The mean chart, normal source and second form are attached to the original
terminal map, and the same segment is used for every quadrature. -/
theorem funded_terminal_marked_material_taylor_jets
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X) (Q «D» : ℕ)
    (K Ω : Set P) (ck : IsCompact K) (opΩ : IsOpen Ω) (within : K ⊆ Ω)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ a l, ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs,SmoothColumnOn Ω f) (symm : ∀ p ∈ Ω,(H p).transpose=H p)
    (pos : ∀ p ∈ Ω,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef)
    (a L α C cut read P₀ : ℝ) (ha : 0 < a) (hα : 0 < α)
    (large : 1 ≤ C) (hc : 0 ≤ cut) (hr : 0 ≤ read) (hP : 0 ≤ P₀) :
    let cap := n*(«D»+1)
    ∃ C₀ W K₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ W ∧ 0 ≤ K₀ ∧
    ∀ (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (Fout : M → Y),
      ContMDiff IM IY ∞ Fout → ∀ (μ ρ h : ℝ) (hh : 0 < h) (small : h < 1), 0 < μ → μ ≤ 1 →
      let state := PhysicalIterationState.first (n:=n) (M:=M) h hh small
      ∀ J : ℕ, Q+1 ≤ J → PhysicalCorrectionOrderAt A c s blocks g Fout μ L a ρ 0 J state →
      ∀ N : ℕ, Q+1 ≤ N → FeedbackReferenceTables A c s Fout h (blocks 0).ε N →
      ∀ {Reg Id Donor Copy : Type*} [Fintype Id] [Fintype Donor] [Fintype Copy] {d₀ : ℕ}
      (w : Window Reg Id Donor Copy n d₀ (criticalDim n)) (fr : OldFrame n (criticalDim n) q),
      w.C = C → w.μ = μ → IsOpen w.domain → w.observations ⊆ w.domain →
      (∀ l y, y ∈ w.domain → fr.kind l = .ordinary → 0 ≤ fr.cutoff l y ∧ fr.cutoff l y ≤ 1) →
      (∀ l, fr.kind l = .ordinary → JetBudget (Q+1) nativeScale w.domain w.observations (fr.cutoff l) cut) →
      JetBudget (Q+1) nativeScale w.domain w.observations (terminalCarrierReader w fr) read →
      ∀ (i : «ι») (b d : Pos), (d:ℝ) ≤ b → (b:ℝ) ≤ 1 → (b:ℝ) ≤ state.width*state.amplitude^(blocks 0).ε →
      ∀ (z V : X) (O : Set X), let x := z+(d:ℝ) • V
      let «G» := nativeReferenceMap A c s Fout i
      let frame := terminalCarrierFrame w fr
      let strength := terminalHeldStrength fr w.C
      let R := ((d:ℝ)/b)^(Q+1)*(max 1 ‖V‖)^(Q+1)
      let D₀ := C₀*max (b:ℝ) ‖x-z‖
      IsOpen O → segment ℝ z x ⊆ O → O ⊆ w.observations → O ⊆ A.observationSet c s i →
      ∀ (old : NormalMeanChart S q Fout (A.nativeCharts c s i) ((s:ℝ)*μ)), O ⊆ old.domain →
      old.frame=(fun y ↦ (frame y).comp (strength y)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      NativeFundedFullNormalRoomJet (Q+1) w.observations μ «G» P₀ →
      PhysicalShapeRowSource μ α «G» frame strength O →
      ∀ p∈K, ∀ u : Fin fs.length × Fin 3, ∀ t : Fin n → Fin (cap+1), ∀ ri : Bool,
        let f := fun y => (WithLp.toLp 2 (fun l => primaryQuadrature ri
          ((markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) «D» l u.2 (p,y)).coeff
            (boundedMomentExponent cap t))) : Y)
        let err := fun y ↦ f y-frechetTaylor f Q z (y-z)
        ForcingJet Q d O {x} err (W*R) ∧ ForcingJet Q d O {x} (primaryLowered «G» err)
          (μ*((2:ℝ)^Q*(max L 1)*((2:ℝ)^(Q+1)*D₀*(W+K₀)*R+(2:ℝ)^Q*D₀*((W+K₀)*R)+K₀*R))) := by
  intro cap
  obtain ⟨R₀,F₀,E₀,hR,hF,hE,elect⟩ := funded_terminal_material_row_geometry («ι»:=«ι») (M:=M) (q:=q)
    j (Q+1) C cut read P₀ large hc hr hP
  have hRB : 0 ≤ physicalShapeRieszPrice j/α := (div_pos (physicalShapeRieszPrice_pos j) hα).le
  obtain ⟨C₀,W,K₀,hC,hW,hK,pay⟩ := exists_funded_marked_material_lowered_taylor_jets («ι»:=«ι») (M:=M) (k:=q)
    basis j Q «D» K Ω ck opΩ within H ξ fs sH sξ sc symm pos a (max L 1) P₀ R₀
    (physicalShapeRieszPrice j/α) F₀ E₀ ha (zero_le_one.trans (le_max_right _ _)) hP hR hRB hF hE
  refine ⟨C₀,W,K₀,hC,hW,hK,?_⟩
  intro A c s hs blocks g Fout smooth μ ρ h hh small hμ unit state J grade source N order table Reg Id
    Donor Copy _ _ _ d₀ w fr fixed slope openW seen cutRange cutoff reader i b d db hb narrow z V O x
    «G» frame strength R D₀ op inside inRoom observed old inOld oldFrame smoothFrame smoothStrength full shape
  have geo := elect A c s hs blocks g Fout μ L a ρ h ha hh small J grade source w fr fixed slope hμ
    openW seen cutRange cutoff reader i O (segment ℝ z x) b hb narrow op inside inRoom observed
    old inOld oldFrame smoothFrame smoothStrength full α shape
  exact pay A c s Fout smooth i h (blocks 0).ε h state.width N order table hh le_rfl state.width_pos
    state.width_le_one μ hμ unit frame strength b d db hb narrow z V O w.observations (Q+1) op inside
    (inside.trans inRoom) (inside.trans observed) (by omega) geo full

end FundedMarkedMaterial

#print axioms funded_terminal_marked_material_taylor_jets

end CriticalEmbedding.Endpoint


