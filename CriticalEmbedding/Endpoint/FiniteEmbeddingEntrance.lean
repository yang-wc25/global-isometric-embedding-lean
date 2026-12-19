import CriticalEmbedding.Convergence.PhysicalEntryScale
import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Endpoint.ComplexOrdinaryDimension
import CriticalEmbedding.Endpoint.ManifoldCases
import CriticalEmbedding.Endpoint.FeedbackSourceEndpoint
import CriticalEmbedding.Endpoint.InstalledQuarticEndpoint
import CriticalEmbedding.Endpoint.QuarticWeightEndpoint
import CriticalEmbedding.Endpoint.WaveformSourceEndpoint
import CriticalEmbedding.Endpoint.ReferencePriceEndpoint
import CriticalEmbedding.Coefficients.NativeEmbeddedInitialMetric
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.C1Realization
import CriticalEmbedding.Reference.H2Approximation
import CriticalEmbedding.Convergence.PhysicalInitialClass

/-!
# Approximate embeddings and entrance into the recorded iteration

For every dimension at least eight, a protected height and a positive
Gram lower bound can be fixed before choosing the atlas, slope and
requested residual tolerance. The complementary coordinates are then
corrected on this same embedded map. The approximation is measured by
the original chart tensor at order zero.

At the absolute dimension threshold we retain the chosen margins in
the fixed-scale and recorded-weight constructions. The return of the
quartic packets remains an explicit premise of the corresponding
continuation results.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Reference
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) rootEntranceFormSeminorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

private abbrev rootMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rootMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rootMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] rootMapNorm rootMapSeminorm rootMapSpace

private abbrev rootMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev rootMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := rootMapNorm A B
  infer_instance

attribute [local instance 2300] rootMapOpNorm rootMapTopology

private abbrev rootLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E q)

attribute [local instance 2450] rootLinearSeminorm

private abbrev rootSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := CriticalEmbedding.E d) (F := CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] rootSecondSeminorm

@[reducible] private local instance (priority := 2500) rootEntranceRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

universe u v

/-- The height projection, the two distance margins and the Gram
coercivity constant are chosen before the chart tolerance. -/
theorem finiteEmbeddingEntrance_of_eight {n : ℕ} (hn : 8 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (R : E (criticalDim n) →L[ℝ] E (2 * n + 1)) (cb db κ : ℝ), 0 < cb ∧ 0 < db ∧ 0 < κ ∧
      ∀ {idx : Type v} [Fintype idx] (A : BufferedScalarAtlas idx n M) (μ h : ℝ), 0 < μ → 0 < h →
      ∃ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧
        IsClosedEmbedding F ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
        (∀ x v, κ * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ, E n)) F x v v) ∧
        (∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h) ∧
        Draft.heightMargins (R ∘ F) (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let k := 2 * n + 1
  let pad := criticalDim n - (k + k)
  have room : k + k ≤ criticalDim n := by
    have hm := Nat.mul_le_mul_left n (show 9 ≤ n + 1 by omega)
    dsimp [k, criticalDim]
    omega
  let J : E ((k + k) + pad) ≃ₗᵢ[ℝ] E (criticalDim n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (show (k + k) + pad = criticalDim n by dsimp [pad]; omega))
  let L := J.toLinearIsometry.comp (graphLeft (k + k) pad)
  let R := (graphHeight k k).comp
    ((graphHorizontal (k + k) pad).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have read (z : E (k + k)) : R (L z) = graphHeight k k z := by
    change graphHeight k k (graphHorizontal (k + k) pad (J.symm (J (graphLeft (k + k) pad z)))) = _
    simp
  obtain ⟨b, hb, embed, imm⟩ := heightExists_of_compact (n := n) (M := M)
  obtain ⟨κ, hκ, lower⟩ := exists_uniform_immersion_gram_lower g b hb imm
  obtain ⟨cb, db, margins⟩ := exists_heightMargins_of_injective_immersion g b
    (hb.of_le (by simp)) embed.injective imm
  obtain ⟨δ, hδ, g₁, first, _⟩ := exists_reserved_height_metric g b hb
  obtain ⟨t, ht, g₂, second, _⟩ := exists_reserved_height_metric g₁ b hb
  let P : M → E k := fun x ↦ t • b x
  have smoothP : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E k) ∞ P :=
    ((t • ContinuousLinearMap.id ℝ (E k)).contMDiff (n := ∞)).comp hb
  have immP (x : M) : Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E k) P x) := by
    intro v w hvw
    change mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x v = mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x w at hvw
    rw [mvfderiv_const_scale b t hb x] at hvw
    exact imm x ((smul_right_inj ht.ne').mp hvw)
  have gramP (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      inducedMetric (I := 𝓘(ℝ, E n)) P x v v = t ^ 2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v v := by
    change inner ℝ (mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x v)
        (mvfderiv 𝓘(ℝ, E n) (fun y ↦ t • b y) x v) =
      t ^ 2 * inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x v)
    rw [mvfderiv_const_scale b t hb x, smul_apply,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq]
  obtain ⟨ρ, C, hρ, _, correct⟩ := exists_fixed_metric_correction_scheme_of_dimension
    (show n + 2 ≤ k by dsimp [k]; omega) g₂
  have close (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      |g₂.inner x v v - g₂.inner x v v| ≤ ρ * g₂.inner x v v := by
    rw [sub_self, abs_zero]
    apply mul_nonneg hρ.le
    by_cases hv : v = 0
    · simp [hv]
    · exact (g₂.pos x v hv).le
  refine ⟨R, δ * cb, δ * db, δ ^ 2 * κ, mul_pos hδ margins.1, mul_pos hδ margins.2.1,
    mul_pos (sq_pos_of_pos hδ) hκ, ?_⟩
  intro idx _ A μ h hμ hh
  obtain ⟨B, hB, price⟩ := exists_initial_physical_metric_price A g
  let η := h / B ^ 2
  have hη : 0 < η := div_pos hh (sq_pos_of_pos hB)
  obtain ⟨Q, hQ, hQi, _, error, _⟩ := correct g₂.inner ⟨fun x ↦ ⟨g₂.symm x⟩, g₂.contMDiff⟩ close
    P smoothP immP 1 zero_le_one (η * μ ^ 2) (mul_pos hη (sq_pos_of_pos hμ))
  let G := referenceGraph Q b δ
  have smoothG := contMDiff_referenceGraph hQ hb δ
  have smoothF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (L ∘ G) :=
    L.toContinuousLinearMap.contMDiff.comp smoothG
  have fullGram (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
      inducedMetric (I := 𝓘(ℝ, E n)) (L ∘ G) x v v =
        inducedMetric (I := 𝓘(ℝ, E n)) Q x v v + δ ^ 2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v v := by
    rw [inducedMetric_linear_isometry L (smoothG.mdifferentiableAt (by simp))]
    exact inducedMetric_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) δ v v
  refine ⟨L ∘ G, smoothF, smoothF.continuous.isClosedEmbedding
    (L.injective.comp (injective_referenceGraph Q embed.injective hδ.ne')), ?_, ?_, ?_, ?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry L (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph (hQ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)) (hQi x) δ)
  · intro x v
    rw [fullGram, mul_assoc]
    have nonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ, E n)) Q x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ, E n) Q x v) (mvfderiv 𝓘(ℝ, E n) Q x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact (mul_le_mul_of_nonneg_left (lower x v) (sq_nonneg δ)).trans (le_add_of_nonneg_left nonneg)
  · apply price _ μ η h hη.le hh.le (le_of_eq (div_mul_cancel₀ _ (sq_pos_of_pos hB).ne'))
    intro x v
    have gramNonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ, E n)) b x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x v)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have order : g₂.inner x v v ≤ g.inner x v v := by
      rw [second, first]
      linarith [mul_nonneg (sq_nonneg δ) gramNonneg, mul_nonneg (sq_nonneg t) gramNonneg]
    have err := (error x v).trans
      (mul_le_mul_of_nonneg_left order (mul_nonneg hη.le (sq_nonneg μ)))
    rw [one_pow, one_mul, gramP x v, second x v v, first x v v] at err
    change |(g.inner x v v - inducedMetric (I := 𝓘(ℝ, E n)) (L ∘ G) x v v) / μ ^ 2| ≤ η * g.inner x v v
    rw [fullGram, abs_div, abs_of_pos (sq_pos_of_pos hμ)]
    apply (div_le_iff₀ (sq_pos_of_pos hμ)).mpr
    rw [abs_le] at err ⊢
    constructor <;> linarith only [err.1, err.2]
  · have same : R ∘ (L ∘ G) = graphHeight k k ∘ G := funext fun x ↦ read (G x)
    rw [same]
    exact (heightMargins_referenceGraph Q margins hδ).1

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
  exact finiteEmbeddingEntrance_of_eight.{u,v}
    ((show 8 ≤ 2^40 by decide).trans (absoluteEndpointThreshold_source hn)) g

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
are requested on reachable prefixes. The initial Gram floor is fixed
before every block fee. -/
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

#print axioms finiteEmbeddingEntrance_of_eight
#print axioms absoluteEndpoint_connected_iff
#print axioms prescribedMetricTarget_of_absoluteEndpointConnected
#print axioms absoluteEndpoint_finiteEmbeddingEntrance
#print axioms absoluteEndpoint_finiteEntrance
#print axioms absoluteEndpoint_fixedScale_of_packets
#print axioms absoluteEndpoint_recordedEntrance
#print axioms absoluteEndpoint_run_of_installed_start
#print axioms absoluteEndpoint_reference_orders

end CriticalEmbedding.Endpoint
