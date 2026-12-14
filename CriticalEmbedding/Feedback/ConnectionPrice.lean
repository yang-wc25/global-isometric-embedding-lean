import CriticalEmbedding.Convergence.PhysicalNormalMeanSourcePrices
import CriticalEmbedding.Feedback.PointwiseStress
import CriticalEmbedding.Installation.TangentLift

/-! The tangent and connection estimates use a single singular-value
lower bound on the real chart differential. -/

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
open GlobalEmbedding.Upgrade


private abbrev pointStressMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] pointStressMapNorm pointStressMapSeminorm pointStressMapSpace

private abbrev pointStressMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev pointStressMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := pointStressMapNorm A B
  infer_instance

attribute [local instance 2300] pointStressMapOpNorm pointStressMapTopology

private abbrev pointStressDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] pointStressDualSeminorm

private abbrev pointStressFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev pointStressFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pointStressFormNorm pointStressFormSeminorm

private abbrev pointStressFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] pointStressFormSpace



open Installation.FirstJetClass

section Linear
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem tangent_lift_norm (A : V →L[ℝ] W) {a : ℝ} (ha : 0 < a)
    (lower : ∀ v, a*‖v‖ ≤ ‖A v‖) :
    ‖freeGramRightInverse A‖ ≤ a⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr ha).le
  intro v
  have cls : A ∈ firstJets ‖A‖ a := ⟨le_rfl,lower⟩
  have h := norm_dualTangentLift_le cls ha (InnerProductSpace.toDual ℝ V v)
  unfold dualTangentLift at h
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.norm_map,div_eq_inv_mul] at h
  exact h

theorem gram_left_norm (A : V →L[ℝ] W) {a : ℝ} (ha : 0 < a)
    (lower : ∀ v, a*‖v‖ ≤ ‖A v‖) :
    ‖(A.adjoint.comp A).inverse.comp A.adjoint‖ ≤ a⁻¹ := by
  have inj := UniformPolar.injective_of_lower A a ha lower
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr ha).le
  intro y
  let v := (A.adjoint.comp A).inverse (A.adjoint y)
  have recovery : A.adjoint (A v) = A.adjoint y :=
    DFunLike.congr_fun (freeGramRightInverse_spec A inj) (A.adjoint y)
  have sq : ‖A v‖^2 = inner ℝ y (A v) := by
    rw [← real_inner_self_eq_norm_sq,← A.adjoint_inner_left,recovery,A.adjoint_inner_left]
  have bound : ‖A v‖ ≤ ‖y‖ := by
    rcases eq_or_ne (A v) 0 with off|live
    · rw [off,norm_zero]
      exact norm_nonneg _
    · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr live)
      rw [← pow_two,sq]
      exact real_inner_le_norm y (A v)
  change ‖v‖ ≤ a⁻¹*‖y‖
  rw [← div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
  exact (lower v).trans bound

#print axioms tangent_lift_norm
#print axioms gram_left_norm
end Linear

theorem scaled_connection_price (G : X → Y) (x : X)
    (scale : Pos) {μ α H δ γ : ℝ} (slope : |μ| ≤ 1)
    (floor : 0 < α) (dp : 0 ≤ δ) (gn : 0 ≤ γ) (nn : 0 ≤ H)
    (low : ∀ v : X, α*‖v‖ ≤ ‖((scale:ℝ)⁻¹ • fderiv ℝ G x) v‖)
    (hessian : δ*‖fderiv ℝ (fderiv ℝ G) x‖ ≤ (scale:ℝ)*H*γ) :
    ‖freeGramRightInverse (fderiv ℝ G x)‖ * |(scale:ℝ)*μ| ≤ α⁻¹ ∧
      registeredCenterConnectionPrice G x * δ ≤ (α⁻¹ * H) * γ := by
  let A := fderiv ℝ G x
  have sp := scale.property
  have hp : 0 < (scale:ℝ)*α := mul_pos sp floor
  have lower (v : X) : ((scale:ℝ)*α) * ‖v‖ ≤ ‖A v‖ := by
    have val : α*‖v‖ ≤ ‖(scale:ℝ)⁻¹ • A v‖ := low v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sp.le)] at val
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left val sp.le).trans_eq (mul_inv_cancel_left₀ sp.ne' _)
  constructor
  · rw [abs_mul,abs_of_pos sp]
    exact (mul_le_mul (tangent_lift_norm A hp lower)
      (mul_le_of_le_one_right sp.le slope) (mul_nonneg sp.le (abs_nonneg _))
      (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)
  · unfold registeredCenterConnectionPrice
    rw [mul_assoc,mul_comm _ δ]
    exact (mul_le_mul (gram_left_norm A hp lower) hessian
      (mul_nonneg dp (norm_nonneg (fderiv ℝ (fderiv ℝ G) x))) (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)

#print axioms scaled_connection_price

section Installed
variable {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [DecidableEq κ]
  [CompactSpace M] [T2Space M]

theorem scaled_chart_array (A : BufferedScalarAtlas ι₀ n M)
    (c : ι₀ → X) (s : Pos) (F : M → Y) (i : ι₀) :
    fderiv ℝ (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) =
    (s:ℝ)⁻¹ • fderiv ℝ (F ∘ ((A.nativeCharts c s i).symm : X → M)) := by
  let f := F ∘ ((A.nativeCharts c s i).symm : X → M)
  let b := F ((A.chart i).symm (c i))
  have eq : nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s =
      (s:ℝ)⁻¹ • (fun y => f y - b) := rfl
  rw [eq]
  funext y
  rw [fderiv_const_smul_field,Pi.smul_apply,Pi.smul_apply]
  exact congrArg (fun A₀ : X →L[ℝ] Y => (s:ℝ)⁻¹ • A₀)
    (fderiv_sub_const (𝕜:=ℝ) (f:=f) (x:=y) b)

theorem scaled_chart_hessian (f : X → Y) (s : Pos) (z : X) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ =
      (s:ℝ) * ‖iteratedFDeriv ℝ 1 ((s:ℝ)⁻¹ • fderiv ℝ f) z‖ := by
  have pos := s.property
  have shrunk {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : X → V) :
      ‖fderiv ℝ g z‖ = (s:ℝ) * ‖iteratedFDeriv ℝ 1 ((s:ℝ)⁻¹ • g) z‖ := by
    rw [norm_iteratedFDeriv_one,fderiv_const_smul_field,Pi.smul_apply,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
    exact (mul_inv_cancel_left₀ pos.ne' _).symm
  exact shrunk (fderiv ℝ f)

theorem actual_tangent_geometry (A : BufferedScalarAtlas ι₀ n M)
    (win : MixedPriceGeometry A) (c : ι₀ → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (μ L α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (par : PhysicalFeedbackParameters n r)
    (phase : ι₀ → κ → X → ℝ) (tune : ι₀ → κ → ℝ)
    (paid : PhysicalAnalyticState A c s blocks g F μ L α ρ r p) :
    let site := physicalMixedSite A win c s hs (blocks r) g F sm μ positive unit r
      par.β par.beta_pos.le par.fine_width p phase tune
    ∀ i z, z ∈ site.obs i →
      let G := site.reference ∘ ((site.chart i).symm : X → M)
      ((s:ℝ)⁻¹ • fderiv ℝ G z ∈ firstJets L α) ∧
      ‖freeGramRightInverse (fderiv ℝ G z)‖ * |site.σ| ≤ α⁻¹ ∧
      registeredCenterConnectionPrice G z ≤ α⁻¹ * L := by
  intro site i z hz G
  let scale := p.width*p.amplitude^(blocks r).ε
  let sigma := (s:ℝ)*μ
  let H := originalTransferDemand g (installedPosition F p.position sigma) sigma p.amplitude
  let arr := physicalComparisonFirstArray A c s (blocks r).grade scale μ F p.position H i
  have ref := (physicalMixedSite_sourceComparison A win c s hs (blocks r) g F sm μ positive unit r
    par.β par.beta_pos.le par.fine_width p phase tune).1
  have same : arr = (s:ℝ)⁻¹ • fderiv ℝ G := by
    unfold G
    change arr = (s:ℝ)⁻¹ • fderiv ℝ (site.reference ∘ ((A.nativeCharts c s i).symm : X → M))
    rw [show site.reference = physicalSourceComparison A s (blocks r) g F μ p from ref]
    exact scaled_chart_array A c s (physicalSourceComparison A s (blocks r) g F μ p) i
  have first : arr z ∈ firstJets L α := paid.2.1.comparisonFirst i z hz
  have second : ‖iteratedFDeriv ℝ 1 arr z‖ ≤ L := paid.2.1.array i z hz 1 (by decide)
  rw [same,Pi.smul_apply] at first
  rw [same] at second
  have low : 0 ≤ L := (norm_nonneg _).trans second
  have op : |μ| ≤ 1 := by rwa [abs_of_pos positive]
  have bound : 1*‖fderiv ℝ (fderiv ℝ G) z‖ ≤ (s:ℝ)*L*1 := by
    rw [one_mul,mul_one,scaled_chart_hessian G s]
    exact mul_le_mul_of_nonneg_left second s.property.le
  have price := scaled_connection_price G z s op floor zero_le_one zero_le_one low first.2 bound
  exact ⟨first,price.1,by simpa only [mul_one] using price.2⟩

#print axioms scaled_chart_array
#print axioms scaled_chart_hessian
#print axioms actual_tangent_geometry
end Installed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
