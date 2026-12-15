import CriticalEmbedding.Feedback.RegisteredAngularCover
import CriticalEmbedding.Foundations.Phase1.MetricProjection

/-! A common compact price for the actual Gaussian covectors.  It is chosen
before a point, angular amplitude or sheet is installed.  A change of the
two individual right polarizations is charged in the same norm: there is no
Lipschitz claim for the branch of columnPolarization at zero. -/

noncomputable section
open Set Function Metric Filter Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators ContDiff Topology InnerProductSpace ENNReal NNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Installation Convergence.Smoothing
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {n k : ℕ}

abbrev RegisteredGroundSlot (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (n k : ℕ) :=
  ((S →L[ℝ] E k) × (E k →L[ℝ] E (criticalDim n))) ×
    StrongDual ℝ (E n) × (Fin 2 → StrongDual ℝ (E n)) × ℝ

local notation "Slot" => RegisteredGroundSlot S n k
local notation "Row" => S →L[ℝ] E k

def registeredPolarGround (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (u : Slot) (j : Fin 2) : E (criticalDim n) :=
  u.1.2 ((InnerProductSpace.toDual ℝ (E k)).symm
    (metricRowCoefficient met u.1.1 (mixedStressCovector tensor u.2.1 (u.2.2.1 j))))

def registeredPolarCovector (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (u : Slot) : StrongDual ℝ S :=
  let ground := registeredPolarGround tensor met u
  (u.2.2.2 * (1/2:ℝ) * (‖ground 0‖^2 + ‖ground 1‖^2)) •
    mixedStressCovector tensor u.2.1 u.2.1

theorem registered_polar_covector_compact
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S,q ≠ 0 → 0 < met q q)
    (fee bound : ℝ) :
    let admissible := fun u : Slot => ‖u‖ ≤ fee ∧
      ∃ A : E k →L[ℝ] S,u.1.1.comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound
    let column : Slot → StrongDual ℝ S := registeredPolarCovector tensor met
    ∃ M > (0:ℝ), (∀ u, admissible u → ‖column u‖ ≤ M) ∧
      ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ u v, admissible u → admissible v →
        ‖u-v‖ ≤ η → ‖column u-column v‖ ≤ ε := by
  intro admissible column
  let room := {u : Slot | admissible u}
  have compact : IsCompact room := by
    let product := closedBall (0 : Slot) fee ×ˢ closedBall (0 : E k →L[ℝ] S) bound
    let cut := {p : Slot × (E k →L[ℝ] S) | p.1.1.1.comp p.2 = ContinuousLinearMap.id ℝ (E k)}
    have compactP : IsCompact product := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have closed : IsClosed cut := by
      have con : Continuous (fun p : Slot × (E k →L[ℝ] S) => p.1.1.1.comp p.2) :=
        continuous_fst.fst.fst.clm_comp continuous_snd
      exact isClosed_eq con continuous_const
    have equal : room = Prod.fst '' (product ∩ cut) := by
      ext u
      constructor
      · rintro ⟨paid,A,eqn,small⟩
        refine ⟨(u,A),⟨⟨?_,?_⟩,eqn⟩,rfl⟩
        · simpa only [mem_closedBall,dist_zero_right] using paid
        · simpa only [mem_closedBall,dist_zero_right] using small
      · rintro ⟨⟨v,A⟩,⟨⟨paid,small⟩,eqn⟩,rfl⟩
        refine ⟨?_,A,eqn,?_⟩
        · simpa only [mem_closedBall,dist_zero_right] using paid
        · simpa only [mem_closedBall,dist_zero_right] using small
    rw [equal]
    exact (compactP.inter_right closed).image continuous_fst
  let row := fun u : Slot => u.1.1
  have onto (u : Slot) (hu : u ∈ room) : Surjective (row u) := by
    obtain ⟨_,A,eqn,_⟩ := hu
    exact fun x => ⟨A x,DFunLike.congr_fun eqn x⟩
  have reg : ContDiffOn ℝ ∞ row room := (contDiff_fst.comp contDiff_fst).contDiffOn
  have inv : ContDiffOn ℝ ∞ (fun u => metricRowRightInverse met (row u)) room :=
    (contMDiffOn_metricRowRightInverse (fun _ : Slot => met) row contMDiffOn_const
      reg.contMDiffOn (fun _ _ => positive) onto).contDiffOn
  have xi : Continuous (fun u : Slot => u.2.1) := continuous_snd.fst
  have mixed (f : Slot → StrongDual ℝ (E n)) (hf : Continuous f) :
      Continuous (fun u : Slot => mixedStressCovector tensor u.2.1 (f u)) := by
    unfold mixedStressCovector
    exact xi.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).continuous.comp hf)
  have realG (j : Fin 2) : ContinuousOn (fun u : Slot => registeredPolarGround tensor met u j) room := by
    have co := (mixed (fun u => u.2.2.1 j)
      ((continuous_apply j).comp continuous_snd.snd.fst)).continuousOn.clm_comp inv.continuousOn
    let sharp := (InnerProductSpace.toDual ℝ (E k)).symm
    exact (continuous_fst.snd.continuousOn).clm_apply
      (sharp.continuous.comp_continuousOn co)
  have cont : ContinuousOn column room := by
    exact ((continuous_snd.snd.snd.continuousOn.mul continuousOn_const).mul
      (((realG 0).norm.pow 2).add ((realG 1).norm.pow 2))).smul (mixed _ xi).continuousOn
  obtain ⟨K,paid⟩ := compact.exists_bound_of_continuousOn cont
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),
    fun u hu => (paid u hu).trans (le_max_right _ _),?_⟩
  intro ε hε
  obtain ⟨δ,pos,tiny⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont) ε hε
  refine ⟨δ/2,half_pos pos,?_⟩
  intro u v hu hv close
  have small : Dist.dist u v < δ := by rw [dist_eq_norm]; exact close.trans_lt (half_lt_self pos)
  simpa only [dist_eq_norm] using (tiny u hu v hv small).le

section Native
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {basis : Module.Basis (Fin n) ℝ (E n)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {ξ : E n × W → StrongDual ℝ (E n)} {anchor : E n × W}
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] {body : Set P}

def registeredAngularSlot (R N : NormalMeanChart S k F e σ)
    {basis : Module.Basis (Fin n) ℝ (E n)}
    {ξ : E n × W → StrongDual ℝ (E n)} {anchor : E n × W}
    (G : NativeAngularField (Z:=W) N basis (fderiv ℝ N.row) ξ anchor)
    (shift : E n → W) (read : P →L[ℝ] W) (ρ : ℝ)
    (z : E n) (θ : body) : Slot :=
  let pt := (z,shift z + ρ • read θ.val)
  ((R.row z,R.frame z),ξ pt,G.right pt,G.gaussianMass pt)

end Native

theorem registered_angular_integral_tolerance
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S,q ≠ 0 → 0 < met q q)
    (fee bound volumeFee : ℝ) (pos : 0 < volumeFee) :
    ∃ M₀ > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {basis : Module.Basis (Fin n) ℝ (E n)}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {ξ : E n × W → StrongDual ℝ (E n)} {anchor : E n × W}
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] {body : Set P}
      (R N : NormalMeanChart S k F e σ), R.stress = tensor → N.stress = R.stress →
      (∀ z ∈ R.domain, N.groundVector z = R.groundVector z) →
      (∀ z ∈ R.domain, R.metric z = met) →
      (∀ z ∈ R.domain, ∃ A : E k →L[ℝ] S,
        (R.row z).comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound) →
      ∀ (G : NativeAngularField (Z:=W) N basis (fderiv ℝ N.row) ξ anchor)
      (shift : E n → W) (read : P →L[ℝ] W) (ρ : ℝ)
      (law : Measure body) [IsFiniteMeasure law], IsCompact body → law.real univ ≤ volumeFee →
      ContDiffOn ℝ ∞ shift R.domain →
      (∀ z ∈ R.domain, ∀ θ : body, (z,shift z + ρ • read θ.val) ∈ G.guard) →
      ∀ y : R.domain,
      let slot : E n → body → Slot := registeredAngularSlot R N G shift read ρ
      let mark : E n → body → MeanAngularMark n := registeredAngularMark R N G shift read ρ
      let col := fun z : R.domain => R.primaryColumn z.val law (mark z.val)
      (∀ z : R.domain, ∀ θ, ‖slot z.val θ‖ ≤ fee) →
      (∀ z : R.domain, ∀ θ, ‖slot z.val θ - slot y.val θ‖ ≤ δ) →
      ‖col y‖ ≤ M₀ ∧ ∀ z, ‖col z-col y‖ ≤ ε := by
  obtain ⟨C,hC,maximal,move⟩ :=
    registered_polar_covector_compact (k:=k) tensor met positive fee bound
  refine ⟨C*volumeFee,mul_pos hC pos,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,small⟩ := move (ε/volumeFee) (div_pos hε pos)
  refine ⟨δ,hδ,?_⟩
  intro M _ _ _ F e σ basis W _ _ _ _ _ ξ anchor P _ _ _ _ _ body R N stress same ground fixed right G shift read ρ law _ compact size reg inside y
    slot mark col paid close
  have identity (z : R.domain) (θ : body) :
      R.primaryIntegrand z.val (mark z.val θ) = registeredPolarCovector tensor met (slot z.val θ) := by
    dsimp only [mark,registeredAngularMark]
    rw [R.complexColumnMark_value]
    simp only [NormalMeanChart.groundEnergy,NormalMeanChart.groundVector,stress,fixed _ z.property,
      registeredPolarCovector,registeredPolarGround,slot,registeredAngularSlot]
  have eligible (z : R.domain) (θ : body) : ‖slot z.val θ‖ ≤ fee ∧
      ∃ A : E k →L[ℝ] S,(slot z.val θ).1.1.comp A = ContinuousLinearMap.id ℝ (E k) ∧ ‖A‖ ≤ bound :=
    ⟨paid z θ,right z.val z.property⟩
  have integral (z : R.domain) : Integrable
      (fun θ => R.primaryIntegrand z.val (mark z.val θ)) law :=
    (registered_angular_column R N same ground compact law G shift read ρ reg inside).1 z.val z.property
  constructor
  · have top : ‖col y‖ ≤ C * law.real univ := by
      apply norm_integral_le_of_norm_le_const
      exact ae_of_all _ (fun θ => by rw [identity y θ]; exact maximal _ (eligible y θ))
    exact top.trans (mul_le_mul_of_nonneg_left size hC.le)
  intro z
  change ‖(∫ θ,R.primaryIntegrand z.val (mark z.val θ) ∂law) -
    (∫ θ,R.primaryIntegrand y.val (mark y.val θ) ∂law)‖ ≤ ε
  rw [← integral_sub (integral z) (integral y)]
  have each (θ : body) :
      ‖R.primaryIntegrand z.val (mark z.val θ) - R.primaryIntegrand y.val (mark y.val θ)‖ ≤ ε / volumeFee := by
    rw [identity z θ,identity y θ]
    exact small _ _ (eligible z θ) (eligible y θ) (close z θ)
  exact (norm_integral_le_of_norm_le_const (μ:=law) (ae_of_all _ each)).trans
    ((mul_le_mul_of_nonneg_left size (div_pos hε pos).le).trans_eq (div_mul_cancel₀ _ pos.ne'))

#print axioms registered_polar_covector_compact
#print axioms registered_angular_integral_tolerance
end CriticalEmbedding.Endpoint
