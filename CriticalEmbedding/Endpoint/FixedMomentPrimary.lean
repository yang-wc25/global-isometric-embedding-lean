import CriticalEmbedding.Endpoint.FixedMomentSampling
import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly
import CriticalEmbedding.Endpoint.GaussianPrimaryKernel

/-!
# Positive moment weights in the actual primary packet

The finite index set is fixed before spectral tests and their tolerances.
The two global positions at a selected material mark have the same
square root of its corrected weight. Position charges scale by its
square root, while Hermitian observations scale by the weight itself.
All comparison integrals below are over the original material law.
-/

noncomputable section
open Set Function Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation

variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure Θ} {φ : Θ → V} {N n : ℕ}
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

@[reducible] private local instance fmpChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance fmpChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance fmpFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])


/-- A centre weight is constant in the observation variable. Here α is
the amplitude at the chosen centre, before multiplication by the density
and the spatial Jacobian. The original two positions stay in the same chart. -/
def centerWeightedPrimary (G : GlobalSamplingPrimary Θ n M) (α density jac strength : ℝ) :
    GlobalSamplingPrimary Θ n M :=
  G.reweight (fun _ ↦ jac*density*max 0 (α^2*strength))

theorem centerWeightedPrimary_nonneg_part (α s : ℝ) :
    max 0 (α^2*s) = α^2*max 0 s := by
  rcases le_total 0 s with hs | hs
  · rw [max_eq_right (mul_nonneg (sq_nonneg α) hs),max_eq_right hs]
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) hs),max_eq_left hs,mul_zero]

/-- The same factor works for both angular fields, including a zero
density or vanishing centre amplitude. It never divides by the mask. -/
theorem centerWeightedPrimary_fields (G : GlobalSamplingPrimary Θ n M)
    (α density jac strength weight : ℝ) (ha : 0 ≤ α) (hj : 0 ≤ jac) (hw : 0 ≤ weight) (θ : Θ) :
    let U := centerWeightedPrimary G α density jac strength
    let t := weight*(density*max 0 strength)
    Real.sqrt weight • U.realPosition θ =
      Real.sqrt jac • (Real.sqrt t • (α • G.realPosition θ)) ∧
    Real.sqrt weight • U.imagPosition θ =
      Real.sqrt jac • (Real.sqrt t • (α • G.imagPosition θ)) := by
  intro U t
  have scalars : Real.sqrt weight * Real.sqrt (jac*density*max 0 (α^2*strength)) =
      Real.sqrt jac * (Real.sqrt t * α) := by
    rw [centerWeightedPrimary_nonneg_part,← Real.sqrt_mul hw]
    have eq : weight*(jac*density*(α^2*max 0 strength)) = jac*(α^2*t) := by
      unfold t
      ring
    rw [eq,Real.sqrt_mul hj,Real.sqrt_mul (sq_nonneg α),Real.sqrt_sq ha,mul_comm α]
  have scaled (v : M → Y) :
      Real.sqrt weight • (Real.sqrt (jac*density*max 0 (α^2*strength)) • v) =
        Real.sqrt jac • (Real.sqrt t • (α • v)) := by
    rw [smul_smul,scalars,mul_smul,mul_smul]
  exact ⟨scaled _,scaled _⟩

/-- Chart observations read the centre factor exactly once as a square.
The observation point z need not equal the centre. -/
theorem centerWeightedPrimary_chartMean (G : GlobalSamplingPrimary Θ n M)
    (α density jac strength : ℝ) (hd : 0 ≤ density) (hj : 0 ≤ jac)
    (e : OpenPartialHomeomorph M X) (θ : Θ) (z u v : X) :
    (centerWeightedPrimary G α density jac strength).chartMean e θ z u v =
      jac*density*(α^2*max 0 strength)*G.chartMean e θ z u v := by
  have price : 0 ≤ jac*density*max 0 (α^2*strength) :=
    mul_nonneg (mul_nonneg hj hd) (le_max_left _ _)
  let T : GlobalSamplingPrimary (Fin 1) n M :=
    { realPosition := fun _ ↦ G.realPosition θ
      imagPosition := fun _ ↦ G.imagPosition θ
      realSmooth := fun _ ↦ G.realSmooth θ
      imagSmooth := fun _ ↦ G.imagSmooth θ }
  have read : (centerWeightedPrimary G α density jac strength).chartMean e θ z =
      (jac*density*max 0 (α^2*strength)) • G.chartMean e θ z :=
    T.chartMean_reweight (fun _ ↦ jac*density*max 0 (α^2*strength)) (fun _ ↦ price) e 0 z
  rw [read,centerWeightedPrimary_nonneg_part]
  rfl

/-- All grades are evaluated at the same moving centre. This identity
permits the complete centre mask to enter the finite mean recursion
before any derivatives of the coefficient functions are taken. -/
theorem centerWeightedPrimary_history (G : GlobalSamplingPrimary Θ n M)
    (α density jac d : ℝ) (hd : 0 ≤ density) (hj : 0 ≤ jac) (a : Fin N → ℝ)
    (positive : 0 ≤ ∑ j, d^j.val*a j)
    (e : OpenPartialHomeomorph M X) (θ : Θ) (z u v : X) :
    (centerWeightedPrimary G α density jac (∑ j, d^j.val*a j)).chartMean e θ z u v =
      ∑ j, d^j.val*(jac*density*(α^2*a j)*G.chartMean e θ z u v) := by
  rw [centerWeightedPrimary_chartMean G _ _ _ _ hd hj,max_eq_right positive,
    Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Singleton index sets allow the existing physical packet constructor
to use arbitrary positive corrected masses, including coincident marks. -/
def fixedLabelCells (N : ℕ) : MeanSamplingCells (Fin N) 1 where
  count := N
  origin := id
  cell i := {i}
  measurable i := measurableSet_singleton i
  partition i := ⟨i,rfl,fun _ h ↦ h.symm⟩
  close i x h := by
    change dist x i < 1
    rw [mem_singleton_iff.mp h,dist_self] <;> exact zero_lt_one

namespace PositiveMomentRule
variable (R : PositiveMomentRule μ φ N)

/-- Index masses of the chosen rule. Its nodes still lie in the
original material space, and its exact moments use the original law. -/
def indexMass : Measure (Fin N) := Measure.sum (fun i ↦ ENNReal.ofReal (R.weight i) • Measure.dirac i)

instance indexMass_probability : IsProbabilityMeasure R.indexMass := by
  constructor
  rw [indexMass,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (R.positive i).le),R.total,ENNReal.ofReal_one]

@[simp] theorem indexMass_singleton (i : Fin N) : R.indexMass {i} = ENNReal.ofReal (R.weight i) := by
  classical
  rw [indexMass,Measure.sum_apply _ (measurableSet_singleton i),tsum_fintype]
  rw [Finset.sum_eq_single i]
  · simp [Measure.smul_apply,Measure.dirac_apply]
  · intro j _ ne
    simp [Measure.smul_apply,Measure.dirac_apply,ne]
  · simp

@[simp] theorem index_weight (i : Fin N) : (fixedLabelCells N).weight R.indexMass i = R.weight i := by
  change (R.indexMass {i}).toReal = R.weight i
  rw [R.indexMass_singleton,ENNReal.toReal_ofReal (R.positive i).le]

/-- Corrected positions, with the selected marks allowed to coincide. -/
def positions (G : GlobalSamplingPrimary Θ n M) : GlobalSamplingPrimary (Fin N) n M :=
  (G.select R.node).reweight R.weight

theorem indexed_positions (G : GlobalSamplingPrimary Θ n M) :
    (fixedLabelCells N).positions R.indexMass id (G.select R.node) = R.positions G := by
  have weights : (fixedLabelCells N).weight R.indexMass = R.weight := funext R.index_weight
  unfold MeanSamplingCells.positions positions
  rw [weights] <;> rfl

def weightField (G : GlobalSamplingPrimary Θ n M) (w : Fin N → ℝ) : QuarticWeight n M :=
  (fixedLabelCells N).weightField R.indexMass id (G.select R.node) w

@[simp] theorem realField (G : GlobalSamplingPrimary Θ n M) (w : Fin N → ℝ) (i : Fin N) :
    (R.weightField G w).realField i = Real.sqrt (R.weight i) • G.realPosition (R.node i) := by
  change ((fixedLabelCells N).positions R.indexMass id (G.select R.node)).realPosition i = _
  rw [R.indexed_positions] <;> rfl

@[simp] theorem imagField (G : GlobalSamplingPrimary Θ n M) (w : Fin N → ℝ) (i : Fin N) :
    (R.weightField G w).imagField i = Real.sqrt (R.weight i) • G.imagPosition (R.node i) := by
  change ((fixedLabelCells N).positions R.indexMass id (G.select R.node)).imagPosition i = _
  rw [R.indexed_positions] <;> rfl

/-- The same positive mass multiplies the complete Hermitian tensor
on every observing chart, including both velocity quadratures. -/
theorem hermitian_diagonal (G : GlobalSamplingPrimary Θ n M) (e : OpenPartialHomeomorph M X) (y : X) :
    (∑ i, (R.positions G).chartMean e i y) = ∑ i, R.weight i • G.chartMean e (R.node i) y := by
  apply Finset.sum_congr rfl
  intro i _
  exact (G.select R.node).chartMean_reweight R.weight (fun i ↦ (R.positive i).le) e i y

/-- Keep the literal cubic-stage register of the old sample: no
reindexing by the positions of the marks is performed. -/
theorem registered_zero (G : GlobalSamplingPrimary Θ n M) (w : Fin N → ℝ)
    (phase : (ℕ ⊕ ℕ) → X → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    let lift := LiftedWeightCarriers.integer (R.weightField G w) sampledPrimaryLabel phase wave
    formalTrigMean (physicalGramCoefficients lift lift e z u v) =
      (∑ i, R.weight i • G.chartMean e (R.node i) z) u v := by
  intro lift
  rw [←R.hermitian_diagonal,←R.indexed_positions]
  simpa only [lift, PositiveMomentRule.weightField, ContinuousLinearMap.sum_apply] using!
    sampled_registered_zero_coefficient (fixedLabelCells N) R.indexMass id (G.select R.node) w phase wave e z u v

/-- The total amplitude of the corrected positions costs at most sqrt N
even when the good representatives depend on the reached state. -/
theorem sqrt_weight_sum : ∑ i, Real.sqrt (R.weight i) ≤ Real.sqrt N := by
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=fun i ↦ Real.sqrt (R.weight i))
    (f:=fun _ ↦ (1:ℝ)) (g:=R.weight) Finset.univ (fun _ _ ↦ zero_le_one) (fun i _ ↦ (R.positive i).le)
    (fun i _ ↦ by rw [Real.sq_sqrt (R.positive i).le,one_mul])
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,R.total] at cs
  exact Real.le_sqrt_of_sq_le cs

theorem sqrt_weight_budget {b : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C) (small : ∀ i, b i ≤ C) :
    (∑ i, Real.sqrt (R.weight i)*b i) ≤ Real.sqrt N*C := by
  calc
    _ ≤ ∑ i, Real.sqrt (R.weight i)*C := Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_left (small i) (Real.sqrt_nonneg _))
    _ = (∑ i, Real.sqrt (R.weight i))*C := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right R.sqrt_weight_sum hC

end PositiveMomentRule

/-- Rescaling one position by a constant rescales its zeroth-order
observation and all the higher native derivatives. -/
theorem nativePacketBound_nonnegative_smul {f : M → Y} (smooth : ContMDiff IM IY ∞ f)
    {e : OpenPartialHomeomorph M X} (he : e ∈ IsManifold.maximalAtlas IM ∞ M) {z : X} (hz : z ∈ e.target)
    {m : ℕ} {δ C a : ℝ} (nonneg : 0 ≤ a) (bound : NativePacketBound e z m δ f C) :
    NativePacketBound e z m δ (a • f) (a*C) := by
  refine ⟨?_,?_⟩
  · change ‖a • f (e.symm z)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nonneg]
    exact mul_le_mul_of_nonneg_left bound.1 nonneg
  · intro k hk
    have reg := ((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le
      (show ((k+1:ℕ):ℕ∞ω) ≤ ∞ by simp)
    change δ^k*‖iteratedFDerivWithin ℝ (k+1) (a • (f ∘ (e.symm : X → M))) e.target z‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply reg e.open_target.uniqueDiffOn hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg nonneg]
    calc
      _ = a*(δ^k*‖iteratedFDerivWithin ℝ (k+1) (f ∘ (e.symm : X → M)) e.target z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound.2 k hk) nonneg

/-- The linear strain uses one derivative of the varied position, so it
scales by exactly one square root of the quadrature mass. -/
theorem primary_strain_smul (F U : M → Y) (smooth : ContMDiff IM IY ∞ U) (σ a : ℝ)
    (e : OpenPartialHomeomorph M X) (u v z : X) :
    quarticPacketComponent e u v (linearStrain (I:=IM) σ F (a • U)) z =
      a*quarticPacketComponent e u v (linearStrain (I:=IM) σ F U) z := by
  let x := e.symm z
  let p := inverseChartTangent e z u
  let q := inverseChartTangent e z v
  change σ⁻¹*(inner ℝ (actualVelocity (I:=IM) F x p) (actualVelocity (I:=IM) (a • U) x q)+
      inner ℝ (actualVelocity (I:=IM) (a • U) x p) (actualVelocity (I:=IM) F x q)) = _
  unfold actualVelocity
  rw [ambientDerivative_const_rescale U smooth a x]
  change σ⁻¹*(inner ℝ (actualVelocity (I:=IM) F x p) (a • actualVelocity (I:=IM) U x q)+
      inner ℝ (a • actualVelocity (I:=IM) U x p) (actualVelocity (I:=IM) F x q)) =
    a*(σ⁻¹*(inner ℝ (actualVelocity (I:=IM) F x p) (actualVelocity (I:=IM) U x q)+
      inner ℝ (actualVelocity (I:=IM) U x p) (actualVelocity (I:=IM) F x q)))
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

theorem primary_jet_nonnegative_smul {f : X → ℝ} {k : ℕ} {z : X} {a δ C : ℝ} (ha : 0 ≤ a)
    (row : QuarticComponentJet f z k δ C) : Nonempty (QuarticComponentJet (a • f) z k δ (a*C)) := by
  refine ⟨⟨row.window,row.isOpen,row.mem,row.reg.const_smul a,?_⟩⟩
  rw [iteratedFDerivWithin_const_smul_apply row.reg row.isOpen.uniqueDiffOn row.mem,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  calc
    _ = a*(δ^k*‖iteratedFDerivWithin ℝ k f row.window z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left row.bound ha

namespace PositiveMomentRule
variable (R : PositiveMomentRule μ φ N)
variable (G : GlobalSamplingPrimary Θ n M) (w : Fin N → ℝ) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (m d : ℕ)

/-- Derive both quadrature rows and the full first-weight block charges
from unweighted pointwise geometry. The factor sqrt N is paid before
the spectral representatives or their corrected weights are chosen. -/
def primaryCosts (hw : ∀ i, w i ≠ 0) (position : «ι» → X → ℝ) (strain : «ι» → X → ℕ → ℝ)
    (geometry : ∀ b z, z ∈ site.obs b → ∀ i,
      NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ (G.realPosition (R.node i)) (position b z) ∧
      NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ (G.imagPosition (R.node i)) (position b z))
    (variation : ∀ b z, z ∈ site.obs b → ∀ i k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
        (linearStrain (I:=IM) site.σ site.reference (G.realPosition (R.node i))) y) z k site.δ (strain b z k*(‖u‖*‖v‖))))
    (K fee : ℝ) (pos : ∀ b z, z ∈ site.obs b → 0 ≤ position b z) (err : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, 0 ≤ strain b z k)
    (movement : ∀ b z, z ∈ site.obs b → |Real.sqrt site.amplitude| * (Real.sqrt N*position b z) ≤
      K*(site.amplitude^(((0:ℝ)+1)/2-1/40)*site.δ^(-3*(0:ℝ)/2)))
    (last : ∀ b z, z ∈ site.obs b → ∀ k ≤ m, |Real.sqrt site.amplitude| * (Real.sqrt N*strain b z k) ≤
      fee*site.amplitude^(2+1/8:ℝ)) :
    SampledPrimaryCosts (fixedLabelCells N) R.indexMass id (G.select R.node) w site m d K fee where
  wave_ne := hw
  value b z i := Real.sqrt (R.weight i)*position b z
  error b z k i := Real.sqrt (R.weight i)*strain b z k
  native := by
    intro b z hz i
    rw [R.indexed_positions]
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have inside := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    obtain ⟨re,im⟩ := geometry b z hz i
    exact ⟨nativePacketBound_nonnegative_smul (G.realSmooth _) he inside (Real.sqrt_nonneg _) re,
      nativePacketBound_nonnegative_smul (G.imagSmooth _) he inside (Real.sqrt_nonneg _) im⟩
  homogeneous := by
    intro b z hz i k hk u v
    rw [R.indexed_positions]
    let a := Real.sqrt (R.weight i)
    let L := fun y ↦ quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=IM) site.σ site.reference (G.realPosition (R.node i))) y
    have read : (fun y ↦ quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=IM) site.σ site.reference ((R.positions G).realPosition i)) y) = a • L :=
      funext fun y ↦ primary_strain_smul site.reference _ (G.realSmooth _) site.σ a (site.chart b) u v y
    rw [read,mul_assoc]
    exact primary_jet_nonnegative_smul (Real.sqrt_nonneg _) (variation b z hz i k hk u v).some
  movement := by
    intro b z hz
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_left (R.sqrt_weight_budget (pos b z hz) (fun _ ↦ le_rfl)) (abs_nonneg _)).trans (movement b z hz)
  comparison := by
    intro b z hz k hk
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_left (R.sqrt_weight_budget (err b z hz k hk) (fun _ ↦ le_rfl)) (abs_nonneg _)).trans (last b z hz k hk)

/-- The full number of labels pays every chart's actual active count
with zero exponent of h. The placement assumption is imposed only on
the source fields before multiplication by their positive weights. -/
def primaryCover {K fee : ℝ}
    (cost : SampledPrimaryCosts (fixedLabelCells N) R.indexMass id (G.select R.node) w site m d K fee)
    (source : Fin N → «ι») (body : Fin N → Set X)
    (closed : ∀ i, IsClosed ((site.chart (source i)).symm '' body i))
    (off : ∀ i x, x ∉ (site.chart (source i)).symm '' body i →
      G.realPosition (R.node i) x = 0 ∧ G.imagPosition (R.node i) x = 0) :
    MixedPrimaryCover site (cost.components (fixedLabelCells N) R.indexMass id (G.select R.node) w).selected := by
  refine cost.cover (fixedLabelCells N) R.indexMass id (G.select R.node) w source body closed ?_ ?_ (N:ℝ≥0) 0 ?_
  · intro i
    rw [R.indexed_positions]
    apply closure_minimal _ (closed i)
    intro x hit
    by_contra outside
    apply hit
    change Real.sqrt (R.weight i) • G.realPosition (R.node i) x = 0
    rw [(off i x outside).1,smul_zero]
  · intro i
    rw [R.indexed_positions]
    apply closure_minimal _ (closed i)
    intro x hit
    by_contra outside
    apply hit
    change Real.sqrt (R.weight i) • G.imagPosition (R.node i) x = 0
    rw [(off i x outside).2,smul_zero]
  · intro b z _
    have count : (activeIntegerPacketModes site.chart source body b z).card ≤ N := by
      simpa using (Finset.card_le_univ (activeIntegerPacketModes site.chart source body b z))
    simpa using! (show ((activeIntegerPacketModes site.chart source body b z).card:ℝ) ≤ (N:ℝ) by exact_mod_cast count)

end PositiveMomentRule

section Observations
variable {Θ V : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {φ : Θ → V} {N m : ℕ}
variable {Γ : Type*} [PseudoMetricSpace Γ] [CompactSpace Γ]
variable (R : PositiveMomentRule μ φ N) (A : GlobalPrimaryObservations Γ «ι» Θ n M m)

/-- The finite Hermitian diagonal on the original observing atlas.
Weights cannot move with spatial differentiation. -/
def PositiveMomentRule.diagonal (p : Γ) (b : «ι») (y : X) : ChartForm X :=
  ∑ i, (R.positions (A.primary p)).chartMean (A.chart b) i y

theorem PositiveMomentRule.diagonal_eq (p : Γ) (b : «ι») :
    R.diagonal A p b = fun y ↦ ∑ i, R.weight i • (A.family.atInput p b).field (R.node i) y :=
  funext fun y ↦ R.hermitian_diagonal (A.primary p) (A.chart b) y

theorem PositiveMomentRule.diagonal_regular (p : Γ) (b : «ι») :
    ContDiffOn ℝ ∞ (R.diagonal A p b) (A.chart b).target := by
  rw [R.diagonal_eq]
  exact ContDiffOn.sum fun i _ ↦ ((A.family.atInput p b).regular (R.node i)).const_smul _

theorem PositiveMomentRule.diagonal_jet (p : Γ) (b : «ι») (y : X) (hy : y ∈ (A.chart b).target) (k : ℕ) :
    iteratedFDeriv ℝ k (R.diagonal A p b) y = ∑ i, R.weight i • (A.family.atInput p b).jet k y (R.node i) := by
  let a := A.family.atInput p b
  have reg (i : Fin N) : ContDiffAt ℝ k (a.field (R.node i)) y :=
    ((a.regular _).contDiffAt ((A.chart b).open_target.mem_nhds hy)).of_le (by simp)
  rw [R.diagonal_eq,iteratedFDeriv_fun_sum_apply (fun i _ ↦ (reg i).const_smul (R.weight i))]
  exact Finset.sum_congr rfl (fun i _ ↦ iteratedFDeriv_const_smul_apply' (reg i))

/-- Each tested spatial derivative can have its own affine approximation
in the *same* finite moment space. The rule pays every such actual
derivative by twice that approximation error, without increasing N. -/
theorem PositiveMomentRule.diagonal_error_jet (hi : Integrable φ μ) (p : Γ) (b : «ι») {z : X} (hz : z ∈ A.window b)
    {k : ℕ} (hk : k ≤ m) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (L : V →L[ℝ] (X [×k]→L[ℝ] (ChartForm X))) (c : X [×k]→L[ℝ] (ChartForm X))
    (close : ∀ θ, ‖(A.family.atInput p b).jet k z θ-(c+L (φ θ))‖ ≤ η)
    (u v : X) :
    Nonempty (QuarticComponentJet (fun y ↦ R.diagonal A p b y u v-A.continuum μ p b y u v)
      z k δ ((δ^k*(2*η))*(‖u‖*‖v‖))) := by
  let a := A.family.atInput p b
  have seen := A.inside b hz
  have openO := (A.chart b).open_target
  have reg := ((R.diagonal_regular A p b).of_le (show (k:ℕ∞ω) ≤ ∞ by simp)).sub
    ((a.mean_regular μ).of_le (by exact_mod_cast hk))
  have estimate := R.error_of_affine_approximation L c (a.jet k z) hi (a.jet_integrable μ k (by omega) seen) hη close
  apply quadrature_bilinear_jet openO seen (reg z seen) hδ
  change δ^k * ‖iteratedFDeriv ℝ k (R.diagonal A p b - a.mean μ) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply (((R.diagonal_regular A p b).contDiffAt (openO.mem_nhds seen)).of_le (by simp))
    (((a.mean_regular μ).contDiffAt (openO.mem_nhds seen)).of_le (by exact_mod_cast hk)),
    R.diagonal_jet A p b z seen k,a.mean_jet μ k (by omega) seen]
  exact mul_le_mul_of_nonneg_left estimate (pow_nonneg hδ k)

end Observations

section Gaussian
open GaussianPrimary

/-- The full, unmodulated Gaussian velocity operators in normalized
offset coordinates. The second sign is the sign convention of the
integer Fourier sine coefficient. -/
def gaussianSlowPair (ξ : X →L[ℝ] ℝ) (a b : X → Y) (d : ℝ) (y : X) :
    (X →L[ℝ] Y) × (X →L[ℝ] Y) :=
  let grad := fun f : X → Y ↦ fderiv ℝ f y-(innerSL ℝ y).smulRight (f y)
  (envelope y • (d • grad a - ξ.smulRight (b y)),
    -(envelope y • (d • grad b + ξ.smulRight (a y))))

theorem gaussianSlowPair_apply (ξ : X →L[ℝ] ℝ) (a b : X → Y) (d : ℝ) (y u : X) :
    ((gaussianSlowPair ξ a b d y).1 u,(gaussianSlowPair ξ a b d y).2 u) =
    (envelope y • realRow ξ a b d y u,-(envelope y • imagRow ξ a b d y u)) := by
  simp [gaussianSlowPair,realRow,imagRow,envelopeRow,innerSL_apply_apply]

private theorem rotate_back_rows (t a : ℝ) (U V : Y) :
    let x := a • (Real.cos t • U-Real.sin t • V)
    let y := a • (Real.sin t • U+Real.cos t • V)
    (Real.cos t • x-(-Real.sin t) • y,Real.sin t • x-Real.cos t • y) = (a • U,-(a • V)) := by
  intro x y
  have id := Real.sin_sq_add_cos_sq t
  apply Prod.ext
  · calc
      _ = (Real.sin t^2+Real.cos t^2) • (a • U) := by dsimp only [x,y]; module
      _ = _ := by rw [id,one_smul]
  · calc
      _ = (Real.sin t^2+Real.cos t^2) • (-(a • V)) := by dsimp only [x,y]; module
      _ = _ := by rw [id,one_smul]

variable (R : PositiveMomentRule μ φ N) (G : GlobalSamplingPrimary Θ n M) (wave : Fin N → ℝ)

/-- Both full native velocities of exactly the fields used for the
quadrature. The phases are tested against the actual material carrier
at the observing point. The placement germs are imposed before any
differentiation or weight selection. -/
theorem PositiveMomentRule.gaussian_full_velocities
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (tab : WeightCarrierTable (R.weightField G wave)) (i : Fin N)
    (ξ : X →L[ℝ] ℝ) (a b : X → Y) (d : ℝ) (hd : d ≠ 0) (z y : X)
    (seen : z+d • y ∈ e.target)
    (atReal : (G.realPosition (R.node i) ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)] GaussianPrimary.realPosition ξ a b z d)
    (atImag : (G.imagPosition (R.node i) ∘ (e.symm : X → M)) =ᶠ[𝓝 (z+d • y)] GaussianPrimary.imagPosition ξ a b z d)
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y)
    (phase : tab.phase i (z+d • y) = Complex.exp (((GaussianPrimary.phase ξ z (z+d • y)/d^2:ℝ):ℂ)*Complex.I)) :
    let ops := fullIntegerVelocityOperators tab e (z+d • y) (some i)
    ops = (Real.sqrt (R.weight i) • (gaussianSlowPair ξ a b d y).1,
      Real.sqrt (R.weight i) • (gaussianSlowPair ξ a b d y).2) := by
  intro ops
  let x := z+d • y
  let t := GaussianPrimary.phase ξ z x/d^2
  let mass := Real.sqrt (R.weight i)
  have inv : (tab.phase i x)⁻¹ = Complex.exp (((-t:ℝ):ℂ)*Complex.I) := by
    rw [phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
  have first (u : X) : weightChartVelocity e ((R.weightField G wave).realField i) x u =
      (mass*envelope y) • (Real.cos t • realRow ξ a b d y u-Real.sin t • imagRow ξ a b d y u) := by
    rw [R.realField]
    unfold weightChartVelocity actualVelocity
    rw [ambientDerivative_const_rescale _ (G.realSmooth _) mass (e.symm x)]
    change mass • actualVelocity (I:=IM) (G.realPosition (R.node i)) (e.symm x) (inverseChartTangent e x u) = _
    unfold actualVelocity inverseChartTangent
    erw [←fderiv_chart_repr_apply (G.realPosition (R.node i)) e he (show x ∈ e.target from seen) ((G.realSmooth _).contMDiffAt.mdifferentiableAt (by simp)) u,
      atReal.fderiv_eq (𝕜:=ℝ),(position_derivatives ξ a b hd z y u ha hb).1,smul_smul]
  have second (u : X) : weightChartVelocity e ((R.weightField G wave).imagField i) x u =
      (mass*envelope y) • (Real.sin t • realRow ξ a b d y u+Real.cos t • imagRow ξ a b d y u) := by
    rw [R.imagField]
    unfold weightChartVelocity actualVelocity
    rw [ambientDerivative_const_rescale _ (G.imagSmooth _) mass (e.symm x)]
    change mass • actualVelocity (I:=IM) (G.imagPosition (R.node i)) (e.symm x) (inverseChartTangent e x u) = _
    unfold actualVelocity inverseChartTangent
    erw [←fderiv_chart_repr_apply (G.imagPosition (R.node i)) e he (show x ∈ e.target from seen) ((G.imagSmooth _).contMDiffAt.mdifferentiableAt (by simp)) u,
      atImag.fderiv_eq (𝕜:=ℝ),(position_derivatives ξ a b hd z y u ha hb).2,smul_smul]
  have point (u : X) : (ops.1 u,ops.2 u) =
      (mass • (gaussianSlowPair ξ a b d y).1 u,mass • (gaussianSlowPair ξ a b d y).2 u) := by
    let c := (tab.phase i x)⁻¹
    let re := weightChartVelocity e ((R.weightField G wave).realField i) x u
    let im := weightChartVelocity e ((R.weightField G wave).imagField i) x u
    change (c.re • re-c.im • im,(-c.im) • re-c.re • im) = _
    have slow := gaussianSlowPair_apply ξ a b d y u
    dsimp only [c,re,im]
    rw [inv,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,neg_neg,first,second]
    rw [rotate_back_rows t (mass*envelope y)]
    have pairEq := congrArg (fun v : Y × Y ↦ (mass • v.1, mass • v.2)) slow.symm
    simpa only [smul_smul, smul_neg] using pairEq
  apply Prod.ext
  · exact ContinuousLinearMap.ext (fun u ↦ congrArg Prod.fst (point u))
  · exact ContinuousLinearMap.ext (fun u ↦ congrArg Prod.snd (point u))

/-- Rescaling the normalized offset is charged at its actual width.
All orders, including order zero, fit the same positive factor even if
the mixed observation width is larger than the old Gaussian width. -/
theorem forcingJet_of_normalized_offset {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : X → B) (z : X) (d ell : {t : ℝ // 0 < t}) (m : ℕ) (Ω Z : Set X)
    (regular : ContDiff ℝ ∞ f) (C : ℝ) (nonnegative : 0 ≤ C)
    (paid : ∀ k ≤ m, ∀ x ∈ Z, ‖iteratedFDeriv ℝ k f (offset z d x)‖ ≤ C) :
    ForcingJet m ell Ω Z (fun x ↦ f (offset z d x)) ((max 1 ((ell:ℝ)/d))^m*C) := by
  have one : (1:ℝ) ≤ max 1 ((ell:ℝ)/d) := le_max_left _ _
  have sm : ContDiff ℝ ∞ (fun x : X ↦ f (offset z d x)) :=
    regular.comp (contDiff_id.sub contDiff_const |>.const_smul ((d:ℝ)⁻¹))
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),mul_nonneg (pow_nonneg (zero_le_one.trans one) _) nonnegative,?_⟩
  intro k hk x hx
  have call := physicalIncrement_iteratedFDeriv (V:=B) d (d:ℝ)⁻¹ z f k isOpen_univ
    (regular.contDiffOn.of_le (by simp)) (mem_univ ((d:ℝ)⁻¹ • (x-z)))
  simp only [mul_inv_cancel₀ d.property.ne',one_smul,one_mul] at call
  rw [show iteratedFDeriv ℝ k (fun x ↦ f (offset z d x)) x = ((d:ℝ)⁻¹)^k •
        iteratedFDeriv ℝ k f (offset z d x) from call,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr d.property.le) k)]
  calc
    _ = ((ell:ℝ)/d)^k*‖iteratedFDeriv ℝ k f (offset z d x)‖ := by rw [div_eq_mul_inv,mul_pow]; ring
    _ ≤ (max 1 ((ell:ℝ)/d))^m*C := mul_le_mul
      ((pow_le_pow_left₀ (div_nonneg ell.property.le d.property.le) (le_max_right _ _) k).trans
        (pow_le_pow_right₀ one hk)) (paid k hk x hx) (norm_nonneg _) (pow_nonneg (zero_le_one.trans one) _)

end Gaussian

section GaussianTables
open GaussianPrimary

/-- A common compact menu of normalized operator profiles gives one
spatial jet fee before any of its material parameters is specified. -/
theorem exists_normalized_profile_fee {P B : Type*} [TopologicalSpace P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : P → X → B) (K : Set (P × X)) (compact : IsCompact K) (m : ℕ)
    (joint : ∀ k ≤ m, ContinuousOn (fun t : P × X ↦ iteratedFDeriv ℝ k (f t.1) t.2) K) :
    ∃ C > 0, ∀ p y, (p,y) ∈ K → ∀ k ≤ m, ‖iteratedFDeriv ℝ k (f p) y‖ ≤ C := by
  have paid (i : Fin (m+1)) := compact.exists_bound_of_continuousOn
    (f:=fun t : P × X ↦ iteratedFDeriv ℝ i.val (f t.1) t.2) (joint i.val (by omega))
  choose limit bounded using paid
  let C := 1+∑ i, |limit i|
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro p y hit k hk
  let i : Fin (m+1) := ⟨k,by omega⟩
  have one : |limit i| ≤ ∑ j, |limit j| := Finset.single_le_sum (fun j _ ↦ abs_nonneg (limit j)) (Finset.mem_univ i)
  exact (bounded i (p,y) hit).trans ((le_abs_self _).trans (one.trans (by show ∑ j, |limit j| ≤ 1 + ∑ j, |limit j|; linarith)))

variable (R : PositiveMomentRule μ φ N) (G : GlobalSamplingPrimary Θ n M) (wave : Fin N → ℝ)
variable (e : OpenPartialHomeomorph M (E n)) (tab : WeightCarrierTable (R.weightField G wave))

/-- Placements of the *unweighted* global positions on a real native
cell. The corrected weight can be taken after selecting the mark. Each
carrier may have its own actual wavelength and phase covector. -/
structure GaussianPrimaryPlacements (Ω : Set X) where
  width : Fin N → {s : ℝ // 0 < s}
  center : Fin N → X
  phaseCovector : Fin N → X →L[ℝ] ℝ
  reAmplitude : Fin N → X → Y
  imAmplitude : Fin N → X → Y
  reSmooth : ∀ i, ContDiff ℝ ∞ (reAmplitude i)
  imSmooth : ∀ i, ContDiff ℝ ∞ (imAmplitude i)
  realGerm : ∀ i x, x ∈ Ω → (G.realPosition (R.node i) ∘ (e.symm : X → M)) =ᶠ[𝓝 x]
    GaussianPrimary.realPosition (phaseCovector i) (reAmplitude i) (imAmplitude i) (center i) (width i)
  imagGerm : ∀ i x, x ∈ Ω → (G.imagPosition (R.node i) ∘ (e.symm : X → M)) =ᶠ[𝓝 x]
    GaussianPrimary.imagPosition (phaseCovector i) (reAmplitude i) (imAmplitude i) (center i) (width i)
  carrier : ∀ i x, x ∈ Ω → tab.phase i x =
    Complex.exp (((GaussianPrimary.phase (phaseCovector i) (center i) x / (width i:ℝ)^2:ℝ):ℂ)*Complex.I)

namespace GaussianPrimaryPlacements

variable {R G wave e tab} {Ω : Set (E n)} («D» : GaussianPrimaryPlacements R G wave e tab Ω)

def slow (i : Fin N) (y : X) := gaussianSlowPair («D».phaseCovector i) («D».reAmplitude i) («D».imAmplitude i) («D».width i) y

theorem slow_regular (i : Fin N) : ContDiff ℝ ∞ («D».slow i) := by
  have derivative (f : X → Y) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun y : X ↦ fderiv ℝ f y-(innerSL ℝ y).smulRight (f y)) := by
    have A := hf.fderiv_right (m:=∞) (by simp)
    have B : ContDiff ℝ ∞ fun y : X ↦ (innerSL ℝ y).smulRight (f y) :=
      ((ContinuousLinearMap.smulRightL ℝ X Y).comp (innerSL ℝ (E := X))).contDiff.clm_apply hf
    exact A.sub B
  have rank (f : X → Y) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun y ↦ («D».phaseCovector i).smulRight (f y)) :=
    ((ContinuousLinearMap.smulRightL ℝ X Y) («D».phaseCovector i)).contDiff.comp hf
  exact (envelope_smooth.smul (((derivative _ («D».reSmooth i)).const_smul («D».width i:ℝ)).sub
    (rank _ («D».imSmooth i)))).prodMk ((envelope_smooth.smul (((derivative _ («D».imSmooth i)).const_smul («D».width i:ℝ)).add
      (rank _ («D».reSmooth i)))).neg)

theorem read (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (inChart : Ω ⊆ e.target) (i : Fin N) (x : X) (hx : x ∈ Ω) :
    let y := offset («D».center i) («D».width i) x
    fullIntegerVelocityOperators tab e x (some i) =
      (Real.sqrt (R.weight i) • («D».slow i y).1, Real.sqrt (R.weight i) • («D».slow i y).2) := by
  intro y
  have eval : «D».center i+(«D».width i:ℝ) • y=x := by
    dsimp only [y,offset]
    rw [smul_smul,mul_inv_cancel₀ («D».width i).property.ne',one_smul] <;> abel
  have call := R.gaussian_full_velocities G wave e he tab i («D».phaseCovector i) («D».reAmplitude i) («D».imAmplitude i)
    («D».width i) («D».width i).property.ne' («D».center i) y (by rw [eval]; exact inChart hx)
    (by rw [eval]; exact «D».realGerm i x hx) (by rw [eval]; exact «D».imagGerm i x hx)
    ((«D».reSmooth i).differentiable (by simp) y) ((«D».imSmooth i).differentiable (by simp) y)
    (by rw [eval]; exact «D».carrier i x hx)
  simpa only [eval,slow] using call

/-- The real Gaussian strain tested by the two actual tangent slots of the
comparison map. All trigonometric factors here are still present: this
linear variation is a single oscillatory position, unlike its Hermitian
self term. -/
def projectedStrain (F : M → Y) (σ : ℝ) (i : Fin N) (u v x : X) : ℝ :=
  let y := GaussianPrimary.offset («D».center i) («D».width i) x
  let t := GaussianPrimary.phase («D».phaseCovector i) («D».center i) x/(«D».width i:ℝ)^2
  let re := GaussianPrimary.realRow («D».phaseCovector i) («D».reAmplitude i) («D».imAmplitude i) («D».width i) y
  let im := GaussianPrimary.imagRow («D».phaseCovector i) («D».reAmplitude i) («D».imAmplitude i) («D».width i) y
  let actual := fun a ↦ GaussianPrimary.envelope y • (Real.cos t • re a-Real.sin t • im a)
  σ⁻¹*(inner ℝ (weightChartVelocity e F x u) (actual v)+inner ℝ (actual u) (weightChartVelocity e F x v))

theorem original_strain (F : M → Y) (σ : ℝ) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (inChart : Ω ⊆ e.target) (i : Fin N) (u v : X) :
    EqOn (fun x ↦ quarticPacketComponent e u v (linearStrain (I:=IM) σ F (G.realPosition (R.node i))) x)
      («D».projectedStrain F σ i u v) Ω := by
  intro x hx
  let y := GaussianPrimary.offset («D».center i) («D».width i) x
  have same : «D».center i+(«D».width i:ℝ) • y=x := by
    dsimp only [y,GaussianPrimary.offset]
    rw [smul_smul,mul_inv_cancel₀ («D».width i).property.ne',one_smul] <;> abel
  let re := GaussianPrimary.realRow («D».phaseCovector i) («D».reAmplitude i) («D».imAmplitude i) («D».width i) y
  let im := GaussianPrimary.imagRow («D».phaseCovector i) («D».reAmplitude i) («D».imAmplitude i) («D».width i) y
  let t := GaussianPrimary.phase («D».phaseCovector i) («D».center i) x/(«D».width i:ℝ)^2
  have vel (a : X) : weightChartVelocity e (G.realPosition (R.node i)) x a =
      GaussianPrimary.envelope y • (Real.cos t • re a-Real.sin t • im a) := by
    unfold weightChartVelocity actualVelocity inverseChartTangent
    erw [←fderiv_chart_repr_apply _ e he (inChart hx) ((G.realSmooth _).contMDiffAt.mdifferentiableAt (by simp)) a,
      («D».realGerm i x hx).fderiv_eq (𝕜:=ℝ)]
    have actual := (GaussianPrimary.position_derivatives («D».phaseCovector i) («D».reAmplitude i) («D».imAmplitude i)
      («D».width i).property.ne' («D».center i) y a ((«D».reSmooth i).differentiable (by simp) y)
      ((«D».imSmooth i).differentiable (by simp) y)).1
    simpa only [same,re,im,t] using actual
  change σ⁻¹*(inner ℝ (weightChartVelocity e F x u) (weightChartVelocity e (G.realPosition (R.node i)) x v)+
    inner ℝ (weightChartVelocity e (G.realPosition (R.node i)) x u) (weightChartVelocity e F x v)) = _
  rw [vel u,vel v] <;> rfl

/-- A microscopic price of the projected Gaussian row implies the exact
homogeneous input of the primary packet, using its own reached comparison
map and its own slope. It can be used for each point and each derivative
in PositiveMomentRule.primaryCosts. -/
theorem original_strain_jet (F : M → Y) (σ : ℝ) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (inChart : Ω ⊆ e.target) (op : IsOpen Ω) (i : Fin N) (u v z : X) (hz : z ∈ Ω) (k : ℕ) (δ C : ℝ)
    (row : QuarticComponentJet («D».projectedStrain F σ i u v) z k δ C) :
    Nonempty (QuarticComponentJet (fun x ↦ quarticPacketComponent e u v
      (linearStrain (I:=IM) σ F (G.realPosition (R.node i))) x) z k δ C) := by
  let W := row.window ∩ Ω
  have opened : IsOpen W := row.isOpen.inter op
  have mem : z ∈ W := ⟨row.mem,hz⟩
  have eq := («D».original_strain F σ he inChart i u v).mono (show W ⊆ Ω from inter_subset_right)
  have reg := row.reg.mono (show W ⊆ row.window from inter_subset_left)
  refine ⟨⟨W,opened,mem,reg.congr_of_mem (fun _ hy ↦ eq hy) mem,?_⟩⟩
  rw [eq.iteratedFDerivWithin k mem]
  exact row.restrict_bound opened mem

/-- The complete demodulated incoming table on the true slow width of
the second-weight cell. No oscillatory position bound is substituted
for the unmodulated forcing. -/
theorem full_table (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (inChart : Ω ⊆ e.target)
    (m : ℕ) (ell : {s : ℝ // 0 < s}) (Z : Set X) (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (C : ℝ) (hc : 0 ≤ C) (price : ∀ i k, k ≤ m → ∀ x ∈ Z,
      let y := GaussianPrimary.offset («D».center i) («D».width i) x
      ‖iteratedFDeriv ℝ k (fun t ↦ («D».slow i t).1) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (fun t ↦ («D».slow i t).2) y‖ ≤ C) :
    let charge := fun i ↦ Real.sqrt (R.weight i)*((max 1 ((ell:ℝ)/(«D».width i)))^m*C)
    FullVelocityJetTable tab e m ell Ω Z (Option.elim' 0 charge) := by
  intro charge
  apply fullVelocityJetTable_of_slots tab e m ell Ω Z 0 charge
  · apply fullIntegerVelocityOperators_mean tab e he m ell Ω Z op inside inChart 0 le_rfl
    intro k hk z hz
    change (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (fun _ : X ↦ (0:Y)) z‖ ≤ 0
    simp [iteratedFDeriv_const_of_ne (by omega : k+1 ≠ 0)]
  · intro i
    let y := GaussianPrimary.offset («D».center i) («D».width i)
    have each := fun (p : (X →L[ℝ] Y) × (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y))
      (bounds : ∀ k ≤ m, ∀ x ∈ Z, ‖iteratedFDeriv ℝ k (fun t ↦ p («D».slow i t)) (y x)‖ ≤ C) ↦
        ForcingJet.scale op inside (Real.sqrt (R.weight i)) (forcingJet_of_normalized_offset
          (fun t ↦ p («D».slow i t)) («D».center i) («D».width i) ell m Ω Z (p.contDiff.comp («D».slow_regular i)) C hc bounds)
    have re := each (ContinuousLinearMap.fst ℝ _ _) (fun k hk x hx ↦ (price i k hk x hx).1)
    have im := each (ContinuousLinearMap.snd ℝ _ _) (fun k hk x hx ↦ (price i k hk x hx).2)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at re im
    exact ⟨ForcingJet.congr op inside re (fun x hx ↦ congrArg Prod.fst («D».read he inChart i x hx)),
      ForcingJet.congr op inside im (fun x hx ↦ congrArg Prod.snd («D».read he inChart i x hx))⟩

theorem full_table_mass (m : ℕ) (ell : {s : ℝ // 0 < s}) (C H : ℝ) (hc : 0 ≤ C) (hh : 1 ≤ H)
    (ratios : ∀ i, (ell:ℝ)/(«D».width i) ≤ H) :
    let charge := fun i ↦ Real.sqrt (R.weight i)*((max 1 ((ell:ℝ)/(«D».width i)))^m*C)
    (∑ l : Option (Fin N),Option.elim' 0 charge l) ≤ Real.sqrt N*(H^m*C) := by
  intro charge
  rw [Fintype.sum_option]
  simp only [Option.elim',zero_add,add_zero]
  exact R.sqrt_weight_budget (mul_nonneg (pow_nonneg (zero_le_one.trans hh) _) hc) (fun i ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (le_max_left 1 _)) (max_le hh (ratios i)) m) hc)

end GaussianPrimaryPlacements
end GaussianTables

section Seed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {H F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {q : ℕ}
local notation "Word" => MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q
@[reducible] private local instance fmpDualH : NormedAddCommGroup (StrongDual ℝ H) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fmpDualHS : NormedSpace ℝ (StrongDual ℝ H) :=
  ContinuousLinearMap.toNormedSpace
@[reducible] private local instance fmpStressOpNorm : Norm (ChartForm X →L[ℝ] StrongDual ℝ H) :=
  ContinuousLinearMap.hasOpNorm

/-- The Gaussian tables pay the original two signed forcing rows on a
native grid cell. The incoming debit is the fixed sqrt N bound on
slow velocities at the physical width ratio. There is no separate
outgoing seed estimate or full velocity table in the premises. -/
theorem PositiveMomentRule.gaussian_native_seed
    (R : PositiveMomentRule μ φ N) (G : GlobalSamplingPrimary Θ n M) (wave : Fin N → ℝ)
    (j : H ≃ₗ[ℝ] SymmetricSquare X) (site : Site) («D» : Word) (m : ℕ) (mask : X → ℝ)
    (P C Hratio τ : ℝ) (hc : 0 ≤ C) (hH : 1 ≤ Hratio) (ht : 0 ≤ τ)
    (cut incoming : ForcingSeedRate) (template : MixedStageRates) :
    let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := ⟨R.weightField G wave,sampledPrimaryLabel⟩
    let e := site.chart «D».source
    let tab := WeightCarrierTable.integer U.weight U.label (site.phase «D».source) (site.wavelength «D».source)
    let ell : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := foldedPhysicalSeedRate j m 1 cut incoming incoming incoming 0
    let out := «D».withFoldedSeed «D».forcing rate site.amplitude site.δ τ 0
    let prices := rate.stageRates template τ
    ∀ placements : GaussianPrimaryPlacements R G wave e tab «D».domain,
    (∀ i, (ell:ℝ)/(placements.width i) ≤ Hratio) →
    IsOpen «D».domain → «D».samples ⊆ «D».domain → «D».domain ⊆ e.target →
    (∀ i k, k ≤ m → ∀ x ∈ «D».samples, let y := GaussianPrimary.offset (placements.center i) (placements.width i) x
      ‖iteratedFDeriv ℝ k (fun t ↦ (placements.slow i t).1) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ k (fun t ↦ (placements.slow i t).2) y‖ ≤ C) →
    ForcingJet m ell «D».domain «D».samples mask P → (∀ y ∈ «D».domain, y ∉ «D».outerBody → mask y = 0) →
    cut.Pays site.amplitude site.δ τ 0 P → incoming.Pays site.amplitude site.δ τ 0 (Real.sqrt N*(Hratio^m*C)) →
      Nonempty (MixedWordNativeSource j out site U U U 0 m mask) ∧ 0 < out.seed ∧
        out.seed ≤ (prices.seed:ℝ)*site.amplitude^(-prices.seedLoss)*site.δ^(-3*(0:ℝ)/2) := by
  intro U e tab ell rate out prices data ratios openD sample inside price cutoff outside held paid
  let charge := fun i ↦ Real.sqrt (R.weight i)*((max 1 ((ell:ℝ)/(data.width i)))^m*C)
  let fees := Option.elim' 0 charge
  have reg := nativeChart_mem_maximalAtlas (site.atlas.smoothChart «D».source) (site.center «D».source) site.scale
  have rows := data.full_table reg inside m ell «D».samples openD sample C hc price
  have nonneg : 0 ≤ ∑ i,fees i := Finset.sum_nonneg (fun i _ ↦ by
    cases i with
    | none => exact le_rfl
    | some i =>
      exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hc))
  have total := paid.down nonneg (data.full_table_mass m ell C Hratio hc hH ratios)
  let Uc := U.carriers (site.phase «D».source) (site.wavelength «D».source)
  -- The folded price uses only chart-local data, including on a non-Hausdorff source.
  have hδ := Real.rpow_pos_of_pos site.positive site.exponent
  let Q := quarticSourcePrice Uc Uc Uc m fees fees fees
  have price (word : (ℕ ⊕ ℕ) →₀ ℤ) := quarticSourcePrice_pays (U:=incoming) (V:=incoming) (W:=incoming) Uc Uc Uc m (0:Fin 3) word fees fees fees
    site.positive site.small hδ ht ⟨fun l ↦ (rows l).1.budget.2.1,total⟩
    (fun h ↦ False.elim ((by decide : ¬1 ≤ (0:Fin 3).val) h))
    (fun h ↦ False.elim ((by decide : ¬2 ≤ (0:Fin 3).val) h))
  let C := (2:ℝ)^m*‖integerFeedbackStressRead j‖*forcingTransitionPrice 1 m
  have c0 : 0 ≤ C := by
    have ht : 0 ≤ forcingTransitionPrice 1 m := by unfold forcingTransitionPrice packetTransportPrice; positivity
    exact mul_nonneg (mul_nonneg (by positivity) (ContinuousLinearMap.opNorm_nonneg _)) ht
  have fixed : (ForcingSeedRate.fixed C.toNNReal).Pays site.amplitude site.δ τ 0 C :=
    ForcingSeedRate.fixed_pays c0 (by rw [Real.coe_toNNReal _ c0])
  have signed := (price «D».label).add site.positive site.small hδ ht (price (-«D».label))
  have bill := ((fixed.mul site.positive hδ held).mul site.positive hδ signed).bound
  have elected := rate.positiveRate_spec (τ := τ) site.positive hδ 0
  have paidSeed : (2:ℝ)^m*P*(‖integerFeedbackStressRead j‖*(forcingTransitionPrice 1 m*
      (Q «D».label 0+Q (-«D».label) 0))) ≤ out.seed := by
    calc
      _ = C*P*(Q «D».label 0+Q (-«D».label) 0) := by dsimp [C]; ring
      _ ≤ rate.value site.amplitude site.δ τ 0 := by dsimp only [rate, foldedPhysicalSeedRate]; simpa only [C, Q, Fin.val_zero, Nat.zero_add, NNReal.coe_one] using bill
      _ ≤ _ := elected.2
  refine ⟨⟨⟨fees,fees,fees,P,cutoff,outside,rows,?_,?_,paidSeed⟩⟩,elected.1,?_⟩
  · intro h
    omega
  · intro h
    omega
  · dsimp only [out,prices,MixedIntegerWord.withFoldedSeed,ForcingSeedRate.stageRates,ForcingSeedRate.positiveRate,
      ForcingSeedRate.value]
    simp only [Fin.val_zero, Nat.cast_zero, neg_mul]
    exact le_rfl

end Seed

section FixedSelection
variable {Θ V : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [Nonempty Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Feed genuine common Haar windows into the fixed moment strata.
All material scales, density bounds and spectral tolerances come after
the number of future physical slots has been chosen. -/
theorem exists_fixed_haar_primary_rule
    (μ : Measure Θ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (φ : Θ → V) (hc : Continuous φ) (hi : Integrable φ μ) (faithful : AffineMomentFaithful φ)
    {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] (haar : Measure B) [haar.IsAddHaarMeasure] :
    ∃ (N : ℕ) (U : Fin N → Set Θ), 0 < N ∧ (∀ i, IsOpen (U i) ∧ (U i).Nonempty) ∧
    ∀ (I : Type*) [Fintype I] (test : I → P × B → ℝ) (p₀ : P) (b₀ : B) (dir : I → B) (guards : I → Set (P × B)),
    (∀ i, IsOpen (guards i)) → (∀ i, (p₀,b₀) ∈ guards i) → (∀ i, ContDiffAt ℝ 1 (test i) (p₀,b₀)) →
    (∀ i, 0 < fderiv ℝ (test i) (p₀,b₀) (0,dir i)) →
    ∀ K₀ : Set B, IsCompact K₀ → ∃ (Op : Set P) (W : Set B) (cap : ℝ),
    IsOpen Op ∧ p₀ ∈ Op ∧ IsOpen W ∧ b₀ ∈ W ∧ 0 < cap ∧
    ∀ p ∈ Op, ∀ b ∈ W, ∀ a : ℝ, 0 < a → a ≤ cap →
    (∀ i, MapsTo (fun v : B ↦ (p,b+a • v)) K₀ (guards i)) ∧
    ∀ K : Set B, MeasurableSet K → K ⊆ K₀ →
    ∀ (density : B → ENNReal) («D» : ℝ≥0), (density ≤ᵐ[haar.restrict K] fun _ ↦ («D»:ENNReal)) →
    ∀ source : Θ → B, Measurable source → μ.map source = (haar.restrict K).withDensity density →
    ∃ ε > 0, ε ≤ 1 ∧ ∃ R : PositiveMomentRule μ φ N, (∀ i, R.node i ∈ U i) ∧
      (∀ j i, SpectralSeparated (test i (p,b+a • source (R.node j))) ε) ∧
      (∑ j, Real.sqrt (R.weight j)) ≤ Real.sqrt N := by
  obtain ⟨N,hN,U,opened,rules⟩ := exists_fixed_spectral_moment_rule μ φ hc hi faithful
  refine ⟨N,U,hN,opened,?_⟩
  intro I inst test p₀ b₀ dir guards op mem reg trans K₀ compact
  obtain ⟨Op,W,cap,C,numerators,oo,pIn,ow,bIn,positive,price,serve⟩ :=
    exists_common_haar_sampling_windows haar test p₀ b₀ dir guards op mem reg trans compact
  refine ⟨Op,W,cap,oo,pIn,ow,bIn,positive,?_⟩
  intro p hp b hb a ha hcap
  obtain ⟨inside,read⟩ := serve p hp b hb a ha hcap
  refine ⟨inside,?_⟩
  intro K measurable sub density «D» dom source ms pushed
  let Ψ := fun i (v : B) ↦ test i (p,b+a • v)
  let factor := fun i ↦ 4*(2*(numerators i:ℝ)+3)
  let cost := fun i ↦ («D»:ℝ)*(C i/a)*factor i
  have hfactor (i) : 0 ≤ factor i := by dsimp only [factor]; positivity
  have hC (i) := div_nonneg (price i).le ha.le
  have hcost (i) := mul_nonneg (mul_nonneg «D».coe_nonneg (hC i)) (hfactor i)
  have bounded (ε : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (i : I) :
      μ (spectralFailure (Ψ i ∘ source) ε) ≤ ENNReal.ofReal (cost i*ε) := by
    have data := (read K measurable sub density «D» dom i).2.2 ε he he1
    have bill : («D»:ENNReal)*ENNReal.ofReal (C i/a)*ENNReal.ofReal (factor i*ε) = ENNReal.ofReal (cost i*ε) := by
      rw [show cost i*ε = ((«D»:ℝ)*(C i/a))*(factor i*ε) by dsimp [cost]; ring,
        ENNReal.ofReal_mul (mul_nonneg «D».coe_nonneg (hC i)),ENNReal.ofReal_mul «D».coe_nonneg,ENNReal.ofReal_coe_nnreal]
    exact spectral_failure_bound_of_source_law μ _ source ms pushed (Ψ i) ε _ (data.trans_eq bill)
  obtain ⟨ε,he,he1,R,each,good⟩ := rules I (fun i ↦ Ψ i ∘ source) cost hcost bounded
  exact ⟨ε,he,he1,R,each,good,R.sqrt_weight_sum⟩

end FixedSelection

section GridMean
variable {Θ Γ V : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [PseudoMetricSpace Γ] [CompactSpace Γ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {φ : Θ → V} {N m q : ℕ}
  {Cut H F' : Type*} [Fintype Cut] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [T2Space M]
local notation "Word" => MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q
local notation "Row" => (ℕ ⊕ ℕ) →₀ ℤ
variable (R : PositiveMomentRule μ φ N) (A : GlobalPrimaryObservations Γ «ι» Θ n M m) (p : Γ)
  (wave : Fin N → ℝ) (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) («λ₀» : (ℕ ⊕ ℕ) → ℝ)
  (origin : Cut → «ι») (Ω : Cut → Set (E n)) («π» : SmoothPartitionOfUnity Cut 𝓘(ℝ,E n) M univ)
  (j : H ≃ₗ[ℝ] SymmetricSquare (E n)) (geometric : Cut → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» H F' n q)
local notation "Σₚ" => base.withMaterialPhases phase «λ₀»
local notation "Uₚ" => (⟨R.weightField (A.primary p) wave,sampledPrimaryLabel⟩ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
local notation "Λₚ" => ((Finset.univ : Finset (Fin N)).image (fun i : Fin N ↦ Sum.inl (β:=ℕ) i.val))
local notation "Sₚ" => (fun c ↦ selectedReturnWordSet Λₚ 2 (Ω c) ((Σₚ).forcing Uₚ Uₚ Uₚ 0 (origin c)))
local notation "wₚ" => mixedGridWord Σₚ Sₚ origin geometric
local notation "Zₚ" => (fun (a : Fin (Fintype.card (MixedGridEntries Sₚ))) ↦ (wₚ a).withFoldedSource j Σₚ Uₚ Uₚ Uₚ 0
    (fun y ↦ «π» (mixedGridCell Sₚ a) (((Σₚ).chart (wₚ a).source).symm y)))

/-- The native grid principal cancels the whole signed second forcing
apart from the finite Hermitian diagonal. Subtract the corresponding
integral over the original material law. At every spatial order the
remaining row is paid by the affine accuracy of that very moment map. -/
theorem PositiveMomentRule.grid_sample_jet
    (charts : A.chart = (Σₚ).chart)
    (covered : ∀ c x, «π» c x ≠ 0 → x ∈ ((Σₚ).chart (origin c)).source ∧ (Σₚ).chart (origin c) x ∈ Ω c)
    (domains : ∀ c l, l ∈ Sₚ c → Ω c ⊆ (geometric c l).domain)
    (d : ℕ) (C K : ℝ) (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (hi : Integrable φ μ) (b : «ι») (z : X) (hz : z ∈ A.window b) (k : ℕ) (hk : k ≤ m)
    (η : ℝ) (hη : 0 ≤ η) (L : V →L[ℝ] (X [×k]→L[ℝ] (ChartForm X))) (c : X [×k]→L[ℝ] (ChartForm X))
    (approximation : ∀ θ, ‖(A.family.atInput p b).jet k z θ-(c+L (φ θ))‖ ≤ η) (u v : X) :
    let «D» := mixedComponentData Zₚ j (Σₚ).chart d m (Σₚ).slope (Σₚ).amplitude C K ((Σₚ).transition m) (Σₚ).δ value error
    let test := mixedChartSelection (Σₚ).demand Uₚ Uₚ Uₚ (Σₚ).phase (Σₚ).wavelength 0
    Nonempty (QuarticComponentJet (fun y ↦ test.observed b ((Σₚ).chart b) y u v-
      (∑ a, («D».carrier b a y*«D».principal b a u v y).re)-continuumForcing A μ p (Σₚ).demand b u v y)
      z k (Σₚ).δ (((Σₚ).δ^k*(2*η))*(‖u‖*‖v‖))) := by
  intro «D» test
  let e := (Σₚ).chart b
  let carrier := WeightCarrierTable.integer (R.weightField (A.primary p) wave) sampledPrimaryLabel ((Σₚ).phase b) ((Σₚ).wavelength b)
  let finiteError := fun y ↦ R.diagonal A p b y u v-A.continuum μ p b y u v
  let residual := fun y ↦ test.observed b e y u v-(∑ a, («D».carrier b a y*«D».principal b a u v y).re)-
    continuumForcing A μ p (Σₚ).demand b u v y
  have eq : EqOn residual (-finiteError) e.target := by
    intro y hy
    have full := sampled_grid_principal_identity (fixedLabelCells N) R.indexMass id ((A.primary p).select R.node) wave
      base phase «λ₀» origin Ω «π» j geometric covered domains d m C K value error b y u v hy
    change (∑ a, («D».carrier b a y*«D».principal b a u v y).re) =
      (∑ i : Fin N, ((fixedLabelCells N).positions R.indexMass id ((A.primary p).select R.node)).chartMean e i y u v)-
      selfFourierGram carrier e y u v at full
    rw [R.indexed_positions] at full
    change (quarticPacketComponent e u v (Σₚ).demand.val y-selfFourierGram carrier e y u v)-_-
      (quarticPacketComponent (A.chart b) u v (Σₚ).demand.val y-A.continuum μ p b y u v) =
      -(R.diagonal A p b y u v-A.continuum μ p b y u v)
    rw [full]
    simp only [PositiveMomentRule.diagonal,ContinuousLinearMap.sum_apply,congrFun charts b,e]
    exact (show ∀ r s t a : ℝ, (r-s)-(t-s)-(r-a) = -(t-a) by intros; ring) _ _ _ _
  have hδ := Real.rpow_nonneg (Σₚ).positive.le (Σₚ).exponent
  obtain ⟨paid⟩ := R.diagonal_error_jet A hi p b hz hk hδ hη L c approximation u v
  have same : A.chart b = e := congrFun charts b
  have seen : z ∈ e.target := same ▸ A.inside b hz
  let O := paid.window ∩ e.target
  have op : IsOpen O := paid.isOpen.inter e.open_target
  have mem : z ∈ O := ⟨paid.mem,seen⟩
  have eq' : EqOn residual (-finiteError) O := eq.mono inter_subset_right
  have reg := paid.reg.mono (show O ⊆ paid.window from inter_subset_left)
  refine ⟨⟨O,op,mem,reg.neg.congr_of_mem (fun y hy ↦ eq' hy) mem,?_⟩⟩
  rw [eq'.iteratedFDerivWithin k mem,iteratedFDerivWithin_neg_apply op.uniqueDiffOn mem,norm_neg]
  exact paid.restrict_bound op mem

end GridMean
end CriticalEmbedding.Endpoint
end
