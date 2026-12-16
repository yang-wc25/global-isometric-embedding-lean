import CriticalEmbedding.Feedback.BandPacket

/-! Exact price of a scaled normal field on its original support.
The right inverse, metric, row and frame are kept. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

section Chart
variable {k : ℕ} {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    (chart₀ : NormalMeanChart (n:=n) S k F e σ) (r : ℝ)

def scaleChart : NormalMeanChart (n:=n) S k F e σ :=
  { chart₀ with
    forcing := fun z => r • chart₀.forcing z
    forcingSmooth := chart₀.forcingSmooth.const_smul r
    vanishes := fun z hz off => (congrArg (fun v => r • v) (chart₀.vanishes z hz off)).trans (smul_zero r) }

theorem scale_position (z : X) :
    (scaleChart chart₀ r).position z = r • chart₀.position z := by
  have eq : (scaleChart chart₀ r).coefficient z = r • chart₀.coefficient z := by
    ext p
    simp only [NormalMeanChart.coefficient,metricRowCoefficient,scaleChart,Pi.smul_apply,
      smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
    ring
  unfold NormalMeanChart.position
  rw [eq,map_smul,map_smul]
  rfl

theorem scale_forcing :
    signedForm (scaleChart chart₀ r) = r • signedForm chart₀ := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  change -(r * (chart₀.forcing z) (chart₀.stress.symm (symmetricSquareProduct X u w))) =
    r * -((chart₀.forcing z) (chart₀.stress.symm (symmetricSquareProduct X u w)))
  rw [mul_neg]

def scaleSource {J : ℕ} {v : Pos} (prices : SourcePrices chart₀ J v) :
    SourcePrices (scaleChart chart₀ r) J v where
  upper := prices.upper
  lower := prices.lower
  positive := prices.positive
  frame := prices.frame
  row := prices.row
  forcing := |r| * prices.forcing
  shape := prices.shape
  classBound := prices.classBound
  rowJets := prices.rowJets
  frameJets := prices.frameJets
  forcingJets := by
    have jet : JetBudget (J+1) v chart₀.domain chart₀.domain (signedForm chart₀) prices.forcing :=
      ⟨(signedForm_smooth chart₀).of_le (by simp),prices.forcingJets⟩
    rw [scale_forcing]
    exact (JetBudget.const_smul chart₀.openDomain Subset.rfl r jet).2

theorem scale_position_price {J : ℕ} {v : Pos} (prices : SourcePrices chart₀ J v) :
    (scaleSource chart₀ r prices).positionPrice (scaleChart chart₀ r) = |r| * prices.positionPrice chart₀ := by
  simp only [SourcePrices.positionPrice,scaleSource,halfCoefficientJetBudget]
  ring

#print axioms scale_position
#print axioms scale_forcing
#print axioms scale_position_price
end Chart

variable [T2Space M] [CompactSpace M]

/-- Receipts for one band before rescaling. The common estimate is
pointwise on the true supports. It is independent of the cardinality of
the spatial mesh. -/
structure LocalNormals (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (site : Site) (P : PhysicalBand n M) (J : ℕ) (v : Pos) (fee : ℝ) where
  owner : Fin P.normals → idx
  rank : Fin P.normals → ℕ
  chart : ∀ l, NormalMeanChart S (rank l) site.G (site.chart (owner l)) site.slope
  body : ∀ l, (site.chart (owner l)).symm '' (chart l).support ⊆ site.window (owner l)
  support : ∀ l, tsupport (P.field l).field ⊆ (site.chart (owner l)).symm '' (chart l).support
  kernel : ∀ l z, z ∈ (chart l).domain → ∀ x ∈ ((chart l).row z).ker, (chart l).forcing z x = 0
  germ : ∀ l z, z ∈ (chart l).domain →
    (P.field l).field ∘ ((site.chart (owner l)).symm : X → M) =ᶠ[𝓝 z] (chart l).position
  source : ∀ l, SourcePrices (chart l) J v
  price : ∀ b z, z ∈ site.obs b →
    ∑ l, normalMeanOccupiedPrice ((site.chart (owner l)).symm '' (chart l).support)
      ((site.chart b).symm z) ((normalMeanChartPrice site J:ℝ)*(source l).positionPrice (chart l)) ≤
        fee * site.δ^(-1:ℝ)



theorem local_price_total
    {q stage depth : ℕ} {J F : Type*}
    [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (tune : Key → ℝ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (family : Fin depth → PhysicalBand n M) (s fee : Fin depth → ℝ)
    (fitted : ∑ i, |s i| * fee i ≤ ((cost.mean 0).coefficient:ℝ))
    (loss : (cost.mean 0).loss = 0) :
    let J₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc + 2
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ i, LocalNormals S site (family i) J₀ v (fee i)) →
    Nonempty (SpatialNormalMeanSources (q:=q) stress dual basis site phase tune stage m rates cost
      (0:Fin 2).castSucc (Fintype.card (NormalIndex family)) (means family s) 0) := by
  intro J₀ v piece
  let p := normalIndex family
  let chart := fun l => (piece (p l).1).chart (p l).2
  let amount := fun l => s (p l).1
  refine ⟨⟨fun l => (piece (p l).1).owner (p l).2,
    fun l => (piece (p l).1).rank (p l).2,
    fun l => scaleChart (chart l) (amount l),
    fun l => (piece (p l).1).body (p l).2,?_,?_,?_,
    fun l => scaleSource (chart l) (amount l) ((piece (p l).1).source (p l).2),?_⟩⟩
  · intro l
    apply Set.Subset.trans _ ((piece (p l).1).support (p l).2)
    apply closure_mono
    intro x hx
    change amount l • ((family (p l).1).field (p l).2).field x ≠ 0 at hx
    exact fun h => hx ((congrArg (fun a => amount l • a) h).trans (smul_zero _))
  · intro l z hz a ha
    change amount l * (chart l).forcing z a = 0
    exact mul_eq_zero_of_right _ ((piece (p l).1).kernel (p l).2 z hz a ha)
  · intro l z hz
    filter_upwards [(piece (p l).1).germ (p l).2 z hz] with x hx
    exact (congrArg (fun a => amount l • a) hx).trans (scale_position (chart l) (amount l) x).symm
  · intro b z hz
    let value := fun i l => normalMeanOccupiedPrice
      ((site.chart ((piece i).owner l)).symm '' ((piece i).chart l).support)
      ((site.chart b).symm z) ((normalMeanChartPrice site J₀:ℝ)*
        ((piece i).source l).positionPrice ((piece i).chart l))
    let sumAt := fun t : NormalIndex family => |s t.1| * value t.1 t.2
    apply le_trans (b:=∑ l, sumAt (p l))
    · apply Finset.sum_le_sum
      intro l _
      let room := (site.chart ((piece (p l).1).owner (p l).2)).symm '' (chart l).support
      let row := (piece (p l).1).source (p l).2
      change normalMeanOccupiedPrice room ((site.chart b).symm z)
        ((normalMeanChartPrice site J₀:ℝ)*(scaleSource (chart l) (amount l) row).positionPrice
          (scaleChart (chart l) (amount l))) ≤ _
      rw [scale_position_price]
      change normalMeanOccupiedPrice room _ (_ * (|amount l| * _)) ≤
        |amount l| * normalMeanOccupiedPrice room _ ((normalMeanChartPrice site J₀:ℝ) * row.positionPrice (chart l))
      unfold normalMeanOccupiedPrice
      split <;> simp [mul_left_comm]
    · rw [p.sum_comp]
      unfold NormalIndex
      rw [Fintype.sum_sigma]
      refine le_trans (b:=∑ i, |s i| * (fee i * site.δ^(-1:ℝ))) ?_ ?_
      · apply Finset.sum_le_sum
        intro i _
        simp only [sumAt,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((piece i).price b z hz) (abs_nonneg _)
      · simp only [← mul_assoc,← Finset.sum_mul]
        have paid := mul_le_mul_of_nonneg_right fitted
          (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le site.exponent) (-1))
        norm_num [loss] at paid ⊢
        exact paid

#print axioms local_price_total

open IsManifold

/-- The mean is exactly the one made by `means family s`. Here the receipts
are bought at `H` on those same bands, not lifted from the packet grade.
A narrower observer only reduces the derivative multipliers. -/
theorem signed_band_high_mean {depth : ℕ}
    (site : Site) (family : Fin depth → PhysicalBand n M) (s fee : Fin depth → ℝ)
    (v₀ v : Pos) (hv : (v₀:ℝ) ≤ 1) (fits : (v:ℝ) ≤ v₀) (c : ℝ≥0)
    (sale : ∑ i, |s i| * fee i ≤ (c:ℝ))
    (H : ℕ) (piece : ∀ i, LocalNormals S site (family i) H v₀ (fee i)) (b : idx) :
    ForcingJet H v (site.chart b).target (site.obs b)
      (fderiv ℝ ((finiteNormalMean Finset.univ (means family s)).field ∘
        ((site.chart b).symm : X → M))) ((c:ℝ) * site.δ^(-1:ℝ) / (v:ℝ)) := by
  let ob := site.chart b
  let W := finiteNormalMean Finset.univ (means family s)
  let f := fun a : NormalIndex family =>
    ((family a.1).field a.2).field ∘ (ob.symm : X → M)
  let g := fun a : NormalIndex family => s a.1 • f a
  have orig : W.field ∘ (ob.symm : X → M) = ∑ a, g a := by
    rw [← (normalIndex family).sum_comp g]
    funext y
    simp only [W,finiteNormalMean,Function.comp_apply,Finset.sum_apply] <;> rfl
  have chart : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have smooth : ContDiffOn ℝ ∞ (W.field ∘ (ob.symm : X → M)) ob.target := fun z hz =>
    ((W.smooth.contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas chart hz)).contDiffAt).contDiffWithinAt
  have jet := ((contDiffOn_infty_iff_fderiv_of_isOpen ob.open_target).mp smooth).2
  have dn : 0 ≤ site.δ^(-1:ℝ) :=
    Real.rpow_nonneg (Real.rpow_nonneg site.positive.le site.exponent) _
  refine ⟨jet,jet.of_le (by simp),div_nonneg (mul_nonneg c.2 dn) v.property.le,?_⟩
  intro k hk z hz
  have target : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  let body := fun a : NormalIndex family =>
    (site.chart ((piece a.1).owner a.2)).symm '' ((piece a.1).chart a.2).support
  let value := fun a : NormalIndex family => normalMeanOccupiedPrice (body a) (ob.symm z)
    ((normalMeanChartPrice site H:ℝ)*((piece a.1).source a.2).positionPrice ((piece a.1).chart a.2))
  have regular (a : NormalIndex family) : ContDiffAt ℝ (k+1:ℕ) (f a) z :=
    ((((family a.1).field a.2).smooth.contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas chart target)).contDiffAt).of_le (by simp)
  have row (a : NormalIndex family) :
      (v₀:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (f a) z‖ ≤ value a / (v₀:ℝ) := by
    let planRead := piece a.1
    let P := (family a.1).field a.2
    by_cases hit : ob.symm z ∈ body a
    · have table := RealizedNormalMean.placed_native_velocity (planRead.chart a.2) (planRead.source a.2) P
        (planRead.kernel a.2) (planRead.germ a.2)
      have charge := placedNormalMean_observed site (planRead.owner a.2) (planRead.chart a.2) P hv
        (planRead.body a.2) (planRead.support a.2) table b z hz k hk
      simpa only [f,value,normalMeanOccupiedPrice,if_pos hit,mul_div_assoc] using charge
    · have off : ob.symm z ∉ tsupport P.field := fun h => hit (planRead.support a.2 h)
      change (v₀:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (P.field ∘ (ob.symm : X → M)) z‖ ≤ _
      rw [placedNormalMean_zero_off site P b z hz off k,norm_zero,mul_zero]
      simp only [value,normalMeanOccupiedPrice,if_neg hit,zero_div,le_rfl]
  have sum : ∑ a : NormalIndex family, |s a.1| * value a ≤ (c:ℝ) * site.δ^(-1:ℝ) := by
    unfold NormalIndex
    rw [Fintype.sum_sigma]
    refine le_trans (b:=∑ i, |s i| * (fee i * site.δ^(-1:ℝ))) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((piece i).price b z hz) (abs_nonneg _)
    · simpa only [← mul_assoc,← Finset.sum_mul] using mul_le_mul_of_nonneg_right sale dn
  have reg (a : NormalIndex family) (_ : a ∈ Finset.univ) :
      ContDiffAt ℝ (k+1:ℕ) (g a) z := (regular a).const_smul (s a.1)
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ (W.field ∘ (ob.symm : X → M))) z‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv,orig,iteratedFDeriv_sum_apply reg]
  refine (mul_le_mul (pow_le_pow_left₀ v.property.le fits k) (norm_sum_le _ _)
    (norm_nonneg _) (pow_nonneg v₀.property.le _)).trans ?_
  refine le_trans ?_ ((div_le_div_of_nonneg_right sum v₀.property.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg c.2 dn) v.property fits))
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  dsimp only [g]
  rw [iteratedFDeriv_const_smul_apply (regular a),norm_smul,Real.norm_eq_abs,
    mul_left_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (row a) (abs_nonneg _)

#print axioms signed_band_high_mean

section SameLayer
open GlobalEmbedding.Continuation

/-- Both the order and the row factor of the inverse recursion increase.
No lower bound on the number of actual summands is used here. -/
private theorem inverse_inside {a M T : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ M)
    (up : M ≤ T) {l h : ℕ} (lh : l ≤ h) :
    slowInverseMajorant a M l ≤ slowInverseMajorant a T h := by
  have step : Monotone (slowInverseMajorant a M) := by
    refine monotone_nat_of_le_succ fun j => ?_
    simp only [slowInverseMajorant]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hm)
  refine (step lh).trans ?_
  clear lh
  induction h with
  | zero => simp only [slowInverseMajorant,le_rfl]
  | succ j ih =>
    have hn := slowInverseMajorant_nonneg ha hm j
    simp only [slowInverseMajorant]
    exact add_le_add ih (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn ih 2) (by positivity))
      up hm (mul_nonneg (by positivity) (sq_nonneg _)))

private theorem half_inside {l h : ℕ} (lh : l ≤ h) (a M W : ℝ) (m : 0 ≤ M) (w : 0 ≤ W) :
    halfCoefficientJetBudget l a M W ≤ halfCoefficientJetBudget h a M W := by
  have pw : (2:ℝ)^l ≤ 2^h := pow_le_pow_right₀ (by norm_num) lh
  have hn := slowInverseMajorant_nonneg (inv_nonneg.mpr (sq_nonneg a))
    (show 0 ≤ (2:ℝ)^l*M^2 by positivity) l
  have step := inverse_inside (inv_nonneg.mpr (sq_nonneg a))
    (show 0 ≤ (2:ℝ)^l*M^2 by positivity) (mul_le_mul_of_nonneg_right pw (sq_nonneg M)) lh
  unfold halfCoefficientJetBudget
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left pw (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_right pw m) step hn (by positivity))
    (mul_nonneg (by positivity) hn) (by positivity)) w

section Sources

variable {k : ℕ} {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    (R : NormalMeanChart (n:=n) S k F e σ) {J H : ℕ} {v : Pos}

private def read_source (lh : J ≤ H) (src : SourcePrices R H v) : SourcePrices R J v where
  upper := src.upper
  lower := src.lower
  positive := src.positive
  frame := src.frame
  row := src.row
  forcing := src.forcing
  shape := src.shape
  classBound := src.classBound
  rowJets i := ⟨(src.rowJets i).1, fun k hk =>
    (src.rowJets i).2 k (hk.trans (Nat.add_le_add_right lh 1))⟩
  forcingJets := ⟨src.forcingJets.1, fun k hk =>
    src.forcingJets.2 k (hk.trans (Nat.add_le_add_right lh 1))⟩
  frameJets := ⟨src.frameJets.1.of_le (by exact_mod_cast Nat.add_le_add_right lh 1),
    src.frameJets.2.1, fun k hk => src.frameJets.2.2 k (hk.trans (Nat.add_le_add_right lh 1))⟩

private theorem position_inside (lh : J ≤ H) (src : SourcePrices R H v) :
    (read_source R lh src).positionPrice R ≤ src.positionPrice R := by
  have fr := src.frameJets.2.1
  have rows : 0 ≤ ‖bilinearEntries n‖ * ∑ i, src.row i :=
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => (src.rowJets i).1)
  have force := mul_nonneg (norm_nonneg (bilinearEntries n)) src.forcingJets.1
  have up := Nat.add_le_add_right lh 1
  have pw : (2:ℝ)^(J+1) ≤ 2^(H+1) := pow_le_pow_right₀ (by norm_num) up
  simp only [SourcePrices.positionPrice,read_source]
  exact mul_le_mul
    (mul_le_mul pw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pw fr) zero_le_one)
      (by positivity) (by positivity))
    (half_inside up _ _ _ rows force)
    (halfCoefficientJetBudget_nonneg _ _ _ _ rows force) (by positivity)

end Sources

/-- Read fewer derivatives of the very same fields. Charge the lower chart
transition separately; no monotonicity between two atlas choices is needed. -/
def LocalNormals.descend {site : Site} {P : PhysicalBand n M} {J H : ℕ} {v : Pos}
    {fee : ℝ} (planRead : LocalNormals S site P H v (fee / (normalMeanChartPrice site J:ℝ)))
    (lh : J ≤ H) : LocalNormals S site P J v fee where
  owner := planRead.owner
  rank := planRead.rank
  chart := planRead.chart
  body := planRead.body
  support := planRead.support
  kernel := planRead.kernel
  germ := planRead.germ
  source l := read_source (planRead.chart l) lh (planRead.source l)
  price := by
    intro b z hz
    have bp : 0 < (normalMeanChartPrice site J:ℝ) :=
      lt_of_lt_of_le zero_lt_one (one_le_normalMeanChartPrice site J)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (planRead.price b z hz) bp.le).trans_eq ?_)
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hit : (site.chart b).symm z ∈ (site.chart (planRead.owner l)).symm '' (planRead.chart l).support
      · simp only [normalMeanOccupiedPrice,if_pos hit]
        have price := (RealizedNormalMean.placed_native_velocity (planRead.chart l) (planRead.source l)
          (P.field l) (planRead.kernel l) (planRead.germ l)).budget.2.1
        have nn : 0 ≤ (planRead.source l).positionPrice (planRead.chart l) := by
          simpa only [zero_mul] using (le_div_iff₀ v.property).mp price
        exact mul_le_mul_of_nonneg_left ((position_inside (planRead.chart l) lh (planRead.source l)).trans
          (le_mul_of_one_le_left nn (one_le_normalMeanChartPrice site H))) bp.le
      · simp only [normalMeanOccupiedPrice,if_neg hit,mul_zero,le_rfl]
    · rw [← mul_assoc,mul_div_cancel₀ _ bp.ne']

/-- One common early order buys the two outputs. The input fee is the
usual half-budget divided by the *low* chart transition. Its value on
an installed site is the same atlas and window price as before entry. -/
theorem signed_band_dual_purchase
    {q stage depth : ℕ} {J F : Type*}
    [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (tune : Key → ℝ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (family : Fin depth → PhysicalBand n M) (s : Fin depth → ℝ) (H : ℕ)
    (sale : ∑ i, |s i| * (((cost.mean 0).coefficient:ℝ)/2) ≤ ((cost.mean 0).coefficient:ℝ))
    (loss : (cost.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let v₀ : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let fee := (((cost.mean 0).coefficient:ℝ)/2) / (normalMeanChartPrice site (N+2):ℝ)
    (v₀:ℝ) ≤ 1 →
    (∀ i, LocalNormals S site (family i) (max N H + 2) v₀ fee) →
    Nonempty (SpatialNormalMeanSources (q:=q) stress dual basis site phase tune stage m rates cost
      (0:Fin 2).castSucc (Fintype.card (NormalIndex family)) (means family s) 0) ∧
    ∀ v : Pos, (v:ℝ) ≤ v₀ → ∀ b,
      ForcingJet H v (site.chart b).target (site.obs b)
        (fderiv ℝ ((finiteNormalMean Finset.univ (means family s)).field ∘
          ((site.chart b).symm : X → M)))
        (((cost.mean 0).coefficient:ℝ) * site.δ^(-1:ℝ) / (v:ℝ)) := by
  intro N v₀ fee hv piece
  have low (i : Fin depth) : LocalNormals S site (family i) (N+2) v₀
      (((cost.mean 0).coefficient:ℝ)/2) :=
    LocalNormals.descend (piece i) (Nat.add_le_add_right (le_max_left N H) 2)
  refine ⟨local_price_total (q:=q) (stage:=stage) (m:=m) stress dual basis site phase tune rates cost
    family s (fun _ => ((cost.mean 0).coefficient:ℝ)/2) sale loss low,?_⟩
  intro v fit b
  have paid : ∑ i, |s i| * fee ≤ ((cost.mean 0).coefficient:ℝ) := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) sale
    exact mul_le_mul_of_nonneg_left (div_le_self (by positivity)
      (one_le_normalMeanChartPrice site (N+2))) (abs_nonneg _)
  have high := signed_band_high_mean site family s (fun _ => fee) v₀ v hv fit
    (cost.mean 0).coefficient paid (max N H + 2) piece b
  exact ⟨high.smooth,high.smooth.of_le (by simp),high.budget.2.1,
    fun k hk => high.budget.2.2 k (hk.trans (by omega))⟩

#print axioms signed_band_dual_purchase

end SameLayer

end PhysicalBand
end CriticalEmbedding.Feedback
