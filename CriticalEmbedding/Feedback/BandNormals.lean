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



/-- Keep the returned positive positions and their wavelengths, and store
the actual local summands of their mean instead of hiding the whole mean
under a single atlas label. -/
def withNormalFields (P : PhysicalBand n M) {count : ℕ}
    (fields : Fin count → QuarticMeanField n M) : PhysicalBand n M :=
  ⟨P.count,P.primary,P.wavelength,count,fields⟩

/-- The source priced by the native room construction is already in the
form needed by the adaptive mean. Its original owner, chart, support,
zero kernel and germ are not reconstructed from a total field. -/
def LocalNormals.ofFirstSources
    {q stage : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (P : PhysicalBand n M) {count : ℕ} (fields : Fin count → QuarticMeanField n M)
    (fee : ℝ) (loss : (raw.mean 0).loss = 0) (amount : ((raw.mean 0).coefficient:ℝ) ≤ fee)
    (placed : SpatialNormalMeanSources (q:=q) stress dual basis site phase wave stage m rates raw
      (0:Fin 2).castSucc count fields 0) :
    let J₀ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc + 2
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    LocalNormals S site (withNormalFields P fields) J₀ v fee := by
  intro J₀ v
  refine ⟨placed.owner,placed.rank,placed.chart,placed.body,placed.support,
    placed.kernel,placed.germ,placed.source,?_⟩
  intro b z hz
  have bought := placed.price b z hz
  have power : ((1-3*(((0:Fin 2).val+1:ℕ):ℝ))/2 : ℝ) = -1 := by norm_num
  simp only [loss,NNReal.coe_zero,neg_zero,zero_mul,Real.rpow_zero,mul_one,power] at bought
  exact bought.trans (mul_le_mul_of_nonneg_right amount
    (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le site.exponent) _))

#print axioms LocalNormals.ofFirstSources

/-- Keep the high derivative read for the very mean assembled from the
retained normal fields. Every summand is read at its own purchased width
and only restricted to a smaller receiving width. Neither the low
LocalNormals receipt nor a new choice of local normal enters. -/
theorem total_mean_derivative_from_retained_paid
    {I:Type*} [Fintype I] (site:Site) (family:I→PhysicalBand n M) (s:I→ℝ)
    (J:ℕ) (v:Pos) (width:I→Pos) (fit:∀ i,(v:ℝ)≤width i)
    (fee:I→ℝ)
    (paid:∀ i o,ForcingJet J (width i) (site.chart o).target (site.obs o)
      (fderiv ℝ ((family i).normal.field ∘ ((site.chart o).symm:X→M))) (fee i)) :
    ∀ o,ForcingJet J v (site.chart o).target (site.obs o)
      (fderiv ℝ ((finiteNormalMean Finset.univ (means family s)).field ∘ ((site.chart o).symm:X→M)))
      (∑ i,|s i|*fee i) := by
  classical
  intro o
  let e:=site.chart o
  let F (i:I):=(family i).normal.field ∘ (e.symm:X→M)
  let H:=(finiteNormalMean Finset.univ (means family s)).field ∘ (e.symm:X→M)
  have subset : site.obs o⊆e.target :=
    fun _ hx↦nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hx
  have he : e∈IsManifold.maximalAtlas IM ∞ M:=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have regular (i:I) : ContDiffOn ℝ ∞ (F i) e.target :=
    ((family i).normal.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have place : H = ∑ i,s i • F i := by
    funext y
    simp only [H,F,means,normal,finiteNormalMean,Function.comp_apply,Finset.sum_apply,Pi.smul_apply]
    let term:=fun a:NormalIndex family↦s a.1 • ((family a.1).field a.2).field (e.symm y)
    change (∑ a,term (normalIndex family a))=_
    rw [(normalIndex family).sum_comp term,Fintype.sum_sigma]
    simp only [term,Finset.smul_sum]
  have derivative : EqOn (fderiv ℝ H) (fun z↦∑ i,s i • fderiv ℝ (F i) z) e.target := by
    intro z hz
    have dz (i:I):DifferentiableAt ℝ (F i) z :=
      ((regular i).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
    have combined (A:Finset I) : DifferentiableAt ℝ (∑ i∈A,s i • F i) z ∧
        fderiv ℝ (∑ i∈A,s i • F i) z=∑ i∈A,s i • fderiv ℝ (F i) z := by
      induction A using Finset.induction_on with
      | empty => simp
      | insert i A fresh ih =>
        simp only [Finset.sum_insert fresh]
        have one : DifferentiableAt ℝ (s i • F i) z := (dz i).const_smul (s i)
        exact ⟨one.add ih.1,by rw [fderiv_add one ih.1,fderiv_const_smul (dz i) (s i),ih.2]⟩
    rw [place]
    exact (combined Finset.univ).2
  have all:=ForcingJet.sum e.open_target subset Finset.univ
    (fun i↦s i • fderiv ℝ (F i)) (fun i↦|s i|*fee i) (fun i _↦by
      have jet := (paid i o).change_width (v:=v) (le_refl J) Subset.rfl Subset.rfl
      have same : max 1 ((v:ℝ)/(width i:ℝ))=1 :=
        max_eq_left ((div_le_one (width i).property).mpr (fit i))
      simp only [same,one_pow,one_mul] at jet
      exact jet.scale e.open_target subset (s i))
  exact all.congr e.open_target subset derivative

#print axioms total_mean_derivative_from_retained_paid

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

end PhysicalBand
end CriticalEmbedding.Feedback
