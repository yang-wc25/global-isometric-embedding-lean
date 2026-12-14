import CriticalEmbedding.Feedback.PolynomialNormal

/-! Attach each signed material history to its actual transported
support. The chosen angular family is the one paying the normal
field, its local strain, and its derivative bill. -/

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


open IsManifold CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Raw" => TensorSection (I:=IM) (M:=M)
variable [T2Space M] [CompactSpace M]

structure NormalPlan (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (site : Site) (T : Tensor) (J : ℕ) (v d : Pos) where
  owner : idx
  rank : ℕ
  chart : NormalMeanChart S rank site.G (site.chart owner) site.slope
  body : (site.chart owner).symm '' chart.support ⊆ site.window owner
  angle : Type*
  [measurable : MeasurableSpace angle]
  cover : ∀ z : chart.domain, PhysicalMeanCover (n:=n) chart z.1 z.2 angle
  table : MaterialPrimaryTable cover
  base : ℝ
  degree : ℕ
  inverseOrder : ℕ
  rowFee : ℝ
  frameFee : ℝ
  inverseFee : ℝ
  cutFee : ℝ
  fee : ℕ → ℝ
  nn : 0 ≤ inverseFee
  rows : WeightedJetBound (J+1) v chart.domain chart.row rowFee
  frame : WeightedJetBound (J+1) v chart.domain chart.frame frameFee
  inverse : ∀ z ∈ chart.domain, FullMetricRowJetPrice (chart.metric z) inverseOrder inverseFee (chart.row z)
  mask : M → ℝ
  smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask
  supported : tsupport mask ⊆ (site.chart owner).symm '' chart.support
  cut : ForcingJet (J+1) v chart.domain chart.domain
    (mask ∘ ((site.chart owner).symm : X → M)) cutFee
  paid : ∀ j ≤ degree, ForcingJet (J+1) v chart.domain chart.domain
    (fun x => (d:ℝ)^j • chart.materialMeanDifference cover table T base j x) (fee j)

namespace NormalPlan

variable {site : MixedPhysicalSite (ℕ⊕ℕ) idx n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
  {J : ℕ} {v d : {s:ℝ//0<s}}
  (P : NormalPlan S site T J v d)

def region : Set M := (site.chart P.owner).symm '' P.chart.support

theorem region_closed : IsClosed P.region :=
  (P.chart.compact.image_of_continuousOn ((site.chart P.owner).continuousOn_symm.mono
    (P.chart.buffered.trans P.chart.inside))).isClosed

theorem mask_zero (z : X) (hz : z ∈ P.chart.domain) (miss : z ∉ P.chart.support) :
    (P.mask ∘ ((site.chart P.owner).symm : X → M)) z = 0 := by
  change P.mask ((site.chart P.owner).symm z) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hit
  obtain ⟨y,hy,eq⟩ := P.supported hit
  have same := (site.chart P.owner).symm.injOn
    (P.chart.inside (P.chart.buffered hy)) (P.chart.inside hz) eq
  exact miss (same ▸ hy)

def price : ℝ :=
  materialNormalBill P.chart.stress P.rank J P.rowFee P.frameFee P.inverseFee P.cutFee
    (∑ i ∈ Finset.range (P.degree+1), P.fee i)

def difference : X → StrongDual ℝ S := by
  letI := P.measurable
  exact polynomialNormalDifference P.chart P.cover P.table T P.base d P.degree

def fitted : NormalMeanChart S P.rank site.G (site.chart P.owner) site.slope := by
  letI := P.measurable
  exact P.chart.withPrimaryDifference P.difference (P.mask ∘ ((site.chart P.owner).symm : X → M))
    (polynomial_normal_price P.chart P.cover P.table T P.base d P.degree J v P.fee P.paid).smooth
    P.cut.smooth P.mask_zero

def nominal (z : X) : ChartForm X :=
  P.mask ((site.chart P.owner).symm z) •
    normalMeanStressReader P.chart.stress (P.chart.readGlobalMeanTensor T z + P.difference z)


theorem place :
    (∀ z ∈ P.fitted.domain, ∀ q ∈ (P.fitted.row z).ker, P.fitted.forcing z q = 0) ∧
    ∃ source : SourcePrices P.fitted J v, source.positionPrice P.fitted = P.price ∧
    ∃ W : QuarticMeanField n M, tsupport W.field ⊆ P.region ∧
      (∀ z ∈ P.fitted.domain,
        W.field ∘ ((site.chart P.owner).symm : X → M) =ᶠ[𝓝 z] P.fitted.position) ∧
      ∀ z ∈ P.chart.domain,
        chartTensorField (site.chart P.owner) (linearStrain (I:=IM) site.slope site.G W.field) z +
          P.nominal z =
        P.mask ((site.chart P.owner).symm z) • chartTensorField (site.chart P.owner) T.val z := by
  letI := P.measurable
  have maxi : site.chart P.owner ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart P.owner) (site.center P.owner) site.scale
  have sg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun u:Y => (site.scale:ℝ)⁻¹ • u) from contDiff_id.const_smul _).contMDiff.comp
      site.smooth
  obtain ⟨kernel,source,cost,W,supp,germ,eq⟩ := place_polynomial_normal P.chart P.cover P.table
    T P.base d P.degree J P.inverseOrder v maxi sg site.slope_ne
    P.rowFee P.frameFee P.inverseFee P.cutFee P.nn P.rows P.frame P.inverse
    (P.mask ∘ ((site.chart P.owner).symm : X → M)) P.cut P.mask_zero P.fee P.paid
  refine ⟨kernel,source,cost,W,supp,germ,?_⟩
  intro z hz
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  exact eq z hz u w

#print axioms region_closed
#print axioms mask_zero
#print axioms place

end NormalPlan
end PhysicalBand
end CriticalEmbedding.Feedback
