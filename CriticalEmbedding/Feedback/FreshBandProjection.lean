import CriticalEmbedding.Feedback.FreshBandPlaced

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)



open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch08 CriticalEmbedding.NewBatch06

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ ord : ℕ}


variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY₀" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

/-- Recover the exact principal strain of *these* two represented
fields on the owner chart. Uniqueness uses the support of both
quadratures and the full open carrier, not the values at a sample. -/
theorem broad_visit_projection (site : Site₀) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z : X₀) (hz : z ∈ N.domain) (O K : Set X₀) (op : IsOpen O)
    (dom : O ⊆ N.domain) (compact : IsCompact K) (buffer : K ⊆ O)
    (d : Pos₀) (ξ : StrongDual ℝ X₀) (β : Fin 2 → StrongDual ℝ X₀)
    (χ : X₀ → ℝ) (A B : SchwartzMap X₀ ℂ)
    (a b : SchwartzMap X₀ (StrongDual ℝ X₀))
    (smooth : ContDiffOn ℝ ∞ χ O) (supp : tsupport χ ⊆ K)
    {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let e := site.chart i
    let G := site.reference ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d₀ := registeredPrimaryWidth d
    let carrier := doubleVisitPhase d₀ z ξ
    let cov := ordinaryReturnCovectors z d₀ β carrier A B a b
    let row := physicalMaterialShapeRow N.stress site.σ G N.frame str
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d₀ 1 ord
      cG G₀ R₀ R_B F₀ E₀ →
    ∀ U V : M → Y₀, tsupport U ⊆ e.symm '' K → tsupport V ⊆ e.symm '' K →
      RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str e O χ cov
        carrier 0 0 U V →
      ∀ x ∈ O, ∀ u v : X₀,
        let t := N.stress.symm (symmetricSquareProduct X₀ u v)
        let kernel := metricKernelProjection (N.metric z) (row x) t
        quarticPacketComponent e u v (linearStrain (I:=IM₀) site.σ site.reference U) x =
          2 * homogeneousStress N.stress G (fun y => χ y • (cov y).1) x kernel ∧
        quarticPacketComponent e u v (linearStrain (I:=IM₀) site.σ site.reference V) x =
          2 * homogeneousStress N.stress G (fun y => χ y • (cov y).2) x kernel := by
  intro e G str d₀ carrier cov row geo U V ku kv pair x hx u v t kernel
  have good : e ∈ maximalAtlas IM₀ ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have nonzero : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have inside : O ⊆ e.target := dom.trans N.inside
  have phase : ContDiffOn ℝ ∞ carrier O := (history_carrier_smooth d z ξ).contDiffOn
  obtain ⟨R,T,_,_,kr,kt,other,strain⟩ :=
    registeredSlotCovectors_placed site.reference site.smooth e good N.stress (N.metric z)
      (N.positive z hz) nonzero z d₀ β carrier A B a b χ 0 0 N.frame str
      op inside compact buffer supp (fun _ _ _ => ⟨rfl,rfl⟩)
      phase smooth contDiffOn_const contDiffOn_const geo
  obtain ⟨left,right⟩ := RegisteredSlotRepresentatives.unique_fields pair other
    (ku.trans (image_mono buffer)) (kv.trans (image_mono buffer))
    (kr.trans (image_mono buffer)) (kt.trans (image_mono buffer))
  rw [left,right]
  constructor
  · simpa [t,kernel,cov,row,Complex.mul_re] using congrArg Complex.re (strain x hx u v)
  · simpa [t,kernel,cov,row,Complex.mul_im] using congrArg Complex.im (strain x hx u v)

#print axioms broad_visit_projection

/-- The complete signed read is the signed sum, not the sum of the
absolute per-visit errors. The factor √mass is applied exactly once. -/
theorem broad_placed_projection (site : Site₀) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z center : X₀) (d : Pos₀) {ρ u : ℝ} (pos : 0 < ρ) (thin : ρ ≤ 1) (up : 0 < u)
    (nearby : z ∈ closedBall center (4*u)) (flight : (d:ℝ)*(2/ρ) ≤ u)
    (dom : ball center (8*u) ⊆ N.domain)
    (mk : PolynomialMark (Fin 1) n (criticalDim n)) (trace : BroadTrace n)
    (f f' : M → Y₀) (mass : ℝ) {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let e := site.chart i
    let O := ball center (8*u)
    let G := site.reference ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d₀ := registeredPrimaryWidth d
    let χ := historyFineMask ℓ z d ρ
    let carrier := doubleVisitPhase d₀ z mk.frequency
    let row := physicalMaterialShapeRow N.stress site.σ G N.frame str
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d₀ 1 ord
      cG G₀ R₀ R_B F₀ E₀ →
    PlacedReturn (site:=site) (i:=i) N ℓ ρ O z d mk trace f f' →
    ∃ (β : Fin 2 → StrongDual ℝ X₀) (A B : ℕ → SchwartzMap X₀ ℂ)
      (a b : ℕ → SchwartzMap X₀ (StrongDual ℝ X₀)),
      trace β A B a b ∧
      ∀ x ∈ O, ∀ u v : X₀,
        let t := N.stress.symm (symmetricSquareProduct X₀ u v)
        let kernel := metricKernelProjection (N.metric z) (row x) t
        let read := fun p y => (ordinaryReturnCovectors z d₀ β carrier (A p) (B p) (a p) (b p) y).1
        quarticPacketComponent e u v
            (linearStrain (I:=IM₀) site.σ site.reference (Real.sqrt mass • f)) x =
          Real.sqrt mass * (2 * ∑ p : Fin (ℓ+1),
            homogeneousStress N.stress G (fun y => χ p.val y • read p.val y) x kernel) := by
  intro e O G str d₀ χ carrier row geo placed
  obtain ⟨β,A,B,a,b,paid,_,_,_,_,U,V,left,_,pieces⟩ := placed
  refine ⟨β,A,B,a,b,paid,?_⟩
  intro x hx v s t kernel read
  let K := primaryCutoffBody (fun y => physicalGroundCutoff n (ρ • y)) z d
  have compact : IsCompact K := (history_column_body z d pos).1
  obtain ⟨hz,buffer,_,_⟩ := history_column_region e z center d pos up nearby flight (dom.trans N.inside)
  have masks := (history_fine_masks n ℓ 0).choose_spec.2 (fun _ => 0) (fun _ => le_rfl)
    z d ρ pos thin
  let means : Fin (ℓ+1) → QuarticMeanField n M :=
    fun p => ⟨U () p.val,(pieces () p).1⟩
  have original : f = (finiteNormalMean Finset.univ means).field := by
    rw [left]
    simp only [one_smul,Fintype.sum_unique,←Fin.sum_univ_eq_sum_range]
    rfl
  rw [original,primary_strain_smul site.reference _ (finiteNormalMean Finset.univ means).smooth]
  apply congrArg (fun r : ℝ => Real.sqrt mass*r)
  have total := (finite_normal_mean_strain Finset.univ means site.reference site.σ).2
    (e.symm x) (inverseChartTangent e x v) (inverseChartTangent e x s)
  apply total.trans
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨_,_,ku,kv,rep⟩ := pieces () p
  exact (broad_visit_projection site i N z (dom hz) O K isOpen_ball dom compact buffer
    d mk.frequency β (χ p.val) (A p.val) (B p.val) (a p.val) (b p.val)
    (masks.2.2.2.1 p.val).contDiffOn (masks.2.2.1 p.val)
    geo (U () p.val) (V () p.val) ku kv rep x hx v s).1

#print axioms broad_placed_projection

end CriticalEmbedding.Feedback.PhysicalBand
end
