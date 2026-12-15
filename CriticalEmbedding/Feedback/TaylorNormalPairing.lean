import CriticalEmbedding.Feedback.TaylorNormalOwner
import CriticalEmbedding.Feedback.HistoryChartSecond

/-!
# Pairing the finite normal mean with the observed second form

The projected Hessian and the strain transform in the same two tangent
slots. Every placed field therefore pairs with one common observed array,
including at points outside its support. Summing the exact identities
before taking norms retains the full lower bound for the mean.
-/

noncomputable section
open Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

universe u w
variable {n : ℕ} {M : Type u} {idx : Type w} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem chart_pairing {k : ℕ} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} (sheet : NormalMeanChart S k F e σ)
    {P : QuarticMeanField n M} (chart : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM IY ∞ F) (hs : σ ≠ 0) {y : X} (hy : y ∈ sheet.domain)
    (placed : P.field ∘ (e.symm : X → M) =ᶠ[𝓝 y] sheet.position) (b c : X) :
    let II := nativeSecondFormArray (F ∘ (e.symm : X → M)) y b c
    σ⁻¹ * inner ℝ (sheet.position y) II =
      -(quarticPacketComponent e b c (linearStrain (I:=IM) σ F P.field) y) / 2 := by
  intro II
  let q := sheet.stress.symm (symmetricSquareProduct X b c)
  have read : quarticPacketComponent e b c (linearStrain (I:=IM) σ F P.field) y =
      metricRowCoefficient (sheet.metric y) (sheet.row y) (sheet.forcing y) (sheet.row y q) :=
    (sheet.strain (P:=P) chart smooth hs hy placed b c).trans (sheet.recovered y q).symm
  let a := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm (sheet.coefficient y)
  have dual : inner ℝ a (sheet.row y q) = sheet.coefficient y (sheet.row y q) :=
    InnerProductSpace.toDual_symm_apply
  have row : sheet.row y q = σ⁻¹ • (sheet.frame y).adjoint II := sheet.shape y hy b c
  have strength : σ⁻¹ * inner ℝ (sheet.position y) II = sheet.coefficient y (sheet.row y q) := by
    refine Eq.trans ?_ dual
    rw [row,real_inner_smul_right,(sheet.frame y).adjoint_inner_right] <;> rfl
  rw [strength,read]
  change (-1/2:ℝ) *
    metricRowCoefficient (sheet.metric y) (sheet.row y) (sheet.forcing y) (sheet.row y q) = _
  ring

variable [Fintype idx] [DecidableEq idx]

/-- The slot identity holds at every observed point. The two arguments
are pushed through the derivative of the same chart transition. -/
theorem LocalNormals.slot_pairing {site : Site} {P : PhysicalBand n M}
    {N : ℕ} {width : {a : ℝ // 0 < a}} {fee : ℝ}
    (book : LocalNormals S site P N width fee)
    (i : idx) (z u v : X) (seen : z ∈ site.obs i) (l : Fin P.normals) :
    let d := site.chart i
    let x := d.symm z
    let II := nativeSecondFormArray (site.G ∘ (d.symm : X → M)) z u v
    site.slope⁻¹ * inner ℝ ((P.field l).field x) II =
      -(quarticPacketComponent d u v
        (linearStrain (I:=IM) site.slope site.G (P.field l).field) z) / 2 := by
  intro d x II
  let V := P.field l
  let H := linearStrain (I:=IM) site.slope site.G V.field
  change site.slope⁻¹ * inner ℝ (V.field x) II = -(quarticPacketComponent d u v H z) / 2
  have smooth : ContMDiff IM IY ∞ site.G :=
    contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹
  by_cases hit : x ∈ tsupport V.field
  case neg =>
    have erased : V.field x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hit).self_of_nhds
    let p := inverseChartTangent d z u
    let q := inverseChartTangent d z v
    have gone := quarticMetricPath_off_support site.G V.field x hit p q
    rw [deriv_actual_metric_path site.G V.field smooth V.smooth] at gone
    have quiet : quarticPacketComponent d u v H z = 0 := by
      change site.slope⁻¹ * metricCrossTerm (I:=IM) site.G V.field x p q = 0
      rw [gone,mul_zero]
    rw [erased,inner_zero_left,mul_zero,quiet,neg_zero,zero_div]
  let e := site.chart (book.owner l)
  let y := e x
  let J := fderiv ℝ ((e : M → X) ∘ (d.symm : X → M)) z
  let sheet := book.chart l
  have maximal (j : idx) : site.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have hz : z ∈ d.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) (site.center i) site.scale seen
  have support : x ∈ e.symm '' sheet.support := book.support l hit
  have source : x ∈ e.source := site.inside (book.owner l) (book.body l support)
  have point : e.symm y = x := e.left_inv source
  have owner : y ∈ sheet.support := by
    obtain ⟨t,inside,same⟩ := support
    change e x ∈ sheet.support
    rw [← same,e.right_inv (sheet.inside (sheet.buffered inside))]
    exact inside
  have hy := sheet.buffered owner
  have placed : V.field x = sheet.position y := by
    have actual : V.field (e.symm y) = sheet.position y := (book.germ l y hy).self_of_nhds
    rwa [point] at actual
  have transfer : quarticPacketComponent d u v H z = quarticPacketComponent e (J u) (J v) H y :=
    quarticPacketComponent_chart_transition e d (maximal (book.owner l)) (maximal i)
      H z u v hz source
  have second : II = nativeSecondFormArray (site.G ∘ (e.symm : X → M)) y (J u) (J v) :=
    (history_chart_second site.G smooth d e (maximal i) (maximal (book.owner l)) z hz source).2 u v
  rw [placed,second,transfer]
  exact chart_pairing sheet (P:=V) (maximal (book.owner l)) smooth site.slope_ne hy
    (book.germ l y hy) (J u) (J v)

private theorem finite_pairing {α : Type*} [Fintype α] (site : Site)
    (P : α → QuarticMeanField n M) (i : idx) (z u v : X) :
    let d := site.chart i
    let x := d.symm z
    let II := nativeSecondFormArray (site.G ∘ (d.symm : X → M)) z u v
    (∀ l, site.slope⁻¹ * inner ℝ ((P l).field x) II =
      -(quarticPacketComponent d u v (linearStrain (I:=IM) site.slope site.G (P l).field) z) / 2) →
    site.slope⁻¹ * inner ℝ ((finiteNormalMean Finset.univ P).field x) II =
      -(quarticPacketComponent d u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ P).field) z) / 2 := by
  intro d x II each
  let entry := fun l ↦ quarticPacketComponent d u v
    (linearStrain (I:=IM) site.slope site.G (P l).field) z
  have sum : quarticPacketComponent d u v (linearStrain (I:=IM) site.slope site.G
      (finiteNormalMean Finset.univ P).field) z = ∑ l, entry l :=
    (finite_normal_mean_strain Finset.univ P site.G site.slope).2 x
      (inverseChartTangent d z u) (inverseChartTangent d z v)
  rw [sum,← Finset.sum_neg_distrib,Finset.sum_div]
  change site.slope⁻¹ * inner ℝ ((∑ l, (P l).field) x) II = _
  rw [Finset.sum_apply,sum_inner,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ each l

/-- The original unweighted layer uses all its own normal slots. -/
theorem LocalNormals.layer_pairing {site : Site} {P : PhysicalBand n M}
    {N : ℕ} {width : {a : ℝ // 0 < a}} {fee : ℝ}
    (book : LocalNormals S site P N width fee)
    (i : idx) (z u v : X) (seen : z ∈ site.obs i) :
    let d := site.chart i
    let x := d.symm z
    let II := nativeSecondFormArray (site.G ∘ (d.symm : X → M)) z u v
    site.slope⁻¹ * inner ℝ (P.normal.field x) II = -(P.strain site.G site.slope d z u v) / 2 :=
  finite_pairing site P.field i z u v (book.slot_pairing i z u v seen)

/-- Sum over the actual flattened packet with the prescribed weights.
No bound on the number of contributing positions is used. -/
theorem finite_normal_mean_pairing {site : Site} {depth N : ℕ}
    {width : {a : ℝ // 0 < a}} {fee : ℝ}
    (family : Fin depth → PhysicalBand n M) (s : Fin depth → ℝ)
    (books : ∀ k, Nonempty (LocalNormals S site (family k) N width fee))
    (i : idx) (z u v : X) (seen : z ∈ site.obs i) :
    let d := site.chart i
    let x := d.symm z
    let II := nativeSecondFormArray (site.G ∘ (d.symm : X → M)) z u v
    let mean := finiteNormalMean Finset.univ (means family s)
    site.slope⁻¹ * inner ℝ (mean.field x) II =
      -(quarticPacketComponent d u v (linearStrain (I:=IM) site.slope site.G mean.field) z) / 2 := by
  intro d x II mean
  refine finite_pairing site (means family s) i z u v ?_
  intro l
  let p := normalIndex family l
  obtain ⟨book⟩ := books p.1
  let V := (family p.1).field p.2
  have term : site.slope⁻¹ * inner ℝ (V.field x) II =
      -(quarticPacketComponent d u v (linearStrain (I:=IM) site.slope site.G V.field) z) / 2 :=
    book.slot_pairing i z u v seen p.2
  change site.slope⁻¹ * inner ℝ (s p.1 • V.field x) II =
    -(quarticPacketComponent d u v
      (linearStrain (I:=IM) site.slope site.G (s p.1 • V.field)) z) / 2
  rw [real_inner_smul_left,mul_left_comm site.slope⁻¹ (s p.1),term,
    primary_strain_smul site.G V.field V.smooth site.slope (s p.1) d u v z]
  ring

private theorem norm_pairing_bound (F II : Y) {σ t : ℝ} (hs : σ ≠ 0) (nn : 0 ≤ t)
    (low : t < σ⁻¹ * inner ℝ F II) :
    |σ|*t < ‖F‖*‖II‖ ∧ F ≠ 0 ∧ II ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · calc
      _ < |σ|*|σ⁻¹ * inner ℝ F II| :=
        mul_lt_mul_of_pos_left (low.trans_le (le_abs_self _)) (abs_pos.mpr hs)
      _ = |inner ℝ F II| := by
        rw [abs_mul,abs_inv,← mul_assoc,mul_inv_cancel₀ (abs_pos.mpr hs).ne',one_mul]
      _ ≤ _ := abs_real_inner_le_norm _ _
  · intro vanish
    rw [vanish,inner_zero_left,mul_zero] at low
    exact not_lt_of_ge nn low
  intro vanish
  rw [vanish,inner_zero_right,mul_zero] at low
  exact not_lt_of_ge nn low

/-- The lower bounds hold for the actual mean and the already selected
layer at the same point. The original occupied slot is nonzero there
and pairs positively with the very same observed second form. -/
theorem NegativeTaylorLayer.pairing_bounds {depth N : ℕ} {site : Site}
    {family : Fin depth → PhysicalBand n M} {s : Fin depth → ℝ}
    {k : Fin depth} {l : Fin (family k).normals} {L : ℝ}
    {i : idx} {z v : X} {width : {a : ℝ // 0 < a}} {fee : ℝ}
    (negative : NegativeTaylorLayer site family s k l L (site.chart i) z v)
    (seen : z ∈ site.obs i) (pos : 0 < L)
    (books : ∀ j, Nonempty (LocalNormals S site (family j) N width fee))
    (book : LocalNormals S site (family k) N width fee) :
    let d := site.chart i
    let x := d.symm z
    let II := nativeSecondFormArray (site.G ∘ (d.symm : X → M)) z v v
    let mean := finiteNormalMean Finset.univ (means family s)
    let layer := (family k).normal
    let slot := (family k).field l
    L/4 < site.slope⁻¹ * inner ℝ (mean.field x) II ∧
    L/8 < site.slope⁻¹ * inner ℝ (layer.field x) II ∧
    0 < site.slope⁻¹ * inner ℝ (slot.field x) II ∧
    |site.slope|*(L/4) < ‖mean.field x‖*‖II‖ ∧
    |site.slope|*(L/8) < ‖layer.field x‖*‖II‖ ∧
    mean.field x ≠ 0 ∧ layer.field x ≠ 0 ∧ slot.field x ≠ 0 ∧ II ≠ 0 := by
  intro d x II mean layer slot
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,moved⟩ := negative.owner seen book
  have total : L/4 < site.slope⁻¹ * inner ℝ (mean.field x) II := by
    refine lt_of_lt_of_eq ?_ (finite_normal_mean_pairing family s books i z v v seen).symm
    linarith only [negative.2.1]
  have chosen : L/8 < site.slope⁻¹ * inner ℝ (layer.field x) II := by
    refine lt_of_lt_of_eq ?_ (book.layer_pairing i z v v seen).symm
    linarith only [negative.2.2.1]
  have present : 0 < site.slope⁻¹ * inner ℝ (slot.field x) II :=
    (div_pos (neg_pos.mpr negative.2.2.2) (by norm_num : (0:ℝ) < 2)).trans_eq
      (book.slot_pairing i z v v seen l).symm
  obtain ⟨full,live,curved⟩ := norm_pairing_bound (n:=n) (mean.field x) II site.slope_ne
    (div_nonneg pos.le (by norm_num : (0:ℝ) ≤ 4)) total
  obtain ⟨part,active,_⟩ := norm_pairing_bound (n:=n) (layer.field x) II site.slope_ne
    (div_nonneg pos.le (by norm_num : (0:ℝ) ≤ 8)) chosen
  exact ⟨total,chosen,present,full,part,live,active,moved,curved⟩

#print axioms LocalNormals.slot_pairing
#print axioms LocalNormals.layer_pairing
#print axioms finite_normal_mean_pairing
#print axioms NegativeTaylorLayer.pairing_bounds

end CriticalEmbedding.Feedback.PhysicalBand
end
