import CriticalEmbedding.Feedback.ActiveRefinedTaylorMean

/-!
# The negative normal slot in its own chart

Use the placement and the stress row of the occupied slot. The forcing
annihilates the kernel, so the row recovers the signed strain with no
remainder. Its sign detects both the displaced field itself and the
projected Hessian of the same rescaled reference.
-/

noncomputable section
open Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

universe u w
variable {n : ℕ} {M : Type u} {idx : Type w} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- No assumption on the dimension of the normal space is needed.
The positive pairing uses the actual frame, including its strength. -/
theorem negative_owner_pairing {k : ℕ} {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    (sheet : NormalMeanChart S k F e σ) (y b : X) (hy : y ∈ sheet.domain)
    (ann : ∀ q ∈ (sheet.row y).ker, sheet.forcing y q = 0)
    (negative : sheet.forcing y (sheet.stress.symm (symmetricSquareProduct X b b)) < 0) :
    let q := sheet.stress.symm (symmetricSquareProduct X b b)
    let II := nativeSecondFormArray (F ∘ (e.symm : X → M)) y b b
    sheet.row y q ≠ 0 ∧ 0 < sheet.coefficient y (sheet.row y q) ∧
      σ⁻¹ * inner ℝ (sheet.position y) II = -(sheet.forcing y q)/2 ∧
      0 < σ⁻¹ * inner ℝ (sheet.position y) II ∧ II ≠ 0 ∧ sheet.position y ≠ 0 := by
  intro q II
  have nonzero : sheet.row y q ≠ 0 := fun zero ↦ negative.ne (ann q zero)
  have recovered : sheet.coefficient y (sheet.row y q) = -(sheet.forcing y q)/2 := by
    change (-1/2:ℝ) *
      metricRowCoefficient (sheet.metric y) (sheet.row y) (sheet.forcing y) (sheet.row y q) = _
    rw [sheet.recovered_of_annihilates hy q ann]
    ring
  have positive : 0 < sheet.coefficient y (sheet.row y q) :=
    (div_pos (neg_pos.mpr negative) (by norm_num : (0:ℝ) < 2)).trans_eq recovered.symm
  let a := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm (sheet.coefficient y)
  have dual : inner ℝ a (sheet.row y q) = sheet.coefficient y (sheet.row y q) :=
    InnerProductSpace.toDual_symm_apply
  have row : sheet.row y q = σ⁻¹ • (sheet.frame y).adjoint II := sheet.shape y hy b b
  have strength : σ⁻¹ * inner ℝ (sheet.position y) II = sheet.coefficient y (sheet.row y q) := by
    refine Eq.trans ?_ dual
    rw [row,real_inner_smul_right,(sheet.frame y).adjoint_inner_right] <;> rfl
  have pairing := positive.trans_eq strength.symm
  refine ⟨nonzero,positive,strength.trans recovered,pairing,?_,?_⟩
  · intro vanish
    rw [vanish,inner_zero_right,mul_zero] at pairing
    exact lt_irrefl _ pairing
  intro vanish
  rw [vanish,inner_zero_left,mul_zero] at pairing
  exact lt_irrefl _ pairing

variable [Fintype idx] [DecidableEq idx]

/-- Read the fixed slot of the selected layer with its own local book.
Neither the observation point nor the placed field is chosen again. -/
theorem NegativeTaylorLayer.owner {depth : ℕ} {site : Site}
    {family : Fin depth → PhysicalBand n M} {s : Fin depth → ℝ}
    {k : Fin depth} {l : Fin (family k).normals} {L : ℝ}
    {i : idx} {z v : X}
    (negative : NegativeTaylorLayer site family s k l L (site.chart i) z v)
    (seen : z ∈ site.obs i) {N : ℕ} {width : {a : ℝ // 0 < a}} {fee : ℝ}
    (book : LocalNormals S site (family k) N width fee) :
    let d := site.chart i
    let x := d.symm z
    let e := site.chart (book.owner l)
    let y := e x
    let b := fderiv ℝ ((e : M → X) ∘ (d.symm : X → M)) z v
    let sheet := book.chart l
    let q := sheet.stress.symm (symmetricSquareProduct X b b)
    let II := nativeSecondFormArray (site.G ∘ (e.symm : X → M)) y b b
    let P := (family k).field l
    e.symm y = x ∧ y ∈ sheet.support ∧ b ≠ 0 ∧
      quarticPacketComponent d v v (linearStrain (I:=IM) site.slope site.G P.field) z =
        sheet.forcing y q ∧
      sheet.forcing y q < 0 ∧ sheet.row y q ≠ 0 ∧
      0 < sheet.coefficient y (sheet.row y q) ∧
      P.field x = sheet.position y ∧
      site.slope⁻¹ * inner ℝ (P.field x) II = -(sheet.forcing y q)/2 ∧
      0 < site.slope⁻¹ * inner ℝ (P.field x) II ∧ II ≠ 0 ∧ P.field x ≠ 0 := by
  intro d x e y b sheet q II P
  have maximal (j : idx) : site.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  have hz : z ∈ d.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) (site.center i) site.scale seen
  have support : x ∈ e.symm '' sheet.support := book.support l negative.1
  have source : x ∈ e.source := site.inside (book.owner l) (book.body l support)
  have point : e.symm y = x := e.left_inv source
  have owner : y ∈ sheet.support := by
    obtain ⟨t,inside,same⟩ := support
    change e x ∈ sheet.support
    rw [← same,e.right_inv (sheet.inside (sheet.buffered inside))]
    exact inside
  have hy := sheet.buffered owner
  have smooth : ContMDiff IM IY ∞ site.G :=
    contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹
  let H := linearStrain (I:=IM) site.slope site.G P.field
  have transfer : quarticPacketComponent d v v H z = quarticPacketComponent e b b H y :=
    quarticPacketComponent_chart_transition e d (maximal (book.owner l)) (maximal i)
      H z v v hz source
  have ann : ∀ t ∈ (sheet.row y).ker, sheet.forcing y t = 0 := book.kernel l y hy
  have read : quarticPacketComponent e b b H y = sheet.forcing y q := by
    have recover : quarticPacketComponent e b b H y =
        sheet.forcing y q - sheet.forcing y (sheet.kernelPart y q) :=
      sheet.strain (P:=P) (maximal (book.owner l)) smooth site.slope_ne hy
        (book.germ l y hy) b b
    rwa [ann _ (sheet.kernelPart_mem hy q),sub_zero] at recover
  have signed : sheet.forcing y q < 0 := (transfer.trans read).symm.trans_lt negative.2.2.2
  have live : b ≠ 0 := by
    intro zero
    have off : chartTensorField e H y b b = 0 := by
      rw [zero]
      exact map_zero (chartTensorField e H y 0)
    exact (read.trans_lt signed).ne off
  have placed : P.field x = sheet.position y := by
    have actual : P.field (e.symm y) = sheet.position y := (book.germ l y hy).self_of_nhds
    rwa [point] at actual
  obtain ⟨row,coef,value,pairing,curved,moved⟩ := negative_owner_pairing sheet y b hy ann signed
  refine ⟨point,owner,live,transfer.trans read,signed,row,coef,placed,?_,?_,curved,?_⟩
  · rw [placed]
    exact value
  · rw [placed]
    exact pairing
  rwa [placed]

#print axioms negative_owner_pairing
#print axioms NegativeTaylorLayer.owner

end CriticalEmbedding.Feedback.PhysicalBand
end
