import CriticalEmbedding.Feedback.SpatialOwnerSample

/-! A measured primary cover controls its physical bodies. It does
not assert that every point of the presented chart sets lies in the
chart target. Take the chart image of the very same physical sets. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

/-- A closed geometric enclosure only. No physical field or mask is
multiplied by the enclosing bump. -/
def primaryBallEnvelope (n : ℕ) : ContDiffBump (0 : CriticalEmbedding.E n) :=
  ⟨1,2,one_pos,by norm_num⟩

theorem primaryBallEnvelope_radius (n : ℕ) :
    ∀ y ∈ tsupport (primaryBallEnvelope n : CriticalEmbedding.E n → ℝ), ∀ k, |y k| ≤ 2 := by
  intro y hy k
  rw [(primaryBallEnvelope n).tsupport_eq,mem_closedBall,dist_zero_right] at hy
  change ‖y‖ ≤ 2 at hy
  simpa only [Real.norm_eq_abs] using! (PiLp.norm_apply_le y k).trans hy

variable {idx M : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  {site : MixedPhysicalSite Letter idx n M} {U : MixedPhysicalWeight Letter n M}

private theorem primaryBallEnvelope_covers
    (z c : CriticalEmbedding.E n) (d : Pos) {t : ℝ} (positive : 0 < t)
    (bound : ‖z-c‖ ≤ (d:ℝ)*(2/t)) :
    z ∈ primaryCutoffBody (fun y ↦ primaryBallEnvelope n (t • y)) c d := by
  let dilation : CriticalEmbedding.E n ≃ₜ CriticalEmbedding.E n :=
    Homeomorph.smulOfNeZero t positive.ne'
  rw [primaryCutoffBody_offset]
  change GaussianPrimary.offset c d z ∈
    tsupport ((primaryBallEnvelope n : CriticalEmbedding.E n → ℝ) ∘ dilation)
  rw [tsupport_comp_eq_preimage _ dilation,mem_preimage,(primaryBallEnvelope n).tsupport_eq,
    mem_closedBall,dist_zero_right]
  change ‖t • ((d:ℝ)⁻¹ • (z-c))‖ ≤ 2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos positive,
    abs_of_pos (inv_pos.mpr d.2),mul_comm t,← le_div_iff₀ positive,inv_mul_le_iff₀ d.2]
  exact bound

namespace MixedPrimaryCover

variable (P : MixedPrimaryCover site U)
    (held : ∀ i, (site.chart (P.source i)).symm '' P.body i ⊆ site.window (P.source i))

def physicalImage (i : Fin U.weight.count) : Set (CriticalEmbedding.E n) :=
  (site.chart (P.source i)) '' ((site.chart (P.source i)).symm '' P.body i)

include held in
theorem physical_image_same (i : Fin U.weight.count) :
    (site.chart (P.source i)).symm '' P.physicalImage i =
      (site.chart (P.source i)).symm '' P.body i := by
  let e := site.chart (P.source i)
  have dom : e.symm '' P.body i ⊆ e.source := (held i).trans (site.inside _)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [e.left_inv (dom hx)]
    exact hx
  · intro x hx
    exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (dom hx)⟩

include held in
theorem physical_image_active (b : idx) (z : CriticalEmbedding.E n) :
    activeIntegerPacketModes site.chart P.source P.physicalImage b z =
      activeIntegerPacketModes site.chart P.source P.body b z := by
  classical
  ext i
  simp only [activeIntegerPacketModes,Finset.mem_filter,P.physical_image_same held i]

def inCharts (held : ∀ i, (site.chart (P.source i)).symm '' P.body i ⊆ site.window (P.source i)) :
    MixedPrimaryCover site U where
  source := P.source
  body := P.physicalImage
  primary := P.primary
  closed := fun i ↦ by rw [P.physical_image_same held i]; exact P.closed i
  realBody := fun i ↦ by rw [P.physical_image_same held i]; exact P.realBody i
  imagBody := fun i ↦ by rw [P.physical_image_same held i]; exact P.imagBody i
  label := P.label
  countRate := P.countRate
  loss := P.loss
  count := fun b z hz ↦ by rw [P.physical_image_active held b z]; exact P.count b z hz

/-- A physical distance bound on each actual support suffices for
the sampled owner estimates. The original label table, palette and
active set at every observation are unchanged. -/
theorem inCharts_spec :
    let Q := P.inCharts held
    Q.source = P.source ∧ Q.primary = P.primary ∧
    Q.countRate = P.countRate ∧ Q.loss = P.loss ∧
    (∀ b z, activeIntegerPacketModes site.chart Q.source Q.body b z =
      activeIntegerPacketModes site.chart P.source P.body b z) ∧
    (∀ b O, fourierCellPrimaryPalette site U Q b O = fourierCellPrimaryPalette site U P b O) ∧
    ∀ i,
      let e := site.chart (P.source i)
      (e.symm '' Q.body i = e.symm '' P.body i) ∧ Q.body i ⊆ e.target ∧
      ∀ (c : CriticalEmbedding.E n) (d : Pos) (t : ℝ), 0 < t →
        (∀ x ∈ e.symm '' P.body i, ‖e x-c‖ ≤ (d:ℝ)*(2/t)) →
        Q.body i ⊆ primaryCutoffBody (fun y ↦ primaryBallEnvelope n (t • y)) c d := by
  classical
  intro Q
  refine ⟨rfl,rfl,rfl,rfl,P.physical_image_active held,?_,?_⟩
  · intro b O
    unfold fourierCellPrimaryPalette
    apply congrArg (Finset.image P.primary)
    apply Finset.filter_congr
    intro i _
    change (∃ z ∈ O, (site.chart b).symm z ∈ (site.chart (P.source i)).symm '' P.physicalImage i) ↔ _
    rw [P.physical_image_same held i]
  · intro i e
    refine ⟨P.physical_image_same held i,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact e.map_source (site.inside _ (held i hx))
    · intro c d t ht charged
      rintro _ ⟨x,hx,rfl⟩
      exact primaryBallEnvelope_covers (e x) c d ht (charged x hx)

#print axioms primaryBallEnvelope_radius
#print axioms physical_image_same
#print axioms physical_image_active
#print axioms inCharts_spec

end MixedPrimaryCover
end CriticalEmbedding.Convergence
end
