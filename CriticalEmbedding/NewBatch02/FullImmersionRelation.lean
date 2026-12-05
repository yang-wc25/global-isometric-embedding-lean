import GlobalEmbedding.External.SphereEversion.Global.Relation
import GlobalEmbedding.Paper.FramedPartialImmersionLinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Injectivity of the entire differential as an open ample relation

The chart calculation adapts the immersion relation from
`SphereEversion/Global/Immersion.lean` at
`33ab3d626854a0f0f04ed5772e3102d652e96475` (Apache-2.0) to the
pinned provider's jets. The principal-slice calculation uses the provider's
codimension estimate on the entire tangent fiber.
-/

noncomputable section
open Set Function Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jets whose linear part is injective on the entire tangent space. -/
def fullInjectiveJetRelation : RelMfld I M 𝓘(ℝ, F) F :=
  {σ | Injective σ.2}

local notation "J" => 𝓘(ℝ, F)
local notation "HJ" => ModelProd (ModelProd H F) (E →L[ℝ] F)

section Openness

variable [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
private theorem injective_jet_in_chart {σ τ : OneJetBundle I M J F}
    (hτ : τ ∈ (chartAt HJ σ).source) :
    τ ∈ fullInjectiveJetRelation I M F ↔ Injective (chartAt HJ σ τ).2 := by
  change Injective τ.2 ↔ _
  rw [oneJetBundle_chartAt_apply, ContinuousLinearMap.inCoordinates_eq]
  · simp_rw [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      EquivLike.comp_injective, EquivLike.injective_comp]
  exacts [hτ.1.1, hτ.1.2]

/-- In jet coordinates the derivative variable ranges over an open set of
injective continuous linear maps. -/
theorem fullInjectiveJetRelation_open [FiniteDimensional ℝ E] :
    IsOpen (fullInjectiveJetRelation I M F) := by
  rw [ChartedSpace.isOpen_iff HJ]
  intro σ
  have himage : (chartAt HJ σ) '' ((chartAt HJ σ).source ∩ fullInjectiveJetRelation I M F) =
      (chartAt HJ σ).target ∩ {q : HJ | Injective q.2} :=
    PartialEquiv.IsImage.image_eq fun _ hτ ↦ (injective_jet_in_chart I M F hτ).symm
  rw [himage]
  have ho := ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E) (F := F)
  exact (chartAt HJ σ).open_target.inter
    (ho.preimage (f := fun q : HJ ↦ q.2) continuous_snd)

end Openness

set_option backward.isDefEq.respectTransparency false in
/-- In positive codimension every principal slice through an injective jet is
the complement of a linear subspace of codimension at least two. -/
theorem fullInjectiveJetRelation_ample [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F) :
    (fullInjectiveJetRelation I M F).Ample := by
  rw [RelMfld.ample_iff]
  intro σ p hσ
  let q : DualPair E := p
  let L : E →L[ℝ] F := σ.2
  have hL : Injective L := hσ
  change AmpleSet {w : F | Injective (q.update L w)}
  have hslice : {w : F | Injective (q.update L w)} =
      (q.π.ker.map L.toLinearMap : Set F)ᶜ :=
    Set.ext_iff.mpr fun _ ↦ q.injective_update_iff (φ := L) hL
  rw [hslice]
  exact AmpleSet.of_one_lt_codim (GlobalEmbedding.Paper.framedPartial_kernelImage_codim q hdim L)

#print axioms fullInjectiveJetRelation
#print axioms fullInjectiveJetRelation_open
#print axioms fullInjectiveJetRelation_ample

end CriticalEmbedding.NewBatch02
