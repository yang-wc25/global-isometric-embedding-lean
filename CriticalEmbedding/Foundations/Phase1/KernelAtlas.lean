import CriticalEmbedding.Foundations.Phase1.KernelBundle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# The smooth bundle of kernels of a surjective family in fixed Hilbert spaces

The fiber over `x` is the actual submodule `(B x).ker`. Onto rows give local
kernel graphs. Their dimensions agree by rank-nullity, so their models can
be identified with one finite-dimensional vector space on each chart. The
coordinate change takes a model vector into the ambient space by the first
chart and reads its coordinates with the second chart.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {X S W F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A kernel graph at one center, expressed in a common model. -/
structure KernelAtlasChart (B : X → S →L[ℝ] W) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (i : X) where
  domain : Set X
  isOpen_domain : IsOpen domain
  center_mem : i ∈ domain
  inclusion : X → F →L[ℝ] S
  smooth_inclusion : ContDiffOn ℝ ∞ inclusion domain
  coordinates : S →L[ℝ] F
  fiberEquiv : ∀ x ∈ domain, F ≃L[ℝ] (B x).ker
  inclusion_eq : ∀ x (hx : x ∈ domain) v, inclusion x v = (fiberEquiv x hx v : S)
  coordinates_eq : ∀ x (hx : x ∈ domain) (v : (B x).ker),
    coordinates (v : S) = (fiberEquiv x hx).symm v

/-- The standard model for a surjective row with fixed source and target. -/
abbrev KernelAtlasModel (S W : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  Fin (Module.finrank ℝ S - Module.finrank ℝ W) → ℝ

/-- The common model has the correct dimension at a surjective center. -/
theorem kernelAtlasModel_finrank (b : S →L[ℝ] W) (hb : Function.Surjective b) :
    Module.finrank ℝ (KernelAtlasModel S W) = Module.finrank ℝ b.ker := by
  have hr := b.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hb, finrank_top] at hr
  rw [Module.finrank_fin_fun]
  omega

/-- Choose a graph only near its center. Smoothness and surjectivity away
from the chosen neighborhood are unnecessary for constructing this chart. -/
def kernelAtlasChart (B : X → S →L[ℝ] W) (hB : ContDiff ℝ ∞ B) (i : X)
    (hi : Function.Surjective (B i)) : KernelAtlasChart B (KernelAtlasModel S W) i := by
  classical
  apply Classical.choice
  obtain ⟨U, hU, hiU, _, A, hA, hφ⟩ :=
    exists_local_kernel_chart B isOpen_univ hB.contDiffOn (mem_univ i) hi
  choose φ hφ₁ hφ₂ using hφ
  let t : KernelAtlasModel S W ≃L[ℝ] (B i).ker :=
    ContinuousLinearEquiv.ofFinrankEq (kernelAtlasModel_finrank (B i) hi)
  exact ⟨{
    domain := U
    isOpen_domain := hU
    center_mem := hiU
    inclusion := fun x ↦ (A x).comp t.toContinuousLinearMap
    smooth_inclusion := hA.clm_comp contDiffOn_const
    coordinates := t.symm.toContinuousLinearMap.comp (B i).ker.orthogonalProjectionOnto
    fiberEquiv := fun x hx ↦ t.trans (φ x hx)
    inclusion_eq := fun x hx v ↦ (hφ₁ x hx (t v)).symm
    coordinates_eq := fun x hx v ↦ congrArg t.symm (hφ₂ x hx v).symm }⟩

namespace KernelAtlasChart

variable {B : X → S →L[ℝ] W} {i j : X} (c : KernelAtlasChart B F i)

open scoped Classical in
private def extend (x : X) (v : F) : (B x).ker :=
  if hx : x ∈ c.domain then c.fiberEquiv x hx v else 0

/-- The chart is a partial equivalence on the dependent total space of actual kernels. -/
def pretrivialization : Pretrivialization F (TotalSpace.proj (F := F) (E := fun x ↦ (B x).ker)) where
  toFun p := (p.1, c.coordinates (p.2 : S))
  invFun p := ⟨p.1, c.extend p.1 p.2⟩
  source := TotalSpace.proj ⁻¹' c.domain
  target := c.domain ×ˢ univ
  map_source' := fun _ hx ↦ ⟨hx, mem_univ _⟩
  map_target' := fun _ hx ↦ hx.1
  left_inv' := by
    rintro ⟨x, v⟩ hx
    have hx' : x ∈ c.domain := hx
    apply congrArg (TotalSpace.mk x)
    change c.extend x (c.coordinates (v : S)) = v
    rw [extend, dif_pos hx', c.coordinates_eq x hx' v, (c.fiberEquiv x hx').apply_symm_apply]
  right_inv' := by
    rintro ⟨x, v⟩ hx
    have hx' : x ∈ c.domain := hx.1
    apply Prod.ext
    · rfl
    change c.coordinates (c.extend x v : S) = v
    rw [extend, dif_pos hx', c.coordinates_eq x hx', (c.fiberEquiv x hx').symm_apply_apply]
  open_target := c.isOpen_domain.prod isOpen_univ
  baseSet := c.domain
  open_baseSet := c.isOpen_domain
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem pretrivialization_isLinear : c.pretrivialization.IsLinear ℝ where
  linear x _ := (c.coordinates.comp (B x).ker.subtypeL).toLinearMap.isLinear

theorem pretrivialization_symm {x : X} (hx : x ∈ c.domain) (v : F) :
    c.pretrivialization.symm x v = c.fiberEquiv x hx v := by
  rw [Pretrivialization.symm_apply c.pretrivialization hx]
  change c.extend x v = c.fiberEquiv x hx v
  exact dif_pos hx

variable (d : KernelAtlasChart B F j)

/-- The full operator giving chart change on the overlap. -/
def transition (x : X) : F →L[ℝ] F := d.coordinates.comp (c.inclusion x)

theorem smooth_transition : ContDiffOn ℝ ∞ (c.transition d) (c.domain ∩ d.domain) :=
  contDiffOn_const.clm_comp (c.smooth_inclusion.mono inter_subset_left)

theorem transition_apply {x : X} (hx : x ∈ c.domain ∩ d.domain) (v : F) :
    c.transition d x v = (d.pretrivialization ⟨x, c.pretrivialization.symm x v⟩).2 := by
  change d.coordinates (c.inclusion x v) = d.coordinates (c.pretrivialization.symm x v : S)
  rw [c.pretrivialization_symm hx.1, c.inclusion_eq x hx.1]

end KernelAtlasChart

/-- A vector prebundle on the actual dependent kernel subtypes. Each point
has its own graph neighborhood, with smooth linear overlap maps. -/
def kernelVectorPrebundle (B : X → S →L[ℝ] W) (hB : ContDiff ℝ ∞ B)
    (honto : ∀ x, Function.Surjective (B x)) :
    VectorPrebundle ℝ (KernelAtlasModel S W) (fun x ↦ (B x).ker) := by
  let c := fun i ↦ kernelAtlasChart B hB i (honto i)
  exact {
    pretrivializationAtlas := Set.range fun i ↦ (c i).pretrivialization
    pretrivialization_linear' := by
      rintro _ ⟨i, rfl⟩
      exact (c i).pretrivialization_isLinear
    pretrivializationAt := fun i ↦ (c i).pretrivialization
    mem_base_pretrivializationAt := fun i ↦ (c i).center_mem
    pretrivialization_mem_atlas := fun i ↦ ⟨i, rfl⟩
    exists_coordChange := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨(c i).transition (c j), ((c i).smooth_transition (c j)).continuousOn,
        fun _ hx ↦ (c i).transition_apply (c j) hx⟩
    totalSpaceMk_isInducing := by
      intro i
      let e := ((c i).fiberEquiv i (c i).center_mem).symm
      have he : IsInducing fun v : (B i).ker ↦ (i, e v) :=
        isInducing_const_prod.mpr e.toHomeomorph.isInducing
      convert he using 1
      funext v
      apply Prod.ext
      · rfl
      exact (c i).coordinates_eq i (c i).center_mem v }

/-- This prebundle has smooth transition functions in the given normed base. -/
theorem kernelVectorPrebundle_isContMDiff (B : X → S →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (honto : ∀ x, Function.Surjective (B x)) :
    (kernelVectorPrebundle B hB honto).IsContMDiff 𝓘(ℝ, X) ∞ where
  exists_contMDiffCoordChange := by
    let c := fun i ↦ kernelAtlasChart B hB i (honto i)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨(c i).transition (c j), ((c i).smooth_transition (c j)).contMDiffOn,
      fun _ hx ↦ (c i).transition_apply (c j) hx⟩

end CriticalEmbedding.Phase1
