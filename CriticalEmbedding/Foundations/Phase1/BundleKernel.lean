import CriticalEmbedding.Foundations.Phase1.KernelAtlas
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Actual kernels of morphisms of nontrivial vector bundles

The coordinate row is read from a single dependent fiber map in a source and
a target chart. Both chart equivalences enter the row. The kernel transition
takes a model vector through the source bundle's actual chart change.
-/

noncomputable section

open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

section Equiv

variable {V W S T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Coordinate changes intertwining two fiber maps carry kernels onto kernels. -/
theorem bundleRow_map_ker (b : V →L[ℝ] W) (c : S →L[ℝ] T)
    (e : V ≃L[ℝ] S) (d : W ≃L[ℝ] T) (h : ∀ v, c (e v) = d (b v)) :
    b.ker.map e.toLinearEquiv.toLinearMap = c.ker := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    change c (e v) = 0
    rw [h, show b v = 0 from hv, map_zero]
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    change b (e.symm w) = 0
    apply d.injective
    rw [map_zero, ← h, e.apply_symm_apply]
    exact hw

/-- Restriction of the actual domain chart, on actual kernel submodules. -/
def bundleRowKernelEquiv (b : V →L[ℝ] W) (c : S →L[ℝ] T)
    (e : V ≃L[ℝ] S) (d : W ≃L[ℝ] T) (h : ∀ v, c (e v) = d (b v)) :
    b.ker ≃L[ℝ] c.ker :=
  e.ofSubmodules _ _ (bundleRow_map_ker b c e d h)

end Equiv

variable {EB HB M S W : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V T : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]

variable (S W) (L : ∀ x, V x →L[ℝ] T x)

/-- The source and target trivializations must both contain the given base point. -/
abbrev bundleRowDomain (i : M) : Set M :=
  (trivializationAt S V i).baseSet ∩ (trivializationAt W T i).baseSet

/-- The matrix of the given morphism in actual source and target charts at a center. -/
def bundleRowInChart (i x : M) : S →L[ℝ] W :=
  ContinuousLinearMap.inCoordinates S V W T i x i x (L x)

theorem bundleRowInChart_apply (i x : M) (hx : x ∈ bundleRowDomain (V := V) (T := T) (S := S) (W := W) i) (v : V x) :
    bundleRowInChart (V := V) (T := T) (S := S) (W := W) (L := L) i x ((trivializationAt S V i).continuousLinearEquivAt ℝ x hx.1 v) =
      (trivializationAt W T i).continuousLinearEquivAt ℝ x hx.2 (L x v) := by
  rw [bundleRowInChart, ContinuousLinearMap.inCoordinates_eq hx.1 hx.2]
  simp [(trivializationAt S V i).symm_apply_apply_mk hx.1]

/-- Smoothness of a Hom-section implies smoothness of a row on the whole
intersection of its two chosen bundle chart domains. -/
theorem bundleRowInChart_contMDiffOn
    (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (L x))) (i : M) :
    ContMDiffOn I 𝓘(ℝ, S →L[ℝ] W) ∞
      (bundleRowInChart (V := V) (T := T) (S := S) (W := W) (L := L) i) (bundleRowDomain (V := V) (T := T) (S := S) (W := W) i) := by
  let e := trivializationAt (S →L[ℝ] W) (fun x ↦ V x →L[ℝ] T x) i
  exact (e.contMDiffOn_section_iff e.open_baseSet (Subset.rfl)).mp hL.contMDiffOn

/-- Actual-to-coordinate kernel equivalence in a pair of local bundle charts. -/
def bundleKernelInChart (i x : M) (hx : x ∈ bundleRowDomain (V := V) (T := T) (S := S) (W := W) i) :
    (L x).ker ≃L[ℝ] (bundleRowInChart (V := V) (T := T) (S := S) (W := W) (L := L) i x).ker :=
  bundleRowKernelEquiv _ _ ((trivializationAt S V i).continuousLinearEquivAt ℝ x hx.1)
    ((trivializationAt W T i).continuousLinearEquivAt ℝ x hx.2)
    (bundleRowInChart_apply (V := V) (T := T) (S := S) (W := W) (L := L) i x hx)


/-- Local coordinates for the actual kernel, inside a source bundle chart.
The source chart in these two identities is the same chart used by the row. -/
structure BundleKernelChart (i : M) where
  domain : Set M
  isOpen_domain : IsOpen domain
  center_mem : i ∈ domain
  withinCharts : domain ⊆ bundleRowDomain (V := V) (T := T) (S := S) (W := W) i
  inclusion : M → KernelAtlasModel S W →L[ℝ] S
  smooth_inclusion : ContMDiffOn I 𝓘(ℝ, KernelAtlasModel S W →L[ℝ] S) ∞ inclusion domain
  coordinates : S →L[ℝ] KernelAtlasModel S W
  fiberEquiv : ∀ x ∈ domain, KernelAtlasModel S W ≃L[ℝ] (L x).ker
  inclusion_eq : ∀ x (hx : x ∈ domain) v,
    inclusion x v = (trivializationAt S V i).continuousLinearEquivAt ℝ x (withinCharts hx).1
      ((fiberEquiv x hx v : (L x).ker) : V x)
  coordinates_eq : ∀ x (hx : x ∈ domain) (v : (L x).ker),
    coordinates ((trivializationAt S V i).continuousLinearEquivAt ℝ x (withinCharts hx).1 (v : V x)) =
      (fiberEquiv x hx).symm v

/-- A smooth Hom-section, surjective at the center, supplies such a chart by pulling
back the universal chart on the space of surjective linear operators. -/
def bundleKernelChart (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (L x))) (i : M) (hi : Function.Surjective (L i)) :
    BundleKernelChart (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) i := by
  let O := bundleRowDomain (V := V) (T := T) (S := S) (W := W) i
  let r := bundleRowInChart (V := V) (T := T) (S := S) (W := W) (L := L) i
  have hO : IsOpen O := (trivializationAt S V i).open_baseSet.inter (trivializationAt W T i).open_baseSet
  have hiO : i ∈ O := ⟨mem_baseSet_trivializationAt S V i, mem_baseSet_trivializationAt W T i⟩
  have hr := bundleRowInChart_contMDiffOn (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) hL i
  have hb : Function.Surjective (r i) := by
    intro w
    let d := (trivializationAt W T i).continuousLinearEquivAt ℝ i hiO.2
    obtain ⟨v, hv⟩ := hi (d.symm w)
    refine ⟨(trivializationAt S V i).continuousLinearEquivAt ℝ i hiO.1 v, ?_⟩
    exact (bundleRowInChart_apply (V := V) (T := T) (S := S) (W := W) (L := L) i i hiO v).trans ((congrArg d hv).trans (d.apply_symm_apply w))
  let c := kernelAtlasChart (id : (S →L[ℝ] W) → S →L[ℝ] W) contDiff_id (r i) hb
  let U := O ∩ r ⁻¹' c.domain
  let e (x : M) (hx : x ∈ O) := bundleKernelInChart (V := V) (T := T) (S := S) (W := W) (L := L) i x hx
  refine {
    domain := U
    isOpen_domain := hr.continuousOn.isOpen_inter_preimage hO c.isOpen_domain
    center_mem := ⟨hiO, c.center_mem⟩
    withinCharts := inter_subset_left
    inclusion := fun x ↦ c.inclusion (r x)
    smooth_inclusion := c.smooth_inclusion.contMDiffOn.comp (hr.mono inter_subset_left) (fun _ hx ↦ hx.2)
    coordinates := c.coordinates
    fiberEquiv := fun x hx ↦ (c.fiberEquiv (r x) hx.2).trans (e x hx.1).symm
    inclusion_eq := ?_
    coordinates_eq := ?_ }
  · intro x hx v
    let s := (trivializationAt S V i).continuousLinearEquivAt ℝ x hx.1.1
    let u := c.fiberEquiv (r x) hx.2 v
    change c.inclusion (r x) v = s (s.symm (u : S))
    exact (c.inclusion_eq (r x) hx.2 v).trans (s.apply_symm_apply _).symm
  · intro x hx v
    exact c.coordinates_eq (r x) hx.2 (e x hx.1 v)

namespace BundleKernelChart

variable {I V T S W L} {i j : M}
  (c : BundleKernelChart (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) i) (d : BundleKernelChart (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) j)

/-- Forward chart, actual source-bundle transition, then inverse coordinates. -/
def transition (x : M) : KernelAtlasModel S W →L[ℝ] KernelAtlasModel S W :=
  d.coordinates.comp (((trivializationAt S V i).coordChangeL ℝ (trivializationAt S V j) x).toContinuousLinearMap.comp (c.inclusion x))

theorem smooth_transition :
    ContMDiffOn I 𝓘(ℝ, KernelAtlasModel S W →L[ℝ] KernelAtlasModel S W) ∞
      (c.transition d) (c.domain ∩ d.domain) := by
  have h := contMDiffOn_coordChangeL (IB := I) (n := ∞) (trivializationAt S V i) (trivializationAt S V j)
  exact contMDiffOn_const.clm_comp ((h.mono (fun _ hx ↦ ⟨(c.withinCharts hx.1).1, (d.withinCharts hx.2).1⟩)).clm_comp
    (c.smooth_inclusion.mono inter_subset_left))

/-- The transition is the change between the two equivalences with the actual
kernel at this point. The target bundle need not admit any global frame. -/
theorem transition_apply {x : M} (hx : x ∈ c.domain ∩ d.domain) (v : KernelAtlasModel S W) :
    c.transition d x v = (d.fiberEquiv x hx.2).symm (c.fiberEquiv x hx.1 v) := by
  let a := trivializationAt S V i
  let b := trivializationAt S V j
  have ha : x ∈ a.baseSet := (c.withinCharts hx.1).1
  have hb : x ∈ b.baseSet := (d.withinCharts hx.2).1
  rw [← d.coordinates_eq x hx.2]
  change d.coordinates ((a.coordChangeL ℝ b x) (c.inclusion x v)) = _
  rw [c.inclusion_eq x hx.1, a.coe_coordChangeL b ⟨ha, hb⟩]
  change d.coordinates (b.linearEquivAt ℝ x hb ((a.linearEquivAt ℝ x ha).symm ((a.linearEquivAt ℝ x ha) _))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end BundleKernelChart

namespace BundleKernelChart

variable {I V T S W L} {i j : M}
  (c : BundleKernelChart (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) i)

open scoped Classical in
/-- Extending the coordinates by zero gives a total function outside the chart. -/
private def forward (x : M) (v : (L x).ker) : KernelAtlasModel S W :=
  if hx : x ∈ c.domain then (c.fiberEquiv x hx).symm v else 0

open scoped Classical in
private def backward (x : M) (v : KernelAtlasModel S W) : (L x).ker :=
  if hx : x ∈ c.domain then c.fiberEquiv x hx v else 0

def pretrivialization : Pretrivialization (KernelAtlasModel S W)
    (TotalSpace.proj (F := KernelAtlasModel S W) (E := fun x ↦ (L x).ker)) where
  toFun p := (p.1, c.forward p.1 p.2)
  invFun p := ⟨p.1, c.backward p.1 p.2⟩
  source := TotalSpace.proj ⁻¹' c.domain
  target := c.domain ×ˢ univ
  map_source' := fun _ hx ↦ ⟨hx, mem_univ _⟩
  map_target' := fun _ hx ↦ hx.1
  left_inv' := by
    rintro ⟨x,v⟩ hx
    have h : x ∈ c.domain := hx
    apply congrArg (TotalSpace.mk x)
    change c.backward x (c.forward x v) = v
    simp only [forward, backward, dif_pos h, ContinuousLinearEquiv.apply_symm_apply]
  right_inv' := by
    rintro ⟨x,v⟩ hx
    have h : x ∈ c.domain := hx.1
    apply Prod.ext
    · rfl
    change c.forward x (c.backward x v) = v
    simp only [forward, backward, dif_pos h, ContinuousLinearEquiv.symm_apply_apply]
  open_target := c.isOpen_domain.prod isOpen_univ
  baseSet := c.domain
  open_baseSet := c.isOpen_domain
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem pretrivialization_isLinear : c.pretrivialization.IsLinear ℝ where
  linear x hx := by
    have h : x ∈ c.domain := hx
    change IsLinearMap ℝ (c.forward x)
    exact {
      map_add := fun u v ↦ by simp [forward, h]
      map_smul := fun a u ↦ by simp [forward, h] }

theorem pretrivialization_symm {x : M} (hx : x ∈ c.domain) (v : KernelAtlasModel S W) :
    c.pretrivialization.symm x v = c.fiberEquiv x hx v := by
  rw [Pretrivialization.symm_apply c.pretrivialization hx]
  change c.backward x v = c.fiberEquiv x hx v
  exact dif_pos hx

theorem transition_pretrivialization (d : BundleKernelChart (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) j)
    {x : M} (hx : x ∈ c.domain ∩ d.domain) (v : KernelAtlasModel S W) :
    c.transition d x v = (d.pretrivialization ⟨x, c.pretrivialization.symm x v⟩).2 := by
  change c.transition d x v = d.forward x _
  rw [c.transition_apply d hx, c.pretrivialization_symm hx.1, forward, dif_pos hx.2]

end BundleKernelChart

/-- A smooth, pointwise surjective morphism between two smooth vector bundles
has a vector prebundle whose fibers are exactly its kernels. -/
def bundleKernelPrebundle (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (L x))) (honto : ∀ x, Function.Surjective (L x)) :
    VectorPrebundle ℝ (KernelAtlasModel S W) (fun x ↦ (L x).ker) := by
  let c := fun i ↦ bundleKernelChart (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) hL i (honto i)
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
        fun _ hx ↦ (c i).transition_pretrivialization (c j) hx⟩
    totalSpaceMk_isInducing := by
      intro i
      let e := ((c i).fiberEquiv i (c i).center_mem).symm
      have he : IsInducing fun v : (L i).ker ↦ (i, e v) :=
        isInducing_const_prod.mpr e.toHomeomorph.isInducing
      convert he using 1
      funext v
      apply Prod.ext
      · rfl
      exact dif_pos (c i).center_mem }

/-- The actual kernel prebundle carries the smooth bundle atlas defined by the
coordinate changes through the source bundle. -/
theorem bundleKernelPrebundle_isContMDiff
    (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (L x))) (honto : ∀ x, Function.Surjective (L x)) :
    (bundleKernelPrebundle (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) hL honto).IsContMDiff I ∞ where
  exists_contMDiffCoordChange := by
    let c := fun i ↦ bundleKernelChart (I := I) (V := V) (T := T) (S := S) (W := W) (L := L) hL i (honto i)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨(c i).transition (c j), (c i).smooth_transition (c j),
      fun _ hx ↦ (c i).transition_pretrivialization (c j) hx⟩

end CriticalEmbedding.Phase1
