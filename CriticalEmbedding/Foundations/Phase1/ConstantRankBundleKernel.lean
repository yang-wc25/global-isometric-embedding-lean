import CriticalEmbedding.Foundations.Phase1.BundleKernel
import CriticalEmbedding.Foundations.Phase1.ManifoldKernel
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # The actual kernel bundle of a constant-rank morphism

Both bundles may be nontrivial and use arbitrary finite-dimensional normed models.
A pair of genuine trivializations reads the row in fixed coordinates. A constant
linear change to Euclidean coordinates permits the kernel graph theorem to be
applied; the graph is then expressed in the original source chart. The model
for every kernel chart is the same, even when the row is not onto its target.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

section CoordinateRank

variable {V W S T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Changing source and target frames preserves the rank of the actual range. -/
theorem bundleRow_range_finrank (b : V →L[ℝ] W) (c : S →L[ℝ] T)
    (e : V ≃L[ℝ] S) (d : W ≃L[ℝ] T) (h : ∀ v, c (e v) = d (b v)) :
    Module.finrank ℝ c.range = Module.finrank ℝ b.range := by
  have hm : b.range.map d.toLinearEquiv.toLinearMap = c.range := by
    ext u
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨e v, h v⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := e.surjective w
      exact ⟨b v, ⟨v, rfl⟩, (h v).symm⟩
  rw [← hm]
  exact d.toLinearEquiv.finrank_map_eq b.range

end CoordinateRank

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  (S W : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (V T : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  (L : ∀ x, V x →L[ℝ] T x) (r : ℕ)

local notation "Z" => Fin (Module.finrank ℝ S - r) → ℝ

/-- A chart of the true kernel in the given source bundle chart. Its columns
vary smoothly; the inverse reads model coordinates by one fixed linear map. -/
structure ConstantRankBundleChart (i : M) where
  domain : Set M
  isOpen_domain : IsOpen domain
  center_mem : i ∈ domain
  withinChart : domain ⊆ (trivializationAt S V i).baseSet
  inclusion : M → Z →L[ℝ] S
  smooth_inclusion : ContMDiffOn I 𝓘(ℝ, Z →L[ℝ] S) ∞ inclusion domain
  coordinates : S →L[ℝ] Z
  fiberEquiv : ∀ x ∈ domain, Z ≃L[ℝ] (L x).ker
  inclusion_eq : ∀ x (hx : x ∈ domain) v,
    inclusion x v = (trivializationAt S V i).continuousLinearEquivAt ℝ x (withinChart hx)
      ((fiberEquiv x hx v : (L x).ker) : V x)
  coordinates_eq : ∀ x (hx : x ∈ domain) (v : (L x).ker),
    coordinates ((trivializationAt S V i).continuousLinearEquivAt ℝ x (withinChart hx) (v : V x)) =
      (fiberEquiv x hx).symm v

variable (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (hr : ∀ x, Module.finrank ℝ (L x).range = r)

/-- Constant rank of the actual fiber operators supplies each chart. -/
def constantRankBundleChart (i : M) : ConstantRankBundleChart I S V T L r i := by
  classical
  apply Classical.choice
  let e := trivializationAt S V i
  let d := trivializationAt W T i
  let O := e.baseSet ∩ d.baseSet
  have hi : i ∈ O := ⟨mem_baseSet_trivializationAt S V i, mem_baseSet_trivializationAt W T i⟩
  let ES := EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
  let EW := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
  let s : S ≃L[ℝ] ES := toEuclidean
  let w : W ≃L[ℝ] EW := toEuclidean
  let A := fun x => ContinuousLinearMap.inCoordinates S V W T i x i x (L x)
  let B := fun x => w.toContinuousLinearMap.comp ((A x).comp s.symm.toContinuousLinearMap)
  have hA : ContMDiffOn I 𝓘(ℝ, S →L[ℝ] W) ∞ A O :=
    ((trivializationAt (S →L[ℝ] W) (fun x => V x →L[ℝ] T x) i).contMDiffOn_section_iff
      (e.open_baseSet.inter d.open_baseSet) Subset.rfl).mp hL.contMDiffOn
  have hB : ContMDiffOn I 𝓘(ℝ, ES →L[ℝ] EW) ∞ B O :=
    contMDiffOn_const.clm_comp (hA.clm_comp contMDiffOn_const)
  let ex (x : M) (hx : x ∈ O) := (e.continuousLinearEquivAt ℝ x hx.1).trans s
  let dx (x : M) (hx : x ∈ O) := (d.continuousLinearEquivAt ℝ x hx.2).trans w
  have hinter (x : M) (hx : x ∈ O) (v : V x) : B x (ex x hx v) = dx x hx (L x v) := by
    change w (A x (s.symm (s (e.continuousLinearEquivAt ℝ x hx.1 v)))) = _
    rw [s.symm_apply_apply]
    rw [show A x = _ from ContinuousLinearMap.inCoordinates_eq (ϕ := L x) hx.1 hx.2]
    change w (d.continuousLinearEquivAt ℝ x hx.2 (L x ((e.continuousLinearEquivAt ℝ x hx.1).symm
        (e.continuousLinearEquivAt ℝ x hx.1 v)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hBr (x : M) (hx : x ∈ O) : Module.finrank ℝ (B x).range = r :=
    (bundleRow_range_finrank (L x) (B x) (ex x hx) (dx x hx) (hinter x hx)).trans (hr x)
  let kx (x : M) (hx : x ∈ O) := bundleRowKernelEquiv (L x) (B x) (ex x hx) (dx x hx) (hinter x hx)
  obtain ⟨U, hU, hiU, hUO, G, hG, hφ⟩ := exists_local_constantRank_kernel_chart_over_manifold
    B (e.open_baseSet.inter d.open_baseSet) hB hi (fun x hx => (hBr x hx).trans (hBr i hi).symm)
  choose φ hin hout using hφ
  have hdim : Module.finrank ℝ Z = Module.finrank ℝ (B i).ker := by
    rw [Module.finrank_fin_fun]
    have hs := s.toLinearEquiv.finrank_eq
    have hb := (B i).toLinearMap.finrank_range_add_finrank_ker
    have hb' := hBr i hi
    omega
  let k : Z ≃L[ℝ] (B i).ker := ContinuousLinearEquiv.ofFinrankEq hdim
  refine ⟨{
    domain := U
    isOpen_domain := hU
    center_mem := hiU
    withinChart := fun x hx => (hUO hx).1
    inclusion := fun x => s.symm.toContinuousLinearMap.comp ((G x).comp k.toContinuousLinearMap)
    smooth_inclusion := contMDiffOn_const.clm_comp (hG.clm_comp contMDiffOn_const)
    coordinates := k.symm.toContinuousLinearMap.comp ((B i).ker.orthogonalProjectionOnto.comp s.toContinuousLinearMap)
    fiberEquiv := fun x hx => (k.trans (φ x hx)).trans (kx x (hUO hx)).symm
    inclusion_eq := ?_
    coordinates_eq := ?_ }⟩
  · intro x hx v
    let eₓ := e.continuousLinearEquivAt ℝ x (hUO hx).1
    change s.symm (G x (k v)) = eₓ (eₓ.symm (s.symm ((φ x hx (k v) : (B x).ker) : ES)))
    rw [eₓ.apply_symm_apply, hin x hx]
  · intro x hx v
    exact congrArg k.symm (hout x hx (kx x (hUO hx) v)).symm

namespace ConstantRankBundleChart

variable {I V T S W L r} {i j : M}
  (c : ConstantRankBundleChart I S V T L r i) (d : ConstantRankBundleChart I S V T L r j)

/-- Forward chart, actual source-bundle transition, then inverse coordinates. -/
def transition (x : M) : Z →L[ℝ] Z :=
  d.coordinates.comp (((trivializationAt S V i).coordChangeL ℝ (trivializationAt S V j) x).toContinuousLinearMap.comp (c.inclusion x))

theorem smooth_transition :
    ContMDiffOn I 𝓘(ℝ, Z →L[ℝ] Z) ∞
      (c.transition d) (c.domain ∩ d.domain) := by
  have h := contMDiffOn_coordChangeL (IB := I) (n := ∞) (trivializationAt S V i) (trivializationAt S V j)
  exact contMDiffOn_const.clm_comp ((h.mono (fun _ hx ↦ ⟨c.withinChart hx.1, d.withinChart hx.2⟩)).clm_comp
    (c.smooth_inclusion.mono inter_subset_left))

/-- The transition is the change between the two equivalences with the actual
kernel at this point. The target bundle need not admit any global frame. -/
theorem transition_apply {x : M} (hx : x ∈ c.domain ∩ d.domain) (v : Z) :
    c.transition d x v = (d.fiberEquiv x hx.2).symm (c.fiberEquiv x hx.1 v) := by
  let a := trivializationAt S V i
  let b := trivializationAt S V j
  have ha : x ∈ a.baseSet := c.withinChart hx.1
  have hb : x ∈ b.baseSet := d.withinChart hx.2
  rw [← d.coordinates_eq x hx.2]
  change d.coordinates ((a.coordChangeL ℝ b x) (c.inclusion x v)) = _
  rw [c.inclusion_eq x hx.1, a.coe_coordChangeL b ⟨ha, hb⟩]
  change d.coordinates (b.linearEquivAt ℝ x hb ((a.linearEquivAt ℝ x ha).symm ((a.linearEquivAt ℝ x ha) _))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end ConstantRankBundleChart

namespace ConstantRankBundleChart

variable {I V T S W L r} {i j : M}
  (c : ConstantRankBundleChart I S V T L r i)

open scoped Classical in
/-- Extending the coordinates by zero gives a total function outside the chart. -/
private def forward (x : M) (v : (L x).ker) : Z :=
  if hx : x ∈ c.domain then (c.fiberEquiv x hx).symm v else 0

open scoped Classical in
private def backward (x : M) (v : Z) : (L x).ker :=
  if hx : x ∈ c.domain then c.fiberEquiv x hx v else 0

def pretrivialization : Pretrivialization (Z)
    (TotalSpace.proj (F := Z) (E := fun x ↦ (L x).ker)) where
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

theorem pretrivialization_symm {x : M} (hx : x ∈ c.domain) (v : Z) :
    c.pretrivialization.symm x v = c.fiberEquiv x hx v := by
  rw [Pretrivialization.symm_apply c.pretrivialization hx]
  change c.backward x v = c.fiberEquiv x hx v
  exact dif_pos hx

theorem transition_pretrivialization (d : ConstantRankBundleChart I S V T L r j)
    {x : M} (hx : x ∈ c.domain ∩ d.domain) (v : Z) :
    c.transition d x v = (d.pretrivialization ⟨x, c.pretrivialization.symm x v⟩).2 := by
  change c.transition d x v = d.forward x _
  rw [c.transition_apply d hx, c.pretrivialization_symm hx.1, forward, dif_pos hx.2]

end ConstantRankBundleChart

/-- The original kernel subtypes, with their inherited topologies, form a
vector prebundle of rank equal to the source dimension minus the actual row rank. -/
def constantRankBundleKernelPrebundle :
    VectorPrebundle ℝ (Z) (fun x ↦ (L x).ker) := by
  let c := fun i ↦ constantRankBundleChart I S W V T L r hL hr i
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
theorem constantRankBundleKernelPrebundle_isContMDiff :
    (constantRankBundleKernelPrebundle I S W V T L r hL hr).IsContMDiff I ∞ where
  exists_contMDiffCoordChange := by
    let c := fun i ↦ constantRankBundleChart I S W V T L r hL hr i
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨(c i).transition (c j), (c i).smooth_transition (c j),
      fun _ hx ↦ (c i).transition_pretrivialization (c j) hx⟩

include I W hL hr in
/-- The kernel has the stated rank at every point, including points in bundles
whose rows never surject onto their ambient target. -/
theorem constantRankBundleKernel_finrank (x : M) :
    Module.finrank ℝ (L x).ker = Module.finrank ℝ S - r := by
  let c := constantRankBundleChart I S W V T L r hL hr x
  exact (c.fiberEquiv x c.center_mem).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_fin_fun ℝ)

end CriticalEmbedding.Phase1
