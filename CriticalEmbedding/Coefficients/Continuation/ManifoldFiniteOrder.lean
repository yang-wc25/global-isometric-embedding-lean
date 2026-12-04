module

public import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Finite derivative estimates in the material charts used at lines 1226–1248.
Compact material buffers are pushed through the actual extended coordinate maps. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold
open scoped ContDiff

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite atlas may use different model and value spaces and a different compact
material buffer for every label. The parameter and order remain common to the atlas. -/
theorem compactAtlasParameterFiniteOrders {I : Type*} [Finite I] {M V : I → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (r : ℕ) (f : ∀ i, P × M i → V i)
    (U : ∀ i, Set (P × M i)) (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContDiffOn ℝ r (f i) (U i)) (A : Set P) (K : ∀ i, Set (M i))
    (hA : IsCompact A) (hK : ∀ i, IsCompact (K i)) (hAK : ∀ i, A ×ˢ K i ⊆ U i) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ p ∈ A, ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (fun y => f i (p, y)) x‖ ≤ C := by
  classical
  have perChart (i : I) : ∃ c : ℝ, 0 < c ∧ ∀ j ≤ r, ∀ p ∈ A, ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (fun y => f i (p, y)) x‖ ≤ c := by
    obtain ⟨c, hc, hb⟩ := compactSmoothParameterFiniteOrdersOn (I := Unit) r
      (fun _ => f i) (fun _ => U i) (fun _ => hU i) (fun _ => hf i)
      A (K i) hA (hK i) (fun _ => hAK i)
    exact ⟨c, hc, hb ()⟩
  choose b _hpositive hb using perChart
  obtain ⟨c, hc⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro i j hj p hp x hx
  exact ((hb i j hj p hp x hx).trans (hc (Set.mem_range_self i))).trans (le_max_right _ _)

/-- On a boundaryless manifold the actual inverse coordinate chart gives a normed-space
representative on an open set. Compact buffers are given in the material manifold. -/
theorem compactManifoldChartFiniteOrders {D H M : Type*} [Finite D]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (r : ℕ) [IsManifold I r M]
    (f : D → M → F) (center : D → M) (K : D → Set M) (hK : ∀ i, IsCompact (K i))
    (hchart : ∀ i, K i ⊆ (extChartAt I (center i)).source)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, F) r (f i) (extChartAt I (center i)).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (f i ∘ (extChartAt I (center i)).symm)
          (extChartAt I (center i) x)‖ ≤ C := by
  let e (i : D) := extChartAt I (center i)
  have hcompact (i : D) : IsCompact (e i '' K i) :=
    (hK i).image_of_continuousOn ((continuousOn_extChartAt (I := I) (center i)).mono (hchart i))
  have hinside (i : D) : e i '' K i ⊆ (e i).target := by
    rintro y ⟨x, hx, rfl⟩
    exact (e i).map_source (hchart i hx)
  have hlocal (i : D) : ContDiffOn ℝ r (f i ∘ (e i).symm) (e i).target :=
    ((hf i).comp (contMDiffOn_extChartAt_symm (I := I) (center i)) (e i).mapsTo_symm).contDiffOn
  obtain ⟨C, hC, hb⟩ := compactChartFiniteOrders r (fun i => f i ∘ (e i).symm)
    (fun i => e i '' K i) (fun i => (e i).target) hcompact
    (fun i => isOpen_extChartAt_target (I := I) (center i)) hinside hlocal
  exact ⟨C, hC, fun i j hj x hx => hb i j hj (e i x) (mem_image_of_mem (e i) hx)⟩

/-- A jointly smooth material field has a jointly smooth representative on an open
coordinate domain containing every chart image of a point of its material domain. -/
theorem existsOpenJointChartDomain {H M : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (r : ℕ) [IsManifold I r M]
    (f : P × M → F) (center : M) (O : Set (P × M)) (hO : IsOpen O)
    (hf : ContMDiffOn ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, F) r f O) :
    ∃ U : Set (P × E), IsOpen U ∧
      ContDiffOn ℝ r (fun z : P × E => f (z.1, (extChartAt I center).symm z.2)) U ∧
      ∀ (p : P) (x : M), x ∈ (extChartAt I center).source → (p, x) ∈ O →
        (p, extChartAt I center x) ∈ U := by
  let e := extChartAt I center
  let T : Set (P × E) := univ ×ˢ e.target
  let jointChart (z : P × E) : P × M := (z.1, e.symm z.2)
  have hlift : ContMDiffOn 𝓘(ℝ, P × E) ((𝓘(ℝ, P)).prod I) r jointChart T := by
    have hfst : ContDiff ℝ r (Prod.fst : P × E → P) := contDiff_fst
    have hsnd : ContDiff ℝ r (Prod.snd : P × E → E) := contDiff_snd
    exact hfst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := I) center).comp hsnd.contMDiff.contMDiffOn
        (fun _ hz => hz.2))
  refine ⟨T ∩ jointChart ⁻¹' O, hlift.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (isOpen_extChartAt_target (I := I) center)) hO, ?_, ?_⟩
  · exact (hf.comp (hlift.mono inter_subset_left) inter_subset_right).contDiffOn
  · intro p x hx hpx
    refine ⟨⟨mem_univ _, e.map_source hx⟩, ?_⟩
    change (p, e.symm (e x)) ∈ O
    rwa [e.left_inv hx]

/-- Joint smoothness on the material product `P × M` controls spatial derivatives
through one fixed order, for all parameters in a compact set and all finite chart
buffers. Each field may have its own value space and joint open domain. -/
theorem compactManifoldParameterFiniteOrders {D H M : Type*} [Finite D]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (r : ℕ) [IsManifold I r M]
    {V : D → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (f : ∀ i, P × M → V i) (center : D → M) (A : Set P) (K : D → Set M)
    (hA : IsCompact A) (hK : ∀ i, IsCompact (K i))
    (hchart : ∀ i, K i ⊆ (extChartAt I (center i)).source)
    (O : D → Set (P × M)) (hO : ∀ i, IsOpen (O i)) (hAK : ∀ i, A ×ˢ K i ⊆ O i)
    (hf : ∀ i, ContMDiffOn ((𝓘(ℝ, P)).prod I) 𝓘(ℝ, V i) r (f i) (O i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ p ∈ A, ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (fun y => f i (p, (extChartAt I (center i)).symm y))
          (extChartAt I (center i) x)‖ ≤ C := by
  let e (i : D) := extChartAt I (center i)
  let g (i : D) (z : P × E) := f i (z.1, (e i).symm z.2)
  choose U hU hg hmem using fun i => existsOpenJointChartDomain r (f i) (center i)
    (O i) (hO i) (hf i)
  have hcompact (i : D) : IsCompact (e i '' K i) :=
    (hK i).image_of_continuousOn ((continuousOn_extChartAt (I := I) (center i)).mono (hchart i))
  have hinside (i : D) : A ×ˢ (e i '' K i) ⊆ U i := by
    rintro ⟨p, y⟩ ⟨hp, x, hx, rfl⟩
    exact hmem i p x (hchart i hx) (hAK i ⟨hp, hx⟩)
  obtain ⟨C, hC, hb⟩ := compactAtlasParameterFiniteOrders r g U hU hg A
    (fun i => e i '' K i) hA hcompact hinside
  exact ⟨C, hC, fun i j hj p hp x hx => hb i j hj p hp (e i x) (mem_image_of_mem (e i) hx)⟩

#print axioms compactAtlasParameterFiniteOrders
#print axioms compactManifoldChartFiniteOrders
#print axioms existsOpenJointChartDomain
#print axioms compactManifoldParameterFiniteOrders

end CriticalEmbedding.Coefficients.Continuation
