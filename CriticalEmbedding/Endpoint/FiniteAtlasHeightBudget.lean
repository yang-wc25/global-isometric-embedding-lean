import CriticalEmbedding.Endpoint.NativeHeightBudget
import CriticalEmbedding.Endpoint.ChartBudgetClass

/-!
# Pricing a finite physical atlas before the radius or the increments

The fixed physical charts and their closed buffers determine a comparison for
every material germ on those buffers (TeX 3323–3331). A material chart that
cannot occur near a center costs nothing there. For each of the remaining
charts, smoothness bounds the derivative of its coordinate change on a
neighborhood. Finiteness makes these simultaneous on one preferred window.
-/

noncomputable section

open Bundle Manifold IsManifold Filter Set Topology
open scoped BigOperators ContDiff Manifold

namespace CriticalEmbedding.Endpoint

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
variable {ι : Type*} [Finite ι]

local notation "IM" => 𝓘(ℝ, E n)

/-- On one preferred window, bound all material charts that can be used on
their closed buffers. The material at a point need not be the one used at
any neighboring point. -/
theorem finite_atlas_transition_budget (x : M)
    (material : ι → OpenPartialHomeomorph M (E n))
    (hatlas : ∀ i, material i ∈ maximalAtlas IM ∞ M)
    (K : ι → Set M) (hclosed : ∀ i, IsClosed (K i))
    (hsource : ∀ i, K i ⊆ (material i).source) :
    ∃ W : Set (E n), IsOpen W ∧ extChartAt IM x x ∈ W ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ z ∈ W, ∀ i, (extChartAt IM x).symm z ∈ K i →
        z ∈ ((chartAt (E n) x).symm.trans (material i)).source ∧
        DifferentiableAt ℝ (material i ∘ (extChartAt IM x).symm) z ∧
        ‖fderiv ℝ (material i ∘ (extChartAt IM x).symm) z‖ ≤ T := by
  classical
  let := Fintype.ofFinite ι
  let coord := chartAt (E n) x
  let back := (extChartAt IM x).symm
  let e (i : ι) := coord.symm.trans (material i)
  let transition (i : ι) := material i ∘ back
  let good (i : ι) (D : ℝ) := {z : E n | back z ∈ K i →
    z ∈ (e i).source ∧ DifferentiableAt ℝ (transition i) z ∧ ‖fderiv ℝ (transition i) z‖ ≤ D}
  have hlocal (i : ι) : ∃ D : ℝ, 0 ≤ D ∧ good i D ∈ 𝓝 (coord x) := by
    by_cases hx : x ∈ K i
    · have hreg : ContDiffOn ℝ ∞ (transition i) (e i).source := by
        have h := (𝓘(ℝ, E n)).contDiffOn_extendCoordChange (chart_mem_maximalAtlas x) (hatlas i)
        rw [(𝓘(ℝ, E n)).extendCoordChange_source, modelWithCornersSelf_coe, Set.image_id] at h
        exact h
      have hcoord : x ∈ coord.source := mem_chart_source _ _
      have horigin : coord x ∈ (e i).source := by
        change coord x ∈ (coord.symm.trans (material i)).source
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨coord.map_source hcoord, ?_⟩
        change coord.symm (coord x) ∈ (material i).source
        rw [coord.left_inv hcoord]
        exact hsource i hx
      have hneigh := (e i).open_source.mem_nhds horigin
      have hc := ((hreg.contDiffAt hneigh).continuousAt_fderiv (by simp)).norm
      have hbound : ∀ᶠ z in 𝓝 (coord x), ‖fderiv ℝ (transition i) z‖ <
          ‖fderiv ℝ (transition i) (coord x)‖ + 1 := hc.eventually_lt_const (lt_add_one _)
      refine ⟨_, add_nonneg (fderiv ℝ (transition i) (coord x)).opNorm_nonneg zero_le_one, ?_⟩
      filter_upwards [hneigh, hbound] with z hz hD
      exact fun _ ↦ ⟨hz, (hreg.contDiffAt ((e i).open_source.mem_nhds hz)).differentiableAt (by simp), hD.le⟩
    · have hback : back (coord x) ∈ (K i)ᶜ := by
        change (extChartAt IM x).symm (extChartAt IM x x) ∉ K i
        rwa [extChartAt_to_inv]
      have hav : back ⁻¹' (K i)ᶜ ∈ 𝓝 (coord x) :=
        (continuousAt_extChartAt_symm (I := IM) x).preimage_mem_nhds ((hclosed i).isOpen_compl.mem_nhds hback)
      refine ⟨0, le_rfl, ?_⟩
      filter_upwards [hav] with z hz
      exact fun hK ↦ False.elim (hz hK)
  choose D hD hlocal' using hlocal
  have hall : {z : E n | ∀ i, z ∈ good i (D i)} ∈ 𝓝 (coord x) := eventually_all.mpr hlocal'
  obtain ⟨W, hW, hO, hcenter⟩ := mem_nhds_iff.mp hall
  refine ⟨W, hO, hcenter, ∑ i, D i, Finset.sum_nonneg (fun i _ ↦ hD i), ?_⟩
  intro z hz i hK
  obtain ⟨hsrc, hd, hnorm⟩ := hW hz i hK
  exact ⟨hsrc, hd, hnorm.trans (Finset.single_le_sum (fun i _ ↦ hD i) (Finset.mem_univ i))⟩

/-- Fix the finite material atlas, its closed buffers, and the local native
bounds. The price is chosen before the spatial scale, the smallness parameter
implicit in the operation, and even the physical increment itself. -/
theorem exists_finite_atlas_native_price [CompactSpace M]
    (auxiliary : Reference.Draft.Metric n M) (N : ℕ)
    (material : ι → OpenPartialHomeomorph M (E n))
    (hatlas : ∀ i, material i ∈ maximalAtlas IM ∞ M)
    (K : ι → Set M) (hclosed : ∀ i, IsClosed (K i))
    (hsource : ∀ i, K i ⊆ (material i).source)
    (O : M → Set (E n)) (hO : ∀ x, IsOpen (O x)) (hcenter : ∀ x, extChartAt IM x x ∈ O x)
    (A B : M → ℝ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (f : M → E N) (s μ t : ℝ), 0 < s → 0 ≤ μ → 0 ≤ t →
      (∀ x, ∀ z ∈ O x, ∃ (i : ι) (native : E n → E N) (c : E n),
        (extChartAt IM x).symm z ∈ K i ∧
        let transition := material i ∘ (extChartAt IM x).symm
        let w := s⁻¹ • (transition z - c)
        (f ∘ (extChartAt IM x).symm =ᶠ[𝓝 z] fun y ↦ (s * μ) • native (s⁻¹ • (transition y - c))) ∧
        DifferentiableAt ℝ native w ∧ ‖native w‖ ≤ A x * t ∧ ‖fderiv ℝ native w‖ ≤ B x * t) →
      ∀ x, ‖f x‖ ≤ C * ((s * μ) * t) ∧ ‖mfderiv IM 𝓘(ℝ, E N) f x‖ ≤ C * (μ * t) ∧
        ∀ v : TangentSpace IM x, ‖mfderiv IM 𝓘(ℝ, E N) f x v‖ₑ ≤ ENNReal.ofReal (C * (μ * t)) * ‖v‖ₑ := by
  classical
  let : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  choose W hopen hctr T _ hT using fun x ↦ finite_atlas_transition_budget x material hatlas K hclosed hsource
  obtain ⟨C, hC, hcost⟩ := exists_physical_chart_operator_bound auxiliary
    (fun x ↦ O x ∩ W x) A (fun x ↦ B x * T x) (fun x ↦ (hO x).inter (hopen x))
    (fun x ↦ ⟨hcenter x, hctr x⟩) N
  refine ⟨C, hC, ?_⟩
  intro f s μ t hs hμ ht hgerm
  apply hcost f ((s * μ) * t) (μ * t)
  refine ⟨mul_nonneg (mul_nonneg hs.le hμ) ht, mul_nonneg hμ ht, ?_⟩
  intro x z hz
  obtain ⟨i, native, c, hK, hid, hnat, hval, hgrad⟩ := hgerm x z hz.1
  obtain ⟨_, hdiff, hbound⟩ := hT x z hz.2 i hK
  exact native_germ_value_and_derivative _ native _ c z hs hμ hid hdiff hbound hnat hval hgrad

#print axioms finite_atlas_transition_budget
#print axioms exists_finite_atlas_native_price

end CriticalEmbedding.Endpoint
