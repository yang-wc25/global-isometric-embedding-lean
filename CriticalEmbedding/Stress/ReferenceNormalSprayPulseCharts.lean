import CriticalEmbedding.NewBatch05.AngleAtlas
import GlobalEmbedding.Paper.FreeFiniteProductManifold
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section

open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Stress

attribute [local instance] NewBatch05.realAngleChartedSpace

local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Torus" p:arg => (Fin p → Real.Angle)
local notation "TMdl" p:arg => (Fin p → E 1)
local notation "Model" n:arg p:arg => (E n × (ℝ × TMdl p))
local notation "Pulse" => Set.Icc (0 : ℝ) 1

private local instance pulseTorusChartedSpace (p : ℕ) : ChartedSpace (TMdl p) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p ↦ E 1) (fun _ : Fin p ↦ Real.Angle)

/-- Finite open parameter domains cover all material, closed-pulse and actual radian
torus marks. The scalar pulse parametrization reaches both endpoints. Each marked
domain uses the ordinary material, one pulse, and the original torus dimensions. -/
theorem referenceNormalSpray_exists_finite_open_pulse_mark_charts
    (n p : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] :
    let σ : ℝ → Pulse := fun t ↦ ⟨(1 + Real.sin t) / 2, by
      constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]⟩
    let D := fun a : M × Torus p ↦
      (chartAt (E n) a.1).target ×ˢ (univ ×ˢ (chartAt (TMdl p) a.2).target : Set (ℝ × TMdl p))
    let mark := fun (a : M × Torus p) (v : Model n p) ↦
      (((chartAt (E n) a.1).symm v.1, σ v.2.1), (chartAt (TMdl p) a.2).symm v.2.2)
    Module.finrank ℝ (Model n p) = n + 1 + p ∧
      ∃ s : Finset (M × Torus p),
        (∀ a ∈ s, IsOpen (D a) ∧
          ContMDiffOn 𝓘(ℝ, Model n p) (((𝓡 n).prod (𝓡∂ 1)).prod 𝓘(ℝ, TMdl p))
            ∞ (mark a) (D a)) ∧
        ∀ z : (M × Pulse) × Torus p, ∃ a ∈ s, ∃ v ∈ D a, mark a v = z := by
  classical
  intro σ D mark
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  let _ : IsManifold (𝓡 1) ∞ Real.Angle := NewBatch05.realAngle_isManifold ∞
  let _ : IsManifold 𝓘(ℝ, TMdl p) ∞ (Torus p) :=
    free_finite_product_isManifold (fun _ : Fin p ↦ E 1) (fun _ : Fin p ↦ Real.Angle) ∞
  have hσr : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 + Real.sin t) / 2) := by fun_prop
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ σ := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨hσr.continuous.subtype_mk (fun t ↦ (σ t).property), hσr.contMDiff⟩
  have honto : Function.Surjective σ := by
    intro d
    refine ⟨Real.arcsin (2 * (d : ℝ) - 1), Subtype.ext ?_⟩
    change (1 + Real.sin (Real.arcsin (2 * (d : ℝ) - 1))) / 2 = (d : ℝ)
    rw [Real.sin_arcsin (by linarith [d.property.1]) (by linarith [d.property.2])]
    ring
  let U := fun a : M × Torus p ↦ (chartAt (E n) a.1).source ×ˢ (chartAt (TMdl p) a.2).source
  have hcover : (univ : Set (M × Torus p)) ⊆ ⋃ a, U a := by
    intro z _
    exact mem_iUnion.2 ⟨z, mem_chart_source (E n) z.1, mem_chart_source (TMdl p) z.2⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun a ↦ (chartAt (E n) a.1).open_source.prod (chartAt (TMdl p) a.2).open_source) hcover
  refine ⟨?_, s, ?_, ?_⟩
  · simp [Module.finrank_prod, Module.finrank_pi_fintype, Nat.add_assoc]
  · intro a _
    refine ⟨(chartAt (E n) a.1).open_target.prod
      (isOpen_univ.prod (chartAt (TMdl p) a.2).open_target), ?_⟩
    have hm : ContMDiffOn 𝓘(ℝ, Model n p) (𝓡 n) ∞
        (fun v : Model n p ↦ (chartAt (E n) a.1).symm v.1) (D a) :=
      (contMDiffOn_chart_symm (I := 𝓡 n) (x := a.1)).comp
        contDiff_fst.contDiffOn.contMDiffOn (fun _ hw ↦ hw.1)
    have ht : ContMDiffOn 𝓘(ℝ, Model n p) (𝓡∂ 1) ∞
        (fun v : Model n p ↦ σ v.2.1) (D a) :=
      hσ.comp_contMDiffOn (contDiff_fst.comp contDiff_snd).contDiffOn.contMDiffOn
    have hθ : ContMDiffOn 𝓘(ℝ, Model n p) 𝓘(ℝ, TMdl p) ∞
        (fun v : Model n p ↦ (chartAt (TMdl p) a.2).symm v.2.2) (D a) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, TMdl p)) (x := a.2)).comp
        (contDiff_snd.comp contDiff_snd).contDiffOn.contMDiffOn (fun _ hw ↦ hw.2.2)
    exact (hm.prodMk ht).prodMk hθ
  · rintro ⟨⟨m, d⟩, θ⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hs (mem_univ (m, θ)))
    obtain ⟨haS, hU⟩ := mem_iUnion.1 ha
    have hm : m ∈ (chartAt (E n) a.1).source := hU.1
    have hθ : θ ∈ (chartAt (TMdl p) a.2).source := hU.2
    obtain ⟨t, htd⟩ := honto d
    refine ⟨a, haS, ((chartAt (E n) a.1) m, t, (chartAt (TMdl p) a.2) θ),
      ⟨(chartAt (E n) a.1).map_source hm, mem_univ t, (chartAt (TMdl p) a.2).map_source hθ⟩, ?_⟩
    exact Prod.ext (Prod.ext ((chartAt (E n) a.1).left_inv hm) htd)
      ((chartAt (TMdl p) a.2).left_inv hθ)

end CriticalEmbedding.Stress
