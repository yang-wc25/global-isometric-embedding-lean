import GlobalEmbedding.Paper.RegularLevelLocalGraph
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch10

theorem ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq
    {p : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ X = Module.finrank ℝ F)
    (S : Set ((Fin p → ℝ) × X)) (hS : IsOpen S)
    (f : (Fin p → ℝ) × X → F) (hf : ContDiffOn ℝ ∞ f S)
    (hsur : ∀ z ∈ S, f z = 0 →
      ¬ Function.Surjective (fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2) →
      Function.Surjective (fderiv ℝ f z)) :
    ∀ᵐ a : (Fin p → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → f (a, x) = 0 →
        Function.Surjective (fderiv ℝ (fun y : X ↦ f (a, y)) x) := by
  classical
  let P := Fin p → ℝ
  let R : Set (P × X) := {z | z ∈ S ∧ f z = 0 ∧
    ¬ Function.Surjective (fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2)}
  have hnull : volume ((Prod.fst : P × X → P) '' R) = 0 := by
    apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
    intro z₀ hz₀
    let K := (fderiv ℝ f z₀).ker
    obtain ⟨hd, V, W, g, hV, hzV, _, hW, _, hg, hgraph⟩ :=
      GlobalEmbedding.Paper.regular_level_local_graph hS hf hz₀.1 hz₀.2.1
        (hsur z₀ hz₀.1 hz₀.2.1 hz₀.2.2)
    have hk : Module.finrank ℝ K + Module.finrank ℝ F =
        Module.finrank ℝ P + Module.finrank ℝ X := by
      simpa only [Module.finrank_prod] using hd
    let e : P ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq (by omega)
    let O : Set P := e ⁻¹' W
    let G : P → P × X := g ∘ e
    let q : P → P := Prod.fst ∘ G
    let B : Set P := O ∩ G ⁻¹' R
    have hO : IsOpen O := hW.preimage e.continuous
    have hG : ContDiffOn ℝ ∞ G O :=
      hg.comp (f := (e : P → K)) e.contDiff.contDiffOn (fun _ hu ↦ hu)
    have hq : ContDiffOn ℝ ∞ q O := hG.fst
    have hlevel (u : P) (hu : u ∈ O) : G u ∈ V ∩ f ⁻¹' {0} := by
      rw [← hgraph]
      exact ⟨e u, hu, rfl⟩
    have hcover : (Prod.fst : P × X → P) '' (R ∩ V) ⊆ q '' B := by
      rintro _ ⟨z, hz, rfl⟩
      have him : z ∈ g '' W := by
        rw [hgraph]
        exact ⟨hz.2, hz.1.2.1⟩
      obtain ⟨k, hkW, hgk⟩ := him
      have hback : G (e.symm k) = z := (congrArg g (e.apply_symm_apply k)).trans hgk
      refine ⟨e.symm k, ⟨?_, ?_⟩, congrArg Prod.fst hback⟩
      · change e (e.symm k) ∈ W
        simpa only [e.apply_symm_apply] using hkW
      · change G (e.symm k) ∈ R
        exact hback.symm ▸ hz.1
    have hcrit (u : P) (hu : u ∈ B) : (fderiv ℝ q u).det = 0 := by
      let z := G u
      let L := fderiv ℝ f z
      let T := fderiv ℝ G u
      have hz : z ∈ R := hu.2
      have hL : HasFDerivAt f L z :=
        ((hf.contDiffAt (hS.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
      have hT : HasFDerivAt G T u :=
        ((hG.contDiffAt (hO.mem_nhds hu.1)).differentiableAt (by simp)).hasFDerivAt
      have hgerm : (f ∘ G) =ᶠ[𝓝 u] (fun _ : P ↦ (0 : F)) := by
        filter_upwards [hO.mem_nhds hu.1] with v hv
        exact (hlevel v hv).2
      have hzero : L.comp T = 0 :=
        (hL.comp (f := G) u hT).fderiv.symm.trans
          ((hgerm.fderiv_eq (𝕜 := ℝ)).trans (fderiv_const_apply (𝕜 := ℝ) (x := u) (0 : F)))
      have hproj : fderiv ℝ q u = (ContinuousLinearMap.fst ℝ P X).comp T := hT.fst.fderiv
      have hslice : fderiv ℝ (fun y : X ↦ f (z.1, y)) z.2 =
          L.comp (ContinuousLinearMap.inr ℝ P X) :=
        (hL.comp (f := fun y : X ↦ (z.1, y)) z.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
      have hn : ¬ Function.Surjective (fderiv ℝ q u) := by
        intro hon
        apply hz.2.2
        intro y
        obtain ⟨⟨a, ξ⟩, hpre⟩ := hsur z hz.1 hz.2.1 hz.2.2 y
        obtain ⟨h, hh⟩ := hon a
        have hfst : (T h).1 = a := (DFunLike.congr_fun hproj h).symm.trans hh
        have hker : L (T h) = 0 := DFunLike.congr_fun hzero h
        have hpair : ((a, ξ) : P × X) - T h = (0, ξ - (T h).2) := by
          apply Prod.ext
          · change a - (T h).1 = 0
            rw [hfst, sub_self]
          · rfl
        refine ⟨ξ - (T h).2, ?_⟩
        rw [hslice]
        change L (0, ξ - (T h).2) = y
        calc
          _ = L ((a, ξ) - T h) := congrArg L hpair.symm
          _ = L (a, ξ) - L (T h) := map_sub L _ _
          _ = y := by
            rw [hker, sub_zero]
            exact hpre
      change (fderiv ℝ q u).toLinearMap.det = 0
      apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
      intro hkbot
      exact hn (LinearMap.range_eq_top.mp (LinearMap.ker_eq_bot_iff_range_eq_top.mp hkbot))
    have hqnull : volume (q '' B) = 0 := by
      refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
        (s := B) (f := q) (f' := fderiv ℝ q) (volume : Measure P) ?_ hcrit
      intro u hu
      exact ((hq.contDiffAt (hO.mem_nhds hu.1)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
    exact ⟨V, hV, hzV, measure_mono_null hcover hqnull⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with a ha
  intro x hx hzero
  by_contra hn
  exact ha ⟨(a, x), ⟨hx, hzero, hn⟩, rfl⟩

#print axioms ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq

end CriticalEmbedding.NewBatch10
