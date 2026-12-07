import GlobalEmbedding.Paper.RegularLevelLocalGraph
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Compactness.Lindelof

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

namespace CriticalEmbedding.NewBatch10

open Manifold

private theorem surjective_fderiv_chart_iff
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    (g : M → F) (c : M) {u : E} (hu : u ∈ (extChartAt I c).target)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g ((extChartAt I c).symm u)) :
    Function.Surjective (fderiv ℝ (g ∘ (extChartAt I c).symm) u) ↔
      Function.Surjective (mvfderiv I g ((extChartAt I c).symm u)) := by
  let e := extChartAt I c
  have he : MDifferentiableAt 𝓘(ℝ, E) I e.symm u := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := c) hu
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hs : Function.Surjective (mfderiv 𝓘(ℝ, E) I e.symm u) := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := c) hu
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    obtain ⟨A, hA⟩ := h
    exact hA ▸ A.surjective
  let b := NormedSpace.fromTangentSpace (𝕜 := ℝ) u
  calc
    Function.Surjective (fderiv ℝ (g ∘ e.symm) u) ↔
        Function.Surjective (mvfderiv 𝓘(ℝ, E) (g ∘ e.symm) u) := by
      rw [mvfderiv_eq_fderiv]
      constructor
      · intro h
        exact h.comp b.surjective
      · intro h z
        obtain ⟨v, hv⟩ := h z
        exact ⟨b v, hv⟩
    _ ↔ Function.Surjective (mvfderiv I g (e.symm u)) := by
      rw [mvfderiv_comp u hg he]
      constructor
      · intro h z
        obtain ⟨v, hv⟩ := h z
        exact ⟨mfderiv 𝓘(ℝ, E) I e.symm u v, hv⟩
      · intro h
        exact h.comp hs

/-- Equal-dimensional regular zeros of a smooth family on a manifold, simultaneously
on all material charts for almost every parameter. -/
theorem ae_bijective_mvfderiv_at_zero_of_total_submersion_of_finrank_eq
    {p : ℕ} {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [SecondCountableTopology M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (S : Set ((Fin p → ℝ) × M)) (hS : IsOpen S)
    (f : (Fin p → ℝ) × M → F)
    (hf : ContMDiffOn ((𝓘(ℝ, Fin p → ℝ)).prod I) 𝓘(ℝ, F) ∞ f S)
    (hsur : ∀ z ∈ S, f z = 0 →
      ¬ Function.Surjective (mvfderiv I (fun y : M ↦ f (z.1, y)) z.2) →
      Function.Surjective (mvfderiv ((𝓘(ℝ, Fin p → ℝ)).prod I) f z)) :
    ∀ᵐ a : (Fin p → ℝ) ∂MeasureTheory.volume,
      ∀ x : M, (a, x) ∈ S → f (a, x) = 0 →
        Function.Bijective (mvfderiv I (fun y : M ↦ f (a, y)) x) := by
  classical
  let P := Fin p → ℝ
  let J := (𝓘(ℝ, P)).prod I
  let Good (c : M) (a : P) := ∀ x : M, x ∈ (extChartAt I c).source →
    (a, x) ∈ S → f (a, x) = 0 →
      Function.Bijective (mvfderiv I (fun y : M ↦ f (a, y)) x)
  have hlocal (c : M) : ∀ᵐ a : P ∂volume, Good c a := by
    let e := extChartAt I c
    let ec := extChartAt J ((0 : P), c)
    have hEc : ec = (PartialEquiv.refl P).prod e := by
      change extChartAt ((𝓘(ℝ, P)).prod I) ((0 : P), c) = _
      rw [extChartAt_prod, extChartAt_model_space_eq_id]
    have hcoord (w : P × E) : ec.symm w = (w.1, e.symm w.2) := by
      rw [hEc] <;> rfl
    have htarget : ec.target = (Set.univ : Set P) ×ˢ e.target := by
      rw [hEc] <;> rfl
    let T : Set (P × E) := ec.target ∩ ec.symm ⁻¹' S
    let g : P × E → F := f ∘ ec.symm
    have hec : ContMDiffOn 𝓘(ℝ, P × E) J ∞ ec.symm ec.target :=
      contMDiffOn_extChartAt_symm (I := J) ((0 : P), c)
    have hT : IsOpen T := hec.continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (I := J) ((0 : P), c)) hS
    have hmaps : Set.MapsTo ec.symm T S := fun {_} hw ↦ hw.2
    have hg : ContDiffOn ℝ ∞ g T :=
      (hf.comp (hec.mono (show T ⊆ ec.target from fun {_} hw ↦ hw.1)) hmaps).contDiffOn
    have hslice (a : P) (u : E) (hu : u ∈ e.target) (hmem : (a, e.symm u) ∈ S) :
        Function.Surjective (fderiv ℝ (fun v : E ↦ g (a, v)) u) ↔
        Function.Surjective (mvfderiv I (fun y : M ↦ f (a, y)) (e.symm u)) := by
      let s (y : M) := f (a, y)
      have hin : ContMDiff I J ∞ (fun y : M ↦ (a, y)) := contMDiff_const.prodMk contMDiff_id
      have hmd : MDifferentiableAt I 𝓘(ℝ, F) s (e.symm u) :=
        ((hf.contMDiffAt (hS.mem_nhds hmem)).comp (e.symm u) hin.contMDiffAt).mdifferentiableAt
          (by simp)
      have heq : (fun v : E ↦ g (a, v)) = s ∘ e.symm := by
        funext v
        change f (ec.symm (a, v)) = f (a, e.symm v)
        rw [hcoord]
      rw [heq]
      exact surjective_fderiv_chart_iff (I := I) s c hu hmd
    have hcritical (w : P × E) (hw : w ∈ T) (hz : g w = 0)
        (hbad : ¬ Function.Surjective (fderiv ℝ (fun v : E ↦ g (w.1, v)) w.2)) :
        Function.Surjective (fderiv ℝ g w) := by
      have ht' : w ∈ ec.target := hw.1
      rw [htarget] at ht'
      have hm : (w.1, e.symm w.2) ∈ S := by rw [← hcoord w]; exact hw.2
      have hz' : f (w.1, e.symm w.2) = 0 := by rw [← hcoord w]; exact hz
      have hb : ¬ Function.Surjective (mvfderiv I (fun y : M ↦ f (w.1, y)) (e.symm w.2)) :=
        fun h ↦ hbad ((hslice w.1 w.2 ht'.2 hm).mpr h)
      have hmd : MDifferentiableAt J 𝓘(ℝ, F) f (ec.symm w) :=
        (hf.contMDiffAt (hS.mem_nhds hw.2)).mdifferentiableAt (by simp)
      apply (surjective_fderiv_chart_iff (I := J) f ((0 : P), c) hw.1 hmd).mpr
      change Function.Surjective (mvfderiv J f (ec.symm w))
      rw [hcoord w]
      exact hsur (w.1, e.symm w.2) hm hz' hb
    have hAE := ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq (p := p)
      hdim T hT g hg hcritical
    filter_upwards [hAE] with a ha
    intro x hx hax hz
    have he : e.symm (e x) = x := e.left_inv hx
    have hw : (a, e x) ∈ T := by
      constructor
      · change (a, e x) ∈ ec.target
        rw [htarget]
        exact ⟨Set.mem_univ _, e.map_source hx⟩
      · change ec.symm (a, e x) ∈ S
        rw [hcoord]
        change (a, e.symm (e x)) ∈ S
        rwa [he]
    have hzero : g (a, e x) = 0 := by
      change f (ec.symm (a, e x)) = 0
      rw [hcoord]
      change f (a, e.symm (e x)) = 0
      rwa [he]
    have hm : (a, e.symm (e x)) ∈ S := by rwa [he]
    have hs := (hslice a (e x) (e.map_source hx) hm).mp (ha (e x) hw hzero)
    rw [he] at hs
    have hd : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ F :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans hdim
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := (mvfderiv I (fun y : M ↦ f (a, y)) x).toLinearMap)).mpr hs, hs⟩
  obtain ⟨C, hC, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun c : M ↦ (extChartAt I c).source) (fun c ↦ extChartAt_source_mem_nhds (I := I) c)
  letI : Countable ↥C := hC.to_subtype
  have hall : ∀ᵐ a : P ∂volume, ∀ c : ↥C, Good c.val a :=
    ae_all_iff.mpr (fun c ↦ hlocal c.val)
  filter_upwards [hall] with a ha
  intro x hx hz
  have hxc : x ∈ ⋃ c ∈ C, (extChartAt I c).source := by
    rw [hcover]
    exact Set.mem_univ x
  obtain ⟨c, hc, hxc'⟩ := Set.mem_iUnion₂.mp hxc
  exact ha ⟨c, hc⟩ x hxc' hx hz

end CriticalEmbedding.NewBatch10
