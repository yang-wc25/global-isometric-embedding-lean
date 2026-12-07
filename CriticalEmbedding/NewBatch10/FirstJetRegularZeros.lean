import CriticalEmbedding.NewBatch10.FirstJetPostcomposition
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.LinearAlgebra.Dual.Lemmas

open MeasureTheory Set
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch10

theorem ae_surjective_fderiv_at_zero_of_firstJet_submersion
    {p : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Set ((Fin p → ℝ) × X)) (hS : IsOpen S)
    (f : (Fin p → ℝ) → X → F)
    (hJ : ContDiffOn ℝ ∞
      (fun z : (Fin p → ℝ) × X ↦
        (f z.1 z.2, fderiv ℝ (f z.1) z.2)) S)
    (hsur : ∀ (a : Fin p → ℝ) (x : X), (a, x) ∈ S →
      f a x = 0 → ¬ Function.Surjective (fderiv ℝ (f a) x) →
      Function.Surjective (fderiv ℝ (fun b : Fin p → ℝ ↦
        (f b x, fderiv ℝ (f b) x)) a)) :
    ∀ᵐ a : (Fin p → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → f a x = 0 →
        Function.Surjective (fderiv ℝ (f a) x) := by
  classical
  let P := Fin p → ℝ
  let Λ := F →L[ℝ] ℝ
  let Y := (P × X) × Λ
  let Z := (F × (X →L[ℝ] ℝ)) × ℝ
  let b := Module.finBasis ℝ F
  let J (z : P × X) : F × (X →L[ℝ] F) :=
    (f z.1 z.2, fderiv ℝ (f z.1) z.2)
  let bad : Set (P × X) :=
    {z | z ∈ S ∧ (J z).1 = 0 ∧ ¬ Function.Surjective (J z).2}
  let W : Set Y := Prod.fst ⁻¹' S
  let α (w : Y) : P := w.1.1
  let H (j : Fin (Module.finrank ℝ F)) (w : Y) : Z :=
    (((J w.1).1, w.2.comp (J w.1).2), w.2 (b j) - 1)
  let R (j : Fin (Module.finrank ℝ F)) : Set Y :=
    {w | w.1 ∈ bad ∧ H j w = 0}

  have separate (D : X →L[ℝ] F) (hn : ¬ Function.Surjective D) :
      ∃ (j : Fin (Module.finrank ℝ F)) (L : Λ), L.comp D = 0 ∧ L (b j) = 1 := by
    have hproper : D.toLinearMap.range ≠ ⊤ :=
      fun h ↦ hn (LinearMap.range_eq_top.mp h)
    obtain ⟨j, hj⟩ : ∃ j, b j ∉ D.toLinearMap.range := by
      by_contra! hall
      exact hproper ((Submodule.eq_top_iff_forall_basis_mem b).mpr hall)
    obtain ⟨ℓ, hℓ, hmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
    have hkill (u : X) : ℓ (D u) = 0 :=
      LinearMap.mem_ker.mp ((LinearMap.le_ker_iff_map.mpr hmap)
        (LinearMap.mem_range_self D.toLinearMap u))
    refine ⟨j, (ℓ (b j))⁻¹ • (LinearMap.toContinuousLinearMap ℓ : Λ), ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro u
      change (ℓ (b j))⁻¹ * ℓ (D u) = 0
      rw [hkill u, mul_zero]
    · change (ℓ (b j))⁻¹ * ℓ (b j) = 1
      exact inv_mul_cancel₀ hℓ

  have hW : IsOpen W := hS.preimage continuous_fst
  have hα : ContDiffOn ℝ ∞ α W :=
    ((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : P × X → P)).comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Y → P × X))).contDiffOn
  have hJs : ContDiffOn ℝ ∞ J S := hJ
  have hH (j : Fin (Module.finrank ℝ F)) : ContDiffOn ℝ ∞ (H j) W := by
    have hjw : ContDiffOn ℝ ∞ (fun w : Y ↦ J w.1) W :=
      hJs.comp (f := (Prod.fst : Y → P × X)) contDiff_fst.contDiffOn (fun _ hw ↦ hw)
    have hθ : ContDiffOn ℝ ∞ (Prod.snd : Y → Λ) W := contDiff_snd.contDiffOn
    have hev : ContDiffOn ℝ ∞ (fun w : Y ↦ w.2 (b j)) W :=
      hθ.clm_apply (contDiffOn_const (c := b j))
    exact (hjw.fst.prodMk (hθ.clm_comp hjw.snd)).prodMk (hev.sub (contDiffOn_const (c := (1 : ℝ))))

  have onto (j : Fin (Module.finrank ℝ F)) (w : Y) (hw : w ∈ R j) :
      Function.Surjective (fderiv ℝ (H j) w) := by
    rcases w with ⟨⟨a, x⟩, θ⟩
    let z : P × X := (a, x)
    let w : Y := (z, θ)
    have hz : z ∈ bad := hw.1
    have hzero : H j w = 0 := hw.2
    have hkill : θ.comp (J z).2 = 0 := congrArg (fun q : Z ↦ q.1.2) hzero
    have hnorm : θ (b j) = 1 :=
      sub_eq_zero.mp (show θ (b j) - 1 = 0 from congrArg (fun q : Z ↦ q.2) hzero)
    have hd : HasFDerivAt J (fderiv ℝ J z) z :=
      ((hJs.contDiffAt (hS.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    have hsliceeq :
        fderiv ℝ (fun q : P ↦ J (q, x)) a =
          (fderiv ℝ J z).comp (ContinuousLinearMap.inl ℝ P X) :=
      (hd.comp (f := fun q : P ↦ (q, x)) a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a x)).fderiv
    have hfst : HasFDerivAt (Prod.fst : Y → P × X)
        (ContinuousLinearMap.fst ℝ (P × X) Λ) w := hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : Y → Λ)
        (ContinuousLinearMap.snd ℝ (P × X) Λ) w := hasFDerivAt_snd
    have hjw : HasFDerivAt (fun y : Y ↦ J y.1)
        ((fderiv ℝ J z).comp (ContinuousLinearMap.fst ℝ (P × X) Λ)) w :=
      hd.comp (f := (Prod.fst : Y → P × X)) w hfst
    let ev : Y →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).comp (ContinuousLinearMap.snd ℝ (P × X) Λ)
    have hev : HasFDerivAt (fun y : Y ↦ y.2 (b j) - 1) ev w :=
      ev.hasFDerivAt.sub_const (1 : ℝ)
    have hdH := ((hjw.fst.prodMk (hsnd.clm_comp hjw.snd)).prodMk hev).fderiv
    have hformula (da : P) (μ : Λ) :
        fderiv ℝ (H j) w ((da, 0), μ) =
          (((fderiv ℝ J z (da, 0)).1,
            θ.comp (fderiv ℝ J z (da, 0)).2 + μ.comp (J z).2), μ (b j)) :=
      DFunLike.congr_fun hdH ((da, 0), μ)
    rintro ⟨⟨v, ℓ⟩, t⟩
    obtain ⟨da, hda⟩ := hsur a x hz.1 hz.2.1 hz.2.2 (v, ℓ.smulRight (b j))
    have hvar : fderiv ℝ J z (da, 0) = (v, ℓ.smulRight (b j)) :=
      (DFunLike.congr_fun hsliceeq da).symm.trans hda
    refine ⟨((da, 0), t • θ), ?_⟩
    rw [hformula, hvar]
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply ContinuousLinearMap.ext
        intro u
        have hkillu : θ ((J z).2 u) = 0 := DFunLike.congr_fun hkill u
        change θ (ℓ u • b j) + t * θ ((J z).2 u) = ℓ u
        rw [map_smul, hnorm, hkillu, mul_zero, add_zero, smul_eq_mul, mul_one]
    · change t * θ (b j) = t
      rw [hnorm, mul_one]

  have rankBound {j : Fin (Module.finrank ℝ F)} {w : Y}
      (honto : Function.Surjective (fderiv ℝ (H j) w)) :
      Module.finrank ℝ Y <
        p + Module.finrank ℝ (LinearMap.range (fderiv ℝ (H j) w).toLinearMap) := by
    have hF : Module.finrank ℝ (F →L[ℝ] ℝ) = Module.finrank ℝ F := by
      let e : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
      exact e.symm.finrank_eq.trans Subspace.dual_finrank_eq
    have hX : Module.finrank ℝ (X →L[ℝ] ℝ) = Module.finrank ℝ X := by
      let e : (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (X →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
      exact e.symm.finrank_eq.trans Subspace.dual_finrank_eq
    rw [(LinearMap.range_eq_top (f := (fderiv ℝ (H j) w).toLinearMap)).mpr honto, finrank_top]
    change Module.finrank ℝ (((Fin p → ℝ) × X) × (F →L[ℝ] ℝ)) <
      p + Module.finrank ℝ ((F × (X →L[ℝ] ℝ)) × ℝ)
    simp only [Module.finrank_prod, Module.finrank_fin_fun, CommSemiring.finrank_self, hF, hX]
    omega

  have hnull (j : Fin (Module.finrank ℝ F)) : volume (α '' R j) = 0 := by
    apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume (R j) α
    intro w hw
    obtain ⟨V, hVo, hwV, _, hv⟩ :=
      GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
        (p := p) (U := W) (f := H j) (α := α) hW (hH j) hα
        (show w ∈ W from hw.1.1) hw.2 (rankBound (onto j w hw))
    refine ⟨V, hVo, hwV, measure_mono_null ?_ hv⟩
    rintro _ ⟨y, ⟨hy, hyV⟩, rfl⟩
    exact ⟨y, ⟨hyV, hy.2⟩, rfl⟩
  have hbad : volume (Prod.fst '' bad) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null hnull)
    rintro _ ⟨⟨a, x⟩, hx, rfl⟩
    obtain ⟨j, θ, hk, hb⟩ := separate (J (a, x)).2 hx.2.2
    apply Set.mem_iUnion.mpr
    refine ⟨j, ((a, x), θ), ⟨hx, ?_⟩, rfl⟩
    change (((J (a, x)).1, θ.comp (J (a, x)).2), θ (b j) - 1) = ((0, 0), 0)
    rw [hx.2.1, hk, hb, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad] with a ha
  intro x hx hzero
  by_contra hn
  exact ha ⟨(a, x), ⟨hx, hzero, hn⟩, rfl⟩

#print axioms ae_surjective_fderiv_at_zero_of_firstJet_submersion

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

/-- Almost every parameter gives regular zeros after postcomposition by a smooth submersion. -/
theorem ae_surjective_fderiv_comp_at_zero_of_firstJet_submersion
    {p : ℕ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (S : Set ((Fin p → ℝ) × X)) (hS : IsOpen S) (U : Set Y) (hU : IsOpen U)
    (f : (Fin p → ℝ) → X → Y)
    (hf : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X ↦
      (f z.1 z.2, fderiv ℝ (f z.1) z.2)) S)
    (ρ : Y → Z) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hmem : ∀ z ∈ S, f z.1 z.2 ∈ U)
    (hρsur : ∀ y ∈ U, Function.Surjective (fderiv ℝ ρ y))
    (hsur : ∀ (a : Fin p → ℝ) (x : X), (a, x) ∈ S → ρ (f a x) = 0 →
      ¬ Function.Surjective (fderiv ℝ (fun y ↦ ρ (f a y)) x) →
      Function.Surjective (fderiv ℝ (fun b : Fin p → ℝ ↦
        (f b x, fderiv ℝ (f b) x)) a)) :
    ∀ᵐ a : (Fin p → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → ρ (f a x) = 0 →
        Function.Surjective (fderiv ℝ (fun y ↦ ρ (f a y)) x) := by
  let P := Fin p → ℝ
  let J (z : P × X) : Y × (X →L[ℝ] Y) := (f z.1 z.2, fderiv ℝ (f z.1) z.2)
  let Φ (j : Y × (X →L[ℝ] Y)) : Z × (X →L[ℝ] Z) := (ρ j.1, (fderiv ℝ ρ j.1).comp j.2)
  let g (a : P) (x : X) := ρ (f a x)
  let Jg (z : P × X) : Z × (X →L[ℝ] Z) := (g z.1 z.2, fderiv ℝ (g z.1) z.2)
  have hJ : ContDiffOn ℝ ∞ J S := hf
  have hDρ : ContDiffOn ℝ ∞ (fderiv ℝ ρ) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hρ).2
  have hΦ (j : Y × (X →L[ℝ] Y)) (hj : j.1 ∈ U) : ContDiffAt ℝ ∞ Φ j := by
    have hfst : ContDiffAt ℝ ∞ (Prod.fst : Y × (X →L[ℝ] Y) → Y) j := contDiffAt_fst
    have hsnd : ContDiffAt ℝ ∞ (Prod.snd : Y × (X →L[ℝ] Y) → (X →L[ℝ] Y)) j := contDiffAt_snd
    have hv := (hρ.contDiffAt (hU.mem_nhds hj)).comp (f := Prod.fst) j hfst
    have hd := (hDρ.contDiffAt (hU.mem_nhds hj)).comp (f := Prod.fst) j hfst
    exact hv.prodMk (hd.clm_comp hsnd)
  have heq (z : P × X) (hz : z ∈ S) : Jg z = Φ (J z) := by
    have hmat : DifferentiableAt ℝ (f z.1) z.2 :=
      ((hJ.fst.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).comp
        (f := fun y : X ↦ (z.1, y)) z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).differentiableAt
    have hr := (hρ.contDiffAt (hU.mem_nhds (hmem z hz))).differentiableAt (by simp)
    exact Prod.ext rfl (fderiv_comp z.2 hr hmat)
  have hJg : ContDiffOn ℝ ∞ Jg S := by
    have hmodel : ContDiffOn ℝ ∞ (Φ ∘ J) S := fun z hz ↦
      ((hΦ (J z) (hmem z hz)).comp z (hJ.contDiffAt (hS.mem_nhds hz))).contDiffWithinAt
    exact hmodel.congr heq
  refine ae_surjective_fderiv_at_zero_of_firstJet_submersion S hS g hJg ?_
  intro a x hx hzero hbad
  let Jx (b : P) := J (b, x)
  have hi := hasFDerivAt_prodMk_left (𝕜 := ℝ) a x
  have hJx : DifferentiableAt ℝ Jx a :=
    ((hJ.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).comp
      (f := fun b : P ↦ (b, x)) a hi.differentiableAt
  have hnear : (fun b : P ↦ (b, x)) ⁻¹' S ∈ 𝓝 a :=
    hi.differentiableAt.continuousAt.preimage_mem_nhds (hS.mem_nhds hx)
  have hgerm : Filter.EventuallyEq (𝓝 a) (fun b : P ↦ Jg (b, x)) (Φ ∘ Jx) := by
    filter_upwards [hnear] with b hb
    exact heq (b, x) hb
  have hm := hmem (a, x) hx
  let A := fderiv ℝ ρ (f a x)
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr (hρsur (f a x) hm)
  obtain ⟨R, hR⟩ := A.exists_rightInverse_of_surjective hA
  have hρ₂ : ContDiffAt ℝ 2 ρ (f a x) := contDiffAt_infty.mp (hρ.contDiffAt (hU.mem_nhds hm)) 2
  have honto : Function.Surjective (fderiv ℝ Φ (Jx a)) :=
    surjective_fderiv_firstJet_postcomp_of_rightInverse ρ (f a x) (fderiv ℝ (f a) x) hρ₂ R hR
  change Function.Surjective (fderiv ℝ (fun b : P ↦ Jg (b, x)) a)
  rw [hgerm.fderiv_eq (𝕜 := ℝ), fderiv_comp a ((hΦ (Jx a) hm).differentiableAt (by simp)) hJx]
  exact honto.comp (hsur a x hx hzero hbad)

/-- Read a family through a smooth function depending on both the material point
and the ambient value. Surjectivity is required only in the ambient direction. -/
theorem ae_surjective_fderiv_fiber_comp_at_zero_of_firstJet_submersion
    {p : ℕ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (S : Set ((Fin p → ℝ) × X)) (hS : IsOpen S) (U : Set (X × Y)) (hU : IsOpen U)
    (f : (Fin p → ℝ) → X → Y)
    (hf : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X ↦
      (f z.1 z.2, fderiv ℝ (f z.1) z.2)) S)
    (ρ : X × Y → Z) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hmem : ∀ z ∈ S, (z.2, f z.1 z.2) ∈ U)
    (hρsur : ∀ w ∈ U, Function.Surjective
      ((fderiv ℝ ρ w).comp (ContinuousLinearMap.inr ℝ X Y)))
    (hsur : ∀ (a : Fin p → ℝ) (x : X), (a, x) ∈ S → ρ (x, f a x) = 0 →
      ¬ Function.Surjective (fderiv ℝ (fun u ↦ ρ (u, f a u)) x) →
      Function.Surjective (fderiv ℝ (fun b : Fin p → ℝ ↦
        (f b x, fderiv ℝ (f b) x)) a)) :
    ∀ᵐ a : (Fin p → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → ρ (x, f a x) = 0 →
        Function.Surjective (fderiv ℝ (fun u ↦ ρ (u, f a u)) x) := by
  let P := Fin p → ℝ
  let J (z : P × X) : Y × (X →L[ℝ] Y) := (f z.1 z.2, fderiv ℝ (f z.1) z.2)
  let g (a : P) (x : X) := ρ (x, f a x)
  let Jg (z : P × X) := (g z.1 z.2, fderiv ℝ (g z.1) z.2)
  let graphD (D : X →L[ℝ] Y) := (ContinuousLinearMap.id ℝ X).prod D
  have hgraph : ContDiff ℝ ∞ graphD := by
    let lift : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X × Y) :=
      ContinuousLinearMap.postcomp X (ContinuousLinearMap.inr ℝ X Y)
    have he : graphD = fun D ↦ ContinuousLinearMap.inl ℝ X Y + lift D := by
      funext D
      apply ContinuousLinearMap.ext
      intro v
      apply Prod.ext
      · change v = v + 0
        exact (add_zero v).symm
      · change D v = 0 + D v
        exact (zero_add (D v)).symm
    rw [he]
    exact contDiff_const.add lift.contDiff
  let T := X × (Y × (X →L[ℝ] Y))
  let Φ (w : T) := (ρ (w.1, w.2.1), (fderiv ℝ ρ (w.1, w.2.1)).comp (graphD w.2.2))
  have hJ : ContDiffOn ℝ ∞ J S := hf
  have hDρ : ContDiffOn ℝ ∞ (fderiv ℝ ρ) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hρ).2
  have hΦ (w : T) (hw : (w.1, w.2.1) ∈ U) : ContDiffAt ℝ ∞ Φ w := by
    have hv : ContDiffAt ℝ ∞ (fun q : T ↦ (q.1, q.2.1)) w :=
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    have hd : ContDiffAt ℝ ∞ (fun q : T ↦ graphD q.2.2) w :=
      (hgraph.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
    have hval := (hρ.contDiffAt (hU.mem_nhds hw)).comp (f := fun q : T ↦ (q.1, q.2.1)) w hv
    have hfield := (hDρ.contDiffAt (hU.mem_nhds hw)).comp (f := fun q : T ↦ (q.1, q.2.1)) w hv
    exact hval.prodMk (hfield.clm_comp hd)
  have heq (z : P × X) (hz : z ∈ S) : Jg z = Φ (z.2, J z) := by
    have hmat : DifferentiableAt ℝ (f z.1) z.2 :=
      ((hJ.fst.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)).comp
        (f := fun u : X ↦ (z.1, u)) z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).differentiableAt
    have hpair : HasFDerivAt (fun u : X ↦ (u, f z.1 u)) (graphD (fderiv ℝ (f z.1) z.2)) z.2 :=
      (hasFDerivAt_id z.2).prodMk hmat.hasFDerivAt
    have hr := (hρ.contDiffAt (hU.mem_nhds (hmem z hz))).differentiableAt (by simp)
    exact Prod.ext rfl ((hr.hasFDerivAt.comp (f := fun u : X ↦ (u, f z.1 u)) z.2 hpair).fderiv)
  have hJg : ContDiffOn ℝ ∞ Jg S := by
    have hmodel : ContDiffOn ℝ ∞ (fun z : P × X ↦ Φ (z.2, J z)) S := by
      intro z hz
      have hd : ContDiffAt ℝ ∞ (fun u : P × X ↦ (u.2, J u)) z :=
        contDiffAt_snd.prodMk (hJ.contDiffAt (hS.mem_nhds hz))
      exact ((hΦ (z.2, J z) (hmem z hz)).comp z hd).contDiffWithinAt
    exact hmodel.congr heq
  refine ae_surjective_fderiv_at_zero_of_firstJet_submersion S hS g hJg ?_
  intro a x hx hzero hbad
  let Jx (b : P) := J (b, x)
  let Φx (j : Y × (X →L[ℝ] Y)) := Φ (x, j)
  have hi := hasFDerivAt_prodMk_left (𝕜 := ℝ) a x
  have hJx : DifferentiableAt ℝ Jx a :=
    ((hJ.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)).comp
      (f := fun b : P ↦ (b, x)) a hi.differentiableAt
  have hnear : (fun b : P ↦ (b, x)) ⁻¹' S ∈ 𝓝 a :=
    hi.differentiableAt.continuousAt.preimage_mem_nhds (hS.mem_nhds hx)
  have hgerm : Filter.EventuallyEq (𝓝 a) (fun b : P ↦ Jg (b, x)) (Φx ∘ Jx) := by
    filter_upwards [hnear] with b hb
    exact heq (b, x) hb
  have hm := hmem (a, x) hx
  let A := (fderiv ℝ ρ (x, f a x)).comp (ContinuousLinearMap.inr ℝ X Y)
  have hA : A.range = ⊤ := LinearMap.range_eq_top.mpr (hρsur (x, f a x) hm)
  obtain ⟨R, hR⟩ := A.exists_rightInverse_of_surjective hA
  have hρ₂ : ContDiffAt ℝ 2 ρ (x, f a x) := contDiffAt_infty.mp (hρ.contDiffAt (hU.mem_nhds hm)) 2
  have honto : Function.Surjective (fderiv ℝ Φx (Jx a)) :=
    surjective_fderiv_firstJet_fiberPostcomp_of_rightInverse ρ x (f a x) (fderiv ℝ (f a) x) hρ₂ R hR
  have hΦx : DifferentiableAt ℝ Φx (Jx a) :=
    ((hΦ (x, Jx a) hm).differentiableAt (by simp)).comp
      (f := fun j : Y × (X →L[ℝ] Y) ↦ (x, j)) (Jx a)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (Jx a)).differentiableAt
  change Function.Surjective (fderiv ℝ (fun b : P ↦ Jg (b, x)) a)
  rw [hgerm.fderiv_eq (𝕜 := ℝ), fderiv_comp a hΦx hJx]
  exact honto.comp (hsur a x hx hzero hbad)

end CriticalEmbedding.NewBatch10
