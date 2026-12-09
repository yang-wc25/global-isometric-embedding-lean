import CriticalEmbedding.Reference.GraphSeed
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import CriticalEmbedding.NewBatch10.LocalImmersionCoercivity
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-! # Transport between nearby normal planes

TeX 323–325 uses the polar of the restricted orthogonal projection. The gap
condition is checked on the two actual ambient orthogonal projections.
-/

noncomputable section
namespace CriticalEmbedding.Reference

variable {m : ℕ}

/-- Orthogonal projection from the actual source plane into the target. -/
def planeProjection (S T : Submodule ℝ (E m)) : S →L[ℝ] T :=
  T.orthogonalProjectionOnto.comp S.subtypeL

theorem nearby_planeProjection_lower (S T : Submodule ℝ (E m)) (v : S) :
    (1 - ‖S.starProjection - T.starProjection‖) * ‖v‖ ≤ ‖planeProjection S T v‖ := by
  have h := (S.starProjection - T.starProjection).le_opNorm (v : E m)
  rw [ContinuousLinearMap.sub_apply, S.starProjection_eq_self_iff.mpr v.property] at h
  have hd := norm_sub_norm_le (v : E m) (T.starProjection (v : E m))
  change (1 - ‖S.starProjection - T.starProjection‖) * ‖(v:E m)‖ ≤ ‖T.starProjection (v:E m)‖
  linarith

theorem nearby_planeProjection_injective (S T : Submodule ℝ (E m))
    (h : ‖S.starProjection - T.starProjection‖ < 1) : Function.Injective (planeProjection S T) := by
  intro v w he
  have hz : planeProjection S T (v-w) = 0 := by rw [map_sub,he,sub_self]
  have hl := nearby_planeProjection_lower S T (v-w)
  rw [hz,norm_zero] at hl
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (nonpos_of_mul_nonpos_right hl (sub_pos.mpr h)) (norm_nonneg _)

/-- Ambient-valued form for successive projections of ambient columns. -/
theorem nearby_starProjection_injective_on_plane (S T : Submodule ℝ (E m))
    (h : ‖T.starProjection - S.starProjection‖ < 1) :
    Function.Injective (fun v : S => T.starProjection (v : E m)) := by
  intro v w he
  apply nearby_planeProjection_injective S T (by rwa [norm_sub_rev])
  exact Subtype.ext he

/-- Applying the same estimate in both directions forces equal rank and
surjectivity, without separately assuming the dimensions match. -/
theorem nearby_planeProjection_bijective (S T : Submodule ℝ (E m))
    (h : ‖S.starProjection - T.starProjection‖ < 1) : Function.Bijective (planeProjection S T) := by
  have hST := nearby_planeProjection_injective S T h
  have hTS := nearby_planeProjection_injective T S (by rwa [norm_sub_rev])
  have hd : Module.finrank ℝ S = Module.finrank ℝ T := le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (f := (planeProjection S T).toLinearMap) hST)
    (LinearMap.finrank_le_finrank_of_injective (f := (planeProjection T S).toLinearMap) hTS)
  exact ⟨hST,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (planeProjection S T).toLinearMap)).mp hST⟩

open Manifold
open scoped ContDiff

/-- On one symmetric neighborhood of the diagonal, every normal push-off
meets its original sheet only at an unchanged point. The neighborhood depends
only on the immersion and works for every normal vector at every base point. -/
theorem exists_open_diagonal_normal_intersection {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f : M → E N) (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) f x)) :
    ∃ U : Set (M × M), IsOpen U ∧ Set.diagonal M ⊆ U ∧
      (∀ x y : M, (x, y) ∈ U ↔ (y, x) ∈ U) ∧
      ∀ x y : M, (x, y) ∈ U → ∀ v ∈ GlobalEmbedding.Paper.normalSpace
        (I := 𝓘(ℝ, E n)) f x, f y = f x + v ↔ y = x ∧ v = 0 := by
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, E N)
  let ν (x : M) := GlobalEmbedding.Paper.normalSpace (I := I) f x
  let Q (x : M) : E N →L[ℝ] E N := ContinuousLinearMap.id ℝ (E N) - (ν x).starProjection
  have hQ : ContMDiff I 𝓘(ℝ, E N →L[ℝ] E N) ∞ Q :=
    contMDiff_const.sub (GlobalEmbedding.Paper.smooth_immersion_normal_projection f hf hinj)
  let G (xy : M × M) := Q xy.1 (f xy.2)
  have hG : ContMDiff (I.prod I) J ∞ G :=
    (hQ.comp contMDiff_fst).clm_apply (hf.comp contMDiff_snd)
  have hslice (x : M) : Function.Injective (mvfderiv I (fun y : M ↦ G (x, y)) x) := by
    change Function.Injective (mfderiv I J ((Q x) ∘ f) x)
    rw [mfderiv_comp x (Q x).differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
      (Q x).mfderiv_eq]
    let df : TangentSpace I x →L[ℝ] E N := mfderiv I J f x
    have hfix (v : TangentSpace I x) : Q x (df v) = df v := by
      change df v - (ν x).starProjection (df v) = df v
      have hz : (ν x).starProjection (df v) = 0 := by
        apply (ν x).starProjection_apply_eq_zero_iff.mpr
        change df v ∈ (df.toLinearMap.range)ᗮᗮ
        exact df.toLinearMap.range.le_orthogonal_orthogonal ⟨v, rfl⟩
      rw [hz, sub_zero]
    intro u v huv
    apply hinj x
    exact (hfix u).symm.trans (huv.trans (hfix v))
  obtain ⟨U, hU, hdiag, hsymm, hiso⟩ :=
    NewBatch10.exists_open_diagonal_fiber_isolation G hG hslice
  refine ⟨U, hU, hdiag, hsymm, fun x y hxy v hv ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have hQv : Q x v = 0 := by
      change v - (ν x).starProjection v = 0
      rw [Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
    have hyx := hiso x y hxy (by
      change Q x (f y) = Q x (f x)
      rw [heq, map_add, hQv, add_zero])
    subst y
    exact ⟨rfl, (add_left_cancel ((add_zero (f x)).trans heq)).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact (add_zero _).symm

/-- The difference between the original sheet and a normal push-off is a
submersion at a diagonal intersection where the normal section is transverse.
Varying the second point spans the tangent space. Varying both points along
the diagonal gives the negative section derivative and spans the normal space. -/
theorem normal_pushoff_mvfderiv_surjective_on_diagonal {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f s : M → E N) (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ f)
    (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ s) (x : M)
    (htrans : (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
      GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x) :
    Function.Surjective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
      (fun xy : M × M ↦ f xy.2 - (f xy.1 + s xy.1)) (x, x)) := by
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, E N)
  let G (xy : M × M) := f xy.2 - (f xy.1 + s xy.1)
  have hG : ContMDiff (I.prod I) J ∞ G :=
    (hf.comp contMDiff_snd).sub ((hf.add hs).comp contMDiff_fst)
  let D := mvfderiv (I.prod I) G (x, x)
  let df := mvfderiv I f x
  let ds := mvfderiv I s x
  let j (y : M) := (x, y)
  let δ (y : M) := (y, y)
  have hj : ContMDiff I (I.prod I) ∞ j := contMDiff_const.prodMk contMDiff_id
  have hδ : ContMDiff I (I.prod I) ∞ δ := contMDiff_id.prodMk contMDiff_id
  have htan : D.comp (mfderiv I (I.prod I) j x) = df := by
    change (mvfderiv (I.prod I) G (j x)).comp (mfderiv I (I.prod I) j x) = df
    rw [← mvfderiv_comp x (hG.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
    change mvfderiv I (f - (fun _ ↦ f x + s x)) x = df
    rw [mvfderiv_sub (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const, mvfderiv_const]
    exact sub_zero df
  have hnorm : D.comp (mfderiv I (I.prod I) δ x) = -ds := by
    change (mvfderiv (I.prod I) G (δ x)).comp (mfderiv I (I.prod I) δ x) = -ds
    rw [← mvfderiv_comp x (hG.mdifferentiableAt (by simp)) (hδ.mdifferentiableAt (by simp))]
    have he : G ∘ δ = -s := by
      funext y
      change f y - (f y + s y) = -s y
      rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [he, mvfderiv_neg]
  intro v
  obtain ⟨a, ⟨u, hu⟩, b, hb, hab⟩ := df.toLinearMap.range.exists_add_mem_mem_orthogonal v
  change b ∈ GlobalEmbedding.Paper.normalSpace (I := I) f x at hb
  rw [← htrans] at hb
  obtain ⟨w, hw⟩ := hb
  refine ⟨mfderiv I (I.prod I) j x u - mfderiv I (I.prod I) δ x w, ?_⟩
  change D (_ - _) = v
  calc
    _ = df u - (-ds w) := by
      rw [map_sub]
      exact congrArg₂ (· - ·) (DFunLike.congr_fun htan u) (DFunLike.congr_fun hnorm w)
    _ = a + b := by rw [sub_neg_eq_add, show df u = a from hu, show ds w = b from hw]
    _ = v := hab.symm

open Filter Set Topology in
set_option backward.isDefEq.respectTransparency false in
private theorem isOpen_injective_slice_derivative {V H X F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ V H} [IsManifold I ∞ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : ℝ × X → F)
    (hG : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, F) ∞ G) :
    IsOpen {q : ℝ × X | Function.Injective (mfderiv I 𝓘(ℝ, F) (fun y ↦ G (q.1, y)) q.2)} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  let J := 𝓘(ℝ, F)
  let g (q : ℝ × X) (y : X) := G (q.1, y)
  let B (q : ℝ × X) := mfderiv I J (g q) q.2
  let C := inTangentCoordinates I J Prod.snd G B a
  have hung : ContMDiff (((𝓘(ℝ, ℝ)).prod I).prod I) J ∞ (Function.uncurry g) :=
    hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have hC : ContinuousAt C a :=
    ((hung (a, a.2)).mfderiv g Prod.snd (m := 0) contMDiffAt_snd (by simp)).continuousAt
  let e := trivializationAt V (TangentSpace I) a.2
  let e' := trivializationAt F (TangentSpace J) (G a)
  have hx : a.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hy : G a ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hc (q : ℝ × X) (hq : q.2 ∈ e.baseSet) (hq' : G q ∈ e'.baseSet) :
      Function.Injective (C q) ↔ Function.Injective (B q) := by
    unfold C inTangentCoordinates
    rw [ContinuousLinearMap.inCoordinates_eq hq hq']
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      EquivLike.comp_injective, EquivLike.injective_comp] <;> rfl
  have hin : Function.Injective (C a) := (hc a hx hy).mpr ha
  filter_upwards [hC.preimage_mem_nhds ((ContinuousLinearMap.isOpen_injective
    (𝕜 := ℝ) (E := V) (F := F)).mem_nhds hin),
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx),
    hG.continuous.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds hy)] with q hi hq hq'
  exact (hc q hq hq').mp hi

open Set Topology in
/-- For every sufficiently small positive displacement, every intersection of
a compact self-transverse immersion with its normally displaced copy is
transverse. The regularity at normal zeros handles the diagonal. Off the
diagonal, openness in the first derivative and compactness give a common scale. -/
theorem exists_transverse_pushoff_scale {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f : M → E (2 * n)) (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) f x))
    (s : M → E (2 * n)) (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n)) ∞ s)
    (hnormal : ∀ x, s x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hzero : ∀ x, s x = 0 → (mvfderiv 𝓘(ℝ, E n) s x).toLinearMap.range =
      GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (hself : ∀ x y : M, x ≠ y → f y = f x →
      Function.Surjective (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
        (fun z : M × M ↦ f z.2 - f z.1) (x, y))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → ∀ z : M × M,
      f z.2 - (f z.1 + t • s z.1) = 0 → Function.Surjective
        (mvfderiv ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n))
          (fun q : M × M ↦ f q.2 - (f q.1 + t • s q.1)) z) := by
  let I := 𝓘(ℝ, E n)
  let J := I.prod I
  let F := E (2 * n)
  let G (q : ℝ × (M × M)) : F := f q.2.2 - (f q.2.1 + q.1 • s q.2.1)
  have hG : ContMDiff ((𝓘(ℝ, ℝ)).prod J) 𝓘(ℝ, F) ∞ G :=
    (hf.comp (contMDiff_snd.comp contMDiff_snd)).sub
      ((hf.comp (contMDiff_fst.comp contMDiff_snd)).add
        (contMDiff_fst.smul (hs.comp (contMDiff_fst.comp contMDiff_snd))))
  let D (t : ℝ) (z : M × M) := mvfderiv J (fun y ↦ G (t, y)) z
  have hd (z : M × M) : Module.finrank ℝ (TangentSpace J z) = Module.finrank ℝ F := by
    apply (tangentSpaceCastModel J z).toLinearEquiv.finrank_eq.trans
    change Module.finrank ℝ (E n × E n) = Module.finrank ℝ (E (2 * n))
    simp [Module.finrank_prod, two_mul]
  have hiff (t : ℝ) (z : M × M) : Function.Injective (D t z) ↔ Function.Surjective (D t z) :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D t z).toLinearMap) (hd z)
  let O : Set (ℝ × (M × M)) := {q | G q ≠ 0} ∪ {q | Function.Injective (D q.1 q.2)}
  have hO : IsOpen O := (isOpen_ne_fun hG.continuous continuous_const).union
    (isOpen_injective_slice_derivative G hG)
  obtain ⟨U, hU, hdiag, _, hnormalU⟩ := exists_open_diagonal_normal_intersection f hf hinj
  have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  have hinit : ({0} : Set ℝ) ×ˢ Uᶜ ⊆ O := by
    rintro ⟨t, x, y⟩ ⟨ht, hxy⟩
    obtain rfl : t = 0 := ht
    by_cases he : f y = f x
    · right
      apply (hiff 0 (x, y)).mpr
      have hne : x ≠ y := by
        rintro rfl
        exact hxy (hdiag rfl)
      simpa [D, G] using hself x y hne he
    · left
      simpa [G] using sub_ne_zero.mpr he
  obtain ⟨V, W, hV, _, h0V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hO hinit
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton 0))
  refine ⟨ε, hε, ?_⟩
  intro t ht hte z hz
  obtain ⟨x, y⟩ := z
  by_cases hxy : (x, y) ∈ U
  · have hmem := (GlobalEmbedding.Paper.normalSpace (I := I) f x).smul_mem t (hnormal x)
    obtain ⟨hyx, hsz⟩ := (hnormalU x y hxy (t • s x) hmem).mp (sub_eq_zero.mp hz)
    subst y
    have hs0 : s x = 0 := (smul_eq_zero.mp hsz).resolve_left ht.ne'
    have hscaled : (mvfderiv I (t • s) x).toLinearMap.range =
        GlobalEmbedding.Paper.normalSpace (I := I) f x := by
      rw [mvfderiv_scale_at (hs.mdifferentiableAt (by simp)), ← hzero x hs0]
      ext w
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨t • v, map_smul _ t v⟩
      · rintro ⟨v, rfl⟩
        refine ⟨t⁻¹ • v, ?_⟩
        change t • (mvfderiv I s x (t⁻¹ • v)) = _
        rw [map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul] <;> rfl
    exact normal_pushoff_mvfderiv_surjective_on_diagonal f (t • s) hf
      ((show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ t) from contMDiff_const).smul hs) x hscaled
  · have htV : t ∈ V := hball (by simpa [Real.dist_eq, abs_of_pos ht] using hte)
    have he := hVW (show (t, (x, y)) ∈ V ×ˢ W from ⟨htV, hKW hxy⟩)
    exact (hiff t (x, y)).mp (he.resolve_left (fun hh ↦ hh hz))

end CriticalEmbedding.Reference
