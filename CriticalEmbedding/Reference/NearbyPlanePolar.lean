import CriticalEmbedding.Reference.GraphSeed
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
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

open Filter Function Set Topology in
/-- Inside any neighborhood of a nonzero normal section value, flatten the
section to that fixed vector in the local coordinates given by orthogonal
projection from the central normal fiber. The change has compact support in
the prescribed neighborhood and preserves the germ at every original zero. -/
theorem exists_flattened_normal_section {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (f : M → E N) (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) f x))
    (s : M → E N) (hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ s)
    (hsν : ∀ x, s x ∈ GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f x)
    (p : M) (hp : s p ≠ 0) (U : Set M) (hU : U ∈ 𝓝 p) :
    let ν := GlobalEmbedding.Paper.normalSpace (I := 𝓘(ℝ, E n)) f
    ∃ (g : M → E N) (K : Set M), ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ g ∧
      (∀ x, g x ∈ ν x) ∧ IsCompact K ∧ K ⊆ U ∧ Set.EqOn g s Kᶜ ∧
      (∀ x, g x = 0 ↔ s x = 0) ∧ (∀ x, s x = 0 → g =ᶠ[𝓝 x] s) ∧
      ∀ᶠ x in 𝓝 p, Function.Bijective (planeProjection (ν p) (ν x)) ∧
        g x = (ν x).starProjection (s p) := by
  intro ν
  let I := 𝓘(ℝ, E n)
  let P (x : M) := (ν x).starProjection
  let a := s p
  let q (x : M) := P x a
  have hP : ContMDiff I 𝓘(ℝ, E N →L[ℝ] E N) ∞ P :=
    GlobalEmbedding.Paper.smooth_immersion_normal_projection f hf hi
  have hq : ContMDiff I 𝓘(ℝ, E N) ∞ q := hP.clm_apply contMDiff_const
  have hqν (x : M) : q x ∈ ν x := ((ν x).orthogonalProjectionOnto a).property
  have hap : q p = a := (ν p).starProjection_eq_self_iff.mpr (hsν p)
  have hpos : 0 < inner ℝ a a := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hp)
  have hsc : Continuous (fun x ↦ inner ℝ a (s x)) := continuous_const.inner hs.continuous
  have hqc : Continuous (fun x ↦ inner ℝ a (q x)) := continuous_const.inner hq.continuous
  have hsg : ∀ᶠ x in 𝓝 p, 0 < inner ℝ a (s x) := (isOpen_lt continuous_const hsc).mem_nhds hpos
  have hqg : ∀ᶠ x in 𝓝 p, 0 < inner ℝ a (q x) :=
    (isOpen_lt continuous_const hqc).mem_nhds (by change 0 < inner ℝ a (q p); rwa [hap])
  have hpg : ∀ᶠ x in 𝓝 p, ‖P x - P p‖ < 1 :=
    (hP.continuous.sub (show Continuous (fun _ : M ↦ P p) from continuous_const)).norm.continuousAt.eventually_lt_const (by
      change ‖P p - P p‖ < 1
      simp)
  let B := U ∩ {x | 0 < inner ℝ a (s x)} ∩ {x | 0 < inner ℝ a (q x)}
  have hB : B ∈ 𝓝 p := Filter.inter_mem (Filter.inter_mem hU hsg) hqg
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp hB
  let K := tsupport (χ : M → ℝ)
  let g (x : M) := (1 - χ x) • s x + χ x • q x
  have hg : ContMDiff I 𝓘(ℝ, E N) ∞ g :=
    (((show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ (1 : ℝ)) from contMDiff_const).sub
      χ.contMDiff).smul hs).add (χ.contMDiff.smul hq)
  have hoff : Set.EqOn g s Kᶜ := by
    intro x hx
    have h0 : χ x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ support (χ : M → ℝ) from hn))
    simp [g, h0]
  have hgs (x : M) (hx : x ∈ K) : 0 < inner ℝ a (g x) := by
    have hxB := hχ hx
    change 0 < inner ℝ a ((1 - χ x) • s x + χ x • q x)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    by_cases hz : χ x = 0
    · simpa [hz] using hxB.1.2
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr χ.le_one) hxB.1.2.le)
        (mul_pos (lt_of_le_of_ne χ.nonneg (Ne.symm hz)) hxB.2)
  have hskip (x : M) (hz : s x = 0) : x ∉ K := by
    intro hx
    have h : 0 < inner ℝ a (s x) := (hχ hx).1.2
    simpa only [hz, inner_zero_right, lt_self_iff_false] using h
  refine ⟨g, K, hg, fun x ↦ (ν x).add_mem ((ν x).smul_mem _ (hsν x))
    ((ν x).smul_mem _ (hqν x)), χ.hasCompactSupport, fun x hx ↦ (hχ hx).1.1, hoff, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (hskip x h hx)⟩
      have hpos' := hgs x hx
      simpa only [h, inner_zero_right, lt_self_iff_false] using hpos'
    · rw [hoff hx]
  · intro x hx
    have hKclosed : IsClosed K := isClosed_closure
    filter_upwards [hKclosed.isOpen_compl.mem_nhds (hskip x hx)] with y hy
    exact hoff hy
  · filter_upwards [χ.eventuallyEq_one, hpg] with x hx hnorm
    have hreverse : ‖P p - P x‖ < 1 := by rw [norm_sub_rev]; exact hnorm
    refine ⟨nearby_planeProjection_bijective _ _ hreverse, ?_⟩
    change χ x = 1 at hx
    simp [g, hx, q, P, a]

open Filter Function Set Topology Manifold in
open scoped ContDiff in
/-- Implant a radius-three disk correction into any prescribed neighborhood.
On the entire material chart it is exactly the scaled coordinate formula;
outside a compact subset it vanishes. All points of the model disk have
actual inverse images in that subset. -/
theorem exists_smooth_disk_insertion_chart {n : ℕ} {M Y : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : M) (O : Set M) (hO : O ∈ 𝓝 p)
    (B : E n → Y) (hB : ContDiff ℝ ∞ B) (hzero : ∀ u, 3 ≤ ‖u‖ → B u = 0) :
    let φ := extChartAt 𝓘(ℝ,E n) p
    ∃ (r : ℝ) (K : Set M) (g : M → Y), 0 < r ∧ IsCompact K ∧ K ⊆ O ∧ K ⊆ φ.source ∧
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ g ∧ Set.EqOn g 0 Kᶜ ∧
      (∀ x ∈ φ.source, g x = B (r⁻¹ • (φ x - φ p))) ∧
      ∀ u : E n, ‖u‖ ≤ 3 →
        φ.symm (φ p + r • u) ∈ K ∧ φ (φ.symm (φ p + r • u)) = φ p + r • u := by
  classical
  intro φ
  let I := 𝓘(ℝ,E n)
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp hO
  let r : ℝ := χ.rIn / 4
  have hr : 0 < r := div_pos χ.rIn_pos (by norm_num)
  have hrad : r * 3 ≤ χ.rIn := by dsimp [r]; linarith [χ.rIn_pos]
  let d (x : M) := r⁻¹ • (φ x - φ p)
  let g (x : M) := χ x • B (d x)
  let K := tsupport (χ : M → ℝ)
  have hd : ContMDiffOn I 𝓘(ℝ,E n) ∞ d (chartAt (E n) p).source := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    exact (show ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : M ↦ r⁻¹) x from contMDiffAt_const).smul
      ((contMDiffAt_extChartAt' (I := I) hx).sub contMDiffAt_const)
  have hg : ContMDiff I 𝓘(ℝ,Y) ∞ g := χ.contMDiff_smul (hB.contMDiff.comp_contMDiffOn hd)
  refine ⟨r,K,g,hr,χ.hasCompactSupport,hχ,χ.tsupport_subset_extChartAt_source,hg,?_,?_,?_⟩
  · intro x hx
    have h0 : χ x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ support (χ : M → ℝ) from hn))
    change χ x • B (d x) = 0
    rw [h0,zero_smul]
  · intro x hx
    change χ x • B (d x) = B (d x)
    by_cases h : ‖d x‖ ≤ 3
    · have he : r • d x = φ x - φ p := by
        change r • (r⁻¹ • (φ x - φ p)) = _
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      have hdist : dist (φ x) (φ p) ≤ χ.rIn := by
        rw [dist_eq_norm,← he,norm_smul,Real.norm_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left h hr.le).trans hrad
      have hs : x ∈ (chartAt (E n) p).source := by
        simpa only [φ, extChartAt_source] using hx
      rw [χ.one_of_dist_le hs hdist,one_smul]
    · rw [hzero _ (le_of_not_ge h),smul_zero]
  · intro u hu
    let y := φ p + r • u
    have hd' : dist y (φ p) ≤ χ.rIn := by
      change dist (φ p + r • u) (φ p) ≤ χ.rIn
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left hu hr.le).trans hrad
    have ht : y ∈ φ.target := χ.closedBall_subset
      ⟨hd'.trans χ.rIn_lt_rOut.le,show y ∈ Set.range I from ⟨y,rfl⟩⟩
    have hy := φ.right_inv ht
    refine ⟨subset_closure (show φ.symm y ∈ support (χ : M → ℝ) from ?_),hy⟩
    have hχ' : χ (φ.symm y) = 1 :=
      χ.one_of_dist_le (by simpa only [φ, extChartAt_source] using φ.map_target ht)
        (by change dist (φ (φ.symm y)) (φ p) ≤ χ.rIn; rw [hy]; exact hd')
    change χ (φ.symm y) ≠ 0
    rw [hχ']
    exact one_ne_zero

open Filter Function Set Topology Manifold in
open scoped ContDiff in
/-- Inside an arbitrarily small neighborhood of one actual zero, reverse both
the unit normal and the first derivative of its perpendicular section. The
section norm is preserved pointwise, including at all old zeros. The two
modified columns stay in their original ambient plane at every base point. -/
theorem exists_normal_single_zero_flip {n : ℕ} {M Y : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (P : M → Submodule ℝ Y) (N S : M → Y)
    (hN : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ N) (hS : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ S)
    (hNP : ∀ y, N y ∈ P y) (hSP : ∀ y, S y ∈ P y)
    (hunit : ∀ y, ‖N y‖ = 1) (hperp : ∀ y, inner ℝ (N y) (S y) = 0)
    (hfin : {y : M | S y = 0}.Finite) (p : M) (hp : S p = 0)
    (O : Set M) (hO : O ∈ 𝓝 p) :
    ∃ (N' S' : M → Y) (K : Set M), IsCompact K ∧ K ⊆ O ∧
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ N' ∧ ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ S' ∧
      (∀ y, N' y ∈ P y ∧ S' y ∈ P y ∧ ‖N' y‖ = 1 ∧
        inner ℝ (N' y) (S' y) = 0 ∧ ‖S' y‖ = ‖S y‖) ∧
      (∀ y ∉ K, N' y = N y ∧ S' y = S y) ∧
      (∀ y, S y = 0 → y ≠ p → N' =ᶠ[𝓝 y] N ∧ S' =ᶠ[𝓝 y] S) ∧
      N' p = -N p ∧ mvfderiv 𝓘(ℝ,E n) S' p = -mvfderiv 𝓘(ℝ,E n) S p := by
  classical
  let I := 𝓘(ℝ,E n)
  let Z := {y : M | S y = 0} \ {p}
  have hZ : Z.Finite := hfin.subset diff_subset
  have hnot : p ∉ Z := fun h ↦ h.2 rfl
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp
    (Filter.inter_mem hO (hZ.isClosed.isOpen_compl.mem_nhds hnot))
  let K := tsupport (χ : M → ℝ)
  let a (x : M) := ‖S x‖^2
  let d (x : M) := a x + (χ x)^2
  let c (x : M) := 1 - 2 * (χ x)^2 / d x
  let b (x : M) := 2 * χ x / d x
  let N' (x : M) := b x • S x + c x • N x
  let S' (x : M) := c x • S x - (b x * a x) • N x
  have ha : ContMDiff I 𝓘(ℝ,ℝ) ∞ a := (contDiff_norm_sq (𝕜 := ℝ)).comp_contMDiff hS
  have hd : ContMDiff I 𝓘(ℝ,ℝ) ∞ d := ha.add (χ.contMDiff.pow 2)
  have hKclosed : IsClosed K := isClosed_closure
  have hχ0 (x : M) (hx : x ∉ K) : χ x = 0 := by
    by_contra hn
    exact hx (subset_closure (show x ∈ support (χ : M → ℝ) from hn))
  have hcn (x : M) (hz : χ x = 0) : c x = 1 ∧ b x = 0 := by simp [c,b,hz]
  have hcb (x : M) : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ c x ∧ ContMDiffAt I 𝓘(ℝ,ℝ) ∞ b x := by
    by_cases hx : x ∈ K
    · have hdx : d x ≠ 0 := by
        by_cases hz : S x = 0
        · have hxp : x=p := by
            by_contra hne
            exact (hχ hx).2 ⟨hz,hne⟩
          subst x
          simp [d,a,hp,χ.eq_one]
        · have hpos : 0 < ‖S x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
          exact (add_pos_of_pos_of_nonneg hpos (sq_nonneg _)).ne'
      have hi : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y ↦ (d y)⁻¹) x :=
        ((contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := d x)).inv hdx).comp_contMDiffAt (hd x)
      have h2 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : M ↦ (2:ℝ)) x := contMDiffAt_const
      constructor
      · change ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y ↦ 1 - 2 * (χ y)^2 / d y) x
        simp only [div_eq_mul_inv]
        exact contMDiffAt_const.sub (((h2.mul (χ.contMDiffAt.pow 2))).mul hi)
      · change ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun y ↦ 2 * χ y / d y) x
        simp only [div_eq_mul_inv]
        exact (h2.mul χ.contMDiffAt).mul hi
    · have hh : ∀ᶠ y in 𝓝 x, c y = 1 ∧ b y = 0 := by
        filter_upwards [hKclosed.isOpen_compl.mem_nhds hx] with y hy
        exact hcn y (hχ0 y hy)
      have h1 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : M ↦ (1:ℝ)) x := contMDiffAt_const
      have h0 : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : M ↦ (0:ℝ)) x := contMDiffAt_const
      exact ⟨h1.congr_of_eventuallyEq (hh.mono (fun _ h ↦ h.1)),
        h0.congr_of_eventuallyEq (hh.mono (fun _ h ↦ h.2))⟩
  have hcs : ContMDiff I 𝓘(ℝ,ℝ) ∞ c := fun x ↦ (hcb x).1
  have hbs : ContMDiff I 𝓘(ℝ,ℝ) ∞ b := fun x ↦ (hcb x).2
  have hrot (x : M) : (c x)^2 + (b x)^2 * a x = 1 := by
    by_cases hx : χ x = 0
    · rw [(hcn x hx).1,(hcn x hx).2]; ring
    · have hdx : d x ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx)).ne'
      unfold c b
      field_simp [hdx]
      dsimp [d]
      ring
  have hnorm (x : M) :
      ‖N' x‖=1 ∧ inner ℝ (N' x) (S' x)=0 ∧ ‖S' x‖=‖S x‖ := by
    have hNN : inner ℝ (N x) (N x) = 1 := by rw [real_inner_self_eq_norm_sq,hunit]; norm_num
    have hSS : inner ℝ (S x) (S x) = a x := real_inner_self_eq_norm_sq _
    have hSN : inner ℝ (S x) (N x) = 0 := (real_inner_comm _ _).trans (hperp x)
    have hN2 : ‖N' x‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [N',inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        hNN,hSS,hperp,hSN,mul_zero,mul_one,add_zero,zero_add]
      nlinarith only [hrot x]
    have hS2 : ‖S' x‖^2 = ‖S x‖^2 := by
      rw [← real_inner_self_eq_norm_sq (S' x)]
      change inner ℝ (S' x) (S' x) = a x
      simp only [S',inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        hNN,hSS,hperp,hSN,mul_zero,mul_one,zero_sub,sub_zero,mul_neg,sub_neg_eq_add]
      nlinarith only [congrArg (fun r : ℝ ↦ a x * r) (hrot x)]
    refine ⟨by nlinarith only [hN2,norm_nonneg (N' x)],?_,
      by nlinarith only [hS2,norm_nonneg (S' x),norm_nonneg (S x)]⟩
    simp only [N',S',inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hNN,hSS,hperp,hSN,mul_zero,mul_one,zero_sub,sub_zero,mul_neg]
    ring
  have hoff (x : M) (hx : x ∉ K) : N' x=N x ∧ S' x=S x := by
    obtain ⟨hc,hb⟩ := hcn x (hχ0 x hx)
    simp [N',S',hc,hb]
  have hcp : c p = -1 := by norm_num [c,d,a,hp,χ.eq_one]
  have hap : a p = 0 := by simp [a,hp]
  have hda : mvfderiv I a p = 0 := by
    change mvfderiv I ((fun y : Y ↦ ‖y‖^2) ∘ S) p = 0
    have hy : ContMDiff 𝓘(ℝ,Y) 𝓘(ℝ,ℝ) ∞ (fun y : Y ↦ ‖y‖^2) :=
      (contDiff_norm_sq (𝕜 := ℝ)).contMDiff
    have hzero : mvfderiv 𝓘(ℝ,Y) (fun y : Y ↦ ‖y‖^2) (S p) = 0 := by
      rw [hp,mvfderiv_eq_fderiv,fderiv_norm_sq_apply]
      simp
    rw [mvfderiv_comp p (hy.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)),hzero]
    simp
  have hba : mvfderiv I (b*a) p = 0 := by
    rw [mvfderiv_mul (hbs.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)),hap,hda]
    simp
  refine ⟨N',S',K,χ.hasCompactSupport,fun x hx ↦ (hχ hx).1,
    (hbs.smul hS).add (hcs.smul hN), (hcs.smul hS).sub ((hbs.mul ha).smul hN),?_,hoff,?_,?_,?_⟩
  · intro y
    exact ⟨(P y).add_mem ((P y).smul_mem _ (hSP y)) ((P y).smul_mem _ (hNP y)),
      (P y).sub_mem ((P y).smul_mem _ (hSP y)) ((P y).smul_mem _ (hNP y)),hnorm y⟩
  · intro y hy hne
    have hnotK : y ∉ K := fun h ↦ (hχ h).2 ⟨hy,hne⟩
    have hg : ∀ᶠ z in 𝓝 y, N' z = N z ∧ S' z = S z := by
      filter_upwards [hKclosed.isOpen_compl.mem_nhds hnotK] with z hz
      exact hoff z hz
    exact ⟨hg.mono (fun _ h ↦ h.1),hg.mono (fun _ h ↦ h.2)⟩
  · simp [N',hp,hcp]
  · change mvfderiv I (c • S - (b*a) • N) p = _
    rw [mvfderiv_sub ((hcs.smul hS).mdifferentiableAt (by simp))
        (((hbs.mul ha).smul hN).mdifferentiableAt (by simp)),
      mvfderiv_smul (hcs.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)),
      mvfderiv_smul ((hbs.mul ha).mdifferentiableAt (by simp)) (hN.mdifferentiableAt (by simp)),
      hp,hcp,hba]
    simp [hap] <;> rfl

open Filter Function Set Topology Manifold in
open scoped ContDiff in
/-- Simultaneously prescribe which of a finite set of normal zeros should
have both distinguished columns reversed. All other zero jets agree with
the original ones. Every local change is confined to the given open set. -/
theorem exists_normal_finite_zero_flips {n : ℕ} {M Y : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (P : M → Submodule ℝ Y) (N S : M → Y)
    (hN : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ N) (hS : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ S)
    (hNP : ∀ y, N y ∈ P y) (hSP : ∀ y, S y ∈ P y)
    (hunit : ∀ y, ‖N y‖ = 1) (hperp : ∀ y, inner ℝ (N y) (S y) = 0)
    (hfin : {y : M | S y = 0}.Finite) (O : Set M) (hO : IsOpen O)
    (D : Finset M) (hD : ∀ x ∈ D, S x = 0 ∧ x ∈ O) :
    ∃ (N' S' : M → Y) (K : Set M), IsCompact K ∧ K ⊆ O ∧
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ N' ∧ ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,Y) ∞ S' ∧
      (∀ y, N' y ∈ P y ∧ S' y ∈ P y ∧ ‖N' y‖=1 ∧
        inner ℝ (N' y) (S' y)=0 ∧ ‖S' y‖=‖S y‖) ∧
      (∀ y ∉ K, N' y=N y ∧ S' y=S y) ∧
      (∀ y, S y=0 → y ∉ D → N' =ᶠ[𝓝 y] N ∧ S' =ᶠ[𝓝 y] S) ∧
      ∀ y ∈ D, N' y = -N y ∧ mvfderiv 𝓘(ℝ,E n) S' y = -mvfderiv 𝓘(ℝ,E n) S y := by
  classical
  let I := 𝓘(ℝ,E n)
  have hder {F G : M → Y} {y : M} (h : F =ᶠ[𝓝 y] G) :
      mvfderiv I F y = mvfderiv I G y := by
    ext v
    exact congrArg (fun A : TangentSpace I y →L[ℝ] TangentSpace 𝓘(ℝ,Y) (F y) ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (F y) (A v)) (h.mfderiv_eq (I := I) (I' := 𝓘(ℝ,Y)))
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨N,S,∅,isCompact_empty,empty_subset O,hN,hS,fun y ↦
      ⟨hNP y,hSP y,hunit y,hperp y,rfl⟩,fun _ _ ↦ ⟨rfl,rfl⟩,
      fun _ _ _ ↦ ⟨Filter.EventuallyEq.rfl,Filter.EventuallyEq.rfl⟩,by simp⟩
  | @insert p D hpD ih =>
    obtain ⟨F,G,K,hK,hKO,hF,hG,hFG,hoff,hgerm,hjets⟩ :=
      ih (fun y hy ↦ hD y (Finset.mem_insert_of_mem hy))
    have hz (y : M) : G y=0 ↔ S y=0 := by
      calc
        G y=0 ↔ ‖G y‖=0 := norm_eq_zero.symm
        _ ↔ ‖S y‖=0 := by rw [(hFG y).2.2.2.2]
        _ ↔ S y=0 := norm_eq_zero
    have hGfin : {y : M | G y=0}.Finite := by simpa only [hz] using hfin
    obtain ⟨hp0,hpO⟩ := hD p (Finset.mem_insert_self _ _)
    obtain ⟨J,H,L,hL,hLO,hJ,hH,hJH,hoff',hgerm',hpN,hpS⟩ :=
      exists_normal_single_zero_flip P F G hF hG (fun y ↦ (hFG y).1)
        (fun y ↦ (hFG y).2.1) (fun y ↦ (hFG y).2.2.1) (fun y ↦ (hFG y).2.2.2.1)
        hGfin p ((hz p).mpr hp0) O (hO.mem_nhds hpO)
    refine ⟨J,H,K∪L,hK.union hL,union_subset hKO hLO,hJ,hH,?_,?_,?_,?_⟩
    · intro y
      obtain ⟨hyJ,hyH,hn,ho,he⟩ := hJH y
      exact ⟨hyJ,hyH,hn,ho,he.trans (hFG y).2.2.2.2⟩
    · intro y hy
      have h₁ := hoff y (fun h ↦ hy (Or.inl h))
      have h₂ := hoff' y (fun h ↦ hy (Or.inr h))
      exact ⟨h₂.1.trans h₁.1,h₂.2.trans h₁.2⟩
    · intro y hy hd
      have hne : y ≠ p := fun h ↦ hd (Finset.mem_insert.mpr (Or.inl h))
      have hg := hgerm y hy (fun h ↦ hd (Finset.mem_insert_of_mem h))
      have hj := hgerm' y ((hz y).mpr hy) hne
      exact ⟨hj.1.trans hg.1,hj.2.trans hg.2⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with he | he
      · subst y
        have hg := hgerm p hp0 hpD
        exact ⟨hpN.trans (congrArg Neg.neg hg.1.self_of_nhds),
          hpS.trans (congrArg Neg.neg (hder hg.2))⟩
      · have hne : y ≠ p := fun heq ↦ hpD (heq ▸ he)
        have hg := hgerm' y ((hz y).mpr (hD y hy).1) hne
        exact ⟨hg.1.self_of_nhds.trans (hjets y he).1,(hder hg.2).trans (hjets y he).2⟩

end CriticalEmbedding.Reference
