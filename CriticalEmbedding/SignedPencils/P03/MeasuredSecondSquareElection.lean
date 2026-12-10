import CriticalEmbedding.SignedPencils.P03.ParallelSquareBranches
import CriticalEmbedding.SignedPencils.P03.MeasuredSecondSchurElection
import Mathlib.Basic.Countable.Small

/-! # The two square restrictions with the actual measured second reading

Apply the full ordered-frame variation at the same mark and pair of
directions. The projected incidence retains the second reading as well
as the ordered frame, so its dimension cancels when both readings are
matched at the original raw parameter. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory

section Charts

variable {K Z A X : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (M : A → MaterialCubicOperator Z X) (O : Set A) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)

def independentSquareZeroTuple (s : A) (F : K →ₗ[ℝ] Z) (u : Fin 2 → X) : Prop :=
  s ∈ O ∧ LinearIndependent ℝ (fun i => (materialSquareSlot (M s) (u i)).toLinearMap) ∧
    ∀ k i, M s (F k) (u i) (u i) = 0

include hO hM in
theorem moving_square_frame_charts :
    ∃ (I : Type) (_ : Countable I) (m : I → ℕ) (U : ∀ i, Set (RealChartSpace (m i)))
      (g : ∀ i, RealChartSpace (m i) → A × CubicKernelCoordinates (K →ₗ[ℝ] Z) × (Fin 2 → X)),
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (g i) (U i) ∧
        m i+2*finrank ℝ K ≤ finrank ℝ A+finrank ℝ (K →ₗ[ℝ] Z)+2*finrank ℝ X) ∧
      ∀ s F u, independentSquareZeroTuple M O s F u →
        ∃ i y, y ∈ U i ∧ g i y=(s,cubicKernelCoordinatesEquiv _ F,u) := by
  classical
  let V := K →L[ℝ] Z
  let S := (A × V) × (Fin 2 → X)
  let Ω : Set S := {w | w.1.1 ∈ O}
  let b := finBasis ℝ K
  let vals := fun (w : S) (a : Fin (finrank ℝ K)) (i : Fin 2) => M w.1.1 (w.1.2 (b a)) (w.2 i) (w.2 i)
  let B : Set S := {w | independentSquareZeroTuple M O w.1.1 w.1.2.toLinearMap w.2}
  let coord := (LinearMap.toContinuousLinearMap.symm.trans (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] Z))).toContinuousLinearEquiv
  let proj := fun w : S => (w.1.1,coord w.1.2,w.2)
  have hopen : IsOpen Ω := hO.preimage (continuous_fst.comp continuous_fst)
  have hs : ContDiffOn ℝ ∞ vals Ω := by
    apply contDiffOn_pi.mpr
    intro a
    apply contDiffOn_pi.mpr
    intro i
    have hz : ContDiff ℝ ∞ (fun w : S => w.1.2 (b a)) := (contDiff_snd.comp contDiff_fst).clm_apply contDiff_const
    have hu : ContDiff ℝ ∞ (fun w : S => w.2 i) := (ContinuousLinearMap.proj i : (Fin 2 → X) →L[ℝ] X).contDiff.comp contDiff_snd
    have hm := hM.comp (contDiff_fst.comp contDiff_fst).contDiffOn (show MapsTo _ Ω O from fun _ h => h)
    exact ((hm.clm_apply hz.contDiffOn).clm_apply hu.contDiffOn).clm_apply hu.contDiffOn
  have hproj : ContDiff ℝ ∞ proj := (contDiff_fst.comp contDiff_fst).prodMk
    ((coord.contDiff.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
  have hb : B ⊆ Ω ∩ vals ⁻¹' {0} := fun _ h => ⟨h.1,funext fun a => funext (h.2.2 (b a))⟩
  let E := (LinearMap.toContinuousLinearMap.symm.trans (b.constr (M' := Fin 2 → ℝ) ℝ).symm).toContinuousLinearEquiv
  have hr (w : S) (hw : w ∈ B) : 2*finrank ℝ K ≤ finrank ℝ (fderiv ℝ vals w).range := by
    rcases w with ⟨⟨s,F⟩,u⟩
    let lam' := materialSquarePair (M s) u
    let L := E.toContinuousLinearMap.comp (ContinuousLinearMap.compL ℝ K Z (Fin 2 → ℝ) lam')
    have honto : Function.Surjective L := by
      obtain ⟨sec,hsec⟩ := lam'.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (materialSquarePair_onto (M s) u hw.2.1))
      intro a
      refine ⟨sec.comp (E.symm a),?_⟩
      apply E.symm.injective
      change E.symm (E (lam'.comp (sec.comp (E.symm a))))=E.symm a
      rw [E.symm_apply_apply]
      ext1 k
      exact DFunLike.congr_fun hsec ((E.symm a) k)
    let ins := (ContinuousLinearMap.inl ℝ (A × V) (Fin 2 → X)).comp (ContinuousLinearMap.inr ℝ A V)
    have hins : ((0 : V →L[ℝ] A).prod (ContinuousLinearMap.id ℝ V)).prod (0 : V →L[ℝ] (Fin 2 → X)) = ins :=
      ContinuousLinearMap.ext fun v => by simp [ins]
    have hi := ((hasFDerivAt_const (𝕜 := ℝ) s F).prodMk (hasFDerivAt_id (𝕜 := ℝ) F)).prodMk (hasFDerivAt_const (𝕜 := ℝ) u F)
    rw [hins] at hi
    have hv := ((hs.contDiffAt (hopen.mem_nhds hw.1)).differentiableAt (by simp)).hasFDerivAt
    have hval : (vals ∘ fun x : V => ((s, id x), u)) = L := by
      funext G a i
      simp [vals, L, E, lam', materialSquarePair]
      rfl
    have hd : (fderiv ℝ vals ((s,F),u)).comp ins = L := by
      have h1 := hv.comp F hi
      rw [hval] at h1
      exact h1.unique L.hasFDerivAt
    have hsur : Function.Surjective (fderiv ℝ vals ((s,F),u)) := fun y => by
      obtain ⟨a,ha⟩ := honto y
      exact ⟨ins a,(DFunLike.congr_fun hd a).trans ha⟩
    rw [LinearMap.range_eq_top.mpr hsur,finrank_top]
    simp [Module.finrank_pi_fintype,mul_comm]
  obtain ⟨I,m,U,g,hI,hg,hcov⟩ := projected_zero_set_rank_countable_charts Ω hopen vals hs B hb
    (2*finrank ℝ K) hr proj hproj.contDiffOn
  have hf : finrank ℝ V=finrank ℝ (K →ₗ[ℝ] Z) :=
    (LinearMap.toContinuousLinearMap : (K →ₗ[ℝ] Z) ≃ₗ[ℝ] V).finrank_eq.symm
  have hdim : finrank ℝ S=finrank ℝ A+finrank ℝ (K →ₗ[ℝ] Z)+2*finrank ℝ X := by
    simp [S,Module.finrank_prod,Module.finrank_pi_fintype,hf]
  letI : Countable I := hI.to_subtype
  let c : I ≃ Shrink.{0} I := equivShrink.{0} I
  letI : Countable (Shrink.{0} I) := c.symm.injective.countable
  refine ⟨Shrink.{0} I,inferInstance,fun i => m (c.symm i),fun i => U (c.symm i),fun i => g (c.symm i),
    fun i => ⟨(hg (c.symm i)).1,(hg (c.symm i)).2.1,hdim ▸ (hg (c.symm i)).2.2⟩,?_⟩
  intro s F u hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov ⟨((s,F.toContinuousLinearMap),u),hw,rfl⟩)
  refine ⟨c i,?_⟩
  have hmem : ∀ j, j = i → ∃ y ∈ U j, g j y = (s, (cubicKernelCoordinatesEquiv (K →ₗ[ℝ] Z)) F, u) := by
    rintro _ rfl
    exact hi
  exact hmem (c.symm (c i)) (c.symm_apply_apply i)

end Charts

section Raw

variable {K H Z V S X : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {p d t : ℕ} (j : (K × H) ≃L[ℝ] Z)
  (M : S × V → MaterialCubicOperator Z X) (O : Set (S × V)) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (F : RealChartSpace p × S → (K →L[ℝ] H) × V) (hF : ContDiffOn ℝ ∞ F D)
  (hr : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => F (q,x.2)) x.1))

include hO hM hD hF hr in
theorem ae_secondReading_square_zero_tuples (hcost : finrank ℝ S+2*finrank ℝ X < 2*finrank ℝ K+2*d) :
    ∀ᵐ q : RealChartSpace p, ∀ (U : Set (Fin 2 → RealChartSpace d))
      (φ : (Fin 2 → RealChartSpace d) → Fin 2 → X) (z : Fin 2 → RealChartSpace d),
      IsOpen U → z ∈ U → ContDiffAt ℝ ∞ φ z → Function.Injective (fderiv ℝ φ z) →
      ∃ w ∈ U, ∀ s, (q,s) ∈ D → ¬ independentSquareZeroTuple M O (s,(F (q,s)).2)
        (originalGraphFrame j (F (q,s)).1) (φ w) := by
  classical
  obtain ⟨I,hI,m,U,g,hg,hcover⟩ := moving_square_frame_charts (K := K) M O hO hM
  letI : Countable I := hI
  let a := fun i y => (g i y).1.1
  let read := fun i y => ((g i y).2.1,(g i y).1.2)
  let dir := fun i y => (g i y).2.2
  have hc (i : I) : m i < finrank ℝ (K →ₗ[ℝ] Z)+finrank ℝ V+2*d := by
    have h := (hg i).2.2
    rw [Module.finrank_prod] at h
    omega
  apply ae_graph_frame_second_matching j D hD F hF hr (independentSquareZeroTuple M O)
    (fun s f u e h => ⟨h.1,h.2.1,fun k i => h.2.2 (e k) i⟩) m U a read dir hc
    (fun i => (hg i).1) (fun i => (hg i).2.1.fst.fst)
    (fun i => (hg i).2.1.snd.fst.prodMk (hg i).2.1.fst.snd) (fun i => (hg i).2.1.snd.snd)
  intro s f u h
  obtain ⟨i,y,hy,he⟩ := hcover s f u h
  exact ⟨i,y,hy,congrArg (fun w => w.1.1) he,congrArg (fun w => (w.2.1,w.1.2)) he,congrArg (fun w => w.2.2) he⟩

private local instance msseSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

include hO hM hD hF hr in
theorem ae_secondReading_square_branch_bound (hcost : finrank ℝ S+2*finrank ℝ X < 2*finrank ℝ K+2*t) :
    ∀ᵐ q : RealChartSpace p, ∀ s, (q,s) ∈ D → (s,(F (q,s)).2) ∈ O →
      let T := M (s,(F (q,s)).2)
      let W := materialCubicHeld T
      finrank ℝ W=2*finrank ℝ X-1 →
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      ∀ J : ℕ, 1+J<t → (∀ x : X, x ≠ 0 → finrank ℝ (W.subtype.flip x).ker ≤ finrank ℝ X-1+J) →
      SquareZeroBranchBound T (originalGraphFrame j (F (q,s)).1) t := by
  have heach (a : {k : ℕ // t ≤ k}) := ae_secondReading_square_zero_tuples (d := a.val)
    j M O hO hM D hD F hF hr (by have h := a.property; omega)
  filter_upwards [ae_all_iff.mpr heach] with q hq
  intro s hD' hO' T W hW hsym J hJ hsingle d U φ hU hne hφ hi hn hzero
  by_contra! hd
  obtain ⟨V,z,hV,hz,hsm,hder,hgood⟩ := exists_open_independent_squares _ hW hsym J hsingle
    U hU hne φ hφ hi hn (hJ.trans_le hd)
  obtain ⟨w,hw,hmiss⟩ := hq ⟨d,hd⟩ V (fun w i => φ (w i)) z hV hz hsm hder
  exact hmiss s hD' ⟨hO',(hgood w hw).2,fun k i => hzero (w i) ((hgood w hw).1 i) k⟩

end Raw

end CriticalEmbedding.SignedPencils.P03
