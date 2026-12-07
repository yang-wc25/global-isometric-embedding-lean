import CriticalEmbedding.SignedPencils.P03.ProjectiveRegularCone
import GlobalEmbedding.Paper.RegularLevelLocalGraph
import Mathlib.Topology.Bases

/-! # Actual conic regular equations for immersed projective strata

Adjoin a complementary set of variables to each immersive parametrization.
The inverse function theorem gives a full system of local equations; its
zero set is exactly the local branch. Second countability on the parameter
domain retains every branch after projection to projective directions.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Filter Topology
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Local defining equations with the full complementary dimension of one
parametrized branch. Global injectivity of the parametrization is unnecessary. -/
theorem immersed_branch_local_coordinates {a : ℕ} (V : Set (Fin a → ℝ)) (hV : IsOpen V)
    (γ : (Fin a → ℝ) → X) (hγ : ContDiffOn ℝ ∞ γ V)
    {z : Fin a → ℝ} (hz : z ∈ V) (hi : Function.Injective (fderiv ℝ γ z)) :
    ∃ (c : ℕ) (V' : Set (Fin a → ℝ)) (O : Set X) (ρ : X → (Fin c → ℝ))
      (π : X → (Fin a → ℝ)),
      a+c = finrank ℝ X ∧ IsOpen V' ∧ z ∈ V' ∧ V' ⊆ V ∧ IsOpen O ∧ ContDiffOn ℝ ∞ ρ O ∧
      (∀ x ∈ O, Function.Surjective (fderiv ℝ ρ x)) ∧ γ '' V' = O ∩ ρ ⁻¹' {0} ∧
      ContDiffOn ℝ ∞ π O ∧ ∀ y ∈ V', π (γ y) = y := by
  classical
  let Y := Fin a → ℝ
  let D := fderiv ℝ γ z
  obtain ⟨N,hN⟩ := D.range.exists_isCompl
  let E := Y × N
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L := (((LinearEquiv.ofInjective D.toLinearMap hi).prodCongr (LinearEquiv.refl ℝ N)).trans
    (D.range.prodEquivOfIsCompl N hN)).toContinuousLinearEquiv
  let G := fun p : E => γ p.1 + (p.2:X)
  let S : Set E := Prod.fst ⁻¹' V
  have hS : IsOpen S := hV.preimage continuous_fst
  have hG : ContDiffOn ℝ ∞ G S :=
    (hγ.comp contDiff_fst.contDiffOn (fun _ hp => hp)).add
      (N.subtypeL.contDiff.comp contDiff_snd).contDiffOn
  let pt : E := (z,0)
  have hpt : pt ∈ S := hz
  have hGp := hG.contDiffAt (hS.mem_nhds hpt)
  have hd : HasFDerivAt G L.toContinuousLinearMap pt := by
    have h₁ := ((hγ.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : E → Y) (ContinuousLinearMap.fst ℝ Y N) pt := hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : E → N) (ContinuousLinearMap.snd ℝ Y N) pt := hasFDerivAt_snd
    have h := (h₁.comp pt hfst).add (N.subtypeL.hasFDerivAt.comp pt hsnd)
    exact h
  have hstrict : HasStrictFDerivAt G L.toContinuousLinearMap pt := by
    rw [← hd.fderiv]
    exact hGp.hasStrictFDerivAt (by simp)
  let e := hstrict.toOpenPartialHomeomorph G
  have hept : pt ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hinv : (fderiv ℝ G pt).IsInvertible := by rw [hd.fderiv]; exact ContinuousLinearMap.isInvertible_equiv
  have hnear : ∀ᶠ p in 𝓝 pt, (fderiv ℝ G p).IsInvertible :=
    (hGp.continuousAt_fderiv (by simp)).eventually hinv.eventually_nhds
  obtain ⟨T,hT,hTo,hTp⟩ := mem_nhds_iff.mp (inter_mem (hS.mem_nhds hpt) hnear)
  let e' := e.restrOpen T hTo
  let coord := (finBasis ℝ N).equivFun.toContinuousLinearEquiv
  let ρ := fun x : X => coord (e'.symm x).2
  let π := fun x : X => (e'.symm x).1
  let V' : Set Y := (fun y => (y,(0:N))) ⁻¹' e'.source
  have hsource : pt ∈ e'.source := ⟨hept,hTp⟩
  have hg (x : X) (hx : x ∈ e'.target) : ContDiffAt ℝ ∞ ρ x ∧
      Function.Surjective (fderiv ℝ ρ x) ∧ ContDiffAt ℝ ∞ π x := by
    have hback := e'.map_target hx
    have hp := hT hback.2
    have hloc := hG.contDiffAt (hS.mem_nhds hp.1)
    obtain ⟨I,hI⟩ := hp.2
    have hD : HasFDerivAt e' I.toContinuousLinearMap (e'.symm x) := by
      rw [hI]
      exact (hloc.differentiableAt (by simp)).hasFDerivAt
    have hDinv := e'.hasFDerivAt_symm hx hD
    have hsmooth := e'.contDiffAt_symm hx hD hloc
    have hsnd : HasFDerivAt (Prod.snd : E → N) (ContinuousLinearMap.snd ℝ Y N) (e'.symm x) := hasFDerivAt_snd
    have hρ : HasFDerivAt ρ
        (coord.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ Y N).comp I.symm.toContinuousLinearMap)) x :=
      coord.toContinuousLinearMap.hasFDerivAt.comp x (hsnd.comp x hDinv)
    refine ⟨coord.contDiff.contDiffAt.comp x (contDiffAt_snd.comp x hsmooth),?_,
      contDiffAt_fst.comp x hsmooth⟩
    rw [hρ.fderiv]
    intro w
    exact ⟨I (0,coord.symm w),by simp⟩
  have hdim := Submodule.finrank_add_eq_of_isCompl hN
  have hDdim : finrank ℝ D.range = a := by
    simpa using (LinearEquiv.ofInjective D.toLinearMap hi).symm.finrank_eq
  refine ⟨finrank ℝ N,V',e'.target,ρ,π,by omega,
    e'.open_source.preimage (continuous_id.prodMk continuous_const),hsource,
    fun y hy => (hT hy.2).1,e'.open_target,fun x hx => (hg x hx).1.contDiffWithinAt,
    fun x hx => (hg x hx).2.1,?_,fun x hx => (hg x hx).2.2.contDiffWithinAt,?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hgy : e' (y,(0:N)) = γ y := add_zero _
      have hmem := e'.map_source hy
      rw [hgy] at hmem
      have heq : e'.symm (γ y) = (y,(0:N)) := hgy ▸ e'.left_inv hy
      exact ⟨hmem,show ρ (γ y) = 0 by simp [ρ,heq]⟩
    · rintro ⟨hx,hzero⟩
      have hν : (e'.symm x).2 = 0 := coord.injective ((show ρ x = 0 from hzero).trans coord.map_zero.symm)
      have heq : ((e'.symm x).1,(0 : N)) = e'.symm x := Prod.ext rfl hν.symm
      refine ⟨(e'.symm x).1,show ((e'.symm x).1,(0:N)) ∈ e'.source from heq.symm ▸ e'.map_target hx,?_⟩
      calc
        _ = e' ((e'.symm x).1,(0:N)) := (add_zero _).symm
        _ = x := (congrArg e' heq).trans (e'.right_inv hx)
  · intro y hy
    change (e'.symm (γ y)).1 = y
    have hgy : e' (y,(0:N)) = γ y := add_zero _
    exact congrArg Prod.fst (hgy ▸ e'.left_inv hy)

/-- The existing equation interface is the normal part of the same
coordinate neighborhood. -/
theorem immersed_branch_local_equations {a : ℕ} (V : Set (Fin a → ℝ)) (hV : IsOpen V)
    (γ : (Fin a → ℝ) → X) (hγ : ContDiffOn ℝ ∞ γ V)
    {z : Fin a → ℝ} (hz : z ∈ V) (hi : Function.Injective (fderiv ℝ γ z)) :
    ∃ (c : ℕ) (V' : Set (Fin a → ℝ)) (O : Set X) (ρ : X → (Fin c → ℝ)),
      a+c = finrank ℝ X ∧ IsOpen V' ∧ z ∈ V' ∧ V' ⊆ V ∧ IsOpen O ∧ ContDiffOn ℝ ∞ ρ O ∧
      (∀ x ∈ O, Function.Surjective (fderiv ℝ ρ x)) ∧ γ '' V' = O ∩ ρ ⁻¹' {0} := by
  obtain ⟨c,V',O,ρ,π,hd,hV',hz',hsub,hO,hρ,honto,he,_,_⟩ :=
    immersed_branch_local_coordinates V hV γ hγ hz hi
  exact ⟨c,V',O,ρ,hd,hV',hz',hsub,hO,hρ,honto,he⟩



/-- All nonzero representatives of an immersed projective stratum admit
a countable system of ambient regular conic equations. Every branch
has the original projective dimension a, and its normal codimension is
the ambient dimension minus a minus one. -/
theorem immersedProjectiveStratum_countable_conic_equations {a : ℕ} (l : StrongDual ℝ X)
    (v : X) (hv : l v = 1) (V : Set (Fin a → ℝ)) (hV : IsOpen V)
    (γ : (Fin a → ℝ) → l.ker) (hγ : ContDiffOn ℝ ∞ γ V)
    (hi : ∀ z ∈ V, Function.Injective (fderiv ℝ γ z)) :
    ∃ (S : Set V) (c : S → ℕ) (O : S → Set X) (ρ : ∀ i, X → (Fin (c i) → ℝ)),
      S.Countable ∧
      (∀ i, a + c i + 1 = finrank ℝ X ∧ IsOpen (O i) ∧
        ContDiffOn ℝ ∞ (ρ i) (O i) ∧ (∀ x ∈ O i, Function.Surjective (fderiv ℝ (ρ i) x)) ∧
        (∀ t : ℝ, t ≠ 0 → ∀ x, t • x ∈ O i ↔ x ∈ O i) ∧
        ∀ t : ℝ, t ≠ 0 → ∀ x, ρ i (t • x) = ρ i x) ∧
      (∀ x : X, (∃ z ∈ V, ∃ t : ℝ, t ≠ 0 ∧ x = t • (v+(γ z : X))) ↔
        ∃ i, x ∈ O i ∧ ρ i x = 0) := by
  classical
  choose c V' U eqn hdim ho hcenter hsub hU heq hsur him using fun z : V =>
    immersed_branch_local_equations V hV γ hγ z.property (hi _ z.property)
  obtain ⟨S,hS,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable V' ho
  have hott : Function.Surjective l := fun t => ⟨t • v,by rw [map_smul,hv,smul_eq_mul,mul_one]⟩
  have hdimX := l.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hott,finrank_top,Module.finrank_self] at hdimX
  refine ⟨S,fun i => c i.val,fun i => projectiveRegularConeDomain l v hv (U i.val),
    fun i => projectiveRegularConeEquation l v hv (eqn i.val),hS,?_,?_⟩
  · intro i
    have hc := hdim i.val
    refine ⟨?_,projectiveRegularConeDomain_open l v hv _ (hU i.val),
      projectiveRegularConeEquation_smooth l v hv _ _ (heq i.val),?_,
      projectiveRegularConeDomain_ray l v hv _,projectiveRegularConeEquation_ray l v hv _⟩
    · change a + c i.val + 1 = finrank ℝ X
      omega
    · intro x hx
      exact (projectiveRegularConeEquation_submersive_iff l v hv _ (hU i.val) _ (heq i.val) hx).mpr
        (hsur i.val _ hx.2)
  · intro x
    constructor
    · rintro ⟨z,hz,t,ht,hx⟩
      have hmem : z ∈ ⋃ i ∈ S, V' i := by
        rw [hunion]
        exact mem_iUnion.mpr ⟨⟨z,hz⟩,hcenter ⟨z,hz⟩⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
      obtain ⟨hiS,hz'⟩ := mem_iUnion.mp hi
      have hgy : γ z ∈ U i ∩ eqn i ⁻¹' {0} := (him i) ▸ (mem_image_of_mem γ hz')
      refine ⟨⟨i,hiS⟩,(projectiveRegularCone_zero_iff l v hv (U i) (eqn i) x).mpr
        ⟨γ z,hgy.1,hgy.2,t,ht,hx⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨y,hy,hzero,t,ht,hx⟩ := (projectiveRegularCone_zero_iff l v hv (U i.val) (eqn i.val) x).mp hi
      have hymem : y ∈ γ '' V' i.val := (him i.val).symm ▸ (show y ∈ U i.val ∩ eqn i.val ⁻¹' {0} from ⟨hy,hzero⟩)
      obtain ⟨z,hz,rfl⟩ := hymem
      exact ⟨z,hsub i.val hz,t,ht,hx⟩

end CriticalEmbedding.SignedPencils.P03
