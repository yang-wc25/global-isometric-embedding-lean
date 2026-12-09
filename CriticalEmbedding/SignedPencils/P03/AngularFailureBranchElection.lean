import CriticalEmbedding.SignedPencils.P03.ParallelSquareBranches
import CriticalEmbedding.SignedPencils.P03.CanonicalMaterialCubicCone

/-! # Low-dimensional angular failure on the original material graph

On a large immersed branch the square-zero estimate supplies an open
subpatch on which the direction does not belong to its own right kernel.
Elect the full left and right bases there, then use the ordered failure
incidence with the original graph labels. -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Filter Topology MeasureTheory GlobalEmbedding.Paper SignedPencilScratch
open scoped ContDiff MeasureTheory
set_option maxHeartbeats 1200000

section Labels

variable {X K E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K] [AddCommGroup E] [Module ℝ E]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (P : Submodule ℝ X)
private local instance afbeLabelsSubBilinAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
private local instance afbeLabelsKerAddCommGroup : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ

theorem orderedFailure_of_original_bases {G r : ℕ} (u : Fin G → X)
    (e : K ≃ₗ[ℝ] C.ker) (F : K →ₗ[ℝ] W) (he : ∀ k, F k = (e k : W))
    (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (hl : LinearIndependent ℝ (fun a : Fin G × Fin r => (L a.1 a.2 : C.ker)))
    (hr : LinearIndependent ℝ (fun a : Fin G × Fin r => materialDirectionReading W (u a.1) (R a.1 a.2)))
    (hn : ∀ i, u i ∉ rightAt W C (u i))
    (hb : ∀ i, ¬ Function.Surjective (intrinsicTerminalSchur W P C (u i))) :
    orderedSchurFailureTuple W P r F u := by
  have hz : orderedSchurFailureTuple W P r C.ker.subtype u := by
    refine ⟨Subtype.val_injective,L,R,hl,hr,hn,?_⟩
    intro i
    have h : framedSchurNormal W P C.ker.subtype (u i) = intrinsicTerminalSchur W P C (u i) := by
      ext p a b; rfl
    rw [h]
    exact hb i
  have hh : C.ker.subtype.comp e.toLinearMap = F := LinearMap.ext fun k => (he k).symm
  rw [← hh]
  exact orderedSchurFailureTuple_reindex W P C.ker.subtype u e.symm hz

end Labels

section Patch

variable {X Z K E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (M : MaterialCubicOperator Z X)
private local instance afbePatchSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
private theorem angular_failure_branch_eligible_product_aux
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (P : Submodule ℝ X)
    {G r d t : ℕ} (T : K →ₗ[ℝ] Z) (row : K →ₗ[ℝ] W) (e : K ≃ₗ[ℝ] C.ker)
    (he : ∀ k, row k = (e k : W))
    (hrow : ∀ k, (row k : LinearMap.BilinForm ℝ X) = materialCubicForm M (T k))
    (hSq : SquareZeroBranchBound M T t) (hd : t ≤ d)
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hsq : finrank ℝ C.ker = finrank ℝ X)
    (hsym : ∀ q : W, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (J R : ℕ) (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ (W.subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel W v w) ≤ J)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm W C q).range)
    (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U)
    (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ φ z)) (ell : StrongDual ℝ X) (hn : ∀ z ∈ U, ell (φ z) = 1)
    (hlvl : ∀ z ∈ U, finrank ℝ (rightAt W C (φ z)) = r)
    (hbad : ∀ z ∈ U, ¬ Function.Surjective (intrinsicTerminalSchur W P C (φ z)))
    (hleft : r*G+finrank ℝ X < d+R) (hright : r*G+J < d) :
    ∃ (V : Set (Fin G → RealChartSpace d)) (z : Fin G → RealChartSpace d),
      IsOpen V ∧ z ∈ V ∧
      ContDiffAt ℝ ∞ (fun y : Fin G → RealChartSpace d => fun i => cubicKernelCoordinatesEquiv X (φ (y i))) z ∧
      Function.Injective (fderiv ℝ (fun y : Fin G → RealChartSpace d => fun i => cubicKernelCoordinatesEquiv X (φ (y i))) z) ∧
      ∀ y ∈ V, orderedSchurFailureTuple W P r row (fun i => φ (y i)) := by
  classical
  have hnonzero (x) (hx : x ∈ U) : φ x ≠ 0 := fun h => one_ne_zero ((hn x hx).symm.trans (by rw [h,map_zero]))
  obtain ⟨a,ha,ha'⟩ : ∃ a ∈ U, φ a ∉ materialSquareZeroCone M T := by
    by_contra! h
    exact (not_lt_of_ge hd) (hSq d U φ hU hne hφ hi hnonzero h)
  have hnear := (hφ.continuousOn.continuousAt (hU.mem_nhds ha)).eventually
    ((materialSquareZeroCone_closed M T).isOpen_compl.mem_nhds ha')
  obtain ⟨U',hu',ho',haU'⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds ha) hnear)
  have hsub : U' ⊆ U := fun _ h => (hu' h).1
  obtain ⟨V,hV,⟨z,hz⟩,_,hpair⟩ := exists_open_independent_projective_direction_tuples W C
    hW hsq hsym J R hsingle hdouble hrank U' ho' ⟨a,haU'⟩ φ (hφ.mono hsub) (fun y h => hi y (hsub h))
    ell (fun y h => hn y (hsub h)) (fun y h => hlvl y (hsub h)) G hleft hright
  let c := (cubicKernelCoordinatesEquiv X).toContinuousLinearEquiv
  let F := fun y : Fin G → RealChartSpace d => fun i => c (φ (y i))
  have hzi (i) : z i ∈ U := hsub ((hpair z hz).1 i)
  have hsm : ContDiffAt ℝ ∞ F z := contDiffAt_pi.mpr fun i => c.contDiff.contDiffAt.comp z
    ((hφ.contDiffAt (hU.mem_nhds (hzi i))).comp z
      (ContinuousLinearMap.proj i : (Fin G → RealChartSpace d) →L[ℝ] _).contDiff.contDiffAt)
  have hder : HasFDerivAt F (ContinuousLinearMap.pi fun i : Fin G =>
      c.toContinuousLinearMap.comp ((fderiv ℝ φ (z i)).comp (ContinuousLinearMap.proj i))) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact c.hasFDerivAt.comp z (((hφ.contDiffAt (hU.mem_nhds (hzi i))).differentiableAt
      (by simp)).hasFDerivAt.comp z (hasFDerivAt_apply i z))
  refine ⟨V,z,hV,hz,hsm,?_,?_⟩
  · change Function.Injective (fderiv ℝ F z)
    rw [hder.fderiv]
    exact fun x y h => funext fun i => hi (z i) (hzi i) (c.injective (congrFun h i))
  · intro y hy
    obtain ⟨hyU,_,L,B,hL,hR⟩ := hpair y hy
    refine orderedFailure_of_original_bases W C P _ e row he L B hL hR ?_ (fun i => hbad _ (hsub (hyU i)))
    intro i h
    apply (hu' (hyU i)).2
    intro k
    have hread := DFunLike.congr_fun (show pencilAt W C (φ (y i)) (φ (y i)) = 0 from h) (e k)
    change ((e k : W) : LinearMap.BilinForm ℝ X) (φ (y i)) (φ (y i)) = 0 at hread
    rw [← he k, hrow k] at hread
    exact hread

/-- A normalized branch of actual failed angular normals provides a
nonempty open product of eligible tuples in the original frame, including
the nonparallel condition needed by the Schur witness variation. -/
theorem angular_failure_branch_eligible_product
    (C : materialCubicHeld M →ₗ[ℝ] E) (P : Submodule ℝ X)
    {G r d t : ℕ} (T : K →ₗ[ℝ] Z) (e : K ≃ₗ[ℝ] C.ker)
    (he : ∀ k, materialCubicRow M (T k) = (e k : materialCubicHeld M))
    (hSq : SquareZeroBranchBound M T t) (hd : t ≤ d)
    (hW : finrank ℝ (materialCubicHeld M) = 2*finrank ℝ X-1) (hsq : finrank ℝ C.ker = finrank ℝ X)
    (hsym : ∀ q : materialCubicHeld M, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (J R : ℕ) (hsingle : ∀ u : X, u ≠ 0 → finrank ℝ ((materialCubicHeld M).subtype.flip u).ker ≤ finrank ℝ X-1+J)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (doubleStressKernel (materialCubicHeld M) v w) ≤ J)
    (hrank : ∀ q : C.ker, q ≠ 0 → R ≤ finrank ℝ (kernelForm (materialCubicHeld M) C q).range)
    (U : Set (RealChartSpace d)) (hU : IsOpen U) (hne : U.Nonempty)
    (φ : RealChartSpace d → X) (hφ : ContDiffOn ℝ ∞ φ U)
    (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ φ z)) (ell : StrongDual ℝ X) (hn : ∀ z ∈ U, ell (φ z) = 1)
    (hlvl : ∀ z ∈ U, finrank ℝ (rightAt (materialCubicHeld M) C (φ z)) = r)
    (hbad : ∀ z ∈ U, ¬ Function.Surjective (intrinsicTerminalSchur (materialCubicHeld M) P C (φ z)))
    (hleft : r*G+finrank ℝ X < d+R) (hright : r*G+J < d) :
    ∃ (V : Set (Fin G → RealChartSpace d)) (z : Fin G → RealChartSpace d),
      IsOpen V ∧ z ∈ V ∧
      ContDiffAt ℝ ∞ (fun y : Fin G → RealChartSpace d => fun i => cubicKernelCoordinatesEquiv X (φ (y i))) z ∧
      Function.Injective (fderiv ℝ (fun y : Fin G → RealChartSpace d => fun i => cubicKernelCoordinatesEquiv X (φ (y i))) z) ∧
      ∀ y ∈ V, orderedSchurFailureTuple (materialCubicHeld M) P r ((materialCubicRow M).comp T) (fun i => φ (y i)) :=
  angular_failure_branch_eligible_product_aux M (materialCubicHeld M) C P T ((materialCubicRow M).comp T) e
    he (fun _ => rfl) hSq hd hW hsq hsym J R hsingle hdouble hrank U hU hne φ hφ hi ell hn hlvl hbad hleft hright

end Patch

section Bounds

variable {X S K H Z Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p t G r J : ℕ} (j : (K × H) ≃L[ℝ] Z) (M : S → MaterialCubicOperator Z X) (τ : S → Y →L[ℝ] X)
  (O : Set S) (hO : IsOpen O) (hM : ContDiffOn ℝ ∞ M O) (hτ : ContDiffOn ℝ ∞ τ O)
  (hZ : finrank ℝ Z = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
  (D : Set (RealChartSpace p × S)) (hD : IsOpen D)
  (T : RealChartSpace p × S → K →L[ℝ] H) (hT : ContDiffOn ℝ ∞ T D)
  (ht : ∀ x ∈ D, Function.Surjective (fderiv ℝ (fun q => T (q,x.2)) x.1))
private local instance afbeBoundsSubBilinAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Failure of the actual restricted normal on a normalized immersed branch
at exact right nullity r. -/
def AngularFailureBranchBound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (P : Submodule ℝ X) (r t : ℕ) : Prop :=
  ∀ (d : ℕ) (U : Set (RealChartSpace d)) (φ : RealChartSpace d → X) (ell : StrongDual ℝ X),
    IsOpen U → U.Nonempty → ContDiffOn ℝ ∞ φ U → (∀ z ∈ U, Function.Injective (fderiv ℝ φ z)) →
    (∀ z ∈ U, ell (φ z)=1) → (∀ z ∈ U, finrank ℝ (rightAt W C (φ z))=r) →
    (∀ z ∈ U, ¬ Function.Surjective (intrinsicTerminalSchur W P C (φ z))) → d<t

include hO hM hτ hZ hn hD hT ht in
theorem ae_angular_failure_branch_bound {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hsquare : finrank ℝ S+2*finrank ℝ X < 2*finrank ℝ K+2*t)
    (hschur : finrank ℝ S+G*finrank ℝ X < G*t+G*(finrank ℝ Y-(J+G*r+1)))
    (hJ : 1+J<t) (hright : r*G+J<t) :
    ∀ᵐ q : RealChartSpace p, ∀ s ∈ O, (q,s) ∈ D →
      let W := materialCubicHeld (M s)
      let F := originalGraphFrame j (T (q,s))
      ∀ C : W →ₗ[ℝ] E, ∀ e : K ≃ₗ[ℝ] C.ker, (∀ k, materialCubicRow (M s) (F k) = (e k : W)) →
      Function.Injective (materialCubicForm (M s)) → Function.Injective (τ s) →
      finrank ℝ C.ker = finrank ℝ X →
      (∀ v : W, ∀ x y : X, (v : LinearMap.BilinForm ℝ X) x y=(v : LinearMap.BilinForm ℝ X) y x) →
      (∀ x : X, x ≠ 0 → finrank ℝ (W.subtype.flip x).ker ≤ finrank ℝ X-1+J) →
      (∀ x y : X, LinearIndependent ℝ ![x,y] → finrank ℝ (doubleStressKernel W x y) ≤ J) →
      ∀ R : ℕ, (∀ v : C.ker, v ≠ 0 → R ≤ finrank ℝ (kernelForm W C v).range) →
      r*G+finrank ℝ X < t+R → AngularFailureBranchBound W C (τ s).range r t := by
  classical
  have heach (a : {d : ℕ // t ≤ d}) := ae_movingSchur_original_kernelGraph (r := r) (J := J) (G := G) (d := a.val)
    j M τ O hO hM hτ hZ hn D hD T hT ht (hschur.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left G a.property) _))
  filter_upwards [ae_parallelSquare_branch_bound j M O hO hM D hD T hT ht hsquare,ae_all_iff.mpr heach] with q hsqraw hraw
  intro s hs hD' W F C e he hM' hτ' hsq hsym hsingle hdouble R hR hleft d U φ ell hU hne hφ hi hnorm hlevel hbad
  by_contra! hd
  have hW := (materialCubicRowEquiv (M s) hM').finrank_eq.symm.trans hZ
  obtain ⟨V,z,hV,hz,hsm,hinj,hprod⟩ := angular_failure_branch_eligible_product (M s) C (τ s).range
    F e he (hsqraw s hs hD' hW hsym J hJ hsingle) hd hW hsq hsym J R hsingle hdouble hR U hU hne φ hφ hi
    ell hnorm hlevel hbad (hleft.trans_le (Nat.add_le_add_right hd _)) (hright.trans_le hd)
  let φ' := fun (w : Fin G → RealChartSpace d) i => cubicKernelCoordinatesEquiv X (φ (w i))
  obtain ⟨w,hw,hmiss⟩ := hraw ⟨d,hd⟩ V φ' z hV hz hsm hinj
  apply hmiss s hs hD'
  refine ⟨hM',hτ',hsym,hdouble,?_⟩
  simpa only [φ',LinearEquiv.symm_apply_apply] using hprod w hw

/-- The strict manuscript comparisons also imply both directness budgets
on every putative large failure branch for either tested tuple size. -/
theorem angularMarked_directness {n r J : ℕ} (h : SchurMarkedDimension n r J) :
    let t := n-1-pencilTestDim 96 n
    1+J<t ∧ (2*r+n<t+97*n/100 ∧ 2*r+J<t) ∧ (64*r+n<t+97*n/100 ∧ 64*r+J<t) := by
  have h₂ := h.1
  have h₆₄ := h.2
  dsimp only at h₂ h₆₄ ⊢
  have hp := Nat.sub_le (n/20) (J+64*r+1)
  omega

end Bounds

end CriticalEmbedding.SignedPencils.P03
