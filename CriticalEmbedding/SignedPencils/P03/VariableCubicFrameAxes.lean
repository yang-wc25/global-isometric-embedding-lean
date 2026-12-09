import CriticalEmbedding.SignedPencils.P03.FourPointFrameDimension

/-!
# Moving direction and right-plane coordinates for the cubic incidence

The four lines and the four right planes move in the same finite
parameter. The constraint matrices of the common annihilator, the
four left radicals and the four frozen-row spaces are evaluated from
these moving vectors. On each equal-nullity locus the Schur kernel graph
gives actual varying frames in the original held stress space.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Filter Set Topology SignedPencilScratch
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff

section VaryingKernel

variable {S Y I J : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] [Fintype I] [Fintype J]

private def euclideanConstraintMap (T : Y →ₗ[ℝ] (I → ℝ)) :
    CubicKernelCoordinates Y →L[ℝ] EuclideanSpace ℝ I :=
  (((cubicKernelCoordinatesEquiv Y).arrowCongr
    (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm) T).toContinuousLinearMap

private def euclideanConstraintKernelEquiv (T : Y →ₗ[ℝ] (I → ℝ)) :
    (euclideanConstraintMap T).ker ≃ₗ[ℝ] T.ker := by
  let K := cubicKernelCoordinatesEquiv Y
  let H := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  have h (y) : euclideanConstraintMap T y = H (T (K.symm y)) := rfl
  refine
    { toFun := fun y => ⟨K.symm y,H.injective ((h y).symm.trans (y.property.trans (map_zero H).symm))⟩
      invFun := fun y => ⟨K y,?_⟩
      left_inv := fun y => Subtype.ext (K.apply_symm_apply _)
      right_inv := fun y => Subtype.ext (K.symm_apply_apply _)
      map_add' := fun x y => Subtype.ext (map_add K.symm _ _)
      map_smul' := fun c y => Subtype.ext (map_smul K.symm _ _) }
  change euclideanConstraintMap T (K y) = 0
  rw [h,K.symm_apply_apply,y.property,map_zero]

private theorem euclideanConstraintMap_smooth (T : S → Y →ₗ[ℝ] (I → ℝ))
    (hT : ∀ y i, ContDiff ℝ ∞ (fun s => T s y i)) :
    ContDiff ℝ ∞ (fun s => euclideanConstraintMap (T s)) := by
  let b := finBasis ℝ Y
  let F := ((b.constr (M' := I → ℝ) ℝ).trans
    (((cubicKernelCoordinatesEquiv Y).arrowCongr (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm).trans
      LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv
  let v (s : S) (j : Fin (finrank ℝ Y)) := T s (b j)
  have hv : ContDiff ℝ ∞ v := contDiff_pi.mpr (fun j => contDiff_pi.mpr (fun i => hT (b j) i))
  have he : (fun s => euclideanConstraintMap (T s)) = F ∘ v := by
    funext s
    have h : b.constr ℝ (v s) = T s := b.ext fun j => by simp [v]
    exact congrArg euclideanConstraintMap h.symm
  rw [he]
  exact F.contDiff.comp hv

/-- The ambient frame functions extend smoothly off the equal-rank locus.
At equal nullity their values are an actual basis, expressed in the same
ambient coordinates at every parameter. -/
theorem smooth_constraint_kernel_basis (T : S → Y →ₗ[ℝ] (I → ℝ))
    (hT : ∀ y i, ContDiff ℝ ∞ (fun s => T s y i)) (s₀ : S) (b : Basis J ℝ (T s₀).ker) :
    ∃ z : S → J → CubicKernelCoordinates Y,
      (∀ j, z s₀ j = cubicKernelCoordinatesEquiv Y (b j : Y)) ∧
      (∀ᶠ s in 𝓝 s₀, ∀ j, ContDiffAt ℝ ∞ (fun t => z t j) s) ∧
      ∀ᶠ s in 𝓝 s₀, finrank ℝ (T s).ker = finrank ℝ (T s₀).ker →
        ∃ B : Basis J ℝ (T s).ker, ∀ j, (B j : Y) = (cubicKernelCoordinatesEquiv Y).symm (z s j) := by
  classical
  let A := fun s => euclideanConstraintMap (T s)
  let E := cubicKernelCoordinatesEquiv Y
  let bv (j : J) : (A s₀).ker := (euclideanConstraintKernelEquiv (T s₀)).symm (b j)
  let z (s : S) (j : J) := rankQKernelGraph (A s₀) (A s) (bv j)
  have hA : ContDiff ℝ ∞ A := euclideanConstraintMap_smooth T hT
  have h (j) := kernelGraph_continues_on_equal_rank (A s₀) (bv j)
  have hz (j) : z s₀ j = E (b j : Y) := (h j).1
  have hs (j) : ContDiffAt ℝ ∞ (fun s => z s j) s₀ := (h j).2.1.comp s₀ hA.contDiffAt
  have h₀ : LinearIndependent ℝ (z s₀) := by
    rw [funext hz]
    exact (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (T s₀).ker.subtype_injective)).map'
      E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  have hnear := (continuousAt_pi.mpr (fun j => (hs j).continuousAt)).eventually
    (isOpen_setOfPred_linearIndependent.mem_nhds h₀)
  have hm : ∀ᶠ s in 𝓝 s₀, ∀ j, finrank ℝ (A s).ker = finrank ℝ (A s₀).ker → A s (z s j) = 0 := by
    apply Filter.eventually_all.mpr
    intro j
    exact hA.continuous.continuousAt.tendsto.eventually (h j).2.2
  have hpiv : (rankQBlockA (A s₀) (A s₀)).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hopen : ∀ᶠ s in 𝓝 s₀, (rankQBlockA (A s₀) (A s)).IsInvertible :=
    ((rankQBlockA_contDiff (A s₀)).comp hA).continuous.continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hpiv)
  refine ⟨z,hz,?_,?_⟩
  · filter_upwards [hopen] with s hsi j
    have hi := hsi.contDiffAt_map_inverse.comp (A s) (rankQBlockA_contDiff (A s₀)).contDiffAt
    have hg : ContDiffAt ℝ ∞ (rankQKernelGraph (A s₀)) (A s) :=
      contDiffAt_const.sub (contDiffAt_const.clm_comp (hi.clm_comp (rankQBlockN_contDiff (A s₀)).contDiffAt))
    exact ((hg.comp s hA.contDiffAt).clm_apply contDiffAt_const)
  filter_upwards [hnear,hm] with s hi hmem hd
  let E₁ := euclideanConstraintKernelEquiv (T s)
  have hk := E₁.finrank_eq.trans (hd.trans (euclideanConstraintKernelEquiv (T s₀)).finrank_eq.symm)
  let y (j : J) : (T s).ker := E₁ ⟨z s j,hmem j hk⟩
  have hy : LinearIndependent ℝ y := by
    apply LinearIndependent.of_comp (E.toLinearMap.comp (T s).ker.subtype)
    have he : (E.toLinearMap.comp (T s).ker.subtype) ∘ y = z s :=
      funext fun j => E.apply_symm_apply _
    rwa [he]
  have hn : Fintype.card J = finrank ℝ (T s).ker := (Module.finrank_eq_card_basis b).symm.trans hd.symm
  let B := Basis.mk hy (hy.span_eq_top_of_card_eq_finrank' hn).ge
  exact ⟨B,fun j => by simp [B,y,E₁,euclideanConstraintKernelEquiv,E]⟩

end VaryingKernel

section FourAxes

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} (p : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (R : (i : Fin 4) → Basis (Fin r) ℝ (D i))

/-- A normalized projective chart with the given original direction as
its center. Its tangent coordinates have the actual dimension n−1. -/
def fourDirectionPivots (u : Fin 4 → X) (hu : ∀ i, u i ≠ 0) (i : Fin 4) : CubicWitnessPivot X ℝ :=
  let h := Module.Projective.exists_dual_eq_one ℝ (hu i)
  ⟨Classical.choose h,u i,Classical.choose_spec h⟩

abbrev FourCubicAxes := ((i : Fin 4) → RealRowCoordinates (p i).read.ker) ×
  ((i : Fin 4) → RealRowCoordinates ((D i) →ₗ[ℝ] fourRightPlaneComplement D i))

def movingCubicDirection (s : FourCubicAxes p D) (i : Fin 4) : X :=
  (p i).chart ((realRowCoordinates (p i).read.ker).symm (s.1 i))

def movingCubicRight (s : FourCubicAxes p D) (i : Fin 4) (j : Fin r) : X :=
  algebraicGraphLift (D i) (fourRightPlaneComplement D i)
    ((realRowCoordinates ((D i) →ₗ[ℝ] fourRightPlaneComplement D i)).symm (s.2 i)) (R i j)

theorem movingCubicDirection_zero (i : Fin 4) : movingCubicDirection p D 0 i = (p i).center := by
  simp [movingCubicDirection,CubicWitnessPivot.chart]

theorem movingCubicRight_zero (i : Fin 4) (j : Fin r) : movingCubicRight p D R 0 i j = (R i j : X) := by
  simp [movingCubicRight,algebraicGraphLift]

private def movingDirectionCoordinate (i : Fin 4) :
    RealRowCoordinates (p i).read.ker →L[ℝ] RealRowCoordinates X :=
  (((realRowCoordinates X).toLinearMap.comp (p i).read.ker.subtype).comp
    (realRowCoordinates (p i).read.ker).symm.toLinearMap).toContinuousLinearMap

private def movingRightCoordinate (i : Fin 4) (j : Fin r) :
    RealRowCoordinates ((D i) →ₗ[ℝ] fourRightPlaneComplement D i) →L[ℝ] RealRowCoordinates X :=
  let A : ((D i) →ₗ[ℝ] fourRightPlaneComplement D i) →ₗ[ℝ] fourRightPlaneComplement D i :=
    (LinearMap.applyₗ (R := ℝ) (R i j))
  (((realRowCoordinates X).toLinearMap.comp (fourRightPlaneComplement D i).subtype).comp
    (A.comp (realRowCoordinates ((D i) →ₗ[ℝ] fourRightPlaneComplement D i)).symm.toLinearMap)).toContinuousLinearMap

theorem movingCubicDirection_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (fun s : FourCubicAxes p D => realRowCoordinates X (movingCubicDirection p D s i)) := by
  have he : (fun s : FourCubicAxes p D => realRowCoordinates X (movingCubicDirection p D s i)) =
      fun s => realRowCoordinates X (p i).center + movingDirectionCoordinate p i (s.1 i) :=
    funext fun s => map_add (realRowCoordinates X) _ _
  rw [he]
  exact contDiff_const.add ((movingDirectionCoordinate p i).contDiff.comp (by fun_prop))

theorem movingCubicRight_smooth (i : Fin 4) (j : Fin r) :
    ContDiff ℝ ∞ (fun s : FourCubicAxes p D => realRowCoordinates X (movingCubicRight p D R s i j)) := by
  have he : (fun s : FourCubicAxes p D => realRowCoordinates X (movingCubicRight p D R s i j)) =
      fun s => realRowCoordinates X (R i j : X) + movingRightCoordinate D R i j (s.2 i) :=
    funext fun s => map_add (realRowCoordinates X) _ _
  rw [he]
  exact contDiff_const.add ((movingRightCoordinate D R i j).contDiff.comp (by fun_prop))

include R in
theorem fourCubicAxes_dimension {n : ℕ} (hn : finrank ℝ X = n) :
    finrank ℝ (FourCubicAxes p D) = 4*(n-1) + 4*r*(n-r) := by
  have hd (i) : finrank ℝ (RealRowCoordinates (p i).read.ker) = n-1 := by
    rw [← (realRowCoordinates (p i).read.ker).finrank_eq]
    have hp := (p i).finrank_kernel_add_one
    omega
  have hR (i) : finrank ℝ (D i) = r := by simpa using Module.finrank_eq_card_basis (R i)
  have hr := fourRightPlaneGraphs_dimension D hR hn
  have he := (LinearEquiv.piCongrRight fun i => realRowCoordinates ((D i) →ₗ[ℝ] fourRightPlaneComplement D i)).finrank_eq
  change finrank ℝ (FourRightPlaneGraphs D) = _ at he
  change finrank ℝ (((i : Fin 4) → RealRowCoordinates (p i).read.ker) × _) = _
  rw [Module.finrank_prod,← he,hr,Module.finrank_pi_fintype]
  simp [hd]

/-- The chart covers all nominated direction representatives and all four
complementary right planes simultaneously. -/
theorem fourCubicAxes_cover (u : Fin 4 → X) (hu : ∀ i, (p i).read (u i) = 1)
    (D' : Fin 4 → Submodule ℝ X) (hD : ∀ i, IsCompl (D' i) (fourRightPlaneComplement D i)) :
    ∃ s : FourCubicAxes p D, (∀ i, movingCubicDirection p D s i = u i) ∧
      (∀ i, span ℝ (range (movingCubicRight p D R s i)) = D' i) := by
  classical
  choose d hd _ using fun i => (p i).chart_unique (u i) (hu i)
  obtain ⟨g,hg,_⟩ := four_right_planes_graphs_cover D D' hD
  let s : FourCubicAxes p D := (fun i => realRowCoordinates _ (d i),fun i => realRowCoordinates _ (g i))
  refine ⟨s,fun i => ?_,fun i => ?_⟩
  · change (p i).chart ((realRowCoordinates _).symm (realRowCoordinates _ (d i))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hd i
  · let f := algebraicGraphLift (D i) (fourRightPlaneComplement D i) (g i)
    have h : range (movingCubicRight p D R s i) = f '' range (R i) := by
      rw [← range_comp]
      congr 1
      funext j
      change algebraicGraphLift _ _ ((realRowCoordinates _).symm (realRowCoordinates _ (g i))) ((R i) j) =
        algebraicGraphLift _ _ (g i) ((R i) j)
      rw [LinearEquiv.symm_apply_apply]
    rw [h,← Submodule.map_span,(R i).span_eq,Submodule.map_top]
    exact congrFun hg i

/-- The spanning family in a moved right plane is an actual basis. Its
ambient values are the graph lifts of the original right basis. -/
theorem movingCubicRight_basis (s : FourCubicAxes p D) (i : Fin 4) (K : Submodule ℝ X)
    (hK : span ℝ (range (movingCubicRight p D R s i)) = K) :
    ∃ b : Basis (Fin r) ℝ K, ∀ j, (b j : X) = movingCubicRight p D R s i j := by
  let g := (realRowCoordinates ((D i) →ₗ[ℝ] fourRightPlaneComplement D i)).symm (s.2 i)
  let f := algebraicGraphLift (D i) (fourRightPlaneComplement D i) g
  have hf : Function.Injective f := by
    intro x y h
    let π := (D i).projectionOnto _ (fourRightPlaneComplement_isCompl D i)
    have hp (x : D i) : π (f x) = x := by
      change π ((x : X)+(g x : X)) = x
      simp only [π,map_add,Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_right,add_zero]
    exact (hp x).symm.trans ((congrArg π h).trans (hp y))
  have hr : f.range = K := by
    rw [← hK]
    change f.range = span ℝ (range (f ∘ R i))
    rw [range_comp,← Submodule.map_span,(R i).span_eq,Submodule.map_top]
  let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)
  exact ⟨(R i).map e,fun _ => rfl⟩

end FourAxes

section VariableRows

local instance heldRowsGroup {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ Y)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

variable {X J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (p : Fin 4 → CubicWitnessPivot X ℝ)
    (D : Fin 4 → Submodule ℝ X) (R : (i : Fin 4) → Basis (Fin r) ℝ (D i))
    (pick : Fin 2 ↪ Fin r)

private theorem matrixReading_smooth {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (B : LinearMap.BilinForm ℝ X) (v w : S → X)
    (hv : ContDiff ℝ ∞ (fun s => realRowCoordinates X (v s)))
    (hw : ContDiff ℝ ∞ (fun s => realRowCoordinates X (w s))) :
    ContDiff ℝ ∞ (fun s => B (v s) (w s)) := by
  classical
  let b := finBasis ℝ X
  let E := realRowCoordinates X
  let A (j : Fin (finrank ℝ X)) := ((B (b j)).comp E.symm.toLinearMap).toContinuousLinearMap
  have he : (fun s => B (v s) (w s)) =
      fun s => ∑ i, E (v s) i * A i (E (w s)) := by
    funext s
    have hA (i) : A i (E (w s)) = B (b i) (w s) := by
      change B (b i) (E.symm (E (w s))) = _
      rw [E.symm_apply_apply]
    simp only [hA]
    have h := congrArg (B.flip (w s)) (b.sum_repr (v s))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h.symm
  rw [he]
  exact ContDiff.sum fun i _ => (((ContinuousLinearMap.proj i : RealRowCoordinates X →L[ℝ] ℝ).contDiff).comp hv).mul
    ((A i).contDiff.comp hw)

private def sumConstraint {A I J : Type*} [AddCommGroup A] [Module ℝ A]
    (f : A →ₗ[ℝ] (I → ℝ)) (g : A →ₗ[ℝ] (J → ℝ)) : A →ₗ[ℝ] (I ⊕ J → ℝ) :=
  LinearMap.pi (Sum.elim (fun i => (LinearMap.proj i).comp f) (fun j => (LinearMap.proj j).comp g))

private theorem sumConstraint_kernel {A I J : Type*} [AddCommGroup A] [Module ℝ A]
    (f : A →ₗ[ℝ] (I → ℝ)) (g : A →ₗ[ℝ] (J → ℝ)) : (sumConstraint f g).ker = f.ker ⊓ g.ker := by
  ext a
  constructor
  · intro h
    exact ⟨funext (fun i => congrFun h (.inl i)),funext (fun j => congrFun h (.inr j))⟩
  · rintro ⟨hf,hg⟩
    funext k
    cases k with
    | inl i => exact congrFun hf i
    | inr j => exact congrFun hg j

def movingCommonReadings (s : FourCubicAxes p D) : W →ₗ[ℝ] (FourCubicIndex r → ℝ) :=
  LinearMap.pi fun k => (W.subtype.flip (movingCubicDirection p D s k.1)).flip (movingCubicRight p D R s k.1 k.2)

def movingLeftReadings (s : FourCubicAxes p D) (i : Fin 4) :
    W →ₗ[ℝ] (Fin (finrank ℝ X) → ℝ) :=
  LinearMap.pi fun j => (W.subtype.flip (movingCubicDirection p D s i)).flip (finBasis ℝ X j)

def movingMixedReadings (s : FourCubicAxes p D) (i : Fin 4) :
    W →ₗ[ℝ] ((Fin 2 × Fin (finrank ℝ P)) → ℝ) :=
  LinearMap.pi fun k => (W.subtype.flip ((finBasis ℝ P k.2 : P) : X)).flip (movingCubicRight p D R s i (pick k.1))

def movingUnfrozenConstraint (s : FourCubicAxes p D) (i : Fin 4) :=
  sumConstraint (movingCommonReadings W p D R s) (movingLeftReadings W p D s i)

def movingFrozenConstraint (s : FourCubicAxes p D) (i : Fin 4) :=
  sumConstraint (movingUnfrozenConstraint W p D R s i) (movingMixedReadings W P p D R pick s i)

private theorem commonEntries_smooth (w : W) (k : FourCubicIndex r) :
    ContDiff ℝ ∞ (fun s => movingCommonReadings W p D R s w k) :=
  matrixReading_smooth w _ _ (movingCubicDirection_smooth p D k.1) (movingCubicRight_smooth p D R k.1 k.2)

/-- The common direction-reading operator on one ambient normed coordinate
space, used to complete all the marked frames inside a single kernel. -/
def movingCommonCoordinateOperator (s : FourCubicAxes p D) :
    CubicKernelCoordinates W →L[ℝ] EuclideanSpace ℝ (FourCubicIndex r) :=
  euclideanConstraintMap (movingCommonReadings W p D R s)

theorem movingCommonCoordinateOperator_smooth :
    ContDiff ℝ ∞ (movingCommonCoordinateOperator W p D R) :=
  euclideanConstraintMap_smooth _ (commonEntries_smooth W p D R)

theorem movingCommonCoordinateOperator_apply (s : FourCubicAxes p D) (w : W) :
    movingCommonCoordinateOperator W p D R s (cubicKernelCoordinatesEquiv W w) =
      (WithLp.linearEquiv 2 ℝ (FourCubicIndex r → ℝ)).symm (movingCommonReadings W p D R s w) := by
  change (WithLp.linearEquiv 2 ℝ (FourCubicIndex r → ℝ)).symm ((movingCommonReadings W p D R s)
    ((cubicKernelCoordinatesEquiv W).symm (cubicKernelCoordinatesEquiv W w))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem movingCommonCoordinateOperator_surjective (s : FourCubicAxes p D)
    (hi : LinearIndependent ℝ (fun k : FourCubicIndex r =>
      (W.subtype.flip (movingCubicDirection p D s k.1)).flip (movingCubicRight p D R s k.1 k.2))) :
    Function.Surjective (movingCommonCoordinateOperator W p D R s) := by
  have h := span_flip_eq_top_iff_linearIndependent.mpr
    (hi.map' (LinearMap.ltoFun ℝ W ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective))
  change span ℝ ((movingCommonReadings W p D R s).range : Set (FourCubicIndex r → ℝ)) = ⊤ at h
  have honto := LinearMap.range_eq_top.mp (show (movingCommonReadings W p D R s).range = ⊤ by
    simpa only [Submodule.span_eq] using h)
  intro y
  let e := WithLp.linearEquiv 2 ℝ (FourCubicIndex r → ℝ)
  obtain ⟨w,hw⟩ := honto (e y)
  exact ⟨cubicKernelCoordinatesEquiv W w,(movingCommonCoordinateOperator_apply W p D R s w).trans
    ((congrArg e.symm hw).trans (e.symm_apply_apply y))⟩

private theorem unfrozenEntries_smooth (i : Fin 4) (w : W) (j) :
    ContDiff ℝ ∞ (fun s => movingUnfrozenConstraint W p D R s i w j) := by
  cases j with
  | inl k => exact commonEntries_smooth W p D R w k
  | inr l =>
    exact matrixReading_smooth (S := FourCubicAxes p D) w (fun s => movingCubicDirection p D s i)
      (fun _ => finBasis ℝ X l) (movingCubicDirection_smooth p D i) contDiff_const

private theorem frozenEntries_smooth (i : Fin 4) (w : W) (j) :
    ContDiff ℝ ∞ (fun s => movingFrozenConstraint W P p D R pick s i w j) := by
  cases j with
  | inl k => exact unfrozenEntries_smooth W p D R i w k
  | inr l =>
    exact matrixReading_smooth (S := FourCubicAxes p D) w (fun _ => ((finBasis ℝ P l.2 : P) : X))
      (fun s => movingCubicRight p D R s i (pick l.1)) contDiff_const
      (movingCubicRight_smooth p D R i (pick l.1))

/-- The matrix kernels are the original linear readings, including zero
rows, in the original held stress space. -/
theorem movingUnfrozenConstraint_kernel (s : FourCubicAxes p D) (i : Fin 4) :
    (movingUnfrozenConstraint W p D R s i).ker =
      (movingCommonReadings W p D R s).ker ⊓ (W.subtype.flip (movingCubicDirection p D s i)).ker := by
  rw [movingUnfrozenConstraint,sumConstraint_kernel]
  congr 1
  ext w
  constructor
  · intro h
    apply (finBasis ℝ X).ext
    intro j
    exact congrFun h j
  · intro h
    exact funext fun j => DFunLike.congr_fun h (finBasis ℝ X j)

theorem movingFrozenConstraint_kernel (s : FourCubicAxes p D) (i : Fin 4) :
    (movingFrozenConstraint W P p D R pick s i).ker = frozenCubicRows W P
      (movingCommonReadings W p D R s).ker (movingCubicDirection p D s i)
      (fun ν => movingCubicRight p D R s i (pick ν)) := by
  rw [movingFrozenConstraint,sumConstraint_kernel,movingUnfrozenConstraint_kernel]
  unfold frozenCubicRows
  congr 1
  ext w
  constructor
  · intro h
    funext ν
    apply (finBasis ℝ P).ext
    intro j
    exact congrFun h (ν,j)
  · intro h
    funext l
    exact DFunLike.congr_fun (congrFun h l.1) (finBasis ℝ P l.2)

private def movingKernelFrames {A I : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Fintype I] (T : A → W →ₗ[ℝ] (I → ℝ)) (s₀ : A) :=
  A → Fin (finrank ℝ (T s₀).ker) → CubicKernelCoordinates W

private def representsMovingKernel {A I : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Fintype I] (T : A → W →ₗ[ℝ] (I → ℝ)) (s₀ s : A) (z : movingKernelFrames W T s₀) : Prop :=
  finrank ℝ (T s).ker = finrank ℝ (T s₀).ker →
    ∃ B : Basis (Fin (finrank ℝ (T s₀).ker)) ℝ (T s).ker, ∀ j,
      (B j : W) = (cubicKernelCoordinatesEquiv W).symm (z s j)

/-- One neighborhood and one parameter for all nine systems of equations.
The bases are jointly smooth in the moving projective directions and
Grassmann coordinates. Rank jumps are handled by the displayed equal-
nullity condition on the individual rank piece. -/
theorem four_variable_cubic_kernel_frames (s₀ : FourCubicAxes p D) :
    let T := movingCommonReadings W p D R
    let A := fun i s => movingUnfrozenConstraint W p D R s i
    let V := fun i s => movingFrozenConstraint W P p D R pick s i
    ∃ (O : Set (FourCubicAxes p D)) (z : movingKernelFrames W T s₀)
      (y : (i : Fin 4) → movingKernelFrames W (A i) s₀)
      (v : (i : Fin 4) → movingKernelFrames W (V i) s₀),
      IsOpen O ∧ s₀ ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (fun s => z s j) O) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun s => y i s j) O) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun s => v i s j) O) ∧
      ∀ s ∈ O, representsMovingKernel W T s₀ s z ∧
        (∀ i, representsMovingKernel W (A i) s₀ s (y i)) ∧
        (∀ i, representsMovingKernel W (V i) s₀ s (v i)) := by
  classical
  let T := movingCommonReadings W p D R
  let A := fun i s => movingUnfrozenConstraint W p D R s i
  let V := fun i s => movingFrozenConstraint W P p D R pick s i
  obtain ⟨z,_,hs,hz⟩ := smooth_constraint_kernel_basis T (commonEntries_smooth W p D R)
    s₀ (finBasis ℝ (T s₀).ker)
  choose y _ hsy hy using fun i => smooth_constraint_kernel_basis (A i) (unfrozenEntries_smooth W p D R i)
    s₀ (finBasis ℝ (A i s₀).ker)
  choose v _ hsv hv using fun i => smooth_constraint_kernel_basis (V i) (frozenEntries_smooth W P p D R pick i)
    s₀ (finBasis ℝ (V i s₀).ker)
  have hgood := hz.and ((Filter.eventually_all.mpr hy).and (Filter.eventually_all.mpr hv))
  have hsmooth := hs.and ((Filter.eventually_all.mpr hsy).and (Filter.eventually_all.mpr hsv))
  obtain ⟨O,hO,ho,h₀⟩ := mem_nhds_iff.mp (hsmooth.and hgood)
  exact ⟨O,z,y,v,ho,h₀,fun j s hh => ((hO hh).1.1 j).contDiffWithinAt,
    fun i j s hh => ((hO hh).1.2.1 i j).contDiffWithinAt,
    fun i j s hh => ((hO hh).1.2.2 i j).contDiffWithinAt,fun s hh => (hO hh).2⟩

section Actual

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (C' : W →ₗ[ℝ] E)
    (s : FourCubicAxes p D) (B : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C' (movingCubicDirection p D s i)))
    (hb : ∀ i j, (B i j : X) = movingCubicRight p D R s i j)

include hb in
theorem movingCommonReadings_actual : (movingCommonReadings W p D R s).ker =
    fourRightAnnihilator W C' (movingCubicDirection p D s) B := by
  ext w
  rw [mem_fourRightAnnihilator]
  constructor
  · intro h i j
    rw [hb]
    exact congrFun h (i,j)
  · intro h
    funext k
    change (w : LinearMap.BilinForm ℝ X) (movingCubicDirection p D s k.1) (movingCubicRight p D R s k.1 k.2) = 0
    rw [← hb]
    exact h k.1 k.2

include hb in
theorem movingUnfrozenRows_actual (i : Fin 4) : (movingUnfrozenConstraint W p D R s i).ker =
    fourUnfrozenRows W C' (movingCubicDirection p D s) B i := by
  rw [movingUnfrozenConstraint_kernel,movingCommonReadings_actual W p D R C' s B hb]
  rfl

include hb in
theorem movingFrozenRows_actual (i : Fin 4) : (movingFrozenConstraint W P p D R pick s i).ker =
    fourFrozenRows W C' (movingCubicDirection p D s) B P pick i := by
  rw [movingFrozenConstraint_kernel,movingCommonReadings_actual W p D R C' s B hb]
  unfold fourFrozenRows
  simp only [hb]

/-- The qualifying measured plane supplies all four bases. The caller
only identifies its actual right subspaces in the product chart. -/
theorem exists_variable_cubic_actual_spaces
    (hR : ∀ i, span ℝ (range (movingCubicRight p D R s i)) = rightAt W C' (movingCubicDirection p D s i)) :
    ∃ Z : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C' (movingCubicDirection p D s i)),
      (∀ i j, (Z i j : X) = movingCubicRight p D R s i j) ∧
      (movingCommonReadings W p D R s).ker = fourRightAnnihilator W C' (movingCubicDirection p D s) Z ∧
      (∀ i, (movingUnfrozenConstraint W p D R s i).ker =
        fourUnfrozenRows W C' (movingCubicDirection p D s) Z i) ∧
      ∀ i, (movingFrozenConstraint W P p D R pick s i).ker =
        fourFrozenRows W C' (movingCubicDirection p D s) Z P pick i := by
  classical
  choose Z hZ using fun i => movingCubicRight_basis p D R s i _ (hR i)
  exact ⟨Z,hZ,movingCommonReadings_actual W p D R C' s Z hZ,
    movingUnfrozenRows_actual W p D R C' s Z hZ,movingFrozenRows_actual W P p D R pick C' s Z hZ⟩

end Actual
end VariableRows

end CriticalEmbedding.SignedPencils.P03
