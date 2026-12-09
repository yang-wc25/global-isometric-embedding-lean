import CriticalEmbedding.SignedPencils.P03.CompactSchurWitnessCover
import CriticalEmbedding.SignedPencils.P03.MovingMaterialCubicAxes

/-! # The Schur equations when the held material itself moves

The material operator and the tested angular space vary with the mark.
All coordinates for the ordered kernel frame refer to the held material
at the central mark. Evaluating it at a different mark uses the true
bilinear forms at that mark. The derivative in the ordered-frame
directions agrees with the fixed-material Jacobian at the center.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch
open scoped ContDiff Matrix.Norms.Elementwise

section AlgebraicCoordinates

variable {S A B H : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
  [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

private theorem smooth_algebraic_linear (L : A →ₗ[ℝ] B) (f : S → A) {D : Set S}
    (hf : ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv A (f z)) D) :
    ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv B (L (f z))) D := by
  let a := cubicKernelCoordinatesEquiv A
  let b := cubicKernelCoordinatesEquiv B
  let l := ((a.arrowCongr b) L).toContinuousLinearMap
  have he (z : S) : l (a (f z)) = b (L (f z)) := by
    change b (L (a.symm (a (f z)))) = _
    rw [a.symm_apply_apply]
  exact (l.contDiff.comp_contDiffOn hf).congr (fun z _ => (he z).symm)

private theorem smooth_algebraic_bilinear (L : A →ₗ[ℝ] B →ₗ[ℝ] H) (f : S → A) (g : S → B) {D : Set S}
    (hf : ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv A (f z)) D)
    (hg : ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv B (g z)) D) :
    ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv H (L (f z) (g z))) D := by
  let a := cubicKernelCoordinatesEquiv A
  let b := cubicKernelCoordinatesEquiv B
  let h := cubicKernelCoordinatesEquiv H
  let t := (b.arrowCongr h).trans LinearMap.toContinuousLinearMap
  let l := ((a.arrowCongr t) L).toContinuousLinearMap
  have he (z : S) : l (a (f z)) (b (g z)) = h (L (f z) (g z)) := by
    change h (L (a.symm (a (f z))) (b.symm (b (g z)))) = _
    rw [a.symm_apply_apply,b.symm_apply_apply]
  exact ((l.contDiff.comp_contDiffOn hf).clm_apply hg).congr (fun z _ => (he z).symm)

private def applySecondSlot : (A →ₗ[ℝ] B →ₗ[ℝ] H) →ₗ[ℝ] B →ₗ[ℝ] A →ₗ[ℝ] H :=
  LinearMap.lflip.toLinearMap

end AlgebraicCoordinates

section Material

set_option maxHeartbeats 1200000

variable {X S Z E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [AddCommGroup E] [Module ℝ E]
  (M : S → MaterialCubicOperator Z X) (s₀ : S) (hM : Function.Injective (materialCubicForm (M s₀)))
  (P : Submodule ℝ X) (test : S → P →L[ℝ] X)
local notation "W₀" => materialCubicHeld (M s₀)
private local instance movingMaterialSchurWAddCommGroup (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
private local instance movingMaterialSchurBilinAddCommGroup : AddCommGroup (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (AddCommGroup (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))
private local instance movingMaterialSchurBilinFinite : FiniteDimensional ℝ (LinearMap.BilinForm ℝ X) :=
  inferInstanceAs (FiniteDimensional ℝ (X →ₗ[ℝ] X →ₗ[ℝ] ℝ))
variable (C : materialCubicHeld (M s₀) →ₗ[ℝ] E) {G r : ℕ} (u : Fin G → X)
  (L : (i : Fin G) → Basis (Fin r) ℝ (leftAt (materialCubicHeld (M s₀)) C (u i)))
  (R : (i : Fin G) → Basis (Fin r) ℝ (rightAt (materialCubicHeld (M s₀)) C (u i)))

private abbrev Shape := C.ker →ₗ[ℝ] W₀
private abbrev Joint := JointSource (G := G) (r := r) W₀ C
private abbrev Source := S × Joint (G := G) (r := r) M s₀ C

private def materialForget : MaterialCubicOperator Z X →ₗ[ℝ] (Z →ₗ[ℝ] LinearMap.BilinForm ℝ X) where
  toFun := materialCubicForm
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem materialCubicOperator_finiteDimensional :
    FiniteDimensional ℝ (MaterialCubicOperator Z X) := by
  have : FiniteDimensional ℝ (Z →ₗ[ℝ] LinearMap.BilinForm ℝ X) :=
    inferInstanceAs (FiniteDimensional ℝ (Z →ₗ[ℝ] (X →ₗ[ℝ] X →ₗ[ℝ] ℝ)))
  have : IsNoetherian ℝ (Z →ₗ[ℝ] LinearMap.BilinForm ℝ X) :=
    isNoetherian_of_isNoetherianRing_of_finite ℝ (Z →ₗ[ℝ] LinearMap.BilinForm ℝ X)
  exact Module.Finite.of_injective (materialForget (X := X) (Z := Z)) fun f g hfg => by
    ext z x y
    exact congrArg (fun φ : Z →ₗ[ℝ] LinearMap.BilinForm ℝ X => φ z x y) hfg

/-- At a displaced mark this is the material form of the same row label
in the fixed finite-dimensional material chart. -/
def movingHeldRows (s : S) : W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ X :=
  (materialCubicForm (M s)).comp (materialCubicRowEquiv (M s₀) hM).symm.toLinearMap

theorem movingHeldRows_self : movingHeldRows M s₀ hM s₀ = (materialCubicHeld (M s₀)).subtype := by
  ext1 w
  exact congrArg Subtype.val ((materialCubicRowEquiv (M s₀) hM).apply_symm_apply w)

private def markedShape (z : Source (G := G) (r := r) M s₀ C) : Shape M s₀ C :=
  (cubicKernelCoordinatesEquiv _).symm z.2.1

private def markedAxis (z : Source (G := G) (r := r) M s₀ C) (i : Fin G) : X :=
  (cubicKernelCoordinatesEquiv X).symm (z.2.2.1 i)

private def materialAt (z : Source (G := G) (r := r) M s₀ C) (x : X) :
    C.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  ((movingHeldRows M s₀ hM z.1).comp (markedShape M s₀ C z)).flip x

def movingMaterialSchurResidual (z : Source (G := G) (r := r) M s₀ C) :
    SchurNormalArray G r × (Fin G → Fin (finrank ℝ P) → ℝ) :=
  let F := fun i => materialAt M s₀ hM C z (markedAxis M s₀ C z i)
  let Q := fun i => (kernelForm W₀ C).flip (u i)
  (fun i a t => continuedSchurFrameReading (Q i) (F i) (F i) (L i a) (R i t),
   fun i k => ∑ a, ∑ t, z.2.2.2 i a t * continuedSchurFrameReading (Q i) (F i)
     (materialAt M s₀ hM C z (test z.1 (finBasis ℝ P k))) (L i a) (R i t))

/-- Holding the mark fixed gives exactly the joint system on which both
parts of the frame Jacobian were computed, at every nearby frame and
for all direction and witness variables. -/
theorem movingMaterialSchurResidual_fixed
    (htest : test s₀ = P.subtypeL) (z : Joint (G := G) (r := r) M s₀ C) :
    movingMaterialSchurResidual M s₀ hM P test C u L R (s₀,z) =
      movingJointSchurEquations W₀ C P u L R z := by
  unfold movingMaterialSchurResidual materialAt
  simp only [movingHeldRows_self,htest]
  rfl

private def markDomain (O : Set S) : Set (Source (G := G) (r := r) M s₀ C) := Prod.fst ⁻¹' O

private theorem markedShape_smooth : ContDiff ℝ ∞ (fun z : Source (G := G) (r := r) M s₀ C =>
    cubicKernelCoordinatesEquiv _ (markedShape M s₀ C z)) := by
  simp only [markedShape,LinearEquiv.apply_symm_apply]
  exact contDiff_fst.comp contDiff_snd

private theorem markedAxis_smooth (i : Fin G) : ContDiff ℝ ∞ (fun z : Source (G := G) (r := r) M s₀ C =>
    cubicKernelCoordinatesEquiv X (markedAxis M s₀ C z i)) := by
  simp only [markedAxis,LinearEquiv.apply_symm_apply]
  exact (contDiff_apply ℝ (fun _ : Fin G => CubicKernelCoordinates X) i).comp
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))

private theorem materialAt_smooth (O : Set S) (h : ContDiffOn ℝ ∞ M O)
    (x : Source (G := G) (r := r) M s₀ C → X)
    (hx : ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv X (x z)) (markDomain M s₀ C O)) :
    ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv _ (materialAt M s₀ hM C z (x z)))
      (markDomain M s₀ C O) := by
  let e := materialCubicRowEquiv (M s₀) hM
  let f := materialForget (X := X) (Z := Z)
  haveI : FiniteDimensional ℝ (MaterialCubicOperator Z X) :=
    materialCubicOperator_finiteDimensional (X := X) (Z := Z)
  let L : MaterialCubicOperator Z X →ₗ[ℝ] W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ X :=
    ((LinearMap.llcomp ℝ W₀ Z (LinearMap.BilinForm ℝ X)).flip e.symm.toLinearMap).comp f
  let a := ((cubicKernelCoordinatesEquiv (W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ X)).toLinearMap.comp L).toContinuousLinearMap
  have hm := h.comp contDiff_fst.contDiffOn (fun z (hz : z ∈ markDomain (G := G) (r := r) M s₀ C O) => hz)
  have hrows : ContDiffOn ℝ ∞ (fun z => cubicKernelCoordinatesEquiv (W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ X) (movingHeldRows M s₀ hM z.1))
      (markDomain (G := G) (r := r) M s₀ C O) :=
    (a.contDiff.comp_contDiffOn hm).congr fun z _ => by
      change cubicKernelCoordinatesEquiv (W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ X) (movingHeldRows M s₀ hM z.1) =
        cubicKernelCoordinatesEquiv (W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ X) (L (M z.1))
      exact congrArg _ (by ext w x y; rfl)
  let compMap : (W₀ →ₗ[ℝ] LinearMap.BilinForm ℝ X) →ₗ[ℝ] Shape M s₀ C →ₗ[ℝ] (C.ker →ₗ[ℝ] LinearMap.BilinForm ℝ X) :=
    LinearMap.llcomp ℝ (↥C.ker) (↥W₀) (LinearMap.BilinForm ℝ X)
  have hcomp := smooth_algebraic_bilinear compMap
    _ _ hrows (markedShape_smooth (G := G) (r := r) M s₀ C).contDiffOn
  exact (smooth_algebraic_bilinear applySecondSlot _ _ hcomp hx).congr fun z _ =>
    congrArg _ (by ext v y; rfl)

def movingMaterialSchurDomain (O : Set S) : Set (Source (G := G) (r := r) M s₀ C) :=
  markDomain M s₀ C O ∩ ⋂ i, {z | schurFramePivot ((kernelForm W₀ C).flip (u i))
    (materialAt M s₀ hM C z (markedAxis M s₀ C z i))}

theorem movingMaterialSchurDomain_open (O : Set S) (ho : IsOpen O) (hm : ContDiffOn ℝ ∞ M O) :
    IsOpen (movingMaterialSchurDomain (r := r) M s₀ hM C u O) := by
  let U := markDomain (G := G) (r := r) M s₀ C O
  have hU : IsOpen U := ho.preimage continuous_fst
  have h (i : Fin G) := materialAt_smooth M s₀ hM C O hm _
    (markedAxis_smooth (r := r) M s₀ C i).contDiffOn
  have hopen (i : Fin G) : IsOpen (U ∩ {z | schurFramePivot ((kernelForm W₀ C).flip (u i))
      (materialAt M s₀ hM C z (markedAxis M s₀ C z i))}) := by
    have hh := (h i).continuousOn.isOpen_inter_preimage hU (schurFramePivot_isOpen ((kernelForm W₀ C).flip (u i)))
    change IsOpen (U ∩ {a | schurFramePivot ((kernelForm W₀ C).flip (u i))
      ((cubicKernelCoordinatesEquiv (C.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ)).symm
        (cubicKernelCoordinatesEquiv (C.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ) (materialAt M s₀ hM C a (markedAxis M s₀ C a i))))}) at hh
    simpa only [LinearEquiv.symm_apply_apply] using hh
  convert hU.inter (isOpen_iInter_of_finite hopen) using 1
  ext z
  simp only [movingMaterialSchurDomain,U,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,fun i => ⟨h1,h2 i⟩⟩, fun ⟨h1,h2⟩ => ⟨h1,fun i => (h2 i).2⟩⟩

theorem movingMaterialSchurResidual_smooth (O : Set S) (ho : IsOpen O)
    (hm : ContDiffOn ℝ ∞ M O) (htest : ContDiffOn ℝ ∞ test O) :
    ContDiffOn ℝ ∞ (movingMaterialSchurResidual M s₀ hM P test C u L R)
      (movingMaterialSchurDomain M s₀ hM C u O) := by
  let D := movingMaterialSchurDomain (r := r) M s₀ hM C u O
  have hD := movingMaterialSchurDomain_open (r := r) M s₀ hM C u O ho hm
  have hU : IsOpen (markDomain (G := G) (r := r) M s₀ C O) := ho.preimage continuous_fst
  intro z hz
  have hF (i : Fin G) := (materialAt_smooth M s₀ hM C O hm _
    (markedAxis_smooth (r := r) M s₀ C i).contDiffOn).contDiffAt (hU.mem_nhds hz.1)
  have htest' (k : Fin (finrank ℝ P)) : ContDiffOn ℝ ∞
      (fun z : Source (G := G) (r := r) M s₀ C => cubicKernelCoordinatesEquiv X (test z.1 (finBasis ℝ P k)))
      (markDomain M s₀ C O) := (cubicKernelCoordinatesEquiv X).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((htest.comp contDiff_fst.contDiffOn (fun z hz => hz)).clm_apply contDiffOn_const)
  have hT (k : Fin (finrank ℝ P)) := (materialAt_smooth M s₀ hM C O hm _ (htest' k)).contDiffAt (hU.mem_nhds hz.1)
  have hentry (i : Fin G) (a t : Fin r) (T : Source (G := G) (r := r) M s₀ C → C.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ)
      (h : ContDiffAt ℝ ∞ (fun z => cubicKernelCoordinatesEquiv _ (T z)) z) :=
    continuedSchurFrameReading_contDiffAt_pivot z ((kernelForm W₀ C).flip (u i)) _
      T (hF i) h (mem_iInter.mp hz.2 i) (L i a) (R i t)
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.prodMk
  · letI : ∀ _ : Fin G, NormedSpace ℝ (Matrix (Fin r) (Fin r) ℝ) :=
      fun _ => Matrix.normedSpace
    exact (contDiffAt_pi (F' := fun _ : Fin G => Matrix (Fin r) (Fin r) ℝ)).mpr fun i =>
      (contDiffAt_pi (F' := fun _ : Fin r => Fin r → ℝ)).mpr fun a =>
        (contDiffAt_pi (F' := fun _ : Fin r => ℝ)).mpr fun t => hentry i a t _ (hF i)
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro k
    apply ContDiffAt.sum
    intro a _
    apply ContDiffAt.sum
    intro t _
    have hw : ContDiffAt ℝ ∞ (fun z : Source (G := G) (r := r) M s₀ C => z.2.2.2 i a t) z := by fun_prop
    exact hw.mul (hentry i a t _ (hT k))

theorem movingMaterialSchurDomain_center (O : Set S) (h₀ : s₀ ∈ O) (Λ : SchurNormalArray G r) :
    (s₀,jointOrigin W₀ C u Λ) ∈ movingMaterialSchurDomain M s₀ hM C u O := by
  refine ⟨h₀,mem_iInter.mpr fun i => ?_⟩
  change schurFramePivot ((kernelForm W₀ C).flip (u i))
    (((movingHeldRows M s₀ hM s₀).comp
      ((cubicKernelCoordinatesEquiv _).symm (cubicKernelCoordinatesEquiv _ C.ker.subtype))).flip
      ((cubicKernelCoordinatesEquiv X).symm (cubicKernelCoordinatesEquiv X (u i))))
  rw [movingHeldRows_self,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact schurFramePivot_self _

/-- The full derivative on mark, ordered frame, all axes and all
witnesses contains the original fixed-mark Jacobian range. Applying
the implicit function theorem thus costs the material mark exactly
once even when the actual held rows and tested plane both vary. -/
theorem movingMaterialSchur_zero_chart
    (O : Set S) (ho : IsOpen O) (h₀ : s₀ ∈ O) (hm : ContDiffOn ℝ ∞ M O)
    (hs : ContDiffOn ℝ ∞ test O) (htest : test s₀ = P.subtypeL)
    (hsym : ∀ q : W₀, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hL : LinearIndependent ℝ (schurMarkedLeft W₀ C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => ((materialCubicHeld (M s₀)).subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (hW : finrank ℝ W₀ = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hur : ∀ i, u i ∉ rightAt W₀ C (u i)) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W₀ v w) ≤ J)
    (Λ : SchurNormalArray G r) (hne : ∀ i, Λ i ≠ 0)
    (hz : movingMaterialSchurResidual M s₀ hM P test C u L R (s₀,jointOrigin W₀ C u Λ) = 0) :
    ∃ (N : Set (Source (G := G) (r := r) M s₀ C)) (m : ℕ) (U : Set (RealChartSpace m))
        (γ : RealChartSpace m → Source (G := G) (r := r) M s₀ C),
      IsOpen N ∧ (s₀,jointOrigin W₀ C u Λ) ∈ N ∧ IsOpen U ∧ ContDiffOn ℝ ∞ γ U ∧
      m+G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ S+finrank ℝ (Shape M s₀ C)+G*finrank ℝ X ∧
      N ∩ (movingMaterialSchurResidual M s₀ hM P test C u L R) ⁻¹' {0} ⊆ γ '' U := by
  let f := movingMaterialSchurResidual M s₀ hM P test C u L R
  let c := jointOrigin W₀ C u Λ
  let inc : Joint (G := G) (r := r) M s₀ C → Source (G := G) (r := r) M s₀ C := fun z => (s₀,z)
  have hinc : DifferentiableAt ℝ inc c := (differentiableAt_const s₀).prodMk differentiableAt_id
  have hD := movingMaterialSchurDomain_open (r := r) M s₀ hM C u O ho hm
  have hc := movingMaterialSchurDomain_center M s₀ hM C u O h₀ Λ
  have hf := movingMaterialSchurResidual_smooth M s₀ hM P test C u L R O ho hm hs
  have hdiff := (hf.contDiffAt (hD.mem_nhds hc)).differentiableAt (by simp)
  have he : f ∘ inc = movingJointSchurEquations W₀ C P u L R :=
    funext (movingMaterialSchurResidual_fixed M s₀ hM P test C u L R htest)
  have hr := movingJointSchur_rank W₀ C P u L R Λ hsym hL hR hW hn hur hne J hdouble
  have hc' : fderiv ℝ (f ∘ inc) c = (fderiv ℝ f (s₀,c)).comp (fderiv ℝ inc c) :=
    fderiv_comp c hdiff hinc
  rw [← he] at hr
  change G*r*r+G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (fderiv ℝ (f ∘ inc) c).range at hr
  rw [hc'] at hr
  have hd : G*r*r+G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ (fderiv ℝ f (s₀,c)).range :=
    hr.trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  obtain ⟨N,m,U,γ,hN,hcN,_,hU,hγ,hcost,hcover,_⟩ :=
    exists_actual_rank_zero_chart _ hD f hf (s₀,c) hc hz
  have hdim : finrank ℝ (Source (G := G) (r := r) M s₀ C) =
      finrank ℝ S + (finrank ℝ (Shape M s₀ C) + (G*finrank ℝ X+G*r*r)) := by
    change finrank ℝ (S × (CubicKernelCoordinates (Shape M s₀ C) ×
      ((Fin G → CubicKernelCoordinates X) × (Fin G → Matrix (Fin r) (Fin r) ℝ)))) = _
    simp only [CubicKernelCoordinates,Module.finrank_prod,Module.finrank_pi_fintype,
      finrank_euclideanSpace_fin,Module.finrank_matrix,Module.finrank_self,mul_one,
      Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_assoc]
  rw [hdim] at hcost
  have hbound : m + (G*r*r + G*(finrank ℝ P - (J + G*r + 1))) ≤
      finrank ℝ S + (finrank ℝ (Shape M s₀ C) + (G*finrank ℝ X + G*r*r)) :=
    (Nat.add_le_add_left hd m).trans_eq hcost
  exact ⟨N,m,U,γ,hN,hcN,hU,hγ,by omega,hcover⟩

def materialFrameAtMark (s : S) (T : Shape M s₀ C) : C.ker →ₗ[ℝ] materialCubicHeld (M s) :=
  (materialCubicRow (M s)).comp ((materialCubicRowEquiv (M s₀) hM).symm.toLinearMap.comp T)

private def markFrameData (s : S) (T : Shape M s₀ C) (v : Fin G → X) (Λ : SchurNormalArray G r) :
    Source (G := G) (r := r) M s₀ C :=
  (s,cubicKernelCoordinatesEquiv _ T,(fun i => cubicKernelCoordinatesEquiv X (v i)),Λ)

private theorem materialAt_input (s : S) (T : Shape M s₀ C) (v : Fin G → X) (Λ : SchurNormalArray G r)
    (x : X) : materialAt M s₀ hM C (markFrameData M s₀ C s T v Λ) x =
      framedSchurForm (materialCubicHeld (M s)) (materialFrameAtMark M s₀ hM C s T) x := by
  unfold materialAt markedShape markFrameData
  simp only [LinearEquiv.symm_apply_apply] <;> rfl

private theorem markedAxis_input (s : S) (T : Shape M s₀ C) (v : Fin G → X) (Λ : SchurNormalArray G r)
    (i : Fin G) : markedAxis M s₀ C (markFrameData M s₀ C s T v Λ) i = v i :=
  (cubicKernelCoordinatesEquiv X).symm_apply_apply _

/-- A true failure at a changed mark provides normalized witnesses for
the jointly varying equations. The failure is tested on the range of
the real angular test map at that mark and on both of its true kernels. -/
theorem movingMaterial_failure_solves (s : S) (T : Shape M s₀ C) (v : Fin G → X)
    (hsym : ∀ q : materialCubicHeld (M s), ∀ x y : X,
      (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hp : ∀ i, schurFramePivot ((kernelForm W₀ C).flip (u i))
      (framedSchurForm _ (materialFrameAtMark M s₀ hM C s T) (v i)))
    (hl : ∀ i, finrank ℝ (framedSchurForm _ (materialFrameAtMark M s₀ hM C s T) (v i)).ker =
      finrank ℝ (leftAt W₀ C (u i)))
    (hr : ∀ i, finrank ℝ (framedSchurForm _ (materialFrameAtMark M s₀ hM C s T) (v i)).flip.ker =
      finrank ℝ (rightAt W₀ C (u i)))
    (hbad : ∀ i, ¬ Function.Surjective (framedSchurNormal _ (test s).range
      (materialFrameAtMark M s₀ hM C s T) (v i))) :
    ∃ Λ ∈ normalizedSchurWitnesses G r,
      movingMaterialSchurResidual M s₀ hM P test C u L R (markFrameData M s₀ C s T v Λ) = 0 := by
  let T' := materialFrameAtMark M s₀ hM C s T
  let Q := fun i => (kernelForm W₀ C).flip (u i)
  let F := fun i => framedSchurForm (materialCubicHeld (M s)) T' (v i)
  let l := fun i => algebraicSchurKernelEquiv (Q i) (F i) (hp i) (hl i)
  let k := fun i => algebraicSchurKernelEquiv (Q i).flip (F i).flip ⟨(hp i).2,(hp i).1⟩ (hr i)
  let A := fun i => (L i).map (l i)
  let B := fun i => (R i).map (k i)
  choose Λ hn hΛ using fun i => framedSchurFailure_equation (materialCubicHeld (M s)) (test s).range
    T' (v i) (A i) (B i) hsym (hbad i)
  let Z := fun i => ‖Λ i‖⁻¹ • Λ i
  refine ⟨Z,normalizeSchurWitnesses_mem Λ hn,?_⟩
  have hval (i : Fin G) (a t : Fin r) (D : C.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ) :
      continuedSchurFrameReading (Q i) (F i) D (L i a) (R i t) = D (A i a) (B i t) :=
    continuedSchurFrameReading_at_equal_rank _ _ _ (hp i) (hl i) (hr i) _ _
  apply Prod.ext
  · ext i a t
    let z := markFrameData M s₀ C s T v Z
    change continuedSchurFrameReading (Q i)
      (materialAt M s₀ hM C z (markedAxis M s₀ C z i))
      (materialAt M s₀ hM C z (markedAxis M s₀ C z i)) (L i a) (R i t) = 0
    simp only [z,markedAxis_input,materialAt_input]
    exact (hval i a t (F i)).trans (DFunLike.congr_fun (A i a).property (B i t : X))
  · ext i k₀
    let z := markFrameData M s₀ C s T v Z
    let x := test s (finBasis ℝ P k₀)
    let p : (test s).range := ⟨x,finBasis ℝ P k₀,rfl⟩
    change (∑ a, ∑ t, Z i a t * continuedSchurFrameReading (Q i)
      (materialAt M s₀ hM C z (markedAxis M s₀ C z i)) (materialAt M s₀ hM C z x) (L i a) (R i t)) = 0
    simp only [z,markedAxis_input,materialAt_input]
    calc
      _ = ∑ a, ∑ t, ‖Λ i‖⁻¹ * (Λ i a t * (T' (A i a) : LinearMap.BilinForm ℝ X) p (B i t)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro t _
        rw [hval]
        exact mul_assoc _ _ _
      _ = _ := by simp only [← Finset.mul_sum,hΛ i p,mul_zero]

abbrev MovingMaterialFrameBase :=
  S × (CubicKernelCoordinates (Shape M s₀ C) × (Fin G → CubicKernelCoordinates X))

private def baseMaterialData (s : S) (T : Shape M s₀ C) (v : Fin G → X) :
    MovingMaterialFrameBase (G := G) M s₀ C := (s,cubicKernelCoordinatesEquiv _ T,fun i => cubicKernelCoordinatesEquiv X (v i))

/-- A single mark/frame/directions neighborhood covers every equal-rank
true failure of the moving material, after projecting the compact
family of simultaneous witnesses. The mark survives as a coordinate
of each projected chart. -/
theorem movingMaterialSchur_projected_charts
    (O : Set S) (ho : IsOpen O) (h₀ : s₀ ∈ O) (hm : ContDiffOn ℝ ∞ M O)
    (hs : ContDiffOn ℝ ∞ test O) (htest : test s₀ = P.subtypeL)
    (hsym : ∀ q : W₀, ∀ x y : X, (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x)
    (hL : LinearIndependent ℝ (schurMarkedLeft W₀ C u L))
    (hR : LinearIndependent ℝ (fun k : Fin G × Fin r => ((materialCubicHeld (M s₀)).subtype.flip (u k.1)).flip (R k.1 k.2 : X)))
    (hW : finrank ℝ W₀ = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hur : ∀ i, u i ∉ rightAt W₀ C (u i)) (J : ℕ)
    (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] → finrank ℝ (schurDoubleStressKernel W₀ v w) ≤ J) :
    ∃ (A : Set (MovingMaterialFrameBase (G := G) M s₀ C)) (I : Type) (_ : Countable I)
      (m : I → ℕ) (U : ∀ i, Set (RealChartSpace (m i)))
      (γ : ∀ i, RealChartSpace (m i) → MovingMaterialFrameBase (G := G) M s₀ C),
      IsOpen A ∧ baseMaterialData M s₀ C s₀ C.ker.subtype u ∈ A ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (γ i) (U i) ∧
        m i+G*(finrank ℝ P-(J+G*r+1)) ≤ finrank ℝ S+finrank ℝ (Shape M s₀ C)+G*finrank ℝ X) ∧
      ∀ (s : S) (T : Shape M s₀ C) (v : Fin G → X), baseMaterialData M s₀ C s T v ∈ A →
        (∀ q : materialCubicHeld (M s), ∀ x y : X,
          (q : LinearMap.BilinForm ℝ X) x y = (q : LinearMap.BilinForm ℝ X) y x) →
        (∀ i, finrank ℝ (framedSchurForm _ (materialFrameAtMark M s₀ hM C s T) (v i)).ker =
          finrank ℝ (leftAt W₀ C (u i))) →
        (∀ i, finrank ℝ (framedSchurForm _ (materialFrameAtMark M s₀ hM C s T) (v i)).flip.ker =
          finrank ℝ (rightAt W₀ C (u i))) →
        (∀ i, ¬ Function.Surjective (framedSchurNormal _ (test s).range (materialFrameAtMark M s₀ hM C s T) (v i))) →
        baseMaterialData M s₀ C s T v ∈ ⋃ i, γ i '' U i := by
  classical
  let Base := MovingMaterialFrameBase (G := G) M s₀ C
  let H := SchurNormalArray G r
  let Axes := Fin G → CubicKernelCoordinates X
  let ShapeC := CubicKernelCoordinates (Shape M s₀ C)
  let e := (ContinuousLinearEquiv.prodAssoc ℝ S (ShapeC × Axes) H).trans
    ((ContinuousLinearEquiv.refl ℝ S).prodCongr (ContinuousLinearEquiv.prodAssoc ℝ ShapeC Axes H))
  let center := baseMaterialData M s₀ C s₀ C.ker.subtype u
  let D := e ⁻¹' movingMaterialSchurDomain (r := r) M s₀ hM C u O
  let f := movingMaterialSchurResidual M s₀ hM P test C u L R ∘ e
  let cost := G*(finrank ℝ P-(J+G*r+1))
  let budget := finrank ℝ S+finrank ℝ (Shape M s₀ C)+G*finrank ℝ X
  have hD : IsOpen D := (movingMaterialSchurDomain_open M s₀ hM C u O ho hm).preimage e.continuous
  have hc (Λ : H) : (center,Λ) ∈ D := movingMaterialSchurDomain_center M s₀ hM C u O h₀ Λ
  have hf : ContinuousOn f D := (movingMaterialSchurResidual_smooth M s₀ hM P test C u L R O ho hm hs).continuousOn.comp
    e.continuous.continuousOn (fun _ h => h)
  have hlocal (Λ : H) (hΛ : Λ ∈ normalizedSchurWitnesses G r) (hz : f (center,Λ) = 0) :
      ∃ (N : Set (Base × H)) (m : ℕ) (U : Set (RealChartSpace m)) (γ : RealChartSpace m → Base × H),
        IsOpen N ∧ (center,Λ) ∈ N ∧ IsOpen U ∧ ContDiffOn ℝ ∞ γ U ∧
        m+cost ≤ budget ∧ N ∩ f ⁻¹' {0} ⊆ γ '' U := by
    obtain ⟨V,m,U,g,hV,hcV,hU,hg,hcost,hcover⟩ :=
      movingMaterialSchur_zero_chart M s₀ hM P test C u L R O ho h₀ hm hs htest hsym hL hR hW hn hur J hdouble
        Λ (normalizedSchurWitnesses_ne_zero hΛ) hz
    refine ⟨e ⁻¹' V,m,U,e.symm ∘ g,hV.preimage e.continuous,hcV,hU,e.symm.contDiff.comp_contDiffOn hg,hcost,?_⟩
    intro z hz
    obtain ⟨t,ht,he⟩ := hcover (show e z ∈ V ∩ (movingMaterialSchurResidual M s₀ hM P test C u L R) ⁻¹' {0}
      from ⟨hz.1,hz.2⟩)
    exact ⟨t,ht,(congrArg e.symm he).trans (e.symm_apply_apply _)⟩
  obtain ⟨A,I,m,U,g,hA,hcA,hI,hg,hcover⟩ := compact_witness_projected_charts center
    (normalizedSchurWitnesses G r) (normalizedSchurWitnesses_compact G r) D hD
    (fun Λ _ => hc Λ) f hf cost budget hlocal
  let δ : Base → Base × H := fun z => (z,0)
  have hδ : Continuous δ := continuous_id.prodMk continuous_const
  refine ⟨A ∩ δ ⁻¹' D,I,hI.to_subtype,m,U,g,hA.inter (hD.preimage hδ),⟨hcA,hc 0⟩,hg,?_⟩
  intro s T v hz hsym' hl hr hbad
  have hp (i : Fin G) : schurFramePivot ((kernelForm W₀ C).flip (u i))
      (framedSchurForm _ (materialFrameAtMark M s₀ hM C s T) (v i)) := by
    have hh := mem_iInter.mp hz.2.2 i
    change schurFramePivot ((kernelForm W₀ C).flip (u i)) (materialAt M s₀ hM C (markFrameData M s₀ C s T v 0)
      (markedAxis M s₀ C (markFrameData M s₀ C s T v 0) i)) at hh
    simpa only [markedAxis_input,materialAt_input] using hh
  obtain ⟨Λ,hΛ,hzero⟩ := movingMaterial_failure_solves M s₀ hM P test C u L R s T v hsym' hp hl hr hbad
  exact hcover _ hz.1 ⟨Λ,hΛ,hzero⟩

end Material

end CriticalEmbedding.SignedPencils.P03
