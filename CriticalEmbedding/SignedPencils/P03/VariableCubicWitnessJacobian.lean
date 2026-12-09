import CriticalEmbedding.SignedPencils.P03.VariableCubicFrameAxes
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The four-block cubic Jacobian at varying axes and projective witnesses

The equations are evaluated from the common held stresses. A moving
basis parametrizes all left-row vectors at each direction. With the
axes and the four witnesses fixed, a frozen variation has a unique
coordinate lift into this full row model. The restriction of the actual
Jacobian to these variations is the direct sum of the four score maps.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology SignedPencilScratch
open scoped ContDiff

section ParameterCalculus

variable {Z V Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An exact affine restriction of a differentiable equation identifies
the corresponding block of its full derivative at the same point. -/
private theorem derivative_comp_of_affine_slice (f : Z → Y) (z : Z)
    (i : V →L[ℝ] Z) (A : V →L[ℝ] Y) (hf : DifferentiableAt ℝ f z)
    (h : ∀ v, f (z + i v) = f z + A v) :
    (fderiv ℝ f z).comp i = A := by
  have h₁ : HasFDerivAt (fun v : V => z + i v) i 0 :=
    (hasFDerivAt_const_add_iff z).2 i.hasFDerivAt
  have h₂ : HasFDerivAt f (fderiv ℝ f z) (z+i 0) := by
    simpa only [map_zero,add_zero] using hf.hasFDerivAt
  have h₃ : HasFDerivAt (fun v : V => f (z+i v)) ((fderiv ℝ f z).comp i) 0 := h₂.comp 0 h₁
  have h₄ : HasFDerivAt (fun v : V => f z+A v) A 0 :=
    (hasFDerivAt_const_add_iff (f z)).2 A.hasFDerivAt
  rw [funext h] at h₃
  exact h₃.unique h₄

end ParameterCalculus

section Readings

variable {X S J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)

private local instance varCubicWitJacWAddCommGroup1 : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

abbrev RealCubicWitnessCLM (r : ℕ) :=
  ((Fin 2 × Fin r) → ℝ) →L[ℝ] (Fin r → ℝ)

/-- An original stress is read at the actual label and actual moving
right vector. Both variable arguments are represented in normed coordinates. -/
private def heldMixedCoordinateCLM (x : X) :
    CubicKernelCoordinates W →L[ℝ] RealRowCoordinates X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (((W.subtype.flip x) ((cubicKernelCoordinatesEquiv W).symm w)).comp
          (realRowCoordinates X).symm.toLinearMap).toContinuousLinearMap
      map_add' := fun v w => by ext y; simp
      map_smul' := fun t w => by ext y; simp }

private def heldSquareCoordinateCLM (β : J → P) (mask : J → ℝ) (j : J) :
    CubicKernelCoordinates W →L[ℝ] ℝ :=
  ((heldCubicSquare W P β mask j).comp (cubicKernelCoordinatesEquiv W).symm.toLinearMap).toContinuousLinearMap

abbrev FourFullLeftRowCoordinates (r : ℕ) (a : Fin 4 → ℕ) :=
  (i : Fin 4) → Fin r → Fin (a i) → ℝ

/-- The coefficients synthesize all left vectors in the moving unfrozen
row frame. No frozen rows are chosen independently of this frame. -/
def fourMovingLeftCoordinates {r : ℕ} {a : Fin 4 → ℕ}
    (frame : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (s : S) (x : FourFullLeftRowCoordinates r a) (i : Fin 4) (l : Fin r) :
    CubicKernelCoordinates W :=
  ∑ j, x i l j • frame i s j

def fourMovingLeftRows {r : ℕ} {a : Fin 4 → ℕ}
    (frame : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (s : S) (x : FourFullLeftRowCoordinates r a) (i : Fin 4) (l : Fin r) : W :=
  (cubicKernelCoordinatesEquiv W).symm (fourMovingLeftCoordinates W frame s x i l)

/-- The same normalized projective witness is applied to every label at
its direction, and the same row is used on the square and mixed sides. -/
def fourMovingCubicEquations {r : ℕ} {a : Fin 4 → ℕ}
    (β : J → P) (mask : J → ℝ)
    (frame : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (right : S → Fin 4 → Fin 2 → X) (witness : S → Fin 4 → RealCubicWitnessCLM r)
    (z : S × FourFullLeftRowCoordinates r a) (i : Fin 4) : J → ℝ :=
  cubicWitnessReadout W P β mask (right z.1 i) (witness z.1 i).toLinearMap
    (fourMovingLeftRows W frame z.1 z.2 i)

theorem fourMovingCubicEquations_smooth {r : ℕ} {a : Fin 4 → ℕ}
    (β : J → P) (mask : J → ℝ)
    (frame : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (right : S → Fin 4 → Fin 2 → X) (witness : S → Fin 4 → RealCubicWitnessCLM r)
    (U : Set S)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s => frame i s j) U)
    (hb : ∀ i ν, ContDiffOn ℝ ∞ (fun s => realRowCoordinates X (right s i ν)) U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (fun s => witness s i) U) :
    ContDiffOn ℝ ∞ (fourMovingCubicEquations W P β mask frame right witness) (U ×ˢ univ) := by
  let Z := S × FourFullLeftRowCoordinates r a
  let V : Set Z := U ×ˢ univ
  have hfst : MapsTo (Prod.fst : Z → S) V U := fun _ hz => hz.1
  have hsnd : ContDiff ℝ ∞
      (Prod.snd : S × FourFullLeftRowCoordinates r a → FourFullLeftRowCoordinates r a) := contDiff_snd
  have hQ (i l) : ContDiffOn ℝ ∞ (fun z : Z => fourMovingLeftCoordinates W frame z.1 z.2 i l) V := by
    apply ContDiffOn.sum
    intro j _
    have hcoord := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hsnd i) l) j
    exact hcoord.contDiffOn.smul ((hf i j).comp contDiff_fst.contDiffOn hfst)
  have hmixed (i : Fin 4) (j : J) : ContDiffOn ℝ ∞
      (fun z : Z => mixedCubicScores W P (fourMovingLeftRows W frame z.1 z.2 i) (right z.1 i) (β j)) V := by
    apply contDiffOn_pi.mpr
    intro k
    let T := heldMixedCoordinateCLM W (β j : X)
    have h := (T.contDiff.comp_contDiffOn (hQ i k.2)).clm_apply
      ((hb i k.1).comp contDiff_fst.contDiffOn hfst)
    have he (z : Z) : T (fourMovingLeftCoordinates W frame z.1 z.2 i k.2)
        (realRowCoordinates X (right z.1 i k.1)) =
      mixedCubicScores W P (fourMovingLeftRows W frame z.1 z.2 i) (right z.1 i) (β j) k := by
      change (fourMovingLeftRows W frame z.1 z.2 i k.2 : LinearMap.BilinForm ℝ X) (β j)
        ((realRowCoordinates X).symm (realRowCoordinates X (right z.1 i k.1))) = _
      rw [LinearEquiv.symm_apply_apply] <;> rfl
    exact (funext he) ▸ h
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun z : S × FourFullLeftRowCoordinates r a =>
    ∑ l : Fin r, witness z.1 i (mixedCubicScores W P (fourMovingLeftRows W frame z.1 z.2 i)
      (right z.1 i) (β j)) l * heldCubicSquare W P β mask j (fourMovingLeftRows W frame z.1 z.2 i l)) V
  apply ContDiffOn.sum
  intro l _
  have hwt := ((hw i).comp contDiff_fst.contDiffOn hfst).clm_apply (hmixed i j)
  have hwl := (contDiffOn_pi.mp hwt) l
  exact hwl.mul ((heldSquareCoordinateCLM W P β mask j).contDiff.comp_contDiffOn (hQ i l))

end Readings

section JointDerivative

variable {X S J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    {r : ℕ} {a : Fin 4 → ℕ}
    (β : J → P) (mask : J → ℝ)

private local instance varCubicWitJacWAddCommGroup2 : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
private local instance varCubicWitJacHAddCommGroup1 (H : Submodule ℝ W) : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℝ

variable (frame : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)

private theorem fourMovingLeftRows_add (s : S) (x y : FourFullLeftRowCoordinates r a)
    (i : Fin 4) (l : Fin r) :
    fourMovingLeftRows W frame s (x+y) i l =
    fourMovingLeftRows W frame s x i l + fourMovingLeftRows W frame s y i l := by
  simp only [fourMovingLeftRows,fourMovingLeftCoordinates,Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add]

/-- At each base point the frozen row space is included in the entire
unfrozen space. Taking the coefficients in the actual unfrozen basis
lifts every simultaneous variation to the fixed row coordinate model. -/
private def fourFrozenRowCoordinates (A V : Fin 4 → Submodule ℝ W)
    (hV : ∀ i, V i ≤ A i) (B : (i : Fin 4) → Basis (Fin (a i)) ℝ (A i)) :
    ((i : Fin 4) → Fin r → V i) →ₗ[ℝ] FourFullLeftRowCoordinates r a :=
  LinearMap.pi fun i =>
    let atDirection : ((k : Fin 4) → Fin r → V k) →ₗ[ℝ] (Fin r → V i) := LinearMap.proj i
    LinearMap.pi fun l =>
      let atRow : (Fin r → V i) →ₗ[ℝ] V i := LinearMap.proj l
      (B i).equivFun.toLinearMap.comp ((Submodule.inclusion (hV i)).comp (atRow.comp atDirection))

private theorem fourFrozenRowCoordinates_recovers (s : S) (A V : Fin 4 → Submodule ℝ W)
    (hV : ∀ i, V i ≤ A i) (B : (i : Fin 4) → Basis (Fin (a i)) ℝ (A i))
    (hB : ∀ i j, (B i j : W) = (cubicKernelCoordinatesEquiv W).symm (frame i s j))
    (x : (i : Fin 4) → Fin r → V i) (i : Fin 4) (l : Fin r) :
    fourMovingLeftRows W frame s (fourFrozenRowCoordinates W A V hV B x) i l = (x i l : W) := by
  let y : A i := Submodule.inclusion (hV i) (x i l)
  have he := congrArg (A i).subtype ((B i).sum_repr y)
  change (cubicKernelCoordinatesEquiv W).symm
      (∑ j, (B i).equivFun y j • frame i s j) = (y : W)
  rw [map_sum]
  simp only [map_smul,← hB,Basis.equivFun_apply]
  simp only [map_sum,map_smul] at he
  simpa only [Submodule.subtype_apply] using he

private def fourCubicBlock {V : Fin 4 → Submodule ℝ W}
    (L : ∀ i, (Fin r → V i) →ₗ[ℝ] (J → ℝ)) :
    ((i : Fin 4) → Fin r → V i) →ₗ[ℝ] (Fin 4 → J → ℝ) :=
  LinearMap.pi fun i => (L i).comp (LinearMap.proj i)

private theorem fourCubicBlock_finrank {V : Fin 4 → Submodule ℝ W}
    (L : ∀ i, (Fin r → V i) →ₗ[ℝ] (J → ℝ)) :
    (∑ i, finrank ℝ (L i).range) ≤ finrank ℝ (fourCubicBlock W L).range := by
  classical
  let Y := (i : Fin 4) → (L i).range
  let j : Y →ₗ[ℝ] (Fin 4 → J → ℝ) := LinearMap.pi fun i => (L i).range.subtype.comp (LinearMap.proj i)
  have hj : Function.Injective j := fun x y h => funext fun i => Subtype.ext (congrFun h i)
  have hs : j.range ≤ (fourCubicBlock W L).range := by
    rintro _ ⟨v,rfl⟩
    choose x hx using fun i => (v i).property
    exact ⟨x,funext hx⟩
  have hdim : finrank ℝ Y = ∑ i, finrank ℝ (L i).range := by
    simp only [Y,Module.finrank_pi_fintype]
  rw [← hdim,(LinearEquiv.ofInjective j hj).finrank_eq]
  exact Submodule.finrank_mono hs

/-- The full derivative at one actual parameter contains all four frozen
row variations independently. The rank lower bound comes from the
discrete erasure and general position estimates for the original labels. -/
theorem fourMovingCubicEquations_derivative_rank
    (right : S → Fin 4 → Fin r → X) (pick : Fin 2 ↪ Fin r)
    (witness : S → Fin 4 → RealCubicWitnessCLM r)
    (z : S × FourFullLeftRowCoordinates r a) (X₀ : Submodule ℝ W) (u : Fin 4 → X)
    (B : (i : Fin 4) → Basis (Fin (a i)) ℝ (X₀ ⊓ (W.subtype.flip (u i)).ker : Submodule ℝ W))
    (hB : ∀ i j, (B i j : W) = (cubicKernelCoordinatesEquiv W).symm (frame i z.1 j))
    (hschur : ∀ i, Function.Surjective
      (restrictedCubicSchur W P (fourMovingLeftRows W frame z.1 z.2 i) (right z.1 i)))
    (hΛ : ∀ i, (witness z.1 i).toLinearMap ≠ 0) (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤)
    (hdiff : DifferentiableAt ℝ (fourMovingCubicEquations W P β mask frame
      (fun s i => right s i ∘ pick) witness) z) :
    (∑ i, finrank ℝ (frozenCubicRows W P X₀ (u i) (right z.1 i ∘ pick))) ≤
      finrank ℝ (fderiv ℝ (fourMovingCubicEquations W P β mask frame
        (fun s i => right s i ∘ pick) witness) z).range := by
  classical
  let F := fourMovingCubicEquations W P β mask frame (fun s i => right s i ∘ pick) witness
  let A (i : Fin 4) : Submodule ℝ W := X₀ ⊓ (W.subtype.flip (u i)).ker
  let b (i : Fin 4) := right z.1 i ∘ pick
  let V (i : Fin 4) := frozenCubicRows W P X₀ (u i) (b i)
  let Q := fourMovingLeftRows W frame z.1 z.2
  let L (i : Fin 4) := cubicWitnessVariation W P β mask (V i)
    (fun j => witness z.1 i (mixedCubicScores W P (Q i) (b i) (β j)))
  have he (i : Fin 4) := fixed_cubic_witness_codimension W P β mask X₀ (u i) (right z.1 i)
    pick (Q i) (hschur i) (witness z.1 i).toLinearMap (hΛ i) p e hgeneral hbudget herase
  have hr (i : Fin 4) : finrank ℝ (V i) ≤ finrank ℝ (L i).range := by
    have h := (he i).1
    change finrank ℝ (V i) + finrank ℝ (L i).ker ≤ finrank ℝ (Fin r → V i) at h
    have hnull := (L i).finrank_range_add_finrank_ker
    omega
  let E := (i : Fin 4) → Fin r → V i
  let eV := realRowCoordinates E
  have hv (i : Fin 4) : V i ≤ A i := inf_le_left
  let encode := fourFrozenRowCoordinates (r := r) W A V hv B
  let inc : RealRowCoordinates E →L[ℝ] (S × FourFullLeftRowCoordinates r a) :=
    (ContinuousLinearMap.inr ℝ S (FourFullLeftRowCoordinates r a)).comp
      ((encode.comp eV.symm.toLinearMap).toContinuousLinearMap)
  let Lall := fourCubicBlock W L
  let Lc := (Lall.comp eV.symm.toLinearMap).toContinuousLinearMap
  have hslice (v : RealRowCoordinates E) : F (z+inc v) = F z + Lc v := by
    let x := eV.symm v
    have hx : z+inc v = (z.1,z.2+encode x) := Prod.ext (add_zero _) rfl
    rw [hx]
    funext i
    have hrows : fourMovingLeftRows W frame z.1 (z.2+encode x) i =
        fun l => Q i l + (x i l : W) := by
      funext l
      rw [fourMovingLeftRows_add,fourFrozenRowCoordinates_recovers W frame z.1 A V hv B hB]
    change cubicWitnessReadout W P β mask (b i) (witness z.1 i).toLinearMap
      (fourMovingLeftRows W frame z.1 (z.2+encode x) i) =
        cubicWitnessReadout W P β mask (b i) (witness z.1 i).toLinearMap (Q i) + L i (x i)
    rw [hrows]
    exact (he i).2 (x i)
  have hcomp := derivative_comp_of_affine_slice F z inc Lc hdiff hslice
  have hsub : Lall.range ≤ (fderiv ℝ F z).range := by
    rintro _ ⟨v,rfl⟩
    refine ⟨inc (eV v),?_⟩
    calc
      _ = Lc (eV v) := DFunLike.congr_fun hcomp (eV v)
      _ = _ := congrArg Lall (eV.symm_apply_apply v)
  exact (Finset.sum_le_sum (fun i _ => hr i)).trans
    ((fourCubicBlock_finrank W L).trans (Submodule.finrank_mono hsub))

end JointDerivative

section Projective

variable {S X J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X) {r : ℕ}
    (β : J → P) (mask : J → ℝ)

private local instance varCubicWitJacWAddCommGroup3 : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Four independent normalizations of the four matrix witnesses on the
common left-row model. Each has its exact projective dimension. -/
abbrev ProjectiveCubicWitnessCoords (piv : Fin 4 → CubicWitnessPivot (RealWitnessSpace r) ℝ) :=
  (i : Fin 4) → ScalarRowCoordinates (piv i).read.ker ℝ

def projectiveCubicWitnessCLM (piv : CubicWitnessPivot (RealWitnessSpace r) ℝ)
    (t : ScalarRowCoordinates piv.read.ker ℝ) : RealCubicWitnessCLM r :=
  (piv.chartFromCoordinates t).toContinuousLinearMap

theorem projectiveCubicWitnessCLM_smooth (piv : CubicWitnessPivot (RealWitnessSpace r) ℝ) :
    ContDiff ℝ ∞ (projectiveCubicWitnessCLM piv) := by
  let L : ScalarRowCoordinates piv.read.ker ℝ →L[ℝ] RealCubicWitnessCLM r :=
    ((LinearMap.toContinuousLinearMap : RealWitnessSpace r ≃ₗ[ℝ] RealCubicWitnessCLM r).toLinearMap.comp
      (piv.read.ker.subtype.comp (scalarRowCoordinates piv.read.ker ℝ).symm.toLinearMap)).toContinuousLinearMap
  have he : projectiveCubicWitnessCLM piv = fun t => piv.center.toContinuousLinearMap + L t := by
    funext t
    exact map_add (LinearMap.toContinuousLinearMap : RealWitnessSpace r ≃ₗ[ℝ] RealCubicWitnessCLM r) _ _
  rw [he]
  exact contDiff_const.add L.contDiff

theorem projectiveCubicWitnessCLM_ne_zero (piv : CubicWitnessPivot (RealWitnessSpace r) ℝ)
    (t : ScalarRowCoordinates piv.read.ker ℝ) : (projectiveCubicWitnessCLM piv t).toLinearMap ≠ 0 := by
  intro h
  have he : piv.read (piv.chartFromCoordinates t) = 1 := piv.chart_read _
  change piv.chartFromCoordinates t = 0 at h
  rw [h,map_zero] at he
  exact zero_ne_one he

theorem fourProjectiveCubicWitness_dimension (piv : Fin 4 → CubicWitnessPivot (RealWitnessSpace r) ℝ) :
    finrank ℝ (ProjectiveCubicWitnessCoords piv) + 4 = 4*(2*r*r) := by
  have he (i : Fin 4) : finrank ℝ (ScalarRowCoordinates (piv i).read.ker ℝ) + 1 = 2*r*r := by
    rw [← (scalarRowCoordinates (piv i).read.ker ℝ).finrank_eq]
    exact (piv i).finrank_kernel_add_one.trans (realWitnessSpace_finrank r)
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 4))) rfl (fun i _ => he i)
  change finrank ℝ ((i : Fin 4) → ScalarRowCoordinates (piv i).read.ker ℝ) + 4 = _
  rw [Module.finrank_pi_fintype]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,mul_one] using hs

/-- At an actual defective tuple the witnesses in normalized coordinates
are elected from the original columns, with all four equations still
zero and the original rows unchanged. -/
theorem four_bad_tables_have_normalized_witnesses
    (b : Fin 4 → Fin 2 → X) (Q : Fin 4 → Fin r → W)
    (hbad : ∀ i, span ℝ (range (stressCubicColumn W P β mask (b i) (Q i))) ≠ ⊤) :
    ∃ (j : Fin 4 → Fin (finrank ℝ (RealWitnessSpace r)))
      (t : ProjectiveCubicWitnessCoords (fun i => realCoordinatePivot (H := RealWitnessSpace r) (j i))),
      ∀ i, cubicWitnessReadout W P β mask (b i)
        (projectiveCubicWitnessCLM (realCoordinatePivot (j i)) (t i)).toLinearMap (Q i) = 0 := by
  classical
  choose Λ hΛ hz using fun i => exists_matrixWitness_of_bad_stressCubicColumn W P β mask (b i) (Q i) (hbad i)
  have hn (i : Fin 4) : ∃ j, (realCoordinatePivot (H := RealWitnessSpace r) j).read (Λ i) ≠ 0 := by
    by_contra! h
    apply hΛ i
    apply (realRowCoordinates (RealWitnessSpace r)).injective
    exact funext fun j => (h j).trans (by simp)
  choose j hj using hn
  let piv (i : Fin 4) := realCoordinatePivot (H := RealWitnessSpace r) (j i)
  obtain ⟨t,ht⟩ : ∃ t : ProjectiveCubicWitnessCoords piv,
      ∀ i,(piv i).chartFromCoordinates (t i) = (piv i).normalize (Λ i) := by
    choose v hv _ using fun i => (piv i).chart_unique _ ((piv i).normalize_read _ (hj i))
    exact ⟨fun i => scalarRowCoordinates (piv i).read.ker ℝ (v i),fun i => by
      change (piv i).chart ((scalarRowCoordinates _ ℝ).symm (scalarRowCoordinates _ ℝ (v i))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact hv i⟩
  refine ⟨j,t,?_⟩
  intro i
  funext k
  change (∑ l, (piv i).chartFromCoordinates (t i) (mixedCubicScores W P (Q i) (b i) (β k)) l *
      heldCubicSquare W P β mask k (Q i l)) = 0
  rw [ht]
  simp only [CubicWitnessPivot.normalize,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,
    ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (congrFun (hz i) k)

end Projective

section JointAtlas

universe u
variable {S : Type u} {X J Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype J]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) {r : ℕ} (a : Fin 4 → ℕ)

private local instance varCubicWitJacWAddCommGroup4 : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
private local instance varCubicWitJacHAddCommGroup2 (H : Submodule ℝ W) : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℝ

/-- A sample supplies its genuine full-row frame and Schur surjections.
The dimension in the fee refers to the original frozen subspaces. -/
def eligibleMovingRowSample
    (X₀ : S → Submodule ℝ W) (u : S → Fin 4 → X) (right : S → Fin 4 → Fin r → X)
    (pick : Fin 2 ↪ Fin r)
    (frame : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (d : ℕ) (x : S × FourFullLeftRowCoordinates r a) : Prop :=
  (∃ B : (i : Fin 4) → Basis (Fin (a i)) ℝ (X₀ x.1 ⊓ (W.subtype.flip (u x.1 i)).ker : Submodule ℝ W),
    ∀ i j, (B i j : W) = (cubicKernelCoordinatesEquiv W).symm (frame i x.1 j)) ∧
  (∀ i, Function.Surjective (restrictedCubicSchur W P
    (fourMovingLeftRows W frame x.1 x.2 i) (right x.1 i))) ∧
  d ≤ ∑ i, finrank ℝ (frozenCubicRows W P (X₀ x.1) (u x.1 i) (right x.1 i ∘ pick))

private abbrev FourWitnessPivotIndices (r : ℕ) := Fin 4 → Fin (finrank ℝ (RealWitnessSpace r))

private def cubicCoordinatePivots (k : FourWitnessPivotIndices r) :
    Fin 4 → CubicWitnessPivot (RealWitnessSpace r) ℝ :=
  fun i => realCoordinatePivot (k i)

/-- The four projective witnesses are forgotten by the projection.
Over the same moving axes and unfrozen rows, all eligible bad tables
are covered by countably many real smooth images. Their dimension
includes the common base once and removes the full joint Jacobian fee. -/
theorem moving_four_cubic_bad_row_charts
    (X₀ : S → Submodule ℝ W) (u : S → Fin 4 → X) (right : S → Fin 4 → Fin r → X)
    (pick : Fin 2 ↪ Fin r)
    (frame : (i : Fin 4) → S → Fin (a i) → CubicKernelCoordinates W)
    (U : Set S) (hU : IsOpen U)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s => frame i s j) U)
    (hb : ∀ i j, ContDiffOn ℝ ∞ (fun s => realRowCoordinates X (right s i j)) U)
    (d p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤)
    (projection : S × FourFullLeftRowCoordinates r a → Y)
    (hprojection : ContDiffOn ℝ ∞ projection (U ×ˢ univ)) :
    ∃ (I : Type u) (_ : Countable I) (m : I → ℕ) (V : ∀ i, Set (Fin (m i) → ℝ))
      (g : ∀ i, (Fin (m i) → ℝ) → Y),
      (∀ i, IsOpen (V i) ∧ ContDiffOn ℝ ∞ (g i) (V i) ∧
        m i+d+4 ≤ finrank ℝ S + (∑ i, r*a i) + 4*(2*r*r)) ∧
      ∀ x : S × FourFullLeftRowCoordinates r a, x.1 ∈ U →
        eligibleMovingRowSample W P a X₀ u right pick frame d x →
        (∀ i, span ℝ (range (stressCubicColumn W P β mask (right x.1 i ∘ pick)
          (fourMovingLeftRows W frame x.1 x.2 i))) ≠ ⊤) → ∃ i, projection x ∈ g i '' V i := by
  classical
  let K := FourWitnessPivotIndices r
  let H (k : K) := ProjectiveCubicWitnessCoords (cubicCoordinatePivots k)
  let N := FourFullLeftRowCoordinates r a
  let D (k : K) := (S × H k) × N
  let base (k : K) : Set (S × H k) := U ×ˢ univ
  let A (k : K) : Set (D k) := base k ×ˢ univ
  let axes (k : K) (z : D k) : S × N := (z.1.1,z.2)
  let L (k : K) (b : S × H k) (i : Fin 4) :=
    projectiveCubicWitnessCLM (cubicCoordinatePivots k i) (b.2 i)
  let fr (k : K) := fun (i : Fin 4) (b : S × H k) => frame i b.1
  let b (k : K) := fun (v : S × H k) (i : Fin 4) => right v.1 i ∘ pick
  let F (k : K) := fourMovingCubicEquations W P β mask (fr k) (b k) (L k)
  let Z (k : K) := {v : D k | v ∈ A k ∧
    eligibleMovingRowSample W P a X₀ u right pick frame d (axes k v) ∧ F k v = 0}
  have hA (k : K) : IsOpen (A k) := (hU.prod isOpen_univ).prod isOpen_univ
  have haxes (k : K) : ContDiff ℝ ∞ (axes k) := contDiff_fst.fst.prodMk contDiff_snd
  have hs (k : K) : ContDiffOn ℝ ∞ (F k) (A k) := by
    apply fourMovingCubicEquations_smooth W P β mask (fr k) (b k) (L k) (base k)
    · intro i j
      exact (hf i j).comp contDiff_fst.contDiffOn (fun x hx => hx.1)
    · intro i ν
      exact (hb i (pick ν)).comp contDiff_fst.contDiffOn (fun x hx => hx.1)
    · intro i
      exact ((projectiveCubicWitnessCLM_smooth (cubicCoordinatePivots k i)).comp (by fun_prop)).contDiffOn
  have hr (k : K) (v : D k) (hv : v ∈ Z k) : d ≤ finrank ℝ (fderiv ℝ (F k) v).range := by
    obtain ⟨vA,⟨⟨B,hB⟩,hσ,hd⟩,_⟩ := hv
    apply hd.trans
    exact fourMovingCubicEquations_derivative_rank W P β mask (fr k)
      (fun s i => right s.1 i) pick (L k) v (X₀ v.1.1) (u v.1.1) B hB hσ
      (fun i => projectiveCubicWitnessCLM_ne_zero _ _) p e hgeneral hbudget herase
      (((hs k).contDiffAt ((hA k).mem_nhds vA)).differentiableAt (by simp))
  have hsub (k : K) : Z k ⊆ A k ∩ (F k) ⁻¹' {0} := fun _ h => ⟨h.1,h.2.2⟩
  have hproj (k : K) : ContDiffOn ℝ ∞ (projection ∘ axes k) (A k) :=
    hprojection.comp (haxes k).contDiffOn (fun x hx => ⟨hx.1.1,mem_univ _⟩)
  choose T m V g hT hg hcover using fun k => projected_zero_set_rank_countable_charts
    (A k) (hA k) (F k) (hs k) (Z k) (hsub k) d (hr k) (projection ∘ axes k) (hproj k)
  letI : ∀ k : K, Countable (T k) := fun k => (hT k).to_subtype
  let I := (k : K) × T k
  have hN : finrank ℝ N = ∑ i, r*a i := by
    simp [N,FourFullLeftRowCoordinates,Module.finrank_pi_fintype]
  refine ⟨I,inferInstance,fun i => m i.1 i.2,fun i => V i.1 i.2,fun i => g i.1 i.2,?_,?_⟩
  · rintro ⟨k,i⟩
    have h := (hg k i).2.2
    have hw := fourProjectiveCubicWitness_dimension (cubicCoordinatePivots k)
    change finrank ℝ (H k) + 4 = 4*(2*r*r) at hw
    change m k i + d ≤ finrank ℝ ((S × H k) × N) at h
    rw [Module.finrank_prod,Module.finrank_prod,hN] at h
    refine ⟨(hg k i).1,(hg k i).2.1,?_⟩
    change m k i + d + 4 ≤ finrank ℝ S + (∑ t, r*a t) + 4*(2*r*r)
    omega
  · intro x hx hel hbad
    obtain ⟨k,t,ht⟩ := four_bad_tables_have_normalized_witnesses W P β mask
      (fun i => right x.1 i ∘ pick) (fourMovingLeftRows W frame x.1 x.2) hbad
    let v : D k := ((x.1,t),x.2)
    have hv : v ∈ Z k := ⟨⟨⟨hx,mem_univ _⟩,mem_univ _⟩,hel,funext ht⟩
    have hy : projection x ∈ (projection ∘ axes k) '' Z k := ⟨v,hv,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover k hy)
    exact ⟨⟨k,i⟩,hi⟩

end JointAtlas

end CriticalEmbedding.SignedPencils.P03
