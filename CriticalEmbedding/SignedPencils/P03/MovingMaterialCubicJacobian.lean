import CriticalEmbedding.SignedPencils.P03.VariableCubicWitnessJacobian

/-!
# The four cubic equations with moving material data

A fixed local stress coordinate is evaluated by the actual moving map
into bilinear forms. Its range is the held space at that material
point. Each square and mixed term uses the same held row, label, and
mask. Differentiating after fixing the material point exhibits the
four frozen row spaces inside the full derivative, without placing a
rank condition on the slow material map.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Submodule Filter Topology
open scoped ContDiff

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section Forms

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private abbrev materialCubicMapNorm (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E) (F := F)

private abbrev materialCubicMapSpace (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := E) (F := F)

abbrev MaterialCubicOperator (Z X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  Z →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ

/-- Forgetting continuity presents the actual evaluated row as a member
of the same algebraic held space used by the frozen estimates. -/
def materialCubicForm (T : MaterialCubicOperator Z X) : Z →ₗ[ℝ] LinearMap.BilinForm ℝ X where
  toFun q :=
    { toFun := fun x => (T q x).toLinearMap
      map_add' := fun x y => LinearMap.ext fun z => DFunLike.congr_fun (map_add (T q) x y) z
      map_smul' := fun t x => LinearMap.ext fun z => DFunLike.congr_fun (map_smul (T q) t x) z }
  map_add' q q' := by
    ext x y
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_add T q q') x) y
  map_smul' c q := by
    ext x y
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_smul T c q) x) y

abbrev materialCubicHeld (T : MaterialCubicOperator Z X) := (materialCubicForm T).range

def materialCubicRow (T : MaterialCubicOperator Z X) : Z →ₗ[ℝ] materialCubicHeld T :=
  (materialCubicForm T).rangeRestrict

theorem materialCubicRow_apply (T : MaterialCubicOperator Z X) (q : Z) (x y : X) :
    (materialCubicRow T q : LinearMap.BilinForm ℝ X) x y = T q x y := rfl

end Forms

private abbrev materialCubicOperatorNorm (Z X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : NormedAddCommGroup (MaterialCubicOperator Z X) := by
  letI := materialCubicMapNorm X ℝ
  letI := materialCubicMapSpace X ℝ
  letI := materialCubicMapNorm X (X →L[ℝ] ℝ)
  letI := materialCubicMapSpace X (X →L[ℝ] ℝ)
  exact materialCubicMapNorm Z (X →L[ℝ] X →L[ℝ] ℝ)

attribute [local instance 2300] materialCubicOperatorNorm

private abbrev materialCubicOperatorSpace (Z X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : NormedSpace ℝ (MaterialCubicOperator Z X) := by
  letI := materialCubicMapNorm X ℝ
  letI := materialCubicMapSpace X ℝ
  letI := materialCubicMapNorm X (X →L[ℝ] ℝ)
  letI := materialCubicMapSpace X (X →L[ℝ] ℝ)
  exact materialCubicMapSpace Z (X →L[ℝ] X →L[ℝ] ℝ)

attribute [local instance 2300] materialCubicOperatorSpace

section Readings

variable {X S Z J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype J] {r : ℕ} {a : Fin 4 → ℕ}
    (T : S → MaterialCubicOperator Z X) (β : S → J → X) (mask : S → J → ℝ)
    (frame : (i : Fin 4) → S → Fin (a i) → Z)
    (right : S → Fin 4 → Fin 2 → X) (witness : S → Fin 4 → RealCubicWitnessCLM r)

abbrev materialRowCombination (s : S) (x : FourFullLeftRowCoordinates r a) (i : Fin 4) (l : Fin r) : Z :=
  ∑ j, x i l j • frame i s j

def materialCubicEquations (x : S × FourFullLeftRowCoordinates r a) (i : Fin 4) (j : J) : ℝ :=
  let Q := fun l => T x.1 (materialRowCombination frame x.1 x.2 i l)
  let mixed := fun k : Fin 2 × Fin r => Q k.2 (β x.1 j) (right x.1 i k.1)
  ∑ l, witness x.1 i mixed l * (mask x.1 j * Q l (β x.1 j) (β x.1 j))

/-- Both powers of the label evaluation are taken on the same moving
row. The plane containing the labels may have different ranks at
different base points. -/
theorem materialCubicEquations_smooth (U : Set S)
    (hT : ContDiffOn ℝ ∞ T U) (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U)
    (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s => frame i s j) U)
    (hr : ∀ i j, ContDiffOn ℝ ∞ (fun s => right s i j) U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (fun s => witness s i) U) :
    ContDiffOn ℝ ∞ (materialCubicEquations T β mask frame right witness) (U ×ˢ univ) := by
  let V := S × FourFullLeftRowCoordinates r a
  let O : Set V := U ×ˢ univ
  have hfst : MapsTo (Prod.fst : V → S) O U := fun _ hx => hx.1
  have hsnd : ContDiff ℝ ∞
      (Prod.snd : S × FourFullLeftRowCoordinates r a → FourFullLeftRowCoordinates r a) := contDiff_snd
  have hrow (i l) : ContDiffOn ℝ ∞ (fun x : V => materialRowCombination frame x.1 x.2 i l) O := by
    apply ContDiffOn.sum
    intro j _
    have hj := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hsnd i) l) j
    exact hj.contDiffOn.smul ((hf i j).comp contDiff_fst.contDiffOn hfst)
  let Q := fun (i : Fin 4) (l : Fin r) (x : V) => T x.1 (materialRowCombination frame x.1 x.2 i l)
  have hQ (i l) : ContDiffOn ℝ ∞ (Q i l) O :=
    (hT.comp contDiff_fst.contDiffOn hfst).clm_apply (hrow i l)
  have hv (j) : ContDiffOn ℝ ∞ (fun x : V => β x.1 j) O := (hβ j).comp contDiff_fst.contDiffOn hfst
  have he (i j) : ContDiffOn ℝ ∞ (fun x : V => fun k : Fin 2 × Fin r =>
      Q i k.2 x (β x.1 j) (right x.1 i k.1)) O :=
    contDiffOn_pi.mpr fun k => ((hQ i k.2).clm_apply (hv j)).clm_apply
      ((hr i k.1).comp contDiff_fst.contDiffOn hfst)
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  apply ContDiffOn.sum
  intro l _
  exact (contDiffOn_pi.mp (((hw i).comp contDiff_fst.contDiffOn hfst).clm_apply (he i j)) l).mul
    (((hm j).comp contDiff_fst.contDiffOn hfst).mul (((hQ i l).clm_apply (hv j)).clm_apply (hv j)))

end Readings

section Compare

variable {X S Z J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype J] {r : ℕ} {a : Fin 4 → ℕ}

local instance materialCubicJacobianHeldFormsAddCommGroup
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The ambient, moving-material row coordinates specialize to the
algebraic coordinates of the held range at the very same base point. -/
private theorem materialCubicRow_coordinates (T : MaterialCubicOperator Z X)
    (v : (i : Fin 4) → Fin (a i) → Z) (s : S) (x : FourFullLeftRowCoordinates r a) (i l) :
    let W := materialCubicHeld T
    let f := fun (i : Fin 4) (_ : S) (j : Fin (a i)) =>
      cubicKernelCoordinatesEquiv W (materialCubicRow T (v i j))
    fourMovingLeftRows W f s x i l = materialCubicRow T (∑ j,x i l j • v i j) := by
  dsimp only
  unfold fourMovingLeftRows fourMovingLeftCoordinates
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,LinearEquiv.symm_apply_apply]

private theorem materialCubicEquations_at (T : MaterialCubicOperator Z X) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) (v : (i : Fin 4) → Fin (a i) → Z)
    (right : Fin 4 → Fin 2 → X) (witness : Fin 4 → RealCubicWitnessCLM r)
    (s : S) (x : FourFullLeftRowCoordinates r a) :
    let W := materialCubicHeld T
    let f := fun (i : Fin 4) (_ : S) (j : Fin (a i)) =>
      cubicKernelCoordinatesEquiv W (materialCubicRow T (v i j))
    fourMovingCubicEquations W P β mask f (fun _ => right) (fun _ => witness) (s,x) =
      materialCubicEquations (fun _ : S => T) (fun _ j => (β j : X)) (fun _ => mask)
        (fun i _ => v i) (fun _ => right) (fun _ => witness) (s,x) := by
  intro W f
  funext i j
  have hrows : fourMovingLeftRows W f s x i =
      fun l => materialCubicRow T (∑ k, x i l k • v i k) :=
    funext fun l => materialCubicRow_coordinates T v s x i l
  change cubicWitnessReadout W P β mask (right i) (witness i).toLinearMap
    (fourMovingLeftRows W f s x i) j = _
  rw [hrows] <;> rfl

/-- Fix the material data at the nominated point while leaving every
row coordinate variable. The derivative of that restriction factors
through the full derivative with the original material parameters. -/
theorem materialCubicEquations_derivative_rank
    (T : S → MaterialCubicOperator Z X) (β : S → J → X) (mask : S → J → ℝ)
    (frame : (i : Fin 4) → S → Fin (a i) → Z) (right : S → Fin 4 → Fin r → X)
    (pick : Fin 2 ↪ Fin r) (witness : S → Fin 4 → RealCubicWitnessCLM r)
    (z : S × FourFullLeftRowCoordinates r a) (P : Submodule ℝ X) (β' : J → P)
    (hβ : ∀ j, (β' j : X)=β z.1 j) (X₀ : Submodule ℝ (materialCubicHeld (T z.1)))
    (u : Fin 4 → X)
    (B : (i : Fin 4) → Basis (Fin (a i)) ℝ
      (X₀ ⊓ ((materialCubicHeld (T z.1)).subtype.flip (u i)).ker : Submodule ℝ (materialCubicHeld (T z.1))))
    (hB : ∀ i j, (B i j : materialCubicHeld (T z.1)) = materialCubicRow (T z.1) (frame i z.1 j))
    (hσ : ∀ i, Function.Surjective (restrictedCubicSchur (materialCubicHeld (T z.1)) P
      (fun l => materialCubicRow (T z.1) (materialRowCombination frame z.1 z.2 i l)) (right z.1 i)))
    (hΛ : ∀ i, (witness z.1 i).toLinearMap ≠ 0) (p e : ℕ)
    (hgen : ∀ A : Finset J, A.card=p → span ℝ (β' '' (A : Set J))=⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask z.1 j ≠ 0)).card+1)
    (herase : ∀ A : Finset J, A.card=e → (∀ j ∈ A, mask z.1 j ≠ 0) →
      span ℝ (heldCubicSquare (materialCubicHeld (T z.1)) P β' (mask z.1) '' (A : Set J))=⊤)
    (hdiff : DifferentiableAt ℝ (materialCubicEquations T β mask frame (fun s i => right s i ∘ pick) witness) z) :
    (∑ i, finrank ℝ (frozenCubicRows (materialCubicHeld (T z.1)) P X₀ (u i) (right z.1 i ∘ pick))) ≤
      finrank ℝ (fderiv ℝ (materialCubicEquations T β mask frame (fun s i => right s i ∘ pick) witness) z).range := by
  let W := materialCubicHeld (T z.1)
  let f := fun (i : Fin 4) (_ : S) (j : Fin (a i)) =>
    cubicKernelCoordinatesEquiv W (materialCubicRow (T z.1) (frame i z.1 j))
  let F := materialCubicEquations T β mask frame (fun s i => right s i ∘ pick) witness
  let G := fourMovingCubicEquations W P β' (mask z.1) f
    (fun _ i => right z.1 i ∘ pick) (fun _ => witness z.1)
  let hold := fun t : S × FourFullLeftRowCoordinates r a => (z.1,t.2)
  have hhold : DifferentiableAt ℝ hold z := (differentiableAt_const z.1).prodMk differentiableAt_snd
  have heq : G = F ∘ hold := by
    funext t
    have h := materialCubicEquations_at (T z.1) P β' (mask z.1) (fun i => frame i z.1)
      (fun i => right z.1 i ∘ pick) (witness z.1) t.1 t.2
    refine h.trans ?_
    funext i j
    simp only [F,hold,Function.comp_apply,materialCubicEquations,materialRowCombination,hβ]
  have hdiff' : DifferentiableAt ℝ G z := by
    rw [heq]
    exact hdiff.comp z hhold
  have hB' (i j) : (B i j : W) = (cubicKernelCoordinatesEquiv W).symm (f i z.1 j) := by
    exact (hB i j).trans ((cubicKernelCoordinatesEquiv W).symm_apply_apply _).symm
  have hσ' (i) : Function.Surjective
      (restrictedCubicSchur W P (fourMovingLeftRows W f z.1 z.2 i) (right z.1 i)) := by
    have hrows : fourMovingLeftRows W f z.1 z.2 i =
        fun l => materialCubicRow (T z.1) (materialRowCombination frame z.1 z.2 i l) :=
      funext fun l => materialCubicRow_coordinates (T z.1) (fun i => frame i z.1) z.1 z.2 i l
    rw [hrows]
    exact hσ i
  have hr := fourMovingCubicEquations_derivative_rank W P β' (mask z.1) f
    (fun _ => right z.1) pick (fun _ => witness z.1) z X₀ u B hB' hσ' hΛ p e hgen hbudget herase hdiff'
  change _ ≤ finrank ℝ (fderiv ℝ G z).range at hr
  rw [heq,fderiv_comp z hdiff hhold] at hr
  exact hr.trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

end Compare

section Atlas

universe u
variable {S : Type u} {X Z J Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype J]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : ℕ} {a : Fin 4 → ℕ}
    (T : S → MaterialCubicOperator Z X) (β : S → J → X) (mask : S → J → ℝ)
    (frame : (i : Fin 4) → S → Fin (a i) → Z) (right : S → Fin 4 → Fin r → X)
    (pick : Fin 2 ↪ Fin r)

local instance movingMaterialCubicChartsHeldFormsAddCommGroup
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- Actual masked columns for the moving material. The mask applies
once to the product of the two evaluations of the original rows. -/
def movingMaterialCubicColumn (x : S × FourFullLeftRowCoordinates r a) (i : Fin 4)
    (j : J) (b : CubicRow (Fin r)) : ℝ :=
  let Q := fun l => T x.1 (materialRowCombination frame x.1 x.2 i l)
  mask x.1 j * (Q b.2.1 (β x.1 j) (right x.1 i (pick b.1)) *
    Q b.2.2 (β x.1 j) (β x.1 j))

/-- The eligibility requirements are checked only at the original
material point, where the actual test plane, annihilator and geometric
rank data exist. No smooth choice of their bases or dimension is part
of this predicate. -/
def eligibleMaterialCubicRows (d p e : ℕ) (x : S × FourFullLeftRowCoordinates r a) : Prop :=
  let W := materialCubicHeld (T x.1)
  ∃ (P : Submodule ℝ X) (v : J → P) (X₀ : Submodule ℝ W) (u : Fin 4 → X)
    (B : (i : Fin 4) → Basis (Fin (a i)) ℝ (X₀ ⊓ (W.subtype.flip (u i)).ker : Submodule ℝ W)),
    (∀ j, (v j : X) = β x.1 j) ∧
    (∀ i j, (B i j : W)=materialCubicRow (T x.1) (frame i x.1 j)) ∧
    (∀ i, Function.Surjective (restrictedCubicSchur W P
      (fun l => materialCubicRow (T x.1) (materialRowCombination frame x.1 x.2 i l)) (right x.1 i))) ∧
    (∀ A : Finset J, A.card=p → span ℝ (v '' (A : Set J))=⊤) ∧
    e+p ≤ (Finset.univ.filter (fun j => mask x.1 j ≠ 0)).card+1 ∧
    (∀ A : Finset J, A.card=e → (∀ j ∈ A, mask x.1 j ≠ 0) →
      span ℝ (heldCubicSquare W P v (mask x.1) '' (A : Set J))=⊤) ∧
    d ≤ ∑ i, finrank ℝ (frozenCubicRows W P X₀ (u i) (right x.1 i ∘ pick))

/-- All the actual defective tables with moving material and moving
right axes are covered by countably many real images. The actual
slow variables occur once in the common base, and no extra variable
parametrizes the changing held space, labels, or masks. -/
theorem moving_material_four_cubic_bad_row_charts
    (U : Set S) (hU : IsOpen U) (hT : ContDiffOn ℝ ∞ T U)
    (hβ : ∀ j, ContDiffOn ℝ ∞ (fun s => β s j) U) (hm : ∀ j, ContDiffOn ℝ ∞ (fun s => mask s j) U)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun s => frame i s j) U)
    (hr : ∀ i j, ContDiffOn ℝ ∞ (fun s => right s i j) U)
    (d p e : ℕ) (projection : S × FourFullLeftRowCoordinates r a → Y)
    (hprojection : ContDiffOn ℝ ∞ projection (U ×ˢ univ)) :
    ∃ (I : Type u) (_ : Countable I) (m : I → ℕ) (O : ∀ i, Set (Fin (m i) → ℝ))
      (g : ∀ i, (Fin (m i) → ℝ) → Y),
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (g i) (O i) ∧
        m i+d+4 ≤ finrank ℝ S+(∑ i,r*a i)+4*(2*r*r)) ∧
      ∀ x : S × FourFullLeftRowCoordinates r a, x.1 ∈ U →
        eligibleMaterialCubicRows T β mask frame right pick d p e x →
        (∀ i, span ℝ (range (movingMaterialCubicColumn T β mask frame right pick x i)) ≠ ⊤) →
        ∃ i, projection x ∈ g i '' O i := by
  classical
  let K := Fin 4 → Fin (finrank ℝ (RealWitnessSpace r))
  let piv := fun (k : K) (i : Fin 4) => realCoordinatePivot (H := RealWitnessSpace r) (k i)
  let H := fun k => ProjectiveCubicWitnessCoords (piv k)
  let A := FourFullLeftRowCoordinates r a
  let D := fun k => (S × H k) × A
  let U₀ := fun k => (U ×ˢ (univ : Set (H k))) ×ˢ (univ : Set A)
  let get := fun (k : K) (x : D k) => (x.1.1,x.2)
  let Zmap := fun (k : K) (s : S × H k) => T s.1
  let βmap := fun (k : K) (s : S × H k) => β s.1
  let mask' := fun (k : K) (s : S × H k) => mask s.1
  let fr := fun (k : K) (i : Fin 4) (s : S × H k) => frame i s.1
  let b := fun (k : K) (s : S × H k) (i : Fin 4) => right s.1 i
  let L := fun (k : K) (s : S × H k) (i : Fin 4) => projectiveCubicWitnessCLM (piv k i) (s.2 i)
  let F := fun k => materialCubicEquations (Zmap k) (βmap k) (mask' k) (fr k)
    (fun s i => b k s i ∘ pick) (L k)
  let bad := fun k => {x : D k | x ∈ U₀ k ∧
    eligibleMaterialCubicRows T β mask frame right pick d p e (get k x) ∧ F k x = 0}
  have hU₀ (k) : IsOpen (U₀ k) := (hU.prod isOpen_univ).prod isOpen_univ
  have hs (k) : ContDiffOn ℝ ∞ (F k) (U₀ k) := by
    apply materialCubicEquations_smooth
    · exact hT.comp contDiff_fst.contDiffOn (fun _ h => h.1)
    · intro j
      exact (hβ j).comp contDiff_fst.contDiffOn (fun _ h => h.1)
    · intro j
      exact (hm j).comp contDiff_fst.contDiffOn (fun _ h => h.1)
    · intro i j
      exact (hf i j).comp contDiff_fst.contDiffOn (fun _ h => h.1)
    · intro i j
      exact (hr i (pick j)).comp contDiff_fst.contDiffOn (fun _ h => h.1)
    · intro i
      exact ((projectiveCubicWitnessCLM_smooth (piv k i)).comp (by fun_prop)).contDiffOn
  have hd (k) (x : D k) (hx : x ∈ bad k) : d ≤ finrank ℝ (fderiv ℝ (F k) x).range := by
    obtain ⟨hx,⟨P,v,X₀,u,B,hv,hB,hσ,hgen,hbudget,herase,hfee⟩,_⟩ := hx
    exact hfee.trans (materialCubicEquations_derivative_rank (Zmap k) (βmap k) (mask' k) (fr k) (b k)
      pick (L k) x P v hv X₀ u B hB hσ (fun _ => projectiveCubicWitnessCLM_ne_zero _ _)
      p e hgen hbudget herase (((hs k).contDiffAt ((hU₀ k).mem_nhds hx)).differentiableAt (by simp)))
  have hsub (k) : bad k ⊆ U₀ k ∩ (F k) ⁻¹' {0} := fun _ h => ⟨h.1,h.2.2⟩
  have hproj (k) : ContDiffOn ℝ ∞ (projection ∘ get k) (U₀ k) := hprojection.comp
    (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn (fun _ h => ⟨h.1.1,mem_univ _⟩)
  choose B m O g hB hchart hcover using fun k => projected_zero_set_rank_countable_charts
    (U₀ k) (hU₀ k) (F k) (hs k) (bad k) (hsub k) d (hd k) (projection ∘ get k) (hproj k)
  letI : ∀ k : K, Countable (B k) := fun k => (hB k).to_subtype
  let I := (k : K) × B k
  have hA : finrank ℝ A = ∑ i,r*a i := by
    simp [A,FourFullLeftRowCoordinates,Module.finrank_pi_fintype]
  refine ⟨I,inferInstance,fun i => m i.1 i.2,fun i => O i.1 i.2,fun i => g i.1 i.2,?_,?_⟩
  · rintro ⟨k,i⟩
    have h := (hchart k i).2.2
    have hw := fourProjectiveCubicWitness_dimension (piv k)
    change finrank ℝ (H k)+4=4*(2*r*r) at hw
    change m k i+d ≤ finrank ℝ ((S × H k) × A) at h
    rw [Module.finrank_prod,Module.finrank_prod,hA] at h
    refine ⟨(hchart k i).1,(hchart k i).2.1,?_⟩
    change m k i + d + 4 ≤ finrank ℝ S + (∑ j, r*a j) + 4*(2*r*r)
    omega
  · intro x hx hel hbad
    obtain ⟨P,v,X₀,u,B₀,hv,hB₀,hσ,hgen,hbudget,herase,hfee⟩ := hel
    let W := materialCubicHeld (T x.1)
    let Q := fun i l => materialCubicRow (T x.1) (materialRowCombination frame x.1 x.2 i l)
    let b₂ := fun i => right x.1 i ∘ pick
    have hc (i) : span ℝ (range (stressCubicColumn W P v (mask x.1) (b₂ i) (Q i))) ≠ ⊤ := by
      have heq : stressCubicColumn W P v (mask x.1) (b₂ i) (Q i) =
          movingMaterialCubicColumn T β mask frame right pick x i := by
        funext j l
        change mask x.1 j * (T x.1 (materialRowCombination frame x.1 x.2 i l.2.1) (v j : X)
            (right x.1 i (pick l.1)) * T x.1 (materialRowCombination frame x.1 x.2 i l.2.2) (v j : X) (v j : X)) = _
        rw [hv] <;> rfl
      rw [heq]
      exact hbad i
    obtain ⟨k,t,ht⟩ := four_bad_tables_have_normalized_witnesses W P v (mask x.1) b₂ Q hc
    let z : D k := ((x.1,t),x.2)
    have hz : z ∈ bad k := by
      refine ⟨⟨⟨hx,mem_univ _⟩,mem_univ _⟩,
        ⟨P,v,X₀,u,B₀,hv,hB₀,hσ,hgen,hbudget,herase,hfee⟩,?_⟩
      funext i j
      have h := congrFun (ht i) j
      change (∑ l, projectiveCubicWitnessCLM (piv k i) (t i) (fun q : Fin 2 × Fin r =>
        T x.1 (materialRowCombination frame x.1 x.2 i q.2) (β x.1 j) (b₂ i q.1)) l *
        (mask x.1 j * T x.1 (materialRowCombination frame x.1 x.2 i l) (β x.1 j) (β x.1 j))) = 0
      change (∑ l, projectiveCubicWitnessCLM (piv k i) (t i) (fun q : Fin 2 × Fin r =>
        T x.1 (materialRowCombination frame x.1 x.2 i q.2) (v j : X) (b₂ i q.1)) l *
        (mask x.1 j * T x.1 (materialRowCombination frame x.1 x.2 i l) (v j : X) (v j : X))) = 0 at h
      simpa only [hv] using h
    have hy : projection x ∈ (projection ∘ get k) '' bad k := ⟨z,hz,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover k hy)
    exact ⟨⟨k,i⟩,hi⟩

end Atlas

end CriticalEmbedding.SignedPencils.P03
