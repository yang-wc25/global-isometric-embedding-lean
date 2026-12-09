import CriticalEmbedding.SignedPencils.P03.FourPointGrassmannImages

/-!
# Dimensions of the four actual frame spaces

On the common annihilator, the kernel of evaluation has dimension
exactly h−3r. Its image has the same annihilator as the image of the
original held kernel: containment of the original kernel gives one
inclusion, and the four defining equations give the other. The mixed
Schur readings also supply a normalization on each entire left frame
which retains every frozen difference.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set SignedPencilScratch

section Evaluation

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))

def commonAnnihilatorEvaluation (i : Fin 4) :
    fourRightAnnihilator W C u R →ₗ[ℝ] Module.Dual ℝ X :=
  (W.subtype.flip (u i)).comp (fourRightAnnihilator W C u R).subtype

private def commonEvaluationKernelEquiv (i : Fin 4) :
    fourUnfrozenRows W C u R i ≃ₗ[ℝ] (commonAnnihilatorEvaluation W C u R i).ker where
  toFun q := ⟨⟨q.val,q.property.1⟩,q.property.2⟩
  invFun q := ⟨q.val.val,q.val.property,q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The common annihilator still has the original right kernel at each
of the four directions. Its codimension on evaluation is therefore r. -/
theorem commonAnnihilatorEvaluation_right (i : Fin 4) :
    (commonAnnihilatorEvaluation W C u R i).range.dualCoannihilator = rightAt W C (u i) := by
  let M := commonAnnihilatorEvaluation W C u R i
  ext x
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro hx
    apply LinearMap.ext
    intro w
    let w' : fourRightAnnihilator W C u R := ⟨(w : W),fourRightAnnihilator_contains_kernel W C u R w.property⟩
    exact hx (M w') ⟨w',rfl⟩
  · rintro hx _ ⟨w,rfl⟩
    have he : (M w).comp (rightAt W C (u i)).subtype = 0 := by
      apply (R i).ext
      intro j
      exact (mem_fourRightAnnihilator W C u R w).mp w.property i j
    exact DFunLike.congr_fun he (⟨x,hx⟩ : rightAt W C (u i))

theorem fourUnfrozenRows_exact_dimension (i : Fin 4) {n h : ℕ}
    (hn : finrank ℝ X = n) (hW : finrank ℝ W = n+h)
    (hdual : LinearIndependent ℝ (fun k : FourCubicIndex r =>
      (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X))) :
    finrank ℝ (fourUnfrozenRows W C u R i) + 3*r = h := by
  let X₀ := fourRightAnnihilator W C u R
  letI : AddCommGroup X₀ := Module.addCommMonoidToAddCommGroup ℝ
  let M := commonAnnihilatorEvaluation W C u R i
  have hX := fourRightAnnihilator_finrank W C u R hdual
  have hdualM := Subspace.finrank_add_finrank_dualCoannihilator_eq M.range
  rw [commonAnnihilatorEvaluation_right] at hdualM
  have hright : finrank ℝ (rightAt W C (u i)) = r := by simpa using Module.finrank_eq_card_basis (R i)
  have hdim := M.finrank_range_add_finrank_ker
  have he := (commonEvaluationKernelEquiv W C u R i).finrank_eq
  change finrank ℝ (fourUnfrozenRows W C u R i) = finrank ℝ M.ker at he
  omega

end Evaluation

section Normalization

variable {ι I A Q : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]

/-- Evaluation of the pivot readings gives a unique normalized basis
of every left plane on which the same readings are nonsingular. -/
def normalizedReadingBasis (T : A →ₗ[ℝ] (I → ℝ)) (U : Submodule ℝ A)
    (h : Function.Bijective (T.comp U.subtype)) : Basis I ℝ U :=
  (Pi.basisFun ℝ I).map (LinearEquiv.ofBijective (T.comp U.subtype) h).symm

theorem normalizedReadingBasis_apply (T : A →ₗ[ℝ] (I → ℝ)) (U : Submodule ℝ A)
    (h : Function.Bijective (T.comp U.subtype)) (i : I) :
    T (normalizedReadingBasis T U h i : A) = Pi.single i 1 := by
  let e := LinearEquiv.ofBijective (T.comp U.subtype) h
  change e (e.symm (Pi.basisFun ℝ I i)) = _
  rw [e.apply_symm_apply]
  exact Pi.basisFun_apply _ _ _

theorem normalizedReadingBasis_unique (T : A →ₗ[ℝ] (I → ℝ)) (U : Submodule ℝ A)
    (h : Function.Bijective (T.comp U.subtype)) (B : Basis I ℝ U)
    (hB : ∀ i, T (B i : A) = Pi.single i 1) :
    ∀ i, B i = normalizedReadingBasis T U h i :=
  fun i => h.1 ((hB i).trans (normalizedReadingBasis_apply T U h i).symm)

end Normalization

section ActualReadings

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (P : Submodule ℝ X) (pick : Fin 2 ↪ Fin r)

def markedUnfrozenLeft (i : Fin 4) (j : Fin r) : fourUnfrozenRows W C u R i :=
  ⟨((L i j : C.ker) : W),fourRightAnnihilator_contains_kernel W C u R (L i j : C.ker).property,
    (L i j).property⟩

def normalizeLeftReadings (i : Fin 4) (t : Fin r → P) :
    fourUnfrozenRows W C u R i →ₗ[ℝ] (Fin r → ℝ) :=
  LinearMap.pi fun j =>
    (((W.subtype.flip (t j : X)).flip (R i (pick 0) : X))).comp (fourUnfrozenRows W C u R i).subtype

/-- Select the normalization from the first of the actual two mixed
Schur readings. Each original left row then reads its own unit column. -/
theorem exists_four_left_reading_pivot (i : Fin 4)
    (hschur : Function.Surjective (intrinsicTerminalSchur W P C (u i))) :
    ∃ t : Fin r → P, ∀ j,
      normalizeLeftReadings W C u R P pick i t (markedUnfrozenLeft W C u R L i j) = Pi.single j 1 := by
  classical
  let Q := fun a => ((L i a : C.ker) : W)
  let b := fun ν => (R i (pick ν) : X)
  let M := mixedCubicScores W P Q b
  have hm : Function.Surjective M := mixedCubicScores_surjective W P Q (fun j => (R i j : X)) pick
    (restrictedCubicSchur_onto_of_intrinsic W P C (u i) (L i) (R i) hschur)
  choose t ht using fun j : Fin r => hm (Pi.single (0,j) 1)
  refine ⟨t,?_⟩
  intro j
  funext k
  have h := congrFun (ht k) (0,j)
  change M (t k) (0,j) = (Pi.single j 1 : Fin r → ℝ) k
  rw [h]
  by_cases hj : k = j
  · subst k
    simp
  · simp [Pi.single_apply,hj,Ne.symm hj]

/-- The row gauges remove exactly r degrees of freedom from each row
and do not constrain any of the frozen variations. -/
theorem normalized_four_row_dimension (i : Fin 4) (t : Fin r → P)
    (ht : ∀ j, normalizeLeftReadings W C u R P pick i t (markedUnfrozenLeft W C u R L i j) = Pi.single j 1) :
    let T := normalizeLeftReadings W C u R P pick i t
    finrank ℝ T.ker + r = finrank ℝ (fourUnfrozenRows W C u R i) ∧
    ∀ v : fourFrozenRows W C u R P pick i,
      (⟨(v : W),v.property.1⟩ : fourUnfrozenRows W C u R i) ∈ T.ker := by
  classical
  let T := normalizeLeftReadings W C u R P pick i t
  let U := fourUnfrozenRows W C u R i
  letI : AddCommGroup U := Module.addCommMonoidToAddCommGroup ℝ
  have hsur : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin r)).span_eq]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨markedUnfrozenLeft W C u R L i j,(ht j).trans (Pi.basisFun_apply _ _ _).symm⟩
  have hdim := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,Module.finrank_pi,Fintype.card_fin] at hdim
  refine ⟨(Nat.add_comm _ _).trans hdim,?_⟩
  intro v
  funext j
  exact frozenCubicRows_mixed W P (fourRightAnnihilator W C u R) (u i)
    (fun ν => (R i (pick ν) : X)) v (t j) 0

end ActualReadings

section RightPlaneCharts

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (D : Fin 4 → Submodule ℝ X)

/-- The four right planes vary independently at fixed directions. Each
complement chart is taken in the same original material space. -/
def fourRightPlaneComplement (i : Fin 4) : Submodule ℝ X :=
  Classical.choose (D i).exists_isCompl

theorem fourRightPlaneComplement_isCompl (i : Fin 4) : IsCompl (D i) (fourRightPlaneComplement D i) :=
  Classical.choose_spec (D i).exists_isCompl

abbrev FourRightPlaneGraphs := (i : Fin 4) → (D i) →ₗ[ℝ] fourRightPlaneComplement D i

def rightPlanesOfGraphs (g : FourRightPlaneGraphs D) (i : Fin 4) : Submodule ℝ X :=
  (algebraicGraphLift (D i) (fourRightPlaneComplement D i) (g i)).range

theorem four_right_planes_graphs_cover (D' : Fin 4 → Submodule ℝ X)
    (hd : ∀ i, IsCompl (D' i) (fourRightPlaneComplement D i)) :
    ∃! g : FourRightPlaneGraphs D, rightPlanesOfGraphs D g = D' := by
  classical
  choose g hg huniq using fun i => existsUnique_algebraicGraph (D i) (fourRightPlaneComplement D i)
    (fourRightPlaneComplement_isCompl D i) (D' i) (hd i)
  exact ⟨g,funext hg,fun g' he => funext fun i => huniq i (g' i) (congrFun he i)⟩

theorem fourRightPlaneGraphs_dimension {r n : ℕ} (hD : ∀ i, finrank ℝ (D i) = r)
    (hn : finrank ℝ X = n) : finrank ℝ (FourRightPlaneGraphs D) = 4*r*(n-r) := by
  classical
  have hdim (i) : finrank ℝ (fourRightPlaneComplement D i) = n-r := by
    let hc := fourRightPlaneComplement_isCompl D i
    have he := Submodule.finrank_sup_add_finrank_inf_eq (D i) (fourRightPlaneComplement D i)
    rw [hc.sup_eq_top,hc.inf_eq_bot,finrank_top,finrank_bot,add_zero,hn,hD] at he
    omega
  have hmap (i) : finrank ℝ ((D i) →ₗ[ℝ] fourRightPlaneComplement D i) = r*(n-r) := by
    let b := finBasis ℝ (D i)
    rw [← (b.constr (M' := fourRightPlaneComplement D i) ℝ).finrank_eq,Module.finrank_pi_fintype]
    simp [hdim,hD,b]
  change finrank ℝ ((i : Fin 4) → (D i) →ₗ[ℝ] fourRightPlaneComplement D i) = _
  rw [Module.finrank_pi_fintype]
  simp [hmap,Nat.mul_assoc]

end RightPlaneCharts

section TotalDimension

private local instance (priority := low) frameSubspaceGroup {A : Type*}
    [AddCommMonoid A] [Module ℝ A] (S : Submodule ℝ A) : AddCommGroup S :=
  Module.addCommMonoidToAddCommGroup ℝ

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (u : Fin 4 → X) (R : (i : Fin 4) → Basis (Fin r) ℝ (rightAt W C (u i)))
    (L : (i : Fin 4) → Basis (Fin r) ℝ (leftAt W C (u i)))
    (a : MarkedKernelCoordinates (fourMarkedLeft W C u L) ℝ)

private theorem fourFrameCounting {V : Fin 4 → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] (G : Type*) [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (r d : ℕ) (hV : ∀ i, finrank ℝ (V i) = d) :
    finrank ℝ ((((k : Fin 4 × Fin r) → V k.1) × G)) = 4*r*d + finrank ℝ G := by
  let e := fourFrameParameterEquiv V G r
  have hrow (i : Fin 4) : finrank ℝ (RealRowCoordinates (Fin r → V i)) = r*d := by
    rw [← (realRowCoordinates (Fin r → V i)).finrank_eq,Module.finrank_pi_fintype]
    simp [hV]
  rw [e.finrank_eq,Module.finrank_prod,Module.finrank_pi_fintype]
  simp_rw [hrow]
  rw [← (realRowCoordinates G).finrank_eq]
  simp [Nat.mul_assoc]

include a in
private theorem four_kernel_size {n h : ℕ} (hK : finrank ℝ C.ker = n) (hW : finrank ℝ W = n+h)
    (hdual : LinearIndependent ℝ (fun k : FourCubicIndex r =>
      (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X))) :
    4*r ≤ n ∧ 4*r ≤ h := by
  have hfree := a.finrank_free
  have h := fourRightAnnihilator_finrank W C u R hdual
  have hH := fourFreeDirections_finrank W C u R
  have hc : Fintype.card (FourCubicIndex r) = 4*r := by simp [FourCubicIndex]
  omega

/-- For the ordered, unnormalized reconstruction, adding the four
genuine right-plane chart dimensions gives nh. No change-of-frame
dimensions have been subtracted in this identity. -/
theorem four_ordered_frames_and_right_planes_dimension {n h : ℕ}
    (hn : finrank ℝ X = n) (hK : finrank ℝ C.ker = n) (hW : finrank ℝ W = n+h)
    (hdual : LinearIndependent ℝ (fun k : FourCubicIndex r =>
      (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X))) :
    finrank ℝ (FullFourKernelParameter W C u R L a) +
      finrank ℝ (FourRightPlaneGraphs (fun i => rightAt W C (u i))) = n*h := by
  let U := fourUnfrozenRows W C u R
  let G := a.read.ker →ₗ[ℝ] fourFreeDirections W C u R
  have hrow (i) : finrank ℝ (U i) = h-3*r := by
    have hi := fourUnfrozenRows_exact_dimension W C u R i hn hW hdual
    change finrank ℝ (U i) + 3*r = h at hi
    omega
  have hdimG : finrank ℝ G = (n-4*r)*(h-4*r) :=
    four_completion_dimension W C u R L a hdual hK hW
  have hR : ∀ i, finrank ℝ (rightAt W C (u i)) = r := fun i => by simpa using Module.finrank_eq_card_basis (R i)
  have hsize := four_kernel_size W C u R L a hK hW hdual
  rw [fourRightPlaneGraphs_dimension _ hR hn]
  change finrank ℝ ((((k : Fin 4 × Fin r) → U k.1) × G)) + _ = _
  rw [fourFrameCounting G r (h-3*r) hrow,hdimG]
  have hA : h-3*r = (h-4*r)+r := by omega
  have hB : n-r = (n-4*r)+3*r := by omega
  have he : n = (n-4*r)+4*r := by omega
  have hf : h = (h-4*r)+4*r := by omega
  calc
    _ = ((n-4*r)+4*r)*((h-4*r)+4*r) := by rw [hA,hB]; ring
    _ = n*h := by rw [← he,← hf]

/-- The four linear normalizations above remove exactly four matrix
blocks from the ordered parameter, with unchanged right and completion
variables. -/
theorem four_normalized_frames_and_right_planes_dimension (P : Submodule ℝ X) (pick : Fin 2 ↪ Fin r)
    (t : Fin 4 → Fin r → P)
    (ht : ∀ i j, normalizeLeftReadings W C u R P pick i (t i) (markedUnfrozenLeft W C u R L i j) =
      Pi.single j 1) {n h : ℕ}
    (hn : finrank ℝ X = n) (hK : finrank ℝ C.ker = n) (hW : finrank ℝ W = n+h)
    (hdual : LinearIndependent ℝ (fun k : FourCubicIndex r =>
      (W.subtype.flip (u k.1)).flip (R k.1 k.2 : X))) :
    let V := fun i => (normalizeLeftReadings W C u R P pick i (t i)).ker
    let G := a.read.ker →ₗ[ℝ] fourFreeDirections W C u R
    finrank ℝ ((((k : FourCubicIndex r) → V k.1) × G)) +
      finrank ℝ (FourRightPlaneGraphs (fun i => rightAt W C (u i))) + 4*r*r = n*h := by
  let V := fun i => (normalizeLeftReadings W C u R P pick i (t i)).ker
  let G := a.read.ker →ₗ[ℝ] fourFreeDirections W C u R
  let U := fourUnfrozenRows W C u R
  have ho (i) : finrank ℝ (U i) = h-3*r := by
    have hi := fourUnfrozenRows_exact_dimension W C u R i hn hW hdual
    change finrank ℝ (U i) + 3*r = h at hi
    omega
  have hv (i) : finrank ℝ (V i) = h-4*r := by
    have hg := (normalized_four_row_dimension W C u R L P pick i (t i) (ht i)).1
    have hi := fourUnfrozenRows_exact_dimension W C u R i hn hW hdual
    change finrank ℝ (V i) + r = finrank ℝ (U i) at hg
    change finrank ℝ (U i) + 3*r = h at hi
    omega
  have hs := four_kernel_size W C u R L a hK hW hdual
  have hOrdered := four_ordered_frames_and_right_planes_dimension W C u R L a hn hK hW hdual
  change finrank ℝ ((((k : FourCubicIndex r) → U k.1) × G)) + _ = _ at hOrdered
  rw [fourFrameCounting G r (h-3*r) ho] at hOrdered
  change finrank ℝ (((k : Fin 4 × Fin r) → V k.1) × G) +
    finrank ℝ (FourRightPlaneGraphs (fun i => rightAt W C (u i))) + 4*r*r = n*h
  rw [fourFrameCounting G r (h-4*r) hv]
  have hsum : h-3*r = (h-4*r)+r := by omega
  rw [hsum,Nat.mul_add] at hOrdered
  omega

/-- Even if the ordered charts are retained throughout the projection,
the extra four r-square blocks are strictly within the eventual budget.
Here 4(n−1) is the variable-direction dimension and 4(n−1−r²) the
eligible direction fiber dimension. -/
theorem four_ordered_cost_after_direction_dimension {n m y : ℕ} (hn : 100000 ≤ n)
    (hs : m + 4*(n-1) + 4 ≤ y + 4*(3*96+2*(n/20)+2*96*96)) :
    m + 4*(n-1) + (n+1+n/20) < y + 4*(n-1-96*96) := by omega

end TotalDimension

end CriticalEmbedding.SignedPencils.P03

