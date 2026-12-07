import CriticalEmbedding.Coefficients.ComplexStressCharts
import CriticalEmbedding.Coefficients.CommonMaterialProjection

/-!
# Real parameter elimination of complex ordinary witnesses

The real and imaginary parts of one normalized complex witness form a
real two-pencil. A regular ordinary zero gives two equations. A singular
ordinary zero gives three independent radical rows, at the cost of one
real normalized-pencil coordinate. Thus both branches have net real
codimension two. The same raw ordinary firsts are used in every branch;
all complex witness coordinates are charged with their real dimension.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Module MeasureTheory Continuation
open scoped BigOperators Classical ContDiff

/-- The two real matrices of the actual complex witness. -/
def complexRealPair {n : ℕ} (D : ComplexRectBlock n n) : Fin 2 → RectBlock n n :=
  ![complexRealPartMap n D, complexImagPartMap n D]

theorem complexRealPair_symm {n : ℕ} (D : ComplexRectBlock n n)
    (hs : (Matrix.of D).IsSymm) (i : Fin 2) :
    (Matrix.of (complexRealPair D i)).IsSymm := by
  fin_cases i
  · exact complexRealPart_symm D hs
  · exact complexImagPart_symm D hs

theorem complexRealPair_combination {n : ℕ} (D : ComplexRectBlock n n) (t : Fin 2 → ℝ) :
    (∑ i, t i • complexRealPair D i) = complexRealPencil D t := by
  rw [Fin.sum_univ_two]
  rfl

theorem contDiff_complexRealPair (n : ℕ) :
    ContDiff ℝ ∞ (complexRealPair (n := n)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (complexRealPartMap n).contDiff
  · exact (complexImagPartMap n).contDiff

/-- Two simultaneous real square equations, with no independent choice
of witness for either part. -/
def complexRealSquareForms {n : ℕ} (D : ComplexRectBlock n n) :
    Fin 2 → OrdinaryBilinearForm (Fin n → ℝ) :=
  fun i => coordinateStress n (complexRealPair D i)

theorem contDiff_complexRealSquareForms (n : ℕ) :
    ContDiff ℝ ∞ (complexRealSquareForms (n := n)) := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_coordinateStress n).comp
    ((contDiff_apply ℝ (fun _ : Fin 2 => RectBlock n n) i).comp (contDiff_complexRealPair n))

theorem complexRealSquareForms_zero {n : ℕ} (D : ComplexRectBlock n n)
    (x : Fin n → ℝ) (hz : complexCoordinateSquare D x = 0) :
    pencilSquares (complexRealSquareForms D) x = 0 := by
  obtain ⟨hr,hi⟩ := (complexCoordinateSquare_zero_parts D x).mp hz
  funext i
  fin_cases i
  · exact hr
  · exact hi

/-- One real affine coordinate on either chart of the real projective
line of pencil coefficients. -/
def twoPencilCoefficients (j : Fin 2) (u : ℝ) : Fin 2 → ℝ :=
  normalizedPencilCoefficients j (fun _ => u)

theorem twoPencilCoefficients_represents (j : Fin 2) (t : Fin 2 → ℝ) (ht : t j = 1) :
    twoPencilCoefficients j (t j.rev) = t := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp_all [twoPencilCoefficients,normalizedPencilCoefficients,Fin.rev]

theorem twoPencilCoefficients_ne_zero (j : Fin 2) (u : ℝ) :
    twoPencilCoefficients j u ≠ 0 := by
  intro h
  have hh := congrFun h j
  simpa [twoPencilCoefficients,normalizedPencilCoefficients] using hh

theorem contDiff_twoPencilCoefficients (j : Fin 2) :
    ContDiff ℝ ∞ (twoPencilCoefficients j) := by
  exact (contDiff_normalizedPencilCoefficients j).comp (by fun_prop)

theorem contDiff_jointRealPencil (n : ℕ) :
    ContDiff ℝ ∞ (fun z : ComplexRectBlock n n × (Fin 2 → ℝ) => complexRealPencil z.1 z.2) := by
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  change ContDiff ℝ ∞ (fun z : ComplexRectBlock n n × (Fin 2 → ℝ) =>
    z.2 0 * (z.1 a b).re + z.2 1 * (z.1 a b).im)
  let entry (z : ComplexRectBlock n n × (Fin 2 → ℝ)) := z.1 a b
  have smE : ContDiff ℝ ∞ entry := (contDiff_apply ℝ (fun _ : Fin n => ℂ) b).comp
    ((contDiff_apply ℝ (fun _ : Fin n => Fin n → ℂ) a).comp contDiff_fst)
  have coeff (j : Fin 2) : ContDiff ℝ ∞ (fun z : ComplexRectBlock n n × (Fin 2 → ℝ) => z.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) j).comp contDiff_snd
  exact ((coeff 0).mul (Complex.reCLM.contDiff.comp smE)).add ((coeff 1).mul (Complex.imCLM.contDiff.comp smE))

/-- A branch records an actual three-by-three radical minor, or the
original pair of square equations. The menu is finite even for n < 3. -/
abbrev ComplexOrdinaryBranch (n : ℕ) :=
  Option (Fin 2 × (Fin 3 ↪ Fin n) × (Fin 3 ↪ Fin n))

def complexOrdinaryBranchRank {n : ℕ} : ComplexOrdinaryBranch n → ℕ
  | none => 2
  | some _ => 3

def complexOrdinaryBranchFree {n : ℕ} : ComplexOrdinaryBranch n → ℕ
  | none => 0
  | some _ => 1

abbrev ComplexOrdinaryBranchCoordinates {n : ℕ} (b : ComplexOrdinaryBranch n) :=
  Fin (complexOrdinaryBranchFree b) → ℝ

/-- The branch equations only use their own first, the same witness,
and their own normalized-pencil coordinate. -/
def complexOrdinaryBranchNormal {n d : ℕ} (b : ComplexOrdinaryBranch n) :
    PrefixStallNormal (ComplexRectBlock n n × ComplexOrdinaryBranchCoordinates b)
      n d (complexOrdinaryBranchRank b) :=
  match b with
  | none => .squares (fun z => complexRealSquareForms z.1.1)
  | some (j,rows,cols) => .radical rows cols
      (fun z => complexRealPencil z.1.1 (twoPencilCoefficients j (z.1.2 ⟨0,Nat.zero_lt_one⟩)))

theorem complexOrdinaryBranchNormal_smooth {n d : ℕ} (b : ComplexOrdinaryBranch n) :
    (complexOrdinaryBranchNormal (d := d) b).IsSmooth := by
  cases b with
  | none =>
      exact (contDiff_complexRealSquareForms n).comp (contDiff_fst.comp contDiff_fst)
  | some v =>
      rcases v with ⟨j,rows,cols⟩
      let X := (ComplexRectBlock n n × (Fin 1 → ℝ)) × (Fin d → Fin n → ℝ)
      have smD : ContDiff ℝ ∞ (fun z : X => z.1.1) := contDiff_fst.comp contDiff_fst
      have smU : ContDiff ℝ ∞ (fun z : X => z.1.2 (0:Fin 1)) :=
        (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp (contDiff_snd.comp contDiff_fst)
      exact (contDiff_jointRealPencil n).comp (smD.prodMk ((contDiff_twoPencilCoefficients j).comp smU))

/-- Every actual zero is in this finite regular menu. The singular
branch chooses a nonzero minor of size three from the actual pencil
member. No abstract normal chart is supplied by the caller. -/
theorem complexOrdinary_zero_has_branch {n d : ℕ} (D : ComplexRectBlock n n)
    (hs : (Matrix.of D).IsSymm)
    (hmin : ∀ t : Fin 2 → ℝ, t ≠ 0 → 3 ≤ (Matrix.of (complexRealPencil D t)).rank)
    (prior : Fin d → Fin n → ℝ) (x : Fin n → ℝ)
    (hz : complexCoordinateSquare D x = 0) :
    ∃ (b : ComplexOrdinaryBranch n) (u : ComplexOrdinaryBranchCoordinates b),
      (complexOrdinaryBranchNormal b).equation ((D,u),(prior,x)) = 0 ∧
      (complexOrdinaryBranchNormal b).RegularAt ((D,u),(prior,x)) := by
  obtain hreg | ⟨j,t,ht,hrad⟩ := pencil_regular_or_normalized_radical
    (complexRealSquareForms D)
    (fun i => coordinateStress_symm _ (complexRealPair_symm D hs i)) x
  · exact ⟨none,0,complexRealSquareForms_zero D x hz,hreg⟩
  · let u := t j.rev
    have hu : twoPencilCoefficients j u = t := twoPencilCoefficients_represents j t ht
    have ht0 : t ≠ 0 := by
      rw [← hu]
      exact twoPencilCoefficients_ne_zero j u
    let A := complexRealPencil D t
    have hA : (Matrix.of A).IsSymm := complexRealPencil_symm D hs t
    have hcoordinate : coordinateStress n A = pencilForm (complexRealSquareForms D) t := by
      change coordinateStress n (complexRealPencil D t)=_
      rw [← complexRealPair_combination D t]
      simp only [map_sum,map_smul,pencilForm,complexRealSquareForms]
    have hzero : (Matrix.of A).mulVec x = 0 :=
      (coordinateStress_radical_iff A hA x).mp (hcoordinate.symm ▸ hrad)
    obtain ⟨rows,cols,hpivot⟩ := existsRectangularMinorOfLE (Matrix.of A) (hmin t ht0)
    refine ⟨some (j,rows,cols),(fun _ => u),?_,?_⟩
    · change selectedRadicalRows rows (complexRealPencil D (twoPencilCoefficients j u)) x = 0
      rw [hu]
      funext i
      simpa only [selectedRadicalRows_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,A,Pi.zero_apply]
        using congrFun hzero (rows i)
    · change ((Matrix.of (complexRealPencil D (twoPencilCoefficients j u))).submatrix rows cols).det ≠ 0
      rwa [hu]

abbrev ComplexOrdinaryCoordinates {n m : ℕ} (mode : Fin m → ComplexOrdinaryBranch n) :=
  (i : Fin m) → ComplexOrdinaryBranchCoordinates (mode i)

theorem complexOrdinaryCoordinates_finrank {n m : ℕ}
    (mode : Fin m → ComplexOrdinaryBranch n) :
    Module.finrank ℝ (ComplexOrdinaryCoordinates mode) =
      ∑ i, complexOrdinaryBranchFree (mode i) := by
  change Module.finrank ℝ ((i : Fin m) → Fin (complexOrdinaryBranchFree (mode i)) → ℝ)=_
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => Module.finrank_fin_fun ℝ

/-- The full real projective fee is charged. Each singular position
contributes one extra equation and exactly one extra witness variable. -/
theorem complexOrdinaryBranch_rankBill {n m : ℕ}
    (mode : Fin m → ComplexOrdinaryBranch n) :
    (∑ i, complexOrdinaryBranchRank (mode i)) =
      2*m + Module.finrank ℝ (ComplexOrdinaryCoordinates mode) := by
  rw [complexOrdinaryCoordinates_finrank]
  have hi (i : Fin m) : complexOrdinaryBranchRank (mode i) =
      2 + complexOrdinaryBranchFree (mode i) := by
    cases mode i <;> rfl
  simp_rw [hi]
  simp [Finset.sum_add_distrib,Nat.mul_comm]

/-- One common finite branch pattern covers the entire ordinary tuple. -/
theorem complexOrdinary_tuple_has_branches {n m : ℕ}
    (D : ComplexRectBlock n n) (hs : (Matrix.of D).IsSymm)
    (hmin : ∀ t : Fin 2 → ℝ, t ≠ 0 → 3 ≤ (Matrix.of (complexRealPencil D t)).rank)
    (first : Fin m → Fin n → ℝ) (hz : ∀ i, complexCoordinateSquare D (first i) = 0) :
    ∃ (mode : Fin m → ComplexOrdinaryBranch n) (u : ComplexOrdinaryCoordinates mode),
      ∀ i, (complexOrdinaryBranchNormal (mode i)).equation
          ((D,u i),(priorFirsts i first,first i)) = 0 ∧
        (complexOrdinaryBranchNormal (mode i)).RegularAt
          ((D,u i),(priorFirsts i first,first i)) := by
  choose mode u hu using fun i : Fin m =>
    complexOrdinary_zero_has_branch D hs hmin (priorFirsts i first) (first i) (hz i)
  exact ⟨mode,u,hu⟩

namespace PrefixStallNormal

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {n d r : ℕ}

/-- Read an ancillary component without changing the actual ordinary
first or any of the preceding firsts. -/
def comapMark (branch : PrefixStallNormal A n d r) (read : B → A) :
    PrefixStallNormal B n d r :=
  match branch with
  | .squares Q => .squares (fun z => Q (read z.1,z.2))
  | .radical rows cols D => .radical rows cols (fun z => D (read z.1,z.2))

@[simp] theorem comapMark_equation (branch : PrefixStallNormal A n d r) (read : B → A)
    (z : B × ((Fin d → Fin n → ℝ) × (Fin n → ℝ))) :
    (branch.comapMark read).equation z = branch.equation (read z.1,z.2) := by
  cases branch <;> rfl

@[simp] theorem comapMark_regularAt (branch : PrefixStallNormal A n d r) (read : B → A)
    (z : B × ((Fin d → Fin n → ℝ) × (Fin n → ℝ))) :
    (branch.comapMark read).RegularAt z ↔ branch.RegularAt (read z.1,z.2) := by
  cases branch <;> rfl

theorem comapMark_smooth (branch : PrefixStallNormal A n d r) (read : B → A)
    (hbranch : branch.IsSmooth) (hread : ContDiff ℝ ∞ read) :
    (branch.comapMark read).IsSmooth := by
  cases branch with
  | squares Q =>
      change ContDiff ℝ ∞ Q at hbranch
      exact hbranch.comp ((hread.comp contDiff_fst).prodMk contDiff_snd)
  | radical rows cols D =>
      change ContDiff ℝ ∞ D at hbranch
      exact hbranch.comp ((hread.comp contDiff_fst).prodMk contDiff_snd)

end PrefixStallNormal

def complexOrdinaryPatternRead {n m : ℕ} (mode : Fin m → ComplexOrdinaryBranch n) (i : Fin m) :
    (ComplexRectBlock n n × ComplexOrdinaryCoordinates mode) →L[ℝ]
      (ComplexRectBlock n n × ComplexOrdinaryBranchCoordinates (mode i)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

def complexOrdinaryPatternNormal {n m : ℕ} (mode : Fin m → ComplexOrdinaryBranch n) (i : Fin m) :
    PrefixStallNormal (ComplexRectBlock n n × ComplexOrdinaryCoordinates mode)
      n i.val (complexOrdinaryBranchRank (mode i)) :=
  (complexOrdinaryBranchNormal (mode i)).comapMark (complexOrdinaryPatternRead mode i)

theorem complexOrdinaryPatternNormal_smooth {n m : ℕ}
    (mode : Fin m → ComplexOrdinaryBranch n) (i : Fin m) :
    (complexOrdinaryPatternNormal mode i).IsSmooth :=
  PrefixStallNormal.comapMark_smooth _ _ (complexOrdinaryBranchNormal_smooth _)
    (complexOrdinaryPatternRead mode i).contDiff

section ExtraWitness

variable {P X W D J : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Forget only the newly adjoined witness coordinates. -/
def ordinarySourcePullback : (P × (X × W)) →L[ℝ] (P × X) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ X W).comp (ContinuousLinearMap.snd ℝ P (X × W)))

/-- Adjoining a normalized-pencil coordinate leaves the actual raw
first lifting directions intact and keeps the ancillary witness fixed.
This is an identity of genuine derivatives of the extended maps. -/
theorem ordinary_lift_with_extra_witness (read : P × X → J) (data : P × X → D)
    (z : P × (X × W))
    (hread : DifferentiableAt ℝ read (z.1,z.2.1))
    (hdata : DifferentiableAt ℝ data (z.1,z.2.1))
    (hlift : ∀ u : J, ∃ t : P,
      fderiv ℝ read (z.1,z.2.1) (t,0) = u ∧ fderiv ℝ data (z.1,z.2.1) (t,0) = 0) :
    ∀ u : J, ∃ t : P,
      fderiv ℝ (fun y : P × (X × W) => read (y.1,y.2.1)) z (t,0) = u ∧
      fderiv ℝ (fun y : P × (X × W) => (data (y.1,y.2.1),y.2.2)) z (t,0) = 0 := by
  let pull : (P × (X × W)) →L[ℝ] (P × X) := ordinarySourcePullback
  let witness : (P × (X × W)) →L[ℝ] W :=
    (ContinuousLinearMap.snd ℝ X W).comp (ContinuousLinearMap.snd ℝ P (X × W))
  have hr : HasFDerivAt (fun y : P × (X × W) => read (y.1,y.2.1))
      ((fderiv ℝ read (z.1,z.2.1)).comp pull) z :=
    hread.hasFDerivAt.comp z pull.hasFDerivAt
  have hd : HasFDerivAt (fun y : P × (X × W) => data (y.1,y.2.1))
      ((fderiv ℝ data (z.1,z.2.1)).comp pull) z :=
    hdata.hasFDerivAt.comp z pull.hasFDerivAt
  have hw : HasFDerivAt (fun y : P × (X × W) => y.2.2) witness z := witness.hasFDerivAt
  intro u
  obtain ⟨t,ht,hzero⟩ := hlift u
  refine ⟨t,?_,?_⟩
  · rw [hr.fderiv]
    exact ht
  · rw [(hd.prodMk hw).fderiv]
    change (fderiv ℝ data (z.1,z.2.1) (t,0),0) = 0
    rw [hzero]
    rfl

end ExtraWitness

section Elimination

variable {p n m : ℕ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Eliminate one finite branch pattern on the original raw parameter
space. Its witness coordinates are actual real coordinates, and their
full dimension is paid by the third row on every radical branch. -/
theorem complexOrdinaryPattern_projection_null
    (mode : Fin m → ComplexOrdinaryBranch n)
    (D : (Fin p → ℝ) × X → ComplexRectBlock n n)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) (hjet : ContDiffOn ℝ ∞ jet U)
    (R : Set ((Fin p → ℝ) × X)) (hRU : R ⊆ U)
    (hlift : ∀ z ∈ R, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ D z (t,0) = 0)
    (hfee : Module.finrank ℝ X < 2*m) :
    volume {t : Fin p → ℝ | ∃ x, (t,x) ∈ R ∧
      ∃ u : ComplexOrdinaryCoordinates mode, ∀ i,
        (complexOrdinaryBranchNormal (mode i)).equation
          ((D (t,x),u i),(priorFirsts i (jet (t,x)),jet (t,x) i)) = 0 ∧
        (complexOrdinaryBranchNormal (mode i)).RegularAt
          ((D (t,x),u i),(priorFirsts i (jet (t,x)),jet (t,x) i))} = 0 := by
  let W := ComplexOrdinaryCoordinates mode
  let pull : ((Fin p → ℝ) × (X × W)) →L[ℝ] ((Fin p → ℝ) × X) := ordinarySourcePullback
  let read := fun z : (Fin p → ℝ) × (X × W) => jet (pull z)
  let data := fun z : (Fin p → ℝ) × (X × W) => (D (pull z),z.2.2)
  let V := pull ⁻¹' U
  have hV : IsOpen V := hU.preimage pull.continuous
  have hread : ContDiffOn ℝ ∞ read V := hjet.comp pull.contDiff.contDiffOn (fun _ hz => hz)
  have hdata : ContDiffOn ℝ ∞ data V :=
    (hD.comp pull.contDiff.contDiffOn (fun _ hz => hz)).prodMk (by fun_prop)
  let bad : Set ((Fin p → ℝ) × (X × W)) := {z | pull z ∈ R ∧ ∀ i,
    (complexOrdinaryBranchNormal (mode i)).equation
      ((D (pull z),z.2.2 i),(priorFirsts i (read z),read z i)) = 0 ∧
    (complexOrdinaryBranchNormal (mode i)).RegularAt
      ((D (pull z),z.2.2 i),(priorFirsts i (read z),read z i))}
  have hnull : volume (Prod.fst '' bad) = 0 := by
    apply selectedPencilStalls_projection_null_of_fixed_ancillary
      (fun i => complexOrdinaryBranchRank (mode i)) (complexOrdinaryPatternNormal mode)
      (complexOrdinaryPatternNormal_smooth mode) read data V hV hread hdata bad
    · intro z hz
      refine ⟨hRU hz.1,?_,?_⟩
      · funext i
        change ((complexOrdinaryBranchNormal (mode i)).comapMark (complexOrdinaryPatternRead mode i)).equation
          (data z,(priorFirsts i (read z),read z i))=0
        rw [PrefixStallNormal.comapMark_equation]
        exact (hz.2 i).1
      · intro i
        change ((complexOrdinaryBranchNormal (mode i)).comapMark (complexOrdinaryPatternRead mode i)).RegularAt
          (data z,(priorFirsts i (read z),read z i))
        exact (PrefixStallNormal.comapMark_regularAt _ _ _).mpr (hz.2 i).2
    · intro z hz
      exact ordinary_lift_with_extra_witness jet D z
        ((hjet.contDiffAt (hU.mem_nhds (hRU hz.1))).differentiableAt (by simp))
        ((hD.contDiffAt (hU.mem_nhds (hRU hz.1))).differentiableAt (by simp))
        (hlift (pull z) hz.1)
    · rw [Module.finrank_prod,complexOrdinaryBranch_rankBill]
      exact Nat.add_lt_add_right hfee _
  apply measure_mono_null _ hnull
  rintro t ⟨x,hx,u,hu⟩
  exact ⟨(t,(x,u)),⟨hx,hu⟩,rfl⟩

/-- All regular and singular branches have null projection. This uses
actual complex square zeroes and an actual rank-three reserve in every
nonzero real pencil direction. No normal-map, codimension, or algebraic
real-locus assertion appears as an input. -/
theorem complexOrdinaryPair_projection_null
    (D : (Fin p → ℝ) × X → ComplexRectBlock n n)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) (hjet : ContDiffOn ℝ ∞ jet U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ (Matrix.of (D z)).IsSymm ∧
      (∀ t : Fin 2 → ℝ, t ≠ 0 → 3 ≤ (Matrix.of (complexRealPencil (D z) t)).rank) ∧
      ∀ i, complexCoordinateSquare (D z) (jet z i) = 0)
    (hlift : ∀ z ∈ R, ∀ v : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = v ∧ fderiv ℝ D z (t,0) = 0)
    (hfee : Module.finrank ℝ X < 2*m) : volume (Prod.fst '' R) = 0 := by
  let bad (mode : Fin m → ComplexOrdinaryBranch n) := {t : Fin p → ℝ |
    ∃ x, (t,x) ∈ R ∧ ∃ u : ComplexOrdinaryCoordinates mode, ∀ i,
      (complexOrdinaryBranchNormal (mode i)).equation
        ((D (t,x),u i),(priorFirsts i (jet (t,x)),jet (t,x) i)) = 0 ∧
      (complexOrdinaryBranchNormal (mode i)).RegularAt
        ((D (t,x),u i),(priorFirsts i (jet (t,x)),jet (t,x) i))}
  have hnull (mode : Fin m → ComplexOrdinaryBranch n) : volume (bad mode) = 0 :=
    complexOrdinaryPattern_projection_null mode D jet U hU hD hjet R
      (fun z hz => (hrelevant z hz).1) hlift hfee
  apply measure_mono_null _ (measure_iUnion_null hnull)
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨_,hs,hmin,hzero⟩ := hrelevant z hz
  obtain ⟨mode,u,hu⟩ := complexOrdinary_tuple_has_branches (D z) hs hmin (jet z) hzero
  exact mem_iUnion.mpr ⟨mode,z.2,hz,u,hu⟩

end Elimination

section ComplexRankElection

variable {p n m : ℕ} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem complexChartOrdinaryNull {r : ℕ}
    (e : (Fin r ⊕ Fin (n-r)) ≃ Fin n) (j : Sym2 (Fin r))
    (O : Set X) (hO : IsOpen O) (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun a => jet (a,x)) t))
    (excluded : Set (Fin p → ℝ))
    (hreal : ∀ t, t ∉ excluded → ∀ x ∈ O, ∀ P : RectBlock n n,
      (Matrix.of P).IsSymm → P ≠ 0 →
      (∀ i, coordinateStress n P (jet (t,x) i) (jet (t,x) i) = 0) → 3 ≤ (Matrix.of P).rank)
    (hfee : Module.finrank ℝ X + 2*((r+1).choose 2 - 1 + r*(n-r)) < 2*m) :
    volume {t : Fin p → ℝ | t ∉ excluded ∧ ∃ x ∈ O,
      ∃ w : ComplexStressRankParameters j (n-r),
        complexImagPartMap n (complexStressRankChart e j w) ≠ 0 ∧
        ∀ i, complexCoordinateSquare (complexStressRankChart e j w) (jet (t,x) i) = 0} = 0 := by
  let W := ComplexStressRankParameters j (n-r)
  let T := O ×ˢ (univ : Set W)
  let U := (univ : Set (Fin p → ℝ)) ×ˢ T
  let D : ((Fin p → ℝ) × (X × W)) → ComplexRectBlock n n := fun z a b => complexStressRankChart e j z.2.2 a b
  let read := fun z : (Fin p → ℝ) × (X × W) => jet (z.1,z.2.1)
  let B : Set ((Fin p → ℝ) × (X × W)) := {z | z.1 ∉ excluded ∧ z.2.1 ∈ O ∧
    complexImagPartMap n (D z) ≠ 0 ∧ ∀ i, complexCoordinateSquare (D z) (read z i) = 0}
  have hU : IsOpen U := isOpen_univ.prod (hO.prod isOpen_univ)
  have hD : ContDiff ℝ ∞ D := (contDiff_complexStressRankChart e j).comp (contDiff_snd.comp contDiff_snd)
  have hread : ContDiffOn ℝ ∞ read U := by
    apply hjet.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    exact fun z hz => ⟨mem_univ _,hz.2.1⟩
  have hnull : volume (Prod.fst '' B) = 0 := by
    apply complexOrdinaryPair_projection_null D read U hU hD.contDiffOn hread B
    · intro z hz
      obtain ⟨a,b,hu⟩ := complexStressRankChart_unit_entry e j z.2.2
      refine ⟨⟨mem_univ _,hz.2.1,mem_univ _⟩,complexStressRankChart_symm _ _ _,?_,hz.2.2.2⟩
      exact complexWitness_realPencil_reserve (D z) (complexStressRankChart_symm _ _ _)
        a b hu hz.2.2.1 (read z) hz.2.2.2 (hreal z.1 hz.1 z.2.1 hz.2.1)
    · intro z hz v
      have hzU : z ∈ U := ⟨mem_univ _,hz.2.1,mem_univ _⟩
      have hdread := (hread.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
      have hddata := hD.differentiable (by simp) z
      have hf := (hdread.hasFDerivAt.comp z.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
      have hg := (hddata.hasFDerivAt.comp z.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
      have hg0 : fderiv ℝ (D ∘ fun t : Fin p → ℝ => (t,z.2)) z.1 = 0 :=
        (hasFDerivAt_const (𝕜 := ℝ) (D z : ComplexRectBlock n n) z.1).fderiv
      obtain ⟨t,ht⟩ := hsub z.1 z.2.1 hz.2.1 v
      refine ⟨t,?_,?_⟩
      · exact (DFunLike.congr_fun hf t).symm.trans ht
      · have hh := DFunLike.congr_fun hg t
        rw [hg0] at hh
        exact hh.symm
    · rw [Module.finrank_prod,complexStressRankParameters_realDimension]
      exact hfee
  apply measure_mono_null _ hnull
  rintro t ⟨ht,x,hx,w,him,hzero⟩
  exact ⟨(t,(x,w)),⟨ht,hx,him,hzero⟩,rfl⟩

/-- Low complex rank is excluded in the original real parameter space.
A real ordinary exclusion is proved first. It supplies the rank-three
reserve for every nonreal normalized witness, while a real normalized
witness contradicts that first exclusion directly. Both parts use the
same ordinary list and the same original parameter; no new scalar
functions or complex perturbation parameters are introduced. -/
theorem lowComplexSymmetricRank_projection_null (R : ℕ) (hR : 2 ≤ R)
    (O : Set X) (hO : IsOpen O) (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun a => jet (a,x)) t))
    (hfee : ∀ r ≤ R, Module.finrank ℝ X + ((r+1).choose 2 - 1 + r*(n-r)) < m) :
    volume {t : Fin p → ℝ | ∃ x ∈ O, ∃ P : Matrix (Fin n) (Fin n) ℂ,
      P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ R ∧
      ∀ i, complexCoordinateSquare P (jet (t,x) i) = 0} = 0 := by
  let realBad := {t : Fin p → ℝ | ∃ x ∈ O, ∃ P : Matrix (Fin n) (Fin n) ℝ,
    P ≠ 0 ∧ P.IsSymm ∧ P.rank ≤ R ∧
    ∀ i, coordinateStress n P (jet (t,x) i) (jet (t,x) i) = 0}
  have hrealNull : volume realBad = 0 :=
    lowRealSymmetricRank_projection_null R O hO jet hjet hsub (by simpa using hfee)
  have hreserve (t : Fin p → ℝ) (ht : t ∉ realBad) (x : X) (hx : x ∈ O)
      (P : RectBlock n n) (hs : (Matrix.of P).IsSymm) (hnz : P ≠ 0)
      (hz : ∀ i, coordinateStress n P (jet (t,x) i) (jet (t,x) i) = 0) :
      3 ≤ (Matrix.of P).rank := by
    have hnot : ¬ (Matrix.of P).rank ≤ R := fun hr => ht ⟨x,hx,P,hnz,hs,hr,hz⟩
    omega
  let bad (r : Fin (R+1)) (e : (Fin r.val ⊕ Fin (n-r.val)) ≃ Fin n)
      (j : Sym2 (Fin r.val)) := {t : Fin p → ℝ | t ∉ realBad ∧ ∃ x ∈ O,
        ∃ w : ComplexStressRankParameters j (n-r.val),
          complexImagPartMap n (complexStressRankChart e j w) ≠ 0 ∧
          ∀ i, complexCoordinateSquare (complexStressRankChart e j w) (jet (t,x) i) = 0}
  have hbad (r : Fin (R+1)) (e : (Fin r.val ⊕ Fin (n-r.val)) ≃ Fin n)
      (j : Sym2 (Fin r.val)) : volume (bad r e j) = 0 := by
    apply complexChartOrdinaryNull e j O hO jet hjet hsub realBad hreserve
    have hf := hfee r.val (by omega)
    omega
  have hunion := measure_iUnion_null fun r => measure_iUnion_null fun e =>
    measure_iUnion_null (hbad r e)
  have htotal : volume (realBad ∪ (⋃ r, ⋃ e, ⋃ j, bad r e j)) = 0 := measure_union_null hrealNull hunion
  apply measure_mono_null _ htotal
  rintro t ⟨x,hx,P,hnz,hs,hr,hzero⟩
  by_cases ht : t ∈ realBad
  · exact Or.inl ht
  · right
    obtain ⟨e,j,w,s,hs0,hw⟩ := exists_complexStressRankChart P hs hnz
    let r : Fin (R+1) := ⟨P.rank,by omega⟩
    let D := complexStressRankChart e j w
    have hDzero (i : Fin m) : complexCoordinateSquare D (jet (t,x) i) = 0 := by
      have array : (fun a b => D a b) = s • (fun a b => P a b : ComplexRectBlock n n) := by
        funext a b
        exact congrFun (congrFun hw a) b
      change complexCoordinateSquare (fun a b => D a b) (jet (t,x) i)=0
      have base : complexCoordinateSquare (fun a b => P a b) (jet (t,x) i)=0 := hzero i
      rw [array,complexCoordinateSquare_smul,base,mul_zero]
    have him : complexImagPartMap n D ≠ 0 := by
      intro hdimag
      let A : Matrix (Fin n) (Fin n) ℝ := complexRealPartMap n D
      have hmap : A.map (algebraMap ℝ ℂ) = D := by
        ext a b
        apply Complex.ext
        · rfl
        · have hh := congrFun (congrFun hdimag a) b
          exact hh.symm
      have hrankD : D.rank = P.rank := by
        dsimp [D]
        rw [hw,Matrix.rank_smul_of_mem_nonZeroDivisors P
          (mem_nonZeroDivisors_of_ne_zero hs0)]
      have hArank : A.rank ≤ R :=
        (realMatrixRank_le_complexRank A).trans (by rw [hmap,hrankD]; exact hr)
      obtain ⟨a,b,hunit⟩ := complexStressRankChart_unit_entry e j w
      have hAne : A ≠ 0 := by
        intro hA
        have hh := congrFun (congrFun hA a) b
        change (D a b).re = 0 at hh
        change D a b = 1 at hunit
        rw [hunit] at hh
        norm_num at hh
      apply ht
      refine ⟨x,hx,A,hAne,complexRealPart_symm D (complexStressRankChart_symm _ _ _),hArank,?_⟩
      exact fun i => ((complexCoordinateSquare_zero_parts D (jet (t,x) i)).mp (hDzero i)).1
    exact mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨j,ht,x,hx,w,him,hDzero⟩⟩⟩

end ComplexRankElection

end CriticalEmbedding.Coefficients
