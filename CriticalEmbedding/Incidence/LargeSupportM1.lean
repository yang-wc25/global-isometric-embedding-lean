import CriticalEmbedding.Incidence.BaselineDetectorElection
import CriticalEmbedding.Coefficients.MaterialRawScores
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull

/-!
# The large-unrelated-support M1 incidence

The variables below are the genuine independently variable ordinary firsts.
Their scalar coefficients have arbitrary signs. At fixed normalized row
coefficients, pulse, angles and both nuisance outputs, their differential
fills the whole space of symmetric tensors. The other contribution is kept
fixed to first order in the same lifted parameter direction.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.LargeSupport

open Matrix Set MeasureTheory CriticalEmbedding.Coefficients
open scoped Classical BigOperators ContDiff

variable {n p q m : ℕ} {J : Type*} [Fintype J]

private theorem exists_ordered_pair (s : Sym2 (Fin n)) : ∃ a : Fin n × Fin n, Sym2.mk a.1 a.2 = s :=
  Sym2.ind (fun i j => ⟨(i,j),rfl⟩) s

/-- Pick only the order of a symmetric coordinate. All square expressions
and their derivatives are independent of this order. -/
private def orderedPair (s : Sym2 (Fin n)) := (exists_ordered_pair s).choose

private theorem orderedPair_spec (s : Sym2 (Fin n)) : Sym2.mk (orderedPair s).1 (orderedPair s).2 = s :=
  (exists_ordered_pair s).choose_spec

abbrev Jet (J : Type*) (n : ℕ) := J → Fin n → ℝ

/-- The fixed-coefficient ordinary-square contribution in exactly N
unordered material coordinates. -/
def ordinarySquares (w : J → ℝ) (g : Jet J n) (s : Sym2 (Fin n)) : ℝ :=
  ∑ j, w j * (g j (orderedPair s).1 * g j (orderedPair s).2)

private def read (i : J) (a : Fin n) : Jet J n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) a : (Fin n → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) i : Jet J n →L[ℝ] (Fin n → ℝ))

/-- Differentiate the actual squares of the ordinary covectors in both
slots. No independent variable is introduced for a derived public sum. -/
def ordinaryDerivative (w : J → ℝ) (g : Jet J n) : Jet J n →L[ℝ] SymmetricPivotCoordinates n :=
  ContinuousLinearMap.pi fun s => ∑ j, w j • (g j (orderedPair s).1 • read j (orderedPair s).2 +
    g j (orderedPair s).2 • read j (orderedPair s).1)

theorem hasFDerivAt_ordinarySquares (w : J → ℝ) (g : Jet J n) :
    HasFDerivAt (ordinarySquares w) (ordinaryDerivative w g) g := by
  apply hasFDerivAt_pi.mpr
  intro s
  have each (i : J) : HasFDerivAt
      (fun x : Jet J n => w i * (x i (orderedPair s).1 * x i (orderedPair s).2))
      (w i • (g i (orderedPair s).1 • read i (orderedPair s).2 +
        g i (orderedPair s).2 • read i (orderedPair s).1)) g :=
    ((read (J := J) i (orderedPair s).1).hasFDerivAt.mul
      (read i (orderedPair s).2).hasFDerivAt).const_smul (w i)
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun i _ => each i)
  have he : (∑ i, fun x : Jet J n => w i * (x i (orderedPair s).1 * x i (orderedPair s).2)) =
      fun x => ordinarySquares w x s := by
    funext x
    simp only [Finset.sum_apply,ordinarySquares]
  rw [he] at hsum
  exact hsum

private theorem derivative_entry (w : J → ℝ) (g v : Jet J n) (s : Sym2 (Fin n)) :
    ordinaryDerivative w g v s = ∑ j, w j * (g j (orderedPair s).1 * v j (orderedPair s).2 +
      g j (orderedPair s).2 * v j (orderedPair s).1) := by
  simp [ordinaryDerivative,read,ContinuousLinearMap.sum_apply,mul_add]

/-- Spanning covectors and nonzero true coefficients suffice, with either
sign. For each target column choose coefficients in the actual spanning
firsts, then divide each lifted input by twice its own row coefficient. -/
theorem ordinaryDerivative_surjective (w : J → ℝ) (g : Jet J n) (hw : ∀ i, w i ≠ 0)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤) : Function.Surjective (ordinaryDerivative w g) := by
  classical
  let P : Matrix (Fin n) J ℝ := fun a i => g i a
  have hsur : Function.Surjective P.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin]
    exact hspan
  intro H
  choose c hc using (fun b : Fin n => hsur (fun a => H (Sym2.mk a b)))
  have hcol (a b : Fin n) : (∑ i, g i a * c b i) = H (Sym2.mk a b) := congrFun (hc b) a
  let v : Jet J n := fun i b => c b i / (2 * w i)
  refine ⟨v,?_⟩
  funext s
  let a := (orderedPair s).1
  let b := (orderedPair s).2
  rw [derivative_entry]
  change (∑ i, w i * (g i a * v i b + g i b * v i a)) = H s
  have each (i : J) : w i * (g i a * v i b + g i b * v i a) = (g i a * c b i + g i b * c a i) / 2 := by
    dsimp [v]
    field_simp [hw i] <;> ring
  simp_rw [each]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hcol a b, hcol b a, Sym2.eq_swap (a := b) (b := a)]
  have hs : Sym2.mk a b = s := orderedPair_spec s
  rw [hs]
  ring

theorem contDiff_joint_squares :
    ContDiff ℝ ∞ (fun z : (J → ℝ) × Jet J n => ordinarySquares z.1 z.2) := by
  apply contDiff_pi.mpr
  intro s
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ ∞ (fun z : (J → ℝ) × Jet J n =>
    z.1 i * (z.2 i (orderedPair s).1 * z.2 i (orderedPair s).2))
  fun_prop

section Chart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Material coordinates for a chart of marks: normalized row coefficients,
pulse, angles, and nuisance master vectors are included in `X` and remain
fixed while the raw parameters vary. `rest` is allowed to depend on these
parameters as well as the mark. -/
def equation (w : X → J → ℝ) (rest : (Fin p → ℝ) × X → SymmetricPivotCoordinates n)
    (jet : (Fin p → ℝ) × X → Jet J n) (z : (Fin p → ℝ) × X) : SymmetricPivotCoordinates n :=
  rest z + ordinarySquares (w z.2) (jet z)

private theorem smooth_equation (O : Set X) (w : X → J → ℝ)
    (rest : (Fin p → ℝ) × X → SymmetricPivotCoordinates n) (jet : (Fin p → ℝ) × X → Jet J n)
    (hw : ContDiffOn ℝ ∞ w O) (hr : ContDiffOn ℝ ∞ rest (univ ×ˢ O))
    (hj : ContDiffOn ℝ ∞ jet (univ ×ˢ O)) : ContDiffOn ℝ ∞ (equation w rest jet) (univ ×ˢ O) := by
  have hw' : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => w z.2) (univ ×ˢ O) :=
    hw.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  exact hr.add (contDiff_joint_squares.comp_contDiffOn (hw'.prodMk hj))

/-- Fiber-preserving lifts of the true ordinary firsts fill all N normal
equations at a zero. Only the independent variations in the original finite
family are used; the derivative of the remaining actual summands is set to
zero by those same directions. -/
theorem equation_derivative_surjective (w : X → J → ℝ)
    (rest : (Fin p → ℝ) × X → SymmetricPivotCoordinates n) (jet : (Fin p → ℝ) × X → Jet J n)
    (z : (Fin p → ℝ) × X) (hr : DifferentiableAt ℝ rest z) (hj : DifferentiableAt ℝ jet z)
    (he : DifferentiableAt ℝ (equation w rest jet) z) (hnz : ∀ i, w z.2 i ≠ 0)
    (hspan : Submodule.span ℝ (Set.range (jet z)) = ⊤)
    (hlift : ∀ v : Jet J n, ∃ h : Fin p → ℝ,
      fderiv ℝ rest z (h,0) = 0 ∧ fderiv ℝ jet z (h,0) = v) :
    Function.Surjective (fderiv ℝ (equation w rest jet) z) := by
  let insert : (Fin p → ℝ) → (Fin p → ℝ) × X := fun q => (q,z.2)
  have ins : HasFDerivAt insert (ContinuousLinearMap.inl ℝ (Fin p → ℝ) X) z.1 := hasFDerivAt_prodMk_left _ _
  have r' := hr.hasFDerivAt.comp z.1 ins
  have j' := hj.hasFDerivAt.comp z.1 ins
  have eq' := (he.hasFDerivAt.comp z.1 ins).fderiv
  have finite := (r'.add ((hasFDerivAt_ordinarySquares (w z.2) (jet z)).comp z.1 j')).fderiv
  have heq : (fderiv ℝ (equation w rest jet) z).comp (ContinuousLinearMap.inl ℝ (Fin p → ℝ) X) =
      (fderiv ℝ rest z).comp (ContinuousLinearMap.inl ℝ (Fin p → ℝ) X) +
      (ordinaryDerivative (w z.2) (jet z)).comp ((fderiv ℝ jet z).comp (ContinuousLinearMap.inl ℝ (Fin p → ℝ) X)) :=
    eq'.symm.trans finite
  intro H
  obtain ⟨v,hv⟩ := ordinaryDerivative_surjective (w z.2) (jet z) hnz hspan H
  obtain ⟨h,hrh,hjh⟩ := hlift v
  refine ⟨(h,0),?_⟩
  have hh := DFunLike.congr_fun heq h
  change fderiv ℝ (equation w rest jet) z (h,0) = fderiv ℝ rest z (h,0) +
    ordinaryDerivative (w z.2) (jet z) (fderiv ℝ jet z (h,0)) at hh
  simpa only [hrh,hjh,hv,zero_add] using hh

/-- Null parameter projection of the large ordinary-support M1 incidences
on a marked chart. The dimension charge is the complete mark dimension,
including both free nuisance outputs. The set of tested actual patterns may
have any boundary. -/
theorem large_support_projection_null (O : Set X) (hO : IsOpen O) (w : X → J → ℝ)
    (rest : (Fin p → ℝ) × X → SymmetricPivotCoordinates n) (jet : (Fin p → ℝ) × X → Jet J n)
    (hw : ContDiffOn ℝ ∞ w O) (hr : ContDiffOn ℝ ∞ rest (univ ×ˢ O)) (hj : ContDiffOn ℝ ∞ jet (univ ×ˢ O))
    (R : Set ((Fin p → ℝ) × X))
    (hR : ∀ z ∈ R, z.2 ∈ O ∧ equation w rest jet z = 0 ∧ (∀ i, w z.2 i ≠ 0) ∧
      Submodule.span ℝ (Set.range (jet z)) = ⊤)
    (hlift : ∀ z ∈ R, ∀ v : Jet J n, ∃ h : Fin p → ℝ,
      fderiv ℝ rest z (h,0) = 0 ∧ fderiv ℝ jet z (h,0) = v)
    (hdim : Module.finrank ℝ X < (n+1).choose 2) : volume (Prod.fst '' R) = 0 := by
  let W := (Set.univ : Set (Fin p → ℝ)) ×ˢ O
  have hW : IsOpen W := isOpen_univ.prod hO
  have hE := smooth_equation O w rest jet hw hr hj
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hmark,hzero,hnz,hspan⟩ := hR z hz
  have hzw : z ∈ W := ⟨mem_univ _,hmark⟩
  have hsur := equation_derivative_surjective w rest jet z
    ((hr.contDiffAt (hW.mem_nhds hzw)).differentiableAt (by simp))
    ((hj.contDiffAt (hW.mem_nhds hzw)).differentiableAt (by simp))
    ((hE.contDiffAt (hW.mem_nhds hzw)).differentiableAt (by simp)) hnz hspan (hlift z hz)
  have hdim' : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ (equation w rest jet) z).toLinearMap) := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, symmetricPivotCoordinates_finrank,
      Module.finrank_prod, Module.finrank_fin_fun]
    omega
  obtain ⟨N,hN,hzN,_,hnull⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    hW hE contDiff_fst.contDiffOn hzw hzero hdim'
  refine ⟨N,hN,hzN,measure_mono_null ?_ hnull⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨y,⟨hy.2,(hR y hy.1).2.1⟩,rfl⟩

end Chart

/-- On a support with more than `3n` true unrelated coefficients, deleting
the conditioned names still leaves a prescribed `2n`-element spanning test
list. Membership in the selected list entails a nonzero true coefficient. -/
theorem select_free_spanning_firsts (unrelated conditioned : Finset (Fin q))
    (g : Fin q → Fin n → ℝ) (t : Fin q → ℝ) (hlarge : 3*n < unrelatedCount unrelated t)
    (hbudget : conditioned.card ≤ n)
    (hspan : ∀ s : Finset (Fin q), s ⊆ unrelated → s.card = 2*n →
      Submodule.span ℝ (Set.range (fun j : s => g j.val)) = ⊤) :
    ∃ s : Finset (Fin q), s.card = 2*n ∧ s ⊆ unrelated ∧ (∀ i ∈ s, i ∉ conditioned ∧ t i ≠ 0) ∧
      Submodule.span ℝ (Set.range (fun j : s => g j.val)) = ⊤ := by
  classical
  let nonzero := unrelated.filter fun i => t i ≠ 0
  have hin : nonzero ⊆ (nonzero \ conditioned) ∪ conditioned := by
    intro i hi
    by_cases h : i ∈ conditioned
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have hle := (Finset.card_le_card hin).trans (Finset.card_union_le _ _)
  change 3*n < nonzero.card at hlarge
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq (show 2*n ≤ (nonzero \ conditioned).card by omega)
  have hsub : s ⊆ unrelated := fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hs hi)).1).1
  exact ⟨s,hcard,hsub,fun i hi => ⟨(Finset.mem_sdiff.mp (hs hi)).2,
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hs hi)).1).2⟩,hspan s hsub hcard⟩

/-- Read a material matrix in the fixed coordinate order. The only loss
of information on symmetric matrices is duplication of opposite entries. -/
def orderedEntries (A : Matrix (Fin n) (Fin n) ℝ) (s : Sym2 (Fin n)) : ℝ := A (orderedPair s).1 (orderedPair s).2

theorem orderedEntries_symmetric (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) :
    orderedEntries A = symmetricEntries A hs := by
  funext s
  have he := congrFun (congrFun (symPivot_symmetricEntries A hs) (orderedPair s).1) (orderedPair s).2
  change symmetricEntries A hs (Sym2.mk (orderedPair s).1 (orderedPair s).2) =
    A (orderedPair s).1 (orderedPair s).2 at he
  exact (orderedPair_spec s ▸ he).symm

/-- Contributions from all other names and both arbitrary nuisance outputs.
`selected` names are entirely absent from the ordinary-square part of this
remainder, which is the ancillary quantity held fixed to first order. -/
def complementReadout {k : ℕ} (selected : Finset (Fin q)) (w : Fin q → ℝ)
    (g : Fin q → Fin n → ℝ) (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (v : Fin 2 → Fin m → ℝ) : SymmetricPivotCoordinates n :=
  orderedEntries ((∑ j : {j : Fin q // j ∉ selected}, w j.val • Funded.covectorSquare (g j.val)) +
    ∑ a, combination (H a) (C.mulVec (v a)))

/-- Exact split of the material M1 polynomial on a fixed support chart.
The nuisance vectors can vary freely on the mark, while the selected raw
firsts contribute precisely the ordinary-square equation above. -/
theorem exact_split {k : ℕ} (selected : Finset (Fin q)) (w : Fin q → ℝ) (g : Fin q → Fin n → ℝ)
    (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (v : Fin 2 → Fin m → ℝ) :
    orderedEntries (combination (fun i => Funded.covectorSquare (g i)) w +
      ∑ a, combination (H a) (C.mulVec (v a))) = complementReadout selected w g H C v +
        ordinarySquares (fun j : selected => w j.val) (fun j => g j.val) := by
  classical
  funext s
  let f := fun j => w j * (g j (orderedPair s).1 * g j (orderedPair s).2)
  have hs : (∑ j : selected, f j.val) + (∑ j : {j : Fin q // j ∉ selected}, f j.val) = ∑ j, f j := by
    calc
      _ = (∑ j ∈ selected, f j) + ∑ j ∈ selectedᶜ, f j :=
        congrArg₂ (· + ·) (Finset.sum_subtype selected (fun _ => Iff.rfl) f).symm
          (Finset.sum_subtype selectedᶜ (fun j => Finset.mem_compl) f).symm
      _ = _ := Finset.sum_add_sum_compl selected f
  simp only [orderedEntries, complementReadout, combination, ordinarySquares, Matrix.sum_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Funded.covectorSquare, Matrix.of_apply]
  change (∑ j, f j) + _ = ((∑ j : {j : Fin q // j ∉ selected}, f j.val) + _) + ∑ j : selected, f j.val
  rw [← hs]
  ac_rfl

/-- Restriction of a full-source zero to the one prescribed test plane. -/
theorem restrict_evaluate {I : Type*} [Fintype I] {a : ℕ}
    (R : Matrix (Fin a) (Fin n) ℝ) (P : Matrix (Fin n) I ℝ) (A : Matrix I I ℝ) :
    evaluate (R*P) A = R * evaluate P A * R.transpose := by
  simp [evaluate,Matrix.transpose_mul,Matrix.mul_assoc]

/-- Once a common raw family has excluded the large-support incidences,
the prescribed-plane test on small supports applies to *the same* full
formal matrix. This holds for all permitted public-block coefficients. -/
theorem rank_le_two_of_two_support_tests {I : Type*} [Fintype I] {a b : ℕ}
    (P : Matrix (Fin n) I ℝ) (R : Matrix (Fin a) (Fin n) ℝ)
    (rows : Fin q → Matrix I I ℝ) (blocks : Fin b → Matrix I I ℝ) (unrelated : Finset (Fin q))
    (hsmall : FixedPlaneRankExclusion n (R*P) rows blocks unrelated)
    (t : Fin q → ℝ) (s : Fin b → ℝ)
    (hlarge : 3*n < unrelatedCount unrelated t → evaluate P (combination rows t + combination blocks s) ≠ 0)
    (hz : evaluate P (combination rows t + combination blocks s) = 0) :
    (combination rows t + combination blocks s).rank ≤ 2 := by
  have hcount : unrelatedCount unrelated t ≤ 3*n := by_contra fun h => hlarge (lt_of_not_ge h) hz
  apply hsmall t s hcount
  rw [restrict_evaluate,hz,Matrix.mul_zero,Matrix.zero_mul]

/-- Flatten both public-block labels for the existing sparse plane test. -/
def twoTypeBlocks {I : Type*} {k : ℕ} (H : Fin 2 → Fin k → Matrix I I ℝ) (j : Fin (2*k)) : Matrix I I ℝ :=
  H (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

private theorem twoTypeCombination {I : Type*} {k : ℕ} (H : Fin 2 → Fin k → Matrix I I ℝ) (w : Fin 2 → Fin k → ℝ) :
    combination (twoTypeBlocks H) (fun j => w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) =
      ∑ a, combination (H a) (w a) := by
  let f := fun j : Fin 2 × Fin k => w j.1 j.2 • H j.1 j.2
  have he := finProdFinEquiv.symm.sum_comp f
  simpa [f,combination,twoTypeBlocks,Fintype.sum_prod_type] using he

/-- The large-support election is uniform over two vectors of dimension m,
whereas the small-support fixed-plane test tolerates arbitrary public block
coefficients. Both specialize here to the true outputs of the elected
code, with the pulse included in every affected baseline coefficient. -/
theorem tableFormal_rank_of_M1_tests {N O Q T : Type*} [Fintype N] [Fintype O] [Fintype Q] [Fintype T]
    {a : ℕ} (layout : Fin 2 → MasterGroup.Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → MasterGroup.PaidName Q T → O → ℝ)
    (name : Fin q ≃ MasterGroup.FullName N Q T) (receiver : Fin q → Fin 2) (D z : Fin q → ℝ)
    (δ : ℝ) (C : Matrix (Fin (m+12)) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (angles₁ angles₂ : Fin 2 → Fin (m+12) → ℝ)
    (P : Matrix (Fin n) (MasterGroup.FullVertex O (Fin (m+12)) Q T) ℝ)
    (R : Matrix (Fin a) (Fin n) ℝ) (unrelated : Finset (Fin q)) :
    let B := fun i => Funded.covectorSquare (MasterGroup.tableFirst layout enabled old fallback (name i))
    let H := MasterGroup.tableHessian (Q := Q) (T := T) (O := O) angles₁ angles₂
    let F := MasterGroup.tableFormal layout enabled old fallback name receiver D z δ C V angles₁ angles₂
    FixedPlaneRankExclusion n (R*P) B (twoTypeBlocks H) unrelated →
    (∀ t : Fin q → ℝ, 3*n < unrelatedCount unrelated (fun i => D i*t i) →
      ∀ v : Fin 2 → Fin m → ℝ,
        evaluate P (combination B (fun i => D i*t i) + ∑ b, combination (H b) (C.mulVec (v b))) ≠ 0) →
    ∀ t, evaluate P (F t) = 0 → (F t).rank ≤ 2 := by
  intro B H F hsmall hlarge t hz
  let v := actualMasterOutput receiver z V δ t
  let s := fun j : Fin (2*(m+12)) => C.mulVec (v (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  have he : combination B (fun i => D i*t i) + combination (twoTypeBlocks H) s = F t := by
    rw [twoTypeCombination H (fun b => C.mulVec (v b))]
    rfl
  rw [← he]
  apply rank_le_two_of_two_support_tests P R B (twoTypeBlocks H) unrelated hsmall
  · intro hcount
    rw [twoTypeCombination H (fun b => C.mulVec (v b))]
    exact hlarge t hcount v
  · rwa [he]

/-- Full material M1, before restricting the support or choosing the final
code vectors. The two m-dimensional parameters are independent here. -/
def materialM1 {k : ℕ} (g : Fin q → Fin n → ℝ) (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (D t : Fin q → ℝ) (v : Fin 2 → Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  combination (fun i => Funded.covectorSquare (g i)) (fun i => D i*t i) + ∑ a, combination (H a) (C.mulVec (v a))

private theorem combination_smul {I : Type*} {k : ℕ} (R : Fin k → Matrix I I ℝ) (c : ℝ) (w : Fin k → ℝ) :
    combination R (c • w) = c • combination R w := (combinationLinearMap R).map_smul c w

theorem materialM1_scale {k : ℕ} (g : Fin q → Fin n → ℝ) (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (D t : Fin q → ℝ) (v : Fin 2 → Fin m → ℝ) (c : ℝ) :
    materialM1 g H C D (c • t) (c • v) = c • materialM1 g H C D t v := by
  have he : (fun i => D i * (c • t) i) = c • fun i => D i * t i := by funext i; exact mul_left_comm _ _ _
  unfold materialM1
  rw [he,combination_smul]
  simp only [Pi.smul_apply,Matrix.mulVec_smul,combination_smul,smul_add,Finset.smul_sum]

/-- The projective chart removes exactly one row coefficient. Both nuisance
vectors receive the same normalization, and the true unrelated support is
unchanged, including all pulse reweightings. -/
theorem exists_normalized_M1_null {k : ℕ} (g : Fin (q+1) → Fin n → ℝ)
    (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (D t : Fin (q+1) → ℝ) (v : Fin 2 → Fin m → ℝ) (unrelated : Finset (Fin (q+1)))
    (ht : t ≠ 0) (hz : materialM1 g H C D t v = 0) :
    ∃ (piv : Fin (q+1)) (coord : Fin q → ℝ) (v' : Fin 2 → Fin m → ℝ),
      materialM1 g H C D (piv.insertNth 1 coord) v' = 0 ∧
      unrelatedCount unrelated (fun i => D i * (piv.insertNth 1 coord : Fin (q+1) → ℝ) i) = unrelatedCount unrelated (fun i => D i*t i) := by
  classical
  obtain ⟨piv,hp⟩ : ∃ i, t i ≠ 0 := by by_contra! h; exact ht (funext h)
  let c := (t piv)⁻¹
  let normed : Fin (q+1) → ℝ := c • t
  have hex : piv.insertNth 1 (piv.removeNth normed) = normed := by
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨by simp [normed,c,hp],rfl⟩
  refine ⟨piv,piv.removeNth normed,c • v,?_,?_⟩
  · rw [hex]
    exact (materialM1_scale g H C D t v c).trans (by rw [hz,smul_zero])
  · rw [hex]
    unfold unrelatedCount
    congr 1
    ext i
    simp [normed,c,hp,mul_ne_zero_iff]

/-- The charged coordinates on one physical marked support chart: material
point, angle, pulse, projective coefficients and the two nuisance vectors. -/
abbrev Mark (n p f m : ℕ) := (Fin n → ℝ) × (Fin p → ℝ) × ℝ × (Fin f → ℝ) × (Fin 2 → Fin m → ℝ)

theorem mark_finrank (n p f m : ℕ) : Module.finrank ℝ (Mark n p f m) = n + p + 1 + f + 2*m := by
  have h₂ : Module.finrank ℝ (Fin 2 → Fin m → ℝ) = 2*m := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun,two_mul]
  simp only [Mark,Module.finrank_prod,Module.finrank_fin_fun,CommSemiring.finrank_self,h₂]
  omega

/-- The exact large-support dimensional surplus after normalization. The
ordinary test costs N; the q−1 row parameters and both full nuisance
vectors have already been charged. -/
theorem physical_mark_dim_lt {n p f m : ℕ} (hn : 0 < n) (hq : f+1 = (n-1).choose 2)
    (hm : p+1+2*m < n) : Module.finrank ℝ (Mark n p f m) < (n+1).choose 2 := by
  rw [mark_finrank]
  have h := stressHeldCount hn
  omega

/-- Apply the null projection to the literal whole M1 equation, removing
only `selected` true ordinary names from the remainder. Angle and nuisance
outputs enter only through their actual summands. -/
theorem materialM1_projection_null {k r : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (O : Set X) (hO : IsOpen O) (selected : Finset (Fin q))
    (D t : X → Fin q → ℝ) (v : X → Fin 2 → Fin m → ℝ) (C : Matrix (Fin k) (Fin m) ℝ)
    (g : (Fin r → ℝ) × X → Fin q → Fin n → ℝ)
    (H : (Fin r → ℝ) × X → Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (R : Set ((Fin r → ℝ) × X)) :
    let weights := fun x i => D x i * t x i
    let w := fun x (j : selected) => weights x j.val
    let jet := fun (z : (Fin r → ℝ) × X) (j : selected) => g z j.val
    let rest := fun z : (Fin r → ℝ) × X => complementReadout selected (weights z.2) (g z) (H z) C (v z.2)
    ContDiffOn ℝ ∞ w O → ContDiffOn ℝ ∞ rest (univ ×ˢ O) → ContDiffOn ℝ ∞ jet (univ ×ˢ O) →
    (∀ z ∈ R, z.2 ∈ O ∧ materialM1 (g z) (H z) C (D z.2) (t z.2) (v z.2) = 0 ∧
      (∀ i : selected, w z.2 i ≠ 0) ∧ Submodule.span ℝ (Set.range (jet z)) = ⊤) →
    (∀ z ∈ R, ∀ h : Jet selected n, ∃ b : Fin r → ℝ,
      fderiv ℝ rest z (b,0) = 0 ∧ fderiv ℝ jet z (b,0) = h) →
    Module.finrank ℝ X < (n+1).choose 2 → volume (Prod.fst '' R) = 0 := by
  intro weights w jet rest hw hr hj hR hlift hdim
  apply large_support_projection_null O hO w rest jet hw hr hj R _ hlift hdim
  intro z hz
  obtain ⟨hO,hzero,hnz,hspan⟩ := hR z hz
  refine ⟨hO,?_,hnz,hspan⟩
  have hs := exact_split selected (weights z.2) (g z) (H z) C (v z.2)
  change orderedEntries (materialM1 (g z) (H z) C (D z.2) (t z.2) (v z.2)) = equation w rest jet z at hs
  rw [hzero] at hs
  exact hs.symm

end CriticalEmbedding.Incidence.LargeSupport
