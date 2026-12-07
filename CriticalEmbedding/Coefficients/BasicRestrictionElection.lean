import CriticalEmbedding.Coefficients.BasicRestrictionCharts
import CriticalEmbedding.Coefficients.AbsoluteComplexRank

/-! The ordinary firsts after release exclude restriction rank at most
nine tenths of the actual basic image. The matrix witness is placed
in its real basic-pivot chart, with all its affine coordinates paid.
Nonreal normalized stresses have two real square equations per ordinary
slot, including at singular pencil positions. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Function Set Matrix MeasureTheory Module Filter Continuation
open scoped Classical BigOperators ContDiff Topology

section Numeric

def basicRestrictionThreshold (C : ℕ) : ℕ :=
  max (absoluteComplexRankThreshold C) (max 1000 (inertiaSquareRootReserve (1000000*(C+1))).choose)

private theorem basicTail_le_reserve (s t : ℕ) : t ≤ 80*(1+s+2*t) := by omega

private theorem basicDeficit_lower (n t r : ℕ) (large : 1000 ≤ n) (small : n/20-1 ≤ t)
    (rank : r ≤ 9*t/10) : n ≤ 400*(t-r) := by omega

private theorem basicDeficit_pays (C n S d : ℕ) (positive : 1000 ≤ n) (root : 1 ≤ S)
    (tail : 1000000*(C+1)*S ≤ n) (deficit : n ≤ 400*d) :
    C*n*S+n < (d+1).choose 2 := by
  have hh := Nat.mul_le_mul deficit deficit
  have hmul := Nat.mul_le_mul_right n tail
  have hs : d*d ≤ 2*(d+1).choose 2+1 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    have h : d*d ≤ (d+1)*d := by nlinarith
    omega
  have hnS : n ≤ n*S := by simpa using Nat.mul_le_mul_left n root
  have hpay : C*n*S+n ≤ (C+1)*n*S := by nlinarith only [hnS]
  have hpos : 1 ≤ (C+1)*n*S := by omega
  nlinarith only [hh,hmul,hs,hpay,hpos]

theorem basicRestrictionChartFee {C n m t r : ℕ}
    (hn : basicRestrictionThreshold C ≤ n) (hinv : (n+1).choose 2 ≤ m+C*n*(Nat.sqrt n+1))
    (hlo : n/20-1 ≤ t) (ht : t ≤ n) (hr : r ≤ 9*t/10) :
    n + Module.finrank ℝ (BasicRestrictionParameters ℝ t (n-t) r) < m := by
  have hn₁ := (le_max_left 1000 (inertiaSquareRootReserve (1000000*(C+1))).choose).trans
    ((le_max_right _ _).trans hn)
  have hn₂ := (le_max_right 1000 (inertiaSquareRootReserve (1000000*(C+1))).choose).trans
    ((le_max_right _ _).trans hn)
  let S := Nat.sqrt n+1
  let d := t-r
  have htail : 1000000*(C+1)*S ≤ n := by
    exact (basicTail_le_reserve S _).trans
      ((inertiaSquareRootReserve (1000000*(C+1))).choose_spec n hn₂ _ le_rfl)
  have hcost := basicDeficit_pays C n S d hn₁ (Nat.le_add_left 1 (Nat.sqrt n)) htail
    (basicDeficit_lower n t r hn₁ hlo hr)
  have hdim := basicRestrictionParameters_codimension ℝ (u := n-t) (show r ≤ t by omega)
  rw [Nat.add_sub_of_le ht] at hdim
  change _ + (d+1).choose 2 = _ at hdim
  change (n+1).choose 2 ≤ m+C*n*S at hinv
  omega

end Numeric

private local instance electionMatrixNorm {I J K : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup K] : NormedAddCommGroup (Matrix I J K) :=
  inferInstanceAs (NormedAddCommGroup (I → J → K))

private local instance electionMatrixSpace {I J K : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup K] [NormedSpace ℝ K] : NormedSpace ℝ (Matrix I J K) :=
  inferInstanceAs (NormedSpace ℝ (I → J → K))

section RealOrComplexChart

variable {K X : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {p n k m t u r : ℕ}

private theorem liftThroughMarking {P E W F J G : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (mark : F × W → G) (hmark : ContDiff ℝ ∞ mark) (B : P × E → F) (jet : P × E → J)
    (U : Set (P × E)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hj : ContDiffOn ℝ ∞ jet U)
    (lift : ∀ z∈U, ∀ v : J, ∃ y : P, fderiv ℝ jet z (y,0)=v ∧ fderiv ℝ B z (y,0)=0) :
    let pull : (P × (E × W)) →L[ℝ] (P × E) := ordinarySourcePullback
    let T := pull ⁻¹' U
    let D := fun z : P × (E × W) => mark (B (pull z),z.2.2)
    let read := fun z : P × (E × W) => jet (pull z)
    IsOpen T ∧ ContDiffOn ℝ ∞ D T ∧ ContDiffOn ℝ ∞ read T ∧ ∀ z ∈ T, ∀ v : J,
      ∃ y : P, fderiv ℝ read z (y,0) = v ∧ fderiv ℝ D z (y,0) = 0 := by
  intro pull T D read
  let data (z : P × (E × W)) := (B (pull z),z.2.2)
  have hT := hU.preimage pull.continuous
  have hdata : ContDiffOn ℝ ∞ data T :=
    (hB.comp pull.contDiff.contDiffOn (fun _ hz => hz)).prodMk
      ((contDiff_snd.comp contDiff_snd).contDiffOn)
  refine ⟨hT,hmark.comp_contDiffOn hdata,hj.comp pull.contDiff.contDiffOn (fun _ hz => hz),?_⟩
  intro z hz v
  obtain ⟨y,hy,hd⟩ := ordinary_lift_with_extra_witness (W := W) jet B z
    ((hj.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hB.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (lift (pull z) hz) v
  have hD := HasFDerivAt.comp (g := mark) (f := data) z (hmark.differentiable (by simp) (data z)).hasFDerivAt
    ((hdata.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨y,hy,?_⟩
  rw [show fderiv ℝ D z = _ from hD.fderiv]
  change fderiv ℝ mark (data z) (fderiv ℝ data z (y,0)) = 0
  rw [show fderiv ℝ data z (y,0) = 0 from hd]
  exact (fderiv ℝ mark (data z)).map_zero

private theorem basicMarkedLifts (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin k)
    (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) (B : (Fin p → ℝ) × X → Matrix (Fin n) (Fin k) K)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hj : ContDiffOn ℝ ∞ jet U)
    (hlift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ y : Fin p → ℝ,
      fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ B z (y,0) = 0) :
    let W := BasicRestrictionParameters K t u r
    let pull : ((Fin p → ℝ) × (X × W)) →L[ℝ] ((Fin p → ℝ) × X) := ordinarySourcePullback
    let T := pull ⁻¹' U
    let D := fun z : (Fin p → ℝ) × (X × W) => basicRestrictionChart e j f (B (pull z)) z.2.2
    let read := fun z : (Fin p → ℝ) × (X × W) => jet (pull z)
    IsOpen T ∧ ContDiffOn ℝ ∞ D T ∧ ContDiffOn ℝ ∞ read T ∧ ∀ z ∈ T, ∀ v : Fin m → Fin n → ℝ,
      ∃ y : Fin p → ℝ, fderiv ℝ read z (y,0) = v ∧ fderiv ℝ D z (y,0) = 0 :=
  liftThroughMarking (F := Fin n → Fin k → K) (G := Fin n → Fin n → K)
    (W := BasicRestrictionParameters K t u r) (fun q => basicRestrictionChart e j f q.1 q.2) (contDiff_basicRestrictionChart (K := K) e j f) B jet U hU hB hj hlift

private theorem realBasicChartNull (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin k)
    (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) (B : (Fin p → ℝ) × X → RectBlock n k)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hj : ContDiffOn ℝ ∞ jet U)
    (hlift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ y : Fin p → ℝ,
      fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ B z (y,0) = 0)
    (hfee : Module.finrank ℝ X + Module.finrank ℝ (BasicRestrictionParameters ℝ t u r) < m) :
    volume {y : Fin p → ℝ | ∃ x, (y,x) ∈ U ∧ ∃ w : BasicRestrictionParameters ℝ t u r,
      let D := basicRestrictionChart e j f (B (y,x)) w
      D ≠ 0 ∧ ∀ i, coordinateStress n D (jet (y,x) i) (jet (y,x) i) = 0} = 0 := by
  let W := BasicRestrictionParameters ℝ t u r
  let pull : ((Fin p → ℝ) × (X × W)) →L[ℝ] ((Fin p → ℝ) × X) := ordinarySourcePullback
  let T := pull ⁻¹' U
  let D := fun z : (Fin p → ℝ) × (X × W) => basicRestrictionChart e j f (B (pull z)) z.2.2
  let read := fun z : (Fin p → ℝ) × (X × W) => jet (pull z)
  let Q := fun z => coordinateStress n (D z)
  let bad := {z | z ∈ T ∧ D z ≠ 0 ∧ ∀ i, Q z (read z i) (read z i) = 0}
  obtain ⟨hT,hD,hread,hfull⟩ := basicMarkedLifts e j f B jet U hU hB hj hlift
  have hnull : volume (Prod.fst '' bad) = 0 := by
    apply independentOrdinaryQuadrics_projection_null_of_fixed_form_lifts (Pi.basisFun ℝ (Fin n))
      Q read T hT ((contDiff_coordinateStress n).comp_contDiffOn hD) hread bad
    · rintro z ⟨hz,hn,hq⟩
      exact ⟨hz,fun hh => hn (coordinateStress_injective n (hh.trans (map_zero _).symm)),
        coordinateStress_symm _ (basicRestrictionChart_symm _ _ _ _ _),hq⟩
    · rintro z ⟨hz,_,_⟩ v
      obtain ⟨y,hy,hd⟩ := hfull z hz v
      refine ⟨y,?_,hy⟩
      let pack := fun a : RectBlock n n => coordinateStress n a
      have hpack : DifferentiableAt ℝ pack (D z) :=
        (contDiff_coordinateStress n).differentiable (by simp) _
      have h := HasFDerivAt.comp (g := pack) (f := D) z hpack.hasFDerivAt
        ((hD.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      rw [show fderiv ℝ Q z = _ from h.fderiv]
      change fderiv ℝ pack (D z) (fderiv ℝ D z (y,0)) = 0
      rw [show fderiv ℝ D z (y,0) = 0 from hd]
      exact (fderiv ℝ pack (D z)).map_zero
    · rw [Module.finrank_prod,Fintype.card_fin]
      exact hfee
  apply measure_mono_null _ hnull
  rintro y ⟨x,hx,w,hn,hz⟩
  exact ⟨(y,x,w),⟨hx,hn,hz⟩,rfl⟩

private theorem complexBasicChartNull (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin k)
    (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) (B : (Fin p → ℝ) × X → ComplexRectBlock n k)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hj : ContDiffOn ℝ ∞ jet U)
    (hlift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ y : Fin p → ℝ,
      fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ B z (y,0) = 0)
    (hfee : Module.finrank ℝ X + Module.finrank ℝ (BasicRestrictionParameters ℂ t u r) < 2*m)
    (except : Set (Fin p → ℝ))
    (hreserve : ∀ z ∈ U, z.1 ∉ except → ∀ P : RectBlock n n, (Matrix.of P).IsSymm → P ≠ 0 →
      (∀ i, coordinateStress n P (jet z i) (jet z i) = 0) → 3 ≤ (Matrix.of P).rank) :
    volume {y : Fin p → ℝ | y ∉ except ∧ ∃ x, (y,x) ∈ U ∧ ∃ w : BasicRestrictionParameters ℂ t u r,
      let D := basicRestrictionChart e j f (B (y,x)) w
      (∃ a b, D a b = 1) ∧ complexImagPartMap n D ≠ 0 ∧ ∀ i, complexCoordinateSquare D (jet (y,x) i) = 0} = 0 := by
  let W := BasicRestrictionParameters ℂ t u r
  let pull : ((Fin p → ℝ) × (X × W)) →L[ℝ] ((Fin p → ℝ) × X) := ordinarySourcePullback
  let T := pull ⁻¹' U
  let D := fun z : (Fin p → ℝ) × (X × W) => basicRestrictionChart e j f (B (pull z)) z.2.2
  let read := fun z : (Fin p → ℝ) × (X × W) => jet (pull z)
  let bad := {z : (Fin p → ℝ) × (X × W) | z.1 ∉ except ∧ z ∈ T ∧ (∃ a b, D z a b = 1) ∧
    complexImagPartMap n (D z) ≠ 0 ∧ ∀ i, complexCoordinateSquare (D z) (read z i) = 0}
  obtain ⟨hT,hD,hread,hfull⟩ := basicMarkedLifts e j f B jet U hU hB hj hlift
  have hnull : volume (Prod.fst '' bad) = 0 := by
    apply complexOrdinaryPair_projection_null D read T hT hD hread bad
    · rintro z ⟨he,hz,⟨a,b,hu⟩,hi,hzero⟩
      have hsym := basicRestrictionChart_symm e j f (B (pull z)) z.2.2
      exact ⟨hz,hsym,complexWitness_realPencil_reserve (D z) hsym a b hu hi (read z) hzero
        (hreserve (pull z) hz he),hzero⟩
    · exact fun z hz => hfull z hz.2.1
    · rw [Module.finrank_prod]
      exact hfee
  apply measure_mono_null _ hnull
  rintro y ⟨he,x,hx,w,hab,hi,hz⟩
  exact ⟨(y,x,w),⟨he,hx,hab,hi,hz⟩,rfl⟩

end RealOrComplexChart

/-- Complexification keeps the exact rank, including for rectangular
basic restrictions. The reverse inequality uses their maximal real
minor factorization. -/
theorem complexifyMatrix_rank {I J : Type*} [Fintype I] [Fintype J] (P : Matrix I J ℝ) :
    (P.map (algebraMap ℝ ℂ)).rank = P.rank := by
  refine le_antisymm ?_ (realMatrixRank_le_complexRank P)
  obtain ⟨i,j,hp⟩ := existsInvertibleRectangularPivot P
  let L := P.submatrix id j
  let R := (P.submatrix i j)⁻¹ * P.submatrix i id
  have he : P = L*R := reconstructRectangularAtPivot P i j hp le_rfl
  let φ := algebraMap ℝ ℂ
  have hf : P.map φ = L.map φ * R.map φ := by rw [← Matrix.map_mul,← he]
  change (P.map φ).rank ≤ _
  rw [hf]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa only [Fintype.card_fin] using (L.map φ).rank_le_card_width)

def complexifyBasicRead (n k : ℕ) : RectBlock n k →L[ℝ] ComplexRectBlock n k :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    let row : RectBlock n k →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.proj i
    let entry : (Fin k → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    Complex.ofRealCLM.comp (entry.comp row)

private theorem restriction_smul {K : Type*} [Field K] {n k : ℕ} (P : Matrix (Fin n) (Fin k) K)
    (c : K) (Q : Matrix (Fin n) (Fin n) K) :
    basicStressRestriction P (c • Q) = c • basicStressRestriction P Q := by
  simp only [basicStressRestriction,Matrix.mul_smul,Matrix.smul_mul]

private theorem restriction_complexify {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (basicStressRestriction P A).map (algebraMap ℝ ℂ) =
      basicStressRestriction (P.map (algebraMap ℝ ℂ)) (A.map (algebraMap ℝ ℂ)) := by
  simp only [basicStressRestriction,Matrix.map_mul] <;> rfl

private def realChartZero {m n : ℕ} (jets : Fin m → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A ≠ 0 ∧ ∀ i, coordinateStress n A (jets i) (jets i) = 0

private def complexChartZero {m n : ℕ} (jets : Fin m → Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∃ a b, D a b = 1) ∧ complexImagPartMap n D ≠ 0 ∧ ∀ i, complexCoordinateSquare D (jets i) = 0

/-- At a fixed real basic matrix the same pivot works over both fields. The
entry normalization separates a real witness from a genuinely complex one. -/
private theorem basicRank_of_chart_exclusions {n k m : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    (jets : Fin m → Fin n → ℝ)
    (excludeReal : ∀ r ≤ 9*P.rank/10, ∀ (e : BasicSplit P.rank (n-P.rank) ≃ Fin n)
      (j : Fin P.rank ↪ Fin k) (f : (Fin r ⊕ Fin (P.rank-r)) ≃ Fin P.rank)
      (w : BasicRestrictionParameters ℝ P.rank (n-P.rank) r),
      ¬ realChartZero jets (basicRestrictionChart e j f P w))
    (excludeComplex : ∀ r ≤ 9*P.rank/10, ∀ (e : BasicSplit P.rank (n-P.rank) ≃ Fin n)
      (j : Fin P.rank ↪ Fin k) (f : (Fin r ⊕ Fin (P.rank-r)) ≃ Fin P.rank)
      (w : BasicRestrictionParameters ℂ P.rank (n-P.rank) r),
      ¬ complexChartZero jets (basicRestrictionChart e j f (P.map (algebraMap ℝ ℂ)) w)) :
    ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
      (∀ i, complexCoordinateSquare Q (jets i) = 0) →
      9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank := by
  classical
  intro Q hne hs hz
  let φ := algebraMap ℝ ℂ
  change 9*P.rank < 10*(basicStressRestriction (P.map φ) Q).rank
  by_contra! hlo
  have hbound : (basicStressRestriction (P.map φ) Q).rank ≤ 9*P.rank/10 := by omega
  obtain ⟨e,j,hp,hpc,_⟩ := exists_sharedRealBasicPivot P
  obtain ⟨a,b,hentry⟩ : ∃ a b, Q a b ≠ 0 := by by_contra! h; exact hne (by ext a b; exact h a b)
  let s := (Q a b)⁻¹
  let D := s • Q
  have hs₀ : s ≠ 0 := inv_ne_zero hentry
  have hD : D.IsSymm := by ext i l; exact congrArg (fun c : ℂ => s*c) (hs.apply i l)
  have hunit : D a b = 1 := inv_mul_cancel₀ hentry
  have hsmall : (basicStressRestriction (P.map φ) D).rank ≤ 9*P.rank/10 := by
    change (basicStressRestriction (P.map φ) (s • Q)).rank ≤ _
    rwa [restriction_smul,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs₀)]
  have hzD i : complexCoordinateSquare D (jets i) = 0 := by
    calc
      _ = s * complexCoordinateSquare Q (jets i) :=
        complexCoordinateSquare_smul s (fun a b => Q a b) (jets i)
      _ = 0 := by rw [hz i,mul_zero]
  by_cases him : complexImagPartMap n D = 0
  · let A : Matrix (Fin n) (Fin n) ℝ := complexRealPartMap n D
    have hmap : A.map φ = D := by
      ext i l
      apply Complex.ext
      · rfl
      · exact (congrFun (congrFun him i) l).symm
    have hAn : A ≠ 0 := by
      intro h
      have hh := congrFun (congrFun h a) b
      change (D a b).re = 0 at hh
      rw [hunit] at hh
      norm_num at hh
    have hAr : (basicStressRestriction P A).rank ≤ 9*P.rank/10 := by
      have h := realMatrixRank_le_complexRank (basicStressRestriction P A)
      rw [restriction_complexify,hmap] at h
      exact h.trans hsmall
    obtain ⟨r,hr,f,w,hw⟩ := exists_basicRestrictionChart P A (complexRealPart_symm D hD) e j hp
    apply excludeReal r (hr.trans hAr) e j f w
    rw [hw]
    exact ⟨hAn,fun i => ((complexCoordinateSquare_zero_parts D (jets i)).mp (hzD i)).1⟩
  · obtain ⟨r,hr,f,w,hw⟩ := exists_basicRestrictionChart (P.map φ) D hD e j hpc
    apply excludeComplex r (hr.trans hsmall) e j f w
    change complexChartZero jets (basicRestrictionChart e j f (P.map φ) w)
    rw [hw]
    exact ⟨⟨a,b,hunit⟩,him,hzD⟩

section Joint

variable {p n k m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Joint elimination of both scalar fields on the original real
parameter space. All finite Schur chart orderings and both possible
basic ranks are selected after observing the actual firsts. -/
theorem ae_basicRestriction_of_fixed_lifts_ge (minRank : ℕ) (B : (Fin p → ℝ) × X → RectBlock n k)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hj : ContDiffOn ℝ ∞ jet U)
    (hlift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ y : Fin p → ℝ,
      fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ B z (y,0) = 0)
    (hfee : ∀ t ≤ n, minRank ≤ t → ∀ r ≤ 9*t/10,
      Module.finrank ℝ X + Module.finrank ℝ (BasicRestrictionParameters ℝ t (n-t) r) < m)
    (hreserve : ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ x, (y,x) ∈ U →
      ∀ P : RectBlock n n, (Matrix.of P).IsSymm → P ≠ 0 →
        (∀ i, coordinateStress n P (jet (y,x) i) (jet (y,x) i) = 0) → 3 ≤ (Matrix.of P).rank) :
    ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ x, (y,x) ∈ U →
      let P := Matrix.of (B (y,x))
      minRank ≤ P.rank → ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
        (∀ i, complexCoordinateSquare Q (jet (y,x) i) = 0) →
        9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank := by
  classical
  let T := {t : Fin (n+1) // minRank ≤ t.val}
  let φ := algebraMap ℝ ℂ
  let C := fun z => complexifyBasicRead n k (B z)
  have hC : ContDiffOn ℝ ∞ C U := (complexifyBasicRead n k).contDiff.comp_contDiffOn hB
  have hcLift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ y : Fin p → ℝ,
      fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ C z (y,0) = 0 := by
    intro z hz v
    obtain ⟨y,hy,hb⟩ := hlift z hz v
    refine ⟨y,hy,?_⟩
    have h := ((complexifyBasicRead n k).hasFDerivAt.comp z
      ((hB.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [show fderiv ℝ C z = _ from h]
    change complexifyBasicRead n k (fderiv ℝ B z (y,0)) = _
    rw [hb,map_zero]
  let except := {y : Fin p → ℝ | ¬ ∀ x, (y,x) ∈ U → ∀ P : RectBlock n n, (Matrix.of P).IsSymm → P ≠ 0 →
    (∀ i, coordinateStress n P (jet (y,x) i) (jet (y,x) i) = 0) → 3 ≤ (Matrix.of P).rank}
  have hnot : ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), y ∉ except := hreserve.mono fun _ h => fun hh => hh h
  let realBad (t : T) (r : Fin (9*t.val.val/10+1)) (e : BasicSplit t.val.val (n-t.val.val) ≃ Fin n)
      (j : Fin t.val.val ↪ Fin k) (f : (Fin r.val ⊕ Fin (t.val.val-r.val)) ≃ Fin t.val.val) :=
    {y : Fin p → ℝ | ∃ x, (y,x) ∈ U ∧ ∃ w : BasicRestrictionParameters ℝ t.val.val (n-t.val.val) r.val,
      let D := basicRestrictionChart e j f (B (y,x)) w
      D ≠ 0 ∧ ∀ i, coordinateStress n D (jet (y,x) i) (jet (y,x) i) = 0}
  let complexBad (t : T) (r : Fin (9*t.val.val/10+1)) (e : BasicSplit t.val.val (n-t.val.val) ≃ Fin n)
      (j : Fin t.val.val ↪ Fin k) (f : (Fin r.val ⊕ Fin (t.val.val-r.val)) ≃ Fin t.val.val) :=
    {y : Fin p → ℝ | y ∉ except ∧ ∃ x, (y,x) ∈ U ∧ ∃ w : BasicRestrictionParameters ℂ t.val.val (n-t.val.val) r.val,
      let D := basicRestrictionChart e j f (C (y,x)) w
      (∃ a b, D a b = 1) ∧ complexImagPartMap n D ≠ 0 ∧ ∀ i, complexCoordinateSquare D (jet (y,x) i) = 0}
  have hgood : ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ t r e j f,
      y ∉ realBad t r e j f ∧ y ∉ complexBad t r e j f := by
    refine ae_all_iff.mpr fun t => ae_all_iff.mpr fun r => ae_all_iff.mpr fun e =>
      ae_all_iff.mpr fun j => ae_all_iff.mpr fun f => ?_
    have ht : t.val.val ≤ n := Nat.le_of_lt_succ t.val.isLt
    have hr : r.val ≤ 9*t.val.val/10 := Nat.le_of_lt_succ r.isLt
    have fee := hfee t.val.val ht t.property r.val hr
    have hfin : Module.finrank ℝ (BasicRestrictionParameters ℂ t.val.val (n-t.val.val) r.val) =
        2*Module.finrank ℝ (BasicRestrictionParameters ℝ t.val.val (n-t.val.val) r.val) := by
      rw [finrank_real_of_complex,basicRestrictionParameters_finrank,basicRestrictionParameters_finrank]
    apply Filter.Eventually.and
    · exact measure_eq_zero_iff_ae_notMem.mp (realBasicChartNull e j f B jet U hU hB hj hlift fee)
    · apply measure_eq_zero_iff_ae_notMem.mp
      have complexFee : Module.finrank ℝ X +
          Module.finrank ℝ (BasicRestrictionParameters ℂ t.val.val (n-t.val.val) r.val) < 2*m := by
        rw [hfin]
        omega
      apply complexBasicChartNull e j f C jet U hU hC hj hcLift complexFee except
      intro z hz he
      exact (not_not.mp he) z.2 hz
  filter_upwards [hnot,hgood] with y hy avoid
  intro x hx P ht
  let t : T := ⟨⟨P.rank,Nat.lt_succ_of_le P.rank_le_height⟩,ht⟩
  apply basicRank_of_chart_exclusions P (jet (y,x))
  · intro r hr e j f w bad
    let ri : Fin (9*t.val.val/10+1) := ⟨r,Nat.lt_succ_of_le hr⟩
    exact (avoid t ri e j f).1 ⟨x,hx,w,bad⟩
  · intro r hr e j f w bad
    let ri : Fin (9*t.val.val/10+1) := ⟨r,Nat.lt_succ_of_le hr⟩
    have eqC : Matrix.of (C (y,x)) = P.map (algebraMap ℝ ℂ) := by ext a b; rfl
    let Bc : Matrix (Fin n) (Fin k) ℂ := Matrix.of (C (y,x))
    have moved : complexChartZero (jet (y,x)) (basicRestrictionChart e j f Bc w) := by
      rw [show Bc = P.map (algebraMap ℝ ℂ) from eqC]
      exact bad
    exact (avoid t ri e j f).2 ⟨hy,x,hx,w,moved⟩

/-- The full public-register specialization. -/
theorem ae_basicRestriction_of_fixed_lifts (B : (Fin p → ℝ) × X → RectBlock n k)
    (jet : (Fin p → ℝ) × X → Fin m → Fin n → ℝ)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) (hj : ContDiffOn ℝ ∞ jet U)
    (hlift : ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ y : Fin p → ℝ,
      fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ B z (y,0) = 0)
    (hfee : ∀ t ≤ n, n/20-1 ≤ t → ∀ r ≤ 9*t/10,
      Module.finrank ℝ X + Module.finrank ℝ (BasicRestrictionParameters ℝ t (n-t) r) < m)
    (hreserve : ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ x, (y,x) ∈ U →
      ∀ P : RectBlock n n, (Matrix.of P).IsSymm → P ≠ 0 →
        (∀ i, coordinateStress n P (jet (y,x) i) (jet (y,x) i) = 0) → 3 ≤ (Matrix.of P).rank) :
    ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ x, (y,x) ∈ U →
      let P := Matrix.of (B (y,x))
      n/20-1 ≤ P.rank → ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
        (∀ i, complexCoordinateSquare Q (jet (y,x) i) = 0) →
        9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank :=
  ae_basicRestriction_of_fixed_lifts_ge (n/20-1) B jet U hU hB hj hlift hfee hreserve

end Joint

private def joinBasicOrdinary {A B N : Type*} (a : A ↪ N) (b : B ↪ N) (h : Disjoint (range a) (range b)) :
    A ⊕ B ↪ N where
  toFun := Sum.elim a b
  inj' := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (a.injective he)
    · exact False.elim (Set.disjoint_left.mp h (mem_range_self x) ⟨y,he.symm⟩)
    · exact False.elim (Set.disjoint_left.mp h ⟨y,he.symm⟩ (mem_range_self x))
    · exact congrArg Sum.inr (b.injective he)

private theorem complexify_square_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (h : coordinateStress n A x x = 0) : complexCoordinateSquare (A.map (algebraMap ℝ ℂ)) x = 0 := by
  let D := A.map (algebraMap ℝ ℂ)
  have hi : complexImagPartMap n D = 0 := by
    funext a b
    exact Complex.ofReal_im (A a b)
  apply (complexCoordinateSquare_zero_parts D x).mpr
  refine ⟨h,?_⟩
  rw [hi,map_zero]
  rfl

theorem realRankReserve_of_complex {n m : ℕ} (jets : Fin m → Fin n → ℝ)
    (hr : ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
      (∀ i, complexCoordinateSquare Q (jets i) = 0) → 2 < Q.rank) :
    ∀ P : RectBlock n n, (Matrix.of P).IsSymm → P ≠ 0 →
      (∀ i, coordinateStress n P (jets i) (jets i) = 0) → 3 ≤ (Matrix.of P).rank := by
  intro P hs hn hz
  let A := Matrix.of P
  let Q := A.map (algebraMap ℝ ℂ)
  have hsym : Q.IsSymm := by ext i j; exact congrArg (algebraMap ℝ ℂ) (hs.apply i j)
  have hne : Q ≠ 0 := by
    intro h
    apply hn
    funext a b
    exact (algebraMap ℝ ℂ).injective (show (algebraMap ℝ ℂ) (P a b) = (algebraMap ℝ ℂ) 0 from
      (congrFun (congrFun h a) b).trans (map_zero _).symm)
  have h := hr Q hne hsym (fun i => complexify_square_zero A (jets i) (hz i))
  rwa [show Q.rank = A.rank from complexifyMatrix_rank A] at h

section Actual

open Manifold CriticalEmbedding.Incidence
open scoped AtlasParameterInstances

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] {p n m k C : ℕ}

theorem actualBasicOrdinaryJets_regular (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (c : M) (basic : Fin k ↪ N) (ordinary : Fin m ↪ N) (hdis : Disjoint (range basic) (range ordinary)) :
    let U := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target
    let B := affineIndependentFirstMatrix A coords f₀ b basic c
    let jet := fun z i a => affineIndependentFirstMatrix A coords f₀ b ordinary c z a i
    ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ jet U ∧ ∀ z ∈ U, ∀ v : Fin m → Fin n → ℝ, ∃ y : Fin p → ℝ,
      fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ B z (y,0) = 0 := by
  intro U B jet
  let names := joinBasicOrdinary basic ordinary hdis
  let raw := affineMaterialReadings A coords f₀ b c
  let S := specialJetReadout (E := Fin n → ℝ) names
  let J := ordinaryFirstReadout (E := Fin n → ℝ) names
  let L : (Fin k → ℝ × (Fin n → ℝ)) →L[ℝ] RectBlock n k :=
    basicColumnRead (ContinuousLinearMap.id ℝ ℝ) n k
  have h := affineMaterialReadings_regular A coords f₀ hf b c
  change ContDiffOn ℝ ∞ (fun z => L (S (raw z))) U ∧ ContDiffOn ℝ ∞ (fun z => J (raw z)) U ∧ _
  refine ⟨L.contDiff.comp_contDiffOn (S.contDiff.comp_contDiffOn h.1),J.contDiff.comp_contDiffOn h.1,?_⟩
  intro z hz v
  have hd : DifferentiableAt ℝ raw z := (h.1.contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds hz)).differentiableAt (by simp)
  let spec := fun y => S (raw y)
  have hdS : DifferentiableAt ℝ spec z :=
    DifferentiableAt.comp (g := fun q => S q) (f := raw) z S.differentiableAt hd
  have hdJ : DifferentiableAt ℝ jet z :=
    DifferentiableAt.comp (g := fun q => J q) (f := raw) z J.differentiableAt hd
  let incl (v : Fin p → ℝ) := (v,z.2)
  let iL := ContinuousLinearMap.inl ℝ (Fin p → ℝ) E
  have hs : HasFDerivAt incl iL z.1 := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have sliced : DifferentiableAt ℝ (raw ∘ incl) z.1 :=
    DifferentiableAt.comp (g := raw) (f := incl) z.1 hd hs.differentiableAt
  obtain ⟨y,hfix,hord⟩ := selectOrdinaryFirsts_fix_special names (raw ∘ incl) z.1 sliced (h.2 z hz) v
  have specSlice : HasFDerivAt (spec ∘ incl) ((fderiv ℝ spec z).comp iL) z.1 :=
    HasFDerivAt.comp (g := spec) (f := incl) z.1 hdS.hasFDerivAt hs
  have jetSlice : HasFDerivAt (jet ∘ incl) ((fderiv ℝ jet z).comp iL) z.1 :=
    HasFDerivAt.comp (g := jet) (f := incl) z.1 hdJ.hasFDerivAt hs
  change fderiv ℝ (spec ∘ incl) z.1 y = 0 at hfix
  change fderiv ℝ (jet ∘ incl) z.1 y = v at hord
  rw [specSlice.fderiv] at hfix
  rw [jetSlice.fderiv] at hord
  have hs0 : fderiv ℝ spec z (y,0) = 0 := hfix
  refine ⟨y,hord,?_⟩
  have hbase : HasFDerivAt B (L.comp (fderiv ℝ spec z)) z :=
    HasFDerivAt.comp (g := fun q => L q) (f := spec) z L.hasFDerivAt hdS.hasFDerivAt
  rw [hbase.fderiv]
  change L (fderiv ℝ spec z (y,0)) = _
  rw [hs0,map_zero]

/-- One original real scalar tuple controls every deletion, every point
of its finite basic atlas, and both absolute and basic-restricted
complex ranks. No externally imposed rank condition on the stresses or
on the rank stratum of the basic firsts enters the election. -/
theorem ae_affineBasicRestrictionRank {Deletion : Type*} [Countable Deletion]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (hdim : Module.finrank ℝ E = n) (basic : Fin (n/20) ↪ N)
    (count : Deletion → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdis : ∀ d, Disjoint (range basic) (range (live d))) (hn : basicRestrictionThreshold C ≤ n)
    (hinv : ∀ d, (n+1).choose 2 ≤ count d+C*n*(Nat.sqrt n+1)) :
    ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (x : E), x ∈ (extChartAt I c.val).target →
      let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b basic c.val (y,x))
      (P.rank = n/20 ∨ P.rank = n/20-1) ∧ ∀ d, ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
        (∀ i, complexCoordinateSquare Q (fun a => affineIndependentFirstMatrix A coords f₀ b (live d) c.val (y,x) a i) = 0) →
        49*n/50 < Q.rank ∧ 9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank := by
  have ha : absoluteComplexRankThreshold C ≤ n := (le_max_left _ _).trans hn
  have h100 : 100 ≤ n := (le_max_right _ _).trans ha
  have habs := ae_affineOrdinaryComplexRank A coords f₀ hf b count live hdim ha hinv
  have hp := ae_affineBasicRestrictionPivots A coords f₀ hf b hdim basic
  let B (c : A.centers) := affineIndependentFirstMatrix A coords f₀ b basic c.val
  let jet (c : A.centers) (d : Deletion) := fun z i a => affineIndependentFirstMatrix A coords f₀ b (live d) c.val z a i
  let U (c : A.centers) := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c.val).target
  have hall : ∀ᵐ y ∂(volume : Measure (Fin p → ℝ)), ∀ c d x, (y,x) ∈ U c →
      let P := Matrix.of (B c (y,x))
      n/20-1 ≤ P.rank → ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm →
        (∀ i, complexCoordinateSquare Q (jet c d (y,x) i) = 0) →
        9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank := by
    refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun d => ?_
    obtain ⟨hB,hj,hl⟩ := actualBasicOrdinaryJets_regular A coords f₀ hf b c.val basic (live d) (hdis d)
    apply ae_basicRestriction_of_fixed_lifts (B c) (jet c d) (U c)
      (isOpen_univ.prod (isOpen_extChartAt_target (I := I) c.val)) hB hj hl
    · intro t ht hlo r hr
      rw [hdim]
      exact basicRestrictionChartFee hn (hinv d) hlo ht hr
    · filter_upwards [habs] with y hg
      intro x hx
      apply realRankReserve_of_complex
      intro Q hQ hs hz
      have hh := hg c x hx.2 d Q hQ hs hz
      omega
  filter_upwards [habs,hp,hall] with y h₁ h₂ h₃
  intro c x hx P
  have ht := (h₂ c x hx).1
  have hlo : n/20-1 ≤ P.rank := by change _ ≤ (Matrix.of (B c (y,x))).rank; rcases ht with h|h <;> rw [h] <;> omega
  refine ⟨ht,fun d Q hn hs hz => ⟨h₁ c x hx d Q hn hs hz,?_⟩⟩
  exact h₃ c d x ⟨mem_univ _,hx⟩ hlo Q hn hs hz

variable {Site Color : Type*} [Fintype Site] [CompactSpace M]

/-- A real tuple in the given open region, followed by any actual
measuring layout leaving the named ordinary fields unchanged. The
physical basic image comes from the same slow map. Both rank bounds
hold on a single closed coupling interval for every nonzero weight. -/
theorem electAffineMeasuredBasicRestriction {Deletion : Type*} [Countable Deletion]
    (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n)
    (basic : Fin (n/20) ↪ N) (count : Deletion → ℕ) (live : ∀ d, Fin (count d) ↪ N)
    (hdis : ∀ d, Disjoint (range basic) (range (live d))) (hn : basicRestrictionThreshold C ≤ n)
    (hinv : ∀ d, (n+1).choose 2 ≤ count d+C*n*(Nat.sqrt n+1))
    (region : Set (FiniteJetParameters A N)) (ho : IsOpen region) (hne : region.Nonempty) :
    let coords := globalAtlasCoordinates (N := N) A
    ∃ t, coords t ∈ region ∧ ∀ (L : MeasuringLayout Site Color N) (η : Site → M → ℝ),
      (∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (η s)) → (∀ d i, L.slot (live d i) = none) →
      let g := fun x i => affineGlobalField A f₀ (coords t) i x
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
        let Φ := fun x => couplingInverse (L.operator η) (ε,x) (g x)
        ContMDiff I 𝓘(ℝ,N → ℝ) ∞ Φ ∧ (∀ x, couplingOperator (L.operator η) (ε,x) (Φ x) = g x) ∧
        ∀ (c : A.centers) (x : E), x ∈ (extChartAt I c.val).target →
          let B := Matrix.of fun a i => scalarChartFirst g b (extChartAt I c.val).symm x (basic i) a
          (B.rank = n/20 ∨ B.rank = n/20-1) ∧
          ∀ d, ∀ Q : Matrix (Fin n) (Fin n) ℂ, Q ≠ 0 → Q.IsSymm → ∀ wt : Fin (count d) → ℂ,
            (∀ i, wt i ≠ 0) →
            (∀ i, wt i * complexCoordinateSquare Q (scalarChartFirst Φ b (extChartAt I c.val).symm x (live d i)) = 0) →
            49*n/50 < Q.rank ∧ 9*B.rank < 10*(basicStressRestriction (B.map (algebraMap ℝ ℂ)) Q).rank := by
  intro coords
  have hall := ae_affineBasicRestrictionRank A coords f₀ hf b hdim basic count live hdis hn hinv
  have hop := ho.preimage coords.continuous
  obtain ⟨u,hu⟩ := hne
  have hmem : (coords ⁻¹' region).Nonempty := ⟨coords.symm u,by simpa using hu⟩
  obtain ⟨t,ht,hgood⟩ := ((frequently_ae_mem_iff.mpr (hop.measure_pos volume hmem).ne').and_eventually hall).exists
  refine ⟨t,ht,?_⟩
  intro L η hη hlive g
  have hg : ContMDiff I 𝓘(ℝ,N → ℝ) ∞ g := contMDiff_pi_module_iff.mpr fun i =>
    (hf i).add (finiteJetField_contMDiff A (coords t) i)
  obtain ⟨δ,hδ,hsol⟩ := L.exists_solved_material η g hη hg
  refine ⟨δ,hδ,?_⟩
  intro ε hε Φ
  obtain ⟨hΦ,hsolve⟩ := hsol ε hε
  refine ⟨hΦ,hsolve,?_⟩
  intro c x hx B
  obtain ⟨hr,hallQ⟩ := hgood c x hx
  refine ⟨hr,?_⟩
  intro d Q hQ hs wt hw hz
  apply hallQ d Q hQ hs
  intro i
  have he := (mul_eq_zero.mp (hz i)).resolve_left (hw i)
  rwa [scalarChartFirst_measured_eq L η g Φ ε hsolve b (extChartAt I c.val).symm x (live d i) (hlive d i)] at he

end Actual

#print axioms basicRestrictionChartFee
#print axioms ae_basicRestriction_of_fixed_lifts
#print axioms ae_affineBasicRestrictionRank
#print axioms electAffineMeasuredBasicRestriction
end CriticalEmbedding.Coefficients
