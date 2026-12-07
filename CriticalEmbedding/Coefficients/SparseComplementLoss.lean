import CriticalEmbedding.Coefficients.SparseRealExclusion
import CriticalEmbedding.Coefficients.PencilStallStrata
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Complementary small supports on a register rank-loss set

Factor a sparse real or complex matrix through the coordinates of its
actual nonzero columns. A full-column-rank material sample on these
coordinates detects the whole symmetric matrix. In a real perturbation
family, a simultaneous loss of rank on two separately variable column
blocks has two independent normalized kernel directions. Their equations
supply twice the material dimension, with the two projective directions
paid as marks.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Continuation
open scoped BigOperators ContDiff Topology Classical

section Support

variable {K M : Type*} [Field K] [Fintype M] {v : ℕ}

theorem columnLeftInverse {T : Type*} [Fintype T] (A : Matrix M T K)
    (h : A.rank = Fintype.card T) : ∃ L : Matrix T M K, L * A = 1 := by
  classical
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (A.rank_transpose.trans h)
  choose R hR using fun t : T => hs ((1 : Matrix T T K).col t)
  let right : Matrix M T K := fun i t => R t i
  have hh : A.transpose * right = 1 := by
    ext i j
    exact congrFun (hR j) i
  refine ⟨right.transpose, ?_⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
    congrArg Matrix.transpose hh

/-- Over an arbitrary coefficient field, the material Gram is faithful
on symmetric matrices supported on a set where the sample columns are
linearly independent. No definiteness or conjugation is used. -/
theorem sparseGram_injectiveOnSupport (P : Matrix M (Fin v) K) (D : Matrix (Fin v) (Fin v) K)
    (hs : D.IsSymm) (S : Finset (Fin v))
    (hsupp : ∀ j, j ∉ S → D.col j = 0)
    (hfull : (P.submatrix id (Subtype.val : ↥S → Fin v)).rank = S.card)
    (hz : P * D * P.transpose = 0) : D = 0 := by
  classical
  let T := {i : Fin v // i ∉ S}
  let e : ↥S ⊕ T ≃ Fin v := Equiv.sumCompl (· ∈ S)
  let A := P.submatrix id (Subtype.val : ↥S → Fin v)
  let B := P.submatrix id (Subtype.val : T → Fin v)
  let Q : Matrix ↥S ↥S K := D.submatrix (Subtype.val : ↥S → Fin v) (Subtype.val : ↥S → Fin v)
  have h₁ : P.submatrix id e = Matrix.fromCols A B := by
    ext x y
    cases y <;> rfl
  have h₂ : D.submatrix e e = Matrix.fromBlocks Q (0 : Matrix ↥S T K)
      (0 : Matrix T ↥S K) (0 : Matrix T T K) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact congrFun (hsupp j.val j.property) i.val
    · exact (hs.apply j.val i.val).trans (congrFun (hsupp i.val i.property) j.val)
    · exact congrFun (hsupp j.val j.property) i.val
  have hgram : A * Q * A.transpose = 0 := by
    have he : P.submatrix id e * D.submatrix e e * (P.submatrix id e).transpose = 0 := by
      change P.submatrix id e * D.submatrix e e * P.transpose.submatrix e id = 0
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hz]
      rfl
    rw [h₁,h₂,Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows] at he
    simpa only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using he
  have hA : A.rank = Fintype.card ↥S := by simpa [A] using hfull
  obtain ⟨L,hL⟩ := columnLeftInverse A hA
  have hQ : Q = 0 := by
    calc
      Q = (L*A) * Q * (L*A).transpose := by rw [hL]; simp
      _ = L * (A*Q*A.transpose) * L.transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hgram, Matrix.mul_zero, Matrix.zero_mul]
  rw [hQ] at h₂
  ext x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  have h := congrFun (congrFun h₂ i) j
  cases i <;> cases j <;> exact h

/-- At formal ranks one and two, a nonzero vanishing witness exposes a
real material column dependence on its *actual* support, of size at most
twice the maximum permitted star. The same implication holds over ℂ. -/
theorem lowSparseGram_forces_dependentSublist
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (P : Matrix M (Fin v) K) (D : Matrix (Fin v) (Fin v) K)
    (hs : D.IsSymm) (hn : D ≠ 0) (hr : D.rank ≤ 2)
    (hsupp : ∀ j l, l ∉ star j → D j l = 0) (hz : P*D*P.transpose = 0) :
    let S := Phase1Check.nonzeroColumns D
    S.card ≤ 2*(Δ+1) ∧ (P.submatrix id (Subtype.val : ↥S → Fin v)).rank < S.card := by
  classical
  let S := Phase1Check.nonzeroColumns D
  refine ⟨(Phase1Check.nonzeroColumnCardBound D hs star hsupp hdegree).trans
    (Nat.mul_le_mul_right _ hr), ?_⟩
  have hle : (P.submatrix id (Subtype.val : ↥S → Fin v)).rank ≤ S.card := by
    simpa using (P.submatrix id (Subtype.val : ↥S → Fin v)).rank_le_card_width
  apply lt_of_le_of_ne hle
  intro heq
  apply hn (sparseGram_injectiveOnSupport P D hs S _ heq hz)
  intro j hj
  by_contra hnz
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnz⟩)

end Support

section KernelCharts

variable {n k : ℕ}

/-- A deficient rectangular array has a normalized kernel direction in
one of the actual finite coordinate charts of dimension k-1. -/
theorem deficientColumns_have_kernelChart (A : Matrix (Fin n) (Fin k) ℝ) (ha : A.rank < k) :
    ∃ (j : Fin k) (u : PencilWitnessCoordinates j), A.mulVec (normalizedPencilCoefficients j u) = 0 := by
  classical
  obtain ⟨x,hx,hx0⟩ : ∃ x : Fin k → ℝ, A.mulVec x = 0 ∧ x ≠ 0 := by
    by_contra! h
    have hker : A.mulVecLin.ker = ⊥ := LinearMap.ker_eq_bot'.mpr (fun x hx => h x hx)
    have hdim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hdim
    change A.rank = k at hdim
    omega
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx0 (funext h)
  let y := (x j)⁻¹ • x
  have hy : y j = 1 := by simp [y, Pi.smul_apply, hj]
  refine ⟨j,fun i => y i,?_⟩
  rw [normalizedPencilCoefficients_represents j y hy]
  simp [y, Matrix.mulVec_smul, hx]

/-- The material displacement of a fixed normalized kernel vector when
the whole rectangular array changes. -/
def kernelRead (u : Fin k → ℝ) : RectBlock n k →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j, u j •
    (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)

theorem kernelRead_apply (u : Fin k → ℝ) (A : RectBlock n k) :
    kernelRead u A = (Matrix.of A).mulVec u := by
  funext i
  simp [kernelRead, Matrix.mulVec, dotProduct, ContinuousLinearMap.sum_apply, smul_eq_mul, mul_comm]

theorem kernelRead_surjective (u : Fin k → ℝ) (j : Fin k) (hj : u j = 1) :
    Function.Surjective (kernelRead (n := n) u) := by
  intro y
  refine ⟨fun i => Pi.single j (y i), ?_⟩
  rw [kernelRead_apply]
  funext i
  change (∑ l : Fin k, (Pi.single j (y i) : Fin k → ℝ) l * u l) = y i
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro l _ h
    simp [Pi.single_eq_of_ne h]
  · simp

private theorem kernelRead_smoothOn {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : Set Z) (u : Z → Fin k → ℝ) (A : Z → RectBlock n k)
    (hu : ContDiffOn ℝ ∞ u D) (hA : ContDiffOn ℝ ∞ A D) :
    ContDiffOn ℝ ∞ (fun z => kernelRead (u z) (A z)) D := by
  apply contDiffOn_pi.mpr
  intro i
  simp only [kernelRead_apply,Matrix.mulVec,dotProduct,Matrix.of_apply]
  apply ContDiffOn.sum
  intro j _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j).mul (contDiffOn_pi.mp hu j)

end KernelCharts

section DoubleLoss

variable {p n k s : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Simultaneous column dependence on the frozen register and a
complementary sublist is a null projection. The proof obtains and pays
two normalized kernel directions of the actual arrays. -/
theorem complementaryRankLoss_projection_null
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (read : (Fin p → ℝ) × X → RectBlock n k × RectBlock n s)
    (hsmooth : ContDiffOn ℝ ∞ read U)
    (hsub : ∀ z ∈ U, Function.Surjective (fderiv ℝ (fun t => read (t,z.2)) z.1))
    (hX : Module.finrank ℝ X ≤ n) (hsize : k+s ≤ n+1) :
    volume (Prod.fst '' {z ∈ U | (Matrix.of (read z).1).rank < k ∧
      (Matrix.of (read z).2).rank < s}) = 0 := by
  classical
  let Y (i : Fin k) (j : Fin s) := X × (PencilWitnessCoordinates i × PencilWitnessCoordinates j)
  let V (i : Fin k) (j : Fin s) : Set ((Fin p → ℝ) × Y i j) := {z | (z.1,z.2.1) ∈ U}
  let F (i : Fin k) (j : Fin s) (z : (Fin p → ℝ) × Y i j) :=
    (kernelRead (normalizedPencilCoefficients i z.2.2.1) (read (z.1,z.2.1)).1,
     kernelRead (normalizedPencilCoefficients j z.2.2.2) (read (z.1,z.2.1)).2)
  let bad (i : Fin k) (j : Fin s) := {z ∈ V i j | F i j z = 0}
  have hnull (i : Fin k) (j : Fin s) : volume (Prod.fst '' bad i j) = 0 := by
    let Y' := Y i j
    let π := fun z : (Fin p → ℝ) × Y' => (z.1,z.2.1)
    have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hV : IsOpen (V i j) := hU.preimage hπ.continuous
    have hread : ContDiffOn ℝ ∞ (fun z => read (π z)) (V i j) := hsmooth.comp hπ.contDiffOn (show MapsTo π (V i j) U from fun _ hz => hz)
    have hu : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × Y' => normalizedPencilCoefficients i z.2.2.1) :=
      (contDiff_normalizedPencilCoefficients i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    have hv : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × Y' => normalizedPencilCoefficients j z.2.2.2) :=
      (contDiff_normalizedPencilCoefficients j).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hF : ContDiffOn ℝ ∞ (F i j) (V i j) :=
      (kernelRead_smoothOn (n := n) (k := k) (V i j) (fun z => normalizedPencilCoefficients i z.2.2.1)
        (fun z => (read (π z)).1) hu.contDiffOn hread.fst).prodMk
        (kernelRead_smoothOn (n := n) (k := s) (V i j) (fun z => normalizedPencilCoefficients j z.2.2.2)
          (fun z => (read (π z)).2) hv.contDiffOn hread.snd)
    apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume (bad i j) Prod.fst
    intro z hz
    have hzU : (z.1,z.2.1) ∈ U := hz.1
    have hd := (hsmooth.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    have hslice : DifferentiableAt ℝ (fun t => read (t,z.2.1)) z.1 :=
      DifferentiableAt.comp (g := read) (f := fun t => (t,z.2.1)) z.1 hd
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2.1).differentiableAt
    let u := normalizedPencilCoefficients i z.2.2.1
    let v := normalizedPencilCoefficients j z.2.2.2
    let C := (kernelRead (n := n) u).prodMap (kernelRead (n := n) v)
    have hC : Function.Surjective C := by
      rintro ⟨x,y⟩
      obtain ⟨A,hA⟩ := kernelRead_surjective u i (by simp [u, normalizedPencilCoefficients]) x
      obtain ⟨B,hB⟩ := kernelRead_surjective v j (by simp [v, normalizedPencilCoefficients]) y
      exact ⟨(A,B),Prod.ext hA hB⟩
    have hs : Function.Surjective (fderiv ℝ (fun t => F i j (t,z.2)) z.1) := by
      change Function.Surjective (fderiv ℝ ((fun w => C w) ∘ fun t => read (t,z.2.1)) z.1)
      rw [(C.hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv]
      exact hC.comp (hsub (z.1,z.2.1) hzU)
    have hfull : Function.Surjective (fderiv ℝ (F i j) z) := by
      intro y
      obtain ⟨t,ht⟩ := hs y
      refine ⟨(t,0),?_⟩
      have hdF := (hF.contDiffAt (hV.mem_nhds hz.1)).differentiableAt (by simp)
      have hchain := (hdF.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
      exact (DFunLike.congr_fun hchain t).symm.trans ht
    have hnk : 0 < k := by have := i.isLt; omega
    have hns : 0 < s := by have := j.isLt; omega
    have hbudget : Module.finrank ℝ ((Fin p → ℝ) × Y') <
        p + Module.finrank ℝ (LinearMap.range (fderiv ℝ (F i j) z).toLinearMap) := by
      rw [LinearMap.range_eq_top.mpr hfull, finrank_top]
      change Module.finrank ℝ ((Fin p → ℝ) × (X × (PencilWitnessCoordinates i × PencilWitnessCoordinates j))) <
        p + Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ))
      simp only [Module.finrank_prod, Module.finrank_fin_fun, pencilWitnessCoordinates_finrank]
      omega
    obtain ⟨W,hW,hzW,_,hnull⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hV hF contDiff_fst.contDiffOn hz.1 hz.2 hbudget
    refine ⟨W,hW,hzW,measure_mono_null ?_ hnull⟩
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w,⟨hw.2,hw.1.2⟩,rfl⟩
  apply measure_mono_null (t := ⋃ i : Fin k, ⋃ j : Fin s, Prod.fst '' bad i j) _
    (measure_iUnion_null fun i => measure_iUnion_null (hnull i))
  rintro _ ⟨w,⟨hw,hA,hB⟩,rfl⟩
  obtain ⟨i,u,hu⟩ := deficientColumns_have_kernelChart _ hA
  obtain ⟨j,v,hv⟩ := deficientColumns_have_kernelChart _ hB
  apply mem_iUnion.mpr
  refine ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩
  refine ⟨(w.1,w.2,u,v),?_,rfl⟩
  exact ⟨hw,Prod.ext ((kernelRead_apply _ _).trans hu) ((kernelRead_apply _ _).trans hv)⟩

end DoubleLoss

section Material

variable {p n v k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

def selectedComplementColumns {s : ℕ} (i : Fin s ↪ Fin v) : RectBlock n v →L[ℝ] RectBlock n s :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
    (ContinuousLinearMap.proj (i b) : (Fin v → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj a)

/-- If the register has lost rank, any remaining nonzero vanishing
rank-one or rank-two sparse matrix forces a small jointly deficient
complement. The matrix and its support are chosen after the parameter. -/
theorem complementaryLowSparseGram_projection_null
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (A : (Fin p → ℝ) × X → RectBlock n k) (P : (Fin p → ℝ) × X → RectBlock n v)
    (hA : ContDiffOn ℝ ∞ A U) (hP : ContDiffOn ℝ ∞ P U)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (hX : Module.finrank ℝ X ≤ n) (hsmall : k + 2*(Δ+1) ≤ n+1)
    (hsub : ∀ (S : Finset (Fin v)), S.card ≤ 2*(Δ+1) →
      let i := (Fintype.equivFin ↥S).symm.toEmbedding.trans (Function.Embedding.subtype _)
      ∀ w ∈ U, Function.Surjective (fderiv ℝ
        (fun t => (A (t,w.2),selectedComplementColumns i (P (t,w.2)))) w.1)) :
    volume (Prod.fst '' {w ∈ U | (Matrix.of (A w)).rank < k ∧
      ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ D ≠ 0 ∧ D.rank ≤ 2 ∧
        (∀ j l, l ∉ star j → D j l = 0) ∧ Matrix.of (P w)*D*(Matrix.of (P w)).transpose = 0}) = 0 := by
  classical
  let T := {S : Finset (Fin v) // S.card ≤ 2*(Δ+1)}
  let idx (S : T) := (Fintype.equivFin ↥S.val).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let B (S : T) := fun w : (Fin p → ℝ) × X => selectedComplementColumns (idx S) (P w)
  let bad (S : T) := {w ∈ U | (Matrix.of (A w)).rank < k ∧ (Matrix.of (B S w)).rank < S.val.card}
  have hnull (S : T) : volume (Prod.fst '' bad S) = 0 := by
    have hs := S.property
    have hcost : k + Fintype.card ↥S.val ≤ n+1 := by rw [Fintype.card_coe]; omega
    have h := complementaryRankLoss_projection_null U hU (fun w => (A w,B S w))
      (hA.prodMk ((selectedComplementColumns (idx S)).contDiff.comp_contDiffOn hP))
      (hsub S.val hs) hX hcost
    simpa only [bad,Fintype.card_coe] using h
  apply measure_mono_null (t := ⋃ S : T, Prod.fst '' bad S) _ (measure_iUnion_null hnull)
  rintro _ ⟨w,⟨hw,hr,D,hs,hn,hrD,hstar,hzero⟩,rfl⟩
  obtain ⟨hcard,hdep⟩ := lowSparseGram_forces_dependentSublist star Δ hdegree (Matrix.of (P w)) D
    hs hn hrD hstar hzero
  let S : T := ⟨Phase1Check.nonzeroColumns D,hcard⟩
  refine mem_iUnion.mpr ⟨S,w,⟨hw,hr,?_⟩,rfl⟩
  let Q := (Matrix.of (P w)).submatrix id (Subtype.val : ↥S.val → Fin v)
  exact (Q.rank_submatrix (Equiv.refl _) (Fintype.equivFin ↥S.val).symm).trans_lt hdep

end Material

section FrozenRegister

variable {n k s v : ℕ} {O B R U J : Type*} [Fintype O] [Fintype B]
  [Fintype R] [Fintype U] [Fintype J]

/-- The raw first register, with all its material components retained. -/
def frozenRegisterRead :
    (RegisteredInputs (Fin k) R U J → Fin n → ℝ) →L[ℝ] RectBlock n k :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (Sum.inl j))

/-- The first register may be prescribed in its entirety when the
complement is sampled. Old rows can use it; their entire contribution
is subtracted in the unused register after solving the right register. -/
theorem frozenRegister_and_complement_surjective
    (e : Fin v ≃ RegisteredNames O Empty B J) (idx : Fin s ↪ Fin v)
    (oL : Matrix O (Fin k) ℝ) (oR : Matrix O R ℝ) (old : Matrix O U ℝ) (rig : Matrix B R ℝ)
    (ho : let S := Finset.univ.map (idx.trans e.toEmbedding)
          (old.submatrix (fun i : {j : O // Sum.inl j ∈ S} => i.val) id).rank =
            Fintype.card {j : O // Sum.inl j ∈ S})
    (hr : let S := Finset.univ.map (idx.trans e.toEmbedding)
          (rig.submatrix (fun i : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S} => i.val) id).rank =
            Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) :
    let T := (registeredMaterialOrder (a := n) e).comp
      (registeredSampleMap n oL oR old (0 : Matrix Empty (Fin k) ℝ) rig)
    Function.Surjective ((frozenRegisterRead (R := R) (U := U) (J := J)).prod
      ((selectedComplementColumns idx).comp T)) := by
  classical
  intro T
  let f := idx.trans e.toEmbedding
  let S := Finset.univ.map f
  let SO := {j : O // Sum.inl j ∈ S}
  let SR := {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}
  rintro ⟨A,Y⟩
  let X : Matrix (Fin k) (Fin n) ℝ := fun j a => A a j
  let Z := Function.extend f (fun j a => Y a j) (fun _ => 0)
  obtain ⟨V,hV⟩ := fillRegister (rig.submatrix (Subtype.val : SR → B) id) hr
    (fun j : SR => Z (Sum.inr (Sum.inr (Sum.inl j.val))))
  let spill := oL*X + oR*V
  obtain ⟨W,hW⟩ := fillRegister (old.submatrix (Subtype.val : SO → O) id) ho
    (fun j : SO => Z (Sum.inl j.val) - spill j.val)
  let raw : RegisteredInputs (Fin k) R U J → Fin n → ℝ := Sum.elim X
    (Sum.elim V (Sum.elim W (fun j => Z (Sum.inr (Sum.inr (Sum.inr j))))))
  have hZ : ∀ t ∈ S, registerSynthesis oL oR old (0 : Matrix Empty (Fin k) ℝ) rig raw t = Z t := by
    rintro (i | (i | (i | j))) hi
    · funext a
      have h := congrFun (congrFun hW (⟨i,hi⟩ : SO)) a
      change (old*W) i a = Z (Sum.inl i) a - spill i a at h
      change spill i a + (old*W) i a = Z (Sum.inl i) a
      rw [h]
      abel
    · exact i.elim
    · exact congrFun hV (⟨i,hi⟩ : SR)
    · rfl
  refine ⟨raw,Prod.ext rfl ?_⟩
  funext a j
  change registeredSampleMap n oL oR old (0 : Matrix Empty (Fin k) ℝ) rig raw (f j) a = Y a j
  rw [registeredSampleMap_apply]
  have hf : f j ∈ S := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  exact (congrFun (hZ (f j) hf) a).trans (congrFun (f.injective.extend_apply _ _ j) a)

end FrozenRegister

section Affine

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {E H M N O B R U J : Type*} {n p v k : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype O] [Fintype B] [Fintype J] [Fintype R] [Fintype U]

/-- A numerical choice precedes the frozen register, chart origin,
material basis and the concrete global scalar perturbation family. At
every point where its master register loses rank, the complement has
no vanishing nonzero homogeneous sparse witness of ranks one or two,
outside a null set of raw parameters. -/
theorem electAffineComplementaryLowSparseExclusion
    (C : ℕ) (hn : (absoluteSmallPivotRegisterCapacity C).choose ≤ n) (hk : k = (n/20)/5)
    (h₀ : n/20-2*((n/20)/5) ≤ Fintype.card U) (h₂ : (n/20)/5 ≤ Fintype.card R)
    (window : Set (RegisterCells O U Empty (Fin k) B R → ℝ)) (hwin : IsOpen window) (hne : window.Nonempty) :
    ∃ w ∈ window, ∀ Δ ≤ C*(Nat.sqrt n+1), ∀ (star : Fin v → Finset (Fin v)),
      (∀ j, (star j).card ≤ Δ+1) →
      ∀ (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
        (f₀ : N → M → ℝ), (∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ j)) →
      ∀ (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs (Fin k) R U J ↪ N)
        (c : M) (e : Fin v ≃ RegisteredNames O Empty B J)
        (oL : Matrix O (Fin k) ℝ) (oR : Matrix O R ℝ),
        let raw := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding c
        let A := fun z : (Fin p → ℝ) × E => frozenRegisterRead (raw (coords z.1,z.2))
        let P := affineRegisteredPlaneTable atlas coords f₀ b names (Equiv.refl (Fin n)).toEmbedding c e oL oR w
        volume (Prod.fst '' {z ∈ univ ×ˢ (extChartAt I c).target | (Matrix.of (A z)).rank < k ∧
          ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ D ≠ 0 ∧ D.rank ≤ 2 ∧
            (∀ j l, l ∉ star j → D j l = 0) ∧ Matrix.of (P z)*D*(Matrix.of (P z)).transpose = 0}) = 0 := by
  classical
  let K := 10000*(C*(Nat.sqrt n+1)+1)
  have hcap := (absoluteSmallPivotRegisterCapacity C).choose_spec n hn _ le_rfl
  obtain ⟨w,hw,hall⟩ := electEverySmallRegisterSublist (J := J) K
    ((hcap.trans (min_le_right _ _)).trans h₀)
    (by rw [Fintype.card_fin,hk]; exact hcap.trans (min_le_left _ _))
    ((hcap.trans (min_le_left _ _)).trans h₂) window hwin hne
  refine ⟨w,hw,?_⟩
  intro Δ hΔ star hstar atlas coords f₀ hf b names c e oL oR
  let plane := (Equiv.refl (Fin n)).toEmbedding
  let raw := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let N₀ := frozenRegisterRead (k := k) (n := n) (R := R) (U := U) (J := J)
  let old : Matrix O U ℝ := fun i u => w (.inl (i,u))
  let rig : Matrix B R ℝ := fun i u => w (.inr (.inr (i,u)))
  let C₀ := (registeredMaterialOrder (a := n) e).comp
    (registeredSampleMap n oL oR old (0 : Matrix Empty (Fin k) ℝ) rig)
  let π := fun z : (Fin p → ℝ) × E => (coords z.1,z.2)
  let target := (extChartAt I c).target
  let V := (univ : Set (Fin p → ℝ)) ×ˢ target
  let A := fun z : (Fin p → ℝ) × E => N₀ (raw (π z))
  let P := fun z : (Fin p → ℝ) × E => C₀ (raw (π z))
  have hraw := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hopen := isOpen_extChartAt_target (I := I) c
  have hreg : ContDiffOn ℝ ∞ (fun z => raw (π z)) V :=
    hraw.1.comp hπ.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩)
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hK : K ≤ k := by rw [hk]; exact hcap.trans (min_le_left _ _)
  have hK' : 2*(Δ+1) ≤ K := by dsimp [K]; omega
  have hread : (fun z => affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w z) = P := by
    have he : (fun (i : Empty) u => w (.inr (.inl (i,u)))) = (0 : Matrix Empty (Fin k) ℝ) := by
      funext i
      exact i.elim
    funext z
    simp only [affineRegisteredPlaneTable,he] <;> rfl
  dsimp only
  rw [show affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w = P from hread]
  apply complementaryLowSparseGram_projection_null V (isOpen_univ.prod hopen) A P
    (N₀.contDiff.comp_contDiffOn hreg) (C₀.contDiff.comp_contDiffOn hreg)
    star Δ hstar hE.le (by omega)
  intro S hS idx
  let used := Finset.univ.map (idx.trans e.toEmbedding)
  have hsize : used.card ≤ K := by
    simpa only [used, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_coe] using hS.trans hK'
  obtain ⟨ho,_,hr⟩ := hall used hsize
  let F := N₀.prod ((selectedComplementColumns idx).comp C₀)
  have hF : Function.Surjective F := by
    apply frozenRegister_and_complement_surjective e idx oL oR old rig
    · change (old.submatrix (fun i : {j : O // Sum.inl j ∈ used} => i.val) id).rank = _
      simpa only [old,used,Matrix.submatrix,Matrix.of_apply,id_eq,← Nat.card_eq_fintype_card] using! ho
    · change (rig.submatrix (fun i : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ used} => i.val) id).rank = _
      simpa only [rig,used,Matrix.submatrix,Matrix.of_apply,id_eq,← Nat.card_eq_fintype_card] using! hr
  intro z hz
  have hdiff := (hraw.1.contDiffAt ((isOpen_univ.prod hopen).mem_nhds
    (show (coords z.1,z.2) ∈ univ ×ˢ target from ⟨mem_univ _,hz.2⟩))).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun t => raw (t,z.2)) (coords z.1) :=
    DifferentiableAt.comp (g := raw) (f := fun q => (q,z.2)) (coords z.1) hdiff
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords z.1) z.2).differentiableAt
  have hh := ((F.hasFDerivAt.comp (coords z.1) hs.hasFDerivAt).comp z.1
    coords.toContinuousLinearMap.hasFDerivAt).fderiv
  change Function.Surjective (fderiv ℝ (((fun y => F y) ∘ fun q => raw (q,z.2)) ∘ fun t => coords t) z.1)
  rw [hh]
  exact (hF.comp (hraw.2 (coords z.1) z.2 hz.2)).comp coords.surjective

end Affine

end CriticalEmbedding.Coefficients
