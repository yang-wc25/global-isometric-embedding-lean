import CriticalEmbedding.Coefficients.SparseGramIncidence
import CriticalEmbedding.Coefficients.RegisteredSparseFirsts
import CriticalEmbedding.Coefficients.HeldInertia

/-!
# Eliminating real sparse Gram witnesses on a prescribed material plane

The frame rank, its two pivots and the projective sparse witness are all
selected from the original zero equation. The space of material marks
is charged together with the coordinates of this same witness. Only the
elementary columns used by its pivot-row stars need to vary.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Continuation
open scoped BigOperators Classical ContDiff Topology

section Effective

variable {p a r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

private theorem reorderedGram_zero {c : ℕ}
    (e : (Fin c ⊕ Fin (a-c)) ≃ Fin a) (f : (Fin c ⊕ Fin (r-c)) ≃ Fin r)
    (Y : Matrix (Fin a) (Fin r) ℝ) (F : Matrix (Fin r) (Fin r) ℝ)
    (h : Y * F * Y.transpose = 0) :
    Y.submatrix e f * F.submatrix f f * (Y.submatrix e f).transpose = 0 := by
  change Y.submatrix e f * F.submatrix f f * Y.transpose.submatrix f e = 0
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]
  rfl

/-- Cover the effective real Gram incidence by its actual frame ranks
and rectangular pivots. Differential surjectivity is requested only on
the original sample, never on a rank or Gram normal. -/
theorem allEffectiveGramPivots_projection_null
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (Y : (Fin p → ℝ) × X → RectBlock a r)
    (F : X → Matrix (Fin r) (Fin r) ℝ) (hs : ∀ x, (F x).IsSymm)
    (hY : ContDiffOn ℝ ∞ Y U)
    (hF : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => fun i j => F z.2 i j) U)
    (R : Set ((Fin p → ℝ) × X))
    (hR : ∀ z ∈ R, z ∈ U ∧ (F z.2).det ≠ 0 ∧
      Matrix.of (Y z) * F z.2 * (Matrix.of (Y z)).transpose = 0)
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun q => Y (q,z.2)) z.1))
    (hfee : ∀ c ≤ a, 2*c ≤ r → Module.finrank ℝ X < (a-c)*(r-c) + (c+1).choose 2) :
    volume (Prod.fst '' R) = 0 := by
  classical
  let Z := (Fin p → ℝ) × X
  let C := {c : Fin (a+1) // 2*c.val ≤ r}
  let bad (c : C) (i : Fin c.val.val ↪ Fin a) (j : Fin c.val.val ↪ Fin r) : Set Z :=
    {z | z ∈ R ∧ (Matrix.of (Y z)).rank ≤ c.val.val ∧ ((Matrix.of (Y z)).submatrix i j).det ≠ 0}
  have hnull (t : C) (i : Fin t.val.val ↪ Fin a) (j : Fin t.val.val ↪ Fin r) :
      volume (Prod.fst '' bad t i j) = 0 := by
    let c := t.val.val
    let e := (completeFirstPivot i).choose
    let f := (completeFirstPivot j).choose
    let L := orderedFirstBlock e f
    let read := fun z : Z => L (Y z)
    let D := fun x : X => (F x).submatrix f f
    let W := U ∩ read ⁻¹' rectangularPivotOpen c (a-c) (r-c)
    have hread : ContDiffOn ℝ ∞ read U := L.contDiff.comp_contDiffOn hY
    have hW : IsOpen W := hread.continuousOn.isOpen_inter_preimage hU (isOpen_rectangularPivot _ _ _)
    have hD : ContDiffOn ℝ ∞ (fun z : Z => fun i j => D z.2 i j) U := by
      apply contDiffOn_pi.mpr
      intro s
      apply contDiffOn_pi.mpr
      intro l
      exact contDiffOn_pi.mp (contDiffOn_pi.mp hF (f s)) (f l)
    have hsD (x : X) : (D x).IsSymm := by
      ext s l
      exact (hs x).apply (f s) (f l)
    apply sparseGramPivot_projection_null D hsD read W hW (hD.mono inter_subset_left)
      (hread.mono inter_subset_left) (fun z hz => hz.2) (bad t i j)
    · intro z hz
      obtain ⟨hzR, hrank, hminor⟩ := hz
      obtain ⟨hzU, hdet, hzero⟩ := hR z hzR
      have hpiv : read z ∈ rectangularPivotOpen c (a-c) (r-c) := by
        have hp : Matrix.of (read z).1.1 = (Matrix.of (Y z)).submatrix i j := by
          ext s l
          change Y z (e (.inl s)) (f (.inl l)) = Y z (i s) (j l)
          rw [(completeFirstPivot i).choose_spec, (completeFirstPivot j).choose_spec]
        change (Matrix.of (read z).1.1).det ≠ 0
        rwa [hp]
      refine ⟨⟨hzU,hpiv⟩, ?_, ?_⟩
      · simpa only [D, Matrix.det_submatrix_equiv_self] using hdet
      · apply rankGramNormal_zero_of_isotropic _ _ _ hpiv
        · rw [orderedFirstBlock_matrix]
          exact ((Matrix.of (Y z)).rank_submatrix_le _ _).trans hrank
        · dsimp only
          rw [orderedFirstBlock_matrix]
          exact reorderedGram_zero e f _ _ hzero
    · intro z hz
      have hit := (hR z hz.1).1
      have hd := (hY.contDiffAt (hU.mem_nhds hit)).differentiableAt (by simp)
      have hfix := (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
      have hslice : DifferentiableAt ℝ (fun q => Y (q,z.2)) z.1 := hd.comp z.1 hfix
      change Function.Surjective (fderiv ℝ ((fun w => L w) ∘ fun q => Y (q,z.2)) z.1)
      rw [(L.hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv]
      exact (orderedFirstBlock_surjective e f).comp (hsub z hz.1)
    · exact hfee c (by have := t.val.isLt; dsimp [c]; omega) t.property
  apply measure_mono_null (t := ⋃ (c : C) (i : Fin c.val.val ↪ Fin a) (j : Fin c.val.val ↪ Fin r),
    Prod.fst '' bad c i j)
  · rintro _ ⟨z,hz,rfl⟩
    let B := Matrix.of (Y z)
    have hle : B.rank ≤ a := by simpa using B.rank_le_card_height
    have hiso := isotropicEffectiveRank (F z.2) (hR z hz).2.1 B (hR z hz).2.2
    let c : C := ⟨⟨B.rank,by omega⟩,hiso⟩
    obtain ⟨i,j,hminor⟩ := existsInvertibleRectangularPivot B
    exact mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨i,mem_iUnion.mpr
      ⟨j,z,⟨hz,le_rfl,hminor⟩,rfl⟩⟩⟩
  · exact measure_iUnion_null fun c => measure_iUnion_null fun i => measure_iUnion_null (hnull c i)

end Effective

section Sparse

variable {p a v r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

private theorem effectiveSample_smoothOn {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (V : Set T) (u : T → SparseWitnessCoordinates ℝ star i z) (P : T → RectBlock a v)
    (hu : ContDiffOn ℝ ∞ u V) (hP : ContDiffOn ℝ ∞ P V) :
    ContDiffOn ℝ ∞ (fun t => effectiveSampleRead (sparseWitnessRows star i z (u t)) (P t)) V := by
  apply contDiffOn_pi.mpr
  intro b
  apply contDiffOn_pi.mpr
  intro q
  simp only [effectiveSampleRead_apply,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]
  apply ContDiffOn.sum
  intro j _
  have hr : ContDiff ℝ ∞ (fun w : SparseWitnessCoordinates ℝ star i z => sparseWitnessRows star i z w q j) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_sparseWitnessRows star i z) q) j
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hP b) j).mul (hr.comp_contDiffOn hu)

private def sparsePivotZeroSet (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (z : SparsePivotSlots star i) (U : Set ((Fin p → ℝ) × X))
    (P : (Fin p → ℝ) × X → RectBlock a v) :
    Set ((Fin p → ℝ) × (X × SparseWitnessCoordinates ℝ star i z)) :=
  {w | let R := sparseWitnessRows star i z w.2.2
       let F := sparseCentralForm i R
       let Y := Matrix.of (P (w.1,w.2.1)) * R.transpose
       (w.1,w.2.1) ∈ U ∧ (R.submatrix id i).det ≠ 0 ∧ F.det ≠ 0 ∧ Y * F * Y.transpose = 0}

private theorem sparsePivotZeroSet_null (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (z : SparsePivotSlots star i) (Δ : ℕ) (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → RectBlock a v) (hP : ContDiffOn ℝ ∞ P U)
    (hsub : ∀ u : SparseWitnessCoordinates ℝ star i z,
      ((sparseWitnessRows star i z u).submatrix id i).det ≠ 0 → ∀ w ∈ U,
        Function.Surjective (fderiv ℝ (fun t => effectiveSampleRead (sparseWitnessRows star i z u) (P (t,w.2))) w.1))
    (hfee : ∀ c ≤ a, 2*c ≤ r → Module.finrank ℝ X + (r*(Δ+1)-1) < (a-c)*(r-c) + (c+1).choose 2) :
    volume (Prod.fst '' sparsePivotZeroSet star i z U P) = 0 := by
  let X' := X × SparseWitnessCoordinates ℝ star i z
  let R := sparseWitnessRows star i z (K := ℝ)
  let π := fun w : (Fin p → ℝ) × X' => (w.1,w.2.1)
  let ν := fun w : (Fin p → ℝ) × X' => w.2.2
  let V := π ⁻¹' U
  let D := fun x : X' => sparseCentralForm i (R x.2)
  let Y := fun w : (Fin p → ℝ) × X' => effectiveSampleRead (R (ν w)) (P (π w))
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hν : ContDiff ℝ ∞ ν := contDiff_snd.comp contDiff_snd
  have hV : IsOpen V := hU.preimage hπ.continuous
  have hproj : ContDiffOn ℝ ∞ (fun w => P (π w)) V :=
    hP.comp hπ.contDiffOn fun _ h => h
  have hY : ContDiffOn ℝ ∞ Y V :=
    effectiveSample_smoothOn star i z V ν (fun w => P (π w)) hν.contDiffOn hproj
  have hD : ContDiffOn ℝ ∞ (fun w : (Fin p → ℝ) × X' => fun i j => D w.2 i j) V :=
    ((contDiff_sparseCentralForm star i z).comp hν).contDiffOn
  refine allEffectiveGramPivots_projection_null (p := p) (a := a) (r := r) (X := X') V hV Y D
    (fun x => sparseCentralForm_symm i (R x.2)) hY hD (sparsePivotZeroSet star i z U P) ?_ ?_ ?_
  · intro w hw
    have hm : Matrix.of (Y w) = Matrix.of (P (π w)) * (R (ν w)).transpose := by
      ext i j
      exact effectiveSampleRead_apply _ _ i j
    exact ⟨hw.1,hw.2.2.1,by rw [hm]; exact hw.2.2.2⟩
  · intro w hw
    exact hsub w.2.2 hw.2.1 (w.1,w.2.1) hw.1
  · intro c hc hcr
    have hb := sparseWitnessCoordinateBudget (K := ℝ) star i z Δ hdegree
    change Module.finrank ℝ (X × SparseWitnessCoordinates ℝ star i z) < _
    rw [Module.finrank_prod]
    specialize hfee c hc hcr
    change Module.finrank ℝ (SparseWitnessCoordinates ℝ star i z) + 1 ≤ r*(Δ+1) at hb
    omega

/-- Eliminate a fixed formal rank after storing precisely its sparse
pivot rows. The sample derivative is only tested with the sparse
witness fixed. All coordinates of that witness are paid here. -/
theorem fixedSparseGramRank_projection_null
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → RectBlock a v) (hP : ContDiffOn ℝ ∞ P U)
    (hsub : ∀ (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
      (u : SparseWitnessCoordinates ℝ star i z), ((sparseWitnessRows star i z u).submatrix id i).det ≠ 0 →
      ∀ w ∈ U, Function.Surjective (fderiv ℝ
        (fun t => effectiveSampleRead (sparseWitnessRows star i z u) (P (t,w.2))) w.1))
    (hfee : ∀ c ≤ a, 2*c ≤ r →
      Module.finrank ℝ X + (r*(Δ+1)-1) < (a-c)*(r-c) + (c+1).choose 2) :
    volume (Prod.fst '' {w ∈ U | ∃ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm ∧ D ≠ 0 ∧ (∀ j l, l ∉ star j → D j l = 0) ∧ D.rank = r ∧
      Matrix.of (P w) * D * (Matrix.of (P w)).transpose = 0}) = 0 := by
  classical
  let bad := fun (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) => sparsePivotZeroSet star i z U P
  have hnull (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) : volume (Prod.fst '' bad i z) = 0 :=
    sparsePivotZeroSet_null star i z Δ hdegree U hU P hP (hsub i z) hfee
  apply measure_mono_null (t := ⋃ (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i), Prod.fst '' bad i z)
  · rintro _ ⟨w,⟨hw,D,hs,hn,hstar,hr,hz⟩,rfl⟩
    subst r
    obtain ⟨i,z,u,_,_,_,_,hp,_,hD,hzero,_⟩ :=
      sparseGramWitnessAndFrame star D hs hn hstar Δ hdegree (Matrix.of (P w)) hz
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨z,(w.1,w.2,u),⟨hw,hp,hD,hzero⟩,rfl⟩⟩
  · exact measure_iUnion_null fun i => measure_iUnion_null (hnull i)

end Sparse

/-- One absolute tail for the short real ranges. This charges a full
material dimension, the public p = floor(n/20) coordinates, C further
square-root marks and the projectivized witness. It covers every formal
rank from three through ten thousand. -/
theorem absoluteBoundedSparseGramFee (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a ≥ n-2, ∀ Δ ≤ C*(Nat.sqrt n + 1),
      ∀ h ≤ n + n/20 + C*(Nat.sqrt n + 1), ∀ r, 3 ≤ r → r ≤ 10000 →
      ∀ c ≤ a, 2*c ≤ r →
        h + (r*(Δ+1)-1) < (a-c)*(r-c) + (c+1).choose 2 := by
  let B := 10001 * (C+1)
  obtain ⟨n₁, hn₁⟩ := inertiaSquareRootReserve B
  refine ⟨max n₁ 10002, ?_⟩
  intro n hn a ha Δ hΔ h hh r hr hr' c hc hcr
  have hbig : 10002 ≤ n := (le_max_right _ _).trans hn
  have hres := hn₁ n ((le_max_left _ _).trans hn) (B*(Nat.sqrt n+1)) le_rfl
  have hbound : r*(Δ+1) + C*(Nat.sqrt n+1) ≤ B*(Nat.sqrt n+1) := by
    have h₁ : Δ+1 ≤ (C+1)*(Nat.sqrt n+1) := by nlinarith
    have hm := Nat.mul_le_mul hr' h₁
    dsimp [B]
    nlinarith
  have hsum : 80*(r*(Δ+1) + C*(Nat.sqrt n+1)) ≤ n := by omega
  have heq : (c+1).choose 2 = c*(c+1)/2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [heq]
  by_cases hsmall : r ≤ 4
  · have h34 : r = 3 ∨ r = 4 := by omega
    have hlow := sparseGramFee_three_four (a := a) (by omega) h34 hcr
    omega
  · have h5 : 5 ≤ r := by omega
    have hlow := sparseGramFee_below_sample (a := a) (by omega : r ≤ a) hcr
    have h5a := Nat.mul_le_mul_left a h5
    omega

section Bounded

variable {p a v : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- The bounded formal ranks are excluded at once from the real sampled
material equations. The absolute threshold precedes all choices of the
material family and witness, and the quotient derivative uses only
elementary firsts on the pivot stars. -/
theorem boundedRealSparseGram_projection_null (C : ℕ) :
    ∀ n ≥ (absoluteBoundedSparseGramFee C).choose, n-2 ≤ a →
    ∀ Δ ≤ C*(Nat.sqrt n+1), Module.finrank ℝ X ≤ n+n/20+C*(Nat.sqrt n+1) →
    ∀ (star : Fin v → Finset (Fin v)), (∀ j, (star j).card ≤ Δ+1) →
    ∀ (U : Set ((Fin p → ℝ) × X)), IsOpen U →
    ∀ (P : (Fin p → ℝ) × X → RectBlock a v), ContDiffOn ℝ ∞ P U →
    (∀ r, 3 ≤ r → r ≤ 10000 → ∀ (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
      (u : SparseWitnessCoordinates ℝ star i z), ((sparseWitnessRows star i z u).submatrix id i).det ≠ 0 →
      ∀ w ∈ U, Function.Surjective (fderiv ℝ
        (fun t => effectiveSampleRead (sparseWitnessRows star i z u) (P (t,w.2))) w.1)) →
    volume (Prod.fst '' {w ∈ U | ∃ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm ∧ D ≠ 0 ∧ (∀ j l, l ∉ star j → D j l = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧
      Matrix.of (P w) * D * (Matrix.of (P w)).transpose = 0}) = 0 := by
  classical
  have h₀ := (absoluteBoundedSparseGramFee C).choose_spec
  intro n hn ha Δ hΔ hX star hs U hU P hP hsub
  let T := {r : Fin 10001 // 3 ≤ r.val}
  let bad (r : T) := {w ∈ U | ∃ D : Matrix (Fin v) (Fin v) ℝ,
    D.IsSymm ∧ D ≠ 0 ∧ (∀ j l, l ∉ star j → D j l = 0) ∧ D.rank = r.val.val ∧
    Matrix.of (P w) * D * (Matrix.of (P w)).transpose = 0}
  have hnull (r : T) : volume (Prod.fst '' bad r) = 0 := by
    have hr : r.val.val ≤ 10000 := by have := r.val.isLt; omega
    exact fixedSparseGramRank_projection_null star Δ hs U hU P hP
      (hsub r.val.val r.property hr) (h₀ n hn a ha Δ hΔ _ hX _ r.property hr)
  apply measure_mono_null (t := ⋃ r : T, Prod.fst '' bad r) _ (measure_iUnion_null hnull)
  rintro _ ⟨w,⟨hw,D,hsD,hnz,hstar,hr₀,hr₁,hzero⟩,rfl⟩
  let t : T := ⟨⟨D.rank,by omega⟩,hr₀⟩
  exact mem_iUnion.mpr ⟨t,w,⟨hw,D,hsD,hnz,hstar,rfl,hzero⟩,rfl⟩

end Bounded

section ActualNumerical

variable {O A B L R U J : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype J]
  [Fintype L] [Fintype R] [Fintype U]

private theorem smallRows_card {I N : Type*} [DecidableEq N] [Fintype I] (S : Finset N) (j : I ↪ N) :
    Fintype.card {i : I // j i ∈ S} ≤ S.card := by
  let f : {i : I // j i ∈ S} → ↥S := fun i => ⟨j i.val, i.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (j.injective (congrArg Subtype.val h))
  simpa using Fintype.card_le_of_injective f hf

/-- A single numerical tuple supplies all the small elementary sublists
up to the physical register capacity, including every permitted pivot
star at any material point. The list is chosen after the tuple. -/
theorem electEverySmallRegisterSublist (K : ℕ) (h₀ : K ≤ Fintype.card U)
    (h₁ : K ≤ Fintype.card L) (h₂ : K ≤ Fintype.card R)
    (V : Set (RegisterCells O U A L B R → ℝ)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, ∀ S : Finset (RegisteredNames O A B J), S.card ≤ K →
      (Matrix.of (fun (i : {j : O // Sum.inl j ∈ S}) u => w (.inl (i.val,u)))).rank =
        Fintype.card {j : O // Sum.inl j ∈ S} ∧
      (Matrix.of (fun (i : {j : A // Sum.inr (Sum.inl j) ∈ S}) u =>
        w (.inr (.inl (i.val,u))))).rank = Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S} ∧
      (Matrix.of (fun (i : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) u =>
        w (.inr (.inr (i.val,u))))).rank =
        Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S} := by
  classical
  let N := RegisteredNames O A B J
  let T := {S : Finset N // S.card ≤ K}
  let old : O ↪ N := Function.Embedding.inl
  let lef : A ↪ N := Function.Embedding.inl.trans Function.Embedding.inr
  let rig : B ↪ N := (Function.Embedding.inl.trans Function.Embedding.inr).trans Function.Embedding.inr
  let SO (s : T) := {i : O // old i ∈ s.val}
  let SL (s : T) := {i : A // lef i ∈ s.val}
  let SR (s : T) := {i : B // rig i ∈ s.val}
  let io (s : T) := (Fintype.equivFin (SO s)).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let il (s : T) := (Fintype.equivFin (SL s)).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let ir (s : T) := (Fintype.equivFin (SR s)).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let jo (s : T) : Fin (Fintype.card (SO s)) ↪ U := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact (smallRows_card s.val old).trans (s.property.trans h₀)))
  let jl (s : T) : Fin (Fintype.card (SL s)) ↪ L := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact (smallRows_card s.val lef).trans (s.property.trans h₁)))
  let jr (s : T) : Fin (Fintype.card (SR s)) ↪ R := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact (smallRows_card s.val rig).trans (s.property.trans h₂)))
  obtain ⟨w,hw,ho,hl,hr⟩ := electThreeRegisterRanks (fun s => Fintype.card (SO s))
    (fun s => Fintype.card (SL s)) (fun s => Fintype.card (SR s)) io jo il jl ir jr V hV hne
  refine ⟨w,hw,?_⟩
  intro S hS
  let s : T := ⟨S,hS⟩
  let P₀ := Matrix.of (fun (i : SO s) u => w (.inl (i.val,u)))
  let P₁ := Matrix.of (fun (i : SL s) u => w (.inr (.inl (i.val,u))))
  let P₂ := Matrix.of (fun (i : SR s) u => w (.inr (.inr (i.val,u))))
  refine ⟨?_,?_,?_⟩
  · exact (P₀.rank_submatrix (Fintype.equivFin (SO s)).symm (Equiv.refl U)).symm.trans (ho s)
  · exact (P₁.rank_submatrix (Fintype.equivFin (SL s)).symm (Equiv.refl L)).symm.trans (hl s)
  · exact (P₂.rank_submatrix (Fintype.equivFin (SR s)).symm (Equiv.refl R)).symm.trans (hr s)

theorem sparseStarUnion_card {v r : ℕ} (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (e : Fin v ≃ RegisteredNames O A B J) (Δ : ℕ) (h : ∀ j, (star j).card ≤ Δ+1) :
    ((Finset.univ.biUnion (fun s => star (i s))).map e.toEmbedding).card ≤ r*(Δ+1) := by
  rw [Finset.card_map]
  calc
    _ ≤ ∑ s : Fin r, (star (i s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _s : Fin r, (Δ+1) := Finset.sum_le_sum (fun s _ => h (i s))
    _ = _ := by simp

end ActualNumerical

/-- The actual master and unused old register sizes eventually exceed
every bounded-rank pivot star, for a threshold depending only on the
absolute degree constant. -/
theorem absoluteSmallPivotRegisterCapacity (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Δ ≤ C*(Nat.sqrt n+1),
      10000*(Δ+1) ≤ min ((n/20)/5) (n/20-2*((n/20)/5)) := by
  let B := 10000*(C+1)
  obtain ⟨N,hN⟩ := inertiaSquareRootReserve B
  refine ⟨N,?_⟩
  intro n hn Δ hΔ
  have h := hN n hn (B*(Nat.sqrt n+1)) le_rfl
  have h₁ : 10000*(Δ+1) ≤ B*(Nat.sqrt n+1) := by dsimp [B]; nlinarith
  apply le_min <;> omega

section Affine

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {E H M N O A B L R U J : Type*} {n p a v : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype O] [Fintype A] [Fintype B] [Fintype J]
  [Fintype L] [Fintype R] [Fintype U]

/-- Columns on the prescribed material plane, in the original sparse
table order, evaluated on actual global affine scalar perturbations. -/
def affineRegisteredPlaneTable (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N)
    (plane : Fin a ↪ Fin n) (c : M) (e : Fin v ≃ RegisteredNames O A B J)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (w : RegisterCells O U A L B R → ℝ)
    (z : (Fin p → ℝ) × E) : RectBlock a v :=
  registeredMaterialOrder e (registeredSampleMap a oL oR (fun i u => w (.inl (i,u)))
    (fun i u => w (.inr (.inl (i,u)))) (fun i u => w (.inr (.inr (i,u))))
    (affineRestrictedElementaryReadings atlas f₀ b names plane c (coords z.1,z.2)))

/-- One numerical tuple is chosen before any prescribed real test plane,
choice of material basis, chart, perturbation origin, or sparse graph
of the bounded physical degree. On each of these fixed tests the raw
parameters admitting *any* symmetric zero witness of ranks 3..10000
form a null set. The threshold only involves the absolute degree constant. -/
theorem electAffineBoundedRealSparseExclusion
    (C : ℕ) (hn : max (absoluteBoundedSparseGramFee C).choose
      (absoluteSmallPivotRegisterCapacity C).choose ≤ n)
    (h₀ : n/20-2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card L) (h₂ : (n/20)/5 ≤ Fintype.card R)
    (window : Set (RegisterCells O U A L B R → ℝ)) (hwin : IsOpen window) (hne : window.Nonempty) :
    ∃ w ∈ window, ∀ (Δ : ℕ), Δ ≤ C*(Nat.sqrt n+1) →
      ∀ (star : Fin v → Finset (Fin v)), (∀ j, (star j).card ≤ Δ+1) →
      ∀ (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
        (f₀ : N → M → ℝ), (∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ j)) →
      ∀ (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N)
        (plane : Fin a ↪ Fin n), n-2 ≤ a →
      ∀ (c : M) (e : Fin v ≃ RegisteredNames O A B J) (oL : Matrix O L ℝ) (oR : Matrix O R ℝ),
        let P := affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w
        volume (Prod.fst '' {z ∈ univ ×ˢ (extChartAt I c).target |
          ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ D ≠ 0 ∧
            (∀ j l, l ∉ star j → D j l = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧
            Matrix.of (P z) * D * (Matrix.of (P z)).transpose = 0}) = 0 := by
  classical
  let K := 10000*(C*(Nat.sqrt n+1)+1)
  have hcap := (absoluteSmallPivotRegisterCapacity C).choose_spec n
    ((le_max_right _ _).trans hn) _ le_rfl
  obtain ⟨w,hw,hall⟩ := electEverySmallRegisterSublist (J := J) K
    ((hcap.trans (min_le_right _ _)).trans h₀)
    ((hcap.trans (min_le_left _ _)).trans h₁)
    ((hcap.trans (min_le_left _ _)).trans h₂) window hwin hne
  refine ⟨w,hw,?_⟩
  intro Δ hΔ star hstar atlas coords f₀ hf b names plane ha c e oL oR
  let raw := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let old : Matrix O U ℝ := fun i u => w (.inl (i,u))
  let lef : Matrix A L ℝ := fun i u => w (.inr (.inl (i,u)))
  let rig : Matrix B R ℝ := fun i u => w (.inr (.inr (i,u)))
  let S := (registeredMaterialOrder (a := a) e).comp (registeredSampleMap a oL oR old lef rig)
  let target := (extChartAt I c).target
  let V := (univ : Set (Fin p → ℝ)) ×ˢ target
  let π := fun z : (Fin p → ℝ) × E => (coords z.1,z.2)
  let P := affineRegisteredPlaneTable atlas coords f₀ b names plane c e oL oR w
  have hraw := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hopen := isOpen_extChartAt_target (I := I) c
  have hP : ContDiffOn ℝ ∞ P V :=
    S.contDiff.comp_contDiffOn (hraw.1.comp hπ.contDiffOn (fun z hz => ⟨mem_univ _,hz.2⟩))
  have hdim : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  apply boundedRealSparseGram_projection_null C n ((le_max_left _ _).trans hn) ha Δ hΔ
    (by rw [hdim]; omega) star hstar V (isOpen_univ.prod hopen) P hP
  intro r hr hr' i z u hp y hy
  let used := (Finset.univ.biUnion (fun s => star (i s))).map e.toEmbedding
  have hsize : used.card ≤ K := (sparseStarUnion_card star i e Δ hstar).trans
    (Nat.mul_le_mul hr' (Nat.succ_le_succ hΔ))
  obtain ⟨ho,hl,hrg⟩ := hall used hsize
  let Q := effectiveSampleRead (a := a) (sparseWitnessRows star i z u)
  have hs := affineRegisteredSparseFrame_submersive atlas f₀ hf b names plane c y.2 hy.2
    (coords y.1) star i z u e oL oR old lef rig hp ho hl hrg
  have heq : (fun q => Q (S (raw (q,y.2)))) =
      (fun q => Q (fun k j => registerSynthesis oL oR old lef rig (raw (q,y.2)) (e j) k)) := by
    funext q
    apply congrArg Q
    funext k j
    exact congrFun (congrFun (registeredSampleMap_apply oL oR old lef rig (raw (q,y.2))) (e j)) k
  change Function.Surjective (fderiv ℝ
    (fun q => Q (fun k j => registerSynthesis oL oR old lef rig (raw (q,y.2)) (e j) k)) (coords y.1)) at hs
  rw [← heq] at hs
  have hd := (hraw.1.contDiffAt ((isOpen_univ.prod hopen).mem_nhds
    (show (coords y.1,y.2) ∈ univ ×ˢ target from ⟨mem_univ _,hy.2⟩))).differentiableAt (by simp)
  have hfix := (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords y.1) y.2).differentiableAt
  have hfixed : DifferentiableAt ℝ (fun q => raw (q,y.2)) (coords y.1) :=
    DifferentiableAt.comp (g := raw) (f := fun q => (q,y.2)) (coords y.1) hd hfix
  have hsmooth : DifferentiableAt ℝ (fun q => Q (S (raw (q,y.2)))) (coords y.1) :=
    DifferentiableAt.comp (g := (Q.comp S)) (f := fun q => raw (q,y.2)) (coords y.1)
      (Q.comp S).differentiableAt hfixed
  change Function.Surjective (fderiv ℝ ((fun q => Q (S (raw (q,y.2)))) ∘ fun q => coords q) y.1)
  rw [(hsmooth.hasFDerivAt.comp y.1 coords.toContinuousLinearMap.hasFDerivAt).fderiv]
  exact hs.comp coords.surjective

end Affine

end CriticalEmbedding.Coefficients
