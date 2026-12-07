import CriticalEmbedding.Coefficients.CommonMaterialProjection
import CriticalEmbedding.Coefficients.PrefixKernelFrame

/-!
# Complex normals after the common projected numerical election

On a rectangular rank chart, the rows outside the pivot annihilate the
polynomial kernel frame of the pivot rows. At larger attained rank,
the Gram pairing of those outside rows with independent pivot rows is
zero. In both cases freezing the pivot rows leaves every outside row
free, so the derivative of the corresponding array of equations is onto.
All transposes here are symmetric transposes over the complex field.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Module Continuation
open scoped BigOperators ContDiff Topology Classical

/-- The entrywise finite-product model used by the polynomial matrix
readers gives their source and target the same normed space structure. -/
private local instance matrixComplexNorm {m n : ℕ} : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin n → ℂ))
private local instance matrixComplexSpace {m n : ℕ} : NormedSpace ℂ (Matrix (Fin m) (Fin n) ℂ) :=
  inferInstanceAs (NormedSpace ℂ (Fin m → Fin n → ℂ))

section RowSplit

variable {a b m r k : ℕ}

def selectedRows (e : (Fin b ⊕ Fin m) ≃ Fin a) (Y : Matrix (Fin a) (Fin r) ℂ) :
    Matrix (Fin b) (Fin r) ℂ := Y.submatrix (e ∘ Sum.inl) id

def remainingRows (e : (Fin b ⊕ Fin m) ≃ Fin a) (Y : Matrix (Fin a) (Fin r) ℂ) :
    Matrix (Fin m) (Fin r) ℂ := Y.submatrix (e ∘ Sum.inr) id

private theorem smoothSelectedRows (e : (Fin b ⊕ Fin m) ≃ Fin a) :
    ContDiff ℂ ∞ (selectedRows (r := r) e) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact (contDiff_apply ℂ (fun _ : Fin r => ℂ) j).comp
    (contDiff_apply ℂ (fun _ : Fin a => Fin r → ℂ) (e (.inl i)))

private theorem smoothRemainingRows (e : (Fin b ⊕ Fin m) ≃ Fin a) :
    ContDiff ℂ ∞ (remainingRows (r := r) e) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact (contDiff_apply ℂ (fun _ : Fin r => ℂ) j).comp
    (contDiff_apply ℂ (fun _ : Fin a => Fin r → ℂ) (e (.inr i)))

/-- Multiply the actual outside rows by a matrix depending only on the
selected prefix. The multiplier is kept fixed only along the row lifts,
and can vary freely in the entire smooth family. -/
def outsideRowNormal (e : (Fin b ⊕ Fin m) ≃ Fin a)
    (K : Matrix (Fin b) (Fin r) ℂ → Matrix (Fin r) (Fin k) ℂ)
    (Y : Matrix (Fin a) (Fin r) ℂ) : Matrix (Fin m) (Fin k) ℂ :=
  remainingRows e Y * K (selectedRows e Y)

theorem smoothOutsideRowNormal (e : (Fin b ⊕ Fin m) ≃ Fin a)
    (K : Matrix (Fin b) (Fin r) ℂ → Matrix (Fin r) (Fin k) ℂ)
    (hK : ContDiff ℂ ∞ K) : ContDiff ℂ ∞ (outsideRowNormal e K) :=
  contDiff_complexProduct _ _ (smoothRemainingRows e) (hK.comp (smoothSelectedRows e))

/-- Every normal value lifts to the derivative on the original matrix,
holding the prefix fixed. The source and target use their original
complex matrix coordinates. -/
theorem outsideRowNormal_surjective_fderiv (e : (Fin b ⊕ Fin m) ≃ Fin a)
    (K : Matrix (Fin b) (Fin r) ℂ → Matrix (Fin r) (Fin k) ℂ)
    (hK : ContDiff ℂ ∞ K) (Y : Matrix (Fin a) (Fin r) ℂ)
    (hcol : (K (selectedRows e Y)).rank = k) :
    Function.Surjective (fderiv ℂ (outsideRowNormal e K) Y) := by
  let B := selectedRows e Y
  let D := remainingRows e Y
  obtain ⟨L,hL⟩ := columnLeftInverse (K B) (by simpa using hcol)
  let lift (W : Matrix (Fin m) (Fin k) ℂ) : Matrix (Fin a) (Fin r) ℂ :=
    (Matrix.fromRows B (D + W*L)).submatrix e.symm id
  have hb (W : Matrix (Fin m) (Fin k) ℂ) : selectedRows e (lift W) = B := by
    ext i j
    change Matrix.fromRows B (D + W*L) (e.symm (e (.inl i))) j = _
    rw [e.symm_apply_apply]
    rfl
  have hd (W : Matrix (Fin m) (Fin k) ℂ) : remainingRows e (lift W) = D + W*L := by
    ext i j
    change Matrix.fromRows B (D + W*L) (e.symm (e (.inr i))) j = _
    rw [e.symm_apply_apply]
    rfl
  have hzero : lift 0 = Y := by
    ext i j
    obtain ⟨t,rfl⟩ := e.surjective i
    cases t with
    | inl i => exact congrFun (congrFun (hb 0) i) j
    | inr i =>
      have he := congrFun (congrFun (hd 0) i) j
      change remainingRows e (lift 0) i j=D i j
      simpa only [Matrix.zero_mul,add_zero] using he
  have hcomp : outsideRowNormal e K ∘ lift = fun W => D*K B + W := by
    funext W
    change remainingRows e (lift W) * K (selectedRows e (lift W)) = _
    rw [hd,hb,Matrix.add_mul,Matrix.mul_assoc,hL]
    congr 1
    ext i j
    simp [Matrix.mul_apply,Matrix.one_apply]
  have hWL : ContDiff ℂ ∞ (fun W : Matrix (Fin m) (Fin k) ℂ => W*L) :=
    contDiff_complexProduct (fun W : Matrix (Fin m) (Fin k) ℂ => W) (fun _ => L)
      contDiff_id (contDiff_const : ContDiff ℂ ∞ (fun _ : Matrix (Fin m) (Fin k) ℂ => L))
  have htail : ContDiff ℂ ∞ (fun W : Matrix (Fin m) (Fin k) ℂ => D + W*L) :=
    contDiff_const.add hWL
  have hlift : ContDiff ℂ ∞ lift := by
    apply contDiff_pi.mpr
    intro i
    obtain ⟨t,rfl⟩ := e.surjective i
    apply contDiff_pi.mpr
    intro j
    cases t with
    | inl i =>
      have he : (fun W => lift W (e (.inl i)) j) = fun _ => B i j :=
        funext fun W => congrFun (congrFun (hb W) i) j
      rw [he]
      exact contDiff_const
    | inr i =>
      have he : (fun W => lift W (e (.inr i)) j) = fun W => (D+W*L) i j :=
        funext fun W => congrFun (congrFun (hd W) i) j
      rw [he]
      exact contDiff_pi.mp (contDiff_pi.mp htail i) j
  let T := Matrix (Fin m) (Fin k) ℂ
  have chain := fderiv_comp (𝕜 := ℂ) (0 : T)
    ((smoothOutsideRowNormal e K hK).differentiable (by simp) (lift 0))
    (hlift.differentiable (by simp) 0)
  have htranslation : HasFDerivAt (fun W : T => D*K B + W) (ContinuousLinearMap.id ℂ T) 0 := by
    exact (hasFDerivAt_id (𝕜 := ℂ) (0 : T)).const_add (D*K B)
  rw [hcomp,htranslation.fderiv,hzero] at chain
  intro W
  refine ⟨fderiv ℂ lift 0 W,?_⟩
  exact (congrArg (fun A : T →L[ℂ] T => A W) chain).symm

end RowSplit

section RankCharts

variable {a b m r d : ℕ}

theorem smoothComplexDet {s : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : X → Matrix (Fin s) (Fin s) ℂ) (hM : ∀ i j, ContDiff ℂ ∞ (fun x => M x i j)) :
    ContDiff ℂ ∞ (fun x => (M x).det) := by
  have hprod (σ : Equiv.Perm (Fin s)) (U : Finset (Fin s)) :
      ContDiff ℂ ∞ (fun x => ∏ i ∈ U, M x (σ i) i) := by
    induction U using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℂ ∞ (fun _ : X => (1 : ℂ)))
    | insert i U hi ih => simpa [Finset.prod_insert hi] using (hM (σ i) i).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ Finset.univ)

def rectangularPrefixKernel (f : (Fin b ⊕ Fin d) ≃ Fin r)
    (P : Matrix (Fin b) (Fin r) ℂ) : Matrix (Fin r) (Fin d) ℂ :=
  prefixKernelFrame (Equiv.refl (Fin b)).toEmbedding f (Equiv.refl (Fin d)).toEmbedding P

theorem smoothRectangularPrefixKernel (f : (Fin b ⊕ Fin d) ≃ Fin r) :
    ContDiff ℂ ∞ (rectangularPrefixKernel f) := by
  let e := (Equiv.refl (Fin b)).toEmbedding
  let w := (Equiv.refl (Fin d)).toEmbedding
  let A := fun P : Matrix (Fin b) (Fin r) ℂ => prefixPivot e f P
  let B := fun P : Matrix (Fin b) (Fin r) ℂ => prefixFreeBlock e f P
  have hA (i j : Fin b) : ContDiff ℂ ∞ (fun P => A P i j) :=
    (contDiff_apply ℂ (fun _ : Fin r => ℂ) (f (.inl j))).comp
      (contDiff_apply ℂ (fun _ : Fin b => Fin r → ℂ) i)
  have hB (i : Fin b) (j : Fin d) : ContDiff ℂ ∞ (fun P => B P i j) :=
    (contDiff_apply ℂ (fun _ : Fin r => ℂ) (f (.inr j))).comp
      (contDiff_apply ℂ (fun _ : Fin b => Fin r → ℂ) i)
  have hdet := smoothComplexDet A hA
  have hadj (i j : Fin b) : ContDiff ℂ ∞ (fun P => (A P).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    apply smoothComplexDet
    intro u v
    by_cases h : u=j
    · subst u
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simpa only [Matrix.updateRow_ne h] using hA u v
  apply contDiff_pi.mpr
  intro i
  obtain ⟨t,rfl⟩ := f.surjective i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℂ ∞ (fun P : Matrix (Fin b) (Fin r) ℂ => prefixKernelFrame e f w P (f t) j)
  cases t with
  | inl u =>
    simp_rw [prefixKernelFrame_at_pivot, Matrix.mul_apply]
    exact (ContDiff.sum (fun v _ => (hadj u v).mul (hB v (w j)))).neg
  | inr u =>
    simp_rw [prefixKernelFrame_at_free]
    by_cases h : u = w j
    · simpa only [if_pos h] using hdet
    · simp only [if_neg h]
      exact contDiff_const

/-- The rank chart normal actually vanishes at the selected minor of
the sample's attained rank. No inverse of a varying singular matrix
occurs off the chart. -/
theorem rectangularOutsideRankChart (i : Fin b ↪ Fin a) (j : Fin b ↪ Fin r)
    (Y : Matrix (Fin a) (Fin r) ℂ) (hminor : (Y.submatrix i j).det ≠ 0) (hrank : Y.rank ≤ b) :
    let e := (completeFirstPivot i).choose
    let f := (completeFirstPivot j).choose
    let N := outsideRowNormal e (rectangularPrefixKernel f)
    N Y = 0 ∧ ContDiff ℂ ∞ N ∧ Function.Surjective (fderiv ℂ N Y) := by
  let e := (completeFirstPivot i).choose
  let f := (completeFirstPivot j).choose
  let w := (Equiv.refl (Fin (r-b))).toEmbedding
  let P := selectedRows e Y
  have hp : P = Y.submatrix i id := by
    ext u v
    exact congrArg (fun l => Y l v) ((completeFirstPivot i).choose_spec u)
  have hA : prefixPivot i f Y = Y.submatrix i j := by
    ext u v
    exact congrArg (fun l => Y (i u) l) ((completeFirstPivot j).choose_spec v)
  have hdet : (prefixPivot i f Y).det ≠ 0 := hA.symm ▸ hminor
  have hframe : rectangularPrefixKernel f P = prefixKernelFrame i f w Y := by
    rw [hp]
    rfl
  have hzero := prefixKernelFrame_in_kernel i f w Y hdet hrank
  have hinj := prefixKernelFrame_injective i f w Y hdet
  change outsideRowNormal e (rectangularPrefixKernel f) Y = 0 ∧ _
  refine ⟨?_,smoothOutsideRowNormal e _ (smoothRectangularPrefixKernel f),?_⟩
  · change remainingRows e Y * rectangularPrefixKernel f P = 0
    rw [hframe]
    calc
      _ = (Y * prefixKernelFrame i f w Y).submatrix (e ∘ Sum.inr) id :=
        Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) id
      _ = 0 := by rw [hzero]; rfl
  · apply outsideRowNormal_surjective_fderiv e _ (smoothRectangularPrefixKernel f)
    change (rectangularPrefixKernel f P).rank = r-b
    rw [hframe]
    change Module.finrank ℂ (LinearMap.range (prefixKernelFrame i f w Y).mulVecLin) = r-b
    rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_fin_fun]

/-- Use the cross Gram between the independent prefix and every other
row. If the original full Gram vanishes, all these equations do. Every
one of them has an independent complex differential. -/
theorem crossGramOutsideChart (i : Fin b ↪ Fin a) (j : Fin b ↪ Fin r)
    (F : Matrix (Fin r) (Fin r) ℂ) (hF : F.det ≠ 0)
    (Y : Matrix (Fin a) (Fin r) ℂ) (hminor : (Y.submatrix i j).det ≠ 0)
    (hgram : Y*F*Y.transpose = 0) :
    let e := (completeFirstPivot i).choose
    let K := fun P : Matrix (Fin b) (Fin r) ℂ => F*P.transpose
    let N := outsideRowNormal e K
    N Y = 0 ∧ ContDiff ℂ ∞ N ∧ Function.Surjective (fderiv ℂ N Y) := by
  let e := (completeFirstPivot i).choose
  let K := fun P : Matrix (Fin b) (Fin r) ℂ => F*P.transpose
  let P := selectedRows e Y
  have hK : ContDiff ℂ ∞ K := contDiff_complexProduct (fun _ : Matrix (Fin b) (Fin r) ℂ => F)
    (fun P => P.transpose) (contDiff_const : ContDiff ℂ ∞ (fun _ : Matrix (Fin b) (Fin r) ℂ => F))
    (contDiff_complexTranspose (fun P : Matrix (Fin b) (Fin r) ℂ => P) contDiff_id)
  have hp : P = Y.submatrix i id := by
    ext u v
    exact congrArg (fun l => Y l v) ((completeFirstPivot i).choose_spec u)
  have hr : P.rank = b := by
    have hminor' : (P.submatrix id j).det ≠ 0 := by
      rw [hp]
      exact hminor
    exact (fullSelectedRowRank P j hminor').trans (Fintype.card_fin _)
  refine ⟨?_,smoothOutsideRowNormal e K hK,?_⟩
  · change remainingRows e Y * (F * P.transpose) = 0
    have he : remainingRows e Y * (F * P.transpose) =
        (Y*F*Y.transpose).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) := by
      calc
        _ = (remainingRows e Y * F) * P.transpose := (Matrix.mul_assoc _ _ _).symm
        _ = ((Y*F).submatrix (e ∘ Sum.inr) id) * P.transpose := by
          rw [← Matrix.submatrix_mul_equiv Y F (e ∘ Sum.inr) (Equiv.refl _) id]
          rfl
        _ = _ := Matrix.submatrix_mul_equiv (Y*F) Y.transpose (e ∘ Sum.inr) (Equiv.refl _) (e ∘ Sum.inl)
    rw [he,hgram]
    rfl
  · apply outsideRowNormal_surjective_fderiv e K hK
    change (F*P.transpose).rank = b
    rw [Matrix.rank_mul_eq_right_of_det_ne_zero F P.transpose hF,P.rank_transpose,hr]

end RankCharts

section AbsoluteFee

/-- Projecting the slots of the pivot rows into the entire graph
charges each stored entry once. Genuine isolates contribute one diagonal. -/
theorem sparseTotalWitnessBudget {v r : ℕ} {K : Type*} [Field K]
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :
    Module.finrank K (SparseWitnessCoordinates K star i z) + 1 ≤
      ∑ j : Fin v, (star j).card := by
  let T := (j : Fin v) × ↥(star j)
  let f : SparsePivotSlots star i → T := fun x => ⟨i x.1,x.2⟩
  have inj : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he : a=b := i.injective (congrArg Sigma.fst h)
    subst b
    have ht : x.val = y.val := congrArg (fun p : T => p.2.val) h
    rw [Subtype.ext ht]
  have hc := Fintype.card_le_of_injective f inj
  have ht : Fintype.card T = ∑ j : Fin v, (star j).card := by simp [T,Fintype.card_sigma]
  have hpos : 0 < Fintype.card (SparsePivotSlots star i) := Fintype.card_pos_iff.mpr ⟨z⟩
  have hcard : Fintype.card {j : SparsePivotSlots star i // j ≠ z} =
      Fintype.card (SparsePivotSlots star i)-1 := by
    rw [Fintype.card_subtype_compl (fun j : SparsePivotSlots star i => j=z)]
    simp
  change Module.finrank K ({j : SparsePivotSlots star i // j ≠ z} → K) + 1 ≤ _
  rw [Module.finrank_pi,hcard]
  omega

/-- The projected dimension is the actual nested-floor value in the
manuscript. The cheaper of the pivot-row and entire graph budgets is
used in the two different ranges of formal rank. Both complex
coordinates of every marking are paid. -/
theorem largeProjectedSparseRealBill (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, let a := ((n/20)/5)/2
      let S := Nat.sqrt n+1
      ∀ r, 10000 < r → ∀ c ≤ a, 2*c ≤ r → ∀ Δ ≤ C*S, ∀ w ≤ r*(Δ+1),
        w ≤ C*n*S →
        let host := n + n/20 + C*S + 4*n + 2*w
        ((r ≤ a ∨ 2*c ≤ a) → host < (a-c)*(r-c)) ∧
        (a < r → host < (a-a/2)*(a/2)) := by
  let B := 2000000*(C+1)
  obtain ⟨n₁,h₁⟩ := inertiaSquareRootReserve B
  refine ⟨max 50000 n₁,?_⟩
  intro n hn
  let a := ((n/20)/5)/2
  let S := Nat.sqrt n+1
  let b := a/2
  change ∀ r, 10000 < r → ∀ c ≤ a, 2*c ≤ r → ∀ Δ ≤ C*S, ∀ w ≤ r*(Δ+1), w ≤ C*n*S → _
  intro r hr c hc hiso Δ hΔ w hw hwtotal
  have hnlarge : 50000 ≤ n := (le_max_left _ _).trans hn
  have hn201 : n ≤ 201*a := by dsimp [a]; omega
  have hn500 : n ≤ 500*b := by dsimp [b,a]; omega
  have hspos : 1 ≤ S := by dsimp [S]; omega
  have htail := h₁ n ((le_max_right _ _).trans hn) (B*S) le_rfl
  change 80*(1+S+2*(B*S)) ≤ n at htail
  have hbase : n+n/20+C*S+4*n ≤ 6*n := by
    have hcs : 2*(C*S) ≤ n := by dsimp [B] at htail; nlinarith
    omega
  have hdegree : 32*(Δ+1) ≤ a := by dsimp [B] at htail; nlinarith
  have hb : 500*(7+2*C*S) ≤ b := by dsimp [B] at htail; nlinarith
  have hhi : n+n/20+C*S+4*n+2*w < b*b := by
    calc
      _ ≤ 6*n + 2*(C*n*S) := Nat.add_le_add hbase (Nat.mul_le_mul_left 2 hwtotal)
      _ < n*(7+2*C*S) := by nlinarith
      _ ≤ (500*b)*(7+2*C*S) := Nat.mul_le_mul_right _ hn500
      _ = b*(500*(7+2*C*S)) := by ring
      _ ≤ b*b := Nat.mul_le_mul_left b hb
  have hlow (hle : r ≤ a) : n+n/20+C*S+4*n+2*w < (a-c)*(r-c) := by
    have h₁' : a ≤ 2*(a-c) := by omega
    have h₂' : r ≤ 2*(r-c) := by omega
    have hfee := Nat.mul_le_mul h₁' h₂'
    rw [show 2*(a-c)*(2*(r-c)) = 4*((a-c)*(r-c)) by ring] at hfee
    have hw' : 32*w ≤ a*r := by
      calc
        _ ≤ 32*(r*(Δ+1)) := Nat.mul_le_mul_left 32 hw
        _ = r*(32*(Δ+1)) := by ring
        _ ≤ r*a := Nat.mul_le_mul_left r hdegree
        _ = a*r := Nat.mul_comm _ _
    have hratio : 10001*a ≤ a*r := by
      rw [Nat.mul_comm 10001 a]
      exact Nat.mul_le_mul_left a (by omega)
    omega
  constructor
  · intro h
    by_cases hle : r ≤ a
    · exact hlow hle
    · have hhalf := h.resolve_left hle
      exact hhi.trans_le (Nat.mul_le_mul (by dsimp [b]; omega) (by dsimp [b]; omega))
  · intro _
    exact hhi.trans_le (Nat.mul_le_mul_right b (by dsimp [b]; omega))

end AbsoluteFee

/-- A finite menu with the actual pivot names, including all attained
ranks for the rectangular branch. The cross Gram branch only uses
floor(a/2) independent rows and their column certificate. -/
abbrev LargeSparseRankChart (a r : ℕ) :=
  ((c : Fin (a+1)) × ((Fin c.val ↪ Fin a) × (Fin c.val ↪ Fin r))) ⊕
    ((Fin (a/2) ↪ Fin a) × (Fin (a/2) ↪ Fin r))

def largeChartHeight {a r : ℕ} : LargeSparseRankChart a r → ℕ
  | .inl ⟨c,_,_⟩ => a-c.val
  | .inr _ => a-a/2

def largeChartWidth {a r : ℕ} : LargeSparseRankChart a r → ℕ
  | .inl ⟨c,_,_⟩ => r-c.val
  | .inr _ => a/2

/-- Global polynomial extension of each chart, with no choice of a
nullspace basis depending on the data. -/
def largeSparseNormal {a r : ℕ} (s : LargeSparseRankChart a r) (F : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin a) (Fin r) ℂ → Matrix (Fin (largeChartHeight s)) (Fin (largeChartWidth s)) ℂ :=
  match s with
  | .inl ⟨_,i,j⟩ =>
    outsideRowNormal (completeFirstPivot i).choose (rectangularPrefixKernel (completeFirstPivot j).choose)
  | .inr (i,_) =>
    outsideRowNormal (completeFirstPivot i).choose (fun P => F*P.transpose)

/-- Joint smoothness when the same normalized sparse witness changes
both the effective sample and the central form. -/
theorem contDiff_largeSparseNormal {a r : ℕ} (s : LargeSparseRankChart a r) :
    ContDiff ℂ ∞ (fun z : Matrix (Fin r) (Fin r) ℂ × Matrix (Fin a) (Fin r) ℂ =>
      largeSparseNormal s z.1 z.2) := by
  rcases s with ⟨_,i,j⟩ | ⟨i,j⟩
  · exact (smoothOutsideRowNormal _ _ (smoothRectangularPrefixKernel (completeFirstPivot j).choose)).comp
      contDiff_snd
  · let e := (completeFirstPivot i).choose
    exact contDiff_complexProduct _ _ ((smoothRemainingRows e).comp contDiff_snd)
      (contDiff_complexProduct _ _ contDiff_fst (contDiff_complexTranspose _
        ((smoothSelectedRows e).comp contDiff_snd)))

/-- Every high-rank zero of the actual isotropic sample gives a member
of the finite normal menu. Its real bill includes the material, angle,
moving plane and complex projective witness; its complex derivative
is onto. Only this numerical complex rank is needed on the real slice. -/
theorem largeSparseNormalAtIsotropicSample {n r : ℕ} (C : ℕ)
    (hn : (largeProjectedSparseRealBill C).choose ≤ n)
    (hr : 10000 < r) (Δ w : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hw : w ≤ r*(Δ+1)) (hwtotal : w ≤ C*n*(Nat.sqrt n+1))
    (F : Matrix (Fin r) (Fin r) ℂ) (hF : F.det ≠ 0)
    (Y : Matrix (Fin (((n/20)/5)/2)) (Fin r) ℂ) (hzero : Y*F*Y.transpose = 0) :
    ∃ s : LargeSparseRankChart (((n/20)/5)/2) r, largeSparseNormal s F Y = 0 ∧
      Function.Surjective (fderiv ℂ (largeSparseNormal s F) Y) ∧
      n+n/20+C*(Nat.sqrt n+1)+4*n+2*w < largeChartHeight s * largeChartWidth s := by
  let a := ((n/20)/5)/2
  let c := Y.rank
  have hc : c ≤ a := by simpa [c] using Y.rank_le_card_height
  have hiso := isotropicEffectiveRank F hF Y hzero
  have fee := (largeProjectedSparseRealBill C).choose_spec n hn r hr c hc hiso Δ hΔ w hw hwtotal
  by_cases hlow : r ≤ a ∨ 2*c ≤ a
  · obtain ⟨i,j,hp⟩ := existsInvertibleRectangularPivot Y
    let s : LargeSparseRankChart a r := .inl ⟨⟨c,by omega⟩,i,j⟩
    have h := rectangularOutsideRankChart i j Y hp le_rfl
    exact ⟨s,h.1,h.2.2,fee.1 hlow⟩
  · obtain ⟨i,j,hp⟩ := existsRectangularMinorOfLE Y (show a/2 ≤ c by omega)
    let s : LargeSparseRankChart a r := .inr (i,j)
    have h := crossGramOutsideChart i j F hF Y hp hzero
    exact ⟨s,h.1,h.2.2,fee.2 (by omega)⟩

section JointNumerical

variable {O A B U L R J : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype U]
  [Fintype L] [Fintype R] [Fintype J] {n a v r : ℕ}

/-- The effective sample as a continuous complex-linear reading in the
actual projected columns, retaining the numerical ordering of the names. -/
def projectedEffectiveFrame {V : Type*} [Fintype V] (ord : Fin v ≃ V)
    (S : Matrix (Fin r) (Fin v) ℂ) :
    (V → Fin a → ℂ) →L[ℂ] Matrix (Fin a) (Fin r) ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ∑ l : Fin v, S j l • ((ContinuousLinearMap.proj i : (Fin a → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (ord l)))

theorem projectedEffectiveFrame_apply {V : Type*} [Fintype V] (ord : Fin v ≃ V)
    (S : Matrix (Fin r) (Fin v) ℂ) (w : V → Fin a → ℂ) :
    projectedEffectiveFrame ord S w = (Matrix.of fun i j => w (ord j) i)*S.transpose := by
  ext i j
  change (∑ l : Fin v,S j l • ((ContinuousLinearMap.proj i : (Fin a → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj (ord l)))) w=_
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem projectedEffectiveFrame_surjective {V : Type*} [Fintype V] (ord : Fin v ≃ V)
    (S : Matrix (Fin r) (Fin v) ℂ) (i : Fin r ↪ Fin v) (hp : (S.submatrix id i).det ≠ 0) :
    Function.Surjective (projectedEffectiveFrame (a := a) ord S) := by
  intro Y
  obtain ⟨P,hP,_⟩ := sparseSampleLiftOnPivot i S hp Y
  refine ⟨fun j k => P k (ord.symm j),?_⟩
  rw [projectedEffectiveFrame_apply]
  have he : (Matrix.of fun k j => P k (ord.symm (ord j))) = P := by
    ext k j
    simp
  rw [he,hP]

private theorem surjective_normal_pull {E H P W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (X : E → H) (L : H →L[ℂ] P) (N : P → W) (w : E)
    (hX : DifferentiableAt ℂ X w) (hN : DifferentiableAt ℂ N (L (X w)))
    (ontoX : Function.Surjective (fderiv ℂ X w)) (ontoL : Function.Surjective L)
    (ontoN : Function.Surjective (fderiv ℂ N (L (X w)))) :
    Function.Surjective (fderiv ℂ (fun t => N (L (X t))) w) := by
  have h := (hN.hasFDerivAt.comp w (L.hasFDerivAt.comp w hX.hasFDerivAt)).fderiv
  change Function.Surjective (fderiv ℂ (N ∘ (fun y => L y) ∘ X) w)
  rw [h]
  exact ontoN.comp (ontoL.comp ontoX)

private theorem elect_sparse_matrix_normal {n v : ℕ} (C : ℕ) (hn : (largeProjectedSparseRealBill C).choose≤n)
    (Δ : ℕ) (hΔ : Δ≤C*(Nat.sqrt n+1)) (star : Fin v → Finset (Fin v)) (hdegree : ∀ j,(star j).card≤Δ+1)
    (htotal : (∑ j : Fin v,(star j).card)≤C*n*(Nat.sqrt n+1))
    (D : Matrix (Fin v) (Fin v) ℂ) (hs : D.IsSymm) (large : 10000<D.rank)
    (supp : ∀ i j,j∉star i → D i j=0) (P : Matrix (Fin (((n/20)/5)/2)) (Fin v) ℂ) (zero : P*D*P.transpose=0) :
    ∃ (i : Fin D.rank ↪ Fin v) (z : SparsePivotSlots star i) (u : SparseWitnessCoordinates ℂ star i z)
      (s : LargeSparseRankChart (((n/20)/5)/2) D.rank),
      let S := sparseWitnessRows star i z u
      let N := largeSparseNormal s (sparseCentralForm i S)
      (S.submatrix id i).det≠0 ∧ N (P*S.transpose)=0 ∧ Function.Surjective (fderiv ℂ N (P*S.transpose)) ∧
      n+n/20+C*(Nat.sqrt n+1)+4*n+2*Module.finrank ℂ (SparseWitnessCoordinates ℂ star i z)<
        largeChartHeight s*largeChartWidth s := by
  have nonzero : D≠0 := by
    rintro rfl
    have impossible : 10000<0 := by simpa only [Matrix.rank_zero] using large
    exact (Nat.not_lt_zero _ impossible)
  obtain ⟨i,z,u,_,_,_,size,pivot,_,nonsing,isotropic,_⟩ :=
    sparseGramWitnessAndFrame star D hs nonzero supp Δ hdegree P zero
  let d := Module.finrank ℂ (SparseWitnessCoordinates ℂ star i z)
  have deg : d≤D.rank*(Δ+1) := (Nat.le_succ d).trans size
  have total : d≤C*n*(Nat.sqrt n+1) := (Nat.le_succ d).trans ((sparseTotalWitnessBudget (K := ℂ) star i z).trans htotal)
  let S := sparseWitnessRows star i z u
  obtain ⟨s,hit,onto,bill⟩ := largeSparseNormalAtIsotropicSample C hn large Δ d hΔ deg total
    (sparseCentralForm i S) nonsing (P*S.transpose) isotropic
  exact ⟨i,z,u,s,pivot,hit,onto,bill⟩

private theorem pull_normal_at_value {E H P W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (X : E → H) (L : H →L[ℂ] P) (N : P → W) (w : E) (y : P)
    (value : L (X w)=y) (dx : DifferentiableAt ℂ X w) (sx : Function.Surjective (fderiv ℂ X w))
    (sl : Function.Surjective L) (hit : N y=0) (dn : DifferentiableAt ℂ N y)
    (sn : Function.Surjective (fderiv ℂ N y)) :
    N (L (X w))=0 ∧ Function.Surjective (fderiv ℂ (fun t => N (L (X t))) w) := by
  subst y
  exact ⟨hit,surjective_normal_pull X L N w dx dn sx sl sn⟩

private theorem matrix_normal_fixed_differentiable {a r : ℕ} (s : LargeSparseRankChart a r)
    (F : Fin r → Fin r → ℂ) (y : Fin a → Fin r → ℂ) :
    DifferentiableAt ℂ (largeSparseNormal s F) y := by
  have joint := (contDiff_largeSparseNormal s).differentiable (by simp) (F,y)
  have slice : DifferentiableAt ℂ (fun t : Fin a → Fin r → ℂ => (F,t)) y :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) F y).differentiableAt
  exact joint.comp y slice

private theorem joint_register_differentiable {k n : ℕ} (H : Matrix (Fin k) (Fin n) ℂ)
    (old : Matrix (Fin n) U ℂ) (left : Matrix (Fin n) L ℂ) (right : Matrix (Fin n) R ℂ)
    (oL : Matrix O L ℂ) (oR : Matrix O R ℂ) (w : ProjectedJointCells O U A L B R J n → ℂ) :
    DifferentiableAt ℂ (projectedJointRegisterValues H old left right oL oR) w := by
  let C₀ := projectedJointRegisterRead (O := O) (A := A) (B := B) (J := J) H old left right
  let c : RegisteredNames O A B J → Fin k → ℂ :=
    Sum.elim (fun o => (H*left).mulVec (oL o)+(H*right).mulVec (oR o)) (fun _ => 0)
  exact C₀.differentiableAt.const_add c

/-- On the finite common projected register chart the actual joint
numerical-and-raw variables supply every normal direction. One normalized
sparse pivot fixes the form, the sample and the charged complex witness
dimension; one finite rank chart fixes all polynomial equations. -/
theorem projectedJointLargeSparseChart
    (C : ℕ) (hn : (largeProjectedSparseRealBill C).choose ≤ n)
    (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1)) (star : Fin v → Finset (Fin v))
    (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (htotal : (∑ j : Fin v, (star j).card) ≤ C*n*(Nat.sqrt n+1))
    (ord : Fin v ≃ RegisteredNames O A B J)
    (T : Matrix (Fin (((n/20)/5)/2)) (Fin n) ℂ)
    (old : Matrix (Fin n) U ℂ) (left : Matrix (Fin n) L ℂ) (right : Matrix (Fin n) R ℂ)
    (ho : (T*old).rank = ((n/20)/5)/2) (hl : (T*left).rank = ((n/20)/5)/2)
    (hr : (T*right).rank = ((n/20)/5)/2)
    (oL : Matrix O L ℂ) (oR : Matrix O R ℂ) (w : ProjectedJointCells O U A L B R J n → ℂ)
    (D : Matrix (Fin v) (Fin v) ℂ) (hD : D.IsSymm) (hlarge : 10000 < D.rank)
    (hsupp : ∀ i j, j ∉ star i → D i j = 0)
    (hz : let X := projectedJointRegisterValues T old left right oL oR w
          let P := Matrix.of fun i j => X (ord j) i
          P*D*P.transpose = 0) :
    ∃ (i : Fin D.rank ↪ Fin v) (z : SparsePivotSlots star i) (u : SparseWitnessCoordinates ℂ star i z)
      (s : LargeSparseRankChart (((n/20)/5)/2) D.rank),
      let S := sparseWitnessRows star i z u
      let G := fun t => largeSparseNormal s (sparseCentralForm i S)
        (projectedEffectiveFrame ord S (projectedJointRegisterValues T old left right oL oR t))
      G w = 0 ∧ Function.Surjective (fderiv ℂ G w) ∧
      n+n/20+C*(Nat.sqrt n+1)+4*n+2*Module.finrank ℂ (SparseWitnessCoordinates ℂ star i z) <
        largeChartHeight s * largeChartWidth s := by
  let X : (ProjectedJointCells O U A L B R J n → ℂ) → RegisteredNames O A B J → Fin (((n/20)/5)/2) → ℂ :=
    projectedJointRegisterValues T old left right oL oR
  let P : Matrix (Fin (((n/20)/5)/2)) (Fin v) ℂ := Matrix.of fun h j => X w (ord j) h
  obtain ⟨i,z,u,s,pivot,zero,onto,bill⟩ := elect_sparse_matrix_normal C hn Δ hΔ star hdegree htotal D hD hlarge hsupp P hz
  let a := ((n/20)/5)/2
  let S : Fin D.rank → Fin v → ℂ := sparseWitnessRows star i z u
  let Q : Fin a → Fin D.rank → ℂ := P*Matrix.transpose S
  let reader : (RegisteredNames O A B J → Fin a → ℂ) →L[ℂ] (Fin a → Fin D.rank → ℂ) :=
    projectedEffectiveFrame ord S
  let normal : (Fin a → Fin D.rank → ℂ) → Fin (largeChartHeight s) → Fin (largeChartWidth s) → ℂ :=
    largeSparseNormal s (sparseCentralForm i S)
  have coord : reader (X w)=Q := projectedEffectiveFrame_apply ord S (X w)
  have sr : Function.Surjective reader := projectedEffectiveFrame_surjective ord S i pivot
  have dn : DifferentiableAt ℂ normal Q := matrix_normal_fixed_differentiable s (sparseCentralForm i S) Q
  have base := pull_normal_at_value X reader normal w Q coord (joint_register_differentiable T old left right oL oR w)
    (projectedJointRegisterValues_submersive T old left right oL oR w ho hl hr) sr zero dn onto
  exact ⟨i,z,u,s,base.1,base.2,bill⟩

end JointNumerical

end CriticalEmbedding.Coefficients
