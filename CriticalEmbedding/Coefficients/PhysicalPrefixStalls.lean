import CriticalEmbedding.Coefficients.ComplexPrefixFrame
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

/-!
# Counts of stalls in the actual ordered material score table

The recursive rank count is converted into an increasing selection of
ordinary indices. Each selected index retains the whole preceding
tuple, including ordinary names which are not selected. The associated
chart and pencil are computed from that earlier physical matrix.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.PhysicalPrefix

open Matrix Set Function ComplexPrefix
open scoped Classical BigOperators ContDiff Topology CriticalEmbedding.Coefficients.Continuation.AtlasParameterInstances

section Ordered

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {m k b : ℕ}

/-- The prefix includes all earlier scores in their original order. -/
def before (L : Submodule F V) (f : Fin m → V →ₗ[F] F) (j : Fin m) : Submodule F V where
  carrier := {v | v ∈ L ∧ ∀ i, i < j → f i v = 0}
  zero_mem' := ⟨L.zero_mem,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    exact ⟨L.add_mem hv hw,fun i hi => by rw [map_add,hv' i hi,hw' i hi,zero_add]⟩
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    exact ⟨L.smul_mem c hv,fun i hi => by rw [map_smul,hv' i hi,smul_zero]⟩

@[simp] theorem before_zero (L : Submodule F V) (f : Fin (m+1) → V →ₗ[F] F) :
    before L f 0 = L := by
  ext v
  change (v ∈ L ∧ ∀ i : Fin (m+1), i < 0 → f i v = 0) ↔ v ∈ L
  simp

theorem before_succ (L : Submodule F V) (f : Fin (m+1) → V →ₗ[F] F) (j : Fin m) :
    before L f j.succ = before (L ⊓ (f 0).ker) (fun i => f i.succ) j := by
  ext v
  constructor
  · rintro ⟨hv,hp⟩
    exact ⟨⟨hv,hp 0 (Fin.succ_pos j)⟩,fun i hi => hp i.succ (Fin.succ_lt_succ_iff.mpr hi)⟩
  · rintro ⟨⟨hv,h₀⟩,hp⟩
    refine ⟨hv,?_⟩
    intro i
    refine Fin.cases (fun _ => h₀) (fun s hs => hp s (Fin.succ_lt_succ_iff.mp hs)) i

/-- A charged index is an actual prefix having at least k kernel
dimensions on which the particular next score vanishes. -/
def Charged (k : ℕ) (L : Submodule F V) (f : Fin m → V →ₗ[F] F) (i : Fin m) : Prop :=
  k ≤ Module.finrank F (before L f i) ∧ before L f i ≤ (f i).ker

def charged (k : ℕ) (L : Submodule F V) (f : Fin m → V →ₗ[F] F) : Finset (Fin m) :=
  Finset.univ.filter (Charged k L f)

private theorem count_sum (k : ℕ) (L : Submodule F V) (f : Fin m → V →ₗ[F] F) :
    largePrefixStalls k L (List.ofFn f) = ∑ i, if Charged k L f i then 1 else 0 := by
  induction m generalizing L with
  | zero => simp [largePrefixStalls]
  | succ m ih =>
    rw [List.ofFn_succ,largePrefixStalls,Fin.sum_univ_succ]
    have he := ih (L ⊓ (f 0).ker) (fun i => f i.succ)
    change _ + largePrefixStalls k (L ⊓ (f 0).ker) (List.ofFn fun i => f i.succ) = _
    rw [he]
    have head : Charged k L f 0 ↔ k ≤ Module.finrank F L ∧ L ≤ (f 0).ker :=
      (congrArg (fun S : Submodule F V => k ≤ Module.finrank F S ∧ S ≤ (f 0).ker) (before_zero L f)).to_iff
    have tail (i : Fin m) : Charged k L f i.succ ↔ Charged k (L ⊓ (f 0).ker) (fun i => f i.succ) i :=
      (congrArg (fun S : Submodule F V => k ≤ Module.finrank F S ∧ S ≤ (f i.succ).ker) (before_succ L f i)).to_iff
    simp only [head,tail]

theorem count_charged (k : ℕ) (L : Submodule F V) (f : Fin m → V →ₗ[F] F) :
    largePrefixStalls k L (List.ofFn f) = (charged k L f).card := by
  rw [count_sum]
  simpa only [charged,Nat.cast_id] using
    (Finset.natCast_card_filter (R := ℕ) (Charged k L f) (Finset.univ : Finset (Fin m))).symm

/-- The selection is increasing, with distinct indices, whatever
closed sets the pointwise rank strata occupy. -/
theorem select_charged (k b : ℕ) (L : Submodule F V) (f : Fin m → V →ₗ[F] F)
    (h : b ≤ largePrefixStalls k L (List.ofFn f)) :
    ∃ s : Fin b ↪o Fin m, ∀ i, Charged k L f (s i) := by
  rw [count_charged] at h
  obtain ⟨U,hU,hcard⟩ := Finset.exists_subset_card_eq h
  exact ⟨U.orderEmbOfFin hcard,fun i => (Finset.mem_filter.mp (hU (U.orderEmbOfFin_mem hcard i))).2⟩

end Ordered

section Actual

variable {h n a m k b r d : ℕ}

/-- Evaluation of one true restricted square on the coefficients of a
symmetric form, including both occurrences of the off-diagonal entries. -/
def reading (T : Matrix (Fin a) (Fin n) ℂ) (x : Fin n → ℂ) : (Fin (slots a) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j, squareRow (T.mulVec x) j • LinearMap.proj j

theorem reading_apply (T : Matrix (Fin a) (Fin n) ℂ) (x : Fin n → ℂ) (w : Fin (slots a) → ℂ) :
    reading T x w = dotProduct (squareRow (T.mulVec x)) w := by
  simp [reading,dotProduct,smul_eq_mul]

theorem reading_value (T : Matrix (Fin a) (Fin n) ℂ) (x : Fin n → ℂ) (w : Fin (slots a) → ℂ) :
    reading T x w = value (extension T (stressEntries a w)) x := by
  rw [reading_apply,squareRow_apply,value_extension]

def earlier (x : Fin m → Fin n → ℂ) (i : Fin m) : Fin i.val → Fin n → ℂ :=
  fun j => x ⟨j.val,j.isLt.trans i.isLt⟩

def atIndex (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ) (i : Fin m) := appendOrdinary B T (earlier x i)

/-- The matrix keeps every old row and every entry of its ordinary
argument. It can be used on the entire tuple or on an arbitrary prefix. -/
theorem append_mem (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ) (w : Fin (slots a) → ℂ) :
    w ∈ (Matrix.of (appendOrdinary B T x)).mulVecLin.ker ↔
      w ∈ (Matrix.of B).mulVecLin.ker ∧ ∀ j, reading T (x j) w = 0 := by
  change (Matrix.of (appendOrdinary B T x)).mulVec w = 0 ↔ _
  constructor
  · intro he
    constructor
    · change (Matrix.of B).mulVec w = 0
      funext i
      simpa only [Matrix.mulVec,Matrix.of_apply,appendOrdinary_initial,Pi.zero_apply] using
        congrFun he (finSumFinEquiv (Sum.inl i))
    · intro j
      rw [reading_apply]
      simpa only [Matrix.mulVec,Matrix.of_apply,appendOrdinary_earlier,Pi.zero_apply] using
        congrFun he (finSumFinEquiv (Sum.inr j))
  · rintro ⟨hb,ho⟩
    change (Matrix.of B).mulVec w = 0 at hb
    funext i
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
    cases u with
    | inl i => simpa only [Matrix.mulVec,Matrix.of_apply,appendOrdinary_initial,Pi.zero_apply] using congrFun hb i
    | inr i => simpa only [reading_apply,Matrix.mulVec,Matrix.of_apply,appendOrdinary_earlier,Pi.zero_apply] using ho i

theorem before_eq_kernel (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ) (i : Fin m) :
    before (Matrix.of B).mulVecLin.ker (fun j => reading T (x j)) i =
      (Matrix.of (atIndex B T x i)).mulVecLin.ker := by
  ext w
  rw [atIndex,append_mem]
  change (w ∈ (Matrix.of B).mulVecLin.ker ∧ ∀ j, j < i → reading T (x j) w = 0) ↔ _
  constructor
  · rintro ⟨hB,hx⟩
    exact ⟨hB,fun j => hx ⟨j.val,j.isLt.trans i.isLt⟩ j.isLt⟩
  · rintro ⟨hB,hx⟩
    exact ⟨hB,fun j hj => hx ⟨j.val,hj⟩⟩

theorem appended_eq_kernel (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ) :
    appendedKernel (Matrix.of B).mulVecLin.ker (List.ofFn fun j => reading T (x j)) =
      (Matrix.of (appendOrdinary B T x)).mulVecLin.ker := by
  ext w
  rw [mem_appendedKernel,append_mem]
  exact and_congr_right fun _ => List.forall_mem_ofFn_iff

private theorem append_one_kernel (P : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec v))).mulVecLin.ker =
      (Matrix.of P).mulVecLin.ker ⊓ (reading T v).ker := by
  ext w
  change (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec v))).mulVec w = 0 ↔
    (Matrix.of P).mulVec w = 0 ∧ reading T v w = 0
  constructor
  · intro he
    exact ⟨funext fun j => congrFun he (Sum.inl j),(reading_apply T v w).trans (congrFun he (Sum.inr ()))⟩
  · rintro ⟨hP,hv⟩
    funext i
    rcases i with j | ⟨⟩
    · exact congrFun hP j
    · exact (reading_apply T v w).symm.trans hv

/-- No rank increase is equivalent to vanishing of the actual new
square on the entire earlier kernel, including degenerate prefixes. -/
theorem stall_iff (P : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ) (v : Fin n → ℂ) :
    (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec v))).rank = (Matrix.of P).rank
      ↔ (Matrix.of P).mulVecLin.ker ≤ (reading T v).ker := by
  let H := Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec v))
  constructor
  · intro hs w hw
    change reading T v w = 0
    exact (reading_apply T v w).trans (equal_appendRank_kills_kernel _ _ hs _ hw)
  · intro he
    have hker : H.mulVecLin.ker = (Matrix.of P).mulVecLin.ker := (append_one_kernel P T v).trans (inf_eq_left.mpr he)
    have hb := (Matrix.of P).mulVecLin.finrank_range_add_finrank_ker
    have hh := H.mulVecLin.finrank_range_add_finrank_ker
    change (Matrix.of P).rank + Module.finrank ℂ (Matrix.of P).mulVecLin.ker = _ at hb
    change H.rank + Module.finrank ℂ H.mulVecLin.ker = _ at hh
    rw [hker] at hh
    change H.rank = _
    omega

def actualStall (k : ℕ) (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ) (i : Fin m) : Prop :=
  let P := atIndex B T x i
  k ≤ Module.finrank ℂ (Matrix.of P).mulVecLin.ker ∧
    (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec (x i)))).rank = (Matrix.of P).rank

theorem charged_iff_actual (k : ℕ) (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ) (i : Fin m) :
    Charged k (Matrix.of B).mulVecLin.ker (fun j => reading T (x j)) i ↔ actualStall k B T x i := by
  unfold Charged actualStall
  rw [before_eq_kernel]
  let P := atIndex B T x i
  change (_ ∧ (Matrix.of P).mulVecLin.ker ≤ (reading T (x i)).ker) ↔
    (_ ∧ (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec (x i)))).rank=(Matrix.of P).rank)
  exact and_congr_right (fun _ => (stall_iff P T (x i)).symm)

/-- Exceeding the budget selects different actual input names in their
original order. Both the prefix dimension and the true rank equality
are certified at each of those same names. -/
theorem select_actual (k b : ℕ) (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ)
    (hc : b ≤ largePrefixStalls k (Matrix.of B).mulVecLin.ker (List.ofFn fun j => reading T (x j))) :
    ∃ u : Fin b ↪o Fin m, ∀ i, actualStall k B T x (u i) := by
  obtain ⟨u,hu⟩ := select_charged k b (Matrix.of B).mulVecLin.ker (fun j => reading T (x j)) hc
  exact ⟨u,fun i => (charged_iff_actual k B T x (u i)).mp (hu i)⟩

end Actual

section OrderedReadings

variable {F E : Type*} [NontriviallyNormedField F] [NormedAddCommGroup E] [NormedSpace F E] {m b : ℕ}

/-- Unselected names remain as ancillary inputs of the original tuple.
They are free to influence every later physical prefix which contains
them. -/
abbrev Unselected (u : Fin b ↪o Fin m) := {j : Fin m // j ∉ range u}

def precedingIndex (i : Fin m) (j : Fin i.val) : Fin m := ⟨j.val,j.isLt.trans i.isLt⟩

private theorem preceding_selected_lt (u : Fin b ↪o Fin m) (i : Fin b) (s : Fin (u i).val)
    {j : Fin b} (hj : u j = precedingIndex (u i) s) : j < i := by
  apply (u.lt_iff_lt).mp
  rw [hj]
  exact s.isLt

/-- A fixed linear reader merges earlier selected entries with the
ordinary ancillary tuple. In particular its domain has no coordinate
for any selected entry at or beyond the current index. -/
def mergeEarlier (u : Fin b ↪o Fin m) (i : Fin b) :
    ((Unselected u → E) × (Fin i.val → E)) →L[F] (Fin (u i).val → E) :=
  ContinuousLinearMap.pi fun j =>
    if h : precedingIndex (u i) j ∈ range u then
      (ContinuousLinearMap.proj (⟨h.choose.val,preceding_selected_lt u i j h.choose_spec⟩ : Fin i.val)).comp
        (ContinuousLinearMap.snd F _ _)
    else
      (ContinuousLinearMap.proj (⟨precedingIndex (u i) j,h⟩ : Unselected u)).comp
        (ContinuousLinearMap.fst F _ _)

/-- On the original ordinary tuple the merge is exactly restriction to
the full chronological prefix, including all unselected earlier names. -/
theorem mergeEarlier_actual (u : Fin b ↪o Fin m) (i : Fin b) (x : Fin m → E) :
    mergeEarlier (F := F) u i (fun j => x j.val,fun j => x (u (precedingIndex i j))) =
      fun j => x (precedingIndex (u i) j) := by
  funext j
  by_cases h : precedingIndex (u i) j ∈ range u
  · simp only [mergeEarlier,ContinuousLinearMap.pi_apply,dif_pos h,ContinuousLinearMap.comp_apply]
    change x (u h.choose) = x (precedingIndex (u i) j)
    rw [h.choose_spec]
  · simp only [mergeEarlier,ContinuousLinearMap.pi_apply,dif_neg h,ContinuousLinearMap.comp_apply] <;> rfl

/-- No future selected value is exposed even when every omitted
ordinary coordinate remains available to the ancillary reader. -/
def splitReadings (u : Fin b ↪o Fin m) :
    (Fin m → E) →L[F] ((Unselected u → E) × (Fin b → E)) :=
  (ContinuousLinearMap.pi fun j : Unselected u => ContinuousLinearMap.proj j.val).prod
    (ContinuousLinearMap.pi fun j : Fin b => ContinuousLinearMap.proj (u j))

def putSelected (u : Fin b ↪o Fin m) (v : Fin b → E) : Fin m → E :=
  Function.extend u v (fun _ => 0)

theorem split_putSelected (u : Fin b ↪o Fin m) (v : Fin b → E) :
    splitReadings (F := F) u (putSelected u v) = (0,v) := by
  apply Prod.ext
  · funext j
    change Function.extend u v (fun _ => 0) j.val = 0
    exact Function.extend_apply' v _ _ j.property
  · funext i
    change Function.extend u v (fun _ => (0:E)) (u i)=v i
    exact u.injective.extend_apply v _ i

/-- The linear reordering preserves all possible independent directions
of the next selected tuple while holding all ancillary firsts fixed. -/
theorem split_surjective (u : Fin b ↪o Fin m) : Function.Surjective (splitReadings (F := F) (E := E) u) := by
  rintro ⟨z,v⟩
  let y : Fin m → E := fun j => if h : j ∈ range u then v h.choose else z ⟨j,h⟩
  refine ⟨y,Prod.ext ?_ ?_⟩
  · funext j
    change (if h : j.val ∈ range u then v h.choose else z ⟨j.val,h⟩) = z j
    simp only [dif_neg j.property]
  · funext j
    have h : u j ∈ range u := ⟨j,rfl⟩
    change (if h : u j ∈ range u then v h.choose else z ⟨u j,h⟩) = v j
    rw [dif_pos h,u.injective h.choose_spec]

end OrderedReadings

section Funded

variable {h a n d r m b S k : ℕ}

/-- Assemble the marked ambient pencil from the true special and
reserve block, the unselected firsts, and the earlier selected firsts.
The new selected first never appears among the function arguments. -/
def selectedPencil {X : Type*} (B : X → ComplexRectBlock h (slots a))
    (T : X → ComplexRectBlock a n) (u : Fin b ↪o Fin m) (i : Fin b)
    (chart : PrefixKernelChart (h+(u i).val) (slots a) k)
    (z : (X × (Unselected u → Fin n → ℂ)) × (Fin i.val → Fin n → ℂ)) : Fin k → ComplexRectBlock n n :=
  ambientPencil B T chart (z.1.1,mergeEarlier (F := ℂ) u i (z.1.2,z.2))

theorem selectedPencil_actual {X : Type*} (B : X → ComplexRectBlock h (slots a))
    (T : X → ComplexRectBlock a n) (u : Fin b ↪o Fin m) (i : Fin b)
    (ch : PrefixKernelChart (h+(u i).val) (slots a) k) (z : X) (x : Fin m → Fin n → ℂ) :
    selectedPencil B T u i ch ((z,fun j => x j.val),fun j => x (u (precedingIndex i j))) =
      fun j => extension (Matrix.of (T z)) (Matrix.of (pencil ch (atIndex (B z) (Matrix.of (T z)) x (u i)) j)) := by
  unfold selectedPencil
  rw [mergeEarlier_actual] <;> rfl

theorem contDiff_selectedPencil {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X → ComplexRectBlock h (slots a)) (T : X → ComplexRectBlock a n)
    (hB : ContDiff ℂ ∞ B) (hT : ContDiff ℂ ∞ T) (u : Fin b ↪o Fin m) (i : Fin b)
    (ch : PrefixKernelChart (h+(u i).val) (slots a) k) :
    ContDiff ℂ ∞ (selectedPencil B T u i ch) :=
  (contDiff_ambientPencil B T hB hT ch).comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((mergeEarlier (F := ℂ) (E := Fin n → ℂ) u i).contDiff.comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))

/-- The finite chart menu depends on the selected chronological index
and the actual row count at that index. On each of the selected true
stalls the same chart has a high-rank ambient pencil and common zero. -/
theorem select_funded (k b : ℕ) (B : ComplexRectBlock h (slots a))
    (e : (Fin a ⊕ Fin d) ≃ Fin n) (A : Matrix (Fin a) (Fin d) ℂ)
    (reserve : Fin r → Fin n → ℝ) (hr : Reserve S reserve) (x : Fin m → Fin n → ℂ)
    (hc : let T := materialGraphPlane e A
      let B₀ := appendOrdinary B T (fun j => realCoefficientSlice n (reserve j))
      b ≤ largePrefixStalls k (Matrix.of B₀).mulVecLin.ker (List.ofFn fun j => reading T (x j))) :
    let T := materialGraphPlane e A
    let B₀ := appendOrdinary B T (fun j => realCoefficientSlice n (reserve j))
    ∃ u : Fin b ↪o Fin m, ∃ ch : (i : Fin b) → PrefixKernelChart ((h+r)+(u i).val) (slots a) k,
      ∀ i, let P := atIndex B₀ T x (u i)
        (minor (ch i) P).det ≠ 0 ∧ (Matrix.of P).rank = (ch i).val.1.val ∧
        (∀ s : Fin k → ℂ, s ≠ 0 → S+3 ≤ (∑ j, s j • extension T (Matrix.of (pencil (ch i) P j))).rank) ∧
        (∀ j, value (extension T (Matrix.of (pencil (ch i) P j))) (x (u i)) = 0) ∧
        (∀ y : Fin n → ℂ, (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec y))).rank =
          (Matrix.of P).rank → ∀ j, value (extension T (Matrix.of (pencil (ch i) P j))) y = 0) := by
  let T := materialGraphPlane e A
  let B₀ := appendOrdinary B T (fun j => realCoefficientSlice n (reserve j))
  obtain ⟨u,hu⟩ := select_actual k b B₀ T x hc
  have ch (i : Fin b) := choose_before_append B e A reserve hr (earlier x (u i)) (hu i).1
  classical
  refine ⟨u,fun i => (ch i).choose,?_⟩
  intro i
  obtain ⟨hp,hP,_,hR,hv⟩ := (ch i).choose_spec
  exact ⟨hp,hP,hR,hv _ (hu i).2,hv⟩

/-- An excluded increasing configuration bounds the recursive count
for this very material list. The threshold b is arbitrary. -/
theorem count_lt_of_excluded (k b : ℕ) (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (x : Fin m → Fin n → ℂ)
    (he : ¬ ∃ u : Fin b ↪o Fin m, ∀ i, actualStall k B T x (u i)) :
    largePrefixStalls k (Matrix.of B).mulVecLin.ker (List.ofFn fun j => reading T (x j)) < b :=
  lt_of_not_ge fun hc => he (select_actual k b B T x hc)

/-- The rank bill now ends on the kernel of the actual full matrix of
ordinary, special and reserve scores. The leading allowance is n−1
on one direction and zero on two directions. -/
theorem direction_bound {v Δ omitted extra Cdegree Comitted : ℕ} (S : ℕ)
    (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) (hF : Injective F)
    (star : Fin v → Finset (Fin v)) (hdegree : ∀ i, (star i).card ≤ Δ+1)
    (hformal : ∀ c ∈ (Matrix.of B).transpose.mulVecLin.ker,
      (F c).IsSymm ∧ (F c).rank ≤ 16 ∧ ∀ i j, j ∉ star i → F c i j = 0)
    (x : Fin m → Fin n → ℂ) (hinv : slots a ≤ h+m+omitted+extra)
    (hΔ : Δ+1 ≤ Cdegree*S) (hdrop : omitted ≤ Comitted*S)
    (he : ¬ ∃ u : Fin (32*S) ↪o Fin m, ∀ i, actualStall (S/4) B T x (u i)) :
    Module.finrank ℂ (Matrix.of (appendOrdinary B T x)).mulVecLin.ker ≤ extra+(Comitted+16*Cdegree+32)*S := by
  rw [← appended_eq_kernel]
  exact realSlice_oneTwoDirectionAbsoluteBound (Matrix.of B) F hF star hdegree hformal _
    (by simpa only [List.length_ofFn] using hinv) hΔ hdrop (count_lt_of_excluded _ _ B T x he).le

end Funded

section Affine

open Manifold CriticalEmbedding.Incidence

variable {E H M J : Type*} {p n m b : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype J]

/-- The same global affine scalar parameters independently vary the
selected ordinary positions, keep their values fixed, and keep the
entire value/first jet of every other name fixed. The statement records
the full tuple of derivatives before it is read by any complex chart. -/
theorem affine_selected_lifts (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J) (f₀ : J → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E)
    (c : M) (z : (Fin p → ℝ) × E) (hz : z.2 ∈ (extChartAt I c).target)
    (names : Fin m ↪ J) (u : Fin b ↪o Fin m) (v : Fin b → Fin n → ℝ) :
    let raw := affineMaterialReadings A coords f₀ basis c
    ∃ t : Fin p → ℝ,
      (∀ i, fderiv ℝ raw z (t,0) (names (u i)) = (0,v i)) ∧
      (∀ j, j ∉ range (fun i => names (u i)) → fderiv ℝ raw z (t,0) j = 0) ∧
      splitReadings (F := ℝ) u (fun j => (fderiv ℝ raw z (t,0) (names j)).2) = (0,v) := by
  let raw := affineMaterialReadings A coords f₀ basis c
  let sel := u.toEmbedding.trans names
  let data : Fin b → ℝ × (Fin n → ℝ) := fun i => (0,v i)
  let delta := Function.extend sel data (fun _ => 0)
  have hat (i : Fin b) : delta (names (u i)) = (0,v i) := sel.injective.extend_apply data _ i
  have hout (j : J) (hj : j ∉ range (fun i => names (u i))) : delta j = 0 :=
    Function.extend_apply' data _ j hj
  have hz' : z ∈ (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target := ⟨mem_univ _,hz⟩
  have reg := affineMaterialReadings_regular A coords f₀ hf basis c
  have hd : DifferentiableAt ℝ raw z :=
    (reg.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds hz')).differentiableAt (by simp)
  obtain ⟨t,ht⟩ := reg.2 z hz' delta
  have hs := (hd.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have ha : fderiv ℝ raw z (t,0) = delta := (DFunLike.congr_fun hs t).symm.trans ht
  refine ⟨t,fun i => by rw [ha,hat],fun j hj => by rw [ha,hout j hj],?_⟩
  rw [ha]
  apply Prod.ext
  · funext j
    have hj : names j.val ∉ range (fun i => names (u i)) := by
      rintro ⟨i,hi⟩
      exact j.property ⟨i,names.injective hi⟩
    change (delta (names j.val)).2 = 0
    rw [hout _ hj]
    rfl
  · funext j
    exact congrArg Prod.snd (hat j)

end Affine

end CriticalEmbedding.Coefficients.PhysicalPrefix
