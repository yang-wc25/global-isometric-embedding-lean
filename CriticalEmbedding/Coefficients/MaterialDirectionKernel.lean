import CriticalEmbedding.Coefficients.PhysicalPrefixStalls
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Directional stresses of the true held row matrices

A symmetric ambient stress killing a direction subspace descends uniquely
to its material quotient. Restricting the actual held matrix rows by
that quotient, including every ordinary square, identifies the original
directional kernel with the kernel counted by the ordered prefix argument.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.MaterialDirection

open Matrix Set Function ComplexPrefix PhysicalPrefix
open scoped Classical BigOperators

variable {n a d h m k : ℕ}

abbrev Ambient (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Entrywise pairing of an actual held row with a complex stress.
Both appearances of every off-diagonal entry are retained. -/
def pairing (A : Ambient n) : Ambient n →ₗ[ℂ] ℂ where
  toFun D := ∑ i, ∑ j, A i j * D i j
  map_add' D D' := by simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c D := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

def ordinaryRow (x : Fin n → ℂ) : Ambient n := Matrix.of fun i j => x i*x j

theorem pair_ordinary (x : Fin n → ℂ) (D : Ambient n) : pairing (ordinaryRow x) D = value D x := by
  change (∑ i, ∑ j, x i*x j*D i j) = ∑ i, ∑ j, D i j*x i*x j
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The entire actual held equations together with annihilation of the
specified direction subspace in the ambient material coordinates. -/
def directional (U : Submodule ℂ (Fin n → ℂ)) (C : Fin h → Ambient n)
    (x : Fin m → Fin n → ℂ) : Submodule ℂ (Ambient n) where
  carrier := {D | D.IsSymm ∧ U ≤ D.mulVecLin.ker ∧ (∀ i, pairing (C i) D = 0) ∧
    ∀ j, pairing (ordinaryRow (x j)) D = 0}
  zero_mem' := ⟨Matrix.isSymm_zero,fun w _ => Matrix.zero_mulVec w,fun _ => map_zero _,fun _ => map_zero _⟩
  add_mem' := by
    rintro D D' ⟨hs,hU,hC,hx⟩ ⟨hs',hU',hC',hx'⟩
    refine ⟨hs.add hs',?_,fun i => by rw [map_add,hC i,hC' i,zero_add],
      fun j => by rw [map_add,hx j,hx' j,zero_add]⟩
    intro w hw
    change (D+D').mulVec w = 0
    rw [Matrix.add_mulVec,show D.mulVec w = 0 from hU hw,show D'.mulVec w = 0 from hU' hw,zero_add]
  smul_mem' := by
    rintro c D ⟨hs,hU,hC,hx⟩
    refine ⟨hs.smul c,?_,fun i => by rw [map_smul,hC i,smul_zero],
      fun j => by rw [map_smul,hx j,smul_zero]⟩
    intro w hw
    change (c • D).mulVec w = 0
    rw [Matrix.smul_mulVec,show D.mulVec w = 0 from hU hw,smul_zero]

theorem directional_iff (U : Submodule ℂ (Fin n → ℂ)) (C : Fin h → Ambient n)
    (x : Fin m → Fin n → ℂ) (D : Ambient n) :
    D ∈ directional U C x ↔ D.IsSymm ∧ U ≤ D.mulVecLin.ker ∧ (∀ i, pairing (C i) D = 0) ∧
      ∀ j, value D (x j) = 0 := by
  change (_ ∧ _ ∧ _ ∧ ∀ j, pairing (ordinaryRow (x j)) D = 0) ↔ _
  simp only [pair_ordinary]

/-- Every symmetric material matrix has one unique unordered-slot
coefficient vector in precisely the score coordinates of the pencil. -/
theorem coordinates_of_symmetric (Q : Ambient a) (hQ : Q.IsSymm) :
    ∃! v : Fin (slots a) → ℂ, stressEntries a v = Q := by
  let v := fun j => complexSymmetricEntries Q hQ ((stressCoordinateIndex a).symm j)
  have hv : stressEntries a v = Q := by
    ext i j
    change complexSymmetricEntries Q hQ ((stressCoordinateIndex a).symm
      (stressCoordinateIndex a (Sym2.mk i j))) = Q i j
    rw [Equiv.symm_apply_apply] <;> rfl
  exact ⟨v,hv,fun w hw => stressEntries_injective (hw.trans hv.symm)⟩

def liftStress (T : Matrix (Fin a) (Fin n) ℂ) : (Fin (slots a) → ℂ) →ₗ[ℂ] Ambient n :=
  (extendLinear T).comp (stressEntries a)

theorem liftStress_injective (T : Matrix (Fin a) (Fin n) ℂ) (R : Matrix (Fin n) (Fin a) ℂ)
    (hR : T*R=1) : Injective (liftStress T) := by
  intro v w he
  apply stressEntries_injective
  change extension T (stressEntries a v) = extension T (stressEntries a w) at he
  simpa only [recover_extension T R hR] using congrArg (extension R) he

theorem liftStress_kills (T : Matrix (Fin a) (Fin n) ℂ) (v : Fin (slots a) → ℂ) :
    T.mulVecLin.ker ≤ (liftStress T v).mulVecLin.ker := by
  intro w hw
  change (T.transpose * stressEntries a v * T).mulVec w = 0
  rw [← Matrix.mulVec_mulVec,show T.mulVec w = 0 from hw,Matrix.mulVec_zero]

/-- Recovery uses the same right inverse for every form and both
arguments. Symmetry transports annihilation from columns to rows. -/
theorem reconstruct (T : Matrix (Fin a) (Fin n) ℂ) (R : Matrix (Fin n) (Fin a) ℂ) (hR : T*R=1)
    (D : Ambient n) (hs : D.IsSymm) (hker : T.mulVecLin.ker ≤ D.mulVecLin.ker) :
    extension T (extension R D) = D := by
  have hvec (w : Fin n → ℂ) : D.mulVec ((R*T).mulVec w) = D.mulVec w := by
    have hw : w-(R*T).mulVec w ∈ T.mulVecLin.ker := by
      change T.mulVec (w - (R*T).mulVec w) = 0
      rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,← Matrix.mul_assoc,hR,Matrix.one_mul,sub_self]
    have hd : D.mulVec (w - (R*T).mulVec w) = 0 := hker hw
    rw [Matrix.mulVec_sub,sub_eq_zero] at hd
    exact hd.symm
  have hright : D*(R*T)=D := Matrix.ext_of_mulVec_single (fun j => by rw [← Matrix.mulVec_mulVec,hvec])
  have hleft : (R*T).transpose * D = D := by
    simpa only [Matrix.transpose_mul,hs.eq] using congrArg Matrix.transpose hright
  calc
    _ = (R*T).transpose*D*(R*T) := by simp only [extension,Matrix.transpose_mul,Matrix.mul_assoc]
    _ = D := by rw [hleft,hright]

theorem range_liftStress (T : Matrix (Fin a) (Fin n) ℂ) (R : Matrix (Fin n) (Fin a) ℂ) (hR : T*R=1)
    (D : Ambient n) : D ∈ LinearMap.range (liftStress T) ↔ D.IsSymm ∧ T.mulVecLin.ker ≤ D.mulVecLin.ker := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨extension_symm T _ (stressEntries_symm w),liftStress_kills T w⟩
  · rintro ⟨hs,hk⟩
    obtain ⟨w,hw,_⟩ := coordinates_of_symmetric (extension R D) (extension_symm R D hs)
    refine ⟨w,?_⟩
    change extension T (stressEntries a w) = D
    rw [hw,reconstruct T R hR D hs hk]

/-- Each initial row is its actual held matrix, paired with the
extension of the chosen unordered coordinate on the quotient. -/
def restrictedInitial (T : Matrix (Fin a) (Fin n) ℂ) (C : Fin h → Ambient n) : ComplexRectBlock h (slots a) :=
  fun i j => pairing (C i) (liftStress T (Pi.single j 1))

theorem restrictedInitial_apply (T : Matrix (Fin a) (Fin n) ℂ) (C : Fin h → Ambient n)
    (w : Fin (slots a) → ℂ) (i : Fin h) :
    (Matrix.of (restrictedInitial T C)).mulVec w i = pairing (C i) (liftStress T w) := by
  let L := (pairing (C i)).comp (liftStress T)
  have hw : (∑ j, w j • Pi.single j (1 : ℂ)) = w := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change (∑ j, L (Pi.single j 1) * w j) = L w
  calc
    _ = ∑ j, L (w j • Pi.single j (1 : ℂ)) := by simp [mul_comm]
    _ = L w := by rw [← map_sum,hw]

theorem member_iff (T : Matrix (Fin a) (Fin n) ℂ) (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ)
    (w : Fin (slots a) → ℂ) :
    w ∈ (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker ↔
      liftStress T w ∈ directional T.mulVecLin.ker C x := by
  rw [append_mem,directional_iff]
  constructor
  · rintro ⟨hb,hx⟩
    change (Matrix.of (restrictedInitial T C)).mulVec w = 0 at hb
    exact ⟨extension_symm T _ (stressEntries_symm w),liftStress_kills T w,
      fun i => (restrictedInitial_apply T C w i).symm.trans (congrFun hb i),
      fun j => (reading_value T (x j) w).symm.trans (hx j)⟩
  · rintro ⟨_,_,hc,hx⟩
    refine ⟨?_,fun j => (reading_value T (x j) w).trans (hx j)⟩
    change (Matrix.of (restrictedInitial T C)).mulVec w = 0
    exact funext fun i => (restrictedInitial_apply T C w i).trans (hc i)

/-- Linear equivalence between the kernel counted by the real-slice
prefix exclusion and the actual ambient directional stress space. -/
def kernelEquiv (T : Matrix (Fin a) (Fin n) ℂ) (R : Matrix (Fin n) (Fin a) ℂ) (hR : T*R=1)
    (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ) :
    (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker ≃ₗ[ℂ] directional T.mulVecLin.ker C x := by
  let K := (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker
  let L := ((liftStress T).comp K.subtype).codRestrict (directional T.mulVecLin.ker C x)
    (fun w => (member_iff T C x w.val).mp w.property)
  apply LinearEquiv.ofBijective L
  constructor
  · intro v w he
    exact Subtype.ext (liftStress_injective T R hR (congrArg Subtype.val he))
  · intro D
    obtain ⟨hs,hk,_,_⟩ := (directional_iff T.mulVecLin.ker C x D.val).mp D.property
    obtain ⟨w,hw⟩ := (range_liftStress T R hR D.val).mpr ⟨hs,hk⟩
    have hm : w ∈ K := (member_iff T C x w).mpr (hw.symm ▸ D.property)
    exact ⟨⟨w,hm⟩,Subtype.ext hw⟩

theorem finrank_directional (e : (Fin a ⊕ Fin d) ≃ Fin n) (A : Matrix (Fin a) (Fin d) ℂ)
    (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ) :
    let T := materialGraphPlane e A
    Module.finrank ℂ (directional T.mulVecLin.ker C x) =
      Module.finrank ℂ (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker := by
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse e A
  exact (kernelEquiv (materialGraphPlane e A) R hR C x).finrank_eq.symm

/-- Every direction subspace of the specified codimension has a graph
quotient in the finite coordinate menu. The graph is constructed from
the actual quotient map and an invertible minor. -/
theorem exists_graph_kernel (U : Submodule ℂ (Fin n → ℂ)) (ha : Module.finrank ℂ U + a = n) :
    ∃ (j : Fin a ↪ Fin n) (A : Matrix (Fin a) (Fin (n-a)) ℂ),
      (materialGraphPlane (completeFirstPivot j).choose A).mulVecLin.ker = U := by
  have hq : Module.finrank ℂ ((Fin n → ℂ) ⧸ U) = a := by
    have h := U.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at h
    omega
  let g := (Module.finBasisOfFinrankEq ℂ ((Fin n → ℂ) ⧸ U) hq).equivFun
  let L := g.toLinearMap.comp U.mkQ
  let P := LinearMap.toMatrix' L
  have hPv (w : Fin n → ℂ) : P.mulVec w = g (U.mkQ w) := LinearMap.toMatrix'_mulVec L w
  have hfull : P.rank = a := by
    have hon : Surjective P.mulVec := fun y => by
      obtain ⟨x,hx⟩ := (g.surjective.comp U.mkQ_surjective) y
      exact ⟨x,(hPv x).trans hx⟩
    simpa only [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hon
  have hpk : P.mulVecLin.ker = U := by
    ext w
    change P.mulVec w = 0 ↔ _
    rw [hPv,g.map_eq_zero_iff]
    exact show w ∈ U.mkQ.ker ↔ w ∈ U from by rw [Submodule.ker_mkQ]
  obtain ⟨j,A,hdet,he⟩ := exists_materialGraphPlane P hfull
  let T := materialGraphPlane (completeFirstPivot j).choose A
  let B := P.submatrix id j
  have hB : Injective B.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet))
  refine ⟨j,A,?_⟩
  rw [← hpk]
  ext w
  change T.mulVec w = 0 ↔ P.mulVec w = 0
  have ht : P.mulVec w = B.mulVec (T.mulVec w) := by
    rw [Matrix.mulVec_mulVec]
    exact congrArg (fun D => Matrix.mulVec D w) he
  rw [ht]
  exact ⟨fun h => by rw [h,Matrix.mulVec_zero],fun h => hB (h.trans (Matrix.mulVec_zero B).symm)⟩

/-- One or two independent specified directions, encoded with their
actual vectors, determine a quotient of the advertised dimension. -/
theorem graph_kernel_for_span (u : Fin d → Fin n → ℂ) (hu : LinearIndependent ℂ u) :
    ∃ (j : Fin (n-d) ↪ Fin n) (A : Matrix (Fin (n-d)) (Fin (n-(n-d))) ℂ),
      (materialGraphPlane (completeFirstPivot j).choose A).mulVecLin.ker =
        Submodule.span ℂ (range u) := by
  have hle : d ≤ n := by
    simpa only [Fintype.card_fin,Module.finrank_fin_fun] using hu.fintype_card_le_finrank
  apply exists_graph_kernel
  have hdim : Module.finrank ℂ (Submodule.span ℂ (range u)) = d := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hu
  omega

/-- Testing annihilation on the listed directions is exactly testing
the whole span. This includes both simultaneous directional equations. -/
theorem directional_span_iff (u : Fin d → Fin n → ℂ) (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ)
    (D : Ambient n) : D ∈ directional (Submodule.span ℂ (range u)) C x ↔
      D.IsSymm ∧ (∀ j, D.mulVec (u j) = 0) ∧ (∀ i, pairing (C i) D = 0) ∧ ∀ j, value D (x j) = 0 := by
  rw [directional_iff,Submodule.span_le]
  constructor
  · rintro ⟨hs,hu,hC,hx⟩
    exact ⟨hs,fun j => hu ⟨j,rfl⟩,hC,hx⟩
  · rintro ⟨hs,hu,hC,hx⟩
    exact ⟨hs,fun _ ⟨j,hj⟩ => hj ▸ hu j,hC,hx⟩

/-- A nonzero physical direction is a one-dimensional radical
requirement. No complex graph choice is supplied to the theorem. -/
theorem graph_kernel_for_one (u : Fin n → ℂ) (hu : u ≠ 0) :
    ∃ (j : Fin (n-1) ↪ Fin n) (A : Matrix (Fin (n-1)) (Fin (n-(n-1))) ℂ),
      (materialGraphPlane (completeFirstPivot j).choose A).mulVecLin.ker = Submodule.span ℂ ({u} : Set (Fin n → ℂ)) := by
  have hd : Module.finrank ℂ (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) = 1 := finrank_span_singleton hu
  have hle := Submodule.finrank_le (Submodule.span ℂ ({u} : Set (Fin n → ℂ)))
  rw [hd,Module.finrank_fin_fun] at hle
  apply exists_graph_kernel
  omega

/-- Quotient rank plus the one-direction leading term gives the correct
number of symmetric coordinates. The two-direction quotient square
count is exactly the funded count q. -/
theorem slots_one_two (hn : 2 ≤ n) :
    slots (n-1) = (n-1).choose 2 + (n-1) ∧ slots (n-2) = (n-1).choose 2 := by
  have h₂ : n-2+1 = n-1 := by omega
  constructor
  · change (n-1+1).choose 2 = _
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    exact Nat.add_comm _ _
  · change (n-2+1).choose 2 = _
    rw [h₂]

/-- Once the funded geometry supplies the bound for all actual graph
charts, it holds on the directional ambient space for every subspace of
the required codimension. -/
theorem transfer_graph_bound (U : Submodule ℂ (Fin n → ℂ)) (ha : Module.finrank ℂ U+a=n)
    (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ) (B : ℕ)
    (hg : ∀ (j : Fin a ↪ Fin n) (A : Matrix (Fin a) (Fin (n-a)) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose A
      Module.finrank ℂ (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker ≤ B) :
    Module.finrank ℂ (directional U C x) ≤ B := by
  obtain ⟨j,A,hA⟩ := exists_graph_kernel U ha
  rw [← hA,finrank_directional]
  exact hg j A

theorem one_direction_bound (u : Fin n → ℂ) (hu : u ≠ 0)
    (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ) (E : ℕ)
    (hg : ∀ (j : Fin (n-1) ↪ Fin n) (A : Matrix (Fin (n-1)) (Fin (n-(n-1))) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose A
      Module.finrank ℂ (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker ≤ (n-1)+E) :
    Module.finrank ℂ (directional (Submodule.span ℂ ({u} : Set (Fin n → ℂ))) C x) ≤ (n-1)+E := by
  obtain ⟨j,A,hA⟩ := graph_kernel_for_one u hu
  rw [← hA,finrank_directional]
  exact hg j A

theorem two_direction_bound (u : Fin 2 → Fin n → ℂ) (hu : LinearIndependent ℂ u)
    (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ) (E : ℕ)
    (hg : ∀ (j : Fin (n-2) ↪ Fin n) (A : Matrix (Fin (n-2)) (Fin (n-(n-2))) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose A
      Module.finrank ℂ (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker ≤ E) :
    Module.finrank ℂ (directional (Submodule.span ℂ (range u)) C x) ≤ E := by
  obtain ⟨j,A,hA⟩ := graph_kernel_for_span u hu
  rw [← hA,finrank_directional]
  exact hg j A

section FullHeld

/-- The annihilator of all finished held rows, intersected with the
direction equations. Both the master Hessians and the ordinary rows
are allowed as input matrices. -/
abbrev held (U : Submodule ℂ (Fin n → ℂ)) (A : Fin k → Ambient n) :=
  directional U A (fun i : Fin 0 => i.elim0 : Fin 0 → Fin n → ℂ)

theorem held_iff (U : Submodule ℂ (Fin n → ℂ)) (A : Fin k → Ambient n) (D : Ambient n) :
    D ∈ held U A ↔ D.IsSymm ∧ U ≤ D.mulVecLin.ker ∧ ∀ i, pairing (A i) D = 0 := by
  rw [held,directional_iff]
  simp

theorem pairing_smul_left (c : ℂ) (A D : Ambient n) : pairing (c • A) D = c * pairing A D := by
  change (∑ i, ∑ j, (c * A i j) * D i j) = c * ∑ i, ∑ j, A i j * D i j
  simp only [Finset.mul_sum,mul_assoc]

/-- Every retained row is read from a concrete final position. Its
nonzero individual rescaling preserves its homogeneous equation. All
remaining slots, including the finitely changed names, stay in W. -/
theorem held_le_retained (U : Submodule ℂ (Fin n → ℂ)) (A : Fin k → Ambient n)
    (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ) (special : Fin h → Fin k) (ordinary : Fin m → Fin k)
    (cs : Fin h → ℂ) (co : Fin m → ℂ) (hs : ∀ i, cs i ≠ 0) (ho : ∀ i, co i ≠ 0)
    (hA : ∀ i, A (special i) = cs i • C i) (hx : ∀ i, A (ordinary i) = co i • ordinaryRow (x i)) :
    held U A ≤ directional U C x := by
  intro D hD
  obtain ⟨hsym,hU,hD⟩ := (held_iff U A D).mp hD
  refine (directional_iff U C x D).mpr ⟨hsym,hU,?_,?_⟩
  · intro i
    have he := hD (special i)
    rw [hA,pairing_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (hs i)
  · intro i
    have he := hD (ordinary i)
    rw [hx,pairing_smul_left,pair_ordinary] at he
    exact (mul_eq_zero.mp he).resolve_left (ho i)

/-- All material quotients use a retained inventory of the same
cardinality. The true ambient directional stress dimension follows
from the rank-sixteen initial relation test and exclusion of 32S
distinct chronological stalls on these very quotients. -/
theorem funded_direction_bound {v Δ S omitted extra Cdegree Comitted : ℕ}
    (U : Submodule ℂ (Fin n → ℂ)) (ha : Module.finrank ℂ U+a=n)
    (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ)
    (F : (Fin h → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) (hF : Injective F)
    (star : Fin v → Finset (Fin v)) (hdegree : ∀ i, (star i).card ≤ Δ+1)
    (hinv : slots a ≤ h+m+omitted+extra) (hΔ : Δ+1 ≤ Cdegree*S) (hdrop : omitted ≤ Comitted*S)
    (hformal : ∀ (j : Fin a ↪ Fin n) (A : Matrix (Fin a) (Fin (n-a)) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose A
      ∀ c ∈ (Matrix.of (restrictedInitial T C)).transpose.mulVecLin.ker,
        (F c).IsSymm ∧ (F c).rank ≤ 16 ∧ ∀ i j, j ∉ star i → F c i j = 0)
    (he : ∀ (j : Fin a ↪ Fin n) (A : Matrix (Fin a) (Fin (n-a)) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose A
      ¬ ∃ marks : Fin (32*S) ↪o Fin m, ∀ i, actualStall (S/4) (restrictedInitial T C) T x (marks i)) :
    Module.finrank ℂ (directional U C x) ≤ extra+(Comitted+16*Cdegree+32)*S := by
  apply transfer_graph_bound U ha
  intro j A
  let T := materialGraphPlane (completeFirstPivot j).choose A
  exact direction_bound S (restrictedInitial T C) T F hF star hdegree (hformal j A) x hinv hΔ hdrop (he j A)

theorem held_graph_bound {L : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (ha : Module.finrank ℂ U+a=n)
    (A : Fin k → Ambient n) (C : Fin h → Ambient n) (x : Fin m → Fin n → ℂ)
    (special : Fin h → Fin k) (ordinary : Fin m → Fin k) (cs : Fin h → ℂ) (co : Fin m → ℂ)
    (hs : ∀ i, cs i ≠ 0) (ho : ∀ i, co i ≠ 0) (hC : ∀ i, A (special i) = cs i • C i)
    (hx : ∀ i, A (ordinary i) = co i • ordinaryRow (x i))
    (hg : ∀ (j : Fin a ↪ Fin n) (P : Matrix (Fin a) (Fin (n-a)) ℂ),
      let T := materialGraphPlane (completeFirstPivot j).choose P
      Module.finrank ℂ (Matrix.of (appendOrdinary (restrictedInitial T C) T x)).mulVecLin.ker ≤ L) :
    Module.finrank ℂ (held U A) ≤ L :=
  (Submodule.finrank_mono (held_le_retained U A C x special ordinary cs co hs ho hC hx)).trans
    (transfer_graph_bound U ha C x L hg)

/-- The reserved isolates are literal original square matrices in the
ambient list. The indexing agrees with the one used by the funded
prefix at every subsequent ordinary position. -/
def withReserve {r : ℕ} (C : Fin h → Ambient n) (raw : Fin r → Fin n → ℝ) : Fin (h+r) → Ambient n :=
  fun i => Sum.elim C (fun j => ordinaryRow (realCoefficientSlice n (raw j))) (finSumFinEquiv.symm i)

theorem restricted_square (T : Matrix (Fin a) (Fin n) ℂ) (x : Fin n → ℂ) (l : Fin (slots a)) :
    pairing (ordinaryRow x) (liftStress T (Pi.single l 1)) = squareRow (T.mulVec x) l := by
  rw [pair_ordinary]
  change value (extension T (stressEntries a (Pi.single l 1))) x =
    value (stressEntries a (Pi.single l 1)) (T.mulVec x)
  exact value_extension T _ x

theorem restrictedInitial_withReserve {r : ℕ} (T : Matrix (Fin a) (Fin n) ℂ)
    (C : Fin h → Ambient n) (raw : Fin r → Fin n → ℝ) :
    restrictedInitial T (withReserve C raw) =
      appendOrdinary (restrictedInitial T C) T (fun j => realCoefficientSlice n (raw j)) := by
  funext i l
  obtain ⟨w,rfl⟩ := finSumFinEquiv.surjective i
  cases w with
  | inl j => simp only [restrictedInitial,withReserve,Equiv.symm_apply_apply,Sum.elim_inl,appendOrdinary_initial]
  | inr j =>
    simp only [restrictedInitial,withReserve,Equiv.symm_apply_apply,Sum.elim_inr,appendOrdinary_earlier]
    exact restricted_square T (realCoefficientSlice n (raw j)) l

/-- On these actual special, reserve and ordinary matrices the ambient
directional dimension equals precisely the rank-counting kernel of the
funded prefix. No placeholder row is allowed in the isolate positions. -/
theorem finrank_funded {r : ℕ} (e : (Fin a ⊕ Fin d) ≃ Fin n) (A : Matrix (Fin a) (Fin d) ℂ)
    (C : Fin h → Ambient n) (raw : Fin r → Fin n → ℝ) (prior : Fin m → Fin n → ℂ) :
    let T := materialGraphPlane e A
    Module.finrank ℂ (directional T.mulVecLin.ker (withReserve C raw) prior) =
      Module.finrank ℂ (Matrix.of (fundedPrefix (restrictedInitial T C) T raw prior)).mulVecLin.ker := by
  dsimp only
  rw [finrank_directional,restrictedInitial_withReserve] <;> rfl

end FullHeld

end CriticalEmbedding.Coefficients.MaterialDirection
