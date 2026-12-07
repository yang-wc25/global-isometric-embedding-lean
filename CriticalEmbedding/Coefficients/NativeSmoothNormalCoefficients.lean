import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds

/-!
# Smooth recovery of the original normal coefficients

The coefficient vector is recovered from the full transpose equation.
The chosen Euclidean coordinates only define a positive pairing on the
fixed dual space. They do not change the original rows or the solution.
Surjectivity of the original complete reading makes its transpose
injective, so the probe retraction recovers precisely the unique physical
coefficient vector. Smoothness and finite-order bounds follow for this
same recovery, without assuming a smooth family of solutions.
-/

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction

open Set Function Filter Module
open scoped Classical BigOperators ContDiff Topology

section Linear

variable {V V' G Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Pull a functional back from the fixed reading space. -/
def pull (B : V →L[ℝ] G) : (G →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ V G ℝ).flip B

def gram (J : G →L[ℝ] G →L[ℝ] ℝ) (B : V →L[ℝ] G) : V →L[ℝ] V →L[ℝ] ℝ :=
  (pull B).comp (J.comp B)

theorem gram_invertible (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (inj : Injective B) : (gram J B).IsInvertible := by
  let A := gram J B
  have hi : Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    by_contra h
    have n : B u≠0 := fun eq => h (inj (eq.trans (map_zero B).symm))
    have hz : A u=0 := hu
    exact (pos (B u) n).ne' (DFunLike.congr_fun hz u)
  have dims : Module.finrank ℝ V=Module.finrank ℝ (V →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans
      (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq
  let e := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp hi⟩).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- The unique least-squares stress for the target probe values. -/
def retract (J : G →L[ℝ] G →L[ℝ] ℝ) (B : V →L[ℝ] G) : G →L[ℝ] V :=
  (gram J B).inverse.comp ((pull B).comp J)

theorem retract_spec (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (inj : Injective B) (v : G) (w : V) :
    J (B (retract J B v)) (B w)=J v (B w) :=
  DFunLike.congr_fun ((gram_invertible J pos B inj).self_apply_inverse (pull B (J v))) w

theorem retract_left (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (inj : Injective B) (w : V) : retract J B (B w)=w :=
  (gram_invertible J pos B inj).inverse_apply_self w

theorem retract_natural (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (B' : V' →L[ℝ] G) (frame : V' ≃L[ℝ] V) (link : ∀ w, B' w=B (frame w))
    (inj : Injective B) (v : G) : frame (retract J B' v)=retract J B v := by
  have inj' : Injective B' := fun w u h => frame.injective (inj ((link w).symm.trans (h.trans (link u))))
  have same : gram J B (frame (retract J B' v))=gram J B (retract J B v) := by
    ext w
    obtain ⟨u,rfl⟩ := frame.surjective w
    change J (B (frame (retract J B' v))) (B (frame u))=J (B (retract J B v)) (B (frame u))
    rw [retract_spec J pos B inj v (frame u),← link (retract J B' v),← link u,retract_spec J pos B' inj']
  have inv := gram_invertible J pos B inj
  exact (inv.inverse_apply_self _).symm.trans ((congrArg (gram J B).inverse same).trans (inv.inverse_apply_self _))

private theorem smooth_finite_linear {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →ₗ[ℝ] Y) : ContDiff ℝ ∞ (fun x => L x) :=
  L.toContinuousLinearMap.contDiff

theorem pull_smooth : ContDiff ℝ ∞ (pull (V := V) (G := G)) := by
  let precomp : (V →L[ℝ] G) →ₗ[ℝ] ((G →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ)) :=
    { toFun := pull
      map_add' := by
        intro A B
        ext ℓ x
        exact map_add ℓ (A x) (B x)
      map_smul' := by
        intro r A
        ext ℓ x
        exact map_smul ℓ r (A x) }
  exact smooth_finite_linear (X := V →L[ℝ] G)
    (Y := (G →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ)) precomp

theorem retract_smoothAt (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : Z → V →L[ℝ] G) (z : Z) (smooth : ContDiffAt ℝ ∞ B z) (inj : Injective (B z)) :
    ContDiffAt ℝ ∞ (fun x => retract J (B x)) z := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have ht : ContDiffAt ℝ ∞ (fun x => pull (B x)) z :=
    (pull_smooth (V := V) (G := G)).contDiffAt.comp z smooth
  have hg : ContDiffAt ℝ ∞ (fun x => gram J (B x)) z := ht.clm_comp (contDiffAt_const.clm_comp smooth)
  have right : ContDiffAt ℝ ∞ (fun x => (pull (B x)).comp J) z :=
    ht.clm_comp (show ContDiffAt ℝ ∞ (fun _ : Z => J) z from contDiffAt_const)
  have inverseAt : ContDiffAt ℝ ∞
      (fun A : V →L[ℝ] (V →L[ℝ] ℝ) => A.inverse) (gram J (B z)) :=
    (gram_invertible J pos (B z) inj).contDiffAt_map_inverse (n := ∞)
  have inverse : ContDiffAt ℝ ∞ (fun x => (gram J (B x)).inverse) z :=
    ContDiffAt.fun_comp (f := fun x : Z => gram J (B x))
      (g := fun A : V →L[ℝ] (V →L[ℝ] ℝ) => A.inverse) z inverseAt hg
  exact inverse.clm_comp right

variable (ι : Type*) [Fintype ι]

/-- The Euclidean pairing of the fixed finite ordered measurements.
The function space may retain its usual operator sup norm. -/
def pairing : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)

theorem pairing_eq (v w : ι → ℝ) : pairing ι v w=∑ i, v i*w i := by
  simp [pairing,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]

theorem pairing_pos (v : ι → ℝ) (hn : v≠0) : 0<pairing ι v v := by
  obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by
    by_contra! h
    exact hn (funext h)
  rw [pairing_eq]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

end Linear

end CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction

namespace CriticalEmbedding.Coefficients.NativeNormalCoefficients

open Set Function Module
open FlagStarRows.ProbeRetraction
open scoped Classical BigOperators ContDiff Topology

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℕ}

/-- A fixed positive pairing exists also when the original stress norm
was defined as a quotient norm rather than an inner product norm. -/
def coordinatePairing (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V →L[ℝ] V →L[ℝ] ℝ :=
  gram (pairing (Fin (finrank ℝ V)))
    (finBasis ℝ V).equivFun.toContinuousLinearEquiv.toContinuousLinearMap

theorem coordinatePairing_pos (v : V) (ne : v≠0) :
    0<coordinatePairing V v v := by
  let e := (finBasis ℝ V).equivFun.toContinuousLinearEquiv
  change 0<pairing (Fin (finrank ℝ V)) (e v) (e v)
  exact pairing_pos _ (e v) (fun hz => ne (e.injective (hz.trans (map_zero e).symm)))

/-- The same finite real coefficients act on every original stress.
This is the actual transpose reading, in the original row order. -/
def transposeReading (F : V →L[ℝ] (Fin q → ℝ)) :
    (Fin q → ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  (pull F).comp (pairing (Fin q))

theorem transpose_reading (F : V →L[ℝ] (Fin q → ℝ)) (a : Fin q → ℝ) (v : V) :
    transposeReading F a v=∑ i,a i*F v i :=
  pairing_eq (Fin q) a (F v)

theorem transpose_injective (F : V →L[ℝ] (Fin q → ℝ)) (onto : Surjective F) :
    Injective (transposeReading F) := by
  intro a b eq
  have same (y : Fin q → ℝ) : pairing (Fin q) a y=pairing (Fin q) b y := by
    obtain ⟨v,rfl⟩ := onto y
    exact congrArg (fun L : V →L[ℝ] ℝ => L v) eq
  apply sub_eq_zero.mp
  by_contra ne
  have zero : pairing (Fin q) (a-b) (a-b)=0 := by
    calc
      pairing (Fin q) (a-b) (a-b)=pairing (Fin q) a (a-b)-pairing (Fin q) b (a-b) := by
        simp only [map_sub,ContinuousLinearMap.sub_apply]
        ring
      _=0 := sub_eq_zero.mpr (same (a-b))
  exact (pairing_pos (Fin q) (a-b) ne).ne' zero

/-- Defined before any chosen right-hand side, the recovery is linear
in that right-hand side and uses the original transpose matrix. -/
def coefficients (F : V →L[ℝ] (Fin q → ℝ)) :
    (V →L[ℝ] ℝ) →L[ℝ] (Fin q → ℝ) :=
  retract (coordinatePairing (V →L[ℝ] ℝ)) (transposeReading F)

theorem coefficients_read (F : V →L[ℝ] (Fin q → ℝ)) (onto : Surjective F) (a : Fin q → ℝ) :
    coefficients F (transposeReading F a)=a :=
  retract_left (coordinatePairing (V →L[ℝ] ℝ)) (fun v => coordinatePairing_pos v)
    (transposeReading F) (transpose_injective F onto) a

theorem coefficients_exact (F : V →L[ℝ] (Fin q → ℝ)) (onto : Surjective F)
    (L : V →L[ℝ] ℝ) (admissible : L∈(transposeReading F).range) :
    transposeReading F (coefficients F L)=L := by
  obtain ⟨a,rfl⟩ := admissible
  exact congrArg (fun v => transposeReading F v) (coefficients_read F onto a)

/-- Any coefficient vector satisfying the original equation is exactly
the recovered one, even if it was obtained by a different construction. -/
theorem coefficients_unique (F : V →L[ℝ] (Fin q → ℝ)) (onto : Surjective F)
    (L : V →L[ℝ] ℝ) (a : Fin q → ℝ)
    (equation : ∀ v,∑ i,a i*F v i=L v) : coefficients F L=a := by
  have same : transposeReading F a=L := by
    ext v
    exact (transpose_reading F a v).trans (equation v)
  rw [←same,coefficients_read F onto]

theorem coefficients_equation (F : V →L[ℝ] (Fin q → ℝ)) (onto : Surjective F)
    (L : V →L[ℝ] ℝ) (admissible : L∈(transposeReading F).range) (v : V) :
    (∑ i,coefficients F L i*F v i)=L v :=
  (transpose_reading F (coefficients F L) v).symm.trans
    (congrArg (fun R : V →L[ℝ] ℝ => R v) (coefficients_exact F onto L admissible))

/-- Changing the fixed stress coordinates preserves the unique
physical coefficient vector and its original row indices. -/
theorem coefficients_change_of_frame
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : W ≃L[ℝ] V) (F : V →L[ℝ] (Fin q → ℝ)) (onto : Surjective F)
    (L : V →L[ℝ] ℝ) (admissible : L∈(transposeReading F).range) :
    coefficients (F.comp e.toContinuousLinearMap) (L.comp e.toContinuousLinearMap)=coefficients F L := by
  have onto' : Surjective (F.comp e.toContinuousLinearMap) := by
    intro z
    obtain ⟨v,rfl⟩ := onto z
    refine ⟨e.symm v,?_⟩
    simp
  apply coefficients_unique (V := W) (F.comp e.toContinuousLinearMap) onto'
    (L.comp e.toContinuousLinearMap) (coefficients F L)
  intro w
  exact coefficients_equation F onto L admissible (e w)

private theorem pairing_invertible (q : ℕ) : (pairing (Fin q)).IsInvertible :=
  gram_invertible (pairing (Fin q)) (fun v => pairing_pos (Fin q) v)
    (ContinuousLinearMap.id ℝ (Fin q → ℝ)) injective_id

/-- The transpose of a change of row coordinates uses the original
finite pairing. It does not require the function-space norm to be Euclidean. -/
def pairedTranspose (A : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) :
    (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
  (pairing (Fin q)).inverse.comp ((pull A).comp (pairing (Fin q)))

theorem pairedTranspose_read (A : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) (a y : Fin q → ℝ) :
    pairing (Fin q) (pairedTranspose A a) y=pairing (Fin q) a (A y) :=
  congrArg (fun L : (Fin q → ℝ) →L[ℝ] ℝ => L y)
    ((pairing_invertible q).self_apply_inverse (pull A (pairing (Fin q) a)))

theorem pairedTranspose_comp (A B : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) (a : Fin q → ℝ) :
    pairedTranspose (A.comp B) a=pairedTranspose B (pairedTranspose A a) := by
  apply transpose_injective (ContinuousLinearMap.id ℝ (Fin q → ℝ)) surjective_id
  ext y
  change pairing (Fin q) (pairedTranspose (A.comp B) a) y=
    pairing (Fin q) (pairedTranspose B (pairedTranspose A a)) y
  simp only [pairedTranspose_read,ContinuousLinearMap.comp_apply]

theorem pairedTranspose_inverse (e : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ)) (a : Fin q → ℝ) :
    pairedTranspose e.toContinuousLinearMap (pairedTranspose e.symm.toContinuousLinearMap a)=a := by
  apply transpose_injective (ContinuousLinearMap.id ℝ (Fin q → ℝ)) surjective_id
  ext y
  change pairing (Fin q)
    (pairedTranspose e.toContinuousLinearMap (pairedTranspose e.symm.toContinuousLinearMap a)) y=
      pairing (Fin q) a y
  rw [pairedTranspose_read,pairedTranspose_read]
  change pairing (Fin q) a (e.symm (e y))=pairing (Fin q) a y
  rw [e.symm_apply_apply]

theorem transpose_output (A : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ))
    (F : V →L[ℝ] (Fin q → ℝ)) (a : Fin q → ℝ) :
    transposeReading (A.comp F) a=transposeReading F (pairedTranspose A a) := by
  ext v
  exact (pairedTranspose_read A a (F v)).symm

/-- Local normal frames need not form a global trivialization. On a
change of output frame, the same physical coefficient changes by the
inverse transpose, as required by its original scalar equation. -/
theorem coefficients_change_of_output (e : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ))
    (F : V →L[ℝ] (Fin q → ℝ)) (onto : Surjective F)
    (L : V →L[ℝ] ℝ) (admissible : L∈(transposeReading F).range) :
    coefficients (e.toContinuousLinearMap.comp F) L=
      pairedTranspose e.symm.toContinuousLinearMap (coefficients F L) := by
  let a := pairedTranspose e.symm.toContinuousLinearMap (coefficients F L)
  have read : transposeReading (e.toContinuousLinearMap.comp F) a=L := by
    rw [transpose_output,pairedTranspose_inverse,coefficients_exact F onto L admissible]
  apply coefficients_unique _ (e.surjective.comp onto)
  intro v
  exact (transpose_reading _ a v).symm.trans (congrArg (fun R : V →L[ℝ] ℝ => R v) read)

theorem transposeReading_smoothAt (F : X → V →L[ℝ] (Fin q → ℝ)) (x : X)
    (smooth : ContDiffAt ℝ ∞ F x) : ContDiffAt ℝ ∞ (fun y => transposeReading (F y)) x := by
  have hp : ContDiffAt ℝ ∞ (fun y => pull (F y)) x :=
    (pull_smooth (V := V) (G := Fin q → ℝ)).contDiffAt.comp x smooth
  exact hp.clm_comp contDiffAt_const

theorem coefficients_smoothAt (F : X → V →L[ℝ] (Fin q → ℝ)) (x : X)
    (smooth : ContDiffAt ℝ ∞ F x) (onto : Surjective (F x)) :
    ContDiffAt ℝ ∞ (fun y => coefficients (F y)) x :=
  retract_smoothAt (coordinatePairing (V →L[ℝ] ℝ)) (fun v => coordinatePairing_pos v)
    (fun y => transposeReading (F y)) x (transposeReading_smoothAt F x smooth)
    (transpose_injective (F x) onto)

theorem coefficients_smoothOn (F : X → V →L[ℝ] (Fin q → ℝ)) (U : Set X)
    (openU : IsOpen U) (smooth : ContDiffOn ℝ ∞ F U)
    (onto : ∀ x∈U,Surjective (F x)) :
    ContDiffOn ℝ ∞ (fun x => coefficients (F x)) U := by
  intro x hx
  exact (coefficients_smoothAt F x (smooth.contDiffAt (openU.mem_nhds hx))
    (onto x hx)).contDiffWithinAt

/-- The actual chosen solution family is smooth once its original
equation is smooth. No regularity of the chosen coefficients is an input. -/
theorem solution_smoothOn (F : X → V →L[ℝ] (Fin q → ℝ)) (L : X → V →L[ℝ] ℝ)
    (a : X → Fin q → ℝ) (U : Set X) (openU : IsOpen U)
    (smoothF : ContDiffOn ℝ ∞ F U) (smoothL : ContDiffOn ℝ ∞ L U)
    (onto : ∀ x∈U,Surjective (F x))
    (equation : ∀ x∈U,∀ v,∑ i,a x i*F x v i=L x v) : ContDiffOn ℝ ∞ a U := by
  have recovered : ContDiffOn ℝ ∞ (fun x => coefficients (F x) (L x)) U := by
    intro x hx
    exact ((coefficients_smoothAt F x (smoothF.contDiffAt (openU.mem_nhds hx)) (onto x hx)).clm_apply
      (smoothL.contDiffAt (openU.mem_nhds hx))).contDiffWithinAt
  apply recovered.congr
  intro x hx
  exact (coefficients_unique (F x) (onto x hx) (L x) (a x) (equation x hx)).symm

private theorem norm_price_on_compact {E Y : Type*} [TopologicalSpace E] [NormedAddCommGroup Y]
    (h : E → Y) (K : Set E) (compact : IsCompact K) (hc : ∀ x∈K,ContinuousAt h x) :
    ∃ B : ℝ,0<B ∧ ∀ x∈K,‖h x‖≤B := by
  have within : ContinuousOn (fun x => ‖h x‖) K := fun x hx => (hc x hx).norm.continuousWithinAt
  obtain ⟨b,hb⟩ := compact.bddAbove_image within
  exact ⟨max 1 b,zero_lt_one.trans_le (le_max_left _ _),
    fun x hx => (hb ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩

/-- The operator price is paid on the compact buffer before the
right-hand side or its unique physical coefficients are supplied. -/
theorem compact_coefficient_bound (F : X → V →L[ℝ] (Fin q → ℝ)) (K U : Set X)
    (compact : IsCompact K) (openU : IsOpen U) (within : K⊆U)
    (smooth : ContDiffOn ℝ ∞ F U) (onto : ∀ x∈K,Surjective (F x)) :
    ∃ C : ℝ,0<C ∧ ∀ x∈K,∀ L : V →L[ℝ] ℝ,‖coefficients (F x) L‖≤C*‖L‖ := by
  obtain ⟨C,positive,bound⟩ := norm_price_on_compact (fun x => coefficients (F x)) K compact
    (fun x hx => (coefficients_smoothAt F x (smooth.contDiffAt (openU.mem_nhds (within hx)))
      (onto x hx)).continuousAt)
  refine ⟨C,positive,?_⟩
  intro x hx L
  exact ((coefficients (F x)).le_opNorm L).trans
    (mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg L))

/-- The same bound applies to the originally selected coefficients,
using only the original transpose equation to identify the solution. -/
theorem compact_solution_bound (F : X → V →L[ℝ] (Fin q → ℝ)) (K U : Set X)
    (compact : IsCompact K) (openU : IsOpen U) (within : K⊆U)
    (smooth : ContDiffOn ℝ ∞ F U) (onto : ∀ x∈K,Surjective (F x)) :
    ∃ C : ℝ,0<C ∧ ∀ (x : X),x∈K → ∀ (L : V →L[ℝ] ℝ) (a : Fin q → ℝ),
      (∀ v,∑ i,a i*F x v i=L v) → ‖a‖≤C*‖L‖ := by
  obtain ⟨C,pos,bound⟩ := compact_coefficient_bound F K U compact openU within smooth onto
  refine ⟨C,pos,?_⟩
  intro x hx L a eq
  rw [←coefficients_unique (F x) (onto x hx) L a eq]
  exact bound x hx L

/-- Every finite collection of actual coefficient recovery charts has
one bound through any nominated derivative order. The bound is chosen
after the finite chart data and before later right-hand sides. -/
theorem compact_coefficient_jets {I : Type*} [Finite I] (r : ℕ)
    (F : I → X → V →L[ℝ] (Fin q → ℝ)) (K U : I → Set X)
    (compact : ∀ i,IsCompact (K i)) (openU : ∀ i,IsOpen (U i)) (within : ∀ i,K i⊆U i)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (F i) (U i))
    (onto : ∀ i x,x∈U i → Surjective (F i x)) :
    ∃ C : ℝ,0<C ∧ ∀ i j,j≤r → ∀ x∈K i,
      ‖iteratedFDeriv ℝ j (fun y => coefficients (F i y)) x‖≤C := by
  apply Continuation.compactChartFiniteOrders r (fun i y => coefficients (F i y)) K U compact openU within
  intro i
  have hi : ContDiffOn ℝ ∞ (fun y => coefficients (F i y)) (U i) := by
    intro x hx
    exact (coefficients_smoothAt (F i) x ((smooth i).contDiffAt ((openU i).mem_nhds hx))
      (onto i x hx)).contDiffWithinAt
  exact hi.of_le (by simp)

/-- Differentiating the original transpose solution gives the derivative
of the recovery operator and of its original right-hand side. The chosen
solution is not required to come with a differentiability proof. -/
theorem solution_fderiv (F : X → V →L[ℝ] (Fin q → ℝ)) (L : X → V →L[ℝ] ℝ)
    (a : X → Fin q → ℝ) (U : Set X) (openU : IsOpen U)
    (smoothF : ContDiffOn ℝ ∞ F U) (smoothL : ContDiffOn ℝ ∞ L U)
    (onto : ∀ x∈U,Surjective (F x))
    (equation : ∀ x∈U,∀ w,∑ i,a x i*F x w i=L x w)
    (x : X) (hx : x∈U) (v : X) :
    fderiv ℝ a x v = coefficients (F x) (fderiv ℝ L x v) +
      (fderiv ℝ (fun y => coefficients (F y)) x v) (L x) := by
  have hC := (coefficients_smoothAt F x (smoothF.contDiffAt (openU.mem_nhds hx))
    (onto x hx)).differentiableAt (by simp)
  have hL := (smoothL.contDiffAt (openU.mem_nhds hx)).differentiableAt (by simp)
  have same : ∀ᶠ y in 𝓝 x,a y=coefficients (F y) (L y) := by
    filter_upwards [openU.mem_nhds hx] with y hy
    exact (coefficients_unique (F y) (onto y hy) (L y) (a y) (equation y hy)).symm
  have derivative := (hC.hasFDerivAt.clm_apply hL.hasFDerivAt).congr_of_eventuallyEq same
  exact DFunLike.congr_fun derivative.fderiv v

private theorem derivative_price_on_compact {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : X → Y) (K : Set X) (compact : IsCompact K) (smooth : ∀ x∈K,ContDiffAt ℝ ∞ h x) :
    ∃ B : ℝ, 0<B ∧ ∀ x∈K, ∀ v : X, ‖fderiv ℝ h x v‖≤B*‖v‖ := by
  obtain ⟨B,pos,bound⟩ := norm_price_on_compact (fderiv ℝ h) K compact
    (fun x hx => (smooth x hx).continuousAt_fderiv (by simp))
  exact ⟨B,pos,fun x hx v => ((fderiv ℝ h x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg v))⟩

/-- A single compact price controls the actual coefficients and their
first derivatives. It is fixed before any right-hand side or any chosen
solution satisfying the original transpose equations is supplied. -/
theorem compact_solution_first_price (F : X → V →L[ℝ] (Fin q → ℝ)) (K U : Set X)
    (compact : IsCompact K) (openU : IsOpen U) (within : K⊆U)
    (smooth : ContDiffOn ℝ ∞ F U) (onto : ∀ x∈U,Surjective (F x)) :
    ∃ B : ℝ,0<B ∧ ∀ (L : X → V →L[ℝ] ℝ) (a : X → Fin q → ℝ),
      ContDiffOn ℝ ∞ L U → (∀ x∈U,∀ w,∑ i,a x i*F x w i=L x w) →
      ∀ x∈K,‖a x‖≤B*‖L x‖ ∧ ∀ v,
        ‖fderiv ℝ a x v‖≤B*(‖fderiv ℝ L x v‖+‖L x‖*‖v‖) := by
  let C := fun x => coefficients (F x)
  have smoothC : ContDiffOn ℝ ∞ C U := coefficients_smoothOn F U openU smooth onto
  have atC (x : X) (hx : x∈K) : ContDiffAt ℝ ∞ C x :=
    smoothC.contDiffAt (openU.mem_nhds (within hx))
  obtain ⟨b₀,p₀,h₀⟩ := norm_price_on_compact C K compact (fun x hx => (atC x hx).continuousAt)
  obtain ⟨b₁,_,h₁⟩ := derivative_price_on_compact C K compact atC
  let B := max b₀ b₁
  have pos : 0<B := p₀.trans_le (le_max_left _ _)
  have priceC (x : X) (hx : x∈K) : ‖C x‖≤B := (h₀ x hx).trans (le_max_left _ _)
  refine ⟨B,pos,?_⟩
  intro L a smoothL equation x hx
  have exactValue : a x=C x (L x) :=
    (coefficients_unique (F x) (onto x (within hx)) (L x) (a x)
      (equation x (within hx))).symm
  constructor
  · rw [exactValue]
    exact ((C x).le_opNorm (L x)).trans
      (mul_le_mul_of_nonneg_right (priceC x hx) (norm_nonneg _))
  · intro v
    rw [solution_fderiv F L a U openU smooth smoothL onto equation x (within hx) v]
    have first : ‖C x (fderiv ℝ L x v)‖≤B*‖fderiv ℝ L x v‖ :=
      ((C x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (priceC x hx) (norm_nonneg _))
    have operator : ‖fderiv ℝ C x v‖≤B*‖v‖ :=
      (h₁ x hx v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
    have second : ‖(fderiv ℝ C x v) (L x)‖≤(B*‖v‖)*‖L x‖ :=
      ((fderiv ℝ C x v).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right operator (norm_nonneg _))
    calc
      ‖C x (fderiv ℝ L x v)+(fderiv ℝ C x v) (L x)‖ ≤
          ‖C x (fderiv ℝ L x v)‖+‖(fderiv ℝ C x v) (L x)‖ := norm_add_le _ _
      _ ≤ B*‖fderiv ℝ L x v‖+(B*‖v‖)*‖L x‖ := add_le_add first second
      _ = B*(‖fderiv ℝ L x v‖+‖L x‖*‖v‖) := by ring

/-- Compact marked families have one price for the genuine spatial
jets at each fixed parameter. The derivatives here are not joint jets
with the parameter silently allowed to move. -/
theorem compact_parameter_coefficient_jets {I P : Type*} [Finite I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℕ)
    (F : I → P × X → V →L[ℝ] (Fin q → ℝ)) (U : I → Set (P × X))
    (openU : ∀ i,IsOpen (U i)) (smooth : ∀ i,ContDiffOn ℝ ∞ (F i) (U i))
    (onto : ∀ i z,z∈U i → Surjective (F i z))
    (A : Set P) (K : Set X) (compactA : IsCompact A) (compactK : IsCompact K)
    (within : ∀ i,A ×ˢ K⊆U i) :
    ∃ C : ℝ,0<C ∧ ∀ i j,j≤r → ∀ p∈A,∀ x∈K,
      ‖iteratedFDeriv ℝ j (fun y => coefficients (F i (p,y))) x‖≤C := by
  apply Continuation.compactSmoothParameterFiniteOrdersOn r
    (fun i z => coefficients (F i z)) U openU _ A K compactA compactK within
  intro i
  exact (coefficients_smoothOn (F i) (U i) (openU i) (smooth i) (onto i)).of_le (by simp)

#print axioms coefficients_unique
#print axioms coefficients_change_of_frame
#print axioms coefficients_change_of_output
#print axioms solution_smoothOn
#print axioms compact_solution_bound
#print axioms compact_coefficient_jets
#print axioms solution_fderiv
#print axioms compact_solution_first_price
#print axioms compact_parameter_coefficient_jets

end CriticalEmbedding.Coefficients.NativeNormalCoefficients
