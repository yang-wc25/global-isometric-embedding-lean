import CriticalEmbedding.SignedPencils.P02.ProjectorGrothendieck
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Extension of the actual bundle maps from a closed gap piece

The closed-cover argument in TeX 1879–1896 starts with an isomorphism on
each closed piece. We extend its two rectangular operators using the
finite-dimensional Tietze theorem, then project on both sides. The resulting
global maps retain the original two-sided inverse on the piece and remain
supported on the original source and target projections everywhere.

The Tietze extension property is proved here from finite coordinates. It is
not an extra typeclass assumption on the bundle or on the projective base.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe u v w

open Set Topology

/-- A continuous map on a closed set with values in a finite-dimensional
complex normed space extends to the normal ambient space. -/
theorem exists_continuous_finite_complex_extension
    {B : Type u} [TopologicalSpace B] [NormalSpace B]
    {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ Z] {Y : Set B} (hY : IsClosed Y)
    (f : Y → Z) (hf : Continuous f) :
    ∃ g : B → Z, Continuous g ∧ ∀ y : Y, g y = f y := by
  letI : TietzeExtension.{u} ℂ :=
    TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  let e := (Module.finBasis ℂ Z).equivFun.toContinuousLinearEquiv
  letI : TietzeExtension.{u} Z := TietzeExtension.of_homeo e.toHomeomorph
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hY (⟨f, hf⟩ : C(Y, Z))
  refine ⟨g, g.continuous, ?_⟩
  intro y
  exact congrArg (fun h : C(Y, Z) => h y) hg

namespace FiniteProjectorBundle

variable {B : Type u} [TopologicalSpace B]
    {X : Type w} [TopologicalSpace X]

/-- Pullback keeps the actual ambient operators and the same fiber space. -/
def pullback (P : FiniteProjectorBundle.{u,v} B) (f : X → B) (hf : Continuous f) :
    FiniteProjectorBundle.{w,v} X where
  space := P.space
  projection x := P.projection (f x)
  continuous_projection := P.continuous_projection.comp hf
  idempotent x := P.idempotent (f x)

def restrictTo (P : FiniteProjectorBundle.{u,v} B) (Y : Set B) :
    FiniteProjectorBundle.{u,v} Y :=
  P.pullback Subtype.val continuous_subtype_val

@[simp] theorem pullback_projection (P : FiniteProjectorBundle.{u,v} B)
    (f : X → B) (hf : Continuous f) (x : X) :
    (P.pullback f hf).projection x = P.projection (f x) := rfl

@[simp] theorem restrictTo_projection (P : FiniteProjectorBundle.{u,v} B)
    (Y : Set B) (y : Y) : (P.restrictTo Y).projection y = P.projection y := rfl

namespace Iso

variable {P Q : FiniteProjectorBundle.{u,v} B}

def pullback (e : Iso P Q) (f : X → B) (hf : Continuous f) :
    Iso (P.pullback f hf) (Q.pullback f hf) where
  forward x := e.forward (f x)
  backward x := e.backward (f x)
  continuous_forward := e.continuous_forward.comp hf
  continuous_backward := e.continuous_backward.comp hf
  left_inv x := e.left_inv (f x)
  right_inv x := e.right_inv (f x)
  source_support x := e.source_support (f x)
  target_support x := e.target_support (f x)

def restrictTo (e : Iso P Q) (Y : Set B) : Iso (P.restrictTo Y) (Q.restrictTo Y) :=
  e.pullback Subtype.val continuous_subtype_val

end Iso

@[simp] theorem pullback_directSum (P Q : FiniteProjectorBundle.{u,v} B)
    (f : X → B) (hf : Continuous f) :
    (P.directSum Q).pullback f hf = (P.pullback f hf).directSum (Q.pullback f hf) := rfl

@[simp] theorem pullback_trivial (Z : Type v) [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [FiniteDimensional ℂ Z] (f : X → B) (hf : Continuous f) :
    (trivial (B := B) Z).pullback f hf = trivial (B := X) Z := rfl

section ClosedExtension

variable [NormalSpace B]
    (P Q : FiniteProjectorBundle.{u,v} B) {Y : Set B} (hY : IsClosed Y)

include hY

/-- Extend an isomorphism on a closed piece to actual globally supported
rectangular maps. Both original operators, and hence both inverse identities,
are preserved at every point of the closed piece. -/
theorem Iso.exists_supported_extension (e : Iso (P.restrictTo Y) (Q.restrictTo Y)) :
    ∃ d : B → P.space →L[ℂ] Q.space,
    ∃ k : B → Q.space →L[ℂ] P.space,
      Continuous d ∧ Continuous k ∧
      (∀ b, (d b).comp (P.projection b) = d b) ∧
      (∀ b, (Q.projection b).comp (d b) = d b) ∧
      (∀ b, (k b).comp (Q.projection b) = k b) ∧
      (∀ b, (P.projection b).comp (k b) = k b) ∧
      (∀ y : Y, d y = e.forward y ∧ k y = e.backward y) ∧
      (∀ y : Y, (k y).comp (d y) = P.projection y ∧
        (d y).comp (k y) = Q.projection y) := by
  obtain ⟨d₀, hd₀, hdY⟩ := exists_continuous_finite_complex_extension hY
    (show Y → P.space →L[ℂ] Q.space from e.forward) e.continuous_forward
  obtain ⟨k₀, hk₀, hkY⟩ := exists_continuous_finite_complex_extension hY
    (show Y → Q.space →L[ℂ] P.space from e.backward) e.continuous_backward
  let d (b : B) := (Q.projection b).comp ((d₀ b).comp (P.projection b))
  let k (b : B) := (P.projection b).comp ((k₀ b).comp (Q.projection b))
  have hpp (b : B) : (P.projection b).comp (P.projection b) = P.projection b :=
    P.idempotent b
  have hqq (b : B) : (Q.projection b).comp (Q.projection b) = Q.projection b :=
    Q.idempotent b
  have hdy (y : Y) : d y = e.forward y := by
    dsimp only [d]
    rw [hdY y]
    change ((Q.restrictTo Y).projection y).comp
      ((e.forward y).comp ((P.restrictTo Y).projection y)) = e.forward y
    rw [e.source_support, e.projection_forward]
  have hky (y : Y) : k y = e.backward y := by
    dsimp only [k]
    rw [hkY y]
    change ((P.restrictTo Y).projection y).comp
      ((e.backward y).comp ((Q.restrictTo Y).projection y)) = e.backward y
    rw [e.target_support]
    exact e.symm.projection_forward y
  refine ⟨d, k,
    Q.continuous_projection.clm_comp (hd₀.clm_comp P.continuous_projection),
    P.continuous_projection.clm_comp (hk₀.clm_comp Q.continuous_projection),
    ?_, ?_, ?_, ?_, fun y => ⟨hdy y, hky y⟩, ?_⟩
  · intro b
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun z : P.space => Q.projection b (d₀ b z))
      (DFunLike.congr_fun (hpp b) x)
  · intro b
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun (hqq b) (d₀ b (P.projection b x))
  · intro b
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun z : Q.space => P.projection b (k₀ b z))
      (DFunLike.congr_fun (hqq b) x)
  · intro b
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun (hpp b) (k₀ b (Q.projection b x))
  · intro y
    rw [hdy, hky]
    exact ⟨e.left_inv y, e.right_inv y⟩

/-- The global extensions are invertible on their image fibers on an open
neighborhood of the closed piece. The two ambient defect operators used in
this statement are the ones entering the finite tensor-complex proof. -/
theorem Iso.exists_supported_extension_neighborhood
    (e : Iso (P.restrictTo Y) (Q.restrictTo Y)) :
    ∃ d : B → P.space →L[ℂ] Q.space,
    ∃ k : B → Q.space →L[ℂ] P.space,
    ∃ U : Set B, IsOpen U ∧ Y ⊆ U ∧ Continuous d ∧ Continuous k ∧
      (∀ b, (d b).comp (P.projection b) = d b) ∧
      (∀ b, (Q.projection b).comp (d b) = d b) ∧
      (∀ b, (k b).comp (Q.projection b) = k b) ∧
      (∀ b, (P.projection b).comp (k b) = k b) ∧
      (∀ y : Y, d y = e.forward y ∧ k y = e.backward y) ∧
      (∀ b ∈ U, IsUnit ((k b).comp (d b) + (1 - P.projection b)) ∧
        IsUnit ((d b).comp (k b) + (1 - Q.projection b))) := by
  letI : CompleteSpace P.space := FiniteDimensional.complete ℂ P.space
  letI : CompleteSpace Q.space := FiniteDimensional.complete ℂ Q.space
  obtain ⟨d, k, hd, hk, hdp, hqd, hkq, hpk, hYmap, hYinv⟩ :=
    Iso.exists_supported_extension P Q hY e
  let U : Set B := {b | IsUnit ((k b).comp (d b) + (1 - P.projection b))} ∩
    {b | IsUnit ((d b).comp (k b) + (1 - Q.projection b))}
  have hU : IsOpen U :=
    (Units.isOpen.preimage ((hk.clm_comp hd).add
      (continuous_const.sub P.continuous_projection))).inter
    (Units.isOpen.preimage ((hd.clm_comp hk).add
      (continuous_const.sub Q.continuous_projection)))
  have hYU : Y ⊆ U := by
    intro y hy
    obtain ⟨hleft, hright⟩ := hYinv ⟨y, hy⟩
    constructor
    · change IsUnit ((k y).comp (d y) + (1 - P.projection y))
      rw [hleft, show P.projection y + (1 - P.projection y) = 1 by abel]
      exact isUnit_one
    · change IsUnit ((d y).comp (k y) + (1 - Q.projection y))
      rw [hright, show Q.projection y + (1 - Q.projection y) = 1 by abel]
      exact isUnit_one
  exact ⟨d, k, U, hU, hYU, hd, hk, hdp, hqd, hkq, hpk, hYmap,
    fun _ hb => hb⟩

/-- Starting from equality of the actual restricted Grothendieck classes,
the stabilizing space and the globally extended bundle maps are constructed.
No local isomorphism or extension is required as a separate input. -/
theorem exists_stable_supported_extension_of_kClass_eq
    (h : kClass (P.restrictTo Y) = kClass (Q.restrictTo Y)) :
    ∃ T : FiniteProjectorBundle.{u,v} Y,
    ∃ d : B → (P.space × T.space) →L[ℂ] (Q.space × T.space),
    ∃ k : B → (Q.space × T.space) →L[ℂ] (P.space × T.space),
      Continuous d ∧ Continuous k ∧
      (∀ b, (d b).comp ((P.directSum (trivial T.space)).projection b) = d b) ∧
      (∀ b, ((Q.directSum (trivial T.space)).projection b).comp (d b) = d b) ∧
      (∀ b, (k b).comp ((Q.directSum (trivial T.space)).projection b) = k b) ∧
      (∀ b, ((P.directSum (trivial T.space)).projection b).comp (k b) = k b) ∧
      ∀ y : Y,
        (k y).comp (d y) = (P.directSum (trivial T.space)).projection y ∧
        (d y).comp (k y) = (Q.directSum (trivial T.space)).projection y := by
  obtain ⟨T, ⟨e⟩⟩ := (kClass_eq_iff_stableTrivial (P.restrictTo Y) (Q.restrictTo Y)).mp h
  let P' := P.directSum (trivial (B := B) T.space)
  let Q' := Q.directSum (trivial (B := B) T.space)
  have e' : Iso (P'.restrictTo Y) (Q'.restrictTo Y) := e
  obtain ⟨d, k, hd, hk, hdp, hqd, hkq, hpk, _, hinv⟩ :=
    Iso.exists_supported_extension P' Q' hY e'
  exact ⟨T, d, k, hd, hk, hdp, hqd, hkq, hpk, hinv⟩

end ClosedExtension
end FiniteProjectorBundle
end CriticalEmbedding.SignedPencils.P02
