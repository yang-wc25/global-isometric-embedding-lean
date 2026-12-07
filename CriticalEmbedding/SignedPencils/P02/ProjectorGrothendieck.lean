import CriticalEmbedding.SignedPencils.P02.ProjectorDirectSum
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Tactic.Abel

/-! # Stable equality of finite complex projection bundles

The complement of a continuous idempotent is the idempotent `1 - p`.
Consequently the stabilizing summand in the additive Grothendieck group
can always be chosen to be a finite trivial bundle (TeX 1651–1657).
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

universe u v
variable {B : Type u} [TopologicalSpace B]

def complement (P : FiniteProjectorBundle.{u,v} B) : FiniteProjectorBundle.{u,v} B where
  space := P.space
  projection b := 1 - P.projection b
  continuous_projection := continuous_const.sub P.continuous_projection
  idempotent b := by
    change (1 - P.projection b) * (1 - P.projection b) = 1 - P.projection b
    simp [sub_mul, mul_sub, show P.projection b * P.projection b = P.projection b from P.idempotent b]

/-- On the image of `p ⊕ (1-p)` the forward map adds the two components.
The inverse gives the decomposition of an ambient vector by the idempotent. -/
def sumComplementIso (P : FiniteProjectorBundle.{u,v} B) :
    Iso (P.directSum P.complement) (trivial P.space) := by
  let p := P.projection
  have hp (b : B) (x : P.space) : p b (p b x) = p b x :=
    DFunLike.congr_fun (P.idempotent b) x
  let q (b : B) : P.space →L[ℂ] P.space := 1 - p b
  let f (b : B) : (P.space × P.space) →L[ℂ] P.space := (p b).coprod (q b)
  let g (b : B) : P.space →L[ℂ] (P.space × P.space) := (p b).prod (q b)
  have hf : Continuous f := by
    apply continuous_clm_apply.mpr
    intro x
    exact (P.continuous_projection.clm_apply (continuous_const (y := x.1))).add
      ((continuous_const (y := x.2)).sub (P.continuous_projection.clm_apply (continuous_const (y := x.2))))
  have hg : Continuous g := by
    apply continuous_clm_apply.mpr
    intro x
    exact (P.continuous_projection.clm_apply (continuous_const (y := x))).prodMk
      ((continuous_const (y := x)).sub (P.continuous_projection.clm_apply (continuous_const (y := x))))
  have hleft (b : B) (x y : P.space) :
      g b (f b (x,y)) = (p b x,y - p b y) := by
    change (p b (p b x + (y - p b y)), p b x + (y - p b y) - p b (p b x + (y - p b y))) =
      (p b x, y - p b y)
    apply Prod.ext <;> simp [map_add,map_sub,hp] <;> abel
  have hright (b : B) (x : P.space) : f b (g b x) = x := by
    change p b (p b x) + ((x - p b x) - p b (x - p b x)) = x
    simp [map_sub,hp] <;> abel
  have hsource (b : B) (x y : P.space) : f b (p b x,y - p b y) = f b (x,y) := by
    change p b (p b x) + ((y - p b y) - p b (y - p b y)) = p b x + (y - p b y)
    simp [map_sub,hp]
  exact
    { forward := f
      backward := g
      continuous_forward := hf
      continuous_backward := hg
      left_inv := fun b => ContinuousLinearMap.ext fun x => hleft b x.1 x.2
      right_inv := fun b => ContinuousLinearMap.ext (hright b)
      source_support := fun b => ContinuousLinearMap.ext fun x => hsource b x.1 x.2
      target_support := fun _ => ContinuousLinearMap.ext fun _ => rfl }

abbrev KZero (B : Type u) [TopologicalSpace B] :=
  Algebra.GrothendieckAddGroup (IsoClass.{u,v} B)

def kClass (P : FiniteProjectorBundle.{u,v} B) : KZero.{u,v} B :=
  Algebra.GrothendieckAddGroup.of (classOf P)

theorem kClass_directSum (P Q : FiniteProjectorBundle.{u,v} B) :
    kClass (P.directSum Q) = kClass P + kClass Q :=
  map_add Algebra.GrothendieckAddGroup.of (classOf P) (classOf Q)

/-- The direct sum of `n` copies in a fixed coordinate model. -/
def copies (P : FiniteProjectorBundle.{u,v} B) (n : ℕ) : FiniteProjectorBundle.{u,v} B where
  space := Fin n → P.space
  projection b := ContinuousLinearMap.piMap fun _ => P.projection b
  continuous_projection := continuous_clm_apply.mpr fun x =>
    continuous_pi fun i => P.continuous_projection.clm_apply (continuous_const (y := x i))
  idempotent b := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    exact DFunLike.congr_fun (P.idempotent b) (x i)

theorem kClass_copies (P : FiniteProjectorBundle.{u,v} B) (n : ℕ) :
    kClass (P.copies n) = n • kClass P := by
  induction n with
  | zero =>
    have h : classOf (P.copies 0) = 0 :=
      (classOf_eq_iff _ zeroBundle).mpr ⟨Iso.ofAmbientEquiv
        ((LinearEquiv.ofSubsingleton (R := ℂ) (Fin 0 → P.space)
          (ULift.{v} (Fin 0 → ℂ))).toContinuousLinearEquiv)
          (fun _ _ => @Subsingleton.elim (ULift.{v} (Fin 0 → ℂ)) inferInstance _ _)⟩
    simp [kClass, h]
  | succ n ih =>
    have h : classOf (P.copies (n+1)) = classOf (P.directSum (P.copies n)) :=
      (classOf_eq_iff _ _).mpr ⟨Iso.ofAmbientEquiv
        (Fin.consEquivL ℂ (fun _ : Fin (n+1) => P.space)).symm (fun _ _ => rfl)⟩
    have hk := congrArg (fun a : IsoClass.{u,v} B => Algebra.GrothendieckAddGroup.of a) h
    change kClass (P.copies (n+1)) = kClass (P.directSum (P.copies n)) at hk
    rw [hk, kClass_directSum, ih, succ_nsmul, add_comm]

/-- Equality in the group completion is equivalent to isomorphism after
adding a single finite trivial bundle to both representatives. -/
theorem kClass_eq_iff_stableTrivial (P Q : FiniteProjectorBundle.{u,v} B) :
    kClass P = kClass Q ↔ ∃ T : FiniteProjectorBundle.{u,v} B,
      Nonempty (Iso (P.directSum (trivial T.space)) (Q.directSum (trivial T.space))) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ :=
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (IsoClass.{u,v} B))).eq_iff_exists.mp h
    obtain ⟨T, hT⟩ := Quotient.exists_rep (s : IsoClass.{u,v} B)
    change classOf T = (s : IsoClass.{u,v} B) at hT
    rw [← hT] at hs
    have ht : classOf T + classOf T.complement = classOf (trivial T.space) :=
      (classOf_eq_iff _ _).mpr ⟨sumComplementIso T⟩
    refine ⟨T, (classOf_eq_iff _ _).mp ?_⟩
    change classOf P + classOf (trivial T.space) = classOf Q + classOf (trivial T.space)
    calc
      _ = (classOf T + classOf P) + classOf T.complement := by rw [← ht]; ac_rfl
      _ = (classOf T + classOf Q) + classOf T.complement := congrArg (· + _) hs
      _ = _ := by rw [← ht]; ac_rfl
  · rintro ⟨T, f⟩
    have h := congrArg (fun a : IsoClass.{u,v} B => Algebra.GrothendieckAddGroup.of a)
      ((classOf_eq_iff _ _).mpr f)
    change kClass (P.directSum (trivial T.space)) = kClass (Q.directSum (trivial T.space)) at h
    rw [kClass_directSum, kClass_directSum] at h
    exact add_right_cancel h

end CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
