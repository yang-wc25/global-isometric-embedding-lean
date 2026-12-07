import CriticalEmbedding.SignedPencils.P02.ProjectorKRing
import Mathlib.Tactic.Ring

/-!
# The actual even--odd tensor isomorphism for two supported complexes

The maps here are rectangular maps between the given projection bundles.
Two weighted contractions whose scalar weights sum to one give an explicit
isomorphism between the even and odd tensor terms. Thus the product of the
two actual differences vanishes. The minus sign in the off-diagonal block
is the usual graded tensor sign; all inverse and support identities are
proved on the original operators.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe u v

section BlockOperators

variable {E F G H I J : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup I] [NormedSpace ℂ I]
    [NormedAddCommGroup J] [NormedSpace ℂ J]

def blockOperator (a : E →L[ℂ] G) (b : F →L[ℂ] G)
    (c : E →L[ℂ] H) (d : F →L[ℂ] H) : (E × F) →L[ℂ] (G × H) :=
  (a.coprod b).prod (c.coprod d)

@[simp] theorem blockOperator_apply (a : E →L[ℂ] G) (b : F →L[ℂ] G)
    (c : E →L[ℂ] H) (d : F →L[ℂ] H) (z : E × F) :
    blockOperator a b c d z = (a z.1 + b z.2, c z.1 + d z.2) := rfl

theorem blockOperator_comp (a : E →L[ℂ] G) (b : F →L[ℂ] G)
    (c : E →L[ℂ] H) (d : F →L[ℂ] H)
    (e : G →L[ℂ] I) (f : H →L[ℂ] I)
    (g : G →L[ℂ] J) (h : H →L[ℂ] J) :
    (blockOperator e f g h).comp (blockOperator a b c d) =
      blockOperator (e.comp a + f.comp c) (e.comp b + f.comp d)
        (g.comp a + h.comp c) (g.comp b + h.comp d) := by
  ext z <;> simp [blockOperator, map_add, add_assoc, add_left_comm, add_comm]

@[simp] theorem blockOperator_diag (a : E →L[ℂ] G) (d : F →L[ℂ] H) :
    blockOperator a 0 0 d = a.prodMap d := by
  ext z <;> simp [blockOperator]

theorem continuous_blockOperator {B : Type u} [TopologicalSpace B]
    {a : B → E →L[ℂ] G} {b : B → F →L[ℂ] G}
    {c : B → E →L[ℂ] H} {d : B → F →L[ℂ] H}
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => blockOperator (a x) (b x) (c x) (d x)) := by
  apply continuous_clm_apply.mpr
  intro z
  exact ((ha.clm_apply continuous_const).add (hb.clm_apply continuous_const)).prodMk
    ((hc.clm_apply continuous_const).add (hd.clm_apply continuous_const))

end BlockOperators

namespace FiniteProjectorBundle

variable {B : Type u} [TopologicalSpace B]

@[simp] theorem projection_comp_self (P : FiniteProjectorBundle.{u,v} B) (b : B) :
    (P.projection b).comp (P.projection b) = P.projection b := P.idempotent b

/-- A continuous rectangular bundle map, recorded in its original ambient
spaces and supported on both actual projections. -/
structure SupportedMap (P Q : FiniteProjectorBundle.{u,v} B) where
  map : B → P.space →L[ℂ] Q.space
  continuous_map : Continuous map
  source_support : ∀ b, (map b).comp (P.projection b) = map b
  target_support : ∀ b, (Q.projection b).comp (map b) = map b

namespace SupportedMap

variable {P Q R S P' Q' : FiniteProjectorBundle.{u,v} B}

def identity (P : FiniteProjectorBundle.{u,v} B) : SupportedMap P P where
  map := P.projection
  continuous_map := P.continuous_projection
  source_support := projection_comp_self P
  target_support := projection_comp_self P

def ofIso (e : Iso P Q) : SupportedMap P Q where
  map := e.forward
  continuous_map := e.continuous_forward
  source_support := e.source_support
  target_support := e.projection_forward

def zero (P Q : FiniteProjectorBundle.{u,v} B) : SupportedMap P Q where
  map _ := 0
  continuous_map := continuous_const
  source_support _ := by simp
  target_support _ := by simp

def neg (f : SupportedMap P Q) : SupportedMap P Q where
  map b := -f.map b
  continuous_map := f.continuous_map.neg
  source_support b := by rw [ContinuousLinearMap.neg_comp, f.source_support]
  target_support b := by rw [ContinuousLinearMap.comp_neg, f.target_support]

def smul (f : SupportedMap P Q) (a : B → ℂ) (ha : Continuous a) : SupportedMap P Q where
  map b := a b • f.map b
  continuous_map := ha.smul f.continuous_map
  source_support b := by rw [ContinuousLinearMap.smul_comp, f.source_support]
  target_support b := by rw [ContinuousLinearMap.comp_smul, f.target_support]

def comp (g : SupportedMap Q R) (f : SupportedMap P Q) : SupportedMap P R where
  map b := (g.map b).comp (f.map b)
  continuous_map := g.continuous_map.clm_comp f.continuous_map
  source_support b := by rw [ContinuousLinearMap.comp_assoc, f.source_support]
  target_support b := by rw [← ContinuousLinearMap.comp_assoc, g.target_support]

def tensor (f : SupportedMap P Q) (g : SupportedMap P' Q') :
    SupportedMap (P.tensor P') (Q.tensor Q') where
  map b := tensorOperator (f.map b) (g.map b)
  continuous_map := continuous_tensorOperator f.continuous_map g.continuous_map
  source_support b := by
    change (tensorOperator (f.map b) (g.map b)).comp
      (tensorOperator (P.projection b) (P'.projection b)) = _
    rw [tensorOperator_comp, f.source_support, g.source_support]
  target_support b := by
    change (tensorOperator (Q.projection b) (Q'.projection b)).comp
      (tensorOperator (f.map b) (g.map b)) = _
    rw [tensorOperator_comp, f.target_support, g.target_support]

/-- A block of supported maps is supported on the actual direct sums. -/
def block (a : SupportedMap P R) (b : SupportedMap Q R)
    (c : SupportedMap P S) (d : SupportedMap Q S) :
    SupportedMap (P.directSum Q) (R.directSum S) where
  map x := blockOperator (a.map x) (b.map x) (c.map x) (d.map x)
  continuous_map := continuous_blockOperator a.continuous_map b.continuous_map
    c.continuous_map d.continuous_map
  source_support x := by
    change (blockOperator _ _ _ _).comp ((P.projection x).prodMap (Q.projection x)) = _
    rw [← blockOperator_diag, blockOperator_comp]
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero,
      a.source_support, b.source_support, c.source_support, d.source_support]
  target_support x := by
    change ((R.projection x).prodMap (S.projection x)).comp (blockOperator _ _ _ _) = _
    rw [← blockOperator_diag, blockOperator_comp]
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero,
      a.target_support, b.target_support, c.target_support, d.target_support]

end SupportedMap

/-- The degree-one and reverse degree-one maps of a two-term complex,
with their contraction equal to the specified scalar weight. -/
structure WeightedContraction (P Q : FiniteProjectorBundle.{u,v} B) (weight : B → ℂ) where
  forward : SupportedMap P Q
  backward : SupportedMap Q P
  left : ∀ b, (backward.map b).comp (forward.map b) = weight b • P.projection b
  right : ∀ b, (forward.map b).comp (backward.map b) = weight b • Q.projection b

namespace WeightedContraction

variable {P Q R S : FiniteProjectorBundle.{u,v} B} {φ ψ : B → ℂ}

def ofIso (e : Iso P Q) : WeightedContraction P Q (fun _ => 1) where
  forward := SupportedMap.ofIso e
  backward := SupportedMap.ofIso e.symm
  left b := by
    change (e.backward b).comp (e.forward b)=(1 : ℂ) • P.projection b
    rw [one_smul,e.left_inv]
  right b := by
    change (e.forward b).comp (e.backward b)=(1 : ℂ) • Q.projection b
    rw [one_smul,e.right_inv]

def symm (f : WeightedContraction P Q φ) : WeightedContraction Q P φ where
  forward := f.backward
  backward := f.forward
  left := f.right
  right := f.left

/-- The even-to-odd block of the graded tensor complex. -/
def tensorForward (f : WeightedContraction P Q φ) (g : WeightedContraction R S ψ) :
    SupportedMap ((P.tensor R).directSum (Q.tensor S))
      ((Q.tensor R).directSum (P.tensor S)) :=
  SupportedMap.block
    (f.forward.tensor (SupportedMap.identity R))
    (((SupportedMap.identity Q).tensor g.backward).neg)
    ((SupportedMap.identity P).tensor g.forward)
    (f.backward.tensor (SupportedMap.identity S))

/-- The odd-to-even block uses the same two actual complexes. -/
def tensorBackward (f : WeightedContraction P Q φ) (g : WeightedContraction R S ψ) :
    SupportedMap ((Q.tensor R).directSum (P.tensor S))
      ((P.tensor R).directSum (Q.tensor S)) :=
  SupportedMap.block
    (f.backward.tensor (SupportedMap.identity R))
    ((SupportedMap.identity P).tensor g.backward)
    (((SupportedMap.identity Q).tensor g.forward).neg)
    (f.forward.tensor (SupportedMap.identity S))

theorem tensor_left (f : WeightedContraction P Q φ) (g : WeightedContraction R S ψ)
    (h : ∀ b, φ b + ψ b = 1) (b : B) :
    ((tensorBackward f g).map b).comp ((tensorForward f g).map b) =
      ((P.tensor R).directSum (Q.tensor S)).projection b := by
  change (blockOperator (tensorOperator (f.backward.map b) (R.projection b))
    (tensorOperator (P.projection b) (g.backward.map b))
    (-(tensorOperator (Q.projection b) (g.forward.map b)))
    (tensorOperator (f.forward.map b) (S.projection b))).comp
    (blockOperator (tensorOperator (f.forward.map b) (R.projection b))
      (-(tensorOperator (Q.projection b) (g.backward.map b)))
      (tensorOperator (P.projection b) (g.forward.map b))
      (tensorOperator (f.backward.map b) (S.projection b))) =
    (tensorOperator (P.projection b) (R.projection b)).prodMap
      (tensorOperator (Q.projection b) (S.projection b))
  simp only [blockOperator_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
    neg_neg, tensorOperator_comp, projection_comp_self,
    f.left, f.right, g.left, g.right,
    f.forward.source_support, f.forward.target_support,
    f.backward.source_support, f.backward.target_support,
    g.forward.source_support, g.forward.target_support,
    g.backward.source_support, g.backward.target_support,
    tensorOperator_smul_left, tensorOperator_smul_right, neg_add_cancel, add_neg_cancel]
  have h' : ψ b + φ b = 1 := by rw [add_comm]; exact h b
  simp only [← add_smul, h b, h', one_smul, blockOperator_diag]

theorem tensor_right (f : WeightedContraction P Q φ) (g : WeightedContraction R S ψ)
    (h : ∀ b, φ b + ψ b = 1) (b : B) :
    ((tensorForward f g).map b).comp ((tensorBackward f g).map b) =
      ((Q.tensor R).directSum (P.tensor S)).projection b := by
  change (blockOperator (tensorOperator (f.forward.map b) (R.projection b))
      (-(tensorOperator (Q.projection b) (g.backward.map b)))
      (tensorOperator (P.projection b) (g.forward.map b))
      (tensorOperator (f.backward.map b) (S.projection b))).comp
    (blockOperator (tensorOperator (f.backward.map b) (R.projection b))
      (tensorOperator (P.projection b) (g.backward.map b))
      (-(tensorOperator (Q.projection b) (g.forward.map b)))
      (tensorOperator (f.forward.map b) (S.projection b))) =
    (tensorOperator (Q.projection b) (R.projection b)).prodMap
      (tensorOperator (P.projection b) (S.projection b))
  simp only [blockOperator_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
    neg_neg, tensorOperator_comp, projection_comp_self,
    f.left, f.right, g.left, g.right,
    f.forward.source_support, f.forward.target_support,
    f.backward.source_support, f.backward.target_support,
    g.forward.source_support, g.forward.target_support,
    g.backward.source_support, g.backward.target_support,
    tensorOperator_smul_left, tensorOperator_smul_right, neg_add_cancel, add_neg_cancel]
  have h' : ψ b + φ b = 1 := by rw [add_comm]; exact h b
  simp only [← add_smul, h b, h', one_smul, blockOperator_diag]

/-- The displayed even and odd bundles are actually isomorphic. No
homology, constant-rank or abstract cover multiplication premise is used. -/
def tensorIso (f : WeightedContraction P Q φ) (g : WeightedContraction R S ψ)
    (h : ∀ b, φ b + ψ b = 1) :
    Iso ((P.tensor R).directSum (Q.tensor S)) ((Q.tensor R).directSum (P.tensor S)) where
  forward := (tensorForward f g).map
  backward := (tensorBackward f g).map
  continuous_forward := (tensorForward f g).continuous_map
  continuous_backward := (tensorBackward f g).continuous_map
  left_inv := tensor_left f g h
  right_inv := tensor_right f g h
  source_support := (tensorForward f g).source_support
  target_support := (tensorBackward f g).source_support

/-- Consequently the product of the two actual virtual differences is
zero in the already constructed bundle K-ring. -/
theorem product_difference_eq_zero (f : WeightedContraction P Q φ)
    (g : WeightedContraction R S ψ) (h : ∀ b, φ b + ψ b = 1) :
    (kClass P - kClass Q) * (kClass R - kClass S) = 0 := by
  have he := kClass_iso (tensorIso f g h)
  simp only [kClass_directSum, kClass_tensor] at he
  calc
    (kClass P - kClass Q) * (kClass R - kClass S) =
      (kClass P * kClass R + kClass Q * kClass S) -
        (kClass Q * kClass R + kClass P * kClass S) := by ring
    _ = 0 := sub_eq_zero.mpr he

end WeightedContraction
end FiniteProjectorBundle
end CriticalEmbedding.SignedPencils.P02
