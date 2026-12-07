import CriticalEmbedding.Coefficients.SignedCoinvariantChains

/-!
# Choosing relative fillings on the two orientation lifts

On a free double cover, choose a filling for one member of each orbit
of lifted singular simplices. The filling for the other lift is its
negative. The resulting operator is integral and descends to the
actual signed quotient of singular chains.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedSimplexFillings

open Set Function CategoryTheory
open SingularSubdivision.Realization SignedSingular
open scoped Classical

variable {X : TopCat.{0}} (τ : X ⟶ X) (square : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x)
  {k : ℕ}

include square in
theorem simplex_square (σ : Simplex X k) : post τ (post τ σ)=σ := by rw [post_comp,square,post_id]

include free in
theorem simplex_free (σ : Simplex X k) : post τ σ≠σ := by
  intro eq
  let u : SingularSubdivision.Domain k := .single (0 : Fin (k+1))
  let x := TopCat.toSSetObjEquiv X _ σ u
  apply free x
  have h := congrArg (fun s : Simplex X k => TopCat.toSSetObjEquiv X _ s u) eq
  change TopCat.toSSetObjEquiv X _ (post τ σ) u=TopCat.toSSetObjEquiv X _ σ u at h
  rw [post_map] at h
  exact h

def orbit (σ : Simplex X k) : Set (Simplex X k) := {σ,post τ σ}

theorem orbit_nonempty (σ : Simplex X k) : (orbit τ σ).Nonempty := ⟨σ,mem_insert _ _⟩

include square in
theorem orbit_same (σ : Simplex X k) : orbit τ (post τ σ)=orbit τ σ := by
  ext w
  simp only [orbit,Set.mem_insert_iff,Set.mem_singleton_iff,simplex_square τ square]
  exact or_comm

private def pick (s : {U : Set (Simplex X k) // U.Nonempty}) : Simplex X k := s.property.choose

def representative (σ : Simplex X k) : Simplex X k := pick ⟨orbit τ σ,orbit_nonempty τ σ⟩

include square in
theorem representative_same (σ : Simplex X k) : representative τ (post τ σ)=representative τ σ := by
  exact congrArg pick (Subtype.ext (orbit_same τ square σ))

theorem representative_cases (σ : Simplex X k) : representative τ σ=σ ∨ representative τ σ=post τ σ := by
  have h := (orbit_nonempty τ σ).choose_spec
  simpa only [representative,pick,orbit,Set.mem_insert_iff,Set.mem_singleton_iff] using h

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (d : A →ₗ[ℤ] B) (z : ChainGroup τ k →ₗ[ℤ] B)
  (fill : ∀ σ : Simplex X k,∃ a : A,d a=z (projection τ k (atom σ)))

def assigned (σ : Simplex X k) : A :=
  if representative τ σ=σ then (fill σ).choose else -(fill (post τ σ)).choose

include square free in
theorem assigned_neg (σ : Simplex X k) :
    assigned τ d z fill (post τ σ) = - assigned τ d z fill σ := by
  by_cases h : representative τ σ=σ
  · have ne : representative τ σ≠post τ σ := fun e => simplex_free τ free σ (e.symm.trans h)
    simp only [assigned,representative_same τ square,if_neg ne,if_pos h,simplex_square τ square]
  · have e := (representative_cases τ σ).resolve_left h
    simp only [assigned,representative_same τ square,if_neg h,if_pos e,neg_neg]

theorem assigned_boundary (σ : Simplex X k) :
    d (assigned τ d z fill σ)=z (projection τ k (atom σ)) := by
  by_cases h : representative τ σ=σ
  · simpa only [assigned,if_pos h] using (fill σ).choose_spec
  · rw [assigned,if_neg h,map_neg,(fill (post τ σ)).choose_spec,atom_deck_changes_sign,map_neg,neg_neg]

def onOrdinary : SingularChain X k →ₗ[ℤ] A :=
  Finsupp.linearCombination ℤ (assigned τ d z fill)

theorem ordinary_atom (σ : Simplex X k) :
    onOrdinary τ d z fill (atom σ)=assigned τ d z fill σ := by simp [onOrdinary,atom]

include square free in
theorem ordinary_odd (x : SingularChain X k) :
    onOrdinary τ d z fill (push τ k x)= -onOrdinary τ d z fill x := by
  let l := onOrdinary τ d z fill
  refine on_atoms (l.comp (push τ k)) (-l) ?_ x
  intro σ
  change l (push τ k (atom σ))= -(l (atom σ))
  rw [push_atom]
  exact (ordinary_atom τ d z fill _).trans
    ((assigned_neg τ square free d z fill σ).trans (congrArg Neg.neg (ordinary_atom τ d z fill σ)).symm)

include square free in
def lifted : ChainGroup τ k →ₗ[ℤ] A :=
  (SignedCoinvariant.relation (push τ k)).liftQ (onOrdinary τ d z fill) (by
    rintro _ ⟨x,rfl⟩
    change onOrdinary τ d z fill (push τ k x+x)=0
    rw [map_add,ordinary_odd τ square free d z fill x,neg_add_cancel])

theorem lifted_project (x : SingularChain X k) :
    lifted τ square free d z fill (projection τ k x)=onOrdinary τ d z fill x := rfl

theorem lifted_boundary (x : ChainGroup τ k) : d (lifted τ square free d z fill x)=z x := by
  obtain ⟨a,rfl⟩ := projection_surjective τ k x
  rw [lifted_project]
  refine on_atoms (d.comp (onOrdinary τ d z fill)) (z.comp (projection τ k)) ?_ a
  intro σ
  change d (onOrdinary τ d z fill (atom σ))=_
  rw [ordinary_atom]
  exact assigned_boundary τ d z fill σ

#print axioms simplex_free
#print axioms lifted_boundary

end CriticalEmbedding.Coefficients.SignedSimplexFillings
