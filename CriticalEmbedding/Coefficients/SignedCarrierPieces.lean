import CriticalEmbedding.Coefficients.NestedThomEvaluation

/-! The deck map fixes the entire flag. Reading one flag commutes
with that map before passing to its signed coinvariants, and recovers
the original first-room chain after inserting it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.NestedCarrierResolution
open CategoryTheory Function Set NestedNormalFlags SignedSingular SupportedSingular
open SingularSubdivision.Realization SingularSubdivision.SmallChains
open NestedThomEvaluation
open scoped Classical Simplicial BigOperators

variable {X M : TopCat.{0}} (τ : X ⟶ X) {I : Type} [Preorder I] (N : I →o Carrier τ M) {r k : ℕ}

private theorem mapsAgreeOnLabels {B : Type*} [AddCommGroup B] [Module ℤ B] (f g : Raw τ N r k →ₗ[ℤ] B)
    (h : ∀ (v : Flag I r) (z : SingularChain (SheetAt τ N v) k),
      f (attach τ N v k z)=g (attach τ N v k z)) : f=g := by
  apply Finsupp.lhom_ext
  intro s a
  have ha : Finsupp.single s a=a • gen τ N s := by simp [gen,Finsupp.smul_single]
  rw [ha,map_zsmul,map_zsmul,← attach_lift τ N s,h]

private def rawReadValue (v : Flag I r) (s : Atom τ N r k) : SingularChain (SheetAt τ N v) k :=
  if e : s.labels=v then atom (liftSimplex _ s.simplex (show
    range (TopCat.toSSetObjEquiv X _ s.simplex)⊆(N (v 0)).val.1 from e ▸ s.fits)) else 0

def rawRead (v : Flag I r) (k : ℕ) : Raw τ N r k →ₗ[ℤ] SingularChain (SheetAt τ N v) k :=
  Finsupp.linearCombination ℤ (rawReadValue τ N v)

theorem rawRead_self (v : Flag I r) (z : SingularChain (SheetAt τ N v) k) :
    rawRead τ N v k (attach τ N v k z)=z := by
  refine on_atoms ((rawRead τ N v k).comp (attach τ N v k)) LinearMap.id ?_ z
  intro σ
  rw [LinearMap.comp_apply,attach_atom]
  simp only [rawRead,gen,Finsupp.linearCombination_single,one_smul,rawReadValue,
    dif_pos (show (labelAtom τ N v σ).labels=v from rfl),LinearMap.id_apply]
  exact congrArg atom (lift_label τ N v σ)

theorem rawRead_other {u v : Flag I r} (ne : u≠v) (z : SingularChain (SheetAt τ N u) k) :
    rawRead τ N v k (attach τ N u k z)=0 := by
  refine on_atoms ((rawRead τ N v k).comp (attach τ N u k)) 0 ?_ z
  intro σ
  rw [LinearMap.comp_apply,attach_atom]
  simp only [rawRead,gen,Finsupp.linearCombination_single,one_smul,rawReadValue,
    dif_neg (show (labelAtom τ N u σ).labels≠v from ne),LinearMap.zero_apply]

theorem rawRead_flip (v : Flag I r) (z : Raw τ N r k) :
    rawRead τ N v k (NestedCarrierResolution.flip τ N r k z)=
      push (sideDeck τ N v) k (rawRead τ N v k z) := by
  let f := (rawRead τ N v k).comp (NestedCarrierResolution.flip τ N r k)
  let g := (push (sideDeck τ N v) k).comp (rawRead τ N v k)
  have eq : f=g := by
    apply mapsAgreeOnLabels
    intro u q
    simp only [f,g,LinearMap.comp_apply,attach_flip]
    by_cases e : u=v
    · subst u
      rw [rawRead_self,rawRead_self]
    · rw [rawRead_other τ N e,rawRead_other τ N e,map_zero]
  exact DFunLike.congr_fun eq z

def signedRead (v : Flag I r) (k : ℕ) : Signed τ N r k →ₗ[ℤ] ChainGroup (sideDeck τ N v) k :=
  SignedCoinvariant.descend _ _ (rawRead τ N v k) (rawRead_flip τ N v)

theorem signedRead_self (v : Flag I r) (q : ChainGroup (sideDeck τ N v) k) :
    signedRead τ N v k (signedAttach τ N v k q)=q := by
  obtain ⟨z,rfl⟩ := projection_surjective _ _ q
  exact congrArg (projection (sideDeck τ N v) k) (rawRead_self τ N v z)

theorem signedRead_other {u v : Flag I r} (ne : u≠v) (q : ChainGroup (sideDeck τ N u) k) :
    signedRead τ N v k (signedAttach τ N u k q)=0 := by
  obtain ⟨z,rfl⟩ := projection_surjective _ _ q
  exact (congrArg (projection (sideDeck τ N v) k) (rawRead_other τ N ne z)).trans (map_zero _)

theorem signed_finite_pieces (q : Signed τ N r k) :
    ∃ S : Finset (Flag I r),(∑ v∈S,signedAttach τ N v k (signedRead τ N v k q))=q := by
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  let S := z.support.image (fun s => s.labels)
  let L := ∑ v∈S,(signedAttach τ N v k).comp (signedRead τ N v k)
  have h : z∈((L-LinearMap.id).comp (project τ N r k)).ker := by
    refine map_supported (↑z.support : Set (Atom τ N r k)) _ LinearMap.id ?_ z (Finsupp.mem_supported_support ℤ z)
    intro s hs
    change L (project τ N r k (gen τ N s))-project τ N r k (gen τ N s)=0
    apply sub_eq_zero.mpr
    let a := projection (sideDeck τ N s.labels) k (atom (liftAtom τ N s))
    have e : signedAttach τ N s.labels k a=project τ N r k (gen τ N s) := by
      change project τ N r k (attach τ N s.labels k (atom (liftAtom τ N s)))=_
      rw [attach_lift]
    rw [←e]
    simp only [L,LinearMap.sum_apply,LinearMap.comp_apply]
    rw [Finset.sum_eq_single_of_mem s.labels (Finset.mem_image.mpr ⟨s,hs,rfl⟩)]
    · rw [signedRead_self]
    · intro u hu neq
      rw [signedRead_other τ N (Ne.symm neq),map_zero]
  have hz : L (project τ N r k z)=project τ N r k z := sub_eq_zero.mp h
  exact ⟨S,by simpa only [L,LinearMap.sum_apply,LinearMap.comp_apply] using hz⟩

theorem signedRead_vertical (v : Flag I r) (q : Signed τ N r (k+1)) :
    signedRead τ N v k (verticalD τ N r k q)=SignedSingular.boundary (sideDeck τ N v) k (signedRead τ N v (k+1) q) := by
  obtain ⟨a,rfl⟩ := SignedCoinvariant.project_surjective _ q
  let p := project τ N r (k+1)
  let A := ((signedRead τ N v k).comp (verticalD τ N r k)).comp p
  let B := ((SignedSingular.boundary (sideDeck τ N v) k).comp (signedRead τ N v (k+1))).comp p
  have e : A = B := by
    apply mapsAgreeOnLabels
    intro u z
    let w := projection (sideDeck τ N u) (k+1) z
    change signedRead τ N v k (verticalD τ N r k (signedAttach τ N u (k+1) w)) =
      SignedSingular.boundary (sideDeck τ N v) k (signedRead τ N v (k+1) (signedAttach τ N u (k+1) w))
    rw [signedAttach_boundary]
    by_cases h : u=v
    · subst u
      rw [signedRead_self,signedRead_self]
    · rw [signedRead_other τ N h,signedRead_other τ N h,map_zero]
  exact DFunLike.congr_fun e a

end CriticalEmbedding.Coefficients.NestedCarrierResolution
