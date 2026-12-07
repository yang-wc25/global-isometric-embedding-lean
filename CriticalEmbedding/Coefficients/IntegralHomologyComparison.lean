import CriticalEmbedding.Coefficients.RelativeExcisionNaturality
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Homology comparison from actual cycle representatives and fillings

The criteria use cycles and boundaries in the original module complexes.
They identify the library homology map itself as an isomorphism; no
choice of generators or exactness of a coefficient functor is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.IntegralHomologyComparison

open CategoryTheory CategoryTheory.Limits Function
open SingularChainComparison RelativeExcision

variable {S T : ShortComplex IntMod}

theorem represented_surjective (S : ShortComplex IntMod) : Surjective (represented S) := by
  intro h
  obtain ⟨c,hc⟩ := S.moduleCatToCycles.range.mkQ_surjective (S.moduleCatHomologyIso.hom h)
  refine ⟨c,?_⟩
  rw [represented_quotient,hc]
  change (S.moduleCatHomologyIso.hom ≫ S.moduleCatHomologyIso.inv) h=h
  rw [Iso.hom_inv_id]
  rfl

theorem represented_eq (S : ShortComplex IntMod) (a b : S.g.hom.ker) :
    represented S a=represented S b ↔ ∃ w : S.X₁,S.f w=a.val-b.val := by
  rw [represented_quotient,represented_quotient]
  have inj : Injective S.moduleCatHomologyIso.inv :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [inj.eq_iff]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (Submodule.Quotient.eq _).mp h
    exact ⟨w,congrArg Subtype.val hw⟩
  · rintro ⟨w,hw⟩
    exact (Submodule.Quotient.eq _).mpr ⟨w,Subtype.ext hw⟩

theorem represented_zero (S : ShortComplex IntMod) : represented S 0=0 := by
  rw [represented_quotient]
  exact map_zero S.moduleCatHomologyIso.inv

theorem represented_eq_zero (S : ShortComplex IntMod) (a : S.g.hom.ker) :
    represented S a=0 ↔ ∃ w : S.X₁,S.f w=a.val := by
  rw [← represented_zero S,represented_eq]
  simp only [ZeroMemClass.coe_zero,sub_zero]

def movedCycle (f : S ⟶ T) (a : S.g.hom.ker) : T.g.hom.ker :=
  ⟨f.τ₂ a.val,by
    have h : T.g (f.τ₂ a.val)=f.τ₃ (S.g a.val) :=
      congrArg (fun F : S.X₂ ⟶ T.X₃ => F a.val) f.comm₂₃.symm
    change T.g (f.τ₂ a.val)=0
    rw [h,a.property,map_zero]⟩

theorem represented_move (f : S ⟶ T) (a : S.g.hom.ker) :
    ShortComplex.homologyMap f (represented S a)=represented T (movedCycle f a) :=
  represented_natural f a (movedCycle f a) rfl

/-- Surjectivity is paid by genuine target boundaries between each
target cycle and the image of a genuine source cycle. -/
theorem surjective_of_representatives (f : S ⟶ T)
    (H : ∀ y : T.g.hom.ker,∃ x : S.g.hom.ker,∃ b : T.X₁,T.f b=y.val-f.τ₂ x.val) :
    Surjective (ShortComplex.homologyMap f) := by
  intro y
  obtain ⟨c,rfl⟩ := represented_surjective T y
  obtain ⟨x,b,hb⟩ := H c
  refine ⟨represented S x,?_⟩
  rw [represented_move]
  exact ((represented_eq T c (movedCycle f x)).mpr ⟨b,hb⟩).symm

/-- Injectivity is paid by genuine source fillings of cycles whose
images bound. It does not require an ordinary lift to remain a cycle. -/
theorem injective_of_fillings (f : S ⟶ T)
    (H : ∀ x : S.g.hom.ker,(∃ b : T.X₁,T.f b=f.τ₂ x.val) →
      ∃ a : S.X₁,S.f a=x.val) : Injective (ShortComplex.homologyMap f) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  change ShortComplex.homologyMap f z=0 at hz
  obtain ⟨x,rfl⟩ := represented_surjective S z
  rw [represented_move,represented_eq_zero] at hz
  exact (Submodule.mem_bot ℤ).mpr ((represented_eq_zero S x).mpr (H x hz))

theorem isIso_of_representatives_and_fillings (f : S ⟶ T)
    (representatives : ∀ y : T.g.hom.ker,∃ x : S.g.hom.ker,∃ b : T.X₁,
      T.f b=y.val-f.τ₂ x.val)
    (fillings : ∀ x : S.g.hom.ker,(∃ b : T.X₁,T.f b=f.τ₂ x.val) →
      ∃ a : S.X₁,S.f a=x.val) : IsIso (ShortComplex.homologyMap f) := by
  letI : Mono (ShortComplex.homologyMap f) :=
    (ModuleCat.mono_iff_injective _).mpr (injective_of_fillings f fillings)
  letI : Epi (ShortComplex.homologyMap f) :=
    (ModuleCat.epi_iff_surjective _).mpr (surjective_of_representatives f representatives)
  apply isIso_of_mono_of_epi

/-- Change to the three literal degrees used in a chain argument. -/
def chainAt (K : ChainComplex IntMod ℕ) (k : ℕ) : K.sc k ≅ K.sc' (k+1) k (k-1) :=
  K.isoSc' (k+1) k (k-1) (ChainComplex.prev ℕ k) (SupportedRelativeHomology.next_degree k)

def chainArrow {K L : ChainComplex IntMod ℕ} (f : K ⟶ L) (k : ℕ) :
    K.sc' (k+1) k (k-1) ⟶ L.sc' (k+1) k (k-1) :=
  (chainAt K k).inv ≫ (HomologicalComplex.shortComplexFunctor IntMod _ k).map f ≫
    (chainAt L k).hom

theorem chainArrow_middle {K L : ChainComplex IntMod ℕ} (f : K ⟶ L) (k : ℕ) :
    (chainArrow f k).τ₂=f.f k := rfl

theorem chain_natural {K L : ChainComplex IntMod ℕ} (f : K ⟶ L) (k : ℕ) :
    HomologicalComplex.homologyMap f k ≫ ShortComplex.homologyMap (chainAt L k).hom=
      ShortComplex.homologyMap (chainAt K k).hom ≫ ShortComplex.homologyMap (chainArrow f k) := by
  change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _=
    ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
  rw [← ShortComplex.homologyMap_comp,← ShortComplex.homologyMap_comp]
  simp [chainArrow]

theorem chain_isIso {K L : ChainComplex IntMod ℕ} (f : K ⟶ L) (k : ℕ)
    (h : IsIso (ShortComplex.homologyMap (chainArrow f k))) :
    IsIso (HomologicalComplex.homologyMap f k) := by
  letI := h
  let e := ShortComplex.homologyMapIso (chainAt K k)
  let q := ShortComplex.homologyMapIso (chainAt L k)
  have hf : HomologicalComplex.homologyMap f k=
      e.hom ≫ ShortComplex.homologyMap (chainArrow f k) ≫ q.inv := by
    apply (cancel_mono q.hom).mp
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using chain_natural f k
  rw [hf]
  infer_instance

#print axioms represented_eq
#print axioms isIso_of_representatives_and_fillings
#print axioms chain_isIso

end CriticalEmbedding.Coefficients.IntegralHomologyComparison
