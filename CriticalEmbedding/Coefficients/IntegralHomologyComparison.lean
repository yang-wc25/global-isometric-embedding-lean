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
  have onto : Surjective S.homologyπ := (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨c,rfl⟩ := onto h
  refine ⟨S.moduleCatCyclesIso.hom c,?_⟩
  have same : S.moduleCatCyclesIso.inv (S.moduleCatCyclesIso.hom c)=c :=
    congrArg (fun g : S.cycles ⟶ S.cycles => g c) S.moduleCatCyclesIso.hom_inv_id
  exact congrArg S.homologyπ same

theorem represented_opcycles (S : ShortComplex IntMod) (a : S.g.hom.ker) :
    S.homologyι (represented S a)=S.pOpcycles a.val := by
  have read : S.iCycles (S.moduleCatCyclesIso.inv a)=a.val :=
    congrArg (fun g : S.moduleCatLeftHomologyData.K ⟶ S.X₂ => g a)
      S.moduleCatCyclesIso_inv_iCycles
  calc
    _ = S.pOpcycles (S.iCycles (S.moduleCatCyclesIso.inv a)) :=
      congrArg (fun g : S.cycles ⟶ S.opcycles => g (S.moduleCatCyclesIso.inv a)) S.homology_π_ι
    _ = S.pOpcycles a.val := congrArg S.pOpcycles read

theorem represented_eq (S : ShortComplex IntMod) (a b : S.g.hom.ker) :
    represented S a=represented S b ↔ ∃ w : S.X₁,S.f w=a.val-b.val := by
  constructor
  · intro h
    have read := (represented_opcycles S a).symm.trans
      ((congrArg S.homologyι h).trans (represented_opcycles S b))
    exact (S.moduleCat_pOpcycles_eq_iff a.val b.val).mp read
  · intro h
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    exact (represented_opcycles S a).trans
      (((S.moduleCat_pOpcycles_eq_iff a.val b.val).mpr h).trans (represented_opcycles S b).symm)

theorem represented_zero (S : ShortComplex IntMod) : represented S 0=0 := by
  change S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom 0)=0
  simp only [map_zero]

theorem represented_eq_zero (S : ShortComplex IntMod) (a : S.g.hom.ker) :
    represented S a=0 ↔ ∃ w : S.X₁,S.f w=a.val := by
  rw [← represented_zero S,represented_eq]
  simp only [ZeroMemClass.coe_zero,sub_zero]

def movedCycle (f : S ⟶ T) (a : S.g.hom.ker) : T.g.hom.ker :=
  ⟨f.τ₂ a.val,by
    have h : T.g (f.τ₂ a.val)=f.τ₃ (S.g a.val) :=
      congrArg (fun F : S.X₂ ⟶ T.X₃ => F a.val) f.comm₂₃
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
  letI : IsIso (ShortComplex.homologyMap (chainArrow f k)) := h
  let e := ShortComplex.homologyMapIso (chainAt K k)
  let q := ShortComplex.homologyMapIso (chainAt L k)
  have hf : HomologicalComplex.homologyMap f k=
      e.hom ≫ ShortComplex.homologyMap (chainArrow f k) ≫ q.inv := by
    apply (cancel_mono q.hom).mp
    calc
      _ = e.hom ≫ ShortComplex.homologyMap (chainArrow f k) := chain_natural f k
      _ = _ := by simp only [Category.assoc,q.inv_hom_id,Category.comp_id]
  rw [hf]
  change IsIso ((ShortComplex.homologyMapIso (chainAt K k)).hom ≫
    ShortComplex.homologyMap (chainArrow f k) ≫ (ShortComplex.homologyMapIso (chainAt L k)).inv)
  infer_instance

#print axioms represented_eq
#print axioms isIso_of_representatives_and_fillings
#print axioms chain_isIso

end CriticalEmbedding.Coefficients.IntegralHomologyComparison
