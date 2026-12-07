import CriticalEmbedding.Coefficients.SupportedSingularPairs
import CriticalEmbedding.Coefficients.IntegralHomologyComparison

/-!
# Small chains for the actual relative pair

The subspace A need not be open. Subdivision is applied to an original
relative cycle or an original filling, and its prism stays in A whenever
its input does. This proves that the small relative chain complex of an
arbitrary open cover computes the actual integral relative homology.
The comparison is the original inclusion on every singular generator.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.RelativeSmallChains

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open SingularSubdivision.Realization SingularSubdivision.SmallChains TwoOpenExcision
open SingularChainComparison IntegralHomologyComparison

variable {X : TopCat.{0}} {J : Type*} {k : ℕ}

def dropped (U : J → Set X) (A : Set X) (k : ℕ) : Submodule ℤ (small X U k) :=
  (inside X A k).comap (small X U k).subtype

abbrev SmallGroup (U : J → Set X) (A : Set X) (k : ℕ) := small X U k ⧸ dropped U A k
abbrev FullGroup (A : Set X) (k : ℕ) := SingularChain X k ⧸ inside X A k

def smallProjection (U : J → Set X) (A : Set X) (k : ℕ) :
    small X U k →ₗ[ℤ] SmallGroup U A k := (dropped U A k).mkQ

def fullProjection (A : Set X) (k : ℕ) : SingularChain X k →ₗ[ℤ] FullGroup A k :=
  (inside X A k).mkQ

def subBoundary (U : J → Set X) (k : ℕ) : small X U (k+1) →ₗ[ℤ] small X U k :=
  ((differential X k).comp (small X U (k+1)).subtype).codRestrict _
    fun c => differential_small X U c.val c.property

def smallBoundary (U : J → Set X) (A : Set X) (k : ℕ) :
    SmallGroup U A (k+1) →ₗ[ℤ] SmallGroup U A k :=
  (dropped U A (k+1)).mapQ _ (subBoundary U k) fun _ h => differential_inside h

def fullBoundary (A : Set X) (k : ℕ) : FullGroup A (k+1) →ₗ[ℤ] FullGroup A k :=
  (inside X A (k+1)).mapQ _ (differential X k) fun _ h => differential_inside h

theorem smallBoundary_project (U : J → Set X) (A : Set X) (c : small X U (k+1)) :
    smallBoundary U A k (smallProjection U A (k+1) c)=
      smallProjection U A k (subBoundary U k c) := rfl

theorem fullBoundary_project (A : Set X) (c : SingularChain X (k+1)) :
    fullBoundary A k (fullProjection A (k+1) c)=fullProjection A k (differential X k c) := rfl

def smallComplex (U : J → Set X) (A : Set X) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (SmallGroup U A k))
    (fun k => ModuleCat.ofHom (smallBoundary U A k)) (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ q : SmallGroup U A (k+2), _
      intro q
      obtain ⟨c,rfl⟩ := (dropped U A (k+2)).mkQ_surjective q
      change smallBoundary U A k (smallBoundary U A (k+1) (smallProjection U A (k+2) c))=0
      rw [smallBoundary_project,smallBoundary_project]
      have h : subBoundary U k (subBoundary U (k+1) c)=0 :=
        Subtype.ext (differential_squared X k c.val)
      rw [h,map_zero])

def fullComplex (A : Set X) : ChainComplex IntMod ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (FullGroup A k))
    (fun k => ModuleCat.ofHom (fullBoundary A k)) (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ q : FullGroup A (k+2), _
      intro q
      obtain ⟨c,rfl⟩ := (inside X A (k+2)).mkQ_surjective q
      change fullBoundary A k (fullBoundary A (k+1) (fullProjection A (k+2) c))=0
      rw [fullBoundary_project,fullBoundary_project,differential_squared,map_zero])

theorem smallComplex_d (U : J → Set X) (A : Set X) (k : ℕ) :
    (smallComplex U A).d (k+1) k=ModuleCat.ofHom (smallBoundary U A k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (SmallGroup U A j))
    (fun j : ℕ => ModuleCat.ofHom (smallBoundary U A j)) k

theorem fullComplex_d (A : Set X) (k : ℕ) :
    (fullComplex A).d (k+1) k=ModuleCat.ofHom (fullBoundary A k) :=
  ChainComplex.of_d (fun j : ℕ => ModuleCat.of ℤ (FullGroup A j))
    (fun j : ℕ => ModuleCat.ofHom (fullBoundary A j)) k

theorem full_d_apply (A : Set X) (k : ℕ) (q : FullGroup A (k+1)) :
    (fullComplex A).d (k+1) k q=fullBoundary A k q :=
  congrArg (fun g : (fullComplex A).X (k+1) ⟶ (fullComplex A).X k => g q) (fullComplex_d A k)

theorem small_d_apply (U : J → Set X) (A : Set X) (k : ℕ) (q : SmallGroup U A (k+1)) :
    (smallComplex U A).d (k+1) k q=smallBoundary U A k q :=
  congrArg (fun g : (smallComplex U A).X (k+1) ⟶ (smallComplex U A).X k => g q)
    (smallComplex_d U A k)

def includeGroup (U : J → Set X) (A : Set X) (k : ℕ) :
    SmallGroup U A k →ₗ[ℤ] FullGroup A k :=
  (dropped U A k).mapQ _ (small X U k).subtype fun _ h => h

theorem includeGroup_project (U : J → Set X) (A : Set X) (c : small X U k) :
    includeGroup U A k (smallProjection U A k c)=fullProjection A k c.val := rfl

def inclusion (U : J → Set X) (A : Set X) : smallComplex U A ⟶ fullComplex A :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (includeGroup U A k)) (fun k => by
    rw [smallComplex_d,fullComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ q : SmallGroup U A (k+1), _
    intro q
    obtain ⟨c,rfl⟩ := (dropped U A (k+1)).mkQ_surjective q
    rfl)

theorem outgoing_small (U : J → Set X) (c : small X U k) :
    outgoing X k c.val∈small X U (k-1) := by
  cases k with
  | zero => exact (small X U 0).zero_mem
  | succ k => exact differential_small X U c.val c.property

theorem full_d_project (A : Set X) (k : ℕ) (c : SingularChain X k) :
    (fullComplex A).d k (k-1) (fullProjection A k c)=
      fullProjection A (k-1) (outgoing X k c) := by
  cases k with
  | zero =>
    rw [(fullComplex A).shape 0 0 (by decide)]
    change 0=fullProjection A 0 0
    exact (map_zero _).symm
  | succ k =>
    exact full_d_apply A k (fullProjection A (k+1) c)

theorem small_d_project (U : J → Set X) (A : Set X) (k : ℕ) (c : small X U k) :
    (smallComplex U A).d k (k-1) (smallProjection U A k c)=
      smallProjection U A (k-1) ⟨outgoing X k c.val,outgoing_small U c⟩ := by
  cases k with
  | zero =>
    rw [(smallComplex U A).shape 0 0 (by decide)]
    change 0=smallProjection U A 0 0
    exact (map_zero _).symm
  | succ k =>
    exact small_d_apply U A k (smallProjection U A (k+1) c)

theorem full_cycle_iff (A : Set X) (k : ℕ) (c : SingularChain X k) :
    (fullComplex A).d k (k-1) (fullProjection A k c)=0 ↔ outgoing X k c∈inside X A (k-1) := by
  rw [full_d_project]
  exact Submodule.Quotient.mk_eq_zero _

theorem small_cycle_iff (U : J → Set X) (A : Set X) (k : ℕ) (c : small X U k) :
    (smallComplex U A).d k (k-1) (smallProjection U A k c)=0 ↔ outgoing X k c.val∈inside X A (k-1) := by
  rw [small_d_project]
  change (dropped U A (k-1)).mkQ ⟨outgoing X k c.val,outgoing_small U c⟩=0 ↔
    (⟨outgoing X k c.val,outgoing_small U c⟩ : small X U (k-1))∈dropped U A (k-1)
  exact Submodule.Quotient.mk_eq_zero (dropped U A (k-1))

/-- The representative and its homotopy are obtained from the original
cycle. No hypothesis that A is open is used. -/
theorem relative_representative (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j)
    (c : SingularChain X k) (dc : outgoing X k c∈inside X A (k-1)) :
    ∃ s∈small X U k,outgoing X k s∈inside X A (k-1) ∧
      ∃ b : SingularChain X (k+1),c-s-differential X k b∈inside X A k := by
  obtain ⟨N,hN⟩ := small_at_common_depth X U hU cover c
  refine ⟨refineChain X N k c,hN N le_rfl,?_,deformation X N k c,?_⟩
  · rw [outgoing_refine]
    exact refine_inside N dc
  · have e : c-refineChain X N k c-differential X k (deformation X N k c)=correction X N k c := by
      calc
        c-refineChain X N k c-differential X k (deformation X N k c)=
            (refineChain X N k c+differential X k (deformation X N k c)+correction X N k c)-
              refineChain X N k c-differential X k (deformation X N k c) :=
          congrArg (fun q => q-refineChain X N k c-differential X k (deformation X N k c))
            (decomposition X N k c)
        _ = _ := by abel
    rw [e]
    exact correction_inside N dc

/-- A genuine ambient relative filling can be made small. The only
error is still an original chain in A. -/
theorem relative_filling (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j)
    (c : SingularChain X k) (hc : c∈small X U k)
    (dc : outgoing X k c∈inside X A (k-1)) (b : SingularChain X (k+1))
    (hb : differential X k b-c∈inside X A k) :
    ∃ a∈small X U (k+1),differential X k a-c∈inside X A k := by
  obtain ⟨N,hN⟩ := small_at_common_depth X U hU cover b
  let a := refineChain X N (k+1) b+deformation X N k c
  refine ⟨a,(small X U (k+1)).add_mem (hN N le_rfl) (deformation_small X U N k c hc),?_⟩
  have e : differential X k a-c=refineChain X N k (differential X k b-c)-correction X N k c := by
    dsimp [a]
    rw [map_add,refineChain_boundary,map_sub]
    calc
      refineChain X N k (differential X k b)+differential X k (deformation X N k c)-c=
          refineChain X N k (differential X k b)+differential X k (deformation X N k c)-
            (refineChain X N k c+differential X k (deformation X N k c)+correction X N k c) :=
        congrArg (fun q => refineChain X N k (differential X k b)+
          differential X k (deformation X N k c)-q) (decomposition X N k c)
      _ = _ := by abel
  rw [e]
  exact (inside X A k).sub_mem (refine_inside N hb) (correction_inside N dc)

def smallCycle (U : J → Set X) (A : Set X) (k : ℕ)
    (c : small X U k) (dc : outgoing X k c.val∈inside X A (k-1)) :
    ((smallComplex U A).sc' (k+1) k (k-1)).g.hom.ker :=
  ⟨smallProjection U A k c,(small_cycle_iff U A k c).mpr dc⟩

/-- This is the map on library homology induced by the original small
relative inclusion, including degree zero and empty spaces. -/
theorem inclusion_homology_isIso (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (k : ℕ) :
    IsIso (homologyMap (inclusion U A) k) := by
  apply chain_isIso (inclusion U A) k
  apply isIso_of_representatives_and_fillings (chainArrow (inclusion U A) k)
  · intro y
    let y₀ : FullGroup A k := y.val
    obtain ⟨c,hc⟩ := (inside X A k).mkQ_surjective y₀
    have dc : outgoing X k c∈inside X A (k-1) := (full_cycle_iff A k c).mp (by
      calc
        (fullComplex A).d k (k-1) (fullProjection A k c)=(fullComplex A).d k (k-1) y₀ :=
          congrArg ((fullComplex A).d k (k-1)) hc
        _ = 0 := y.property)
    obtain ⟨s,hs,ds,b,hb⟩ := relative_representative U A hU cover c dc
    refine ⟨smallCycle U A k ⟨s,hs⟩ ds,fullProjection A (k+1) b,?_⟩
    change (fullComplex A).d (k+1) k (fullProjection A (k+1) b)=
      y₀-fullProjection A k s
    apply (full_d_apply A k (fullProjection A (k+1) b)).trans
    change fullProjection A k (differential X k b)=y₀-fullProjection A k s
    calc
      fullProjection A k (differential X k b)=fullProjection A k (c-s) := by
        apply (Submodule.Quotient.eq _).mpr
        have h := (inside X A k).neg_mem hb
        convert h using 1 <;> abel
      _ = y₀-fullProjection A k s := by rw [map_sub]; exact congrArg (fun q => q-fullProjection A k s) hc
  · intro x hx
    let x₀ : SmallGroup U A k := x.val
    obtain ⟨c,hc⟩ := (dropped U A k).mkQ_surjective x₀
    have dc : outgoing X k c.val∈inside X A (k-1) := (small_cycle_iff U A k c).mp (by
      calc
        (smallComplex U A).d k (k-1) (smallProjection U A k c)=(smallComplex U A).d k (k-1) x₀ :=
          congrArg ((smallComplex U A).d k (k-1)) hc
        _ = 0 := x.property)
    obtain ⟨bq,hbq⟩ := hx
    let b₀ : FullGroup A (k+1) := bq
    have hb₀ : (fullComplex A).d (k+1) k b₀=includeGroup U A k x₀ := hbq
    obtain ⟨b,hb⟩ := (inside X A (k+1)).mkQ_surjective b₀
    have e : fullProjection A k (differential X k b)=fullProjection A k c.val := by
      calc
        fullProjection A k (differential X k b)=fullBoundary A k b₀ := congrArg (fullBoundary A k) hb
        _ = includeGroup U A k x₀ := (full_d_apply A k b₀).symm.trans hb₀
        _ = includeGroup U A k (smallProjection U A k c) := congrArg (includeGroup U A k) hc.symm
        _ = fullProjection A k c.val := rfl
    have err : differential X k b-c.val∈inside X A k := (Submodule.Quotient.eq _).mp e
    obtain ⟨a,ha,ea⟩ := relative_filling U A hU cover c.val c.property dc b err
    refine ⟨smallProjection U A (k+1) ⟨a,ha⟩,?_⟩
    change (smallComplex U A).d (k+1) k (smallProjection U A (k+1) ⟨a,ha⟩)=x₀
    have member : subBoundary U k ⟨a,ha⟩-c∈dropped U A k := ea
    have eqc : smallProjection U A k (subBoundary U k ⟨a,ha⟩)=
        smallProjection U A k c := (Submodule.Quotient.eq (dropped U A k)).mpr member
    have fill : smallBoundary U A k (smallProjection U A (k+1) ⟨a,ha⟩)=x₀ :=
      eqc.trans hc
    exact (small_d_apply U A k _).trans fill

def smallHomologyIso (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (k : ℕ) :
    (smallComplex U A).homology k ≅ (fullComplex A).homology k := by
  letI := inclusion_homology_isIso U A hU cover k
  exact asIso (homologyMap (inclusion U A) k)

/-- The ambient singular complex maps to the relative quotient by the
literal quotient of integral chains in each degree. -/
def fullChainProjection (A : Set X) : complex X ⟶ fullComplex A :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom (fullProjection A k)) (fun k => by
    rw [complex_d,fullComplex_d]
    rfl)

theorem fullChain_condition (A : Set X) :
    mapComplex (SupportedSingular.embed A) ≫ fullChainProjection A=0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ c : SingularChain (TopCat.of A) k, _
  intro c
  change fullProjection A k (SignedSingular.push (SupportedSingular.embed A) k c)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change SignedSingular.push (SupportedSingular.embed A) k c∈inside X A k
  rw [← SupportedSingular.range_push A k]
  exact ⟨c,rfl⟩

def fullCofork (A : Set X) : CokernelCofork (mapComplex (SupportedSingular.embed A)) :=
  CokernelCofork.ofπ (fullChainProjection A) (fullChain_condition A)

def fullIsColimit (A : Set X) : IsColimit (fullCofork A) :=
  HomologicalComplex.isColimitOfEval _ _ fun k =>
    (CokernelCofork.isColimitMapCoconeEquiv (fullCofork A) (HomologicalComplex.eval _ _ k)).symm
      (ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom (SignedSingular.push (SupportedSingular.embed A) k))
        (ModuleCat.ofHom (fullProjection A k))
        (LinearMap.exact_iff.mpr (by
          change (inside X A k).mkQ.ker=(SignedSingular.push (SupportedSingular.embed A) k).range
          rw [Submodule.ker_mkQ,SupportedSingular.range_push])) (inside X A k).mkQ_surjective)

/-- Identification with the original library complex of (X,A), rather
than a replacement pair on the subtype univ. -/
def nativeIso (A : Set X) : nativeRelative (TopPair.ofSubset A) ≅ fullComplex A :=
  (relativeIso (TopPair.ofSubset A)).symm ≪≫
    (cokernelIsCokernel (mapComplex (SupportedSingular.embed A))).coconePointUniqueUpToIso (fullIsColimit A)

def originalSmallHomologyIso (U : J → Set X) (A : Set X)
    (hU : ∀ j,IsOpen (U j)) (cover : ∀ x,∃ j,x∈U j) (k : ℕ) :
    (smallComplex U A).homology k ≅ (LocalRelativeHomology.integral k).obj (TopPair.ofSubset A) :=
  smallHomologyIso U A hU cover k ≪≫
    ((HomologicalComplex.homologyFunctor IntMod _ k).mapIso (nativeIso A)).symm

/-- Cover refinement commutes with the actual full relative inclusion. -/
def refineCover {K : Type*} (U : J → Set X) (V : K → Set X) (A : Set X)
    (h : ∀ k,small X U k ≤ small X V k) : smallComplex U A ⟶ smallComplex V A :=
  ChainComplex.ofHom (fun k => ModuleCat.ofHom
    ((dropped U A k).mapQ _ (Submodule.inclusion (h k)) (fun _ ha => ha))) (fun k => by
      rw [smallComplex_d,smallComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ q : SmallGroup U A (k+1), _
      intro q
      obtain ⟨c,rfl⟩ := (dropped U A (k+1)).mkQ_surjective q
      rfl)

theorem refineCover_inclusion {K : Type*} (U : J → Set X) (V : K → Set X) (A : Set X)
    (h : ∀ k,small X U k ≤ small X V k) :
    refineCover U V A h ≫ inclusion V A=inclusion U A := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ q : SmallGroup U A k, _
  intro q
  obtain ⟨c,rfl⟩ := (dropped U A k).mkQ_surjective q
  rfl

theorem refineCover_homology_isIso {K : Type*} (U : J → Set X) (V : K → Set X) (A : Set X)
    (h : ∀ k,small X U k ≤ small X V k)
    (hU : ∀ j,IsOpen (U j)) (coverU : ∀ x,∃ j,x∈U j)
    (hV : ∀ j,IsOpen (V j)) (coverV : ∀ x,∃ j,x∈V j) (k : ℕ) :
    IsIso (homologyMap (refineCover U V A h) k) := by
  let e := smallHomologyIso U A hU coverU k
  let f := smallHomologyIso V A hV coverV k
  have hh : homologyMap (refineCover U V A h) k=e.hom ≫ f.inv := by
    apply (cancel_mono f.hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    change homologyMap _ k ≫ homologyMap _ k=homologyMap _ k
    rw [← homologyMap_comp,refineCover_inclusion]
  rw [hh]
  infer_instance

#print axioms relative_representative
#print axioms relative_filling
#print axioms inclusion_homology_isIso
#print axioms nativeIso
#print axioms originalSmallHomologyIso
#print axioms refineCover_homology_isIso

end CriticalEmbedding.Coefficients.RelativeSmallChains
