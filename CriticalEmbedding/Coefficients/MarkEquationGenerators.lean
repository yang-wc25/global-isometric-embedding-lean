import CriticalEmbedding.Coefficients.MarkTangentGenerators

/-!
# Restricted bilinear generators for the original mark equations

A fixed ambient bilinear form restricts to `L × W` at any mark. At a
chosen center its values on the projected ambient vectors and any
continuous local held frame detect the entire equation fiber. No
continuity of an arbitrarily chosen extension of a linear functional
on `W` is used. In particular the construction works on the whole mark
before removing exceptional parameter values.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Module GeneratedOrientationFrames IntegralOrientationCover
open Incidence.FundedGraph
open scoped Classical Topology

variable {n h w : ℕ} {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
  (K : AngularPolynomial.Torus (n/20) → Submodule ℝ V)
local notation "Mk" => ProjectiveMark (E := E) A
local notation "Line" => markLine (E := E) A
local notation "Eqn" => equationFiber (E := E) A K
local notation "Ambient" => (E →L[ℝ] (V →L[ℝ] ℝ))

structure HeldFrameAt (p : Mk) (w : ℕ) where
  vectors : ∀ k : Mk,Fin w → K k.val.1
  atCenter : Basis (Fin w) ℝ (K p.val.1)
  agrees : ∀ i,vectors p i=atCenter i
  continuousAt : ∀ i,ContinuousAt (fun k => (vectors k i : V)) p

def equationSection (k : Mk) (C : Ambient) : Eqn k where
  toFun l := (C l.val).toLinearMap.comp (K k.val.1).subtype
  map_add' l m := by ext v; simp
  map_smul' t l := by ext v; simp

theorem equationSection_surj (k : Mk) : Surjective (equationSection A K k) := by
  intro D
  obtain ⟨W,inv⟩ := (K k.val.1).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let c : E →ₗ[ℝ] (V →L[ℝ] ℝ) :=
    { toFun := fun l => ((D (projectedLine A k l)).comp W).toContinuousLinearMap
      map_add' := by intro l m; ext v; simp
      map_smul' := by intro t l; ext v; simp }
  refine ⟨c.toContinuousLinearMap,?_⟩
  apply LinearMap.ext
  intro l
  apply LinearMap.ext
  intro v
  change D (projectedLine A k l.val) (W v.val)=D l v
  have back : W v.val=v := LinearMap.congr_fun inv v
  rw [projectedLine_fix,back]

variable (b : Basis (Fin h) ℝ E)

def equationProbe (p : Mk) (T : HeldFrameAt A K p w) (k : Mk) : Eqn k →ₗ[ℝ] (Fin h → Fin w → ℝ) where
  toFun D := fun i j => D (projectedLine A k (b i)) (T.vectors k j)
  map_add' D F := by ext <;> rfl
  map_smul' t D := by ext <;> rfl

theorem equationProbe_faithful (p : Mk) (T : HeldFrameAt A K p w) :
    Injective (equationProbe A K b p T p) := by
  intro U D seen
  have same : U.comp (projectedLine A p)=D.comp (projectedLine A p) := by
    apply b.ext
    intro i
    apply T.atCenter.ext
    intro j
    have eq := congrArg (fun m : Fin h → Fin w → ℝ => m i j) seen
    change U (projectedLine A p (b i)) (T.vectors p j)=D (projectedLine A p (b i)) (T.vectors p j) at eq
    rwa [T.agrees] at eq
  apply LinearMap.ext
  intro l
  obtain ⟨v,rfl⟩ := projectedLine_surj A p l
  exact LinearMap.congr_fun same v

theorem equationProbe_continuous (p : Mk) (T : HeldFrameAt A K p w) (C : Ambient) :
    ContinuousAt (fun k => equationProbe A K b p T k (equationSection A K k C)) p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  change ContinuousAt (fun k : Mk => C (markProjector A k (b i)) (T.vectors k j : V)) p
  exact (C.continuous.continuousAt.comp
    ((markProjector_continuous (E := E) A).clm_apply (continuous_const (y := b i))).continuousAt).clm_apply (T.continuousAt j)

theorem equation_dimension (p : Mk) (T : HeldFrameAt A K p w) : Module.finrank ℝ (Eqn p)=w := by
  have dim : Module.finrank ℝ (K p.val.1)=w :=
    (Module.finrank_eq_card_basis T.atCenter).trans (Fintype.card_fin _)
  change Module.finrank ℝ (Line p →ₗ[ℝ] ((K p.val.1) →ₗ[ℝ] ℝ))=w
  rw [Module.finrank_linearMap,markLine_dimension,one_mul,Module.finrank_linearMap,Module.finrank_self,mul_one,dim]

variable (frames : ∀ p : Mk,HeldFrameAt A K p w)

def equationGenerators (J : Type*) [Fintype J] (card : Fintype.card J=w) :
    Family J Ambient (Fin h → Fin w → ℝ) (equationFiber (E := E) A K) where
  sectionAt := equationSection A K
  basisAt p := ⟨(Module.finBasis ℝ (Eqn p)).reindex
    (Fintype.equivOfCardEq ((Fintype.card_fin _).trans ((equation_dimension A K p (frames p)).trans card.symm)))⟩
  covers := equationSection_surj A K
  probes p := ⟨equationProbe A K b p (frames p),equationProbe_faithful A K b p (frames p),
    equationProbe_continuous A K b p (frames p)⟩

/-- The original `det D ⊗ (det TB)*` cover on all marks, including
marks lying above the future exceptional set. -/
def markOrientationAtlas (c : ℕ) (size : n/20+(h-1)+c=w) :
    @Atlas Mk Mk _ (fun p : Mk => markOrientation (E := E) A K (Fin (n/20+(h-1))) (Fin c) p)
      (fun p => AddSubgroup.toAddCommGroup
        (markOrientation (E := E) A K (Fin (n/20+(h-1))) (Fin c) p)) :=
  determinantAtlas (X := Mk) (ι := Fin (n/20+(h-1))) (κ := Fin c)
    (V := tangentFiber (E := E) A) (W := equationFiber (E := E) A K)
    (S := (Fin (n/20) → ℝ) × (E →L[ℝ] E)) (S' := Ambient)
    (E := (Fin (n/20) → ℝ) × (Fin h → Fin h → ℝ))
    (E' := Fin h → Fin w → ℝ)
    (tangentGenerators A b)
    (equationGenerators A K b frames (Fin (n/20+(h-1))⊕Fin c) (by simpa using size))

#print axioms equationSection_surj
#print axioms equationProbe_faithful
#print axioms equationProbe_continuous
#print axioms markOrientationAtlas

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
