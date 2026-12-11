import CriticalEmbedding.Coefficients.FiniteNormalChainCarriers

/-!
# Higher signed fillings on an original normal rectangle

A coherent boundary of parameter comparisons of degree above the normal
dimension already has a specified alternating sum on the base faces.
Its discrepancy is a relative cycle in the same parameter rectangle.
The construction fills every lifted simplex there, with one choice per
orientation orbit and the previously fixed filling on all its faces.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.HigherNormalChainFillings

open Set Function CategoryTheory CategoryTheory.Limits Filter
open SignedNormalChainComparison SingularChainComparison SignedSingular SingularSubdivision.Realization
open NormalChains ResidualHomologyPatch ResidualPatchOrientation FlagStarRows.ClosedIncidence
open scoped Classical

variable {X : TopCat.{0}} (τ : X ⟶ X) (P : TopPair.{0}) (d : ℕ) (sign : ℤ)

/-- The sign records the degree of the boundary already specified by
the chosen faces of the higher comparison. -/
structure ClosedFamily where
  value : (k : ℕ) → ChainGroup τ k →ₗ[ℤ] (relative P).X (d+k)
  at_zero : ∀ x,(relative P).d d (d-1) (value 0 x)=0
  at_succ : ∀ k x,(relative P).d (d+k+1) (d+k) (value (k+1) x)=
    sign • value k (SignedSingular.boundary τ k x)

variable {τ P d sign} (A : ClosedFamily τ P d sign)

structure Filling where
  term : (k : ℕ) → ChainGroup τ k →ₗ[ℤ] (relative P).X (d+k+1)
  at_zero : ∀ x,(relative P).d (d+1) d (term 0 x)=A.value 0 x
  at_succ : ∀ k x,(relative P).d (d+k+2) (d+k+1) (term (k+1) x)=
    A.value (k+1) x-sign • term k (SignedSingular.boundary τ k x)

private structure Stage (k : ℕ) where
  term : ChainGroup τ k →ₗ[ℤ] (relative P).X (d+k+1)
  prev : ChainGroup τ k →ₗ[ℤ] (relative P).X (d+k)
  formula : ∀ x,(relative P).d (d+k+1) (d+k) (term x)=A.value k x-sign • prev x
  on_boundaries : ∀ y,prev (SignedSingular.boundary τ k y)=0

variable (square : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x)
  (off : ∀ k,IsZero (Group P (d+k)))

/-- Apply the signed filling to the chosen integer actions on its two chain groups. -/
private def liftFilling {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] {k : ℕ}
    (d : M →ₗ[ℤ] N) (z : ChainGroup τ k →ₗ[ℤ] N)
    (fill : ∀ σ : Simplex X k, ∃ a : M, d a = z (projection τ k (atom σ))) :
    {t : ChainGroup τ k →ₗ[ℤ] M // ∀ x, d (t x) = z x} := by
  have hm : mM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have hn : mN = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  subst mM
  subst mN
  exact ⟨SignedSimplexFillings.lifted τ square free d z fill,
    SignedSimplexFillings.lifted_boundary τ square free d z fill⟩

private def start : Stage A 0 := by
  let «D» := ((relative P).d (d+1) d).hom
  have fill (σ : Simplex X 0) : ∃ w,«D» w=A.value 0 (projection τ 0 (atom σ)) :=
    fill_of_vanishing P d (off 0) ⟨_,A.at_zero _⟩
  let h := liftFilling (τ := τ) (square := square) (free := free) «D» (A.value 0) fill
  refine ⟨h.val,0,?_,fun _ => rfl⟩
  intro x
  change «D» (h.val x)=A.value 0 x-sign • (0 : (relative P).X d)
  rw [zsmul_zero,sub_zero]
  exact h.property x

private def next (k : ℕ) (s : Stage A k) : Stage A (k+1) := by
  let prev := s.term.comp (SignedSingular.boundary τ k)
  let z := A.value (k+1)-sign • prev
  have closed (x : ChainGroup τ (k+1)) : (relative P).d (d+k+1) (d+k) (z x)=0 := by
    change (relative P).d (d+k+1) (d+k)
      (A.value (k+1) x-sign • s.term (SignedSingular.boundary τ k x))=0
    rw [map_sub,map_zsmul,A.at_succ,s.formula,s.on_boundaries,zsmul_zero,sub_zero,sub_self]
  let «D» := ((relative P).d (d+k+2) (d+k+1)).hom
  have fill (σ : Simplex X (k+1)) : ∃ w,«D» w=z (projection τ (k+1) (atom σ)) := by
    let x := projection τ (k+1) (atom σ)
    let cycle : Cycle P (d+k+1) := ⟨z x,by
      change (relative P).d (d+k+1) (d+k) (z x)=0
      exact closed x⟩
    exact fill_of_vanishing P (d+k+1) (off (k+1)) cycle
  let h := liftFilling (τ := τ) (square := square) (free := free) «D» z fill
  refine ⟨h.val,prev,h.property,?_⟩
  intro x
  change s.term (SignedSingular.boundary τ k (SignedSingular.boundary τ (k+1) x))=0
  rw [SignedSingular.boundary_squared,map_zero]

private def stages : (k : ℕ) → Stage A k
  | 0 => start A square free off
  | k+1 => next A square free off k (stages k)

def fill : Filling A where
  term k := (stages A square free off k).term
  at_zero x := by
    have h := (stages A square free off 0).formula x
    have prev_zero : (stages A square free off 0).prev x = 0 := rfl
    rw [prev_zero, zsmul_zero, sub_zero] at h
    exact h
  at_succ k x := (stages A square free off (k+1)).formula x

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : V → Y} {a : V} {O : Set V} (H : ResidualCoordinates F a O) («G» : Set V)
  (good : ∀ v∈H.chart.source,v∈«G» ↔ (H.chart v).2≠0)
  {s r : ℝ} (hs : 0<s) (hr : 0<r) (box : Box H s r)
  (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)

/-- All higher degrees are filled in the same original carrier. -/
def in_rectangle (above : c<d) (A : ClosedFamily τ (originalPair H «G» s r) d sign) : Filling A :=
  fill A square free fun k =>
    IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim (d+k) (by omega))
      (fullIso H «G» good s r hs hr box (d+k))

section TwoComparisons

variable {P : TopPair.{0}} {c : ℕ} {L R : Operator τ c P}

private def carry (P : TopPair.{0}) {i j : ℕ} (eq : i=j) : (relative P).X i →ₗ[ℤ] (relative P).X j :=
  (eqToHom (congrArg (relative P).X eq)).hom

private theorem carry_boundary (P : TopPair.{0}) {i j t u : ℕ} (hi : i=j) (ht : t=u)
    (x : (relative P).X i) :
    (relative P).d j u (carry P hi x)=carry P ht ((relative P).d i t x) := by
  subst j
  subst u
  rfl

/-- Two independently chosen signed homotopies on the very same pair
of operators supply their higher closed discrepancy automatically. -/
def discrepancy (h g : Comparison L R) : ClosedFamily τ P (c+1) (-1) where
  value k := (carry P (Nat.add_right_comm c k 1)).comp (h.hom k-g.hom k)
  at_zero x := by
    change (relative P).d (c+1) (c+1-1) (h.hom 0 x-g.hom 0 x)=0
    rw [Nat.add_sub_cancel,map_sub,h.at_zero,g.at_zero,sub_self]
  at_succ k x := by
    let sh (j : ℕ) : c+j+1=c+1+j := Nat.add_right_comm c j 1
    let dx := SignedSingular.boundary τ k x
    change (relative P).d (c+1+k+1) (c+1+k)
      (carry P (sh (k+1)) (h.hom (k+1) x-g.hom (k+1) x))=
        (-1:ℤ) • carry P (sh k) (h.hom k dx-g.hom k dx)
    refine (carry_boundary P (i := c+k+2) (j := c+1+k+1) (t := c+k+1) (u := c+1+k)
      (sh (k+1)) (sh k) (h.hom (k+1) x-g.hom (k+1) x)).trans ?_
    rw [map_sub ((relative P).d (c+k+2) (c+k+1)) (h.hom (k+1) x) (g.hom (k+1) x),
      h.at_succ,g.at_succ,neg_zsmul,one_zsmul,← map_neg]
    apply congrArg (carry P (sh k))
    dsimp only [dx]
    abel

/-- In particular an independently chosen comparison on a triple
overlap is homotopic, through signed chains of one higher degree, to
the strictly additive comparison in the common original rectangle. -/
def compare_comparisons (L R : Operator τ c (originalPair H «G» s r)) (h g : Comparison L R)
    (pos : 0<c) (dim : Module.finrank ℝ Y=c) : Filling (discrepancy h g) :=
  in_rectangle (d := c+1) square free H «G» good hs hr box c pos dim (Nat.lt_succ_self c) (discrepancy h g)

end TwoComparisons

#print axioms in_rectangle
#print axioms compare_comparisons

end CriticalEmbedding.Coefficients.HigherNormalChainFillings
