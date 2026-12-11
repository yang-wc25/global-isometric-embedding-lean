import CriticalEmbedding.Coefficients.NormalPatchChainComparison
import CriticalEmbedding.Coefficients.NormalCycleRepresentatives
import CriticalEmbedding.Coefficients.SignedSimplexFillings

/-!
# Comparing local Thom chain operators with integral orientation signs

Within a target normal rectangle the source chains may already be signed.
The zero-simplex comparison uses equality of the two actual normal classes.
In higher dimensions the discrepancy, including the previously chosen
homotopy on all faces, bounds inside the same original parameter rectangle.
The argument makes one choice per pair of lifted simplices.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.SignedNormalChainComparison

open Set Function CategoryTheory CategoryTheory.Limits
open SingularSubdivision.Realization SignedSingular SingularChainComparison
open LocalRelativeHomology NormalChains ResidualHomologyPatch ResidualPatchOrientation FlagStarRows.ClosedIncidence
open scoped Classical Topology

variable {X : TopCat.{0}} (τ : X ⟶ X) (c : ℕ) (P : TopPair.{0})

structure Operator where
  value : (k : ℕ) → ChainGroup τ k →ₗ[ℤ] (SingularChainComparison.relative P).X (c+k)
  zero_cycle : ∀ v,(SingularChainComparison.relative P).d c (c-1) (value 0 v)=0
  boundary : ∀ k v,(SingularChainComparison.relative P).d (c+k+1) (c+k) (value (k+1) v)=
    value k (SignedSingular.boundary τ k v)

variable {τ c P} (A B : Operator τ c P)

def atVertex (σ : Simplex X 0) : Cycle P c :=
  ⟨A.value 0 (projection τ 0 (atom σ)),A.zero_cycle _⟩

section Construction

variable (square : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x)

local notation "K" => SingularChainComparison.relative P

/-- A degree records the new prism and the correction already fixed on
the boundaries of its source simplices. -/
structure Step (k : ℕ) where
  term : ChainGroup τ k →ₗ[ℤ] (K).X (c+k+1)
  correction : ChainGroup τ k →ₗ[ℤ] (K).X (c+k)
  corrected : ∀ x,(K).d (c+k+1) (c+k) (term x)=A.value k x-B.value k x-correction x
  cycles : ∀ x,correction (SignedSingular.boundary τ k x)=0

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

variable (reads : ∀ σ : Simplex X 0,classOf P c (atVertex A σ)=classOf P c (atVertex B σ))

def start : Step A B 0 := by
  let z := A.value 0-B.value 0
  have fill (σ : Simplex X 0) : ∃ v : (K).X (c+1),(K).d (c+1) c v=z (projection τ 0 (atom σ)) :=
    (classOf_eq P c (atVertex A σ) (atVertex B σ)).mp (reads σ)
  let t := liftFilling (τ := τ) (square := square) (free := free) ((K).d (c+1) c).hom z fill
  refine ⟨t.val,0,?_,fun _ => rfl⟩
  intro x
  change (K).d (c+1) c (t.val x)=A.value 0 x-B.value 0 x-0
  rw [sub_zero]
  exact t.property x

variable (off : ∀ k,IsZero (Group P (c+k+1)))

def step (k : ℕ) (s : Step A B k) : Step A B (k+1) := by
  let corr := s.term.comp (SignedSingular.boundary τ k)
  let z := A.value (k+1)-B.value (k+1)-corr
  have closed (x : ChainGroup τ (k+1)) : (K).d (c+k+1) (c+k) (z x)=0 := by
    change (K).d (c+k+1) (c+k) (A.value (k+1) x-B.value (k+1) x-s.term (SignedSingular.boundary τ k x))=0
    rw [map_sub,map_sub,A.boundary,B.boundary,s.corrected,s.cycles]
    abel
  have fill (σ : Simplex X (k+1)) :
      ∃ v : (K).X (c+k+2),(K).d (c+k+2) (c+k+1) v=z (projection τ (k+1) (atom σ)) := by
    let x := projection τ (k+1) (atom σ)
    let cycle : Cycle P (c+k+1) := ⟨z x,by
      change (K).d (c+k+1) (c+k+1-1) (z x)=0
      simpa only [Nat.add_sub_cancel] using closed x⟩
    exact fill_of_vanishing P (c+k+1) (off k) cycle
  let t := liftFilling (τ := τ) (square := square) (free := free)
    ((K).d (c+k+2) (c+k+1)).hom z fill
  refine ⟨t.val,corr,t.property,?_⟩
  intro x
  change s.term (SignedSingular.boundary τ k (SignedSingular.boundary τ (k+1) x))=0
  rw [SignedSingular.boundary_squared,map_zero]

def stages : (k : ℕ) → Step A B k
  | 0 => start A B square free reads
  | k+1 => step A B square free off k (stages k)

end Construction

/-- The two identities are the chain homotopy in every degree after
shifting target degree by the normal dimension. On each face the
homotopy is the one already fixed at the preceding degree. -/
structure Comparison where
  hom : (k : ℕ) → ChainGroup τ k →ₗ[ℤ] (SingularChainComparison.relative P).X (c+k+1)
  at_zero : ∀ x,(SingularChainComparison.relative P).d (c+1) c (hom 0 x)=A.value 0 x-B.value 0 x
  at_succ : ∀ k x,(SingularChainComparison.relative P).d (c+k+2) (c+k+1) (hom (k+1) x)=
    A.value (k+1) x-B.value (k+1) x-hom k (SignedSingular.boundary τ k x)

def of_classes (square : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x)
    (reads : ∀ σ : Simplex X 0,classOf P c (atVertex A σ)=classOf P c (atVertex B σ))
    (off : ∀ k,IsZero (Group P (c+k+1))) : Comparison A B where
  hom k := (stages A B square free reads off k).term
  at_zero x := by
    have h := (stages A B square free reads off 0).corrected x
    change _=A.value 0 x-B.value 0 x-0 at h
    simpa only [sub_zero] using h
  at_succ k x := (stages A B square free reads off (k+1)).corrected x

theorem comparison_deck (L : Comparison A B) (k : ℕ) (σ : Simplex X k) :
    L.hom k (projection τ k (atom (post τ σ)))= -L.hom k (projection τ k (atom σ)) := by
  rw [atom_deck_changes_sign,map_neg]

/-- The signed prism witnesses equality on every positive-degree cycle
by an actual chain in the original target pair. -/
theorem compare_cycle (L : Comparison A B) (k : ℕ) (x : ChainGroup τ (k+1))
    (closed : SignedSingular.boundary τ k x=0) :
    (SingularChainComparison.relative P).d (c+k+2) (c+k+1) (L.hom (k+1) x)=
      A.value (k+1) x-B.value (k+1) x := by rw [L.at_succ,closed,map_zero,sub_zero]

section Rectangle

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : V → Y} {a : V} {N : Set V} (H : ResidualCoordinates F a N) (U : Set V)
  (good : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
  (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
  (s r : ℝ) (hs : 0<s) (hr : 0<r) (box : Box H s r)

local notation "Target" => originalPair H U s r

/-- The entire recursion lives in the original target rectangle. Its
higher relative homology vanishes by the proved normal-disk comparison.
At vertices it is sufficient to compare the two physical residual reads. -/
def on_rectangle (square : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x) (A B : Operator τ c Target)
    (reads : ∀ σ : Simplex X 0,
      (fullIso H U good s r hs hr box c).hom (classOf Target c (atVertex A σ))=
        (fullIso H U good s r hs hr box c).hom (classOf Target c (atVertex B σ))) :
    Comparison A B := by
  let iso := fullIso H U good s r hs hr box c
  have inj : Injective iso.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  exact of_classes A B square free (fun σ => inj (reads σ)) fun k =>
    IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim (c+k+1) (by omega))
      (fullIso H U good s r hs hr box (c+k+1))

end Rectangle

#print axioms on_rectangle
#print axioms compare_cycle
#print axioms comparison_deck

end CriticalEmbedding.Coefficients.SignedNormalChainComparison
