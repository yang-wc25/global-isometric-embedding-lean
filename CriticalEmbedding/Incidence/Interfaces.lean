import CriticalEmbedding.Incidence.AlgebraTargets
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Phase-one coordinate interfaces for the incidence subgraph

These definitions are candidates for coordinator review. They state finite
coordinate obligations; none asserts existence of the geometric data. The
global tangent-bundle adapter belongs to the still-unfrozen common interface.
This module is not imported by the project entry point.

Source: prescribed-metric manuscript, commit
60a95780c6dbbfca98a43b67b6837965cf17ff1d, lines 347--841.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace CriticalEmbedding.Incidence

universe u v

variable {ι : Type u} [Fintype ι]

/-- Formal covariant square, before substituting actual scalar firsts. -/
def square (u : ι → ℝ) : Matrix ι ι ℝ := Matrix.vecMulVec u u

/-- The manuscript's normalized symmetric product. -/
def symProduct (u v : ι → ℝ) : Matrix ι ι ℝ :=
  Funded.symProduct u v

/-- Formal graph support includes every diagonal position. -/
def SupportedOn (G : SimpleGraph ι) (D : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → D i j = 0

/-- Substitute the elementary covectors. This uses transpose, never adjoint. -/
def evaluate {a : ℕ} (P : Matrix (Fin a) ι ℝ) (D : Matrix ι ι ℝ) :
    Matrix (Fin a) (Fin a) ℝ := P * D * P.transpose

/-- Linear combinations of named rows; derived readings share their inputs. -/
def combination {q : ℕ} (rows : Fin q → Matrix ι ι ℝ)
    (t : Fin q → ℝ) : Matrix ι ι ℝ := ∑ i, t i • rows i

/-- The finite row map used to define its relation space. -/
def combinationLinearMap {q : ℕ} (rows : Fin q → Matrix ι ι ℝ) :
    (Fin q → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun := combination rows
  map_add' x y := by simp [combination, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [combination, Finset.smul_sum, smul_smul]

/-- The actual full-source rows in a chosen coordinate frame. -/
def actualRows {n q : ℕ} (P : Matrix (Fin n) ι ℝ)
    (rows : Fin q → Matrix ι ι ℝ) :
    Fin q → Matrix (Fin n) (Fin n) ℝ := fun i => evaluate P (rows i)

/-- Cardinality of genuine nonzero elementary coordinates. -/
def supportCard (u : ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => u i ≠ 0).card

/-- One nonzero short first-kernel vector, without choosing an orientation. -/
def IsShortNull {n : ℕ} (P : Matrix (Fin n) ι ℝ) (d : ℕ)
    (u : ι → ℝ) : Prop :=
  u ≠ 0 ∧ supportCard u ≤ d ∧ P.mulVec u = 0

/-- Projective uniqueness, to be proved by the union-of-supports rank test. -/
def UniqueShortNull {n : ℕ} (P : Matrix (Fin n) ι ℝ) (d : ℕ) : Prop :=
  ∀ u v, IsShortNull P d u → IsShortNull P d v →
    ∃ c : ℝ, c ≠ 0 ∧ v = c • u

/-- The number of nonzero coefficients on true unrelated measurement names. -/
def unrelatedCount {q : ℕ} (unrelated : Finset (Fin q))
    (t : Fin q → ℝ) : ℕ := by
  classical
  exact (unrelated.filter fun i => t i ≠ 0).card

/-- The preselected fixed-plane test needed at manuscript line 361.
`publicBlocks` denotes allowed formal public blocks, with arbitrary coefficients.
Construction must supply this predicate from the Coefficients subgraph. -/
def FixedPlaneRankExclusion (n : ℕ) {a q b : ℕ}
    (P : Matrix (Fin a) ι ℝ) (rows : Fin q → Matrix ι ι ℝ)
    (publicBlocks : Fin b → Matrix ι ι ℝ) (unrelated : Finset (Fin q)) : Prop :=
  ∀ t s, unrelatedCount unrelated t ≤ 3 * n →
    evaluate P (combination rows t + combination publicBlocks s) = 0 →
    (combination rows t + combination publicBlocks s).rank ≤ 2

/-- Full-source baseline has at most one linear relation, at lines 521--575. -/
def BaselineCorankAtMostOne {n q : ℕ}
    (rows : Fin q → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Module.finrank ℝ (LinearMap.ker (combinationLinearMap rows)) ≤ 1

/-- Nonzero code vectors have at least k-m+1 active output coordinates. -/
def CodeHasDistance {k m : ℕ} (C : Matrix (Fin k) (Fin m) ℝ) : Prop :=
  ∀ v : Fin m → ℝ, v ≠ 0 → k - m + 1 ≤ supportCard (C.mulVec v)

/-- All maximal row restrictions of the code matrix are invertible. -/
def CodeMinorsNonzero {k m : ℕ} (C : Matrix (Fin k) (Fin m) ℝ) : Prop :=
  m ≤ k ∧ ∀ f : Fin m ↪ Fin k, (C.submatrix f id).det ≠ 0

/-- The two detector sums at lines 725--726. Here w is a baseline relation.
The actual (M1) outputs use t, with w proportional to D times t; a nonzero
common scaling and the positive delta must be accounted for in that bridge. -/
def aggregate {q m : ℕ} (receiver : Fin q → Fin 2)
    (D z : Fin q → ℝ) (V : Fin q → Fin m → ℝ)
    (w : Fin q → ℝ) (a : Fin 2) : Fin m → ℝ :=
  ∑ i, if receiver i = a then (w i * z i / D i) • V i else 0

/-- Code detection on the actual baseline relation space, with pulse scaling. -/
def DetectsRelations {n q m : ℕ}
    (rows : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ)
    (V : Fin q → Fin m → ℝ) : Prop :=
  (∀ i, 0 < D i) ∧ ∀ w, w ≠ 0 → combination rows w = 0 →
    ∃ a : Fin 2, aggregate receiver D z V w a ≠ 0

/-- The actual zero-coupling row table at lines 579--593.
The baseline is already a material square; H is pulled back by the same firsts. -/
def masterRows {n q k m : ℕ}
    (baseline : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (H : Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Fin q → Matrix (Fin n) (Fin n) ℝ :=
  fun i => D i • baseline i +
    (δ * z i) • ∑ l, (C.mulVec (V i) l) • H (receiver i) l

/-- Assembly forces every formal block and baseline row to use the same P.
Geometric consumers should use this constructor, with the predetermined
receiver and template data, rather than independent material matrices. -/
def coordinateMasterRows {n q k m : ℕ}
    (P : Matrix (Fin n) ι ℝ) (formalBaseline : Fin q → Matrix ι ι ℝ)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (formalH : Fin 2 → Fin k → Matrix ι ι ℝ) :
    Fin q → Matrix (Fin n) (Fin n) ℝ :=
  masterRows (actualRows P formalBaseline) receiver D z δ C V
    (fun a l => evaluate P (formalH a l))

/-- Pointwise independence must be proved on the entire parameter domain. -/
def AllRowsIndependent {X : Type v} {n q : ℕ}
    (rows : X → Fin q → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, Function.Injective (combinationLinearMap (rows x))

/-- (M2), including possibly empty site unions. -/
def ProtectedCopies {X : Type v} {Group : Type u}
    (usingType : Fin 2 → Set X) (groupType : Group → Fin 2)
    (weakCopies : Group → Fin 2 → Set X) : Prop :=
  ∀ g, usingType (groupType g) ∩ weakCopies g 0 ∩ weakCopies g 1 = ∅

/-- Purely finite layout counts; no manifold or metric enters these numbers. -/
def siteColorBound (oldDegree : ℕ) : ℕ := 2 * (oldDegree + 3) + 15

def codeDimension (oldDegree : ℕ) : ℕ := siteColorBound oldDegree + 4

def groupCount (oldDegree : ℕ) : ℕ := codeDimension oldDegree + 12

def primaryCount (oldDegree : ℕ) : ℕ := 3 * groupCount oldDegree

def fundingPositionCount (oldDegree : ℕ) : ℕ :=
  4 * (5 * codeDimension oldDegree * primaryCount oldDegree +
    3 * (primaryCount oldDegree).choose 2)

end CriticalEmbedding.Incidence
