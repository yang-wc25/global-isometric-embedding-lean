import CriticalEmbedding.Endpoint.AbsoluteDimension
import CriticalEmbedding.Coefficients.CanonicalPrimeUniformBounds
import CriticalEmbedding.Coefficients.MaskedSpan
import CriticalEmbedding.Coefficients.QuadraticIncidence
import CriticalEmbedding.Incidence.OldRelationClassification

/-!
# Absolute constants on the retained rows and on the two funded programs

The public coordinates of a master group are `u,v`, and its three
primaries are `u,v,u+v`. The copies share these public coordinates. Each
copy has its own private pair for every color and primary, and its own
private scalar for every pair of distinct primaries. These incidences,
together with the actual old plane, give an explicit degree bound in the
coordinates of lines 409–444 and 850–895. Unrelated slots, including
fresh replacement fields, are isolated.

The estimate below concerns formal elementary coordinates. Numerical
substitution of the firsts can introduce relations. The rank-sixteen
exclusion is applied to those actual relations, and the stall count is
computed on the actual list of appended scalar scores, as in lines
1356–1390. The geometric assertion about the number of stalls and the
identification of a material restricted kernel remain inputs.
-/

noncomputable section

open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Endpoint

open Coefficients.Continuation

/-- The chosen maximum old degree, including only incidence neighbors. -/
def retainedOldDegree (n : ℕ) : ℕ := 2 ^ retainedPlaneExponent n + 1

/-- The `m` colors of a funded copy, with exactly the manuscript's allowances. -/
def fundedColors (n : ℕ) : ℕ := 2 * (retainedOldDegree n + 3) + 15 + 4

/-- The number of groups in each of the two master registers. -/
def fundedGroups (n : ℕ) : ℕ := fundedColors n + 12

abbrev FundedPrimary (n : ℕ) := Fin (fundedGroups n) × Fin 3
abbrev OldLineName (n : ℕ) := Fin (2 * n) ⊕ Fin (2 * n)
abbrev FundedPrimaryPair (n : ℕ) := {s : Finset (FundedPrimary n) // s.card = 2}

/-- Formal coordinate names of the old and master programs. `O` contains
all unused and rewritten-isolate names. The family number and the copy
number remain distinct indices throughout the count. -/
inductive FundedVertex (n : ℕ) (O : Type*) where
  | oldLine (i : OldLineName n)
  | oldPoint (p : RetainedPlanePoint n)
  | publicInput (family : Fin 2) (group : Fin (fundedGroups n)) (component : Fin 2)
  | quintuple (family copy : Fin 2) (primary : FundedPrimary n)
      (color : Fin (fundedColors n)) (component : Fin 2)
  | pairPrivate (family copy : Fin 2) (pair : FundedPrimaryPair n)
  | isolate (o : O)

/-- There are two possible primary characters containing a given public
input, its singleton character and its group's sum character. -/
def incidentPrimary {n : ℕ} (g : Fin (fundedGroups n)) (j tag : Fin 2) : FundedPrimary n :=
  (g, if tag = 0 then ⟨j.val, by omega⟩ else 2)

private def publicGroup {n : ℕ} {O : Type*} (a : Fin 2) (g : Fin (fundedGroups n)) :
    Finset (FundedVertex n O) := Finset.univ.image (FundedVertex.publicInput a g)

private def privateQuintNeighbors {n : ℕ} {O : Type*}
    (a : Fin 2) (g : Fin (fundedGroups n)) (j : Fin 2) : Finset (FundedVertex n O) :=
  (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2 × Fin (fundedColors n))).image
    (fun t => FundedVertex.quintuple a t.1 (incidentPrimary g j t.2.1) t.2.2.2 t.2.2.1)

private def pairNeighbor {n : ℕ} {O : Type*} (a copy : Fin 2)
    (g : Fin (fundedGroups n)) (j tag : Fin 2) (p : FundedPrimary n) : FundedVertex n O :=
  let q := incidentPrimary g j tag
  if h : q = p then .publicInput a g j else
    .pairPrivate a copy ⟨{q,p}, by simp [h]⟩

private def privatePairNeighbors {n : ℕ} {O : Type*}
    (a : Fin 2) (g : Fin (fundedGroups n)) (j : Fin 2) : Finset (FundedVertex n O) :=
  (Finset.univ : Finset (Fin 2 × Fin 2 × FundedPrimary n)).image
    (fun t => pairNeighbor a t.1 g j t.2.1 t.2.2)

private def oldLinePoints {n : ℕ} (hn : 0 < n) (i : OldLineName n) : Finset (RetainedPlanePoint n) := by
  letI : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
  exact Finset.univ.filter (fun p => p ∈ oldRetainedLines n hn i)

private theorem oldLinePoints_card {n : ℕ} (hn : 0 < n) (i : OldLineName n) :
    (oldLinePoints hn i).card = retainedOldDegree n := by
  let s := oldLinePoints hn i
  have hmem (p) : p ∈ s ↔ p ∈ oldRetainedLines n hn i := by
    simp [s, oldLinePoints]
  let e : ↥s ≃ {p : RetainedPlanePoint n // p ∈ oldRetainedLines n hn i} := {
    toFun := fun p => ⟨p.val, (hmem _).mp p.property⟩
    invFun := fun p => ⟨p.val, (hmem _).mpr p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  calc
    s.card = Nat.card ↥s := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card {p : RetainedPlanePoint n // p ∈ oldRetainedLines n hn i} := Nat.card_congr e
    _ = _ := oldLineDegree hn i

/-- A containing closed star in the elementary coefficient graph. The
quintuple contains two private coordinates and one primary. A triple
contains one private scalar and the two primary groups' public inputs.
This description also covers the Hessian of a single public group. -/
def fundedClosedStar {n : ℕ} {O : Type*} (hn : 0 < n) :
    FundedVertex n O → Finset (FundedVertex n O)
  | .oldLine i => insert (.oldLine i) ((oldLinePoints hn i).image FundedVertex.oldPoint)
  | .oldPoint p => insert (.oldPoint p) ((oldPointTurnoffs hn (some p)).image FundedVertex.oldLine)
  | .publicInput a g j => (publicGroup a g ∪ privateQuintNeighbors a g j) ∪ privatePairNeighbors a g j
  | .quintuple a c p color _ =>
      publicGroup a p.1 ∪ Finset.univ.image (FundedVertex.quintuple a c p color)
  | .pairPrivate a c s => insert (.pairPrivate a c s)
      ((Finset.univ : Finset (↥s.val × Fin 2)).image
        (fun t => FundedVertex.publicInput a t.1.val.1 t.2))
  | .isolate o => {.isolate o}

private theorem imageUniv_card_le {I W : Type*} [Fintype I] (f : I → W) :
    (Finset.univ.image f).card ≤ Fintype.card I := by
  exact Finset.card_image_le.trans_eq Finset.card_univ

private theorem publicGroup_card {n : ℕ} {O : Type*} (a : Fin 2) (g : Fin (fundedGroups n)) :
    (publicGroup (O := O) a g).card ≤ 2 := by
  unfold publicGroup
  calc
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
    _ = 2 := by rw [Finset.card_univ, Fintype.card_fin]

private theorem quintNeighbors_card {n : ℕ} {O : Type*} (a : Fin 2) (g : Fin (fundedGroups n))
    (j : Fin 2) : (privateQuintNeighbors (O := O) a g j).card ≤ 8 * fundedColors n := by
  unfold privateQuintNeighbors
  refine (imageUniv_card_le _).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

private theorem pairNeighbors_card {n : ℕ} {O : Type*} (a : Fin 2) (g : Fin (fundedGroups n))
    (j : Fin 2) : (privatePairNeighbors (O := O) a g j).card ≤ 4 * (3 * fundedGroups n) := by
  unfold privatePairNeighbors
  refine (imageUniv_card_le _).trans_eq ?_
  simp only [FundedPrimary, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Explicit absolute bounds for both template sizes on the actual old plane. -/
theorem fundedProgramSizes {n : ℕ} (hn : 0 < n) :
    fundedColors n ≤ 35 * ceilSqrt n ∧ 3 * fundedGroups n ≤ 141 * ceilSqrt n := by
  have hQ := retainedPlaneOrder_le_ceilSqrt hn
  have hpos : 0 < (2 : ℕ) ^ retainedPlaneExponent n := by positivity
  dsimp [fundedColors, fundedGroups, retainedOldDegree]
  omega

/-- A public coordinate sees both primary choices in each of the two
copies. Counting its two public names, up to `8m` quintuple private names
and up to `4P` pair private names yields `846 S` for the whole closed star.
The raw incidence and private vertices have smaller degree. -/
theorem fundedClosedStar_card {n : ℕ} {O : Type*} (hn : 0 < n) (u : FundedVertex n O) :
    (fundedClosedStar hn u).card ≤ 846 * ceilSqrt n := by
  have hQ := retainedPlaneOrder_le_ceilSqrt hn
  have hpos : 0 < (2 : ℕ) ^ retainedPlaneExponent n := by positivity
  obtain ⟨hm, hP⟩ := fundedProgramSizes hn
  cases u with
  | oldLine i =>
    change (insert _ ((oldLinePoints hn i).image (FundedVertex.oldPoint (O := O)))).card ≤ _
    have hi := Finset.card_insert_le (FundedVertex.oldLine (O := O) i)
      ((oldLinePoints hn i).image (FundedVertex.oldPoint (O := O)))
    have hpimg : ((oldLinePoints hn i).image (FundedVertex.oldPoint (O := O))).card ≤
        (oldLinePoints hn i).card := Finset.card_image_le
    have h := hpimg.trans_eq (oldLinePoints_card hn i)
    unfold retainedOldDegree at h
    omega
  | oldPoint p =>
    change (insert _ ((oldPointTurnoffs hn (some p)).image (FundedVertex.oldLine (O := O)))).card ≤ _
    have hi := Finset.card_insert_le (FundedVertex.oldPoint (O := O) p)
      ((oldPointTurnoffs hn (some p)).image (FundedVertex.oldLine (O := O)))
    have hlimg : ((oldPointTurnoffs hn (some p)).image (FundedVertex.oldLine (O := O))).card ≤
        (oldPointTurnoffs hn (some p)).card := Finset.card_image_le
    have h := hlimg.trans (oldPointTurnoffs_card hn (some p))
    omega
  | publicInput a g j =>
    let t := publicGroup (O := O) a g
    let x := privateQuintNeighbors (O := O) a g j
    let y := privatePairNeighbors (O := O) a g j
    change ((t ∪ x) ∪ y).card ≤ _
    have ht : t.card ≤ 2 := publicGroup_card a g
    have hx : x.card ≤ 8 * fundedColors n := quintNeighbors_card a g j
    have hy : y.card ≤ 4 * (3 * fundedGroups n) := pairNeighbors_card a g j
    have htx := Finset.card_union_le t x
    have hall := Finset.card_union_le (t ∪ x) y
    omega
  | quintuple a c p color j =>
    let t := publicGroup (O := O) a p.1
    let x := Finset.univ.image (FundedVertex.quintuple (O := O) a c p color)
    change (t ∪ x).card ≤ _
    have ht : t.card ≤ 2 := publicGroup_card a p.1
    have hx : x.card ≤ 2 := by
      dsimp only [x]
      calc
        _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
        _ = 2 := by rw [Finset.card_univ, Fintype.card_fin]
    have hu := Finset.card_union_le t x
    omega
  | pairPrivate a c s =>
    let f := fun t : ↥s.val × Fin 2 => FundedVertex.publicInput (O := O) a t.1.val.1 t.2
    let x := Finset.univ.image f
    change (insert _ x).card ≤ _
    have hx := imageUniv_card_le f
    have hcard : Fintype.card (↥s.val × Fin 2) = 4 := by
      simp [Fintype.card_prod, s.property]
    change x.card ≤ _ at hx
    rw [hcard] at hx
    have hu := Finset.card_insert_le (FundedVertex.pairPrivate a c s) x
    omega
  | isolate o =>
    simp only [fundedClosedStar, Finset.card_singleton]
    omega

/-- Elementary public inputs of the *specified* primary. For the sum
character both components qualify. The singleton characters retain just
the owning component. -/
def primaryFootprint {n : ℕ} {O : Type*} (a : Fin 2) (p : FundedPrimary n) :
    Finset (FundedVertex n O) :=
  (publicGroup a p.1).filter (fun x => ∃ (j tag : Fin 2),
    x = .publicInput a p.1 j ∧ incidentPrimary p.1 j tag = p)

/-- All possible nonzero elementary entries in one quintuple measurement
`(B + tD + t³β)²`, before substituting the material firsts. -/
def quintupleFootprint {n : ℕ} {O : Type*} (a c : Fin 2) (p : FundedPrimary n)
    (color : Fin (fundedColors n)) : Finset (FundedVertex n O) :=
  primaryFootprint a p ∪ Finset.univ.image (FundedVertex.quintuple a c p color)

/-- The two primary slots need no additional public-to-public partners.
Every two coordinates of one actual quintuple square lie in a common
allowed star. This holds also at the zero or repeated interpolation values. -/
theorem quintupleFootprint_supported {n : ℕ} {O : Type*} (hn : 0 < n) (a c : Fin 2)
    (p : FundedPrimary n) (color : Fin (fundedColors n)) (x y : FundedVertex n O)
    (hx : x ∈ quintupleFootprint a c p color) (hy : y ∈ quintupleFootprint a c p color) :
    y ∈ fundedClosedStar hn x := by
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨j, tag, rfl, hp⟩ := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hy).1)
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      apply Finset.mem_union_left _
      apply Finset.mem_union_right _
      exact Finset.mem_image.mpr ⟨(c, tag, b, color), Finset.mem_univ _, by simp only [hp]⟩
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hy).1
    · exact Finset.mem_union_right _ hy

/-- Each of the two shifted squares in an unordered-pair triple contains
one primary and the same private vertex. The pair's other public primary
is absent from the individual square. -/
def pairFootprint {n : ℕ} {O : Type*} (a c : Fin 2) (p q : FundedPrimary n) (h : p ≠ q) :
    Finset (FundedVertex n O) :=
  insert (.pairPrivate a c ⟨{p,q}, by simp [h]⟩) (primaryFootprint a p)

/-- Reversing the order of the two shifted squares preserves their actual
private coordinate. Thus the three measurements charge one private name. -/
theorem fundedPrimaryPair_swap {n : ℕ} (p q : FundedPrimary n) (h : p ≠ q) :
    (⟨{p,q}, by simp [h]⟩ : FundedPrimaryPair n) = ⟨{q,p}, by simp [Ne.symm h]⟩ := by
  apply Subtype.ext
  ext t
  simp [or_comm]

theorem pairFootprint_supported {n : ℕ} {O : Type*} (hn : 0 < n) (a c : Fin 2)
    (p q : FundedPrimary n) (h : p ≠ q) (x y : FundedVertex n O)
    (hx : x ∈ pairFootprint a c p q h) (hy : y ∈ pairFootprint a c p q h) :
    y ∈ fundedClosedStar hn x := by
  let s : FundedPrimaryPair n := ⟨{p,q}, by simp [h]⟩
  change x ∈ insert (.pairPrivate a c s) (primaryFootprint a p) at hx
  change y ∈ insert (.pairPrivate a c s) (primaryFootprint a p) at hy
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · obtain ⟨j, _, rfl, _⟩ := (Finset.mem_filter.mp hy).2
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(⟨p, by simp [s]⟩, j), Finset.mem_univ _, rfl⟩
  · obtain ⟨j, tag, rfl, hp⟩ := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_insert.mp hy with rfl | hy
    · apply Finset.mem_union_right _
      apply Finset.mem_image.mpr
      refine ⟨(c, tag, q), Finset.mem_univ _, ?_⟩
      simp [pairNeighbor, hp, h, s]
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hy).1)

/-- The actual ordinary and shifted old edges cause only the two orientations
of their own incidence. This remains true if the new coefficient vanishes. -/
theorem oldEdgeFootprint_supported {n : ℕ} {O : Type*} (hn : 0 < n) (i : OldLineName n)
    (p : RetainedPlanePoint n) (hinc : p ∈ oldRetainedLines n hn i) (x y : FundedVertex n O)
    (hx : x ∈ ({.oldLine i, .oldPoint p} : Finset (FundedVertex n O)))
    (hy : y ∈ ({.oldLine i, .oldPoint p} : Finset (FundedVertex n O))) :
    y ∈ fundedClosedStar hn x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨p, by simp [oldLinePoints,hinc], rfl⟩
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i, by simp [oldPointTurnoffs,hinc], rfl⟩
  · exact Finset.mem_insert_self _ _

/-- The actual kinds of supports allowed at the sparse initial block. An
isolated first or a single vertex diagonal uses `single`. A publicly
funded Hessian uses `group`; the two shifted squares at one triple use the
two orders of `p,q` with the same unordered private name. -/
inductive RetainedRowShape (n : ℕ) (O : Type*) (hn : 0 < n) where
  | single (v : FundedVertex n O)
  | edge (i : OldLineName n) (p : RetainedPlanePoint n) (incident : p ∈ oldRetainedLines n hn i)
  | group (a : Fin 2) (g : Fin (fundedGroups n))
  | quintuple (a c : Fin 2) (p : FundedPrimary n) (color : Fin (fundedColors n))
  | triple (a c : Fin 2) (p q : FundedPrimary n) (distinct : p ≠ q)

def RetainedRowShape.footprint {n : ℕ} {O : Type*} {hn : 0 < n} :
    RetainedRowShape n O hn → Finset (FundedVertex n O)
  | .single v => {v}
  | .edge i p _ => {.oldLine i, .oldPoint p}
  | .group a g => publicGroup a g
  | .quintuple a c p color => quintupleFootprint a c p color
  | .triple a c p q h => pairFootprint a c p q h

private theorem fundedClosedStar_self {n : ℕ} {O : Type*} (hn : 0 < n) (x : FundedVertex n O) :
    x ∈ fundedClosedStar hn x := by
  cases x with
  | oldLine i => exact Finset.mem_insert_self _ _
  | oldPoint p => exact Finset.mem_insert_self _ _
  | publicInput a g j =>
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  | quintuple a c p color j =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  | pairPrivate a c s => exact Finset.mem_insert_self _ _
  | isolate o => exact Finset.mem_singleton_self _

theorem RetainedRowShape.footprint_supported {n : ℕ} {O : Type*} {hn : 0 < n}
    (shape : RetainedRowShape n O hn) (x y : FundedVertex n O)
    (hx : x ∈ shape.footprint) (hy : y ∈ shape.footprint) : y ∈ fundedClosedStar hn x := by
  cases shape with
  | single v =>
    have hxv : x = v := Finset.mem_singleton.mp hx
    have hyv : y = v := Finset.mem_singleton.mp hy
    rw [hxv, hyv]
    exact fundedClosedStar_self hn v
  | edge i p h => exact oldEdgeFootprint_supported hn i p h x y hx hy
  | group a g =>
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  | quintuple a c p color => exact quintupleFootprint_supported hn a c p color x y hx hy
  | triple a c p q h => exact pairFootprint_supported hn a c p q h x y hx hy

/-- Restrict the actual graph to the formal coordinates used by a given
minor, including any replaced isolates. Injectivity prevents two distinct
coordinate columns from being charged to the same named vertex. -/
def fundedCoordinateStar {n v : ℕ} {O : Type*} (hn : 0 < n)
    (name : Fin v ↪ FundedVertex n O) (i : Fin v) : Finset (Fin v) :=
  Finset.univ.filter (fun j => name j ∈ fundedClosedStar hn (name i))

theorem fundedCoordinateStar_card {n v : ℕ} {O : Type*} (hn : 0 < n)
    (name : Fin v ↪ FundedVertex n O) (i : Fin v) :
    (fundedCoordinateStar hn name i).card ≤ 846 * ceilSqrt n := by
  let s := fundedCoordinateStar hn name i
  let t := fundedClosedStar hn (name i)
  have hsub : s.image name ⊆ t := by
    rintro _ hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hj).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ name.injective] at hcard
  exact hcard.trans (fundedClosedStar_card hn _)

/-- Linear combination of the very formal coordinate matrices used for
the restricted row table. This constructor lets the layout be checked
row by row, before any projective relation is chosen. -/
def fundedFormalCombination {K : Type*} [Field K] {m v : ℕ}
    (rows : Fin m → Matrix (Fin v) (Fin v) K) :
    (Fin m → K) →ₗ[K] Matrix (Fin v) (Fin v) K where
  toFun c := ∑ b, c b • rows b
  map_add' x y := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Pi.smul_apply, Finset.smul_sum, smul_smul]

/-- Every actual linear relation synthesized from rows supported on the
named graph remains supported on that same graph. -/
theorem fundedFormalCombination_supported {K : Type*} [Field K] {n v m : ℕ} {O : Type*}
    (hn : 0 < n) (name : Fin v ↪ FundedVertex n O) (rows : Fin m → Matrix (Fin v) (Fin v) K)
    (hrows : ∀ b i j, name j ∉ fundedClosedStar hn (name i) → rows b i j = 0)
    (c : Fin m → K) (i j : Fin v) (h : j ∉ fundedCoordinateStar hn name i) :
    fundedFormalCombination rows c i j = 0 := by
  have hout : name j ∉ fundedClosedStar hn (name i) := by
    intro hj
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  change (∑ b, c b • rows b) i j = 0
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero (fun b _ => by rw [hrows b i j hout, mul_zero])

/-- On the actual held table, the closed-star coefficient is 846 and the
omission coefficient is 35. The geometric input still has to exclude eight
square-root-many stalls in the actual appended score sequence. The resulting
`13579` applies simultaneously on every eligible one- or two-direction
restriction, with `extra = n-1` or `0`, respectively. -/
theorem retainedDirectionKernel_bound {n v m d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ↪ FundedVertex n O)
    (B : Matrix (Fin m) (Fin d) ℂ) (rows : Fin m → Matrix (Fin v) (Fin v) ℂ)
    (hfaith : Function.Injective (fundedFormalCombination rows))
    (hsupported : ∀ b i j, name j ∉ fundedClosedStar hn (name i) → rows b i j = 0)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (fundedFormalCombination rows c).IsSymm ∧ (fundedFormalCombination rows c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ))
    (active : Finset Site) (target : Site → Fin (verticalSlotCount n))
    (color : Site → Fin (fundedColors n)) (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 2) B.mulVecLin.ker scores ≤ 8 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel B.mulVecLin.ker scores) ≤ extra + 13579 * ceilSqrt n := by
  let S := ceilSqrt n
  have hQ := retainedPlaneOrder_le_ceilSqrt hn
  have hpow : 0 < (2 : ℕ) ^ retainedPlaneExponent n := by positivity
  have hS : 0 < S := by dsimp [S]; omega
  let Δ := 846 * S - 1
  have hclosed : Δ + 1 = 846 * S := by dsimp [Δ]; omega
  have hdegree (i : Fin v) : (fundedCoordinateStar hn name i).card ≤ Δ + 1 := by
    rw [hclosed]; exact fundedCoordinateStar_card hn name i
  have hdrop : (active.image target).card ≤ 35 * S := activeTargetCount_le hn active target color hunq
  have hbounded := Coefficients.oneTwoDirectionAbsoluteBound (S := S) (Δ := Δ)
    (Cdegree := 846) (Comitted := 35) B (fundedFormalCombination rows) hfaith
    (fundedCoordinateStar hn name) hdegree
    (fun c hc => ⟨(hformal c hc).1, (hformal c hc).2,
      fundedFormalCombination_supported hn name rows hsupported c⟩)
    scores hinventory hclosed.le hdrop hstalls
  exact hbounded

/-- The named shape of each individual row suffices. This form can be
applied directly to the named initial block and requires no assertion of
sparsity about any combination or about any material relation. -/
theorem retainedDirectionKernel_of_shapes {n v m d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ↪ FundedVertex n O) (shape : Fin m → RetainedRowShape n O hn)
    (B : Matrix (Fin m) (Fin d) ℂ) (rows : Fin m → Matrix (Fin v) (Fin v) ℂ)
    (hfaith : Function.Injective (fundedFormalCombination rows))
    (hentries : ∀ b i j, rows b i j ≠ 0 → name i ∈ (shape b).footprint ∧ name j ∈ (shape b).footprint)
    (hformal : ∀ c ∈ B.transpose.mulVecLin.ker,
      (fundedFormalCombination rows c).IsSymm ∧ (fundedFormalCombination rows c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (color : Site → Fin (fundedColors n))
    (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 2) B.mulVecLin.ker scores ≤ 8 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel B.mulVecLin.ker scores) ≤ extra + 13579 * ceilSqrt n := by
  refine retainedDirectionKernel_bound hn name B rows hfaith ?_ hformal scores active target color hunq hinventory hstalls
  intro b i j hout
  by_contra hne
  obtain ⟨hi, hj⟩ := hentries b i j hne
  exact hout ((shape b).footprint_supported _ _ hi hj)

/-- The Schur direction charges can be fixed before choosing a graph, a
restriction plane or a manifold. This specializes the existing logarithmic
tail to the corank loss of the actual elementary graph above. -/
theorem retainedPencilCharges {n : ℕ} (hn : arithmeticThreshold 13579 ≤ n) :
    PencilExclusionMargins n (13579 * ceilSqrt n) ∧
    (∀ l, n / 20 ≤ l + 1 →
      n + n / 20 + 1 + 64 * (13579 * ceilSqrt n + 128 * ceilSqrt n + pencilTestDimension n) < 64 * l) ∧
    n + n / 20 + 1 + 2 * (13579 * ceilSqrt n + 4 * ceilSqrt n + pencilTestDimension n) < 2 * n := by
  have h := arithmeticOnTail 13579 n hn
  exact ⟨h.exclusions _ (le_refl _), h.restricted _ (le_refl _), h.unrestricted _ (le_refl _)⟩

/-- The actual retained line and point incidence excludes the four nonzero
corner values in a rectangle for any assignment of shifts carried on its
edges. This is the incidence input of the real old-row classification. -/
theorem retainedShift_noRectangle {n : ℕ} (hn : 0 < n)
    (r : OldLineName n → RetainedPlanePoint n → ℝ)
    (h : ∀ i p, r i p ≠ 0 → p ∈ oldRetainedLines n hn i) :
    Incidence.OldClassification.NoRectangle r := by
  intro i j p q hij hpq hip hiq hjp hjq
  exact hpq (oldLines_noFourCycle hn hij (h i p hip) (h i q hiq) (h j p hjp) (h j q hjq))

section ProjectiveOrdinary

open Set MeasureTheory
open scoped ContDiff

/-- The dimension of the normalized ordinary-incidence host from the actual
kernel of the protected and optional rows. The sparse loss and erasures
are paid with the funded-star and active-target constants above. -/
theorem ordinaryProjectiveHostDimension {n : ℕ} (hn : absoluteDimensionThreshold 846 ≤ n)
    {V F : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup F] [Module ℝ F] (T : V →ₗ[ℝ] F) (j : Coefficients.ScorePivotIndex T)
    {special ordinary removedSpecial removedOrdinary : ℕ}
    (hV : Module.finrank ℝ V = criticalDim n)
    (hrows : verticalSlotCount n ≤ ordinary + special + removedOrdinary)
    (herased : removedSpecial + removedOrdinary ≤ 35 * ceilSqrt n)
    (hrank : special + (123 * n + 39) / 40 ≤
      Module.finrank ℝ T.range + removedSpecial + 2 * (846 * ceilSqrt n)) :
    n + Module.finrank ℝ (Coefficients.scorePivotCoordinate T j).ker < ordinary := by
  have h := absoluteDimensionNumerics 846 n hn
  have hpow := retainedPlaneOrder_le_ceilSqrt h.positive
  have hnonzero : 0 < (2 : ℕ) ^ retainedPlaneExponent n := by positivity
  let Δ := 846 * ceilSqrt n - 1
  have hstar : Δ + 1 = 846 * ceilSqrt n := by dsimp [Δ]; omega
  have hΔ : Δ ≤ sqrtAllowance 846 n := by dsimp [sqrtAllowance, Δ]; omega
  have ho : removedSpecial + removedOrdinary ≤ sqrtAllowance 846 n := by dsimp [sqrtAllowance]; omega
  have hcost := (h.scores Δ hΔ _ ho 0 (Nat.zero_le _)).baseline
  rw [hstar] at hcost
  exact Coefficients.raw_score_projective_dimension T j n (verticalSlotCount n) special
    ((123 * n + 39) / 40) ordinary removedSpecial removedOrdinary (2 * (846 * ceilSqrt n))
    hrank hrows (by rw [hV]; omega)

/-- On each actual regular witness chart the bad parameter projection has
zero measure. The chart size is paid from the normalized pivot dimension,
so the caller has no separate codimension or null-projection premise. The
ordinary firsts and the witness form are those of this same incidence. -/
theorem ordinaryProjectiveProjection_null {n p : ℕ} (hn : absoluteDimensionThreshold 846 ≤ n)
    {V F : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup F] [Module ℝ F] (T : V →ₗ[ℝ] F) (j : Coefficients.ScorePivotIndex T)
    {ι J E X : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {special removedSpecial removedOrdinary : ℕ} (hV : Module.finrank ℝ V = criticalDim n)
    (hrows : verticalSlotCount n ≤ Fintype.card J + special + removedOrdinary)
    (herased : removedSpecial + removedOrdinary ≤ 35 * ceilSqrt n)
    (hrank : special + (123 * n + 39) / 40 ≤
      Module.finrank ℝ T.range + removedSpecial + 2 * (846 * ceilSqrt n))
    (hchart : Module.finrank ℝ X ≤ n + Module.finrank ℝ (Coefficients.scorePivotCoordinate T j).ker)
    (basis : Module.Basis ι ℝ E) (Q : X → Coefficients.OrdinaryBilinearForm E)
    (jet : (Fin p → ℝ) × X → J → E) (U : Set X) (hU : IsOpen U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ U))
    (bad : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ bad, z.2 ∈ U ∧ Q z.2 ≠ 0 ∧
      (∀ x y, Q z.2 x y = Q z.2 y x) ∧ ∀ i, Q z.2 (jet z i) (jet z i) = 0)
    (hsub : ∀ z ∈ bad, Function.Surjective (fderiv ℝ (fun q => jet (q,z.2)) z.1)) :
    volume (Prod.fst '' bad) = 0 := by
  exact Coefficients.independentOrdinaryQuadrics_projection_null basis Q jet U hU hQ hjet bad hrelevant
    hsub (hchart.trans_lt (ordinaryProjectiveHostDimension hn T j hV hrows herased hrank))

end ProjectiveOrdinary

section MarkedScores

open Set

/-- A single interval of genuine coupled score operators, with no unknown
mask or erasure coefficient. The input tests normalized affine witnesses
on the spatial rows. The output includes the activated span and its
second-mark rank margin on the actual positive-coupling kernel. -/
theorem masterScores_on_fundedLayout {n k m : ℕ} (hn : absoluteDimensionThreshold 45 ≤ n)
    {Site M Z V : Type*} [Fintype Site] [TopologicalSpace M] [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (foot : Z → M) (target : Site → Fin (verticalSlotCount n)) (χ : Site → M → ℝ)
    (color : Site → Fin (fundedColors n))
    (hunq : ∀ x, Set.InjOn color (↑(Incidence.activeSiteNames χ x) : Set Site))
    (pair : M → Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (V →L[ℝ] ℝ))
    (old : M → Fin (verticalSlotCount n) → Matrix (Fin n) (Fin n) ℝ)
    (optional : M → OldLineName n → V →L[ℝ] ℝ)
    (receiver : Fin (verticalSlotCount n) → Fin 2) (diag : Z → Fin (verticalSlotCount n) → ℝ)
    (hdiag : ∀ z j, diag z j ≠ 0) (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ)
    (detector : Fin (verticalSlotCount n) → Fin m → ℝ) (harmonic : Z → Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (protectedNames : Finset (Fin (verticalSlotCount n)))
    (hregular : ∀ (x : M) (erased : Finset (Fin (verticalSlotCount n))), erased.card ≤ 35 * ceilSqrt n →
      ∀ (s : Finset (OldLineName n)), s.card = (123 * n + 39) / 40 →
        let T := Coefficients.specialOptionalReadout (fun i => (pair x (old x i)).toLinearMap)
          (fun i => (optional x i).toLinearMap) protectedNames erased s
        ∀ (j : Coefficients.ScorePivotIndex T) (w : (Coefficients.scorePivotCoordinate T j).ker),
          ∃ i ∉ protectedNames, i ∉ erased ∧
            pair x (old x i) ((Coefficients.scorePivotCenter T j + (w : T.ker) : T.ker) : V) ≠ 0)
    (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ)) (B : ℝ × Z → V →L[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (row : ℝ × Z → OldLineName n → V →L[ℝ] ℝ) (mask : ℝ × Z → OldLineName n → ℝ)
    (hB : ContinuousOn B (U ×ˢ univ)) (hr : ∀ i, ContinuousOn (fun t => row t i) (U ×ˢ univ))
    (hm : ∀ i, ContinuousOn (fun t => mask t i) (U ×ˢ univ))
    (hmaster : ∀ z v j, B (0,z) v j = Coefficients.masterHeldReading foot target χ pair old
      receiver diag δ code detector harmonic z v j)
    (hoptional : ∀ z i, row (0,z) i = optional (foot z) i)
    (line : Site → OldLineName n)
    (hcover : ∀ z, ∃ (p₁ p₂ : Option (RetainedPlanePoint n)) (rewritten : Finset (OldLineName n)),
      rewritten.card ≤ 1 ∧ Finset.univ.filter (fun i => mask (0,z) i = 0) ⊆
        oldPointTurnoffs (absoluteDimensionNumerics 45 n hn).positive p₁ ∪
        oldPointTurnoffs (absoluteDimensionNumerics 45 n hn).positive p₂ ∪
        (Incidence.activeSiteNames χ (foot z)).image line ∪ rewritten) :
    ∃ κ > (0 : ℝ), ∃ a > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ a → ε ∈ U ∧ ∀ z : Z,
      let T := B (ε,z)
      let f := Coefficients.maskedRestriction T (row (ε,z)) (mask (ε,z))
      (∀ s : Finset (OldLineName n), s.card = (31 * n + 9) / 10 → ∀ v : V,
        T v = 0 → κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (mask (ε,z) i * row (ε,z) i v) ^ 2) ∧
      (∀ s : Finset (OldLineName n), (31 * n + 9) / 10 ≤ s.card →
        Submodule.span ℝ (Set.range fun i : s => f i.val) = ⊤) ∧
      ∀ s : Finset (OldLineName n), s.card ≤ (31 * n + 9) / 10 →
        CompletedListFloor f s ((31 * n + 9) / 10) κ ∧
        (Module.finrank ℝ T.toLinearMap.ker = 2 * n - 1 → 7 * n / 5 ≤ s.card →
          2 * (n / 20) + 8 < Module.finrank ℝ (Stress.markedRowSpan f s)) := by
  classical
  have h := absoluteDimensionNumerics 45 n hn
  have hp : 0 < n := h.positive
  have hs := h.scores 0 (Nat.zero_le _) 0 (Nat.zero_le _) (46 * ceilSqrt n) (le_refl _)
  have hsites (x : M) : (Incidence.activeSiteNames χ x).card ≤ 35 * ceilSqrt n := by
    simpa using activeTargetCount_le hp (Incidence.activeSiteNames χ x) id color (hunq x)
  have hraw := Coefficients.rawDeletionExclusion_of_projective_ordinary
    (fun x i => (pair x (old x i)).toLinearMap) (fun x i => (optional x i).toLinearMap)
    protectedNames (35 * ceilSqrt n) ((123 * n + 39) / 40) hregular
  have hloss (z : Z) : (Finset.univ.filter fun i => mask (0,z) i = 0).card ≤ 46 * ceilSqrt n := by
    obtain ⟨p₁, p₂, rewritten, hone, hmask⟩ := hcover z
    exact oldMaskCount_le hp p₁ p₂ (Incidence.activeSiteNames χ (foot z)) line color
      (hunq (foot z)) rewritten _ hone hmask
  obtain ⟨κ,hκ,a,ha,hfloor⟩ := Coefficients.master_masked_floor_interval foot target χ pair old optional
    receiver diag hdiag δ code detector harmonic (35 * ceilSqrt n) ((123 * n + 39) / 40)
    (46 * ceilSqrt n) ((31 * n + 9) / 10) hs.fixed hsites hraw U hU B row mask hB hr hm hmaster hoptional hloss
  have hsize : (31 * n + 9) / 10 ≤ Fintype.card (OldLineName n) := by
    simp only [OldLineName, Fintype.card_sum, Fintype.card_fin]; omega
  refine ⟨κ, hκ, a, ha, ?_⟩
  intro ε hε
  obtain ⟨hmem, hnamed⟩ := hfloor ε hε
  refine ⟨hmem, ?_⟩
  intro z
  have hf := fun s hcard v hv => hnamed s hcard z v hv
  obtain ⟨hspan, hcomp⟩ := Coefficients.masked_activation_and_completion
    (B (ε,z)) (row (ε,z)) (mask (ε,z)) ((31 * n + 9) / 10) hsize κ hκ hf
  refine ⟨hf, hspan, ?_⟩
  intro s hcard
  obtain ⟨hsub, hrank⟩ := hcomp s hcard
  refine ⟨hsub, ?_⟩
  intro hw hlarge
  rw [hw] at hrank
  have hsecond := hs.secondMark
  omega

end MarkedScores

end CriticalEmbedding.Endpoint
