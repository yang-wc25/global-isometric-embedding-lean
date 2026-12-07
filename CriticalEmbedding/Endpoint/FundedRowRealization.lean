import CriticalEmbedding.Endpoint.RetainedRowDimension
import CriticalEmbedding.Incidence.PairPayment
import CriticalEmbedding.Incidence.FundedRegisterRows

/-!
# Matrices of the named funded measurements

The two copies at lines 422–438 share `u,v,u+v` and have different private
elementary coordinates. Each unordered pair has just one private diagonal
and two directed shifts. This file forms the individual rows by these
formulas and evaluates them using the columns of one material matrix.
Lines 899–921 use the unchanged rows at zero measuring coupling. The
additional receiver in the positive-coupling payment at lines 793–813
is retained in the separate real payment identity below.
-/

noncomputable section
open scoped BigOperators Classical

namespace CriticalEmbedding.Endpoint

/-- There is one private diagonal per unordered pair. A shifted slot is
directed: its first primary supplies the true character, and both orders
use the very same unordered private coordinate. -/
inductive FundedMeasurement (n : ℕ) where
  | five (family copy : Fin 2) (p : FundedPrimary n) (color : Fin (fundedColors n)) (t : Fin 5)
  | donor (family copy : Fin 2) (pair : FundedPrimaryPair n)
  | shifted (family copy : Fin 2) (p q : FundedPrimary n) (different : p ≠ q)

/-- Directed shifts may differ between copies and between the two directions. -/
abbrev FundedShift (n : ℕ) (K : Type*) := Fin 2 → Fin 2 → FundedPrimary n → FundedPrimary n → K

def fundedPrivatePair {n : ℕ} (p q : FundedPrimary n) (h : p ≠ q) : FundedPrimaryPair n :=
  ⟨{p, q}, by simp [h]⟩

/-- The public character bank of either family. Each group has two
elementary coordinates, with the third primary equal to their sum. -/
def publicReading {n : ℕ} {O W : Type*} [AddCommGroup W]
    (a : Fin 2) (p : FundedPrimary n) (columns : FundedVertex n O → W) : W :=
  if p.2 = 0 then columns (.publicInput a p.1 0)
  else if p.2 = 1 then columns (.publicInput a p.1 1)
  else columns (.publicInput a p.1 0) + columns (.publicInput a p.1 1)

/-- The first of a named funded measurement. The same function acts on a
formal coordinate list, on numerical elementary readings and on the
actual covectors of a possibly rank-deficient material substitution. -/
def FundedMeasurement.read {n : ℕ} {O K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (slot : FundedMeasurement n) (shift : FundedShift n K) (columns : FundedVertex n O → W) : W :=
  match slot with
  | .five a c p color t =>
    columns (.quintuple a c p color 0) + (t.val : K) • columns (.quintuple a c p color 1) +
      (t.val : K) ^ 3 • publicReading a p columns
  | .donor a c pair => columns (.pairPrivate a c pair)
  | .shifted a c p q h => publicReading a p columns -
      shift a c p q • columns (.pairPrivate a c (fundedPrivatePair p q h))

def FundedMeasurement.shape {n : ℕ} {O : Type*} (hn : 0 < n) :
    FundedMeasurement n → RetainedRowShape n O hn
  | .five a c p color _ => .quintuple a c p color
  | .donor a c s => .single (.pairPrivate a c s)
  | .shifted a c p q h => .triple a c p q h

private theorem publicReading_map {n : ℕ} {O K W Y : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y] (a : Fin 2) (p : FundedPrimary n) (L : W →ₗ[K] Y)
    (cols : FundedVertex n O → W) : L (publicReading a p cols) = publicReading a p (fun v => L (cols v)) := by
  by_cases h₀ : p.2 = 0 <;> by_cases h₁ : p.2 = 1 <;> simp [publicReading, h₀, h₁]

/-- All funded firsts commute with linear substitution, including arbitrary
restrictions to a material plane and the common linear map on a register. -/
theorem FundedMeasurement.read_map {n : ℕ} {O K W Y : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y] (slot : FundedMeasurement n) (shift : FundedShift n K)
    (L : W →ₗ[K] Y) (cols : FundedVertex n O → W) :
    L (slot.read shift cols) = slot.read shift (fun v => L (cols v)) := by
  cases slot <;> simp only [FundedMeasurement.read, map_sub, map_add, map_smul, publicReading_map]

/-- Kronecker input for a named vertex on the retained coordinates. A minor
may have dropped this vertex, in which case this coefficient column is zero. -/
def fundedCoordinate {n : ℕ} {O ι K : Type*} [Field K]
    (name : ι → FundedVertex n O) (v : FundedVertex n O) : ι → K :=
  fun i => if name i = v then 1 else 0

/-- Coefficient first used when synthesizing the sparse table. -/
def FundedMeasurement.coefficient {n : ℕ} {O ι K : Type*} [Field K]
    (slot : FundedMeasurement n) (shift : FundedShift n K) (name : ι → FundedVertex n O) : ι → K :=
  slot.read shift (fun v => fundedCoordinate name v)

/-- Bilinear transpose product over the coefficient field. In particular
no complex conjugate appears on complex material planes. -/
def fundedOuter {ι κ K : Type*} [Field K] (x : ι → K) (y : κ → K) : Matrix ι κ K :=
  Matrix.of (fun i j => x i * y j)

def FundedMeasurement.matrix {n : ℕ} {O ι K : Type*} [Field K]
    (slot : FundedMeasurement n) (shift : FundedShift n K) (name : ι → FundedVertex n O) : Matrix ι ι K :=
  fundedOuter (slot.coefficient shift name) (slot.coefficient shift name)

@[simp] theorem fundedOuter_apply {ι κ K : Type*} [Field K] (x : ι → K) (y : κ → K) (i : ι) (j : κ) :
    fundedOuter x y i j = x i * y j := rfl

/-- The installed square is symmetric in the real and complex tests alike. -/
theorem FundedMeasurement.matrix_isSymm {n : ℕ} {O ι K : Type*} [Field K]
    (slot : FundedMeasurement n) (shift : FundedShift n K) (name : ι → FundedVertex n O) :
    (slot.matrix shift name).IsSymm := by
  ext i j
  exact mul_comm _ _

private theorem primary_mem_of_incident {n : ℕ} {O : Type*} (a : Fin 2)
    (g : Fin (fundedGroups n)) (j tag : Fin 2) :
    (FundedVertex.publicInput (O := O) a g j) ∈ primaryFootprint a (incidentPrimary g j tag) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ⟨j, tag, rfl, rfl⟩⟩

private theorem publicCoordinate_off_primary {n : ℕ} {O ι K : Type*} [Field K]
    (a : Fin 2) (p : FundedPrimary n) (name : ι → FundedVertex n O) (i : ι)
    (hout : name i ∉ primaryFootprint a p) :
    publicReading a p (fun v => fundedCoordinate (K := K) name v) i = 0 := by
  rcases p with ⟨g, b⟩
  fin_cases b
  · have h : name i ≠ .publicInput a g 0 := fun he => hout (he.symm ▸ primary_mem_of_incident a g 0 0)
    simp [publicReading, fundedCoordinate, h]
  · have h : name i ≠ .publicInput a g 1 := fun he => hout (he.symm ▸ primary_mem_of_incident a g 1 0)
    simp [publicReading, fundedCoordinate, h]
  · have hu : name i ≠ .publicInput a g 0 := fun he => hout (he.symm ▸ primary_mem_of_incident a g 0 1)
    have hv : name i ≠ .publicInput a g 1 := fun he => hout (he.symm ▸ primary_mem_of_incident a g 1 1)
    simp [publicReading, fundedCoordinate, hu, hv]

/-- No shape assumption is supplied by the caller. Every coordinate
outside the row's actual footprint vanishes by the named first formula. -/
theorem FundedMeasurement.coefficient_off_shape {n : ℕ} {O ι K : Type*} [Field K]
    (hn : 0 < n) (slot : FundedMeasurement n) (shift : FundedShift n K)
    (name : ι → FundedVertex n O) (i : ι) (hout : name i ∉ (slot.shape hn).footprint) :
    slot.coefficient shift name i = 0 := by
  cases slot with
  | five a c p color t =>
    change name i ∉ quintupleFootprint a c p color at hout
    have hpublic : name i ∉ primaryFootprint a p := fun h => hout (Finset.mem_union_left _ h)
    have hprivate (k : Fin 2) : name i ≠ .quintuple a c p color k := by
      intro he
      apply hout (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, he.symm⟩))
    have hp := publicCoordinate_off_primary (K := K) a p name i hpublic
    change fundedCoordinate name (.quintuple a c p color 0) i +
      (t.val : K) * fundedCoordinate name (.quintuple a c p color 1) i +
      (t.val : K) ^ 3 * publicReading a p (fun v => fundedCoordinate name v) i = 0
    rw [hp]
    simp [fundedCoordinate, hprivate]
  | donor a c s =>
    have h : name i ≠ .pairPrivate a c s := by simpa [FundedMeasurement.shape, RetainedRowShape.footprint] using hout
    simp [FundedMeasurement.coefficient, FundedMeasurement.read, fundedCoordinate, h]
  | shifted a c p q h =>
    change name i ∉ pairFootprint a c p q h at hout
    have hpub : name i ∉ primaryFootprint a p := fun h' => hout (Finset.mem_insert_of_mem h')
    have hpriv : name i ≠ .pairPrivate a c (fundedPrivatePair p q h) := by
      intro he
      apply hout
      rw [he]
      exact Finset.mem_insert_self _ _
    have hp := publicCoordinate_off_primary (K := K) a p name i hpub
    change publicReading a p (fun v => fundedCoordinate name v) i -
      shift a c p q * fundedCoordinate name (.pairPrivate a c (fundedPrivatePair p q h)) i = 0
    rw [hp]
    simp [fundedCoordinate, hpriv]

/-- Both coordinates of every nonzero matrix entry belong to the actual
shape even after a coordinate restriction or a zero interpolation factor. -/
theorem FundedMeasurement.matrix_entries {n : ℕ} {O ι K : Type*} [Field K]
    (hn : 0 < n) (slot : FundedMeasurement n) (shift : FundedShift n K)
    (name : ι → FundedVertex n O) (i j : ι) (h : slot.matrix shift name i j ≠ 0) :
    name i ∈ (slot.shape hn).footprint ∧ name j ∈ (slot.shape hn).footprint := by
  change slot.coefficient shift name i * slot.coefficient shift name j ≠ 0 at h
  constructor
  · by_contra hout
    exact h (by rw [slot.coefficient_off_shape hn shift name i hout, zero_mul])
  · by_contra hout
    exact h (by rw [slot.coefficient_off_shape hn shift name j hout, mul_zero])

private theorem mul_fundedOuter {ι α β K : Type*} [Field K] [Fintype ι]
    (A : Matrix α ι K) (x : ι → K) (y : β → K) :
    A * fundedOuter x y = fundedOuter (A.mulVec x) y := by
  ext i j
  change (∑ k, A i k * (x k * y j)) = (∑ k, A i k * x k) * y j
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)

private theorem fundedOuter_mul_transpose {ι α β K : Type*} [Field K] [Fintype ι]
    (A : Matrix α ι K) (x : β → K) (y : ι → K) :
    fundedOuter x y * A.transpose = fundedOuter x (A.mulVec y) := by
  ext i j
  change (∑ k, (x i * y k) * A j k) = x i * (∑ k, A j k * y k)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Both factors of a paid product use the same material substitution. -/
theorem fundedOuter_congruence {ι α K : Type*} [Field K] [Fintype ι]
    (A : Matrix α ι K) (x y : ι → K) :
    A * fundedOuter x y * A.transpose = fundedOuter (A.mulVec x) (A.mulVec y) := by
  rw [mul_fundedOuter, fundedOuter_mul_transpose]

/-- A held measurement becomes the square of the specified material first.
Each material elementary first is the very column selected by its name. -/
theorem FundedMeasurement.matrix_material {n : ℕ} {O ι α K : Type*} [Field K] [Fintype ι]
    (slot : FundedMeasurement n) (shift : FundedShift n K) (name : ι → FundedVertex n O)
    (A : Matrix α ι K) :
    let first := slot.read shift (fun v => A.mulVec (fundedCoordinate name v))
    A * slot.matrix shift name * A.transpose = fundedOuter first first := by
  dsimp only [FundedMeasurement.matrix]
  rw [fundedOuter_congruence]
  have ht : A.mulVec (slot.coefficient shift name) =
      slot.read shift (fun v => A.mulVec (fundedCoordinate name v)) :=
    slot.read_map shift A.mulVecLin (fun v => fundedCoordinate name v)
  rw [ht]

/-- The actual column obtained by substituting a matrix on the retained
coordinates. If the name occurs at `j`, its reading is literally the
`j`-th column, even if the material firsts are dependent. -/
theorem fundedCoordinate_mulVec {n : ℕ} {O ι α K : Type*} [Fintype ι] [Field K]
    (name : ι ↪ FundedVertex n O) (A : Matrix α ι K) (j : ι) (i : α) :
    A.mulVec (fundedCoordinate name (name j)) i = A i j := by
  classical
  simp [Matrix.mulVec, dotProduct, fundedCoordinate, name.injective.eq_iff]

/-- Matrix of the actual square evaluations on a single given frame of
material stress forms. A row uses the same material matrix and input
covectors as its formal matrix congruence. -/
def fundedMaterialTable {n m v a d : ℕ} {O K : Type*} [Field K]
    (name : Fin v → FundedVertex n O) (shift : FundedShift n K) (slot : Fin m → FundedMeasurement n)
    (A : Matrix (Fin a) (Fin v) K)
    (Q : Fin d → (Fin a → K) →ₗ[K] (Fin a → K) →ₗ[K] K) : Matrix (Fin m) (Fin d) K :=
  Matrix.of (fun r b =>
    let first := (slot r).read shift (fun z => A.mulVec (fundedCoordinate name z))
    Q b first first)

/-- The linear combination of stress-frame elements is tested on the same
physical square, including when the selected material plane is proper. -/
theorem fundedMaterialTable_mulVec {n m v a d : ℕ} {O K : Type*} [Field K]
    (name : Fin v → FundedVertex n O) (shift : FundedShift n K) (slot : Fin m → FundedMeasurement n)
    (A : Matrix (Fin a) (Fin v) K)
    (Q : Fin d → (Fin a → K) →ₗ[K] (Fin a → K) →ₗ[K] K) (u : Fin d → K) (r : Fin m) :
    let first := (slot r).read shift (fun z => A.mulVec (fundedCoordinate name z))
    (fundedMaterialTable name shift slot A Q).mulVec u r = (∑ b, u b • Q b) first first := by
  dsimp only
  simp [fundedMaterialTable, Matrix.mulVec, dotProduct, LinearMap.sum_apply, mul_comm]

/-- On a genuine receiver plateau the additional first `ε t² v` is part
of each of the five measured squares. The returned tangent reads the
same primary as the uncoupled formal row. -/
theorem fundedQuintuple_material_payment {n : ℕ} {O α : Type*}
    (cols : FundedVertex n O → α → ℝ) (a c : Fin 2) (p : FundedPrimary n) (color : Fin (fundedColors n))
    (v : α → ℝ) (ε : ℝ) :
    let B := cols (.quintuple a c p color 0)
    let D := cols (.quintuple a c p color 1)
    let β := publicReading a p cols
    (Matrix.of fun i j => Incidence.Funded.fourthDifference (fun t =>
      Incidence.Funded.covectorSquare (Incidence.Funded.quintupleFirst B D v β ε t) i j)) =
      ε ^ 2 • Incidence.Funded.covectorSquare v +
        Incidence.Funded.symProduct β (fun i => 2 * D i + 20 * ε * v i + 65 * β i) := by
  exact Incidence.Funded.quintuple_payment α _ _ _ _ _

/-- The two directed shifts use one private donor. The paid product is the
actual symmetric product, including its factor `1/2`; the elected wall
is the only divisor in this identity. -/
theorem fundedPair_material_payment {n : ℕ} {O α : Type*}
    (cols : FundedVertex n O → α → ℝ) (a c : Fin 2) (p q : FundedPrimary n) (hpq : p ≠ q)
    (shift : FundedShift n ℝ) (k l : ℝ) (hwall : k * shift a c p q + l * shift a c q p ≠ 0) :
    let u := publicReading a p cols
    let v := publicReading a q cols
    let e := (FundedMeasurement.donor a c (fundedPrivatePair p q hpq)).read shift cols
    let C := shift a c p q
    let D := shift a c q p
    Incidence.Funded.symProduct u v = (C * D) • Incidence.Funded.covectorSquare e -
      (k * D / (k * C + l * D)) • Incidence.Funded.covectorSquare
        ((FundedMeasurement.shifted a c p q hpq).read shift cols) -
      (l * C / (k * C + l * D)) • Incidence.Funded.covectorSquare
        ((FundedMeasurement.shifted a c q p (Ne.symm hpq)).read shift cols) +
      (k * C + l * D)⁻¹ • Incidence.Funded.symProduct (fun i => k * u i + l * v i)
        (fun i => D * u i + C * v i - 2 * C * D * e i) := by
  have he : fundedPrivatePair q p (Ne.symm hpq) = fundedPrivatePair p q hpq :=
    fundedPrimaryPair_swap q p (Ne.symm hpq)
  dsimp only [FundedMeasurement.read]
  rw [he]
  exact Incidence.Funded.pair_payment_of_ne_zero _ _ _ k l _ _ hwall

/-- Symmetry is automatic for every combination of the actual formal
squares. No rank exclusion is used in this fact. -/
theorem fundedCombination_isSymm {n m v : ℕ} {O K : Type*} [Field K]
    (name : Fin v → FundedVertex n O) (shift : FundedShift n K) (slot : Fin m → FundedMeasurement n)
    (c : Fin m → K) : (fundedFormalCombination (fun r => (slot r).matrix shift name) c).IsSymm := by
  ext i j
  change (∑ r, c r • (slot r).matrix shift name) j i = (∑ r, c r • (slot r).matrix shift name) i j
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro r _
  change c r * ((slot r).coefficient shift name j * (slot r).coefficient shift name i) =
    c r * ((slot r).coefficient shift name i * (slot r).coefficient shift name j)
  ring

/-- Apply the actual row-count theorem to the material evaluation table.
The readout, the symmetric formal matrices and their supports all come
from `slot`, `name`, `A`, `Q`. The hypothesis on formal rank concerns only
the actual left relations after material substitution. -/
theorem fundedMaterialKernel_bound {n m v a d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ↪ FundedVertex n O) (shift : FundedShift n ℂ)
    (slot : Fin m → FundedMeasurement n) (A : Matrix (Fin a) (Fin v) ℂ)
    (Q : Fin d → (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ) →ₗ[ℂ] ℂ)
    (hfaith : Function.Injective (fundedFormalCombination (fun r => (slot r).matrix shift name)))
    (hrank : ∀ c ∈ (fundedMaterialTable name shift slot A Q).transpose.mulVecLin.ker,
      (fundedFormalCombination (fun r => (slot r).matrix shift name) c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (color : Site → Fin (fundedColors n))
    (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 2)
      (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores ≤ 8 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores) ≤
      extra + 13579 * ceilSqrt n := by
  exact retainedDirectionKernel_of_shapes hn name (fun r => (slot r).shape hn)
    (fundedMaterialTable name shift slot A Q) (fun r => (slot r).matrix shift name) hfaith
    (fun r i j h => (slot r).matrix_entries hn shift name i j h)
    (fun t ht => ⟨fundedCombination_isSymm name shift slot t, hrank t ht⟩)
    scores active target color hunq hinventory hstalls

section PrivateCoordinates

/-- A component of the primary having formal coefficient one. This is the
first public input for `u+v` and the matching singleton input otherwise. -/
private def publicPivot {n : ℕ} {O : Type*} (a : Fin 2) (p : FundedPrimary n) : FundedVertex n O :=
  .publicInput a p.1 (if p.2 = 1 then 1 else 0)

private theorem five_private_zero {n : ℕ} {O : Type*} (shift : FundedShift n ℂ) (a c : Fin 2)
    (p : FundedPrimary n) (color : Fin (fundedColors n)) (t : Fin 5) :
    (FundedMeasurement.five a c p color t).coefficient shift (id : FundedVertex n O → _)
      (.quintuple a c p color 0) = 1 := by
  rcases p with ⟨g, b⟩
  fin_cases b <;> simp [FundedMeasurement.coefficient, FundedMeasurement.read, publicReading, fundedCoordinate]

private theorem five_private_one {n : ℕ} {O : Type*} (shift : FundedShift n ℂ) (a c : Fin 2)
    (p : FundedPrimary n) (color : Fin (fundedColors n)) (t : Fin 5) :
    (FundedMeasurement.five a c p color t).coefficient shift (id : FundedVertex n O → _)
      (.quintuple a c p color 1) = (t.val : ℂ) := by
  rcases p with ⟨g, b⟩
  fin_cases b <;> simp [FundedMeasurement.coefficient, FundedMeasurement.read, publicReading, fundedCoordinate]

private theorem five_public_pivot {n : ℕ} {O : Type*} (shift : FundedShift n ℂ) (a c : Fin 2)
    (p : FundedPrimary n) (color : Fin (fundedColors n)) (t : Fin 5) :
    (FundedMeasurement.five a c p color t).coefficient shift (id : FundedVertex n O → _)
      (publicPivot a p) = (t.val : ℂ) ^ 3 := by
  rcases p with ⟨g, b⟩
  fin_cases b <;> simp [FundedMeasurement.coefficient, FundedMeasurement.read, publicReading, fundedCoordinate, publicPivot]

/-- The private entries recover all five complex coefficients. It suffices
for the two private matrix rows to vanish; the common public-public block
is unconstrained. The five equations are moments of orders 0 through 4. -/
theorem quintupleCoefficients_of_privateRows {n : ℕ} {O : Type*} (shift : FundedShift n ℂ)
    (a c : Fin 2) (p : FundedPrimary n) (color : Fin (fundedColors n)) (w : Fin 5 → ℂ)
    (h : ∀ (j : Fin 2) (x : FundedVertex n O),
      (∑ t : Fin 5, w t • (FundedMeasurement.five a c p color t).matrix shift id)
        (.quintuple a c p color j) x = 0) : w = 0 := by
  have h₀ := h 0 (.quintuple a c p color 0)
  have h₁ := h 0 (.quintuple a c p color 1)
  have h₂ := h 1 (.quintuple a c p color 1)
  have h₃ := h 0 (publicPivot a p)
  have h₄ := h 1 (publicPivot a p)
  simp only [Matrix.sum_apply, Matrix.smul_apply, FundedMeasurement.matrix, fundedOuter_apply,
    smul_eq_mul, five_private_zero, five_private_one, five_public_pivot] at h₀ h₁ h₂ h₃ h₄
  norm_num [Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄
  funext t
  change w t = (0 : ℂ)
  fin_cases t
  · change w 0 = 0
    linear_combination h₀ - (25/12 : ℂ) * h₁ + (35/24 : ℂ) * h₂ - (5/12 : ℂ) * h₃ + (1/24 : ℂ) * h₄
  · change w 1 = 0
    linear_combination 4 * h₁ - (13/3 : ℂ) * h₂ + (3/2 : ℂ) * h₃ - (1/6 : ℂ) * h₄
  · change w 2 = 0
    linear_combination -3 * h₁ + (19/4 : ℂ) * h₂ - 2 * h₃ + (1/4 : ℂ) * h₄
  · change w 3 = 0
    linear_combination (4/3 : ℂ) * h₁ - (7/3 : ℂ) * h₂ + (7/6 : ℂ) * h₃ - (1/6 : ℂ) * h₄
  · change w 4 = 0
    linear_combination -(1/4 : ℂ) * h₁ + (11/24 : ℂ) * h₂ - (1/4 : ℂ) * h₃ + (1/24 : ℂ) * h₄

private def primaryEntry (b : Fin 3) (j : Fin 2) : ℂ :=
  if b.val = 2 ∨ b.val = j.val then 1 else 0

private theorem publicCoefficient_at_input {n : ℕ} {O : Type*} (a : Fin 2) (p : FundedPrimary n)
    (g : Fin (fundedGroups n)) (j : Fin 2) :
    publicReading a p (fun v => fundedCoordinate (K := ℂ) (id : FundedVertex n O → _) v)
      (.publicInput a g j) = if g = p.1 then primaryEntry p.2 j else 0 := by
  rcases p with ⟨g', b⟩
  by_cases hg : g = g'
  · subst g'
    fin_cases b <;> fin_cases j <;> norm_num [publicReading, primaryEntry, fundedCoordinate]
  · fin_cases b <;> fin_cases j <;> simp [publicReading, fundedCoordinate, hg]

/-- Distinct primaries are independent as formal covectors even when they
share their public group. The test uses the two actual public components,
so the presence of the derived character is explicit. -/
private theorem distinctPrimary_coefficients {n : ℕ} (p q : FundedPrimary n) (hpq : p ≠ q) (s t : ℂ)
    (h : ∀ (g : Fin (fundedGroups n)) (j : Fin 2),
      s * (if g = p.1 then primaryEntry p.2 j else 0) +
      t * (if g = q.1 then primaryEntry q.2 j else 0) = 0) : s = 0 ∧ t = 0 := by
  rcases p with ⟨gp,b⟩
  rcases q with ⟨gq,d⟩
  by_cases he : gp = gq
  · subst gq
    have h₀ := h gp 0
    have h₁ := h gp 1
    fin_cases b <;> fin_cases d
    all_goals first
      | exact (hpq rfl).elim
      | norm_num [primaryEntry] at h₀ h₁
        constructor <;> first | exact h₀ | exact h₁ | linear_combination h₀ - h₁ | linear_combination h₁ - h₀
  · have hb := h gp (if b = 1 then 1 else 0)
    have hd := h gq (if d = 1 then 1 else 0)
    fin_cases b <;> fin_cases d <;> norm_num [he, Ne.symm he, primaryEntry] at hb hd <;> exact ⟨hb,hd⟩

private theorem publicCoefficient_at_pair {n : ℕ} {O : Type*} (a c : Fin 2)
    (p : FundedPrimary n) (s : FundedPrimaryPair n) :
    publicReading a p (fun v => fundedCoordinate (K := ℂ) (id : FundedVertex n O → _) v)
      (.pairPrivate a c s) = 0 := by
  rcases p with ⟨g,b⟩
  fin_cases b <;> simp [publicReading, fundedCoordinate]

private theorem shifted_at_public {n : ℕ} {O : Type*} (shift : FundedShift n ℂ) (a c : Fin 2)
    (p q : FundedPrimary n) (hpq : p ≠ q) (g : Fin (fundedGroups n)) (j : Fin 2) :
    (FundedMeasurement.shifted a c p q hpq).coefficient shift (id : FundedVertex n O → _) (.publicInput a g j) =
    if g = p.1 then primaryEntry p.2 j else 0 := by
  change _ - shift a c p q * fundedCoordinate id (.pairPrivate a c (fundedPrivatePair p q hpq)) (.publicInput a g j) = _
  rw [publicCoefficient_at_input (O := O)]
  simp [fundedCoordinate]

private theorem shifted_at_donor {n : ℕ} {O : Type*} (shift : FundedShift n ℂ) (a c : Fin 2)
    (p q : FundedPrimary n) (hpq : p ≠ q) :
    (FundedMeasurement.shifted a c p q hpq).coefficient shift (id : FundedVertex n O → _)
      (.pairPrivate a c (fundedPrivatePair p q hpq)) = -shift a c p q := by
  change _ - shift a c p q * fundedCoordinate id _ _ = _
  rw [publicCoefficient_at_pair (O := O)]
  simp [fundedCoordinate]

/-- The diagonal donor and both directed-shift coefficients are recovered
from their one private matrix row. No inverse of a Gram matrix and no
independence of the substituted material firsts is required. -/
theorem tripleCoefficients_of_privateRow {n : ℕ} {O : Type*} (shift : FundedShift n ℂ)
    (a c : Fin 2) (p q : FundedPrimary n) (hpq : p ≠ q)
    (hc : shift a c p q ≠ 0) (hd : shift a c q p ≠ 0) (w₀ w₁ w₂ : ℂ)
    (h : ∀ x : FundedVertex n O,
      (w₀ • (FundedMeasurement.donor a c (fundedPrivatePair p q hpq)).matrix shift (id : FundedVertex n O → _) +
       w₁ • (FundedMeasurement.shifted a c p q hpq).matrix shift (id : FundedVertex n O → _) +
       w₂ • (FundedMeasurement.shifted a c q p (Ne.symm hpq)).matrix shift (id : FundedVertex n O → _) :
         Matrix (FundedVertex n O) (FundedVertex n O) ℂ)
         (.pairPrivate a c (fundedPrivatePair p q hpq)) x = 0) : w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0 := by
  have he : fundedPrivatePair p q hpq = fundedPrivatePair q p (Ne.symm hpq) := fundedPrimaryPair_swap p q hpq
  have hback : (FundedMeasurement.shifted a c q p (Ne.symm hpq)).coefficient shift
      (id : FundedVertex n O → _) (.pairPrivate a c (fundedPrivatePair p q hpq)) = -shift a c q p := by
    rw [he]; exact shifted_at_donor shift a c q p (Ne.symm hpq)
  have hd₀ : (FundedMeasurement.donor a c (fundedPrivatePair p q hpq)).coefficient shift
      (id : FundedVertex n O → _) (.pairPrivate a c (fundedPrivatePair p q hpq)) = 1 := by
    simp [FundedMeasurement.coefficient, FundedMeasurement.read, fundedCoordinate]
  have hdg (g : Fin (fundedGroups n)) (j : Fin 2) :
      (FundedMeasurement.donor a c (fundedPrivatePair p q hpq)).coefficient shift
        (id : FundedVertex n O → _) (.publicInput a g j) = 0 := by
    simp [FundedMeasurement.coefficient, FundedMeasurement.read, fundedCoordinate]
  have hcoeff := distinctPrimary_coefficients p q hpq (w₁ * -shift a c p q) (w₂ * -shift a c q p) (by
    intro g j
    have hx := h (.publicInput a g j)
    simp only [Matrix.add_apply, Matrix.smul_apply, FundedMeasurement.matrix, fundedOuter_apply,
      smul_eq_mul, hd₀, hdg, shifted_at_donor, hback, shifted_at_public, mul_zero,
      zero_add] at hx
    simpa only [mul_assoc] using hx)
  have h₁ : w₁ = 0 := (mul_eq_zero.mp hcoeff.1).resolve_right (neg_ne_zero.mpr hc)
  have h₂ : w₂ = 0 := (mul_eq_zero.mp hcoeff.2).resolve_right (neg_ne_zero.mpr hd)
  have hdiag := h (.pairPrivate a c (fundedPrivatePair p q hpq))
  simp only [h₁, h₂, zero_smul, add_zero, Matrix.smul_apply, FundedMeasurement.matrix, fundedOuter_apply,
    smul_eq_mul, hd₀, mul_one] at hdiag
  exact ⟨hdiag,h₁,h₂⟩


private def fiveNames {n : ℕ} (a c : Fin 2) (p : FundedPrimary n) (color : Fin (fundedColors n)) :
    Fin 5 ↪ FundedMeasurement n := ⟨.five a c p color, fun _ _ h => by cases h; rfl⟩

private def threeNames {n : ℕ} (a c : Fin 2) (p q : FundedPrimary n) (h : p ≠ q) : Fin 3 ↪ FundedMeasurement n :=
  ⟨fun j => if j = 0 then .donor a c (fundedPrivatePair p q h) else
      if j = 1 then .shifted a c p q h else .shifted a c q p (Ne.symm h), by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [h, Ne.symm h] at he ⊢⟩

private theorem no_private_in_primary {n : ℕ} {O : Type*} (a : Fin 2) (p : FundedPrimary n)
    (x : FundedVertex n O) (hx : ∀ g j, x ≠ .publicInput a g j) : x ∉ primaryFootprint a p := by
  intro h
  obtain ⟨j, _, he, _⟩ := (Finset.mem_filter.mp h).2
  exact hx _ j he

private theorem fiveNames_of_private_member {n : ℕ} {O : Type*} (hn : 0 < n) (a c : Fin 2)
    (p : FundedPrimary n) (color : Fin (fundedColors n)) (j : Fin 2) (s : FundedMeasurement n)
    (h : (FundedVertex.quintuple (O := O) a c p color j) ∈ (s.shape hn).footprint) :
    s ∈ Set.range (fiveNames a c p color) := by
  cases s with
  | five a' c' p' color' t =>
    rcases Finset.mem_union.mp h with hpub | hpriv
    · exact (no_private_in_primary _ _ _ (by intros; simp) hpub).elim
    · obtain ⟨j', _, he⟩ := Finset.mem_image.mp hpriv
      cases he
      exact ⟨t,rfl⟩
  | donor a' c' s =>
    have he := Finset.mem_singleton.mp h
    cases he
  | shifted a' c' p' q' h' =>
    rcases Finset.mem_insert.mp h with he | he
    · cases he
    · exact (no_private_in_primary _ _ _ (by intros; simp) he).elim

private theorem threeNames_of_private_member {n : ℕ} {O : Type*} (hn : 0 < n) (a c : Fin 2)
    (p q : FundedPrimary n) (hpq : p ≠ q) (s : FundedMeasurement n)
    (h : (FundedVertex.pairPrivate (O := O) a c (fundedPrivatePair p q hpq)) ∈ (s.shape hn).footprint) :
    s ∈ Set.range (threeNames a c p q hpq) := by
  cases s with
  | five a' c' p' color t =>
    rcases Finset.mem_union.mp h with hpub | hpriv
    · exact (no_private_in_primary _ _ _ (by intros; simp) hpub).elim
    · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hpriv
      cases he
  | donor a' c' s =>
    have he := Finset.mem_singleton.mp h
    cases he
    exact ⟨0,rfl⟩
  | shifted a' c' r t hrt =>
    rcases Finset.mem_insert.mp h with he | hpub
    · obtain ⟨ha,hc,hpair⟩ := FundedVertex.pairPrivate.inj he
      subst a'; subst c'
      have hs : ({p,q} : Finset (FundedPrimary n)) = {r,t} := congrArg Subtype.val hpair
      have hr : r ∈ ({p,q} : Finset (FundedPrimary n)) := by rw [hs]; simp
      have ht : t ∈ ({p,q} : Finset (FundedPrimary n)) := by rw [hs]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr ht
      rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
      · exact (hrt rfl).elim
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact (hrt rfl).elim
    · exact (no_private_in_primary _ _ _ (by intros; simp) hpub).elim

private def slotWeight {I X : Type*} [Fintype I] (s : I ↪ X) (w : I → ℂ) (x : X) : ℂ :=
  ∑ i, if s i = x then w i else 0

private theorem slotWeight_at {I X : Type*} [Fintype I] (s : I ↪ X) (w : I → ℂ) (i : I) :
    slotWeight s w (s i) = w i := by simp [slotWeight, s.injective.eq_iff]

/-- Missing row names receive weight zero, before testing in a complete
five- or three-slot block. No extension of the material row matrix is made. -/
private theorem blockSum {I B X : Type*} [Fintype I] [Fintype B] (s : I ↪ X) (b : B ↪ X)
    (w : I → ℂ) (f : X → ℂ) (hout : ∀ x, x ∉ Set.range b → f x = 0) :
    ∑ j, slotWeight s w (b j) * f (b j) = ∑ i, w i * f (s i) := by
  simp only [slotWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : s i ∈ Set.range b
  · obtain ⟨k,hk⟩ := hr
    rw [←hk]
    simp [b.injective.eq_iff, mul_ite, ite_mul]
  · have hne (j : B) : s i ≠ b j := fun he => hr ⟨j,he.symm⟩
    simp [hne, hout _ hr]

private theorem coefficient_at_named_point {n : ℕ} {O ι : Type*} (s : FundedMeasurement n)
    (shift : FundedShift n ℂ) (name : ι → FundedVertex n O) (i : ι) :
    s.coefficient shift name i = s.coefficient shift id (name i) := by
  cases s <;> unfold FundedMeasurement.coefficient FundedMeasurement.read <;>
    simp only [publicReading, fundedCoordinate] <;> first | rfl | split_ifs <;> rfl

/-- The funded private matrix coordinates. Arbitrary public-public background
blocks and the original incidence table avoid these private coordinates. -/
def FundedVertex.IsPaymentPrivate {n : ℕ} {O : Type*} : FundedVertex n O → Prop
  | .quintuple .. => True
  | .pairPrivate .. => True
  | _ => False

/-- Recover all coefficients of any sublist from its private rows. Slots
omitted from that sublist receive zero during the five- and three-entry
inversions. Coordinates of different copies are separated by their names. -/
theorem fundedCoefficients_of_privateRows {n m : ℕ} {O : Type*} (hn : 0 < n)
    (shift : FundedShift n ℂ) (hshift : ∀ a c p q, p ≠ q → shift a c p q ≠ 0)
    (slot : Fin m ↪ FundedMeasurement n) (w : Fin m → ℂ)
    (hz : ∀ (i j : FundedVertex n O), i.IsPaymentPrivate →
      ∑ r, w r * (slot r).matrix shift id i j = 0) : w = 0 := by
  let W := slotWeight slot w
  have hlocal {k : ℕ} (b : Fin k ↪ FundedMeasurement n) (i j : FundedVertex n O) (hpriv : i.IsPaymentPrivate)
      (hblock : ∀ s : FundedMeasurement n, i ∈ (s.shape hn).footprint → s ∈ Set.range b) :
      ∑ t, W (b t) * (b t).matrix shift id i j = 0 := by
    refine (blockSum slot b w (fun s => s.matrix shift id i j) ?_).trans (hz i j hpriv)
    intro s hout
    by_contra he
    exact hout (hblock s (s.matrix_entries hn shift id i j he).1)
  have hfive (a c : Fin 2) (p : FundedPrimary n) (color : Fin (fundedColors n)) :
      (fun t => W (.five a c p color t)) = 0 := by
    apply quintupleCoefficients_of_privateRows (O := O) shift
    intro j z
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact hlocal (fiveNames a c p color) (.quintuple a c p color j) z trivial
      (fun s hs => fiveNames_of_private_member hn a c p color j s hs)
  have hthree (a c : Fin 2) (p q : FundedPrimary n) (h : p ≠ q) :
      W (.donor a c (fundedPrivatePair p q h)) = 0 ∧ W (.shifted a c p q h) = 0 ∧
        W (.shifted a c q p (Ne.symm h)) = 0 := by
    apply tripleCoefficients_of_privateRow (O := O) shift a c p q h (hshift _ _ _ _ h) (hshift _ _ _ _ (Ne.symm h))
    intro z
    have hh := hlocal (threeNames a c p q h) (.pairPrivate a c (fundedPrivatePair p q h)) z trivial
      (fun s hs => threeNames_of_private_member hn a c p q h s hs)
    have donor : threeNames a c p q h 0 = .donor a c (fundedPrivatePair p q h) := rfl
    have left : threeNames a c p q h 1 = .shifted a c p q h := rfl
    have right : threeNames a c p q h 2 = .shifted a c q p (Ne.symm h) := rfl
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      donor, left, right, add_assoc] using hh
  have hall (s : FundedMeasurement n) : W s = 0 := by
    cases s with
    | five a c p color t => exact congrFun (hfive a c p color) t
    | donor a c s =>
      obtain ⟨p,q,h,hs⟩ := Finset.card_eq_two.mp s.property
      have he : s = fundedPrivatePair p q h := Subtype.ext hs
      rw [he]; exact (hthree a c p q h).1
    | shifted a c p q h => exact (hthree a c p q h).2.1
  funext r
  exact (slotWeight_at slot w r).symm.trans (hall (slot r))

/-- Distinct funded measurements are jointly independent in the full
elementary coordinates. The equivalence retains the private pivots. A
material map can subsequently be rank deficient. -/
theorem fundedCombination_injective {n m v : ℕ} {O : Type*} (hn : 0 < n)
    (name : Fin v ≃ FundedVertex n O) (shift : FundedShift n ℂ)
    (hshift : ∀ a c p q, p ≠ q → shift a c p q ≠ 0) (slot : Fin m ↪ FundedMeasurement n) :
    Function.Injective (fundedFormalCombination (fun r => (slot r).matrix shift name)) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply fundedCoefficients_of_privateRows (O := O) hn shift hshift slot
  intro i j _
  have hw : fundedFormalCombination (fun r => (slot r).matrix shift name) (x-y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hh := congrArg (fun D : Matrix (Fin v) (Fin v) ℂ => D (name.symm i) (name.symm j)) hw
  change (∑ r, (x-y) r • (slot r).matrix shift name) (name.symm i) (name.symm j) = 0 at hh
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, FundedMeasurement.matrix,
    fundedOuter_apply, coefficient_at_named_point (name := (name : Fin v → FundedVertex n O)),
    name.apply_symm_apply] using hh

/-- Add an already faithful original block without repeating its analysis.
Its entries on private funded rows are zero; its public blocks may be
arbitrary. Equality of the sums first recovers the funded names and then
the original coefficients, on one and the same formal matrix. -/
theorem fundedWithExistingBlock_injective {n m : ℕ} {O X : Type*} (hn : 0 < n)
    (shift : FundedShift n ℂ) (hshift : ∀ a c p q, p ≠ q → shift a c p q ≠ 0)
    (slot : Fin m ↪ FundedMeasurement n)
    (existing : X → Matrix (FundedVertex n O) (FundedVertex n O) ℂ)
    (hinj : Function.Injective existing)
    (hpriv : ∀ x i j, i.IsPaymentPrivate → existing x i j = 0) :
    Function.Injective (fun z : X × (Fin m → ℂ) => existing z.1 + ∑ r, z.2 r • (slot r).matrix shift id) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  change existing x + (∑ r, u r • (slot r).matrix shift id) = existing y + (∑ r, v r • (slot r).matrix shift id) at h
  have huv : u = v := by
    apply sub_eq_zero.mp
    apply fundedCoefficients_of_privateRows (O := O) hn shift hshift slot
    intro i j hi
    have hh := congrArg (fun D : Matrix (FundedVertex n O) (FundedVertex n O) ℂ => D i j) h
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hpriv x i j hi, hpriv y i j hi, zero_add] at hh
    simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hh
  subst v
  exact Prod.ext (hinj (add_right_cancel h)) rfl

end PrivateCoordinates

/-- The endpoint specialization for an actual list of distinct funded
measurements in complete elementary coordinates. Formal injectivity,
symmetry, the shape entries and the identity of the material table are
all provided by the named formulas. -/
theorem realizedFundedKernel_bound {n m v a d extra : ℕ} {O Site : Type*}
    (hn : 0 < n) (name : Fin v ≃ FundedVertex n O) (shift : FundedShift n ℂ)
    (hshift : ∀ f c p q, p ≠ q → shift f c p q ≠ 0) (slot : Fin m ↪ FundedMeasurement n)
    (A : Matrix (Fin a) (Fin v) ℂ) (Q : Fin d → (Fin a → ℂ) →ₗ[ℂ] (Fin a → ℂ) →ₗ[ℂ] ℂ)
    (hrank : ∀ c ∈ (fundedMaterialTable name shift slot A Q).transpose.mulVecLin.ker,
      (fundedFormalCombination (fun r => (slot r).matrix shift name) c).rank ≤ 16)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (color : Site → Fin (fundedColors n))
    (hunq : Set.InjOn color (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra)
    (hstalls : Coefficients.largePrefixStalls (ceilSqrt n / 2)
      (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores ≤ 8 * ceilSqrt n) :
    Module.finrank ℂ (Coefficients.appendedKernel (fundedMaterialTable name shift slot A Q).mulVecLin.ker scores) ≤
      extra + 13579 * ceilSqrt n :=
  fundedMaterialKernel_bound hn name.toEmbedding shift slot A Q (fundedCombination_injective hn name shift hshift slot)
    hrank scores active target color hunq hinventory hstalls


section ActualRegister

open Incidence.MasterGroup

variable {n : ℕ} {Q T O : Type*}

/-- Name the actual register coordinates of `paidFirst`. Its private names
already carry the copies, and the two public inputs depend only on the
family and group. The shifts and primary choices remain those in `A`. -/
def paidVertexLabel (a : Fin 2) (A : Layout (Fin (fundedGroups n)) Q T)
    (qc : Q → Fin 2) (color : Q → Fin (fundedColors n)) (tc : T → Fin 2) :
    Vertices (Fin (fundedGroups n)) Q T → FundedVertex n O
  | .inl (.inl (q,j)) => .quintuple a (qc q) (A.quint q) (color q) j
  | .inl (.inr t) => .pairPrivate a (tc t) (fundedPrivatePair (A.left t) (A.right t) (A.distinct t))
  | .inr (g,j) => .publicInput a g j

def paidRowShape (hn : 0 < n) (a : Fin 2) (A : Layout (Fin (fundedGroups n)) Q T)
    (qc : Q → Fin 2) (color : Q → Fin (fundedColors n)) (tc : T → Fin 2) :
    PaidName Q T → RetainedRowShape n O hn
  | .inl (q,_) => .quintuple a (qc q) (A.quint q) (color q)
  | .inr (t,k) =>
    if k = 0 then .single (.pairPrivate a (tc t) (fundedPrivatePair (A.left t) (A.right t) (A.distinct t)))
    else if k = 1 then .triple a (tc t) (A.left t) (A.right t) (A.distinct t)
    else .triple a (tc t) (A.right t) (A.left t) (Ne.symm (A.distinct t))

private theorem inGroup_mem_primary {n : ℕ} {O : Type*} (a : Fin 2) (p : FundedPrimary n)
    (g : Fin (fundedGroups n)) (j : Fin 2) (h : inGroup p g j ≠ 0) :
    (FundedVertex.publicInput (O := O) a g j) ∈ primaryFootprint a p := by
  rcases p with ⟨g',b⟩
  simp only [inGroup, Prod.fst, Prod.snd] at h
  have hg : g' = g := by
    by_contra he
    exact h (if_neg he)
  subst g'
  rw [if_pos rfl] at h
  have hb : b.val = 2 ∨ b.val = j.val := by
    by_contra he
    exact h (if_neg he)
  rcases hb with hsum | hsingle
  · have he : incidentPrimary (n := n) g j 1 = (g, b) := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simpa [incidentPrimary] using hsum.symm
    rw [← he]
    exact primary_mem_of_incident (n := n) (O := O) a g j 1
  · have he : incidentPrimary (n := n) g j 0 = (g, b) := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simpa [incidentPrimary] using hsingle.symm
    rw [← he]
    exact primary_mem_of_incident (n := n) (O := O) a g j 0

/-- Pay the literal D-module row, without a sparsity hypothesis about
`paidFirst`, and without replacing it by a new free elementary first. -/
theorem paidFirst_support {n : ℕ} {Q T O : Type*} (hn : 0 < n) (a : Fin 2)
    (A : Layout (Fin (fundedGroups n)) Q T) (qc : Q → Fin 2) (color : Q → Fin (fundedColors n))
    (tc : T → Fin 2) (s : PaidName Q T) (z : Vertices (Fin (fundedGroups n)) Q T)
    (h : paidFirst A s z ≠ 0) : paidVertexLabel (O := O) a A qc color tc z ∈
      (paidRowShape hn a A qc color tc s).footprint := by
  rcases s with ⟨q,t⟩ | ⟨t,k⟩
  · rcases z with (⟨q',j⟩ | t') | ⟨g,j⟩
    · have he : q = q' := by by_contra hne; exact h (by simp [paidFirst, quintSlot, hne])
      subst q'
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    · exact (h rfl).elim
    · have hpub : inGroup (A.quint q) g j ≠ 0 := by
        intro hz; apply h; change (t.val : ℝ) ^ 3 * inGroup (A.quint q) g j = 0; rw [hz, mul_zero]
      exact Finset.mem_union_left _ (inGroup_mem_primary a (A.quint q) g j hpub)
  · rcases z with (⟨q,j⟩ | t') | ⟨g,j⟩
    · exact (h rfl).elim
    · have he : t = t' := by by_contra hne; exact h (by simp [paidFirst, tripleSlot, hne])
      subst t'
      have hpair : fundedPrivatePair (A.left t) (A.right t) (A.distinct t) =
          fundedPrivatePair (A.right t) (A.left t) (Ne.symm (A.distinct t)) :=
        fundedPrimaryPair_swap (A.left t) (A.right t) (A.distinct t)
      fin_cases k
      · exact Finset.mem_singleton_self _
      · exact Finset.mem_insert_self _ _
      · change FundedVertex.pairPrivate a (tc t) (fundedPrivatePair (A.left t) (A.right t) (A.distinct t)) ∈ _
        rw [hpair]
        exact Finset.mem_insert_self _ _
    · change (![0, inGroup (A.left t) g j, inGroup (A.right t) g j] : Fin 3 → ℝ) k ≠ 0 at h
      fin_cases k
      · exact (h rfl).elim
      · exact Finset.mem_insert_of_mem (inGroup_mem_primary a (A.left t) g j h)
      · exact Finset.mem_insert_of_mem (inGroup_mem_primary a (A.right t) g j h)

/-- The other bank, the old part, and the fallback part of a complete table
are retained as in the producer. On an enabled paid row a nonzero entry
belongs to this row's own bank and already satisfies the exact shape. -/
def fullPaidVertexLabel {N : Type*} (oldName : N → FundedVertex n O)
    (A : Fin 2 → Layout (Fin (fundedGroups n)) Q T) (qc : Fin 2 → Q → Fin 2)
    (color : Fin 2 → Q → Fin (fundedColors n)) (tc : Fin 2 → T → Fin 2) :
    FullVertex N (Fin (fundedGroups n)) Q T → FundedVertex n O
  | .inl x => oldName x
  | .inr (a,z) => paidVertexLabel a (A a) (qc a) (color a) (tc a) z

theorem enabledTableFirst_support {N Old : Type*} (hn : 0 < n) (oldName : N → FundedVertex n O)
    (A : Fin 2 → Layout (Fin (fundedGroups n)) Q T) (qc : Fin 2 → Q → Fin 2)
    (color : Fin 2 → Q → Fin (fundedColors n)) (tc : Fin 2 → T → Fin 2)
    (enabled : Fin 2 → Prop) (old : Old → N → ℝ) (fallback : Fin 2 → PaidName Q T → N → ℝ)
    (a : Fin 2) (ha : enabled a) (s : PaidName Q T) (z : FullVertex N (Fin (fundedGroups n)) Q T)
    (h : tableFirst A enabled old fallback (.inr (a,s)) z ≠ 0) :
    fullPaidVertexLabel oldName A qc color tc z ∈ (paidRowShape hn a (A a) (qc a) (color a) (tc a) s).footprint := by
  rcases z with x | ⟨b,x⟩
  · exact (h (by simp [tableFirst, ha])).elim
  · have he : a = b := by by_contra hn; exact h (by simp [tableFirst, ha, hn])
    subst b
    exact paidFirst_support hn a (A a) (qc a) (color a) (tc a) s x (by simpa [tableFirst, ha] using h)

/-- The complex square and its material congruence read the producer's
`tableFirst` at every coordinate. There is no freedom to replace the old,
fallback or disabled-bank values when testing this congruence. -/
theorem actualTableFirst_material {m a v : ℕ} {N Old : Type*}
    (A : Fin 2 → Layout (Fin (fundedGroups n)) Q T) (enabled : Fin 2 → Prop)
    (old : Old → N → ℝ) (fallback : Fin 2 → PaidName Q T → N → ℝ)
    (coords : Fin v → FullVertex N (Fin (fundedGroups n)) Q T)
    (row : Fin m → FullName Old Q T) (P : Matrix (Fin a) (Fin v) ℂ) (r : Fin m) :
    let f := fun i => (tableFirst A enabled old fallback (row r) (coords i) : ℂ)
    P * fundedOuter f f * P.transpose = fundedOuter (P.mulVec f) (P.mulVec f) := by
  exact fundedOuter_congruence P _ _


/-- The enabled paid subtable of the producer, tested on a material stress
frame. Support and transpose symmetry are computed on these very firsts.
An incomplete coordinate minor still has to certify formal faithfulness.
The geometric rank and sequential stall statements refer to the same
material matrix that occurs in the conclusion. -/
theorem actualRegisterKernel_bound {n m v ar d extra : ℕ} {N Old O Q T Site : Type*}
    (hn : 0 < n) (oldName : N → FundedVertex n O)
    (A : Fin 2 → Layout (Fin (fundedGroups n)) Q T) (qc : Fin 2 → Q → Fin 2)
    (color : Fin 2 → Q → Fin (fundedColors n)) (tc : Fin 2 → T → Fin 2)
    (enabled : Fin 2 → Prop) (old : Old → N → ℝ) (fallback : Fin 2 → PaidName Q T → N → ℝ)
    (coords : Fin v → FullVertex N (Fin (fundedGroups n)) Q T)
    (hcoords : Function.Injective (fun j => fullPaidVertexLabel oldName A qc color tc (coords j)))
    (pick : Fin m → Fin 2 × PaidName Q T) (hon : ∀ r, enabled (pick r).1)
    (P : Matrix (Fin ar) (Fin v) ℂ)
    (stress : Fin d → (Fin ar → ℂ) →ₗ[ℂ] (Fin ar → ℂ) →ₗ[ℂ] ℂ)
    (scores : List ((Fin d → ℂ) →ₗ[ℂ] ℂ)) (active : Finset Site)
    (target : Site → Fin (verticalSlotCount n)) (siteColor : Site → Fin (fundedColors n))
    (hunq : Set.InjOn siteColor (↑active : Set Site))
    (hinventory : d ≤ m + scores.length + (active.image target).card + extra) :
    let f := fun (r : Fin m) (j : Fin v) => (tableFirst A enabled old fallback (.inr (pick r)) (coords j) : ℂ)
    let rows := fun r => fundedOuter (f r) (f r)
    let B : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun r j => stress j (P.mulVec (f r)) (P.mulVec (f r))
    Function.Injective (fundedFormalCombination rows) →
    (∀ t ∈ B.transpose.mulVecLin.ker, (fundedFormalCombination rows t).rank ≤ 16) →
    Coefficients.largePrefixStalls (ceilSqrt n / 2) B.mulVecLin.ker scores ≤ 8 * ceilSqrt n →
    Module.finrank ℂ (Coefficients.appendedKernel B.mulVecLin.ker scores) ≤ extra + 13579 * ceilSqrt n := by
  intro f rows B hfaith hrank hstalls
  let name : Fin v ↪ FundedVertex n O := ⟨_, hcoords⟩
  let shape := fun r : Fin m => paidRowShape (O := O) hn (pick r).1 (A (pick r).1)
    (qc (pick r).1) (color (pick r).1) (tc (pick r).1) (pick r).2
  refine retainedDirectionKernel_of_shapes hn name shape B rows hfaith ?_ ?_
    scores active target siteColor hunq hinventory hstalls
  · intro r i j h
    change f r i * f r j ≠ 0 at h
    have hmem (k : Fin v) (hk : f r k ≠ 0) : name k ∈ (shape r).footprint := by
      apply enabledTableFirst_support hn oldName A qc color tc enabled old fallback (pick r).1 (hon r) (pick r).2 (coords k)
      intro hz
      apply hk
      change ((tableFirst A enabled old fallback (.inr (pick r)) (coords k) : ℝ) : ℂ) = 0
      simpa using congrArg (fun t : ℝ => (t : ℂ)) hz
    exact ⟨hmem i (fun hi => h (by rw [hi,zero_mul])), hmem j (fun hj => h (by rw [hj,mul_zero]))⟩
  · intro t ht
    refine ⟨?_, hrank t ht⟩
    ext i j
    change (∑ r, t r • rows r) j i = (∑ r, t r • rows r) i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro r _
    change t r * (f r j * f r i) = t r * (f r i * f r j)
    ring

end ActualRegister

end CriticalEmbedding.Endpoint
