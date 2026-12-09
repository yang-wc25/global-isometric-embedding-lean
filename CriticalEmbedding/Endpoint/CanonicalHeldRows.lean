import CriticalEmbedding.Endpoint.RegisteredPhysicalRows
import CriticalEmbedding.Incidence.RegisteredFundingFrame
import CriticalEmbedding.Coefficients.RegisteredMaterialSites

/-!
# The named held rows and the terminal donor measurements

The two numerical dictionaries use a single order on the registered
columns. The ordinary scalar selected by a retained old position is the
same free input before and after solving the physical five-slot system.
The zero-coupling held table below evaluates the actual marked matrix on
each coordinate relation. At a target with zero amplitude both master
outputs vanish separately. On a funded terminal copy the positive-coupling
matrix is evaluated with the square of its installed donor differential.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Matrix Module Set Manifold MeasureTheory Coefficients Coefficients.Continuation Incidence
open Coefficients.AffineFundedStall Coefficients.FundedPrefixInventory Coefficients.MaterialDirection
open Incidence.MasterGroup Incidence.FundedInventory Incidence.FundedBaseline Incidence.SharpBaseline
open Incidence.FundedGraph Incidence.OldClassification Incidence.OldRows Incidence.BaselineBlocks
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

section Names

variable {n q v : ℕ} {W : Type*}

abbrev PhysicalRegisterNames (n : ℕ) (W : Type*) :=
  RegisteredNames (OldLine n) (PhysicalRegister.Bank n) (PhysicalRegister.Bank n) (PhysicalRegister.Free n W)

def physicalOrdinaryAtom (n : ℕ) (W : Type*) : W ↪ PhysicalRegister.Free n W :=
  ⟨fun s => .inr (.inl s), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

def physicalColumnOrder (ord : Fin v ≃ PhysicalRegisterNames n W) : Fin v ≃ PhysicalVertices n W :=
  ord.trans PhysicalRegister.channel.symm

@[simp] theorem physicalChannel_ordinary (s : W) :
    PhysicalRegister.channel (ordinaryVertex s : PhysicalVertices n W) =
      ordinaryColumn (physicalOrdinaryAtom n W s) := rfl

theorem physicalColumnOrder_ordinary (ord : Fin v ≃ PhysicalRegisterNames n W) (s : W) :
    ord ((physicalColumnOrder ord).symm (ordinaryVertex s)) = ordinaryColumn (physicalOrdinaryAtom n W s) := by
  change ord (ord.symm (PhysicalRegister.channel (ordinaryVertex s))) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem physicalColumnOrder_ordinaryIndex (ord : Fin v ≃ PhysicalRegisterNames n W) (s : W) :
    (physicalColumnOrder ord).symm (ordinaryVertex s) = ord.symm (ordinaryColumn (physicalOrdinaryAtom n W s)) := by
  apply ord.injective
  rw [physicalColumnOrder_ordinary,Equiv.apply_symm_apply]

variable {Old Q T Site Color : Type*}

/-- Mark the five positions of each assigned quintuple in the full funded
order. Old names, fallback ordinary names and all triple positions receive
zero coupling weight. -/
def fullPositionMeasuringLayout (name : Fin q ≃ FullName Old Q T) (color : Site → Color)
    (target : Site → Fin q) (assign : Fin 2 → Q → Option Color) : MeasuringLayout Site Color (Fin q) where
  color := color
  target := target
  slot i := match name i with
    | .inr (a,.inl (g,t)) => (assign a g).map fun c => (c,t)
    | _ => none

theorem fullPositionMeasuring_old (name : Fin q ≃ FullName Old Q T) (color : Site → Color)
    (target : Site → Fin q) (assign : Fin 2 → Q → Option Color) (o : Old) :
    (fullPositionMeasuringLayout name color target assign).slot (name.symm (.inl o)) = none := by
  simp [fullPositionMeasuringLayout]

theorem fullPositionMeasuring_triple (name : Fin q ≃ FullName Old Q T) (color : Site → Color)
    (target : Site → Fin q) (assign : Fin 2 → Q → Option Color) (a : Fin 2) (h : T) (j : Fin 3) :
    (fullPositionMeasuringLayout name color target assign).slot (name.symm (.inr (a,.inr (h,j)))) = none := by
  simp [fullPositionMeasuringLayout]

theorem fullPositionMeasuring_quint (name : Fin q ≃ FullName Old Q T) (color : Site → Color)
    (target : Site → Fin q) (assign : Fin 2 → Q → Option Color) (a : Fin 2) (g : Q) (j : Fin 5) :
    (fullPositionMeasuringLayout name color target assign).slot (name.symm (.inr (a,.inl (g,j)))) =
      (assign a g).map fun c => (c,j) := by
  simp [fullPositionMeasuringLayout]

theorem fullPositionMeasuring_ordinary {hpos : 0<n} (name : Fin q ≃ FullPositions n hpos W)
    (color : Site → Color) (target : Site → Fin q) (assign : Fin 2 → Quints n → Option Color) (s : W) :
    (fullPositionMeasuringLayout name color target assign).slot (ordinarySlot name s) = none := by
  change (fullPositionMeasuringLayout name color target assign).slot (name.symm (.inl _)) = none
  exact fullPositionMeasuring_old _ _ _ _ _

end Names

section Elementary

variable {n q v : ℕ} {W L R U N M : Type*} [Fintype W] [Fintype L] [Fintype R] [Fintype U]
variable {hpos : 0<n}

abbrev PhysicalNumericWeights (n : ℕ) (U L R : Type*) :=
  JointNumberSpace (OldLine n) U (PhysicalRegister.Bank n) L (PhysicalRegister.Bank n) R

/-- The actual complete potential as a linear combination of elementary
raw scalars, using exactly the five numerical arrays of the ambient sample. -/
def completeRegisteredPotential (ord : Fin v ≃ PhysicalRegisterNames n W) (w : PhysicalNumericWeights n U L R)
    (inputs : PhysicalRegister.RawNames n W L R U ↪ N) (G : N → M → ℝ)
    (first : Fin q → Fin v → ℝ) (i : Fin q) : M → ℝ :=
  linearMaterialPotential (registeredFirstWeights ord w (first i)) (fun k => G (inputs k))

private theorem ordinaryColumn_coeff {O A B J : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype J]
    (w : JointNumberSpace O U A L B R) (a : J) (k : RegisteredInputs L R U J) :
    registeredColumnCoefficient w (ordinaryColumn a) k = if ordinaryInput a = k then 1 else 0 := by
  rcases k with k | (k | (k | k)) <;> simp [registeredColumnCoefficient,ordinaryColumn,ordinaryInput]

theorem completeRegisteredPotential_ordinary (ord : Fin v ≃ PhysicalRegisterNames n W) (w : PhysicalNumericWeights n U L R)
    (inputs : PhysicalRegister.RawNames n W L R U ↪ N) (G : N → M → ℝ)
    (mark : PhysicalRegister.Mark n q hpos W)
    (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (s : W) :
    let first := completeFundedFirst rows mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    completeRegisteredPotential ord w inputs G first (ordinarySlot mark.name s) =
      G (inputs (ordinaryInput (physicalOrdinaryAtom n W s))) := by
  intro first
  let a := physicalOrdinaryAtom n W s
  have entry (j : Fin v) : first (ordinarySlot mark.name s) j = if j = ord.symm (ordinaryColumn a) then 1 else 0 := by
    rw [show first (ordinarySlot mark.name s) j = _ from
      completeFundedFirst_ordinary rows mark.enabled mark.shift mark.name (physicalColumnOrder ord) s j,
      physicalColumnOrder_ordinaryIndex]
  have weight (k : PhysicalRegister.RawNames n W L R U) :
      registeredFirstWeights ord w (first (ordinarySlot mark.name s)) k =
        if ordinaryInput a = k then 1 else 0 := by
    simp [registeredFirstWeights,entry,ite_mul,ordinaryColumn_coeff]
  funext x
  simp [completeRegisteredPotential,linearMaterialPotential,weight,ite_mul,a]

/-- Surviving and reserved positions solve to their own elementary
scalar, even when the measuring parameter is positive. The coupling
operator is indexed by physical positions and its right side uses the
original scalar input order. -/
theorem solvedRegistered_ordinary {Site Color : Type*} [Fintype Site] (ord : Fin v ≃ PhysicalRegisterNames n W)
    (w : PhysicalNumericWeights n U L R) (inputs : PhysicalRegister.RawNames n W L R U ↪ N)
    (G : N → M → ℝ) (mark : PhysicalRegister.Mark n q hpos W)
    (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (color : Site → Color) (target : Site → Fin q) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (ε : ℝ) (Φ : M → Fin q → ℝ) :
    let first := completeFundedFirst rows mark.enabled mark.shift mark.name (physicalColumnOrder ord)
    let F := completeRegisteredPotential ord w inputs G first
    let layout := fullPositionMeasuringLayout mark.name color target assign
    (∀ x, couplingOperator (layout.operator η) (ε,x) (Φ x) = fun i => F i x) →
    ∀ s : W, (fun x => Φ x (ordinarySlot mark.name s)) = G (inputs (ordinaryInput (physicalOrdinaryAtom n W s))) := by
  intro first F layout eqn s
  funext x
  exact (layout.solved_unassigned_row η _ _ ε x (eqn x) _ (fullPositionMeasuring_ordinary _ _ _ _ _)).trans
    (congrFun (completeRegisteredPotential_ordinary ord w inputs G mark rows s) x)

end Elementary

section Held

variable {n q v : ℕ} {W : Type*} [Fintype W] {hpos : 0<n}

private theorem unitMasterOutput_zero {q m : ℕ} (receiver : Fin q → Fin 2) (z : Fin q → ℝ)
    (V : Fin q → Fin m → ℝ) (δ : ℝ) (k : Fin q) (hz : z k = 0) (a : Fin 2) :
    actualMasterOutput receiver z V δ (Pi.single k 1) a = 0 := by
  unfold actualMasterOutput
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = k
  · subst i
    simp [hz]
  · simp [Pi.single_apply,h,Ne.symm h]

/-- The physical mark and layout produce the formal row corresponding
to a unit relation, before material substitution. -/
def markedCoordinateFormal (mark : PhysicalRegister.Mark n q hpos W)
    (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (i : Fin q) :
    Matrix (PhysicalVertices n W) (PhysicalVertices n W) ℝ :=
  ({mark with relation := Pi.single i 1} : PhysicalRegister.Mark n q hpos W).table rows

theorem markedCoordinateFormal_inactive (mark : PhysicalRegister.Mark n q hpos W)
    (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (k : Fin q)
    (hz : mark.amplitude k = 0) :
    markedCoordinateFormal mark rows k = mark.pulse k • Funded.covectorSquare
      (tableFirst rows mark.enabled (old mark.shift) (fallback mark.shift) (mark.name k)) := by
  change (combination (fun j => Funded.covectorSquare
      (tableFirst rows mark.enabled (old mark.shift) (fallback mark.shift) (mark.name j)))
      (fun i => mark.pulse i * (Pi.single k (1 : ℝ) : Fin q → ℝ) i) :
      Matrix (PhysicalVertices n W) (PhysicalVertices n W) ℝ) +
    ∑ a, (combination (tableHessian mark.angle₁ mark.angle₂ a)
      (mark.character.mulVec (actualMasterOutput mark.receiver mark.amplitude mark.code mark.strength (Pi.single k 1) a)) :
      Matrix (PhysicalVertices n W) (PhysicalVertices n W) ℝ) = _
  simp only [unitMasterOutput_zero _ _ _ _ k hz,Matrix.mulVec_zero]
  have one (i : Fin q) : mark.pulse i * (Pi.single k (1 : ℝ) : Fin q → ℝ) i =
      if i = k then mark.pulse k else 0 := by
    by_cases h : i=k
    · subst i
      simp
    · simp [Pi.single_apply,h,Ne.symm h]
  simp [combination,one,ite_smul]

/-- This is the original marked coordinate, congruenced by the selected
actual material matrix and reindexed by the same column order. -/
def markedMaterialMatrix (ord : Fin v ≃ PhysicalRegisterNames n W)
    (mark : PhysicalRegister.Mark n q hpos W) (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (P : Matrix (Fin n) (Fin v) ℝ) (k : Fin q) : Matrix (Fin n) (Fin n) ℝ :=
  let e := physicalColumnOrder ord
  P * (markedCoordinateFormal mark rows k).submatrix e e * P.transpose

theorem markedMaterialMatrix_inactive (ord : Fin v ≃ PhysicalRegisterNames n W)
    (mark : PhysicalRegister.Mark n q hpos W) (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (P : Matrix (Fin n) (Fin v) ℝ) (k : Fin q) (hz : mark.amplitude k = 0) :
    let first := completeFundedFirst rows mark.enabled mark.shift mark.name (physicalColumnOrder ord) k
    markedMaterialMatrix ord mark rows P k = mark.pulse k • fundedOuter (P.mulVec first) (P.mulVec first) := by
  intro first
  unfold markedMaterialMatrix
  rw [markedCoordinateFormal_inactive mark rows k hz]
  change P * (mark.pulse k • fundedOuter first first) * P.transpose = _
  rw [Matrix.mul_smul,Matrix.smul_mul,fundedOuter_congruence]

theorem fundedSlots_eq_vertical (n : ℕ) : (n-1).choose 2 = verticalSlotCount n := by
  simpa [verticalSlotCount,inertiaHeldSlots,Nat.sub_sub,Nat.mul_comm] using Nat.choose_two_right (n-1)

def fundedVerticalIndex (n : ℕ) : Fin ((n-1).choose 2) ≃ Fin (verticalSlotCount n) :=
  finCongr (fundedSlots_eq_vertical n)

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- Reading a finite matrix family in a given output order defines a
linear map on the original symmetric stress coordinates. -/
def matrixStressOutput (b : Basis (Fin n) ℝ X) (order : Fin q ≃ Fin (verticalSlotCount n))
    (A : Fin q → Matrix (Fin n) (Fin n) ℝ) : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ) where
  toFun t i := materialRowReading b (A (order.symm i)) (pencilStressReading b t)
  map_add' s t := by
    funext i
    simp [materialRowReading,mul_add,Finset.sum_add_distrib]
  map_smul' a t := by
    funext i
    simp [materialRowReading,smul_eq_mul,Finset.mul_sum,mul_left_comm]

theorem matrixStressOutput_reads (b : Basis (Fin n) ℝ X) (order : Fin q ≃ Fin (verticalSlotCount n))
    (A : Fin q → Matrix (Fin n) (Fin n) ℝ) (i : Fin q) (s : PencilStressCoordinates n) :
    matrixStressOutput b order A s (order i) = materialRowReading b (A i) (pencilStressReading b s) := by
  change materialRowReading b (A (order.symm (order i))) _ = _
  rw [order.symm_apply_apply]

theorem matrixStressOutput_square (b : Basis (Fin n) ℝ X) (order : Fin q ≃ Fin (verticalSlotCount n))
    (A : Fin q → Matrix (Fin n) (Fin n) ℝ) (i : Fin q) (x : X) (a : ℝ) (ha : a ≠ 0)
    (eqn : A i = a • materialProductRow b x x) : IsMeasuredSquare b (matrixStressOutput b order A) x := by
  refine ⟨order i,a,ha,fun t => ?_⟩
  rw [matrixStressOutput_reads,eqn,← materialProductRow_read b x x]
  simp [materialRowReading,Finset.mul_sum,mul_assoc]

theorem markedStressOutput_inactive (b : Basis (Fin n) ℝ X) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (mark : PhysicalRegister.Mark n ((n-1).choose 2) hpos W)
    (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (P : Matrix (Fin n) (Fin v) ℝ) (k : Fin ((n-1).choose 2))
    (hz : mark.amplitude k = 0) (hp : mark.pulse k ≠ 0) :
    let f := completeFundedFirst rows mark.enabled mark.shift mark.name (physicalColumnOrder ord) k
    let B := matrixStressOutput b (fundedVerticalIndex n) (markedMaterialMatrix ord mark rows P)
    IsMeasuredSquare b B (b.equivFun.symm (P.mulVec f)) := by
  intro f B
  apply matrixStressOutput_square b _ _ k _ (mark.pulse k) hp
  rw [markedMaterialMatrix_inactive ord mark rows P k hz]
  congr 1
  ext i j
  simp only [materialProductRow,Matrix.of_apply,LinearEquiv.apply_symm_apply,fundedOuter_apply,f]

def erasedMarkedTargets (amplitude : Fin q → ℝ) (extra : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => amplitude i ≠ 0) ∪ extra

theorem inactive_outside_erased (amp : Fin q → ℝ) (extra : Finset (Fin q)) {i : Fin q}
    (h : i ∉ erasedMarkedTargets amp extra) : amp i = 0 := by
  by_contra ha
  exact h (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))

theorem initial_not_erased {r : ℕ} (slot : W ↪ Fin q) (keep : Fin r ↪ W) (d : Finset (Fin q))
    (i : Fin ((specials slot d).card+(isolates slot keep d).card)) : initial slot keep d i ∉ d := by
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
  cases u with
  | inl j =>
    rw [initial_left]
    exact (Finset.mem_sdiff.mp (ordered_mem (specials slot d) j)).2
  | inr j =>
    rw [initial_right,reserveNames_slot]
    exact (Finset.mem_sdiff.mp (ordered_mem (isolates slot keep d) j)).2

theorem remaining_not_erased {r : ℕ} (slot : W ↪ Fin q) (keep : Fin r ↪ W) (d : Finset (Fin q))
    (i : Fin (remaining slot keep d).card) : slot (remainingNames slot keep d i) ∉ d := by
  rw [remainingNames_slot]
  exact (Finset.mem_sdiff.mp (ordered_mem (remaining slot keep d) i)).2

end Held

section Installed

open Coefficients.FundedRestricted

variable {E H M W N U L R Y Site Color : Type*} {n v p : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype W] [Fintype N] [Fintype U] [Fintype L] [Fintype R] [Fintype Site]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The ordinary slot of the complete marked first reads the same material
column as its own elementary affine input, in every chart frame. -/
theorem ordinary_marked_mulVec {hn : 0<n} {q : ℕ}
    (ord : Fin v ≃ PhysicalRegisterNames n W) (w : PhysicalNumericWeights n U L R)
    (mark : PhysicalRegister.Mark n q hn W) (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (α : PhysicalRegister.RawNames n W L R U → Fin n → ℝ) (s : W) :
    let f := completeFundedFirst rows mark.enabled mark.shift mark.name (physicalColumnOrder ord) (ordinarySlot mark.name s)
    (realSparseMaterialColumns ord w α).mulVec f = α (ordinaryInput (physicalOrdinaryAtom n W s)) := by
  intro f
  have read (j : Fin v) : f j = if j = ord.symm (ordinaryColumn (physicalOrdinaryAtom n W s)) then 1 else 0 := by
    exact (completeFundedFirst_ordinary rows mark.enabled mark.shift mark.name (physicalColumnOrder ord) s j).trans
      (by rw [physicalColumnOrder_ordinaryIndex])
  funext i
  simp [Matrix.mulVec,dotProduct,read,mul_ite,realSparseMaterialColumns_ordinary]

/-- The zero-coupling B-coordinate table comes from the actual mark,
including its master terms at the erased targets. All surviving rows
are measured by that same table. The remaining physical firsts are the
differentials of the solved material fields on the full position set. -/
private local instance canonicalHeldRowsTangentNormed (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance canonicalHeldRowsTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance canonicalHeldRowsTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

theorem canonicalHeldRows_at_source (hn : absoluteEndpointThreshold ≤ n) (hpos : 0<n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (input : PhysicalRegister.RawNames n W L R U ↪ N) (ord : Fin v ≃ PhysicalRegisterNames n W)
    (w : PhysicalNumericWeights n U L R) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (mark : PhysicalRegister.Mark n ((n-1).choose 2) hpos W) (extra : Finset (Fin ((n-1).choose 2)))
    (pulse : ∀ i, mark.pulse i ≠ 0) (l r : Fin 2 → Triples n → ℝ)
    (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (t : Fin p → ℝ) (chart : atlas.centers) (x : M) (hx : x ∈ (extChartAt I (chart : M)).source)
    (color : Site → Color) (target : Site → Fin ((n-1).choose 2)) (assign : Fin 2 → Quints n → Option Color)
    (η : Site → M → ℝ) (ε : ℝ) (Φ : M → Fin ((n-1).choose 2) → ℝ) :
    let atom := physicalOrdinaryAtom n W
    let vertex := physicalColumnOrder ord
    let banks := namedFundedBank l r hl hr
    let slot := ordinarySlot mark.name
    let d := erasedMarkedTargets mark.amplitude extra
    let first := completeFundedFirst banks mark.enabled mark.shift mark.name vertex
    let F := completeRegisteredPotential ord w input (affineGlobalField atlas f₀ (coords t)) first
    let layout := fullPositionMeasuringLayout mark.name color target assign
    let y := extChartAt I (chart : M) x
    let P := installedAffineSample atlas coords f₀ b₀ input ord w t chart y
    let fees := registeredPhysicalWeights atlas Y slot keep input atom ord w first
    (∀ z, couplingOperator (layout.operator η) (ε,z) (Φ z) = fun i => F i z) →
    ∃ b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)),
      ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      let B := matrixStressOutput b (fundedVerticalIndex n) (markedMaterialMatrix ord mark banks P)
      ∃ rows : InstalledDirectionRows b B P g.val ((specials slot d).card+(isolates slot keep d).card)
        (remaining slot keep d).card, fees.readsInstalled coords f₀ b₀ b B d rows t chart y := by
  intro atom vertex banks slot d first F layout y P fees solve
  let label := registeredOrdinaryLabels atom input
  have ordinary := solvedRegistered_ordinary ord w input (affineGlobalField atlas f₀ (coords t)) mark banks
    color target assign η ε Φ solve
  obtain ⟨b,chartRead⟩ := ordinary_frame_at_source (I := I) (chart : M) x hx b₀
  let fresh : Fin (remaining slot keep d).card → StrongDual ℝ (TangentSpace I x) :=
    fun i => mvfderiv I (fun z => Φ z (slot (remainingNames slot keep d i))) x
  have freshRead (i : Fin (remaining slot keep d).card) :
      b.equivFun (fresh i) =
        (affineMaterialReadings atlas coords f₀ b₀ chart (t,y) (label (remainingNames slot keep d i))).2 := by
    let s := remainingNames slot keep d i
    change b.equivFun (mvfderiv I (fun z => Φ z (slot s)) x) = _
    rw [ordinary s]
    have smooth := (hf (label s)).add (finiteJetField_contMDiff atlas (coords t) (label s))
    exact funext (chartRead _ (smooth.mdifferentiableAt (by simp)))
  obtain ⟨g,support⟩ := registeredPaidSupport (q := (n-1).choose 2) hn vertex keep l r hl hr
  refine ⟨b,g,?_⟩
  let B := matrixStressOutput b (fundedVerticalIndex n) (markedMaterialMatrix ord mark banks P)
  let idx := initial slot keep d
  have initRead (i) : IsMeasuredSquare b B (b.equivFun.symm (P.mulVec (first (idx i)))) :=
    markedStressOutput_inactive b ord mark banks P _ (inactive_outside_erased _ _ (initial_not_erased slot keep d i))
      (pulse _)
  have remainRead (i : Fin (remaining slot keep d).card) : IsMeasuredSquare b B (fresh i) := by
    let s := remainingNames slot keep d i
    have hrw : b.equivFun (fresh i) = P.mulVec (first (slot s)) :=
      (freshRead i).trans (ordinary_marked_mulVec ord w mark banks
        (affineRestrictedElementaryReadings atlas f₀ b₀ input (Equiv.refl (Fin n)).toEmbedding (chart : M) (coords t,y)) s).symm
    have he : fresh i = b.equivFun.symm (P.mulVec (first (slot s))) := by
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hrw
    rw [he]
    exact markedStressOutput_inactive b ord mark banks P _
      (inactive_outside_erased _ _ (remaining_not_erased slot keep d i)) (pulse _)
  have spec (i : Fin (specials slot d).card) (s : W) :
      first (ordered (specials slot d) i) (ord.symm (ordinaryColumn (atom s))) = 0 := by
    rw [← physicalColumnOrder_ordinaryIndex ord s]
    exact completeFundedFirst_special banks mark.enabled mark.shift mark.name vertex d i s
  have iso (s : W) (j : Fin v) : first (slot s) j = if j = ord.symm (ordinaryColumn (atom s)) then 1 else 0 :=
    (completeFundedFirst_ordinary banks mark.enabled mark.shift mark.name vertex s j).trans
      (by rw [physicalColumnOrder_ordinaryIndex])
  exact registeredWeightRows_install (Y := Y) atlas coords f₀ b₀ input atom slot keep ord w first d spec iso
    g.val t chart y b B fresh remainRead
    (completeFundedFirst_faithful banks mark.enabled mark.shift mark.shift_ne_zero mark.name vertex idx)
    (support mark.enabled mark.shift mark.shift_ne_zero mark.name d) initRead freshRead

end Installed

section Master

variable {n q v : ℕ} {W : Type*} [Fintype W] {hpos : 0<n}

/-- Restore the physical-vertex order when calling the coefficient
producer of the reference master table. -/
def sampleInPhysicalOrder (ord : Fin v ≃ PhysicalRegisterNames n W) (P : Matrix (Fin n) (Fin v) ℝ) :
    Matrix (Fin n) (PhysicalVertices n W) ℝ := P.submatrix id (physicalColumnOrder ord).symm

/-- Evaluating the unit marked relation gives the actual coordinate
master row, on every slot, including the active receivers. -/
theorem markedMaterialMatrix_eq_coordinateMasterRows (ord : Fin v ≃ PhysicalRegisterNames n W)
    (mark : PhysicalRegister.Mark n q hpos W) (rows : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (P : Matrix (Fin n) (Fin v) ℝ) (i : Fin q) :
    let actual := sampleInPhysicalOrder ord P
    let base := fun k => Funded.covectorSquare (tableFirst rows mark.enabled (old mark.shift) (fallback mark.shift) (mark.name k))
    let H := tableHessian (O := OldVertices (OldLine n) (RetainedPlanePoint n) W (Quints n) (Triples n))
      (Q := Quints n) (T := Triples n) mark.angle₁ mark.angle₂
    markedMaterialMatrix ord mark rows P i =
      coordinateMasterRows actual base mark.receiver mark.pulse mark.amplitude mark.strength mark.character mark.code H i := by
  intro actual base H
  let e := physicalColumnOrder ord
  have order : actual.submatrix id e = P := by
    ext a j
    change P a (e.symm (e j)) = P a j
    rw [e.symm_apply_apply]
  have transfer := PhysicalRegister.congruence_reindex e actual (markedCoordinateFormal mark rows i)
  rw [order] at transfer
  let ev : Matrix (PhysicalVertices n W) (PhysicalVertices n W) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := {
    toFun := Incidence.evaluate actual
    map_add' := by intro x z; simp [Incidence.evaluate,Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intro s x; simp [Incidence.evaluate,Matrix.mul_smul,Matrix.smul_mul] }
  let master := coordinateMasterRows actual base mark.receiver mark.pulse mark.amplitude mark.strength mark.character mark.code H
  have full (t : Fin q → ℝ) : ev (({mark with relation := t} : PhysicalRegister.Mark n q hpos W).table rows) =
      combination master t := by
    dsimp only [master,coordinateMasterRows]
    rw [combination_masterRows_eq]
    change ev (combination base (fun i => mark.pulse i*t i) +
      ∑ b, combination (H b) (mark.character.mulVec (actualMasterOutput mark.receiver mark.amplitude mark.code mark.strength t b))) = _
    simp only [map_add,map_sum,combination,map_smul,actualRows] <;> rfl
  refine transfer.trans ((full (Pi.single i 1)).trans ?_)
  simp [combination,Pi.single_apply,ite_smul]
  rfl

end Master

section Terminal

open Installation.TerminalMetricBudget

variable {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  {n depth target order : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "Cov" => StrongDual ℝ D

/-- The dual basis of this physical tangent frame reads a differential
on its primal basis vectors, with no norm-dependent identifications. -/
def terminalCovectorBasis (b : Basis (Fin n) ℝ D) : Basis (Fin n) ℝ Cov :=
  Basis.ofEquivFun (cotangentFrameCoordinates (ContinuousLinearEquiv.refl ℝ D) b)

theorem terminalCovectorBasis_apply (b : Basis (Fin n) ℝ D) (u : Cov) (i : Fin n) :
    (terminalCovectorBasis b).equivFun u i = u (b i) := by
  rw [terminalCovectorBasis,Basis.equivFun_ofEquivFun]
  rfl

/-- The square of the donor phase physically used by TB07, contracted
against any symmetric stress. The rank is the actual terminal field. -/
def terminalDonorStressRead (w : Window Reg Lab Donor Copy n depth target) (b : Basis (Fin n) ℝ D)
    (y : D) (j : Donor) (t : PencilStressCoordinates n) : ℝ :=
  materialRowReading (terminalCovectorBasis b) (Matrix.of (fun i k => w.rank j y (b i) (b k)))
    (pencilStressReading (terminalCovectorBasis b) t)

theorem terminalDonorStressRead_square (w : Window Reg Lab Donor Copy n depth target) (b : Basis (Fin n) ℝ D)
    (y : D) (j : Donor) (t : PencilStressCoordinates n) :
    terminalDonorStressRead w b y j t =
      pencilStressReading (terminalCovectorBasis b) t (w.donorFirst j (w.point y)) (w.donorFirst j (w.point y)) := by
  unfold terminalDonorStressRead
  have hrank : Matrix.of (fun i k => w.rank j y (b i) (b k)) =
      fundedOuter (fun i => w.donorFirst j (w.point y) (b i)) (fun i => w.donorFirst j (w.point y) (b i)) := by
    ext i k
    change (2 : ℝ)⁻¹ * (w.donorFirst j (w.point y) (b i) * w.donorFirst j (w.point y) (b k) +
      w.donorFirst j (w.point y) (b i) * w.donorFirst j (w.point y) (b k)) =
      w.donorFirst j (w.point y) (b i) * w.donorFirst j (w.point y) (b k)
    ring
  rw [hrank]
  have mat (u : Cov) : fundedOuter (fun i => u (b i)) (fun i => u (b i)) =
      materialProductRow (terminalCovectorBasis b) u u := by
    ext i k
    simp [materialProductRow,terminalCovectorBasis_apply]
  rw [mat,materialProductRow_read]

/-- The true donor covector prescribed by each type of active paying
entry. The two zero-length schemes contribute no entry. -/
def terminalPaidFirst (u v k e base step : Cov) : (r : Funding Donor) → Fin r.count → Cov
  | .unused,i => Fin.elim0 i
  | .diagonal _,i => Fin.elim0 i
  | .ordinary _ _ c d _,i => ![e,u-c • e,v-d • e] i
  | .measuring ε _,i => base + (i.val:ℝ) • step + ((i.val:ℝ)^2*ε) • u + (i.val:ℝ)^3 • k

private theorem paidOuter (r : Funding Donor) (read : Donor → Cov) (u v k e base step : Cov)
    (valid : r.Firsts read u v k e base step) (i : Fin r.count) (s t : D) :
    read (r.name i) s * read (r.name i) t =
      terminalPaidFirst u v k e base step r i s * terminalPaidFirst u v k e base step r i t := by
  cases r with
  | unused => exact Fin.elim0 i
  | diagonal a => exact Fin.elim0 i
  | ordinary a b c d f => exact valid.2.2 i s t
  | measuring ε f => exact valid.2.2 i s t

def terminalEntryFirst (w : Window Reg Lab Donor Copy n depth target) (y : D) (e : w.plan.Entry) : Cov :=
  let x := w.point y
  terminalPaidFirst (w.main.firstLeft w.receiverFirst e.1 x) (w.main.firstRight w.receiverFirst e.1 x)
    (w.main.angularFirst e.1 x) (w.plan.shiftFirst e.1 e.2.1 x) (w.plan.baseFirst e.1 e.2.1 x)
    (w.plan.stepFirst e.1 e.2.1 x) (w.plan.scheme e.1 e.2.1) e.2.2

/-- Every individual active payment reads its prescribed square at
the actual donor name in the very same terminal stress. -/
theorem terminalDonorStressRead_paid (w : Window Reg Lab Donor Copy n depth target) (b : Basis (Fin n) ℝ D)
    {K Ω : Set D} {initial : MainPacket.Event Lab depth → ℝ} (valid : w.Valid order K Ω initial)
    (y : D) (hy : y ∈ w.domain) (e : w.plan.Entry)
    (active : w.plan.partition e.1 e.2.1 (w.point y)*w.main.amplitude w.receiverSize e.1 (w.point y) ≠ 0)
    (t : PencilStressCoordinates n) :
    terminalDonorStressRead w b y (w.plan.payName e) t =
      pencilStressReading (terminalCovectorBasis b) t (terminalEntryFirst w y e) (terminalEntryFirst w y e) := by
  have read := valid.measured e.1 e.2.1 y hy active
  have mat : Matrix.of (fun i k => w.rank (w.plan.payName e) y (b i) (b k)) =
      materialProductRow (terminalCovectorBasis b) (terminalEntryFirst w y e) (terminalEntryFirst w y e) := by
    have hrank : Matrix.of (fun i k => w.rank (w.plan.payName e) y (b i) (b k)) =
        fundedOuter (fun i => w.donorFirst (w.plan.payName e) (w.point y) (b i))
          (fun i => w.donorFirst (w.plan.payName e) (w.point y) (b i)) := by
      ext i k
      change (2 : ℝ)⁻¹ * (w.donorFirst (w.plan.payName e) (w.point y) (b i) *
          w.donorFirst (w.plan.payName e) (w.point y) (b k) +
        w.donorFirst (w.plan.payName e) (w.point y) (b i) *
          w.donorFirst (w.plan.payName e) (w.point y) (b k)) =
        w.donorFirst (w.plan.payName e) (w.point y) (b i) *
          w.donorFirst (w.plan.payName e) (w.point y) (b k)
      ring
    rw [hrank]
    ext i k
    simpa only [fundedOuter_apply,materialProductRow,Matrix.of_apply,terminalCovectorBasis_apply,
      terminalEntryFirst,CopyPlan.payName] using paidOuter _ _ _ _ _ _ _ _ read e.2.2 (b i) (b k)
  unfold terminalDonorStressRead
  rw [mat,materialProductRow_read]

/-- Grouping the signed, oscillating charges by their physical donor and
then testing the square gives the sum of the actual entry readings. Terms
whose copy is inactive vanish before invoking its measurement rule. -/
theorem terminalDonorStressRead_charged_sum (w : Window Reg Lab Donor Copy n depth target) (b : Basis (Fin n) ℝ D)
    {K Ω : Set D} {initial : MainPacket.Event Lab depth → ℝ} (valid : w.Valid order K Ω initial)
    (y : D) (hy : y ∈ w.domain) (t : PencilStressCoordinates n) :
    (∑ j : Donor, w.b j y * terminalDonorStressRead w b y j t) =
      ∑ e : w.plan.Entry, (w.plan.slowCharge (w.main.amplitude w.receiverSize) e (w.point y) *
        w.main.carrier e.1 w.center w.scale y) * pencilStressReading (terminalCovectorBasis b) t
          (terminalEntryFirst w y e) (terminalEntryFirst w y e) := by
  let fee := fun (e : w.plan.Entry) (z : D) =>
    w.plan.slowCharge (w.main.amplitude w.receiverSize) e (w.point z) * w.main.carrier e.1 w.center w.scale z
  have restore := sum_siteAmplitude_mul w.plan.payName fee (fun j => terminalDonorStressRead w b y j t) y
  refine restore.trans (Finset.sum_congr rfl ?_)
  intro e _
  by_cases active : w.plan.partition e.1 e.2.1 (w.point y)*w.main.amplitude w.receiverSize e.1 (w.point y) = 0
  · simp [fee,CopyPlan.slowCharge,active]
  · rw [terminalDonorStressRead_paid w b valid y hy e active t]

end Terminal

end CriticalEmbedding.Endpoint
