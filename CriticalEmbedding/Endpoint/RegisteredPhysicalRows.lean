import CriticalEmbedding.Endpoint.InstalledMaterialDirections
import CriticalEmbedding.Endpoint.ShortSupportRankAssembly
import CriticalEmbedding.Installation.TerminalMetricBudget

/-!
# Original registered columns in the installed directional table

A special first is expanded through the three actual numerical registers.
The separate ordinary names are the identity block of that expansion.
The remaining fresh ordinary inputs have zero coefficient in every
surviving special. Removing them therefore preserves the special first
exactly and gives the affine recipe on the previously fixed names.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Matrix Set Module Manifold MeasureTheory Coefficients Coefficients.Continuation Incidence
open Coefficients.AffineFundedStall Coefficients.FundedPrefixInventory Coefficients.MaterialDirection
open Incidence.MasterGroup Incidence.FundedInventory Incidence.FundedBaseline Incidence.SharpBaseline
open Incidence.OldClassification Incidence.OldRows Incidence.BaselineBlocks
open GlobalEmbedding.Paper
open GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Numerical

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] {n q v : ℕ}

/-- The five arrays and the identity entry of the unrelated register are
the actual coefficients of the numerical sample map. -/
def registeredColumnCoefficient (w : JointNumberSpace O U A L B R) :
    RegisteredNames O A B J → RegisteredInputs L R U J → ℝ
  | .inl o, .inl l => w (.inl (o,l))
  | .inl o, .inr (.inl r) => w (.inr (.inl (o,r)))
  | .inl o, .inr (.inr (.inl u)) => w (.inr (.inr (.inl (o,u))))
  | .inr (.inl a), .inl l => w (.inr (.inr (.inr (.inl (a,l)))))
  | .inr (.inr (.inl b)), .inr (.inl r) => w (.inr (.inr (.inr (.inr (b,r)))))
  | .inr (.inr (.inr j)), .inr (.inr (.inr k)) => if j = k then 1 else 0
  | _, _ => 0

abbrev ordinaryInput (j : J) : RegisteredInputs L R U J := .inr (.inr (.inr j))
abbrev ordinaryColumn (j : J) : RegisteredNames O A B J := .inr (.inr (.inr j))

theorem registeredColumnCoefficient_ordinary (w : JointNumberSpace O U A L B R)
    (j : RegisteredNames O A B J) (i : J) :
    registeredColumnCoefficient w j (ordinaryInput i) = if j = ordinaryColumn i then 1 else 0 := by
  rcases j with j | (j | (j | j)) <;> simp [registeredColumnCoefficient,ordinaryColumn,ordinaryInput]

theorem realSparseMaterialColumns_entry (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ) (i : Fin n) (j : Fin v) :
    realSparseMaterialColumns ord w α i j = ∑ k, registeredColumnCoefficient w (ord j) k * α k i := by
  let oL := Matrix.of fun (o : O) (l : L) => w (.inl (o,l))
  let oR := Matrix.of fun (o : O) (r : R) => w (.inr (.inl (o,r)))
  let oU := Matrix.of fun (o : O) (u : U) => w (.inr (.inr (.inl (o,u))))
  let left := Matrix.of fun (a : A) (l : L) => w (.inr (.inr (.inr (.inl (a,l)))))
  let right := Matrix.of fun (b : B) (r : R) => w (.inr (.inr (.inr (.inr (b,r)))))
  change registeredSampleMap n oL oR oU left right α (ord j) i = _
  rw [registeredSampleMap_apply]
  let x : Matrix L (Fin n) ℝ := Matrix.of fun l => α (.inl l)
  let y : Matrix R (Fin n) ℝ := Matrix.of fun r => α (.inr (.inl r))
  let u : Matrix U (Fin n) ℝ := Matrix.of fun u => α (.inr (.inr (.inl u)))
  rcases h : ord j with o | (a | (b | e))
  · change (oL * x + oR * y + oU * u) o i = _
    simp [oL,oR,oU,x,y,u,registeredColumnCoefficient,Fintype.sum_sum_type,
      Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,add_assoc]
  · change (left * x) a i = _
    simp [left,x,registeredColumnCoefficient,Fintype.sum_sum_type,Matrix.of_apply,Matrix.mul_apply]
  · change (right * y) b i = _
    simp [right,y,registeredColumnCoefficient,Fintype.sum_sum_type,Matrix.of_apply,Matrix.mul_apply]
  · change α (.inr (.inr (.inr e))) i = _
    simp [registeredColumnCoefficient,Fintype.sum_sum_type,ite_mul,Finset.sum_ite_eq]

/-- Expanding a complete named first through the original numerical
arrays only sums over elementary indices. No rank assumption on those
arrays or on the material sample enters this calculation. -/
def registeredFirstWeights (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (first : Fin v → ℝ) (k : RegisteredInputs L R U J) : ℝ :=
  ∑ j, first j * registeredColumnCoefficient w (ord j) k

theorem registeredFirstWeights_read (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ)
    (first : Fin v → ℝ) (i : Fin n) :
    (realSparseMaterialColumns ord w α).mulVec first i = ∑ k, registeredFirstWeights ord w first k * α k i := by
  change (∑ j, realSparseMaterialColumns ord w α i j * first j) = _
  simp only [realSparseMaterialColumns_entry,registeredFirstWeights,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem registeredFirstWeights_ordinary (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (first : Fin v → ℝ) (i : J) :
    registeredFirstWeights ord w first (ordinaryInput i) = first (ord.symm (ordinaryColumn i)) := by
  have ht (j : Fin v) : ord j = ordinaryColumn i ↔ j = ord.symm (ordinaryColumn i) := ord.eq_symm_apply.symm
  simp [registeredFirstWeights,registeredColumnCoefficient_ordinary,ht,mul_ite]

theorem realSparseMaterialColumns_ordinary (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ) (i : J) (s : Fin n) :
    realSparseMaterialColumns ord w α s (ord.symm (ordinaryColumn i)) = α (ordinaryInput i) s := by
  let oL := Matrix.of fun (o : O) (l : L) => w (.inl (o,l))
  let oR := Matrix.of fun (o : O) (r : R) => w (.inr (.inl (o,r)))
  let oU := Matrix.of fun (o : O) (u : U) => w (.inr (.inr (.inl (o,u))))
  let left := Matrix.of fun (a : A) (l : L) => w (.inr (.inr (.inr (.inl (a,l)))))
  let right := Matrix.of fun (b : B) (r : R) => w (.inr (.inr (.inr (.inr (b,r)))))
  change registeredSampleMap n oL oR oU left right α (ord (ord.symm (ordinaryColumn i))) s = _
  rw [Equiv.apply_symm_apply,registeredSampleMap_apply]
  rfl

end Numerical

section FixedNames

variable {K N : Type*} [Fintype K] [Fintype N] {m n : ℕ}

/-- Transfer a coefficient on raw register inputs to its exact fixed
affine label. Raw labels that do not occur carry zero weight. -/
def weightOnOutside (input : K ↪ N) (fresh : Fin m ↪ N) (f : K → ℝ) (j : Outside fresh) : ℝ :=
  ∑ k, if input k = j.val then f k else 0

private theorem sum_outside_name (fresh : Fin m ↪ N) (x : N) (f : ℝ) (raw : N → ℝ)
    (absent : x ∈ range fresh → f = 0) :
    ∑ j : Outside fresh, (if x = j.val then f else 0) * raw j.val = f*raw x := by
  by_cases hx : x ∈ range fresh
  · have ne (j : Outside fresh) : x ≠ j.val := fun h => j.property (h ▸ hx)
    simp [ne,absent hx]
  · let j₀ : Outside fresh := ⟨x,hx⟩
    have iff' (j : Outside fresh) : x = j.val ↔ j = j₀ :=
      ⟨fun h => Subtype.ext h.symm,fun h => by subst j; rfl⟩
    simpa [iff',ite_mul,j₀]

theorem weightOnOutside_read (input : K ↪ N) (fresh : Fin m ↪ N) (f : K → ℝ) (raw : N → ℝ)
    (absent : ∀ k, input k ∈ range fresh → f k = 0) :
    (∑ j : Outside fresh, weightOnOutside input fresh f j * raw j.val) = ∑ k, f k*raw (input k) := by
  simp only [weightOnOutside,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => sum_outside_name fresh (input k) (f k) raw (absent k)

end FixedNames

section Slots

variable {L₀ Z Q T W G : Type*} {inc : L₀ → Z → Prop} [Fintype L₀] [Fintype Z]
  [Fintype (Edge inc)] [Fintype W] [Fintype Q] [Fintype T] {q v : ℕ}

/-- The complete formal first in D's original full-position order. All
off, fallback and enabled cases are the branches of its actual table. -/
def completeFundedFirst (rows : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (OldRows.Name inc W) Q T) (vertex : Fin v ≃ AllVertices L₀ Z W G Q T)
    (i : Fin q) (j : Fin v) : ℝ := tableFirst rows enabled (old c) (fallback c) (name i) (vertex j)

theorem completeFundedFirst_special (rows : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (OldRows.Name inc W) Q T) (vertex : Fin v ≃ AllVertices L₀ Z W G Q T)
    (d : Finset (Fin q)) (i : Fin (specials (ordinarySlot name) d).card) (s : W) :
    completeFundedFirst rows enabled c name vertex (ordered (specials (ordinarySlot name) d) i)
      (vertex.symm (ordinaryVertex s)) = 0 := by
  let j := ordered (specials (ordinarySlot name) d) i
  have hmiss : j ∉ ordinary (ordinarySlot name) :=
    specials_not_ordinary _ _ (ordered_mem _ i)
  have hn : name j ≠ ordinaryName s := by
    intro he
    apply hmiss
    apply Finset.mem_map.mpr
    refine ⟨s,Finset.mem_univ _,name.injective ?_⟩
    exact (name.apply_symm_apply _).trans he.symm
  change tableFirst rows enabled (old c) (fallback c) (name j) (vertex (vertex.symm _)) = 0
  rw [vertex.apply_symm_apply,ordinary_entry,if_neg hn]

theorem completeFundedFirst_ordinary (rows : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop) (c : Edge inc → ℝ)
    (name : Fin q ≃ FullName (OldRows.Name inc W) Q T) (vertex : Fin v ≃ AllVertices L₀ Z W G Q T)
    (s : W) (j : Fin v) :
    completeFundedFirst rows enabled c name vertex (ordinarySlot name s) j =
      if j = vertex.symm (ordinaryVertex s) then 1 else 0 := by
  have eval (x : AllVertices L₀ Z W G Q T) :
      tableFirst rows enabled (old c) (fallback c) (ordinaryName s) x = if ordinaryVertex s = x then 1 else 0 := by
    rcases x with x | x
    · simp [tableFirst,ordinaryName,ordinaryVertex,old,oldReading,expandName,namedFirst,elementaryCoordinate]
    · simp [tableFirst,ordinaryName,ordinaryVertex]
  change tableFirst rows enabled (old c) (fallback c) (name (ordinarySlot name s)) (vertex j) = _
  rw [show name (ordinarySlot name s) = ordinaryName s from name.apply_symm_apply _,eval]
  by_cases he : j = vertex.symm (ordinaryVertex s)
  · subst j
    simp
  · have hg : ordinaryVertex s ≠ vertex j := fun h => he ((vertex.eq_symm_apply).mpr h.symm)
    rw [if_neg he,if_neg hg]

/-- Congruence of every actual row with its actual registered sample.
In particular the reserved diagonal is treated as the named elementary
covector, without replacing its index by that of a special. -/
theorem completeFundedFirst_congruence {a : ℕ} (rows : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (OldRows.Name inc W) Q T)
    (vertex : Fin v ≃ AllVertices L₀ Z W G Q T) (P : Matrix (Fin a) (Fin v) ℝ) (i : Fin q) :
    let f := completeFundedFirst rows enabled c name vertex i
    P*fundedOuter f f*P.transpose = fundedOuter (P.mulVec f) (P.mulVec f) :=
  fundedOuter_congruence P _ _

end Slots

section Original

variable {E H M N W O U A₁ L B R J Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Fintype W]
  [Fintype O] [Fintype U] [Fintype A₁] [Fintype L] [Fintype B] [Fintype R] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {n v q p : ℕ}

def registeredOrdinaryLabels (atoms : W ↪ J) (input : RegisteredInputs L R U J ↪ N) : W ↪ N :=
  atoms.trans ((⟨ordinaryInput,fun _ _ he => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he))⟩ :
    J ↪ RegisteredInputs L R U J).trans input)

/-- The pre-elected weight recipe is constant in all new and old jets. It
uses the actual scalar numbers selected for the three source registers.
The same formula applies to every physical pivot and chart. -/
def registeredPhysicalWeights (A : FiniteJetAtlas I M) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (slot : W ↪ Fin q) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (inputs : RegisteredInputs L R U J ↪ N) (atoms : W ↪ J) (ord : Fin v ≃ RegisteredNames O A₁ B J)
    (w : JointNumberSpace O U A₁ L B R) (first : Fin q → Fin v → ℝ) :
    PhysicalWeightRows A Y n slot (registeredOrdinaryLabels atoms inputs) keep where
  weights _ d _ _ i :=
    weightOnOutside inputs (freshLabels slot keep d (registeredOrdinaryLabels atoms inputs))
      (registeredFirstWeights ord w (first (ordered (specials slot d) i)))
  smooth _ _ _ := contDiff_const

private theorem special_fixed_support (slot : W ↪ Fin q) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (input : RegisteredInputs L R U J ↪ N) (atoms : W ↪ J) (ord : Fin v ≃ RegisteredNames O A₁ B J)
    (w : JointNumberSpace O U A₁ L B R) (first : Fin q → Fin v → ℝ) (d : Finset (Fin q))
    (zero : ∀ i : Fin (specials slot d).card, ∀ s : W,
      first (ordered (specials slot d) i) (ord.symm (ordinaryColumn (atoms s))) = 0)
    (i : Fin (specials slot d).card) (k : RegisteredInputs L R U J)
    (hk : input k ∈ range (freshLabels slot keep d (registeredOrdinaryLabels atoms input))) :
    registeredFirstWeights ord w (first (ordered (specials slot d) i)) k = 0 := by
  obtain ⟨j,hj⟩ := hk
  let s := remainingNames slot keep d j
  have he : ordinaryInput (L := L) (R := R) (U := U) (atoms s) = k := input.injective hj
  rw [← he,registeredFirstWeights_ordinary]
  exact zero i s

def installedAffineSample (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (b₀ : Basis (Fin n) ℝ E) (inputs : RegisteredInputs L R U J ↪ N)
    (ord : Fin v ≃ RegisteredNames O A₁ B J) (w : JointNumberSpace O U A₁ L B R)
    (t : Fin p → ℝ) (c : atlas.centers) (x : E) : Matrix (Fin n) (Fin v) ℝ :=
  realSparseMaterialColumns ord w (affineRestrictedElementaryReadings atlas f₀ b₀ inputs
    (Equiv.refl (Fin n)).toEmbedding (c : M) (coords t,x))

theorem registeredPhysicalWeights_special (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (b₀ : Basis (Fin n) ℝ E) (inputs : RegisteredInputs L R U J ↪ N)
    (atoms : W ↪ J) (slot : W ↪ Fin q) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (ord : Fin v ≃ RegisteredNames O A₁ B J) (w : JointNumberSpace O U A₁ L B R) (first : Fin q → Fin v → ℝ)
    (d : Finset (Fin q)) (zero : ∀ i : Fin (specials slot d).card, ∀ s : W,
      first (ordered (specials slot d) i) (ord.symm (ordinaryColumn (atoms s))) = 0)
    (c : atlas.centers) (t : Fin p → ℝ) (z : PhysicalDoubleMark E Y n)
    (e : (Fin (n-2) ⊕ Fin (n-(n-2))) ≃ Fin n) (i : Fin (specials slot d).card) :
    let raw := affineMaterialReadings atlas coords f₀ b₀ c
    let names := splitNames (freshLabels slot keep d (registeredOrdinaryLabels atoms inputs))
    let point := markedInputs raw (ContinuousLinearMap.fst ℝ E _) names (t,z)
    let fees := registeredPhysicalWeights atlas Y slot keep inputs atoms ord w first
    specialFirst (fees.weights c d e) point i =
      (installedAffineSample atlas coords f₀ b₀ inputs ord w t c z.1).mulVec (first (ordered (specials slot d) i)) := by
  intro raw names point fees
  funext j
  let f := registeredFirstWeights ord w (first (ordered (specials slot d) i))
  let fresh := freshLabels slot keep d (registeredOrdinaryLabels atoms inputs)
  change (∑ k : Outside fresh, weightOnOutside inputs fresh f k * (raw (t,z.1) k.val).2 j) = _
  have eq := weightOnOutside_read inputs fresh f (fun k => (raw (t,z.1) k).2 j)
    (special_fixed_support slot keep inputs atoms ord w first d zero i)
  refine eq.trans ?_
  exact (registeredFirstWeights_read ord w _ _ j).symm

end Original

section PhysicalReading

variable {E H M N W O U A₁ L B₁ R J Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Fintype W]
  [Fintype O] [Fintype U] [Fintype A₁] [Fintype L] [Fintype B₁] [Fintype R] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {n v p : ℕ}

private theorem map_funded_square (f : Fin n → ℝ) :
    (fundedOuter f f).map (algebraMap ℝ ℂ) = ordinaryRow (realCoefficientSlice n f) := by
  ext i j
  change (algebraMap ℝ ℂ) (f i*f j) = (algebraMap ℝ ℂ) (f i)*(algebraMap ℝ ℂ) (f j)
  exact map_mul _ _ _

/-- The square evaluated by B is the actual named material square, written
in the chosen covector basis. It agrees on each real stress with the
matrix congruence used by D. -/
theorem isMeasuredSquare_congruence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (P : Matrix (Fin n) (Fin v) ℝ) (f : Fin v → ℝ)
    (sq : IsMeasuredSquare b B (b.equivFun.symm (P.mulVec f))) :
    IsMeasuredMaterialRow b B (P*fundedOuter f f*P.transpose) := by
  rw [fundedOuter_congruence]
  have equal : materialProductRow b (b.equivFun.symm (P.mulVec f)) (b.equivFun.symm (P.mulVec f)) =
      fundedOuter (P.mulVec f) (P.mulVec f) := by
    ext i j
    simp only [materialProductRow,Matrix.of_apply,LinearEquiv.apply_symm_apply,fundedOuter_apply]
  rw [← equal]
  exact sq.materialRow

/-- One cotangent basis identifies all ordinary raw labels with their
actual manifold firsts at this point, also after the finite measuring
solve on an unassigned label. No independence of these firsts is needed. -/
theorem registeredOrdinary_chartFrame {Meas Color : Type*} [Fintype Meas]
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (t : Fin p → ℝ) (c : atlas.centers) (x : M) (hx : x ∈ (extChartAt I (c : M)).source)
    (layout : MeasuringLayout Meas Color N) (η : Meas → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (layout.operator η) (ε,y) (Φ y) = fun i => affineGlobalField atlas f₀ (coords t) i y) :
    ∃ b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)), ∀ i, layout.slot i = none →
      b.equivFun (mvfderiv I (fun y => Φ y i) x) =
        (affineMaterialReadings atlas coords f₀ b₀ c (t,extChartAt I (c : M) x) i).2 := by
  obtain ⟨b,read⟩ := ordinary_frame_at_source (I := I) (c : M) x hx b₀
  refine ⟨b,fun i free => ?_⟩
  have same : (fun y => Φ y i) = affineGlobalField atlas f₀ (coords t) i := by
    funext y
    exact layout.solved_unassigned_row η _ (Φ y) ε y (solve y) i free
  rw [same]
  have smooth := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  exact funext (read _ (smooth.mdifferentiableAt (by simp)))

/-- Complete reconstruction of both installed identities. All entries use
the single original chart, scalar tuple, numerical sample, names and
physical B. Special firsts have no freely variable ordinary coordinate.
The remaining firsts in this constructor are the physical covectors
supplied by the unassigned scalar solution. -/
theorem registeredWeightRows_install {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (b₀ : Basis (Fin n) ℝ E) (inputs : RegisteredInputs L R U J ↪ N) (atoms : W ↪ J)
    (slot : W ↪ Fin ((n-1).choose 2)) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (ord : Fin v ≃ RegisteredNames O A₁ B₁ J) (w : JointNumberSpace O U A₁ L B₁ R)
    (first : Fin ((n-1).choose 2) → Fin v → ℝ) (d : Finset (Fin ((n-1).choose 2)))
    (zero : ∀ i : Fin (specials slot d).card, ∀ s : W,
      first (ordered (specials slot d) i) (ord.symm (ordinaryColumn (atoms s))) = 0)
    (isolated : ∀ s j, first (slot s) j = if j = ord.symm (ordinaryColumn (atoms s)) then 1 else 0)
    (star : Fin v → Finset (Fin v)) (t : Fin p → ℝ) (c : atlas.centers) (x : E)
    (b : Basis (Fin n) ℝ (StrongDual ℝ X)) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (remainingFirst : Fin (remaining slot keep d).card → StrongDual ℝ X)
    (ordinary : ∀ i, IsMeasuredSquare b B (remainingFirst i)) :
    let P := installedAffineSample atlas coords f₀ b₀ inputs ord w t c x
    let init := initial slot keep d
    let rows := fun i => fundedOuter (first (init i)) (first (init i))
    let label := registeredOrdinaryLabels atoms inputs
    let weights := registeredPhysicalWeights atlas Y slot keep inputs atoms ord w first
    Function.Injective (fundedFormalCombination rows) →
    (∀ s i j, j ∉ star i → rows s i j = 0) →
    (∀ i, IsMeasuredSquare b B (b.equivFun.symm (P.mulVec (first (init i))))) →
    (∀ i, b.equivFun (remainingFirst i) =
      (affineMaterialReadings atlas coords f₀ b₀ c (t,x) (label (remainingNames slot keep d i))).2) →
    ∃ r : InstalledDirectionRows b B P star ((specials slot d).card+(isolates slot keep d).card)
      (remaining slot keep d).card, weights.readsInstalled coords f₀ b₀ b B d r t c x := by
  intro P init rows label weights faithful support measured freshRead
  have sym (i) : (rows i).IsSymm := by
    ext j k
    exact mul_comm _ _
  let installed := InstalledDirectionRows.of_funded_formals b B P star rows remainingFirst faithful sym support
    (fun i => isMeasuredSquare_congruence b B P (first (init i)) (measured i)) ordinary
  refine ⟨installed,?_⟩
  intro pivot G
  refine ⟨(0:Y),?_⟩
  let e := (completeFirstPivot pivot).choose
  let z : PhysicalDoubleMark E Y n := (x,(0,G))
  let raw := affineMaterialReadings atlas coords f₀ b₀ c
  let names := splitNames (freshLabels slot keep d label)
  let u := markedInputs raw (ContinuousLinearMap.fst ℝ E _) names (t,z)
  let saved := savedLabels slot keep d label
  constructor
  · funext i
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
    cases a with
    | inl a =>
      let j := ordered (specials slot d) a
      have he := registeredPhysicalWeights_special atlas coords f₀ b₀ inputs atoms slot keep ord w first d zero c t z e a
      change (P*fundedOuter (first (initial slot keep d (finSumFinEquiv (.inl a))))
          (first (initial slot keep d (finSumFinEquiv (.inl a))))*P.transpose).map (algebraMap ℝ ℂ) =
        withReserve _ _ (finSumFinEquiv (.inl a))
      rw [initial_left,fundedOuter_congruence,map_funded_square]
      simp only [withReserve,Equiv.symm_apply_apply,Sum.elim_inl]
      exact congrArg (fun v => ordinaryRow (realCoefficientSlice n v)) he.symm
    | inr a =>
      let s := reserveNames slot keep d a
      let k := ord.symm (ordinaryColumn (atoms s))
      have hs : P.mulVec (first (slot s)) = reserveFirst saved u a := by
        funext j
        change (∑ i, P j i * first (slot s) i) = (raw (t,x) (label s)).2 j
        have hh : (∑ i, P j i * first (slot s) i) = P j k := by
          simp [isolated,mul_ite,k]
        rw [hh]
        exact realSparseMaterialColumns_ordinary ord w _ (atoms s) j
      change (P*fundedOuter (first (initial slot keep d (finSumFinEquiv (.inr a))))
          (first (initial slot keep d (finSumFinEquiv (.inr a))))*P.transpose).map (algebraMap ℝ ℂ) =
        withReserve _ _ (finSumFinEquiv (.inr a))
      rw [initial_right,fundedOuter_congruence,map_funded_square]
      simp only [withReserve,Equiv.symm_apply_apply,Sum.elim_inr]
      exact congrArg (fun v => ordinaryRow (realCoefficientSlice n v)) hs
  · exact funext freshRead

end PhysicalReading

section Genuine

open Coefficients.FundedRestricted Incidence.FundedGraph
variable {n v q : ℕ} {W : Type*} [Fintype W]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (h : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _

def namedFundedBank (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0) :=
  fun i => namedLayout (count n) (colors n) (l i) (r i) (hl i) (hr i)

/-- A reserved ordinary owner has a single allowed diagonal. The special
part retains at most seven million n rows; charging only true nonordinary
rows leaves room for all reserved diagonals in the original elected menu. -/
theorem registeredPaidSupport (hn : absoluteEndpointThreshold ≤ n)
    (vertex : Fin v ≃ PhysicalVertices n W) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0) :
    ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
    ∀ (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n)
      (oldRetainedLines n (show 0<n from lt_of_lt_of_le (by decide : 0<2^40) (absoluteEndpointThreshold_source hn))) → ℝ),
      (∀ j, c j ≠ 0) → ∀ (name : Fin q ≃ FullPositions n
        (show 0<n from lt_of_lt_of_le (by decide : 0<2^40) (absoluteEndpointThreshold_source hn)) W)
        (d : Finset (Fin q)),
      let f := completeFundedFirst (namedFundedBank l r hl hr) enabled c name vertex
      let sel := initial (ordinarySlot name) keep d
      ∀ t i j, j ∉ g.val i → fundedOuter (f (sel t)) (f (sel t)) i j = 0 := by
  have large := absoluteEndpointThreshold_source hn
  let S := Nat.sqrt n+1
  let e : Fin v ≃ W ⊕ PhysicalVertices n Empty := vertex.trans splitOrdinary
  let nonOrd := retainedRows e ∅
  let owner := reserveOwner vertex keep
  let saved := Finset.univ.map owner
  obtain ⟨base,baseRows⟩ := genuine_special_graph (k := q) (by omega) vertex l r hl hr
  let star : Fin v → Finset (Fin v) := fun i => if i ∈ saved then {i} else trim base.val nonOrd i
  have size : nonOrd.card ≤ 7000000*n := by
    simpa only [nonOrd,Finset.card_empty,Nat.zero_add] using
      (retainedRows_card e (∅ : Finset W)).trans (Nat.add_le_add_left (special_card_le (n := n) (by omega)) _)
  have saveSize : saved.card = 2*n*S := by simp [saved,S]
  have degree (i) : (star i).card ≤ extendedDegree (oldDegree n)+1 := by
    by_cases hi : i ∈ saved
    · simp [star,hi]
    · simpa only [star,if_neg hi] using (trim_card base.val nonOrd i).trans (base.property.1 i)
  have sumBound : (∑ i, (star i).card) ≤ 6000000000*n*S := by
    let self : Fin v → Finset (Fin v) := fun i => {i}
    have line (i : Fin v) : (star i).card ≤ (trim base.val nonOrd i).card + (trim self saved i).card := by
      by_cases hi : i ∈ saved <;> simp [star,trim,self,hi]
    have area := trim_sum base.val nonOrd (400*S) (fun i => (base.property.1 i).trans (installedMaterial_closed_star hn))
    have diag := trim_sum self saved 1 (by intro i; simp [self])
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => line i)
    rw [Finset.sum_add_distrib] at sum
    have paid := Nat.mul_le_mul_right (400*S) size
    rw [saveSize,Nat.mul_one] at diag
    nlinarith only [sum,area,diag,paid,Nat.zero_le (n*S)]
  refine ⟨⟨star,degree,sumBound⟩,?_⟩
  intro enabled c hc name d f sel t i j outside
  let slot := ordinarySlot name
  obtain ⟨part,rfl⟩ := finSumFinEquiv.surjective t
  cases part with
  | inl a =>
    let s := ordered (specials slot d) a
    have hno : s ∉ ordinary slot := specials_not_ordinary slot d (ordered_mem _ _)
    have zero (i : Fin v) (j₀ : W) (hi : vertex i = ordinaryVertex j₀) : f s i = 0 := by
      have eq : i = vertex.symm (ordinaryVertex j₀) := vertex.eq_symm_apply.mpr hi
      rw [eq]
      exact completeFundedFirst_special _ _ _ name vertex d a j₀
    change fundedOuter (f (initial slot keep d (finSumFinEquiv (.inl a))))
      (f (initial slot keep d (finSumFinEquiv (.inl a)))) i j = 0
    rw [initial_left,fundedOuter_apply]
    by_cases hs : i ∈ saved
    · obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hs
      have he : vertex i = ordinaryVertex (keep u) := by
        rw [← hu]
        exact vertex.apply_symm_apply _
      exact mul_eq_zero_of_left (zero i _ he) _
    · by_cases hi : i ∈ nonOrd
      · have miss : j ∉ base.val i := by simpa [star,hs,trim,hi] using outside
        have mem := baseRows enabled c hc name s hno
        have val := mem.2 i j miss
        apply Complex.ofReal_injective
        change (algebraMap ℝ ℂ) (f s i*f s j) = (algebraMap ℝ ℂ) 0
        exact val.trans (map_zero _).symm
      · obtain ⟨u,he,_⟩ := missing_row e (∅ : Finset W) i hi
        have hv : vertex i = ordinaryVertex u := splitOrdinary.injective he
        exact mul_eq_zero_of_left (zero i _ hv) _
  | inr a =>
    let s := reserveNames slot keep d a
    let ownerIndex := vertex.symm (ordinaryVertex s)
    have paid : ownerIndex ∈ saved :=
      Finset.mem_map.mpr ⟨reserveIndices slot keep d a,Finset.mem_univ _,rfl⟩
    change fundedOuter (f (initial slot keep d (finSumFinEquiv (.inr a))))
      (f (initial slot keep d (finSumFinEquiv (.inr a)))) i j = 0
    rw [initial_right,fundedOuter_apply]
    have hown (k : Fin v) : f (slot s) k = if k = ownerIndex then 1 else 0 :=
      completeFundedFirst_ordinary _ _ _ name vertex s k
    by_cases hi : i = ownerIndex
    · have hj : j ≠ ownerIndex := by
        intro he
        apply outside
        simp [star,hi,he,paid]
      rw [hown j,if_neg hj,mul_zero]
    · rw [hown i,if_neg hi,zero_mul]

/-- The old, fallback and two actual paid banks give real formal
faithfulness on each retained sublist, in the same elementary order
in which the registered sample is expressed. -/
theorem completeFundedFirst_faithful {L₀ Z Q T : Type*} [Fintype L₀] [Fintype Z] [Fintype Q] [Fintype T]
    {inc : L₀ → Z → Prop} [Fintype (Edge inc)] {a h : ℕ}
    (layout : Fin 2 → Layout (Fin (a+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullName (OldRows.Name inc W) Q T)
    (vertex : Fin v ≃ AllVertices L₀ Z W (Fin (a+12)) Q T) (sel : Fin h ↪ Fin q) :
    let f := completeFundedFirst layout enabled c name vertex
    Function.Injective (fundedFormalCombination (fun i => fundedOuter (f (sel i)) (f (sel i)))) := by
  intro f
  exact faithful_named_sublist (fundedSquares layout enabled c name)
    (fullTable_faithful layout enabled c hc name) sel vertex


end Genuine

section AtSource

open Coefficients.FundedRestricted Incidence.FundedGraph
variable {E H M N W O U A₁ L B₁ R J Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Fintype W]
  [Fintype O] [Fintype U] [Fintype A₁] [Fintype L] [Fintype B₁] [Fintype R] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {n v p : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (h : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n h)) :=
  Fintype.ofFinite _

private local instance registeredPhysicalRowsTangentNormed (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance registeredPhysicalRowsTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

private local instance registeredPhysicalRowsTangentFinite (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- Specialize the row construction to the genuine retained plane and both
funding banks. The physical reader's inputs are a common dictionary for
its independently numbered labels, the unassigned status of its surviving
ordinary names, and observations of its actual squares in B. The two
installed identities, graph area bound, support of every row and formal
faithfulness are consequences. -/
theorem registeredPhysicalRows_at_source {Meas Color : Type*} [Fintype Meas]
    (hn : absoluteEndpointThreshold ≤ n) (hpos : 0<n) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b₀ : Basis (Fin n) ℝ E)
    (input : RegisteredInputs L R U J ↪ N) (atom : W ↪ J) (ord : Fin v ≃ RegisteredNames O A₁ B₁ J)
    (w : JointNumberSpace O U A₁ L B₁ R) (keep : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (name : Fin ((n-1).choose 2) ≃ FullPositions n hpos W) (vertex : Fin v ≃ PhysicalVertices n W)
    (sameName : ∀ s, ord (vertex.symm (ordinaryVertex s)) = ordinaryColumn (atom s))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ i j, l i j ≠ 0) (hr : ∀ i j, r i j ≠ 0)
    (enabled : Fin 2 → Prop) (shift : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hpos) → ℝ)
    (hshift : ∀ j, shift j ≠ 0) (d : Finset (Fin ((n-1).choose 2)))
    (t : Fin p → ℝ) (chart : atlas.centers) (x : M) (hx : x ∈ (extChartAt I (chart : M)).source)
    (layout : MeasuringLayout Meas Color N) (η : Meas → M → ℝ) (Φ : M → N → ℝ) (ε : ℝ)
    (solve : ∀ y, couplingOperator (layout.operator η) (ε,y) (Φ y) = fun i => affineGlobalField atlas f₀ (coords t) i y) :
    let slot := ordinarySlot name
    let label := registeredOrdinaryLabels atom input
    let idx := initial slot keep d
    let first := completeFundedFirst (namedFundedBank l r hl hr) enabled shift name vertex
    let y := extChartAt I (chart : M) x
    let P := installedAffineSample atlas coords f₀ b₀ input ord w t chart y
    let fees := registeredPhysicalWeights atlas Y slot keep input atom ord w first
    let fresh := fun i => mvfderiv I (fun z => Φ z (label (remainingNames slot keep d i))) x
    (∀ i, layout.slot (label (remainingNames slot keep d i)) = none) →
    ∃ b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)),
      ∃ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ),
        (∀ i, IsMeasuredSquare b B (b.equivFun.symm (P.mulVec (first (idx i))))) →
        (∀ i, IsMeasuredSquare b B (fresh i)) →
        ∃ rows : InstalledDirectionRows b B P g.val ((specials slot d).card+(isolates slot keep d).card)
          (remaining slot keep d).card, fees.readsInstalled coords f₀ b₀ b B d rows t chart y := by
  intro slot label idx first y P fees fresh free
  obtain ⟨b,ordinaryRead⟩ := registeredOrdinary_chartFrame atlas coords f₀ hf b₀ t chart x hx layout η Φ ε solve
  obtain ⟨g,allowed⟩ := registeredPaidSupport (q := (n-1).choose 2) hn vertex keep l r hl hr
  have owner (s : W) : ord.symm (ordinaryColumn (atom s)) = vertex.symm (ordinaryVertex s) :=
    (ord.symm_apply_eq.mpr (sameName s).symm)
  have spec (i : Fin (specials slot d).card) (s : W) :
      first (ordered (specials slot d) i) (ord.symm (ordinaryColumn (atom s))) = 0 := by
    rw [owner]
    exact completeFundedFirst_special _ enabled shift name vertex d i s
  have isolated (s : W) (j : Fin v) :
      first (slot s) j = if j = ord.symm (ordinaryColumn (atom s)) then 1 else 0 := by
    rw [owner]
    exact completeFundedFirst_ordinary _ enabled shift name vertex s j
  refine ⟨b,g,?_⟩
  intro B initialRead freshMeasured
  exact registeredWeightRows_install (Y := Y) atlas coords f₀ b₀ input atom slot keep ord w first d spec isolated
    g.val t chart y b B fresh freshMeasured
    (completeFundedFirst_faithful _ enabled shift hshift name vertex idx)
    (allowed enabled shift hshift name d) initialRead (fun i => ordinaryRead _ (free i))

end AtSource

section Terminal

open Installation.TerminalMetricBudget

variable {Reg Lab Donor Copy : Type*} [Fintype Reg] [Fintype Lab] [Fintype Donor] [Fintype Copy]
  {n depth target order : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)

/-- The actual terminal window reads the three physical donor matrices.
Evaluation on two basis vectors is enough; no orientation of an individual
square root is chosen. -/
theorem terminalTriple_fundedRows (w : Window Reg Lab Donor Copy n depth target)
    {K Ω : Set D} {initial : MainPacket.Event Lab depth → ℝ} (valid : w.Valid order K Ω initial)
    (event : MainPacket.Event Lab depth) (copy : Copy) (y : D) (hy : y ∈ w.domain)
    (used : w.plan.partition event copy (w.point y)*w.main.amplitude w.receiverSize event (w.point y) ≠ 0)
    (a b c d : ℝ) (names : Fin 3 → Donor) (kind : w.plan.scheme event copy = Funding.ordinary a b c d names)
    (basis : Basis (Fin n) ℝ D) :
    let x := w.point y
    let e := w.plan.shiftFirst event copy x
    let u := w.main.firstLeft w.receiverFirst event x
    let v := w.main.firstRight w.receiverFirst event x
    let model : Fin 3 → StrongDual ℝ D := ![e,u-c • e,v-d • e]
    ∀ i : Fin 3, fundedOuter (fun j => w.donorFirst (names i) x (basis j))
      (fun j => w.donorFirst (names i) x (basis j)) =
      fundedOuter (fun j => model i (basis j)) (fun j => model i (basis j)) := by
  intro x e u v model
  have measured := valid.measured event copy y hy used
  rw [kind] at measured
  intro i
  ext j k
  exact measured.2.2 i (basis j) (basis k)

/-- The terminal measuring window has the additional receiver first with
its true coefficient. Its five square matrices retain the quadratic
interpolation term at positive coupling. -/
theorem terminalQuintuple_fundedRows (w : Window Reg Lab Donor Copy n depth target)
    {K Ω : Set D} {initial : MainPacket.Event Lab depth → ℝ} (valid : w.Valid order K Ω initial)
    (event : MainPacket.Event Lab depth) (copy : Copy) (y : D) (hy : y ∈ w.domain)
    (used : w.plan.partition event copy (w.point y)*w.main.amplitude w.receiverSize event (w.point y) ≠ 0)
    (ε : ℝ) (names : Fin 5 → Donor) (kind : w.plan.scheme event copy = Funding.measuring ε names)
    (basis : Basis (Fin n) ℝ D) :
    let x := w.point y
    let base := w.plan.baseFirst event copy x
    let step := w.plan.stepFirst event copy x
    let recv := w.main.firstLeft w.receiverFirst event x
    let k := w.main.angularFirst event x
    let model := fun i : Fin 5 => base + (i.val:ℝ) • step + ((i.val:ℝ)^2*ε) • recv + (i.val:ℝ)^3 • k
    ε ≠ 0 ∧ ∀ i : Fin 5, fundedOuter (fun j => w.donorFirst (names i) x (basis j))
      (fun j => w.donorFirst (names i) x (basis j)) =
      fundedOuter (fun j => model i (basis j)) (fun j => model i (basis j)) := by
  intro x base step recv k model
  have measured := valid.measured event copy y hy used
  rw [kind] at measured
  refine ⟨measured.1,?_⟩
  intro i
  ext j l
  exact measured.2.2 i (basis j) (basis l)

/-- The rank tensor actually priced by the terminal window is the square
of its installed donor differential on the physical pair of vectors. -/
theorem terminalRank_square (w : Window Reg Lab Donor Copy n depth target) (basis : Basis (Fin n) ℝ D)
    (y : D) (i : Donor) :
    Matrix.of (fun j k => w.rank i y (basis j) (basis k)) =
      fundedOuter (fun j => w.donorFirst i (w.point y) (basis j)) (fun j => w.donorFirst i (w.point y) (basis j)) := by
  ext j k
  change (2 : ℝ)⁻¹ * (w.donorFirst i (w.point y) (basis j) * w.donorFirst i (w.point y) (basis k) +
    w.donorFirst i (w.point y) (basis j) * w.donorFirst i (w.point y) (basis k)) =
    w.donorFirst i (w.point y) (basis j) * w.donorFirst i (w.point y) (basis k)
  ring

/-- The contraction may now use the terminal scheme's own signed
interpolation weights. The scalar amplitude is exactly the common
partitioned amplitude of the active copy. Each summand is an actual
window rank and the right side acts at the same material point. -/
theorem terminalMeasuring_paidMatrix (w : Window Reg Lab Donor Copy n depth target)
    {K Ω : Set D} {initial : MainPacket.Event Lab depth → ℝ} (valid : w.Valid order K Ω initial)
    (event : MainPacket.Event Lab depth) (copy : Copy) (y : D) (hy : y ∈ w.domain)
    (used : w.plan.partition event copy (w.point y)*w.main.amplitude w.receiverSize event (w.point y) ≠ 0)
    (ε : ℝ) (names : Fin 5 → Donor) (kind : w.plan.scheme event copy = Funding.measuring ε names)
    (basis : Basis (Fin n) ℝ D) :
    let x := w.point y
    let α := w.plan.partition event copy x * w.main.amplitude w.receiverSize event x
    let f := fun i : Fin 5 => w.plan.baseFirst event copy x + (i.val:ℝ) • w.plan.stepFirst event copy x +
      ((i.val:ℝ)^2*ε) • w.main.firstLeft w.receiverFirst event x + (i.val:ℝ)^3 • w.main.angularFirst event x
    (∑ i : Fin 5, (α*(Funding.measuring ε names).weight i) •
      Matrix.of (fun j k : Fin n => w.rank (names i) y (basis j) (basis k))) =
      ∑ i : Fin 5, (α*(Funding.measuring ε names).weight i) •
        fundedOuter (fun j => f i (basis j)) (fun j => f i (basis j)) := by
  intro x α f
  obtain ⟨_,exactRow⟩ := terminalQuintuple_fundedRows w valid event copy y hy used ε names kind basis
  apply Finset.sum_congr rfl
  intro i _
  rw [terminalRank_square]
  exact congrArg (fun P : Matrix (Fin n) (Fin n) ℝ => (α*(Funding.measuring ε names).weight i) • P) (exactRow i)

end Terminal

end CriticalEmbedding.Endpoint
