import CriticalEmbedding.Coefficients.AffineFundedStallElection
import CriticalEmbedding.Coefficients.IntegralSparseWindow

/-!
# Actual integer register columns in the funded prefix

A funded first is expanded in the original scalar names of the two
integer registers, the three old column blocks, and the unrelated
isolates. Its coefficient at every subsequently appended first vanishes
identically. Therefore the preselected special readout equals the full
material first, including at an integer array chosen after the election.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.IntegerFundedPrefix

open Function Set Matrix MeasureTheory Manifold ComplexPrefix MaterialDirection FundedRestricted
  AffineFundedStall FundedPrefixInventory Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedBaseline
  CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedInventory
  CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.OldRows
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q v a d h : ℕ}

section Registers

variable {O A B L R U J V : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype L] [Fintype R]
  [Fintype U] [Fintype J] [Fintype V]

/-- The real coefficient of a particular original scalar in one column
of the physical sampling matrix. Unrelated channels read just themselves. -/
def registerWeight (w : JointNumberSpace O U A L B R) :
    RegisteredNames O A B J → RegisteredInputs L R U J → ℝ
  | .inl o, .inl l => w (.inl (o,l))
  | .inl o, .inr (.inl r) => w (.inr (.inl (o,r)))
  | .inl o, .inr (.inr (.inl u)) => w (.inr (.inr (.inl (o,u))))
  | .inr (.inl a), .inl l => w (.inr (.inr (.inr (.inl (a,l)))))
  | .inr (.inr (.inl b)), .inr (.inl r) => w (.inr (.inr (.inr (.inr (b,r)))))
  | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => if i = j then 1 else 0
  | _,_ => 0

theorem actual_column (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (α : RegisteredInputs L R U J → Fin n → ℝ) (b : Fin n) (j : Fin v) :
    actualSparseColumns ord w α b j =
      (∑ k, registerWeight w (ord j) k * α k b : ℝ) := by
  obtain ⟨t,rfl⟩ := ord.symm.surjective j
  rcases t with o | (u | (u | u)) <;>
    simp [actualSparseColumns,registerSynthesis,registerWeight,Fintype.sum_sum_type,Matrix.mul_apply,
      Matrix.map_apply,Matrix.add_apply,ite_mul] <;> first | rfl | exact add_assoc _ _ _

/-- Synthesize an entire genuine special row on the original raw scalar
index set. This definition does not remove prospective ordinary inputs. -/
def scalarWeight (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (f : Fin v → ℝ) (k : RegisteredInputs L R U J) : ℝ := ∑ j, f j * registerWeight w (ord j) k

theorem actual_mulVec (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (α : RegisteredInputs L R U J → Fin n → ℝ) (f : Fin v → ℝ) (i : Fin n) :
    (actualSparseColumns ord w α).mulVec (fun j => (f j : ℂ)) i =
      (∑ k, scalarWeight ord w f k * α k i : ℝ) := by
  change ∑ j, actualSparseColumns ord w α i j * (f j : ℂ) = _
  simp_rw [actual_column]
  simp only [scalarWeight,Finset.sum_mul]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scalarWeight_free (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (f : Fin v → ℝ) (j : J) :
    scalarWeight ord w f (.inr (.inr (.inr j))) = f (ord.symm (.inr (.inr (.inr j)))) := by
  let u := ord.symm (.inr (.inr (.inr j)))
  change ∑ x, f x * registerWeight w (ord x) (.inr (.inr (.inr j))) = _
  rw [Finset.sum_eq_single u]
  · simp [u,registerWeight]
  · intro x _ hx
    have hn : ord x ≠ .inr (.inr (.inr j)) := fun he => hx (ord.eq_symm_apply.mpr he)
    rcases h : ord x with l | (b | (b | j'))
    · simp [registerWeight]
    · simp [registerWeight]
    · simp [registerWeight]
    · have hne : j' ≠ j := fun h' => hn (h.trans (congrArg (fun u => Sum.inr (Sum.inr (Sum.inr u))) h'))
      simp [registerWeight,hne]
  · simp

/-- Original raw parameters can also contain fields unrelated to this
sampling matrix. Extend the true coefficients by zero on those names. -/
def globalWeight {T : Type*} (raw : T ↪ V) (c : T → ℝ) (j : V) : ℝ :=
  if h : j ∈ range raw then c h.choose else 0

theorem globalWeight_in {T : Type*} (raw : T ↪ V) (c : T → ℝ) (j : T) :
    globalWeight raw c (raw j) = c j := by
  let h : raw j ∈ range raw := ⟨j,rfl⟩
  simp only [globalWeight,dif_pos h]
  exact congrArg c (raw.injective h.choose_spec)

theorem sum_globalWeight {T : Type*} [Fintype T] (raw : T ↪ V) (c : T → ℝ) (x : V → ℝ) :
    ∑ j, globalWeight raw c j * x j = ∑ i, c i * x (raw i) := by
  classical
  let s := Finset.univ.map raw
  have hsub : ∀ j ∈ (Finset.univ : Finset V), j ∉ s → globalWeight raw c j * x j = 0 := by
    intro j _ hj
    have hn : j ∉ range raw := by
      rintro ⟨i,rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp [globalWeight,hn]
  calc
    _ = ∑ j ∈ s, globalWeight raw c j * x j :=
      (Finset.sum_subset (Finset.subset_univ s) hsub).symm
    _ = _ := by simp [s,Finset.sum_map,globalWeight_in]

/-- Removing a whole subsequent scalar list from the summation indices
preserves the first exactly, provided its actual coefficients vanish
on that list. This also covers raw registers outside the chosen channel. -/
theorem sum_outside {m : ℕ} (fresh : Fin m ↪ V) (c x : V → ℝ) (hc : ∀ i, c (fresh i) = 0) :
    ∑ j : Outside fresh, c j.val*x j.val = ∑ j, c j*x j := by
  have hh := Fintype.sum_subtype_add_sum_subtype (fun j : V => j ∉ range fresh) (fun j => c j*x j)
  have hz : (∑ j : {j : V // ¬ j ∉ range fresh}, c j.val*x j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨i,hi⟩ := not_not.mp j.property
    rw [← hi,hc,zero_mul]
  simpa only [hz,add_zero] using hh

end Registers

section Physical

variable {W L R U N : Type*} [Fintype W] [Fintype L] [Fintype R] [Fintype U] [Fintype N]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

def rawIsolate : W ↪ PhysicalRegister.RawNames n W L R U where
  toFun j := .inr (.inr (.inr (.inr (.inl j))))
  inj' := by
    intro i j he
    exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he))))

def rawLabels (raw : PhysicalRegister.RawNames n W L R U ↪ N) : W ↪ N := rawIsolate.trans raw

theorem channel_isolate (j : W) :
    PhysicalRegister.channel (ordinaryVertex (G := Fin (count n)) (L := OldLine n)
      (A := RetainedPlanePoint n) (Q := Quints n) (T := Triples n) j) = .inr (.inr (.inr (.inr (.inl j)))) := rfl

/-- These are the actual coefficient functions of the physical table
from which the columnwise squares in `fundedSquares` are constructed. -/
def fundedFirsts {b : ℕ} (hn : 0<n)
    (layout : Fin 2 → Layout (Fin (b+12)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W)
    (e : Fin v ≃ AllVertices (OldLine n) (RetainedPlanePoint n) W (Fin (b+12)) (Quints n) (Triples n)) :
    Fin q → Fin v → ℝ :=
  fun i j => tableFirst layout enabled (old c) (fallback c) (name i) (e j)

theorem fundedFirsts_isolate {b : ℕ} (hn : 0<n)
    (layout : Fin 2 → Layout (Fin (b+12)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W)
    (e : Fin v ≃ AllVertices (OldLine n) (RetainedPlanePoint n) W (Fin (b+12)) (Quints n) (Triples n))
    (i : Fin q) (j : W) :
    fundedFirsts hn layout enabled c name e i (e.symm (ordinaryVertex j)) =
      if name i = ordinaryName j then 1 else 0 := by
  change tableFirst layout enabled (old c) (fallback c) (name i) (e (e.symm (ordinaryVertex j))) = _
  rw [e.apply_symm_apply,ordinary_entry]
  by_cases h : name i=ordinaryName j <;> simp [h]

theorem not_ordinary_name {hn : 0<n} (slotName : Fin q ≃ FullPositions n hn W)
    (i : Fin q) (hi : i ∉ ordinarySlots slotName) (j : W) : slotName i ≠ ordinaryName j := by
  intro h
  have he : ordinarySlot slotName j = i := slotName.injective ((slotName.apply_symm_apply _).trans h.symm)
  exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,he⟩)


abbrev Num (n : ℕ) (U L R : Type*) :=
  JointNumberSpace (OldLine n) U (PhysicalRegister.Bank n) L (PhysicalRegister.Bank n) R

def weights (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (f : Fin v → ℝ) : N → ℝ :=
  globalWeight raw (scalarWeight (e.trans PhysicalRegister.channel) w f)

theorem weight_at_isolate (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (f : Fin v → ℝ) (u : W) :
    weights e w raw f (rawLabels raw u) = f (e.symm (ordinaryVertex u)) := by
  change globalWeight raw (scalarWeight (e.trans PhysicalRegister.channel) w f) (raw (rawIsolate u)) = _
  rw [globalWeight_in]
  exact scalarWeight_free (e.trans PhysicalRegister.channel) w f (.inr (.inl u))

theorem first_at_global (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (α : N → Fin n → ℝ) (f : Fin v → ℝ) (i : Fin n) :
    (actualSparseColumns (e.trans PhysicalRegister.channel) w (fun j => α (raw j))).mulVec
      (fun j => (f j : ℂ)) i = (∑ j, weights e w raw f j * α j i : ℝ) := by
  rw [actual_mulVec]
  exact congrArg ((↑) : ℝ → ℂ) (sum_globalWeight raw (scalarWeight (e.trans PhysicalRegister.channel) w f)
    (fun j => α j i)).symm

theorem ordinary_fundedFirst (hn : 0<n) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W) (e : Fin v ≃ PhysicalVertices n W) (j : W) :
    fundedFirsts hn layout enabled c name e (ordinarySlot name j) =
      (Pi.single (e.symm (ordinaryVertex j)) 1 : Fin v → ℝ) := by
  have hat (v : PhysicalVertices n W) :
      tableFirst layout enabled (old c) (fallback c) (ordinaryName j) v = if ordinaryVertex j = v then 1 else 0 := by
    rcases v with y | y
    · simp [tableFirst,ordinaryName,ordinaryVertex,old,oldReading,expandName,namedFirst,elementaryCoordinate]
    · simp [tableFirst,ordinaryName,ordinaryVertex]
  funext k
  change tableFirst layout enabled (old c) (fallback c) (name (ordinarySlot name j)) (e k) = _
  rw [show name (ordinarySlot name j) = ordinaryName j from name.apply_symm_apply _,hat]
  by_cases h : ordinaryVertex j = e k
  · have he := e.symm_apply_eq.mpr h
    simp [h,Pi.single_apply,he]
  · have he : e.symm (ordinaryVertex j) ≠ k := fun hk => h (e.symm_apply_eq.mp hk)
    simp [h,Pi.single_apply,he,Ne.symm he]

theorem physical_free_column (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (α : N → Fin n → ℝ) (j : W) :
    (actualSparseColumns (e.trans PhysicalRegister.channel) w (fun j => α (raw j))).col
      (e.symm (ordinaryVertex j)) = realCoefficientSlice n (α (rawLabels raw j)) := by
  funext b
  change actualSparseColumns (e.trans PhysicalRegister.channel) w (fun k => α (raw k)) b (e.symm (ordinaryVertex j)) = _
  simp only [actualSparseColumns,Matrix.of_apply,Equiv.trans_apply,e.apply_symm_apply]
  all_goals rfl

theorem named_material_row (hn : 0<n) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W) (e : Fin v ≃ PhysicalVertices n W)
    (P : Matrix (Fin n) (Fin v) ℂ) (live : Fin h ↪ Fin q) (j : Fin h) :
    materialRows P (namedDecode e (fundedSquares layout enabled c name) live) j =
      ordinaryRow (P.mulVec (fun k => (fundedFirsts hn layout enabled c name e (live j) k : ℂ))) := by
  let f := fun k => (fundedFirsts hn layout enabled c name e (live j) k : ℂ)
  have hs : (((fundedSquares layout enabled c name (live j)).submatrix e e).map (algebraMap ℝ ℂ)) =
      Matrix.vecMulVec f f := by
    ext i l
    change algebraMap ℝ ℂ (_ * _) = _ * _
    exact map_mul _ _ _
  change push P ((Fintype.linearCombination ℂ (fun i => ((fundedSquares layout enabled c name (live i)).submatrix e e).map
      (algebraMap ℝ ℂ))) (Pi.single j 1)) = _
  rw [Fintype.linearCombination_apply_single,one_smul,hs,push_apply,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]
  rfl

/-- The finite list of special material coefficients is defined on the
complement of the genuine future scalar names. Its values come from
the original five blocks of the physical integer matrix. -/
def tableWeights {r : ℕ} (hn : 0<n) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W) (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) :
    Fin (specials (ordinarySlot name) erased).card →
      Outside (freshLabels (ordinarySlot name) reserve erased (rawLabels raw)) → ℝ :=
  fun i k => weights e w raw (fundedFirsts hn layout enabled c name e
    (ordered (specials (ordinarySlot name) erased) i)) k.val

theorem tableWeights_read {r : ℕ} (hn : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W) (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (α : N → Fin n → ℝ) (i : Fin (specials (ordinarySlot name) erased).card) :
    let s := ordinarySlot name
    let fresh := freshLabels s reserve erased (rawLabels raw)
    let C := tableWeights hn layout enabled c name e w raw reserve erased
    let P := actualSparseColumns (e.trans PhysicalRegister.channel) w (fun j => α (raw j))
    let f := fundedFirsts hn layout enabled c name e (ordered (specials s erased) i)
    P.mulVec (fun j => (f j : ℂ)) = realCoefficientSlice n (fun b => ∑ k : Outside fresh, C i k * α k.val b) := by
  intro s fresh C P f
  have hzero (j : Fin (remaining s reserve erased).card) : weights e w raw f (fresh j) = 0 := by
    change weights e w raw f (rawLabels raw (remainingNames s reserve erased j)) = 0
    rw [weight_at_isolate]
    change fundedFirsts hn layout enabled c name e _ _ = 0
    let k := ordered (specials s erased) i
    let j' := remainingNames s reserve erased j
    have ne : name k≠ordinaryName j' := not_ordinary_name name k
      (specials_not_ordinary s erased (ordered_mem _ i)) j'
    exact (fundedFirsts_isolate (b := colors n) hn layout enabled c name e k j').trans (if_neg ne)
  funext b
  change P.mulVec (fun j => (f j : ℂ)) b =
    (∑ k : Outside fresh, weights e w raw f k.val * α k.val b : ℝ)
  exact (first_at_global e w raw α f b).trans (congrArg ((↑) : ℝ → ℂ)
    (sum_outside fresh (weights e w raw f) (fun j => α j b) hzero).symm)


/-- The physical formal decode followed by true material congruence,
in exactly the order used to count recursive stalls. Both parts of
the initial block are literal matrices. -/
theorem funded_material_split {r : ℕ} (hn : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W) (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (α : N → Fin n → ℝ) :
    let s := ordinarySlot name
    let labels := rawLabels raw
    let fresh := freshLabels s reserve erased labels
    let C := tableWeights hn layout enabled c name e w raw reserve erased
    let P := actualSparseColumns (e.trans PhysicalRegister.channel) w (fun j => α (raw j))
    let ambient := fun i => ordinaryRow (realCoefficientSlice n (fun b => ∑ k : Outside fresh, C i k * α k.val b))
    materialRows P (namedDecode e (fundedSquares layout enabled c name) (initial s reserve erased)) =
      withReserve ambient (fun j => α (labels (reserveNames s reserve erased j))) := by
  intro s labels fresh C P ambient
  funext j
  rw [named_material_row hn layout enabled c name e P]
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective j
  cases u with
  | inl i =>
    rw [initial_left]
    simp only [withReserve,Equiv.symm_apply_apply,Sum.elim_inl]
    exact congrArg ordinaryRow (tableWeights_read hn layout enabled c name e w raw reserve erased α i)
  | inr i =>
    rw [initial_right,ordinary_fundedFirst]
    let x := e.symm (ordinaryVertex (reserveNames s reserve erased i))
    have hsingle : (fun j : Fin v => (((Pi.single x 1 : Fin v → ℝ) j : ℝ) : ℂ)) = Pi.single x 1 := by
      funext j
      by_cases he : x=j
      · subst j
        simp
      · simp [Pi.single_apply,he,Ne.symm he]
    rw [hsingle,Matrix.mulVec_single_one]
    simp only [withReserve,Equiv.symm_apply_apply,Sum.elim_inr]
    exact congrArg ordinaryRow (physical_free_column e w raw α _)

/-- The analytic prefix score block is the restriction of the genuine
integer material columns on the true funding table. -/
theorem recipe_actual {r : ℕ} {X : Type*} (hn : 0<n)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn W) (e : Fin v ≃ PhysicalVertices n W) (w : Num n U L R)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (reserve : Fin r ↪ W) (erased : Finset (Fin q))
    (ord : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d) (x : X) (z : Raw N n) :
    let s := ordinarySlot name
    let labels := rawLabels raw
    let fresh := freshLabels s reserve erased labels
    let C := tableWeights hn layout enabled c name e w raw reserve erased
    let P := actualSparseColumns (e.trans PhysicalRegister.channel) w (fun j => (z (raw j)).2)
    let T := Matrix.of (graphPlane ord graph x)
    (recipe ord graph (fun _ => C) (savedLabels s reserve erased labels) (x,fun k : Outside fresh => z k.val)).1 =
      restrictedInitial T (materialRows P (namedDecode e (fundedSquares layout enabled c name) (initial s reserve erased))) := by
  intro s labels fresh C P T
  rw [funded_material_split hn layout enabled c name e w raw reserve erased (fun j => (z j).2)]
  let point : ℝ × Raw (Outside fresh) n := (0,fun k => z k.val)
  exact recipe_eq_restricted ord (fun _ : ℝ => graph x) (fun _ => C)
    (savedLabels s reserve erased labels) point

end Physical

section Election

variable {E H M W L R U N : Type*} [Fintype W] [Fintype L] [Fintype R] [Fintype U] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {p : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

theorem original_readings (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (basis : Module.Basis (Fin n) ℝ E)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (c : M) (t : Fin p → ℝ) (x : E) :
    (fun j => (affineMaterialReadings A coords f₀ basis c (t,x) (raw j)).2) =
      affineRestrictedElementaryReadings A f₀ basis raw (Equiv.refl (Fin n)).toEmbedding c (coords t,x) := rfl

/-- One original affine parameter passes all integer numerical arrays,
all admissible deletion lists and every moving complex quotient graph.
The chronological count uses the restricted material matrix of the same
actual funded table that enters the sparse integer graph bound. -/
theorem ae_integer_funded_stalls {Z : Type*} [Countable Z] (Cdrop : ℕ)
    (hn : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (pos : 0<n) (ha : a ≤ n) (hd : d ≤ 2)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (raw : PhysicalRegister.RawNames n W L R U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (numbers : Z → Num n U L R)
    (layout : Z → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (enabled : Z → Fin 2 → Prop)
    (shift : Z → RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (z : Z) (center : A.centers) (erased : Finset (Fin q)),
      erased.card ≤ Cdrop*(Nat.sqrt n+1) → ∀ (ord : (Fin a ⊕ Fin d) ≃ Fin n) (x : E),
      x ∈ (extChartAt I (center : M)).target → ∀ G : ComplexRectBlock a d,
      let s := ordinarySlot name
      let α := affineRestrictedElementaryReadings A f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x)
      let P := actualSparseColumns (e.trans PhysicalRegister.channel) (numbers z) α
      let T := materialGraphPlane ord (Matrix.of G)
      let F := namedDecode e (fundedSquares (layout z) (enabled z) (shift z) name) (initial s reserve erased)
      let B := restrictedInitial T (materialRows P F)
      let fresh := fun i => α (rawIsolate (remainingNames s reserve erased i))
      largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of B).mulVecLin.ker
        (List.ofFn fun i => PhysicalPrefix.reading T (realCoefficientSlice n (fresh i))) < 32*(Nat.sqrt n+1) := by
  let s := ordinarySlot name
  let labels := rawLabels raw
  let Y := Fin 0 → ℝ
  let X := GraphMark E Y a d
  let graph := fun x : X => x.2.2
  let weight (z : Z) (_ : A.centers) (D : Finset (Fin q)) (_ : (Fin a ⊕ Fin d) ≃ Fin n)
      (_ : X × Raw (Outside (freshLabels s reserve D labels)) n) :=
    tableWeights pos (layout z) (enabled z) (shift z) name e (numbers z) raw reserve D
  have hY : Module.finrank ℝ Y ≤ n/20+0*(Nat.sqrt n+1) := by simp [Y]
  have all := ae_all_numerical_graphs 0 Cdrop hn hreserve ha hd hY s reserve labels A coords f₀ hf basis
    weight (fun _ _ _ _ => contDiff_const)
  filter_upwards [all] with t ht
  intro z center erased he ord x hx G
  let ξ : X := (x,(0,G))
  let jets := affineMaterialReadings A coords f₀ basis center (t,x)
  let α := affineRestrictedElementaryReadings A f₀ basis raw (Equiv.refl (Fin n)).toEmbedding center (coords t,x)
  have hα : (fun j => (jets (raw j)).2) = α := original_readings A coords f₀ basis raw center t x
  have h := ht z center erased he ord x 0 G hx
  let C := tableWeights pos (layout z) (enabled z) (shift z) name e (numbers z) raw reserve erased
  let fresh := freshLabels s reserve erased labels
  let inp : X × Raw (Outside fresh) n := (ξ,fun k => jets k.val)
  let bank := recipe ord graph (fun _ => C) (savedLabels s reserve erased labels) inp
  change largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of bank.1).mulVecLin.ker
    (List.ofFn fun i => PhysicalPrefix.reading (materialGraphPlane ord (Matrix.of G))
      (realCoefficientSlice n (jets (fresh i)).2)) < _ at h
  have hb := recipe_actual pos (layout z) (enabled z) (shift z) name e (numbers z) raw reserve erased ord graph ξ jets
  change bank.1 = _ at hb
  rw [hα] at hb
  rw [hb] at h
  exact h

end Election

end CriticalEmbedding.Coefficients.IntegerFundedPrefix
