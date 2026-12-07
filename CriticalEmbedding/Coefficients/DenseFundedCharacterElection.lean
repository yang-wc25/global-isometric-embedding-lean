import CriticalEmbedding.Coefficients.IntegerFundedPrefixTables
import CriticalEmbedding.Coefficients.RewrittenIntegerWindow
import Mathlib.Topology.Bases

/-!
# A countable family of complete arithmetic elections

Each nonempty basic open set in the joint space of normalized numerical
readings and directed shifts receives one complete arithmetic election.
The associated actual real shifts and integer characters are fixed
together. A single affine conull event tests all these candidates; the
final open neighborhood can be chosen afterwards and can depend on the
selected affine fields.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.DenseFundedCharacters

open Function Set Matrix MeasureTheory Manifold TopologicalSpace ComplexPrefix MaterialDirection FundedRestricted
  AffineFundedStall FundedPrefixInventory IntegerFundedPrefix Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedBaseline
  CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedInventory
  CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.PhysicalRegister

open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q v : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

section Candidates

variable {U L B Mark : Type*} [Fintype U] [Fintype L] [Fintype B] [Fintype Mark]

abbrev RegionSpace (n : ℕ) (pos : 0<n) (U L B : Type*) :=
  CharacterNumbers n U L B × PhysicalShift n pos

abbrev RegionIndex (n : ℕ) (pos : 0<n) (U L B : Type*) [Fintype U] [Fintype L] [Fintype B] :=
  ↥(countableBasis (RegionSpace n pos U L B))

/-- A complete arithmetic datum, including its true restored real
shifts, assigned before exposing any raw scalar. -/
def candidate (pos : 0<n) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark B ℚ)
    (Nmin : Fin 2 → ℕ) (i : RegionIndex n pos U L B) : SparseIntegerCharacters n pos B L Mark T Nmin :=
  (electIntegerCharactersAndShiftInRegion (pos := pos) axis T Nmin i.val
    (isOpen_of_mem_countableBasis i.property) (nonempty_of_mem_countableBasis i.property)).choose

theorem candidate_mem (pos : 0<n) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark B ℚ)
    (Nmin : Fin 2 → ℕ) (i : RegionIndex n pos U L B) :
    let z := candidate pos axis T Nmin i
    (z.normalized axis,z.normalizedShift) ∈ i.val :=
  (electIntegerCharactersAndShiftInRegion (pos := pos) axis T Nmin i.val
    (isOpen_of_mem_countableBasis i.property) (nonempty_of_mem_countableBasis i.property)).choose_spec

/-- Both numerical and directed-shift coordinates enter the open set.
The set can depend arbitrarily on later material and compactness choices. -/
theorem candidate_in_every_open (pos : 0<n) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark B ℚ)
    (Nmin : Fin 2 → ℕ) (V : Set (RegionSpace n pos U L B)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ i : RegionIndex n pos U L B,
      let z := candidate pos axis T Nmin i
      (z.normalized axis,z.normalizedShift) ∈ V := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨V₀,hb,_,hsub⟩ := (isBasis_countableBasis (RegionSpace n pos U L B)).exists_subset_of_mem_open hx hV
  exact ⟨⟨V₀,hb⟩,hsub (candidate_mem pos axis T Nmin ⟨V₀,hb⟩)⟩

end Candidates

section Physical

variable {W L U N Mark E H M : Type*} [Fintype W] [Fintype L] [Fintype U] [Fintype N] [Fintype Mark]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
variable {p : ℕ}

/-- All material charts for one actual row table, with both moving
quotients and every bounded deletion. The scalar fields are identified
by the original affine parameter shown in the statement. -/
def Pass (Cdrop : ℕ) (pos : 0<n) (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (basis : Module.Basis (Fin n) ℝ E) (t : Fin p → ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : PhysicalShift n pos) (w : Num n U L L) : Prop :=
  ∀ (center : A.centers) (erased : Finset (Fin q)), erased.card ≤ Cdrop*(Nat.sqrt n+1) →
    ∀ (enabled : Fin 2 → Bool) (a d : ℕ), a ≤ n → d ≤ 2 →
    ∀ (ord : (Fin a ⊕ Fin d) ≃ Fin n) (x : E), x ∈ (extChartAt I (center : M)).target →
    ∀ G : ComplexRectBlock a d,
    let s := ordinarySlot name
    let α := affineRestrictedElementaryReadings A f₀ basis names (Equiv.refl (Fin n)).toEmbedding center (coords t,x)
    let P := actualSparseColumns (e.trans channel) w α
    let T := materialGraphPlane ord (Matrix.of G)
    let F := namedDecode e (fundedSquares layout (fun j => enabled j = true) c name) (initial s reserve erased)
    let B := restrictedInitial T (materialRows P F)
    let fresh := fun i => α (rawIsolate (remainingNames s reserve erased i))
    largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of B).mulVecLin.ker
      (List.ofFn fun i => PhysicalPrefix.reading T (realCoefficientSlice n (fresh i))) < 32*(Nat.sqrt n+1)

theorem ae_candidates (Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E)
    (layout : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ i : RegionIndex n pos U L (Bank n),
      let z := candidate pos axis T Nmin i
      Pass Cdrop pos name e names reserve A coords f₀ basis t (layout z) z.actualShift (z.integerRead axis) := by
  letI : Countable (RegionIndex n pos U L (Bank n)) := (countable_countableBasis _).to_subtype
  let Z := RegionIndex n pos U L (Bank n) × (Fin 2 → Bool)
  let cand (z : Z) := candidate pos axis T Nmin z.1
  let coeff (z : Z) := (cand z).integerRead axis
  let formats (z : Z) := layout (cand z)
  let enabled (z : Z) (j : Fin 2) : Prop := z.2 j = true
  let shifts (z : Z) := (cand z).actualShift
  have hpair (a d : ℕ) (ha : a ≤ n) (hd : d ≤ 2) :=
    ae_integer_funded_stalls (a := a) (d := d) Cdrop hn hreserve pos ha hd name e names reserve
      coeff formats enabled shifts A coords f₀ hf basis
  have hall : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (a d : ℕ), a ≤ n → d ≤ 2 →
      ∀ z : Z, ∀ (center : A.centers) (erased : Finset (Fin q)), erased.card ≤ Cdrop*(Nat.sqrt n+1) →
        ∀ (ord : (Fin a ⊕ Fin d) ≃ Fin n) (x : E), x ∈ (extChartAt I (center : M)).target →
        ∀ G : ComplexRectBlock a d,
        let s := ordinarySlot name
        let α := affineRestrictedElementaryReadings A f₀ basis names (Equiv.refl (Fin n)).toEmbedding center (coords t,x)
        let P := actualSparseColumns (e.trans channel) (coeff z) α
        let H := materialGraphPlane ord (Matrix.of G)
        let F := namedDecode e (fundedSquares (formats z) (enabled z) (shifts z) name) (initial s reserve erased)
        largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of (restrictedInitial H (materialRows P F))).mulVecLin.ker
          (List.ofFn fun j => PhysicalPrefix.reading H
            (realCoefficientSlice n (α (rawIsolate (remainingNames s reserve erased j))))) < 32*(Nat.sqrt n+1) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun d => ?_
    by_cases ha : a ≤ n
    · by_cases hd : d ≤ 2
      · filter_upwards [hpair a d ha hd] with t ht
        exact fun _ _ => ht
      · exact Filter.Eventually.of_forall fun t _ h => (hd h).elim
    · exact Filter.Eventually.of_forall fun t h => (ha h).elim
  filter_upwards [hall] with t ht
  exact fun i center erased he en a d ha hd => ht a d ha hd (i,en) center erased he

/-- For a generic actual raw tuple *every* later nonempty open joint
numerical/shift window contains a full arithmetic candidate satisfying
all the physical prefix estimates at that same tuple. -/
theorem ae_every_window (Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E)
    (layout : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ V : Set (RegionSpace n pos U L (Bank n)), IsOpen V → V.Nonempty →
      ∃ z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin, (z.normalized axis,z.normalizedShift) ∈ V ∧
        Pass Cdrop pos name e names reserve A coords f₀ basis t (layout z) z.actualShift (z.integerRead axis) := by
  filter_upwards [ae_candidates Cdrop hn hreserve pos axis T Nmin name e names reserve A coords f₀ hf basis layout] with t ht
  intro V hV hne
  obtain ⟨i,hi⟩ := candidate_in_every_open pos axis T Nmin V hV hne
  exact ⟨candidate pos axis T Nmin i,hi,ht i⟩


variable [CompactSpace M]

/-- Starting from the actual conull numerical seed, intersect the affine
elections before choosing the compact graph neighborhoods. A single
preselected arithmetic datum in their joint open set then inherits both
the all-plane graph nullity and the chronological prefix bound. -/
theorem elect_graph_and_prefix {h zdim jets : ℕ} (C Δ Cdrop : ℕ)
    (hgraph : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
    (hdegree : Δ ≤ C*(Nat.sqrt n+1)) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (joint : FullJointCells (OldLine n) U (Bank n) L (Bank n) L (Free n W) n ≃ Fin zdim)
    (idx : RawNames n W L L U × Fin n ≃ Fin jets)
    (o : Fin (selectedRegisterWidth n) ↪ U) (la : Fin (selectedRegisterWidth n) ↪ L)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U L (Bank n))
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E)
    (layout : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (V : Set (RegionSpace n pos U L (Bank n))) (hV : IsOpen V) (hne : V.Nonempty)
    (rawRegion : Set (Fin p → ℝ)) (hraw : IsOpen rawRegion) (hrne : rawRegion.Nonempty)
    (rawProperty : (Fin p → ℝ) → Prop) (hprop : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), rawProperty t) :
    ∃ t ∈ rawRegion, rawProperty t ∧ ∃ z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin,
      (z.normalized axis,z.normalizedShift) ∈ V ∧
      smallNumericalRegisters (J := Free n W) (10000*(Δ+1)) (z.normalized axis) ∧
      Pass Cdrop pos name e names reserve A coords f₀ basis t (layout z) z.actualShift (z.integerRead axis) ∧
      ∀ x : M, ∃ center : A.centers, x ∈ (extChartAt I (center : M)).source ∧
        let α := affineRestrictedElementaryReadings A f₀ basis names (Equiv.refl (Fin n)).toEmbedding
          center (coords t,extChartAt I (center : M) x)
        ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank=a →
          sampledGraphNullity g.val (H₀*actualSparseColumns (e.trans channel) (z.integerRead axis) α) ≤ 16*(Δ+1) := by
  let numeric := Prod.fst '' V
  have hopen : IsOpen numeric := isOpenMap_fst V hV
  obtain ⟨w,hw,hreg,hsp⟩ := electCommonSparseSupportMenu C hgraph joint idx (e.trans channel) o la la Δ hdegree
    A coords num f₀ hf basis names numeric hopen (hne.image Prod.fst)
  obtain ⟨w',hw',hfirst⟩ := hw
  have hV₀ : (w,w'.2) ∈ V := by
    rw [← hfirst]
    exact hw'
  have hAll := ae_every_window Cdrop hn hreserve pos axis T Nmin name e names reserve A coords f₀ hf basis layout
  obtain ⟨t,ht,hp,htsp,htall⟩ :=
    ((frequently_ae_mem_iff.mpr (hraw.measure_pos volume hrne).ne').and_eventually (hprop.and (hsp.and hAll))).exists
  obtain ⟨K,hK,hsrc,hcover⟩ := compactSparseAtlasCores A
  have each (j : A.centers) := numericalSparseCoreNeighborhood C Δ A f₀ hf basis names (e.trans channel)
    (j : M) (K j) (hK j) (hsrc j) (coords t) w (fun x hx => htsp j _
      ((extChartAt I (j : M)).map_source (hsrc j hx)))
  choose O hO hmem hworks using each
  let N₀ := {k | smallNumericalRegisters (J := Free n W) (10000*(Δ+1)) k} ∩ ⋂ j : A.centers, O j
  have hN₀ : IsOpen N₀ := (smallNumericalRegisters_open _).inter (isOpen_iInter_of_finite hO)
  let W₀ : Set (RegionSpace n pos U L (Bank n)) := V ∩ Prod.fst ⁻¹' N₀
  obtain ⟨z,hz,hpass⟩ := htall W₀ (hV.inter (hN₀.preimage continuous_fst))
    ⟨(w,w'.2),hV₀,hreg,mem_iInter.mpr hmem⟩
  refine ⟨t,ht,hp,z,hz.1,hz.2.1,hpass,?_⟩
  intro x
  obtain ⟨j,hj⟩ := hcover x
  refine ⟨j,hsrc j hj,?_⟩
  intro α g a ha H₀ hr
  exact (z.integerNullity_le_normalized axis (e.trans channel) g.val H₀ α).trans
    (hworks j (z.normalized axis) (mem_iInter.mp hz.2.2 j) x hj g a ha H₀ hr)

end Physical

end CriticalEmbedding.Coefficients.DenseFundedCharacters
