import CriticalEmbedding.Coefficients.DenseFundedCharacterElection

/-!
# Both directed master shifts and the compact rewritten row window

The pair of actual nonzero shifts at each directed triple varies in its
ordinary coefficient topology. A countable family of such master data,
combined with the arithmetic candidates carrying the restored old shifts,
works at one real affine parameter. The same candidates can therefore be
chosen inside a compact corank/complement window formed afterwards.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.DenseRewrittenFunding

open Function Set TopologicalSpace Matrix MeasureTheory Manifold Continuation DenseFundedCharacters
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedBaseline
  CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedInventory
  CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.OldRows
  CriticalEmbedding.Incidence.PhysicalRegister
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q v p : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

abbrev ShiftPair (n : ℕ) := (Fin 2 → Triples n → ℝ) × (Fin 2 → Triples n → ℝ)
abbrev MasterChoices (n : ℕ) := {z : ShiftPair n // ∀ a j, z.1 a j ≠ 0 ∧ z.2 a j ≠ 0}

def layout (z : MasterChoices n) (a : Fin 2) :
    Layout (Fin (count n)) (Quints n) (Triples n) :=
  namedLayout (count n) (colors n) (z.val.1 a) (z.val.2 a) (fun j => (z.property a j).1) (fun j => (z.property a j).2)

theorem left_continuous (a : Fin 2) (j : Triples n) : Continuous (fun z : MasterChoices n => z.val.1 a j) :=
  (continuous_apply j).comp ((continuous_apply a).comp (continuous_fst.comp continuous_subtype_val))

theorem right_continuous (a : Fin 2) (j : Triples n) : Continuous (fun z : MasterChoices n => z.val.2 a j) :=
  (continuous_apply j).comp ((continuous_apply a).comp (continuous_snd.comp continuous_subtype_val))

/-- Every entry of each funded row is continuous in the actual pair of
directed shifts. The private donor of a triple carries coefficients
1, minus its own left shift, and minus its own right shift. -/
theorem paidFirst_continuous (a : Fin 2) (i : PaidName (Quints n) (Triples n)) (k : Bank n) :
    Continuous (fun z : MasterChoices n => paidFirst (layout z a) i k) := by
  rcases i with ⟨j,s⟩ | ⟨j,s⟩
  · rcases k with (⟨l,t⟩ | l) | ⟨g,t⟩
    · change Continuous (fun _ : MasterChoices n => if j=l then (s.val : ℝ)^t.val else 0)
      exact continuous_const
    · change Continuous (fun _ : MasterChoices n => (0 : ℝ))
      exact continuous_const
    · change Continuous (fun _ : MasterChoices n => (s.val : ℝ)^3 *
          inGroup ((primaryEquiv (count n)).symm j.1.1) g t)
      exact continuous_const
  · rcases k with (⟨l,t⟩ | l) | ⟨g,t⟩
    · change Continuous (fun _ : MasterChoices n => (0 : ℝ))
      exact continuous_const
    · by_cases h : j=l
      · subst l
        simp only [paidFirst,Sum.elim_inr,tripleSlot,if_pos rfl]
        fin_cases s
        · exact continuous_const
        · exact (left_continuous a j).neg
        · exact (right_continuous a j).neg
      · simp only [paidFirst,Sum.elim_inr,tripleSlot,if_neg h]
        exact continuous_const
    · fin_cases s <;> simp only [paidFirst,Sum.elim_inr,tripleSlot,layout,namedLayout] <;>
        exact continuous_const

abbrev MasterIndex (n : ℕ) := ↥(countableBasis (MasterChoices n))

def masterCandidate (i : MasterIndex n) : MasterChoices n :=
  (nonempty_of_mem_countableBasis i.property).choose

theorem masterCandidate_mem (i : MasterIndex n) : masterCandidate i ∈ i.val :=
  (nonempty_of_mem_countableBasis i.property).choose_spec

section Density

variable {U L B Mark : Type*} [Fintype U] [Fintype L] [Fintype B] [Fintype Mark]

/-- A product-neighborhood argument leaves all couplings between both
master families, the directed old shifts and the integer columns in
the final test. A single countable list of actual choices works. -/
theorem paired_candidates_dense (pos : 0<n) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20))
    (T : Fin 2 → Matrix Mark B ℚ) (Nmin : Fin 2 → ℕ)
    (V : Set (RegionSpace n pos U L B × MasterChoices n)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ i : RegionIndex n pos U L B, ∃ j : MasterIndex n,
      let z := candidate pos axis T Nmin i
      ((z.normalized axis,z.normalizedShift),masterCandidate j) ∈ V := by
  obtain ⟨⟨x,y⟩,hxy⟩ := hne
  obtain ⟨S,U₀,hS,hU,hx,hy,hsub⟩ := isOpen_prod_iff.mp hV x y hxy
  obtain ⟨i,hi⟩ := candidate_in_every_open pos axis T Nmin S hS ⟨x,hx⟩
  obtain ⟨B₀,hB,_,hBV⟩ := (isBasis_countableBasis (MasterChoices n)).exists_subset_of_mem_open hy hU
  let j : MasterIndex n := ⟨B₀,hB⟩
  exact ⟨i,j,hsub ⟨hi,hBV (masterCandidate_mem j)⟩⟩

end Density

section Rows

variable {W E H M P : Type*} [Fintype W] [PseudoMetricSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The full rewritten global scalar, including supplementary and
cutoff terms, has continuously varying actual first jet on the common
master and old shift parameter space. -/
theorem rewritten_family (pos : 0<n) (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (master : P → MasterChoices n) (hm : Continuous master) (sh : P → PhysicalShift n pos)
    (hs : ∀ j, Continuous fun w => sh w j) (G : PhysicalVertices n W → P → M → ℝ)
    (hg : ∀ i, AtlasFirstFamily A b (G i))
    (ρ : OldLine n → M → ℝ) (supply : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hsup : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply i))
    (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) (hb : ∀ a i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a i))
    (j : FullPositions n pos W) :
    AtlasFirstFamily A b (fun w => FlagStarRows.scalar (layout (master w)) (sh w) (fun i => G i w) ρ supply θ bank j) := by
  rcases j with (a | (e | i)) | ⟨a,j⟩
  · exact hg _
  · let line := G (.inl (.inl e.val.1))
    let pt := G (.inl (.inr (.inl e.val.2)))
    have hfix := AtlasFirstFamily.fixed (W := P) A b _ ((hρ e.val.1).mul (hsup e))
    have hp := AtlasFirstFamily.addScaled A b line pt (hg _) (hg _) (fun w => -sh w e) (hs e).neg
    have hh := AtlasFirstFamily.addScaled A b _ _ hp hfix (fun _ => 1) continuous_const
    have eq : (fun w => FlagStarRows.scalar (layout (master w)) (sh w) (fun i => G i w)
        ρ supply θ bank (.inl (.inr (.inl e)))) =
        (fun w x => line w x+(-sh w e)*pt w x+1*(ρ e.val.1*supply e) x) := by
      funext w x
      simp [FlagStarRows.scalar,FlagStarRows.edgeScalar,fundedOldPotential,line,pt,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
    rw [eq]
    exact hh
  · exact hg _
  · have hpaid := AtlasFirstFamily.linear A b (fun v => G (.inr (a,v))) (fun _ => hg _)
      (fun w => paidFirst (layout (master w) a) j) (fun v => (paidFirst_continuous a j v).comp hm)
    have hfix := AtlasFirstFamily.fixed (W := P) A b _ ((hθ a).mul (hb a j))
    have hh := AtlasFirstFamily.addScaled A b _ _ hpaid hfix (fun _ => 1) continuous_const
    have eq : (fun w => FlagStarRows.scalar (layout (master w)) (sh w) (fun i => G i w)
        ρ supply θ bank (.inr (a,j))) =
        (fun w x => linearMaterialPotential (paidFirst (layout (master w) a) j)
          (fun v => G (.inr (a,v)) w) x+1*(θ a*bank a j) x) := by
      funext w x
      simp [FlagStarRows.scalar,rewrittenFundedScalar,fundedPaidPotential]
    rw [eq]
    exact hh

/-- A compact corank and disabled complement neighborhood for any family
of actual rows whose physical firsts vary continuously. This common
neighborhood also applies to changes to the master template itself. -/
theorem compact_row_window [CompactSpace M] (pos : 0<n) (A : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (name : Fin q ≃ FullPositions n pos W)
    (D : Fin 2 → Set M) (hD : ∀ a, IsClosed (D a)) (F : P → Fin q → M → ℝ)
    (hF : ∀ i, AtlasFirstFamily A b (fun s => F s i)) (s : P)
    (h : rewrittenRowsGood (I := I) (F s) name D) :
    ∃ V : Set P, IsOpen V ∧ s ∈ V ∧ ∀ z ∈ V, rewrittenRowsGood (I := I) (F z) name D := by
  obtain ⟨V,hV,hs,hfull⟩ := compactScalarCorankWindow A b F (fun z i => (hF i).1 z) (fun i => (hF i).2)
    univ isCompact_univ s 1 (fun x _ => h.1 x)
  let sub (a : Fin 2) := {i : Fin q // i ∉ fundedPositions name a}
  have sub_iff (z : P) (a : Fin 2) (x : M) :
      Module.finrank ℝ (Fintype.linearCombination ℝ
        (fun i : sub a => intrinsicScalarSquare (I := I) (F z i.val) x)).ker ≤ 0 ↔
      LinearIndependent ℝ (fun i : sub a => intrinsicScalarSquare (I := I) (F z i.val) x) := by
    rw [Nat.le_zero]
    exact finiteRowKernel_zero_iff _
  have each (a : Fin 2) := compactScalarCorankWindow A b (fun z (i : sub a) => F z i.val)
    (fun z i => (hF i.val).1 z) (fun i => (hF i.val).2) (D a) (hD a).isCompact s 0
    (fun x hx => (sub_iff s a x).mpr (h.2 a x hx))
  choose O hO hsO htest using each
  refine ⟨V ∩ ⋂ a, O a,hV.inter (isOpen_iInter_of_finite hO),⟨hs,mem_iInter.mpr hsO⟩,?_⟩
  intro z hz
  exact ⟨fun x => hfull z hz.1 x (mem_univ _),fun a x hx => (sub_iff z a x).mp
    (htest a z (mem_iInter.mp hz.2 a) x hx)⟩

end Rows

section Election

variable {W L U N Mark E H M : Type*} [Fintype W] [Fintype L] [Fintype U] [Fintype N] [Fintype Mark]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]

abbrev AllCoordinates (n : ℕ) (pos : 0<n) (U L : Type*) :=
  RegionSpace n pos U L (Bank n) × MasterChoices n

/-- The arithmetic candidate and both sets of directed shifts have
indices in the fixed countable library used by the raw transversality
statements. -/
def IsCandidatePair (pos : 0<n) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20))
    (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin) (m : MasterChoices n) : Prop :=
  ∃ (i : RegionIndex n pos U L (Bank n)) (j : MasterIndex n),
    z = candidate pos axis T Nmin i ∧ m = masterCandidate j

/-- Almost every single raw tuple supports choices in *every* later
open region even if both sets of directed master shifts are selected
only after the raw tuple. -/
theorem ae_joint_windows_in_menu (Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ V : Set (AllCoordinates n pos U L), IsOpen V → V.Nonempty →
      ∃ (z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin) (m : MasterChoices n),
        IsCandidatePair pos axis T Nmin z m ∧ ((z.normalized axis,z.normalizedShift),m) ∈ V ∧
        Pass Cdrop pos name e names reserve A coords f₀ basis t (layout m) z.actualShift (z.integerRead axis) := by
  letI : Countable (MasterIndex n) := (countable_countableBasis _).to_subtype
  have hall : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ j : MasterIndex n, ∀ i : RegionIndex n pos U L (Bank n),
      let z := candidate pos axis T Nmin i
      Pass Cdrop pos name e names reserve A coords f₀ basis t (layout (masterCandidate j))
        z.actualShift (z.integerRead axis) :=
    ae_all_iff.mpr fun j => ae_candidates Cdrop hn hreserve pos axis T Nmin name e names reserve
      A coords f₀ hf basis (fun _ => layout (masterCandidate j))
  filter_upwards [hall] with t ht
  intro V hV hne
  obtain ⟨i,j,hij⟩ := paired_candidates_dense pos axis T Nmin V hV hne
  exact ⟨candidate pos axis T Nmin i,masterCandidate j,⟨i,j,rfl,rfl⟩,hij,ht j i⟩

/-- The same election with the arithmetic data in their original types. -/
theorem ae_joint_windows (Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ V : Set (AllCoordinates n pos U L), IsOpen V → V.Nonempty →
      ∃ (z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin) (m : MasterChoices n),
        ((z.normalized axis,z.normalizedShift),m) ∈ V ∧
        Pass Cdrop pos name e names reserve A coords f₀ basis t (layout m) z.actualShift (z.integerRead axis) := by
  filter_upwards [ae_joint_windows_in_menu Cdrop hn hreserve pos axis T Nmin name e names reserve A coords f₀ hf basis] with t ht
  intro V hV hne
  obtain ⟨z,m,_,h⟩ := ht V hV hne
  exact ⟨z,m,h⟩

variable [CompactSpace M]

/-- At a common affine tuple, first keep the original rewritten scalar
kernel on the compact manifold and both compact disabled sets, then
intersect these open tests with every compact sparse graph chart.
The integral restoration acts on the entire scalar potential, including
its correction fields. The eventual integer table also satisfies all
prefix counts there, with these very same selected master shifts. -/
theorem ae_rewritten_graph_and_prefix_in_menu (C Δ Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ w₀ : AllCoordinates n pos U L,
      ∀ (ρ : OldLine n → M → ℝ) (supply : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → M → ℝ)
        (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ),
      (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) → (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply i)) →
      (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) → (∀ i j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank i j)) →
      ∀ (D : Fin 2 → Set M), (∀ a, IsClosed (D a)) → ∀ V : Set (AllCoordinates n pos U L), IsOpen V → w₀ ∈ V →
      let atoms := fun i => affineGlobalField A f₀ (coords t) (names i)
      let read (k : A.centers) (x : E) := affineRestrictedElementaryReadings A f₀ b names
        (Equiv.refl (Fin n)).toEmbedding (k : M) (coords t,x)
      let F (m : MasterChoices n) w sh es bs := fun i =>
        FlagStarRows.scalar (layout m) sh (characterPhysicalFields w atoms) ρ es θ bs (name i)
      (∀ (k : A.centers) x, x ∈ (extChartAt I (k : M)).target → ∀ g : SparseStarMenu n v C Δ,
        realTwoComplexSixteen g.val (realSparseMaterialColumns (e.trans channel) w₀.1.1 (read k x))) →
      rewrittenRowsGood (I := I) (F w₀.2 w₀.1.1 w₀.1.2 supply bank) name D →
      ∃ (z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin) (m : MasterChoices n),
        IsCandidatePair pos axis T Nmin z m ∧ ((z.normalized axis,z.normalizedShift),m) ∈ V ∧
        Pass Cdrop pos name e names reserve A coords f₀ b t (layout m) z.actualShift (z.integerRead axis) ∧
        rewrittenRowsGood (I := I) (F m (z.integerRead axis) z.actualShift
          (fun j x => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * supply j x)
          (fun a j x => (z.masterScale a : ℝ) * bank a j x)) name D ∧
        ∀ x : M, ∃ k : A.centers, x ∈ (extChartAt I (k : M)).source ∧
          ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank=a →
            sampledGraphNullity g.val (H₀ * actualSparseColumns (e.trans channel) (z.integerRead axis)
              (read k (extChartAt I (k : M) x))) ≤ 16*(Δ+1) := by
  filter_upwards [ae_joint_windows_in_menu Cdrop hn hreserve pos axis T Nmin name e names reserve A coords f₀ hf b] with t ht
  intro w₀ ρ supply θ bank hρ hsup hθ hb D hD V hV hv atoms read F hsparse hseed
  let P := AllCoordinates n pos U L
  have hat (i : RawNames n W L L U) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (atoms i) :=
    (hf (names i)).add (finiteJetField_contMDiff A (coords t) (names i))
  let G (i : PhysicalVertices n W) (z : P) := characterPhysicalFields z.1.1 atoms i
  have hG (i) : AtlasFirstFamily A b (G i) := numericalScalar_atlasFirstFamily A b
    (fun z : P => z.1.1) (continuous_fst.comp continuous_fst) atoms hat (channel i)
  let sh (z : P) := z.1.2
  have hc (j) : Continuous (fun z : P => sh z j) := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have hFam := rewritten_family pos A b (fun z : P => z.2) continuous_snd sh hc G hG ρ supply θ bank hρ hsup hθ hb
  let fields (z : P) := F z.2 z.1.1 z.1.2 supply bank
  obtain ⟨V₀,hV₀,hbase,hrows⟩ := compact_row_window pos A b name D hD fields (fun i => hFam (name i)) w₀ hseed
  obtain ⟨K,hK,hsrc,hcover⟩ := compactSparseAtlasCores A
  have each (j : A.centers) := numericalSparseCoreNeighborhood C Δ A f₀ hf b names (e.trans channel) (j : M)
    (K j) (hK j) (hsrc j) (coords t) w₀.1.1 (fun x hx => hsparse j _
      ((extChartAt I (j : M)).map_source (hsrc j hx)))
  choose O hO hmem works using each
  let region : Set P := (V ∩ V₀) ∩ (fun z : P => z.1.1) ⁻¹' (⋂ j, O j)
  have hopen : IsOpen region := (hV.inter hV₀).inter ((isOpen_iInter_of_finite hO).preimage
    (continuous_fst.comp continuous_fst))
  obtain ⟨z,m,hpair,hz,hpass⟩ := ht region hopen ⟨w₀,⟨hv,hbase⟩,mem_iInter.mpr hmem⟩
  let w' := z.normalized axis
  let s : OldLine n → ℝ := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂
  let d (a : Fin 2) := (z.masterScale a : ℝ)
  let scl (i : Fin q) := heldScalarScale s d (name i)
  have hnz (i : Fin q) : scl i ≠ 0 := by
    rcases h : name i with (a | (j | k)) | ⟨a,k⟩
    · simp [scl,h,heldScalarScale]
    · simpa [scl,h,heldScalarScale,s] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
    · simp [scl,h,heldScalarScale]
    · simpa only [scl,h,heldScalarScale,d] using (Nat.cast_ne_zero.mpr (z.masterPositive a).1.ne' : (z.masterScale a : ℝ)≠0)
  have restore : z.actualShift = fun j => s j.val.1*z.normalizedShift j := funext z.restored
  have vf : characterPhysicalFields (z.integerRead axis) atoms = fun i x =>
      vertexScalarScale s d i * characterPhysicalFields w' atoms i x := funext (characterPhysicalFields_integer z axis atoms)
  have heq : F m (z.integerRead axis) z.actualShift (fun j x => s j.val.1 * supply j x) (fun a j x => d a * bank a j x) =
      fun i x => scl i * F m w' z.normalizedShift supply bank i x := by
    dsimp only [F]
    rw [vf,restore]
    funext i
    exact rewrittenScalar_scaled (layout m) z.normalizedShift (characterPhysicalFields w' atoms) ρ supply θ bank s d (name i)
  refine ⟨z,m,hpair,hz.1.1,hpass,?_,?_⟩
  · rw [heq]
    exact rewrittenRowsGood_scale _ (fun i => (hFam (name i)).1 ((w',z.normalizedShift),m))
      scl hnz name D (hrows _ hz.1.2)
  · intro x
    obtain ⟨k,hk⟩ := hcover x
    refine ⟨k,hsrc k hk,?_⟩
    intro g a ha H₀ hr
    exact (z.integerNullity_le_normalized axis (e.trans channel) g.val H₀ _).trans
      (works k w' (mem_iInter.mp hz.2 k) x hk g a ha H₀ hr)

/-- The same election with the arithmetic data in their original types. -/
theorem ae_rewritten_graph_and_prefix (C Δ Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos W) (e : Fin v ≃ PhysicalVertices n W)
    (names : RawNames n W L L U ↪ N) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ w₀ : AllCoordinates n pos U L,
      ∀ (ρ : OldLine n → M → ℝ) (supply : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → M → ℝ)
        (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ),
      (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) → (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply i)) →
      (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) → (∀ i j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank i j)) →
      ∀ (D : Fin 2 → Set M), (∀ a, IsClosed (D a)) → ∀ V : Set (AllCoordinates n pos U L), IsOpen V → w₀ ∈ V →
      let atoms := fun i => affineGlobalField A f₀ (coords t) (names i)
      let read (k : A.centers) (x : E) := affineRestrictedElementaryReadings A f₀ b names
        (Equiv.refl (Fin n)).toEmbedding (k : M) (coords t,x)
      let F (m : MasterChoices n) w sh es bs := fun i =>
        FlagStarRows.scalar (layout m) sh (characterPhysicalFields w atoms) ρ es θ bs (name i)
      (∀ (k : A.centers) x, x ∈ (extChartAt I (k : M)).target → ∀ g : SparseStarMenu n v C Δ,
        realTwoComplexSixteen g.val (realSparseMaterialColumns (e.trans channel) w₀.1.1 (read k x))) →
      rewrittenRowsGood (I := I) (F w₀.2 w₀.1.1 w₀.1.2 supply bank) name D →
      ∃ (z : SparseIntegerCharacters n pos (Bank n) L Mark T Nmin) (m : MasterChoices n),
        ((z.normalized axis,z.normalizedShift),m) ∈ V ∧
        Pass Cdrop pos name e names reserve A coords f₀ b t (layout m) z.actualShift (z.integerRead axis) ∧
        rewrittenRowsGood (I := I) (F m (z.integerRead axis) z.actualShift
          (fun j x => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * supply j x)
          (fun a j x => (z.masterScale a : ℝ) * bank a j x)) name D ∧
        ∀ x : M, ∃ k : A.centers, x ∈ (extChartAt I (k : M)).source ∧
          ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank=a →
            sampledGraphNullity g.val (H₀ * actualSparseColumns (e.trans channel) (z.integerRead axis)
              (read k (extChartAt I (k : M) x))) ≤ 16*(Δ+1) := by
  filter_upwards [ae_rewritten_graph_and_prefix_in_menu C Δ Cdrop hn hreserve pos axis T Nmin name e names reserve A coords f₀ hf b] with t ht
  intro w₀ ρ supply θ bank hρ hsup hθ hb D hD V hV hv atoms read F hsparse hseed
  obtain ⟨z,m,_,h⟩ := ht w₀ ρ supply θ bank hρ hsup hθ hb D hD V hV hv hsparse hseed
  exact ⟨z,m,h⟩

end Election

end CriticalEmbedding.Coefficients.DenseRewrittenFunding
