import CriticalEmbedding.Coefficients.CommonSparseSupports
import CriticalEmbedding.Incidence.MaterialTableElection

/-!
# The long ordinary branch on the very same physical frame

At fixed numerical registers, shifts and paid layout, each funded
baseline first is a linear map of the original scalar jets. Erasing the
firsts of all genuinely unrelated names preserves every nonordinary
reading. Conversely, an ordinary reading is its own original jet.
These identities install the actual baseline in the projective incidence
theorem. Its mark is the material point and the projective relation.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Function Set MeasureTheory Manifold Continuation CriticalEmbedding.Incidence
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.FundedBaseline
  Incidence.OldClassification Incidence.OldRows Incidence.SharpBaseline Incidence.BaselineBlocks
  Incidence.MasterGroup Incidence.LargeSupport
open scoped Classical BigOperators Topology ContDiff AtlasParameterInstances

variable {n f q p h d v qjet : ℕ} {I₀ L R U E H M N : Type*} [Fintype I₀] [Fintype L]
  [Fintype R] [Fintype U] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance physicalBaselinePoints (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance physicalBaselineFlags (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- The distinct genuine raw coordinates used by unrelated scalar fields. -/
def ordinaryRawInput : I₀ ↪ RawNames n I₀ L R U :=
  ⟨fun i => .inr (.inr (.inr (.inr (.inl i)))),by
    intro i j h
    exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))⟩

/-- The positions called ordinary in the funded order are in bijection
with independent elementary isolates. -/
def ordinaryPhysicalSlots {hn : 0 < n} (name : Fin q ≃ FullPositions n hn I₀) :
    I₀ ≃ ordinarySlots name where
  toFun i := ⟨ordinarySlot name i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  invFun j := Classical.choose (Finset.mem_map.mp j.property)
  left_inv i := (ordinarySlot name).injective (Classical.choose_spec (Finset.mem_map.mp
    (show ordinarySlot name i ∈ ordinarySlots name from Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))).2
  right_inv j := Subtype.ext (Classical.choose_spec (Finset.mem_map.mp j.property)).2

def ordinaryPhysicalNames {hn : 0 < n} (name : Fin q ≃ FullPositions n hn I₀)
    (names : RawNames n I₀ L R U ↪ N) : ordinarySlots name ↪ N :=
  (ordinaryPhysicalSlots name).symm.toEmbedding.trans (ordinaryRawInput.trans names)

theorem ordinaryPhysicalNames_range {hn : 0 < n} (name : Fin q ≃ FullPositions n hn I₀)
    (names : RawNames n I₀ L R U ↪ N) (s : RawNames n I₀ L R U) :
    names s ∈ Set.range (ordinaryPhysicalNames name names) ↔ s ∈ Set.range ordinaryRawInput := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(ordinaryPhysicalSlots name).symm i,names.injective hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨ordinaryPhysicalSlots name i,by simp [ordinaryPhysicalNames]⟩

/-- Reinsert all original scalar values, keeping precisely the firsts
which the ancillary readout contains. -/
def eraseOrdinaryFirsts {J : Type*} (ord : J ↪ N) :
    Companion ord E →L[ℝ] ScalarJets N E :=
  ContinuousLinearMap.pi fun i =>
    (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (if hi : i ∈ Set.range ord then 0 else
        (ContinuousLinearMap.proj (⟨i,hi⟩ : {j : N // j ∉ Set.range ord})).comp
          (ContinuousLinearMap.snd ℝ _ _))

theorem eraseOrdinaryFirsts_companion_outside {J : Type*} (ord : J ↪ N)
    (z : ScalarJets N E) (i : N) (hi : i ∉ Set.range ord) :
    (eraseOrdinaryFirsts ord (companionRead ord z) i).2 = (z i).2 := by
  change ((if h : i∈Set.range ord then (0 : Companion ord E →L[ℝ] (E →L[ℝ] ℝ)) else
    (ContinuousLinearMap.proj (⟨i,h⟩ : {j : N // j∉Set.range ord})).comp
      (ContinuousLinearMap.snd ℝ _ _)) (companionRead ord z))=(z i).2
  rw [dif_neg hi]
  rfl

/-- The funded first at each held position as a continuous linear map
on the actual unrestricted scalar jets, before selecting a support. -/
def fundedFirstReadout {hn : 0 < n} (b : Module.Basis (Fin n) ℝ E) (names : RawNames n I₀ L R U ↪ N)
    (w : Cells n L R U → ℝ) (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn I₀) :
    ScalarJets N E →L[ℝ] (Fin q → Fin n → ℝ) :=
  let read := (registeredSampleMap n oL oR (fun j t => w (.inl (j,t)))
    (fun j t => w (.inr (.inl (j,t)))) (fun j t => w (.inr (.inr (j,t))))).comp (ordinaryRead b names)
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
    ∑ s : PhysicalVertices n I₀, tableFirst layout enabled (old c) (fallback c) (name i) s •
      ((ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj (channel s)).comp read))

theorem fundedFirstReadout_apply {hn : 0 < n} (b : Module.Basis (Fin n) ℝ E) (names : RawNames n I₀ L R U ↪ N)
    (w : Cells n L R U → ℝ) (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn I₀) (z : ScalarJets N E) (i : Fin q) :
    fundedFirstReadout b names w oL oR layout enabled c name z i =
      (frame w oL oR (ordinaryRead b names z)).mulVec
        (tableFirst layout enabled (old c) (fallback c) (name i)) := by
  funext k
  let read := (registeredSampleMap n oL oR (fun j t => w (.inl (j,t)))
    (fun j t => w (.inr (.inl (j,t)))) (fun j t => w (.inr (.inr (j,t))))).comp (ordinaryRead b names)
  let a := tableFirst layout enabled (old c) (fallback c) (name i)
  change (∑ s : PhysicalVertices n I₀,a s • ((ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.proj (channel s)).comp read))) z =
      ∑ s : PhysicalVertices n I₀,frame w oL oR (ordinaryRead b names z) k s * a s
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  change a s * read z (channel s) k=_
  have hv := congrFun (congrFun (registeredSampleMap_apply oL oR (fun j t => w (.inl (j,t)))
    (fun j t => w (.inr (.inl (j,t)))) (fun j t => w (.inr (.inr (j,t)))) (ordinaryRead b names z)) (channel s)) k
  calc
    _ = a s * frame w oL oR (ordinaryRead b names z) k s := congrArg (fun t : ℝ => a s*t) hv
    _ = _ := mul_comm _ _

/-- Every isolated ordinary row has exactly one formal coefficient. -/
theorem ordinaryPhysicalFirst {hn : 0 < n}
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (i : I₀) (s : PhysicalVertices n I₀) :
    tableFirst layout enabled (old c) (fallback c) (ordinaryName i) s =
      if s = ordinaryVertex i then 1 else 0 := by
  rcases s with s | s
  · let v : OldVertices (OldLine n) (RetainedPlanePoint n) I₀ (Quints n) (Triples n) :=
      .inr (.inr (.inl i))
    change elementaryCoordinate v s = if (Sum.inl s : PhysicalVertices n I₀) = Sum.inl v then 1 else 0
    unfold elementaryCoordinate
    by_cases h : v=s
    · rw [if_pos h,if_pos (congrArg Sum.inl h.symm)]
    · rw [if_neg h,if_neg (fun e => h (Sum.inl.inj e).symm)]
  · change 0=if (Sum.inr s : PhysicalVertices n I₀)=ordinaryVertex i then 1 else 0
    rw [if_neg (by intro e; cases e)]

theorem fundedFirstReadout_ordinary {hn : 0 < n} (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I₀ L R U ↪ N) (w : Cells n L R U → ℝ)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn I₀) (z : ScalarJets N E) (i : I₀) :
    fundedFirstReadout b names w oL oR layout enabled c name z (ordinarySlot name i) =
      ordinaryRead b names z (ordinaryRawInput i) := by
  rw [fundedFirstReadout_apply]
  have idx : name (ordinarySlot name i)=ordinaryName i := name.apply_symm_apply _
  rw [idx]
  have single : tableFirst layout enabled (old c) (fallback c) (ordinaryName i) =
      (Pi.single (ordinaryVertex i) 1 : PhysicalVertices n I₀ → ℝ) := by
    funext s
    rw [ordinaryPhysicalFirst]
    by_cases h : s=ordinaryVertex i
    · subst s
      rw [if_pos rfl,Pi.single_eq_same]
    · rw [if_neg h,Pi.single_eq_of_ne h]
  rw [single,Matrix.mulVec_single_one]
  rfl

/-- Removing independent isolates changes none of the old-line or bank
registers, none of the old points and none of the fallback firsts. -/
theorem registeredFrame_agrees_outside_ordinary (w : Cells n L R U → ℝ)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (α β : RawNames n I₀ L R U → Fin n → ℝ)
    (ha : ∀ j ∉ Set.range ordinaryRawInput, α j = β j)
    (s : PhysicalVertices n I₀) (hs : s ∉ Set.range ordinaryVertex) :
    (frame w oL oR α).col s = (frame w oL oR β).col s := by
  have hl (j : L) : α (.inl j) = β (.inl j) := ha _ (by rintro ⟨i,hi⟩; cases hi)
  have hr (j : R) : α (.inr (.inl j)) = β (.inr (.inl j)) := ha _ (by rintro ⟨i,hi⟩; cases hi)
  have hu (j : U) : α (.inr (.inr (.inl j))) = β (.inr (.inr (.inl j))) :=
    ha _ (by rintro ⟨i,hi⟩; cases hi)
  rcases s with (l | (a | (i | t))) | ⟨g,j⟩
  · funext k
    simp [frame,channel,registerSynthesis,Matrix.col,Matrix.mul_apply,hl,hr,hu] <;> rfl
  · exact ha _ (by rintro ⟨i,hi⟩; cases hi)
  · exact (hs ⟨i,rfl⟩).elim
  · exact ha _ (by rintro ⟨i,hi⟩; cases hi)
  · funext k
    fin_cases g <;> simp [frame,channel,registerSynthesis,Matrix.col,Matrix.mul_apply,hl,hr] <;> rfl

theorem fundedFirstReadout_erase {hn : 0 < n} (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I₀ L R U ↪ N) (w : Cells n L R U → ℝ)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn I₀) (z : ScalarJets N E) (i : Fin q) (hi : i ∉ ordinarySlots name) :
    let ord := ordinaryPhysicalNames name names
    fundedFirstReadout b names w oL oR layout enabled c name (eraseOrdinaryFirsts ord (companionRead ord z)) i =
      fundedFirstReadout b names w oL oR layout enabled c name z i := by
  intro ord
  let z' := eraseOrdinaryFirsts ord (companionRead ord z)
  have hfirst (j : RawNames n I₀ L R U) (hj : j ∉ Set.range ordinaryRawInput) :
      ordinaryRead b names z' j = ordinaryRead b names z j := by
    funext k
    exact congrArg (fun x : E →L[ℝ] ℝ => x (b k))
      (eraseOrdinaryFirsts_companion_outside ord z (names j) (fun h => hj ((ordinaryPhysicalNames_range name names j).mp h)))
  rw [fundedFirstReadout_apply,fundedFirstReadout_apply]
  funext k
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ Set.range (ordinaryVertex : I₀ → PhysicalVertices n I₀)
  · obtain ⟨j,rfl⟩ := hs
    have hne : name i ≠ ordinaryName j := by
      intro h
      apply hi
      have hix : i = ordinarySlot name j := name.injective (h.trans (name.apply_symm_apply _).symm)
      rw [hix]
      exact (ordinaryPhysicalSlots name j).property
    simp [ordinary_entry,hne]
  · have he := congrFun (registeredFrame_agrees_outside_ordinary w oL oR _ _ hfirst s hs) k
    exact congrArg (· * tableFirst layout enabled (old c) (fallback c) (name i) s) he

/-- Erasing all unrelated firsts from each nonordinary row installs the
physical table as a support family on the original scalar inventory. -/
def fundedBaselineFamily {hn : 0 < n} (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I₀ L R U ↪ N) (w : Cells n L R U → ℝ)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn I₀) (W : Set E) (hW : IsOpen W) :
    NamedMaterialFamily n q 0 0 E N E where
  unrelated := ordinarySlots name
  names := ordinaryPhysicalNames name names
  basis := b
  host := W
  hostOpen := hW
  foot := id
  footSmooth := contDiff_id.contDiffOn
  D := fun _ _ => 1
  DSmooth := contDiff_const.contDiffOn
  C := 0
  other := fun z i => fundedFirstReadout b names w oL oR layout enabled c name
    (eraseOrdinaryFirsts (ordinaryPhysicalNames name names) z.2) i.val
  H := 0
  otherSmooth := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((ContinuousLinearMap.proj i.val).comp (fundedFirstReadout b names w oL oR layout enabled c name)).contDiff.comp_contDiffOn
      ((eraseOrdinaryFirsts (ordinaryPhysicalNames name names)).contDiff.comp_contDiffOn contDiff_snd.contDiffOn)
  HSmooth := contDiff_const.contDiffOn

theorem fundedBaselineFamily_firsts {hn : 0 < n} (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I₀ L R U ↪ N) (w : Cells n L R U → ℝ)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin (f+1) ≃ FullPositions n hn I₀) (W : Set E) (hW : IsOpen W)
    (x : E) (z : ScalarJets N E) :
    (fundedBaselineFamily b names w oL oR layout enabled c name W hW).firsts x z =
      fundedFirstReadout b names w oL oR layout enabled c name z := by
  funext i
  unfold NamedMaterialFamily.firsts
  split
  next hi =>
    change i∈ordinarySlots name at hi
    let j := (ordinaryPhysicalSlots name).symm ⟨i,hi⟩
    have hslot : ordinarySlot name j = i := congrArg Subtype.val ((ordinaryPhysicalSlots name).apply_symm_apply ⟨i,hi⟩)
    calc
      _ = ordinaryRead b names z (ordinaryRawInput j) := rfl
      _ = fundedFirstReadout b names w oL oR layout enabled c name z (ordinarySlot name j) :=
        (fundedFirstReadout_ordinary b names w oL oR layout enabled c name z j).symm
      _ = _ := congrArg (fundedFirstReadout b names w oL oR layout enabled c name z) hslot
  next hi =>
    exact fundedFirstReadout_erase b names w oL oR layout enabled c name z i hi

section Affine

variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The long-support assertion on the actual fixed funded baseline,
simultaneously in every real relation, at every point of one chart. -/
theorem ae_fundedBaseline_long {hn : 0 < n} (hn₂ : 2 ≤ n) (hq : f+1 = (n-1).choose 2)
    (b : Module.Basis (Fin n) ℝ E) (names : RawNames n I₀ L R U ↪ N) (w : Cells n L R U → ℝ)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin (f+1) ≃ FullPositions n hn I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x ∈ (extChartAt I center).target,
      let P := frame w oL oR (rawAt atlas coords f₀ b names center (t,x))
      let B := fundedSquares layout enabled c name
      ∀ u, 3*n < unrelatedCount (ordinarySlots name) u → combination (actualRows P B) u ≠ 0 := by
  let W := (extChartAt I center).target
  let hW : IsOpen W := isOpen_extChartAt_target (I := I) center
  let F := fundedBaselineFamily b names w oL oR layout enabled c name W hW
  have hdim : Module.finrank ℝ E + f + 2*0 < (n+1).choose 2 := by
    have hd := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
    have hf' := LargeSupport.physical_mark_dim_lt (p := 0) (m := 0) hn hq (by omega)
    rw [mark_finrank] at hf'
    omega
  have long := F.ae_no_large_material_null atlas coords f₀ hf center (fun _ hx => hx) hn hdim
  filter_upwards [long] with t ht
  intro x hx P B u hu hz
  let z := markedAffineAtlasJets atlas coords f₀ center id (t,x)
  have hlong := ht x hx u (by simpa [F,fundedBaselineFamily] using hu) 0
  apply hlong
  change materialM1 (F.firsts x z) _ _ _ u _ = 0
  rw [fundedBaselineFamily_firsts]
  have hmaterial (i : Fin (f+1)) :
      Funded.covectorSquare (fundedFirstReadout b names w oL oR layout enabled c name z i) =
        actualRows P B i := by
    rw [fundedFirstReadout_apply]
    exact (FundedMaterial.evaluate_square P _).symm
  have empty (A : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (u : Fin 0 → ℝ) : combination A u = 0 := by
    simp only [combination,Finset.univ_eq_empty,Finset.sum_empty]
  unfold materialM1
  calc
    _ = combination (actualRows P B) u + 0 := by
      apply congrArg₂ (· + ·)
      · change combination (fun i => Funded.covectorSquare (fundedFirstReadout b names w oL oR layout enabled c name z i))
          (fun i => 1 * u i)=combination (actualRows P B) u
        simp only [one_mul,hmaterial]
      · exact Finset.sum_eq_zero (fun a _ => empty _ _)
    _ = 0 := by rw [add_zero,hz]

/-- The two transversality tests and the conditional bank test on a
single material matrix. The enabled tests read the two actual basic
families, so they also apply when activation is chosen pointwise. -/
def baselineRankTests {hn : 0 < n} (w : Cells n L R U → ℝ)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (name : Fin q ≃ FullPositions n hn I₀) (α : RawNames n I₀ L R U → Fin n → ℝ) : Prop :=
  let P := frame w oL oR α
  let B := fundedSquares layout enabled c name
  let null := fun u => combination (actualRows P B) u = 0
  let supp := fun u => columnSet (combination B u)
  (∀ u, null u → (combination B u).rank ≤ 2) ∧
  (∀ u v, null u → null v → Module.finrank ℝ (Funded.supportedFirstKernel P (supp u ∪ supp v)) ≤ 1) ∧
  ((enabled 0 → (Matrix.of fun j (l : L) => α (.inl l) j).rank = Fintype.card L) →
    (enabled 1 → (Matrix.of fun j (r : R) => α (.inr (.inl r)) j).rank = Fintype.card R) →
    ∀ u, null u → ∀ a, enabled a → LinearIndependent ℝ
      (fun j : {i : PhysicalVertices n I₀ // i∈supp u ∧ tag i=some a} => P.col j.val))

private theorem physical_combination_zero {Z : Type*} [Fintype Z] (P : Matrix (Fin n) Z ℝ)
    (B : Fin q → Matrix Z Z ℝ) (t : Fin q → ℝ) (null : combination (actualRows P B) t=0) :
    evaluate P (combination B t)=0 := by
  simpa only [actualRows,evaluate,combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using null

/-- The geometric short/long split leaves at most two formal ranks.
The pair and enabled-bank tests use this bound at the same parameter
and the same material mark. No conclusion about vanishing of unmodified
old flag potentials is needed. -/
theorem fundedBaselineTests_of_physical_branches {hn : 0 < n} {k : ℕ}
    (w : Cells n L R U → ℝ) (hw : RegisteredShort.SmallRegisterRanks (J := Free n I₀) k w)
    (oL : Matrix (OldLine n) L ℝ) (oR : Matrix (OldLine n) R ℝ)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a i, l a i ≠ 0) (hr : ∀ a i, r a i ≠ 0)
    (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ)
    (hc : ∀ j, c j ≠ 0) (name : Fin q ≃ FullPositions n hn I₀)
    (α : RawNames n I₀ L R U → Fin n → ℝ) (hsize : 2*(extendedDegree (oldDegree n)+1) ≤ k) :
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    let P := frame w oL oR α
    let B := fundedSquares layout enabled c name
    (∀ u, 3*n < unrelatedCount (ordinarySlots name) u → combination (actualRows P B) u ≠ 0) →
    (∀ s : PhysicalRegister.Mark n q hn I₀,
      unrelatedCount (ordinarySlots s.name) (fun i => s.pulse i*s.relation i) ≤ 3*n →
      evaluate P (s.table layout) = 0 → (s.table layout).rank ≤ 2) →
    (∀ s t : PhysicalRegister.Mark n q hn I₀,
      let D := s.table layout
      let F := t.table layout
      D.rank ≤ 10000 → F.rank ≤ 10000 → evaluate P D = 0 → evaluate P F = 0 →
      D.rank ≤ 2 ∧ F.rank ≤ 2 ∧ Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D ∪ columnSet F)) ≤ 1) →
    baselineRankTests w oL oR layout enabled c name α := by
  intro layout P B hlong hshort hpair
  let S (u : Fin q → ℝ) := baselineMark enabled c hc name u
  have table (u : Fin q → ℝ) : (S u).table layout = combination B u := baselineMark_table _ _ _ _ _ _
  have congruence (u) (hu : combination (actualRows P B) u = 0) : evaluate P (combination B u) = 0 := by
    exact physical_combination_zero P B u hu
  have bound (u) (hu : combination (actualRows P B) u = 0) : (combination B u).rank ≤ 2 := by
    have hs : unrelatedCount (ordinarySlots name) u ≤ 3*n := by
      by_contra! hn'
      exact hlong u hn' hu
    have h := hshort (S u) (by simpa [S,baselineMark] using hs)
    rw [table] at h
    exact h (congruence u hu)
  refine ⟨bound,?_,?_⟩
  · intro u v hu hv
    have h := hpair (S u) (S v)
    dsimp only at h
    rw [table,table] at h
    exact (h ((bound u hu).trans (by decide)) ((bound v hv).trans (by decide)) (congruence u hu) (congruence v hv)).2.2
  · intro hL hR u hu
    let D := combination B u
    let inc := fun (j : OldLine n) (p : RetainedPlanePoint n) => p ∈ oldRetainedLines n hn j
    let stars : PhysicalVertices n I₀ → Finset (PhysicalVertices n I₀) := fullStar (oldStar inc) layout
    have hstar (i : PhysicalVertices n I₀) : (stars i).card ≤ extendedDegree (oldDegree n)+1 :=
      (named_fullStar_card (Δ := oldDegree n) (fun j => (oldLineDegree hn j).le) (oldPointDegree_le hn) l r hl hr i).trans (Nat.le_succ _)
    have hsym : D.IsSymm := by
      let s := S u
      have h := actual_table_symm layout s.enabled (old s.shift) (fallback s.shift) s.name s.receiver s.pulse s.amplitude
        s.strength s.character s.code s.angle₁ s.angle₂ s.relation
      change ((S u).table layout).IsSymm at h
      rwa [table] at h
    have hcols := RegisteredShort.columns_card D hsym stars (baseline_supported layout enabled c hc name u) hstar
    have hf := hcols.trans (Nat.mul_le_mul_right _ (bound u hu))
    exact enabled_columns w hw oL oR α D (hf.trans hsize) enabled hL hR

abbrev physicalBaselineTail := max (max 9 (max (sparseCommonTail 6000000000)
  (absoluteBoundedSparseGramFee 6000000000).choose)) exists_bounded_frame_tail.choose

/-- Choose numerical registers once. For each fixed physical old and
paid layout, one conull section of the original affine family supplies
the global rank-two, union-kernel and enabled-bank tests together.
All finite atlas centers are included in this single material section. -/
theorem electPhysicalBaselineRankTests (hn : physicalBaselineTail ≤ n) (hq : f+1 = (n-1).choose 2)
    (e : Fin v ≃ PhysicalVertices n I₀)
    (joint : FullJointCells (OldLine n) U (Bank n) L (Bank n) R (Free n I₀) n ≃ Fin qjet)
    (idx : RawNames n I₀ L R U × Fin n ≃ Fin d)
    (o : Fin (selectedRegisterWidth n) ↪ U) (la : Fin (selectedRegisterWidth n) ↪ L)
    (ra : Fin (selectedRegisterWidth n) ↪ R)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace (OldLine n) U (Bank n) L (Bank n) R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RawNames n I₀ L R U ↪ N) (V : Set (JointNumberSpace (OldLine n) U (Bank n) L (Bank n) R))
    (hV : IsOpen V) (hne : V.Nonempty) :
    let pos : 0 < n := by dsimp [physicalBaselineTail] at hn; omega
    ∃ w ∈ V, smallNumericalRegisters (J := Free n I₀) (10000*(extendedDegree (oldDegree n)+1)) w ∧
    ∀ (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a i, l a i ≠ 0) (hr : ∀ a i, r a i ≠ 0)
      (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ) (_ : ∀ j, c j ≠ 0)
      (name : Fin (f+1) ≃ FullPositions n pos I₀) (enabled : Fin 2 → Prop),
      let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (center : atlas.centers) x, x ∈ (extChartAt I (center : M)).target →
        baselineRankTests (fun j => w (.inr (.inr j))) (fun j k => w (.inl (j,k))) (fun j k => w (.inr (.inl (j,k))))
          layout enabled c name (rawAt atlas coords f₀ b names center.val (t,x)) := by
  intro pos
  have hh := (Nat.le_max_left _ _).trans hn
  have ⟨hn₉,hfee,hsize⟩ := exists_bounded_frame_tail.choose_spec n ((Nat.le_max_right _ _).trans hn)
  obtain ⟨w,hw,hmin,hshort⟩ := electPhysicalShortFormalRank (q := f+1) hh e joint idx o la ra atlas coords num f₀ hf b names V hV hne
  let reg : Cells n L R U → ℝ := fun j => w (.inr (.inr j))
  let left : Matrix (OldLine n) L ℝ := fun j k => w (.inl (j,k))
  let right : Matrix (OldLine n) R ℝ := fun j k => w (.inr (.inl (j,k)))
  let K := 10000*(extendedDegree (oldDegree n)+1)
  have hreg : RegisteredShort.SmallRegisterRanks (J := Free n I₀) K reg := hmin
  refine ⟨w,hw,hmin,?_⟩
  intro l r hl hr c hc name enabled layout
  have long := fun center : atlas.centers => ae_fundedBaseline_long (by omega : 2 ≤ n) hq b names reg left right layout
    enabled c name atlas coords f₀ hf (center : M)
  have pair := fun center : atlas.centers => ae_funded_bounded_null_pair (q := f+1) hn₉ reg hreg left right e hfee
    (Nat.sub_le n 2) (le_refl K) hsize l r hl hr atlas coords f₀ hf b names (Equiv.refl (Fin n)).toEmbedding (center : M)
  filter_upwards [hshort,ae_all_iff.mpr long,ae_all_iff.mpr pair] with t hs hlon hp
  intro center x hx
  exact fundedBaselineTests_of_physical_branches reg hreg left right l r hl hr enabled c hc name
    (rawAt atlas coords f₀ b names center.val (t,x)) (by dsimp [K]; omega)
    (hlon center x hx) (hs center x hx l r hl hr) (hp center x hx)

end Affine

end CriticalEmbedding.Coefficients
