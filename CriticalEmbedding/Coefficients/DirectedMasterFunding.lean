import CriticalEmbedding.Coefficients.DenseRewrittenFunding
import CriticalEmbedding.Coefficients.Continuation.ShiftHyperplaneElection

/-!
# Directed pair denominators at the elected material and master

The three actual rows of a master triple are the donor, the shifted
left primary, and the shifted right primary. All harmonic pair payments
use the very same two shift arrays, in the very same compact coefficient
window as the old restored shifts, the true integer columns, and the
unchanged ordinary prefix.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.DirectedMasterFunding

open Function Set Matrix MeasureTheory Manifold Continuation DenseFundedCharacters DenseRewrittenFunding
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedBaseline
  CriticalEmbedding.Incidence.FundedGraph CriticalEmbedding.Incidence.FundedInventory
  CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.OldRows
  CriticalEmbedding.Incidence.PhysicalRegister
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q v p : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

abbrev ShiftIndex (n : ℕ) := Fin 2 × Triples n × OldHarmonic × OldHarmonic

def leftRead (a : Fin 2) (j : Triples n) : ShiftPair n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j : (Triples n → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj (R := ℝ) a :
      (Fin 2 → Triples n → ℝ) →L[ℝ] (Triples n → ℝ)).comp (ContinuousLinearMap.fst ℝ _ _))

def rightRead (a : Fin 2) (j : Triples n) : ShiftPair n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j : (Triples n → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj (R := ℝ) a :
      (Fin 2 → Triples n → ℝ) →L[ℝ] (Triples n → ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))

def denominator (i : ShiftIndex n) : ShiftPair n →L[ℝ] ℝ :=
  ((i.2.2.1.val : ℝ) • leftRead i.1 i.2.1) + ((i.2.2.2.val : ℝ) • rightRead i.1 i.2.1)

theorem denominator_nonzero (i : ShiftIndex n) : denominator i ≠ 0 := by
  intro h
  let u : ShiftPair n := (fun _ _ => 1,fun _ _ => 0)
  have he := DFunLike.congr_fun h u
  change (i.2.2.1.val : ℝ)*1 + (i.2.2.2.val : ℝ)*0 = 0 at he
  exact oldHarmonic_ne_zero i.2.2.1 (by simpa using he)

def Good (m : MasterChoices n) : Prop :=
  ∀ (a : Fin 2) (j : Triples n) (b c : OldHarmonic), (b.val : ℝ)*m.val.1 a j + (c.val : ℝ)*m.val.2 a j ≠ 0

theorem nonzero_open : IsOpen {x : ShiftPair n | ∀ a j, x.1 a j ≠ 0 ∧ x.2 a j ≠ 0} := by
  let V (a : Fin 2) (j : Triples n) := {x : ShiftPair n | x.1 a j ≠ 0 ∧ x.2 a j ≠ 0}
  have hV (a j) : IsOpen (V a j) :=
    (isOpen_ne_fun (leftRead a j).continuous continuous_const).inter
      (isOpen_ne_fun (rightRead a j).continuous continuous_const)
  have h : {x : ShiftPair n | ∀ a j, x.1 a j ≠ 0 ∧ x.2 a j ≠ 0} = ⋂ a, ⋂ j, V a j := by
    ext x
    simp [V]
  rw [h]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite (hV a)

theorem good_open : IsOpen {m : MasterChoices n | Good m} := by
  let U (i : ShiftIndex n) := {m : MasterChoices n | denominator i m.val ≠ 0}
  have hU (i : ShiftIndex n) : IsOpen (U i) :=
    isOpen_ne_fun ((denominator i).continuous.comp continuous_subtype_val) continuous_const
  have he : {m : MasterChoices n | Good m} = ⋂ i, U i := by
    ext m
    constructor
    · intro h
      exact mem_iInter.mpr fun i => h i.1 i.2.1 i.2.2.1 i.2.2.2
    · intro h a j b c
      exact mem_iInter.mp h (a,j,b,c)
  rw [he]
  exact isOpen_iInter_of_finite hU

/-- Every open range of the true shifts of both masters contains
simultaneously funded coefficients for every triple and harmonic pair. -/
theorem good_exists (V : Set (MasterChoices n)) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ m ∈ V, Good m := by
  let W := (Subtype.val : MasterChoices n → ShiftPair n) '' V
  have hW : IsOpen W := nonzero_open.isOpenMap_subtype_val V hV
  obtain ⟨x,hx,h⟩ := existsAvoidingFiniteLinearZeros (denominator (n := n)) denominator_nonzero W hW
    (hne.image Subtype.val)
  obtain ⟨m,hm,rfl⟩ := hx
  exact ⟨m,hm,fun a j b c => h (a,j,b,c)⟩

/-- The first of the three actual rows in the private triple coordinates. -/
def donor (j : Triples n) : Bank n → ℝ
  | .inl (.inr i) => if j=i then 1 else 0
  | _ => 0

def publicFirst (u : Fin (count n) × Fin 3) : Bank n → ℝ
  | .inr (g,x) => inGroup u g x
  | _ => 0

theorem triple_zero (m : MasterChoices n) (a : Fin 2) (j : Triples n) :
    paidFirst (layout m a) (.inr (j,0)) = donor j := by
  funext x
  rcases x with (⟨o,b⟩ | i) | ⟨g,b⟩
  · rfl
  · by_cases h : j=i <;> simp [paidFirst,tripleSlot,donor,h] <;> rfl
  · rfl

theorem triple_left (m : MasterChoices n) (a : Fin 2) (j : Triples n) :
    paidFirst (layout m a) (.inr (j,1)) =
      fun i => publicFirst ((layout m a).left j) i - m.val.1 a j * donor j i := by
  funext i
  rcases i with (⟨l,k⟩ | i) | ⟨g,k⟩
  · change 0 = 0 - _*0
    ring
  · by_cases h : j=i
    · subst i
      simp [paidFirst,tripleSlot,donor,publicFirst,layout,namedLayout] <;> rfl
    · simp [paidFirst,tripleSlot,donor,publicFirst,h]
  · change inGroup ((layout m a).left j) g k = publicFirst ((layout m a).left j) (.inr (g,k)) - _*0
    rw [mul_zero,sub_zero] <;> rfl

theorem triple_right (m : MasterChoices n) (a : Fin 2) (j : Triples n) :
    paidFirst (layout m a) (.inr (j,2)) =
      fun i => publicFirst ((layout m a).right j) i - m.val.2 a j * donor j i := by
  funext i
  rcases i with (⟨l,k⟩ | i) | ⟨g,k⟩
  · change 0 = 0 - _*0
    ring
  · by_cases h : j=i
    · subst i
      simp [paidFirst,tripleSlot,donor,publicFirst,layout,namedLayout] <;> rfl
    · simp [paidFirst,tripleSlot,donor,publicFirst,h]
  · change inGroup ((layout m a).right j) g k = publicFirst ((layout m a).right j) (.inr (g,k)) - _*0
    rw [mul_zero,sub_zero] <;> rfl

theorem material_shift {I J : Type*} [Fintype J] (P : Matrix I J ℝ) (u e : J → ℝ) (c : ℝ) :
    P.mulVec (fun i => u i - c*e i) = fun i => P.mulVec u i - c*(P.mulVec e i) := by
  change P.mulVec (u-c • e) = P.mulVec u - c • P.mulVec e
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul]

/-- The true three material squares and the tangent symbol pay the pair
of actual left/right public primaries. The map P may be the physical
integer register matrix at the marked point. -/
theorem material_pair_payment {I : Type*} (m : MasterChoices n) (hm : Good m)
    (a : Fin 2) (j : Triples n) (h k : OldHarmonic) (P : Matrix I (Bank n) ℝ) :
    let u := P.mulVec (publicFirst ((layout m a).left j))
    let v := P.mulVec (publicFirst ((layout m a).right j))
    let e := P.mulVec (donor j)
    let c := m.val.1 a j
    let d := m.val.2 a j
    let s : ℝ := h.val
    let t : ℝ := k.val
    let den := s*c+t*d
    den ≠ 0 ∧ Funded.symProduct u v =
      (c*d) • Funded.covectorSquare (P.mulVec (paidFirst (layout m a) (.inr (j,0))))
      - (s*d/den) • Funded.covectorSquare (P.mulVec (paidFirst (layout m a) (.inr (j,1))))
      - (t*c/den) • Funded.covectorSquare (P.mulVec (paidFirst (layout m a) (.inr (j,2))))
      + den⁻¹ • Funded.symProduct (fun i => s*u i+t*v i) (fun i => d*u i+c*v i-2*c*d*e i) := by
  intro u v e c d s t den
  rw [triple_zero,triple_left,triple_right,material_shift,material_shift]
  exact oldPlanePairPayment u v e s t c d (hm a j h k)

section Old

variable {L Name X : Type*} [Fintype L] [Fintype Name]

/-- The restored directed old shifts of the very same integer election
pay each retained old pair on the original integer character rows. -/
theorem old_material_payment {pos : 0<n} {T : Fin 2 → Matrix Name (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) L Name T Nmin)
    (material : X → Fin (n/20) → ℝ) (point : RetainedPlanePoint n → X → ℝ)
    (j : DistinctOldPair (CharacterLine n)) (b c : OldHarmonic) :
    PaidOldPair (fun x => dotProduct (fun k => (z.oldRows j.val.1 k : ℝ)) (material x))
      (fun x => dotProduct (fun k => (z.oldRows j.val.2 k : ℝ)) (material x))
      (point (retainedPairPoint (oldRetainedLines n pos) j)) b.val c.val
      (z.actualShift (retainedPairLeft (oldRetainedLines n pos) j))
      (z.actualShift (retainedPairRight (oldRetainedLines n pos) j)) :=
  oldPlanePairPayment _ _ _ _ _ _ _ (z.paidDenominator j b c)

end Old

section Actual

variable {W L U N Mark E H M : Type*} [Fintype W] [Fintype L] [Fintype U] [Fintype N] [Fintype Mark]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [CompactSpace M]

/-- At the real seed we can first move only the two master shift
arrays. The numerical and old shift coordinates are held fixed, so
this small change retains the sparse graph test as well. The new seed
is inside the open set on which all pair denominators are nonzero. -/
theorem move_master_seed (pos : 0<n) (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (name : Fin q ≃ FullPositions n pos W)
    (G : PhysicalVertices n W → M → ℝ) (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (c : PhysicalShift n pos) (ρ : OldLine n → M → ℝ)
    (supply : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → M → ℝ)
    (θ : Fin 2 → M → ℝ) (bank : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hsup : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (supply i))
    (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) (hb : ∀ a i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a i))
    (D : Fin 2 → Set M) (hD : ∀ a, IsClosed (D a)) (m₀ : MasterChoices n)
    (V : Set (MasterChoices n)) (hV : IsOpen V) (hv : m₀ ∈ V) :
    let F (m : MasterChoices n) := fun i => FlagStarRows.scalar (layout m) c G ρ supply θ bank (name i)
    rewrittenRowsGood (I := I) (F m₀) name D →
    ∃ m ∈ V, Good m ∧ rewrittenRowsGood (I := I) (F m) name D := by
  intro F hseed
  have hFam := rewritten_family pos A b id continuous_id (fun _ => c) (fun _ => continuous_const)
    (fun i _ => G i) (fun i => AtlasFirstFamily.fixed A b (G i) (hG i)) ρ supply θ bank hρ hsup hθ hb
  obtain ⟨J,hJ,hm₀,ht⟩ := compact_row_window pos A b name D hD F (fun i => hFam (name i)) m₀ hseed
  obtain ⟨m,hm,hg⟩ := good_exists (V ∩ J) (hV.inter hJ) ⟨m₀,hv,hm₀⟩
  exact ⟨m,hm.1,hg,ht m hm.2⟩

/-- All raw, integral, compact row, and sparse graph choices give
the true finite payments in the same conclusion. The given real
seed may itself lie on any of the first-harmonic walls. -/
theorem ae_paid_rewritten_graph_and_prefix_in_menu (C Δ Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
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
        IsCandidatePair pos axis T Nmin z m ∧ ((z.normalized axis,z.normalizedShift),m) ∈ V ∧ Good m ∧
        Pass Cdrop pos name e names reserve A coords f₀ b t (layout m) z.actualShift (z.integerRead axis) ∧
        rewrittenRowsGood (I := I) (F m (z.integerRead axis) z.actualShift
          (fun j x => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * supply j x)
          (fun a j x => (z.masterScale a : ℝ) * bank a j x)) name D ∧
        ∀ x : M, ∃ k : A.centers, x ∈ (extChartAt I (k : M)).source ∧
          ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank=a →
            sampledGraphNullity g.val (H₀ * actualSparseColumns (e.trans channel) (z.integerRead axis)
              (read k (extChartAt I (k : M) x))) ≤ 16*(Δ+1) := by
  filter_upwards [ae_rewritten_graph_and_prefix_in_menu C Δ Cdrop hn hreserve pos axis T Nmin name e names reserve
    A coords f₀ hf b] with t ht
  intro w₀ ρ supply θ bank hρ hsup hθ hb D hD V hV hv atoms read F hsparse hseed
  let G := characterPhysicalFields w₀.1.1 atoms
  have hat (i : RawNames n W L L U) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (atoms i) :=
    (hf (names i)).add (finiteJetField_contMDiff A (coords t) (names i))
  have hG (i : PhysicalVertices n W) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ atoms hat
  let slice := (fun m : MasterChoices n => (w₀.1,m)) ⁻¹' V
  have hopen : IsOpen slice := hV.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨m₁,hm₁,hden₁,hrow₁⟩ := move_master_seed pos A b name G hG w₀.1.2 ρ supply θ bank
    hρ hsup hθ hb D hD w₀.2 slice hopen hv hseed
  let V₁ : Set (AllCoordinates n pos U L) := V ∩ Prod.snd ⁻¹' {m : MasterChoices n | Good m}
  have hV₁ : IsOpen V₁ := hV.inter (good_open.preimage continuous_snd)
  obtain ⟨z,m,hpair,hzm,hpass,hrows,hgraph⟩ := ht (w₀.1,m₁) ρ supply θ bank hρ hsup hθ hb
    D hD V₁ hV₁ ⟨hm₁,hden₁⟩ hsparse hrow₁
  exact ⟨z,m,hpair,hzm.1,hzm.2,hpass,hrows,hgraph⟩

/-- The same election with the arithmetic data in their original types. -/
theorem ae_paid_rewritten_graph_and_prefix (C Δ Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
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
        ((z.normalized axis,z.normalizedShift),m) ∈ V ∧ Good m ∧
        Pass Cdrop pos name e names reserve A coords f₀ b t (layout m) z.actualShift (z.integerRead axis) ∧
        rewrittenRowsGood (I := I) (F m (z.integerRead axis) z.actualShift
          (fun j x => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * supply j x)
          (fun a j x => (z.masterScale a : ℝ) * bank a j x)) name D ∧
        ∀ x : M, ∃ k : A.centers, x ∈ (extChartAt I (k : M)).source ∧
          ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank=a →
            sampledGraphNullity g.val (H₀ * actualSparseColumns (e.trans channel) (z.integerRead axis)
              (read k (extChartAt I (k : M) x))) ≤ 16*(Δ+1) := by
  filter_upwards [ae_paid_rewritten_graph_and_prefix_in_menu C Δ Cdrop hn hreserve pos axis T Nmin name e names reserve A coords f₀ hf b] with t ht
  intro w₀ ρ supply θ bank hρ hsup hθ hb D hD V hV hv atoms read F hsparse hseed
  obtain ⟨z,m,_,h⟩ := ht w₀ ρ supply θ bank hρ hsup hθ hb D hD V hV hv hsparse hseed
  exact ⟨z,m,h⟩

end Actual

end CriticalEmbedding.Coefficients.DirectedMasterFunding
