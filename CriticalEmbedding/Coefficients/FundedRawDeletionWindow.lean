import CriticalEmbedding.Coefficients.FundedRawScoreInput

/-! # A common open integer window for intrinsic deletion of measured rows

The real seed pays the formal sparse rank bill once. The compact window
controls dimensions of kernels of actual scalar-square combinations on
the entire manifold. Every permitted group of surviving special names and
optional lines uses the same numerical neighborhood. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.JointDetector Continuation
  DenseFundedCharacters DenseRewrittenFunding
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ U V Mark M E H L : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Fintype Mark] [Fintype L]
  {n q p h k v : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- Reading the covariant tensors on any basis preserves the full
relation space, including the two copies of an off-diagonal entry. -/
private theorem ker_score_eq_intrinsic {m : ℕ} (F : Fin m → M → ℝ) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    (Matrix.of (fun i => materialSquareRow (fun j => intrinsicScalarFirst (I := I) (F i) x (b j)))).transpose.mulVecLin.ker =
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker := by
  ext u
  rw [scoreKernel_iff_squareCombination,LinearMap.mem_ker,Fintype.linearCombination_apply]
  let Q := combination (fun i => Funded.covectorSquare (fun j => intrinsicScalarFirst (I := I) (F i) x (b j))) u
  let D := ∑ i, u i • intrinsicScalarSquare (I := I) (F i) x
  have he (i j : Fin n) : Q i j = D (b i) (b j) := by
    simp only [Q,D,combination,Funded.covectorSquare,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
      intrinsicScalarSquare,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul]
  change Q=0 ↔ D=0
  constructor
  · intro hz
    apply b.ext
    intro i
    apply b.ext
    intro j
    exact (he i j).symm.trans (congrFun (congrFun hz i) j)
  · intro hz
    ext i j
    exact (he i j).trans (by rw [hz]; rfl)

private theorem retainedScoreKer_eq_intrinsic (F : Fin q → M → ℝ) (opt : L → M → ℝ)
    (protectedNames erased : Finset (Fin q)) (s : Finset L) (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    let score (f : M → ℝ) := materialSquareRow (fun k => intrinsicScalarFirst (I := I) f x (b k))
    let list := retainedReading protectedNames erased s F opt
    (Matrix.of (retainedSpecialScoreTable protectedNames erased s (fun i => score (F i))
      (fun l => score (opt l)))).transpose.mulVecLin.ker = (Fintype.linearCombination ℝ
      (fun i => intrinsicScalarSquare (I := I) (list i) x)).ker := by
  intro score list
  have he : Matrix.of (retainedSpecialScoreTable protectedNames erased s (fun i => score (F i))
      (fun l => score (opt l))) = Matrix.of (fun i => score (list i)) := by
    ext i k
    cases h : (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm i <;>
      simp only [retainedSpecialScoreTable,Matrix.of_apply,list,retainedReading,h,Sum.elim_inl,Sum.elim_inr]
  rw [he]
  exact ker_score_eq_intrinsic list x b

/-- Intrinsic relations on every retained special/optional sublist of
the actual material scalars. This rank condition is independent of the
chart or of how the tangent space was identified with coordinates. -/
def retainedIntrinsicBudget (protectedNames : Finset (Fin q)) (F : Fin q → M → ℝ) (opt : L → M → ℝ)
    (maxErased count loss : ℕ) : Prop :=
  ∀ e : Finset (Fin q), e.card ≤ maxErased → ∀ s : Finset L, s.card = count → ∀ x : M,
    Module.finrank ℝ (Fintype.linearCombination ℝ (fun i =>
      intrinsicScalarSquare (I := I) (retainedReading protectedNames e s F opt i) x)).ker ≤ loss

private theorem retainedIntrinsicBudget_of_seed (pos : 0 < n) (atlas : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (name : Fin q ≃ FullPositions n pos I₀)
    (F : FullPositions n pos I₀ → M → ℝ) (lines : OldLine n → M → ℝ) (maxErased : ℕ)
    (hseed : ∀ c : atlas.centers, ∀ x (hx : x ∈ (extChartAt I c.val).source),
      issuedScoreKernelBound (I := I) name F lines x (materialChartBasis b hx) (1 : Matrix (Fin n) (Fin n) ℝ)) :
    retainedIntrinsicBudget (I := I) (ordinarySlots name)ᶜ (F ∘ name) lines maxErased ((123*n+39)/40)
      (2*(extendedDegree (oldDegree n)+1)) := by
  intro e _ s _ x
  obtain ⟨c,hx,_⟩ := atlas.covers x
  have hh := issuedScoreKernelBound_identity name F lines x (materialChartBasis b hx) (hseed c x hx) e s
  rw [← retainedScoreKer_eq_intrinsic (F ∘ name) lines (ordinarySlots name)ᶜ e s x (materialChartBasis b hx)]
  exact hh

private theorem retainedIntrinsicBudget.chart {F : Fin q → M → ℝ} {opt : L → M → ℝ}
    {protectedNames : Finset (Fin q)} {maxErased loss : ℕ}
    (hz : retainedIntrinsicBudget (I := I) protectedNames F opt maxErased ((123*n+39)/40) loss)
    (b : Module.Basis (Fin n) ℝ E) (c : M) : materialRetainedRelationBound (I := I) b c protectedNames F opt loss maxErased := by
  intro x hx e he s hs
  dsimp only
  rw [retainedScoreKer_eq_intrinsic]
  exact hz e he s hs x

private theorem compact_retained_intrinsic [CompactSpace M] {P : Type*} [PseudoMetricSpace P]
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (protectedNames : Finset (Fin q))
    (F : P → Fin q → M → ℝ) (opt : P → L → M → ℝ)
    (hF : ∀ i, AtlasFirstFamily A b (fun z => F z i)) (ho : ∀ l, AtlasFirstFamily A b (fun z => opt z l))
    (p₀ : P) (maxErased count loss : ℕ) (hseed : retainedIntrinsicBudget (I := I) protectedNames (F p₀) (opt p₀) maxErased count loss) :
    ∃ J : Set P, IsOpen J ∧ p₀ ∈ J ∧ ∀ z ∈ J, retainedIntrinsicBudget (I := I) protectedNames (F z) (opt z) maxErased count loss := by
  let list (e : Finset (Fin q)) (s : Finset L) (z : P) := retainedReading protectedNames e s (F z) (opt z)
  have hlist (e : Finset (Fin q)) (s : Finset L) (i) : AtlasFirstFamily A b (fun z => list e s z i) := by
    cases h : (Fintype.equivFin (RetainedSpecialName protectedNames e s)).symm i with
    | inl j => simpa only [list,retainedReading,h,Sum.elim_inl] using hF j.val
    | inr j => simpa only [list,retainedReading,h,Sum.elim_inr] using ho j.val
  have each (e : Finset (Fin q)) (s : Finset L) : ∃ J : Set P, IsOpen J ∧ p₀ ∈ J ∧
      ∀ z ∈ J, e.card ≤ maxErased → s.card = count → ∀ x : M,
        Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (list e s z i) x)).ker ≤ loss := by
    by_cases he : e.card ≤ maxErased
    · by_cases hs : s.card = count
      · obtain ⟨J,hJ,hp,good⟩ := compactScalarCorankWindow A b (list e s)
          (fun p i => (hlist e s i).1 p) (fun i => (hlist e s i).2) univ isCompact_univ p₀ loss
          (fun x _ => hseed e he s hs x)
        exact ⟨J,hJ,hp,fun p hp _ _ x => good p hp x (mem_univ _)⟩
      · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ _ h => (hs h).elim⟩
    · exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ h => (he h).elim⟩
  choose J hJ hp good using each
  refine ⟨⋂ e, ⋂ s, J e s,isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite (hJ e),
    mem_iInter.mpr (fun e => mem_iInter.mpr (hp e)),?_⟩
  intro z hz e he s hs
  exact good e s z (mem_iInter.mp (mem_iInter.mp hz e) s) he hs

/-- Distinct nonzero numerical scales on the held and optional rows
preserve the dimension of every tensor relation space. -/
private theorem retainedIntrinsicBudget.scale {protectedNames : Finset (Fin q)} {F : Fin q → M → ℝ} {opt : L → M → ℝ}
    {maxErased count loss : ℕ} (hb : retainedIntrinsicBudget (I := I) protectedNames F opt maxErased count loss)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) (ho : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (opt i))
    (a : Fin q → ℝ) (d : L → ℝ) (ha : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0) :
    retainedIntrinsicBudget (I := I) protectedNames (fun i x => a i*F i x) (fun i x => d i*opt i x) maxErased count loss := by
  intro e he s hs x
  let read := retainedReading protectedNames e s F opt
  let c := retainedReading protectedNames e s a d
  have hc (i) : c i ≠ 0 := by
    cases h : (Fintype.equivFin (RetainedSpecialName protectedNames e s)).symm i with
    | inl j => simpa only [c,retainedReading,h,Sum.elim_inl] using ha j.val
    | inr j => simpa only [c,retainedReading,h,Sum.elim_inr] using hd j.val
  have hsq (i) : intrinsicScalarSquare (I := I)
      (retainedReading protectedNames e s (fun i x => a i*F i x) (fun i x => d i*opt i x) i) x =
        c i^2 • intrinsicScalarSquare (I := I) (read i) x := by
    cases h : (Fintype.equivFin (RetainedSpecialName protectedNames e s)).symm i with
    | inl j => simpa only [read,c,retainedReading,h,Sum.elim_inl] using intrinsicSquare_const_mul (F j.val) (hf _) (a _) x
    | inr j => simpa only [read,c,retainedReading,h,Sum.elim_inr] using intrinsicSquare_const_mul (opt j.val) (ho _) (d _) x
  let rows := fun i => intrinsicScalarSquare (I := I)
    (retainedReading protectedNames e s (fun i x => a i*F i x) (fun i x => d i*opt i x) i) x
  let scaled := fun i => c i^2 • intrinsicScalarSquare (I := I) (read i) x
  have rows_eq : rows = scaled := funext hsq
  change Module.finrank ℝ (Fintype.linearCombination ℝ rows).ker ≤ loss
  rw [rows_eq]
  dsimp only [scaled]
  rw [scaledRowKernel_finrank (fun i => c i^2) (fun i => pow_ne_zero _ (hc i))]
  exact hb e he s hs x

/-- A single neighborhood in the full numerical coordinate space,
including old shifts and both masters, preserves the genuine kernel
bound after all individual integer scales are restored. -/
theorem compact_funded_integer_relation_window [CompactSpace M] (pos : 0 < n)
    (axis : ScoreAxes V U ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l))
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (base : AllCoordinates n pos U V) (maxErased loss : ℕ) :
    let G (z : AllCoordinates n pos U V) := characterPhysicalFields z.1.1 (fun j => raw (.inl j))
    let F (z : AllCoordinates n pos U V) (i : Fin q) := scalar (layout z.2) z.1.2 (G z) ρ
      (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) (name i)
    let opt (z : AllCoordinates n pos U V) (l : OldLine n) := G z (.inl (.inl l))
    retainedIntrinsicBudget (I := I) (ordinarySlots name)ᶜ (F base) (opt base) maxErased ((123*n+39)/40) loss →
      ∃ J : Set (AllCoordinates n pos U V), IsOpen J ∧ base ∈ J ∧
        ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
          ((z.normalized axis,z.normalizedShift),m) ∈ J → ∀ center : A.centers,
            materialRetainedRelationBound (I := I) b (center : M) (ordinarySlots name)ᶜ
              (restoredScalarList pos axis z m name ρ θ raw)
              (fun l => characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l))) loss maxErased := by
  intro G F opt hseed
  let W := AllCoordinates n pos U V
  let atoms (i : Original n I₀ V U) := raw (.inl i)
  have hG (j : PhysicalVertices n I₀) : AtlasFirstFamily A b (fun u => G u j) := numericalScalar_atlasFirstFamily A b
    (fun u : W => u.1.1) (continuous_fst.comp continuous_fst) atoms (fun _ => hraw _) (channel j)
  let sh (u : W) := u.1.2
  have hc (j) : Continuous (fun v : W => sh v j) := (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have fam := rewritten_family pos A b (fun v : W => v.2) continuous_snd sh hc (fun j z => G z j) hG ρ
    (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) hρ (fun _ => hraw _) hθ (fun _ _ => hraw _)
  obtain ⟨J,hJ,hbase,good⟩ := compact_retained_intrinsic A b (ordinarySlots name)ᶜ F opt
    (fun i => fam (name i)) (fun j => hG (.inl (.inl j))) base maxErased ((123*n+39)/40) loss hseed
  refine ⟨J,hJ,hbase,?_⟩
  intro z m hz center
  let v : W := ((z.normalized axis,z.normalizedShift),m)
  let s : OldLine n → ℝ := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂
  let a (j : Fin 2) := (z.masterScale j : ℝ)
  let sc (i : Fin q) := heldScalarScale s a (name i)
  have hs (l : OldLine n) : s l ≠ 0 := (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 l).ne'
  have hsc (i : Fin q) : sc i ≠ 0 := by
    rcases hi : name i with (pt | (j | k)) | ⟨a₀,k⟩
    · simp [sc,hi,heldScalarScale]
    · simpa [sc,hi,heldScalarScale] using hs j.val.1
    · simp [sc,hi,heldScalarScale]
    · simpa [sc,hi,heldScalarScale,a] using (z.masterPositive a₀).1.ne'
  have hshift : z.actualShift = fun j => s j.val.1*z.normalizedShift j := funext z.restored
  have he : characterPhysicalFields (Iso := I₀) (z.integerRead axis) atoms = fun i x => vertexScalarScale s a i * G v i x :=
    funext (characterPhysicalFields_integer z axis atoms)
  have hrest : restoredScalarList pos axis z m name ρ θ raw = fun i x => sc i*F v i x := by
    change (fun i => scalar (layout m) z.actualShift (characterPhysicalFields (z.integerRead axis) atoms) ρ
      (fun j x => s j.val.1 * raw (.inr (.inl j)) x) θ (fun a₀ j x => a a₀ * raw (.inr (.inr (a₀,j))) x) (name i)) = _
    rw [he,hshift]
    funext i
    exact rewrittenScalar_scaled (layout m) z.normalizedShift (G v) ρ (fun j => raw (.inr (.inl j))) θ
      (fun a₀ j => raw (.inr (.inr (a₀,j)))) s a (name i)
  have hlines : (fun j : OldLine n => characterPhysicalFields (z.integerRead axis) atoms (.inl (.inl j))) =
      fun j x => s j*opt v j x := by rw [he]; rfl
  rw [hrest,show (fun j : OldLine n => characterPhysicalFields (z.integerRead axis) (fun i => raw (.inl i))
      (.inl (.inl j))) = _ from hlines]
  exact ((good v hz).scale (fun i => (fam (name i)).1 v) (fun j => (hG (.inl (.inl j))).1 v)
    sc s hsc hs).chart b (center : M)

/-- At the same real numerical seed and the same original affine field,
every later admissible cutoff pair has an open integer window. Its
*every* preselected candidate satisfies intrinsic raw deletion for the
literal restored scalar system. -/
theorem ae_fundedRawDeletionWindow [CompactSpace M] {C maxErased : ℕ} (pos : 0 < n)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (axis : ScoreAxes V U ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin q ≃ FullPositions n pos I₀) (hq : q=(n-1).choose 2)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable) (bank : Set (Fin 2 → M → ℝ)) (hbank : bank.Countable)
    (htail : 6400*(C+1) ≤ n) (hloss : (maxErased+2*(extendedDegree (oldDegree n)+1))^2 ≤ C*n) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ ρ ∈ old, ∀ θ ∈ bank,
        (∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) → (∀ l x, 0 ≤ ρ l x) →
        (∀ j k, j ≠ k → Disjoint (tsupport (ρ j)) (tsupport (ρ k))) →
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) → (∀ a x, 0 ≤ θ a x) →
        ∃ J : Set (AllCoordinates n pos U V), IsOpen J ∧ ((num u,c),m₀) ∈ J ∧
          ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
            IsCandidatePair pos axis T Nmin z m → ((z.normalized axis,z.normalizedShift),m) ∈ J →
            let raw := affineGlobalField A f₀ (coords t)
            MaterialDeletedSquares (I := I) (fun x j => restoredScalarList pos axis z m name ρ θ raw j x)
              (fun l => characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l))) maxErased ((123*n+39)/40) := by
  let e := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))).symm
  let idx := Fintype.equivFin (FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n)
  let planes (_ : Unit) : Matrix (Fin n) (Fin n) ℝ := 1
  have hplane (j : Unit) : (planes j).rank = n := by simp [planes]
  have seed := ae_issuedScoreKernel_bounds pos hg e idx u₀ v₀ planes hplane (Nat.sub_le _ _) le_rfl A coords num f₀ hf b
    m₀.val.1 m₀.val.2 (fun a j => (m₀.property a j).1) (fun a j => (m₀.property a j).2) c hc name old hold bank hbank
  let O := {ρ ∈ old | ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)}
  let B := {θ ∈ bank | ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)}
  letI : Countable O := (hold.mono (fun _ hi => hi.1)).to_subtype
  letI : Countable B := (hbank.mono (fun _ hi => hi.1)).to_subtype
  let Z := (RegionIndex n pos U V (Bank n) × MasterIndex n) × (O × B)
  let integer (j : Z) := candidate pos axis T Nmin j.1.1
  let master (j : Z) := masterCandidate j.1.2
  let ρ' (j : Z) := j.2.1.val
  let θ' (j : Z) := j.2.2.val
  have chosen := ae_fundedIntegerRawDeletion (loss := 2*(extendedDegree (oldDegree n)+1))
    pos axis integer master name ρ' θ' (fun j => j.2.1.property.2) (fun j => j.2.2.property.2)
    A coords f₀ hf b hq htail hloss
  filter_upwards [seed] with u hu
  intro hw
  filter_upwards [hu hw,chosen] with t hseed ht
  intro ρ hρ₀ θ hθ₀ hρ hnρ hd hθ hnθ
  let raw := affineGlobalField A f₀ (coords t)
  let atoms (i : Original n I₀ V U) := raw (.inl i)
  let G := characterPhysicalFields (num u) atoms
  let F := scalar (layout m₀) c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
  have hraw j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) := (hf j).add (finiteJetField_contMDiff A (coords t) j)
  have hphys := hseed ρ hρ₀ θ hθ₀ hρ hnρ hd hθ hnθ
  have hbudget := retainedIntrinsicBudget_of_seed pos A b name F (fun j => G (.inl (.inl j))) maxErased
    (fun center x hx => hphys center x hx ())
  obtain ⟨J,hJ,hwJ,good⟩ := compact_funded_integer_relation_window pos axis T Nmin A b name ρ θ hρ hθ raw hraw
    ((num u,c),m₀) maxErased (2*(extendedDegree (oldDegree n)+1)) hbudget
  refine ⟨J,hJ,hwJ,?_⟩
  rintro z m ⟨i,j,rfl,rfl⟩ hmem
  let key : Z := ((i,j),(⟨ρ,hρ₀,hρ⟩,⟨θ,hθ₀,hθ⟩))
  exact ht key (good (integer key) (master key) hmem)

/-- The actual number of erased positions is the number of colors shared
by the two funding sites. Together with the true relation-space loss it
satisfies an absolute squared bill. -/
theorem funded_site_raw_loss (hn : 9 ≤ n) :
    (siteColorBound (oldDegree n)+2*(extendedDegree (oldDegree n)+1))^2 ≤ 12000000*n := by
  have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
  have hrow := closed_star_846 hn
  have hp := order_le_sqrt (show 0 < n by omega)
  have hsite : siteColorBound (oldDegree n) ≤ 31*(Nat.sqrt n+1) := by
    unfold siteColorBound oldDegree
    omega
  calc
    _ ≤ (3446*Nat.sqrt n)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 11874916*(Nat.sqrt n)^2 := by ring
    _ ≤ 12000000*n := Nat.mul_le_mul (by decide) (Nat.sqrt_le' n)

/-- With the installed color count, the only size assumptions are two
absolute lower thresholds on the material dimension. -/
theorem ae_fundedSiteDeletionWindow [CompactSpace M] (pos : 0 < n)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (axis : ScoreAxes V U ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin q ≃ FullPositions n pos I₀) (hq : q=(n-1).choose 2)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable) (bank : Set (Fin 2 → M → ℝ)) (hbank : bank.Countable)
    (htail : 6400*(12000000+1) ≤ n) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ ρ ∈ old, ∀ θ ∈ bank,
        (∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) → (∀ l x, 0 ≤ ρ l x) →
        (∀ j k, j ≠ k → Disjoint (tsupport (ρ j)) (tsupport (ρ k))) →
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) → (∀ a x, 0 ≤ θ a x) →
        ∃ J : Set (AllCoordinates n pos U V), IsOpen J ∧ ((num u,c),m₀) ∈ J ∧
          ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
            IsCandidatePair pos axis T Nmin z m → ((z.normalized axis,z.normalizedShift),m) ∈ J →
            let raw := affineGlobalField A f₀ (coords t)
            MaterialDeletedSquares (I := I) (fun x j => restoredScalarList pos axis z m name ρ θ raw j x)
              (fun l => characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l))) (siteColorBound (oldDegree n)) ((123*n+39)/40) := by
  exact ae_fundedRawDeletionWindow pos hg axis T Nmin u₀ v₀ A coords num f₀ hf b c hc m₀ name hq
    old hold bank hbank htail (funded_site_raw_loss (by omega))

#print axioms funded_site_raw_loss
#print axioms ae_fundedSiteDeletionWindow
#print axioms compact_funded_integer_relation_window
#print axioms ae_fundedRawDeletionWindow

end CriticalEmbedding.Coefficients.FlagStarRows
