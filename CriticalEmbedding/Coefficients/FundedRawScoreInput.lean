import CriticalEmbedding.Coefficients.FundedScoreElection
import CriticalEmbedding.Coefficients.PrescribedMetricIntegerTransfer
import CriticalEmbedding.Coefficients.PhysicalCoefficientWindow

/-! # Independent ordinary fields in the actual restored C05 scalar family

The retained held names use only the two master inputs, old register,
retained point fields, and original supplementary fields. Each remaining
ordinary held name is its own affine scalar. The special recipe therefore
has a common finite raw source disjoint from every ordinary first. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.JointDetector Continuation
  DenseRewrittenFunding
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ U V Mark M E H : Type*} [Fintype I₀] [Fintype U] [Fintype V] [Fintype Mark]
  {n q p : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

abbrev ScoreAxes (V U : Type*) := V ⊕ (V ⊕ U)

abbrev ScoreSpecialInputs (pos : 0 < n) (V U : Type*) :=
  ScoreAxes V U ⊕ (RetainedPlanePoint n ⊕ Supplies pos)

/-- The optional integer character coefficients are indexed by their
true material axes. Their inclusion is independent of all deletions. -/
def scoreCharges (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) : Matrix (OldLine n) (ScoreAxes V U) ℤ :=
  fun l j => z.oldRows l (axis j)

private def scoreInputPartition (pos : 0 < n) :
    ScoreSpecialInputs pos V U ⊕ I₀ ↪ Original n I₀ V U ⊕ Supplies pos where
  toFun
    | .inl (.inl (.inl j)) => .inl (.inl j)
    | .inl (.inl (.inr (.inl j))) => .inl (.inr (.inl j))
    | .inl (.inl (.inr (.inr j))) => .inl (.inr (.inr (.inl j)))
    | .inl (.inr (.inl a)) => .inl (.inr (.inr (.inr (.inl a))))
    | .inl (.inr (.inr s)) => .inr s
    | .inr i => .inl (.inr (.inr (.inr (.inr (.inl i)))))
  inj' := by
    rintro (((v | (v | u)) | (a | s)) | i) (((v' | (v' | u')) | (a' | s')) | i') h <;>
      simp_all

private def ordinaryScoreIso {pos : 0 < n} (name : Fin q ≃ FullPositions n pos I₀) :
    OrdinaryScoreName (ordinarySlots name)ᶜ ≃ I₀ :=
  ({toFun := fun i => ⟨i.val, by simpa using i.property⟩,
    invFun := fun i => ⟨i.val, by simpa using i.property⟩,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl} :
      OrdinaryScoreName (ordinarySlots name)ᶜ ≃ ↥(ordinarySlots name)).trans (ordinaryPhysicalSlots name).symm

/-- Actual raw name embedding of the special jets together with the
ordinary scalar assigned to each of the remaining positions. -/
def fundedScoreNames (pos : 0 < n) (name : Fin q ≃ FullPositions n pos I₀) :
    ScoreSpecialInputs pos V U ⊕ OrdinaryScoreName (ordinarySlots name)ᶜ ↪ Original n I₀ V U ⊕ Supplies pos :=
  (Function.Embedding.sumMap (Equiv.refl _).toEmbedding (ordinaryScoreIso name).toEmbedding).trans (scoreInputPartition pos)

/-- All protected inputs are outside the full genuine ordinary raw list,
including every future ordinary used in a chronological prefix. -/
theorem fundedScoreNames_special_ne_ordinary (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (s : ScoreSpecialInputs pos V U) (i : I₀) :
    fundedScoreNames pos name (.inl s) ≠ .inl (ordinaryRawInput i) := by
  let j := (ordinaryScoreIso name).symm i
  have hj : fundedScoreNames (V := V) (U := U) pos name (.inr j) = .inl (ordinaryRawInput i) := by
    change Sum.inl (ordinaryRawInput ((ordinaryScoreIso name) j)) = _
    rw [show ordinaryScoreIso name j = i from (ordinaryScoreIso name).apply_symm_apply i]
  intro h
  exact Sum.inl_ne_inr ((fundedScoreNames pos name).injective (h.trans hj.symm))

private theorem ordinaryScoreIso_named {pos : 0 < n} (name : Fin q ≃ FullPositions n pos I₀)
    (i : OrdinaryScoreName (ordinarySlots name)ᶜ) : name i.val = ordinaryName (ordinaryScoreIso name i) := by
  have h : ordinarySlot name (ordinaryScoreIso name i) = i.val :=
    congrArg Subtype.val ((ordinaryPhysicalSlots name).apply_symm_apply ⟨i.val,by simpa using i.property⟩)
  change name i.val = _
  rw [← h]
  exact name.apply_symm_apply _

private def lineValue {pos : 0 < n} (chars : Matrix (OldLine n) (ScoreAxes V U) ℤ)
    (j : OldLine n) (t : ScoreSpecialInputs pos V U → ℝ) : ℝ :=
  ∑ k, (chars j k : ℝ)*t (.inl k)

private def bankValue {pos : 0 < n} (elem : Fin 2 → Bank n × V → ℤ)
    (a : Fin 2) (v : Bank n) (t : ScoreSpecialInputs pos V U → ℝ) : ℝ :=
  ∑ j, (elem a (v,j) : ℝ)*t (.inl (if a=0 then .inl j else .inr (.inl j)))

/-- The true scalar recipe on the special data. The cutoff factors and
both restoration scales stay inside the differentiated global function. -/
def fundedProtectedRecipe (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (i : Fin q) (x : M × (ScoreSpecialInputs pos V U → ℝ)) : ℝ :=
  match name i with
  | .inl (.inl a) => x.2 (.inr (.inl a))
  | .inl (.inr (.inl j)) => lineValue (scoreCharges pos axis z) j.val.1 x.2 - z.actualShift j*x.2 (.inr (.inl j.val.2)) +
      ρ j.val.1 x.1*(oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1*x.2 (.inr (.inr (.inl j))))
  | .inl (.inr (.inr _)) => 0
  | .inr (a,j) => (∑ v, paidFirst (DenseRewrittenFunding.layout m a) j v*bankValue z.elementary a v x.2) +
      θ a x.1*((z.masterScale a:ℝ)*x.2 (.inr (.inr (.inr (a,j)))))

theorem fundedProtectedRecipe_smooth (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (i : Fin q) :
    ContMDiff (I.prod 𝓘(ℝ,ScoreSpecialInputs pos V U → ℝ)) 𝓘(ℝ,ℝ) ∞
      (fundedProtectedRecipe pos axis z m name ρ θ i) := by
  let obs (j : ScoreSpecialInputs pos V U) := fun x : M × (ScoreSpecialInputs pos V U → ℝ) => x.2 j
  have hs j : ContMDiff (I.prod 𝓘(ℝ,ScoreSpecialInputs pos V U → ℝ)) 𝓘(ℝ,ℝ) ∞ (obs j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ScoreSpecialInputs pos V U => ℝ) j).contMDiff.comp contMDiff_snd
  unfold fundedProtectedRecipe
  rcases name i with (a | (j | s)) | ⟨a,j⟩
  · exact hs (.inr (.inl a))
  · apply ContMDiff.add
    · apply ContMDiff.sub
      · exact contMDiff_finsetSum fun k _ => contMDiff_const.mul (hs (.inl k))
      · exact contMDiff_const.mul (hs (.inr (.inl j.val.2)))
    · exact ((hρ j.val.1).comp contMDiff_fst).mul (contMDiff_const.mul (hs (.inr (.inr (.inl j)))))
  · exact contMDiff_const
  · apply ContMDiff.add
    · apply contMDiff_finsetSum
      intro v _
      apply ContMDiff.mul contMDiff_const
      exact contMDiff_finsetSum fun k _ =>
        contMDiff_const.mul (hs (.inl (if a=0 then .inl k else .inr (.inl k))))
    · exact ((hθ a).comp contMDiff_fst).mul (contMDiff_const.mul (hs (.inr (.inr (.inr (a,j))))))

private theorem lineValue_eq (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (l : OldLine n) (x : M) :
    lineValue (scoreCharges pos axis z) l (fun k => raw (fundedScoreNames pos name (.inl k)) x) =
      characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l)) x := by
  simp [lineValue,scoreCharges,fundedScoreNames,scoreInputPartition,characterPhysicalFields,numericalScalar,
    linearMaterialPotential,characterReadingMatrix,registerCoefficientMatrix,channel,SparseIntegerCharacters.integerRead,
    packCharacterNumbers,Function.Embedding.sumMap,Fintype.sum_sum_type] <;> rfl

private theorem bankValue_eq (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (a : Fin 2) (v : Bank n) (x : M) :
    bankValue z.elementary a v (fun k => raw (fundedScoreNames pos name (.inl k)) x) =
      characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inr (a,v)) x := by
  fin_cases a <;>
    simp [bankValue,fundedScoreNames,scoreInputPartition,characterPhysicalFields,numericalScalar,linearMaterialPotential,
      characterReadingMatrix,registerCoefficientMatrix,channel,SparseIntegerCharacters.integerRead,packCharacterNumbers,
      Function.Embedding.sumMap,Fintype.sum_sum_type] <;> rfl

/-- The optional character from the deletion projection is the original
integer old-line scalar at every point, with its own restoring scale. -/
theorem fundedNamedCharacter_eq (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) :
    namedCharacter (fundedScoreNames pos name) (scoreCharges pos axis z) Sum.inl raw =
      fun l => characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l)) := by
  funext l x
  exact lineValue_eq pos axis z name raw l x

/-- The global protected recipe and the independent ordinary coordinates
agree pointwise with all rows of the literal integer measuring family. -/
theorem fundedNamedPotential_eq (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) :
    namedPotential (ordinarySlots name)ᶜ (fundedScoreNames pos name) (fundedProtectedRecipe pos axis z m name ρ θ) raw =
      restoredScalarList pos axis z m name ρ θ raw := by
  funext i x
  let G := characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j))
  have hpoint (a : RetainedPlanePoint n) : G (.inl (.inr (.inl a))) x =
      raw (fundedScoreNames pos name (.inl (.inr (.inl a)))) x := by
    rw [show G (.inl (.inr (.inl a))) = _ from physical_free_scalar (z.integerRead axis) _ (.inl a)]
    rfl
  by_cases hi : i ∈ (ordinarySlots name)ᶜ
  · rw [namedPotential,dif_pos hi]
    rcases h : name i with (a | (edge | iso)) | ⟨a,j⟩
    · simp only [fundedProtectedRecipe,restoredScalarList,h,scalar,rewrittenFundedScalar,fundedOldPotential]
      have point := (hpoint (show RetainedPlanePoint n from a)).symm
      simpa only [G,PhysicalVertices,FullVertex,count,groupCount] using point
    · simp only [fundedProtectedRecipe,restoredScalarList,h,scalar,edgeScalar,fundedOldPotential,Pi.add_apply,
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,lineValue_eq,← hpoint]
      rfl
    · have hz : i = ordinarySlot name iso := name.injective (h.trans (name.apply_symm_apply _).symm)
      exact ((Finset.mem_compl.mp hi) (hz ▸ (ordinaryPhysicalSlots name iso).property)).elim
    · simp only [fundedProtectedRecipe,restoredScalarList,h,scalar,rewrittenFundedScalar,fundedPaidPotential,
        linearMaterialPotential,Pi.add_apply,Pi.mul_apply]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro v _
        exact congrArg (fun r : ℝ => paidFirst (DenseRewrittenFunding.layout m a) j v*r)
          (bankValue_eq pos axis z name raw a v x)
      · rfl
  · let j : OrdinaryScoreName (ordinarySlots name)ᶜ := ⟨i,hi⟩
    have h := ordinaryScoreIso_named name j
    change name i = ordinaryName (ordinaryScoreIso name j) at h
    rw [namedPotential,dif_neg hi]
    simp only [restoredScalarList,h,ordinaryName,scalar,rewrittenFundedScalar,fundedOldPotential]
    exact (congrFun (physical_free_scalar (z.integerRead axis) (fun i => raw (.inl i)) (.inr (.inl (ordinaryScoreIso name j)))) x).symm

section ActualRelation

variable {N K R L : Type*} [Fintype N] [Fintype K] [Fintype R] [Fintype L]

/-- The open rank test uses physical scalar gradients on a tangent basis.
Its definition also applies after integer restitution of each row. -/
def materialRetainedRelationBound (b : Module.Basis (Fin n) ℝ E) (center : M)
    (protectedNames : Finset (Fin q)) (F : Fin q → M → ℝ) (lines : L → M → ℝ)
    (loss maxErased : ℕ) : Prop :=
  ∀ x (hx : x ∈ (extChartAt I center).source), ∀ erased : Finset (Fin q), erased.card ≤ maxErased →
    ∀ s : Finset L, s.card=(123*n+39)/40 →
      let β := materialChartBasis b hx
      let score (f : M → ℝ) := materialSquareRow (fun k => intrinsicScalarFirst (I := I) f x (β k))
      Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable protectedNames erased s
        (fun i => score (F i)) (fun l => score (lines l)))).transpose.mulVecLin.ker ≤ loss

/-- The chart rank certificate follows from the matrix of the actual
material scalars; off the retained set no equality of special rows is
required. -/
theorem affineChartRelation_of_physical (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E) (c : M)
    (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (chars : Matrix L R ℤ) (reg : R → K) (loss maxErased : ℕ) (t : Fin p → ℝ) :
    let raw := affineGlobalField A f₀ (coords t)
    materialRetainedRelationBound (I := I) b c protectedNames (namedPotential protectedNames names recipe raw)
      (namedCharacter names chars reg raw) loss maxErased →
      AffineChartRelationTest A coords f₀ b c protectedNames names chars reg (protectedChartRows (I := I) b c recipe)
        loss maxErased t := by
  intro raw h y erased he s hs
  let ext := extChartAt I c
  let x := ext.symm y.val
  have hx : x ∈ ext.source := ext.map_target y.property
  have hxy : ext x = y.val := ext.right_inv y.property
  let β := materialChartBasis b hx
  let old := namedPotential protectedNames names recipe raw
  let opt := namedCharacter names chars reg raw
  let score (f : M → ℝ) := materialSquareRow (fun k => intrinsicScalarFirst (I := I) f x (β k))
  let jets := specialJetReadout names (affineMaterialReadings A coords f₀ b c (t,y.val))
  have hraw j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) := (hf j).add (finiteJetField_contMDiff A (coords t) j)
  have hc (f : M → ℝ) (hf' : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) :
      (fun k => fderiv ℝ (f ∘ ext.symm) y.val (b k)) = fun k => intrinsicScalarFirst (I := I) f x (β k) := by
    funext k
    exact (congrArg (fun y' : E => fderiv ℝ (f ∘ ext.symm) y' (b k)) hxy.symm).trans
      (materialChartBasis_first b hx f hf' k).symm
  have ho (j : Fin q) (hj : j ∈ protectedNames) : protectedChartRows (I := I) b c recipe (y.val,jets) j = score (old j) := by
    change materialSquareRow (protectedChartFirst (I := I) b c (recipe j) (y.val,jets)) = _
    rw [protectedChartFirst_affine A coords f₀ hf b c protectedNames names recipe hr t y.val y.property j hj]
    exact congrArg materialSquareRow (hc _ (namedPotential_smooth protectedNames names recipe hr raw hraw j))
  have hp (l : L) : optionalCharacterRows chars reg jets l = score (opt l) := by
    funext k
    have h' := affine_optionalCharacterRows_eq_square A coords f₀ hf b c protectedNames names chars reg t
      y.val y.property l (Pi.single k 1)
    let first := fun j => fderiv ℝ (opt l ∘ ext.symm) y.val (b j)
    change dotProduct (optionalCharacterRows chars reg jets l) (Pi.single k 1) =
      materialStress n (Pi.single k 1) first first at h'
    have sq : optionalCharacterRows chars reg jets l k = materialSquareRow first k :=
      (dotProduct_single_one (optionalCharacterRows chars reg jets l) k).symm.trans h'
    exact sq.trans (congrArg (fun u => materialSquareRow u k)
      (hc _ (namedCharacter_smooth names chars reg raw hraw l)))
  have heq : Matrix.of (retainedSpecialScoreTable protectedNames erased s
      (protectedChartRows (I := I) b c recipe (y.val,jets)) (optionalCharacterRows chars reg jets)) =
      Matrix.of (retainedSpecialScoreTable protectedNames erased s (fun j => score (old j)) (fun l => score (opt l))) := by
    ext i j
    cases h' : (Fintype.equivFin (RetainedSpecialName protectedNames erased s)).symm i with
    | inl v => simp only [Matrix.of_apply,retainedSpecialScoreTable,h',Sum.elim_inl,ho _ (Finset.mem_sdiff.mp v.property).1]
    | inr v => simp only [Matrix.of_apply,retainedSpecialScoreTable,h',Sum.elim_inr,hp]
  change Module.finrank ℝ (Matrix.of (retainedSpecialScoreTable protectedNames erased s
    (protectedChartRows (I := I) b c recipe (y.val,jets)) (optionalCharacterRows chars reg jets))).transpose.mulVecLin.ker ≤ loss
  rw [heq]
  exact h x hx erased he s hs

end ActualRelation

/-- A single raw affine tuple serves *every* preselected integer,
master and cutoff candidate. At that tuple the stable physical rank
window implies intrinsic deletion exclusion for the restored functions.
The full measure assertion does not require genericity of an integer
matrix in a Euclidean parameter space. -/
theorem ae_fundedIntegerRawDeletion {Z : Type*} [Countable Z] {C loss maxErased : ℕ}
    (pos : 0 < n) (axis : ScoreAxes V U ≃ Fin (n/20)) {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (integer : Z → SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (master : Z → MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : Z → OldLine n → M → ℝ) (θ : Z → Fin 2 → M → ℝ)
    (hρ : ∀ i l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i l)) (hθ : ∀ i a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i a))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (hq : q=(n-1).choose 2) (htail : 6400*(C+1) ≤ n)
    (hloss : (maxErased+loss)^2 ≤ C*n) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ i : Z,
      let raw := affineGlobalField A f₀ (coords t)
      let F := restoredScalarList pos axis (integer i) (master i) name (ρ i) (θ i) raw
      let opt := fun l : OldLine n => characterPhysicalFields ((integer i).integerRead axis)
        (fun j => raw (.inl j)) (.inl (.inl l))
      (∀ c : A.centers, materialRetainedRelationBound (I := I) b (c : M) (ordinarySlots name)ᶜ F opt loss maxErased) →
        MaterialDeletedSquares (I := I) (fun x j => F j x) opt maxErased ((123*n+39)/40) := by
  let P := (ordinarySlots name)ᶜ
  let names := fundedScoreNames (V := V) (U := U) pos name
  let recipe (i : Z) := fundedProtectedRecipe pos axis (integer i) (master i) name (ρ i) (θ i)
  let charges (i : Z) := scoreCharges pos axis (integer i)
  let reg : ScoreAxes V U → ScoreSpecialInputs pos V U := Sum.inl
  have hr (i : Z) := fundedProtectedRecipe_smooth pos axis (integer i) (master i) name (ρ i) (θ i) (hρ i) (hθ i)
  let O (_ : Z) (c : A.centers) := (extChartAt I (c : M)).target ×ˢ (univ : Set (ScoreSpecialInputs pos V U → ℝ × (Fin n → ℝ)))
  have good := ae_countableAffineRawDeletion_of_relations (loss := loss) (maxErased := maxErased)
    A coords f₀ hf b P names charges reg (fun i c => protectedChartRows (I := I) b c.val (recipe i)) O
    (fun _ c => (isOpen_extChartAt_target (I := I) (c : M)).prod isOpen_univ)
    (fun i c => protectedChartRows_smooth b c.val (recipe i) (hr i)) (fun _ _ _ _ hy => ⟨hy,mem_univ _⟩)
    hq htail hloss
  filter_upwards [good] with t ht
  intro i raw F opt hbound
  have he : namedPotential P names (recipe i) raw = F :=
    fundedNamedPotential_eq pos axis (integer i) (master i) name (ρ i) (θ i) raw
  have ho : namedCharacter names (charges i) reg raw = opt := fundedNamedCharacter_eq pos axis (integer i) name raw
  have htest (c : A.centers) := ht i c (affineChartRelation_of_physical A coords f₀ hf b c.val P names (recipe i)
    (hr i) (charges i) reg loss maxErased t (by rw [he,ho]; exact hbound c))
  have h := affineRawDeletion_intrinsic A coords f₀ hf b P names (recipe i) (hr i) (charges i) reg t maxErased htest
  change MaterialDeletedSquares (I := I) (fun x j => namedPotential P names (recipe i) raw j x)
    (namedCharacter names (charges i) reg raw) maxErased ((123*n+39)/40) at h
  rwa [he,ho] at h

#print axioms fundedNamedPotential_eq
#print axioms affineChartRelation_of_physical
#print axioms ae_fundedIntegerRawDeletion

end CriticalEmbedding.Coefficients.FlagStarRows
