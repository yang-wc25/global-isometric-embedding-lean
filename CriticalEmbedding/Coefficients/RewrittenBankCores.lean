import CriticalEmbedding.Coefficients.RewrittenPhysicalCorank

/-! The actual material rank-loss sets of the two raw basic registers,
and disjoint cutoff neighborhoods chosen from the preselected bank
library after the same raw tuple is known. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H N : Type*} [Fintype I₀] [Fintype V] [Fintype U] [Fintype N] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def basicInput (n : ℕ) (I₀ U : Type*) (a : Fin 2) (j : V) : Original n I₀ V U :=
  if a = 0 then .inl j else .inr (.inl j)

def intrinsicBankLoss (pos : 0 < n) (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (a : Fin 2) : Set M :=
  {x | ¬ LinearIndependent ℝ (fun j : V => intrinsicScalarFirst (I := I) (raw (.inl (basicInput n I₀ U a j))) x)}

private theorem independent_of_same_relations {B C : Type*} [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (a : V → B) (b : V → C)
    (h : ∀ w : V → ℝ, (∑ i, w i • a i) = 0 ↔ (∑ i, w i • b i) = 0) :
    LinearIndependent ℝ a ↔ LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  exact ⟨fun ha w hw => ha w ((h w).mpr hw),fun hb w hw => hb w ((h w).mp hw)⟩

theorem banks_are_compact [CompactSpace M] (pos : 0 < n) (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (a : Fin 2) : IsCompact (intrinsicBankLoss (I := I) pos raw a) := by
  let G (i : V) := raw (.inl (basicInput n I₀ U a i))
  let R (x : M) (i : V) := atlasFirstSection atlas b (G i) x
  let A (x : M) := fiberGram (R x)
  have eq (x : M) : LinearIndependent ℝ (A x).col ↔
      LinearIndependent ℝ (fun i => intrinsicScalarFirst (I := I) (G i) x) := by
    apply independent_of_same_relations
    intro w
    have he : (∑ i, w i • (A x).col i) = (A x).mulVec w := by
      funext i
      simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Matrix.col,smul_eq_mul,mul_comm]
    rw [he]
    exact (fiberGram_mulVec_eq_zero_iff (R x) w).trans (atlasFirstSection_relation atlas b G (fun i => hr _) x w)
  have hopen := isOpen_fullRowRank (fun x => (A x).transpose) (continuous_pi fun j => continuous_pi fun i =>
    (atlasFirstSection_continuous atlas b (G j) (hr _)).inner (atlasFirstSection_continuous atlas b _ (hr _)))
  have hb : intrinsicBankLoss (I := I) pos raw a = {x : M | ((A x).transpose).rank = Fintype.card V}ᶜ := by
    ext x
    change (¬ LinearIndependent ℝ (fun i => intrinsicScalarFirst (I := I) (G i) x)) ↔ ¬ _
    rw [← eq,linearIndependent_iff_card_eq_finrank_span,Set.finrank,← Matrix.rank_eq_finrank_span_cols]
    change (¬ Fintype.card V=(A x).rank) ↔ ¬ (A x).transpose.rank=Fintype.card V
    rw [Matrix.rank_transpose]
    exact not_congr eq_comm
  rw [hb]
  exact hopen.isClosed_compl.isCompact

/-- Conversion to the native local rank equation on any chart containing
the point. The basis transport sees the same material covectors. -/
theorem bankLoss_chart_iff (pos : 0 < n) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (center x : M) (hx : x ∈ (extChartAt I center).source) (t : Fin p → ℝ) (a : Fin 2) :
    let raw := affineGlobalField atlas f₀ (coords t)
    let α := rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _) center (t,extChartAt I center x)
    x ∈ intrinsicBankLoss (I := I) pos raw a ↔ (Matrix.of fun k (i : V) => α (basicInput n I₀ U a i) k).rank < Fintype.card V := by
  intro raw α
  let G (i : V) := raw (.inl (basicInput n I₀ U a i))
  let B := Matrix.of fun k (i : V) => α (basicInput n I₀ U a i) k
  let β := materialChartBasis b hx
  have hb i k : B k i = intrinsicScalarFirst (I := I) (G i) x (β k) :=
    (materialChartBasis_first b hx (G i) ((hf _).add (finiteJetField_contMDiff atlas (coords t) _)) k).symm
  have eq : LinearIndependent ℝ B.col ↔ LinearIndependent ℝ (fun i => intrinsicScalarFirst (I := I) (G i) x) := by
    apply independent_of_same_relations
    intro w
    have h (k : Fin n) : (∑ i, w i • B.col i) k =
        (∑ i, w i • intrinsicScalarFirst (I := I) (G i) x) (β k) := by
      simp [Finset.sum_apply,Matrix.col,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hb]
    constructor
    · intro hz
      apply β.ext
      exact fun k => (h k).symm.trans (congrFun hz k)
    · intro hz
      exact funext fun k => (h k).trans (by rw [hz]; rfl)
  change (¬ LinearIndependent ℝ (fun i => intrinsicScalarFirst (I := I) (G i) x)) ↔ B.rank < Fintype.card V
  rw [← eq,linearIndependent_iff_card_eq_finrank_span,Set.finrank,← Matrix.rank_eq_finrank_span_cols]
  have hle := B.rank_le_card_width
  omega

def readBothBasics (pos : 0 < n) (ord : Fin (Fintype.card V) ≃ V) :
    ((Original n I₀ V U ⊕ Supplies pos) → ℝ × (Fin n → ℝ)) →L[ℝ]
      RectBlock n (Fintype.card V) × RectBlock n (Fintype.card V) :=
  let bank (a : Fin 2) := ContinuousLinearMap.pi fun k : Fin n => ContinuousLinearMap.pi fun i : Fin (Fintype.card V) =>
    (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
      (ContinuousLinearMap.proj (Sum.inl (basicInput n I₀ U a (ord i)) : Original n I₀ V U ⊕ Supplies pos)))
  (bank 0).prod (bank 1)

theorem readBothBasics_surjective (pos : 0 < n) (ord : Fin (Fintype.card V) ≃ V) :
    Surjective (readBothBasics (I₀ := I₀) (U := U) pos ord) := by
  rintro ⟨A,B⟩
  let j : Original n I₀ V U ⊕ Supplies pos → ℝ × (Fin n → ℝ) :=
    Sum.elim (Sum.elim (fun i => (0,fun k => A k (ord.symm i))) (Sum.elim (fun i => (0,fun k => B k (ord.symm i))) 0)) 0
  refine ⟨j,Prod.ext ?_ ?_⟩ <;> funext k i <;>
    simp [readBothBasics,basicInput,j]

/-- The two entire compact loss sets are disjoint on one conull global
parameter set. Both basic firsts are read before selecting a bad mark. -/
theorem ae_disjoint_bank_loss (pos : 0 < n) (hwidth : 2*Fintype.card V ≤ n+1)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), let raw := affineGlobalField atlas f₀ (coords t)
      Disjoint (intrinsicBankLoss (I := I) pos raw 0) (intrinsicBankLoss (I := I) pos raw 1) := by
  let ord := (Fintype.equivFin V).symm
  let banks := readBothBasics (I₀ := I₀) (U := U) pos ord
  let dom (c : atlas.centers) := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I (c : M)).target
  let jet (c : atlas.centers) := affineMaterialReadings atlas coords f₀ b (c : M)
  let A (c : atlas.centers) (z : (Fin p → ℝ) × E) := banks (jet c z)
  let bad (c : atlas.centers) := Prod.fst '' {z ∈ dom c |
    (Matrix.of (A c z).1).rank < Fintype.card V ∧ (Matrix.of (A c z).2).rank < Fintype.card V}
  have hbad (c : atlas.centers) : volume (bad c) = 0 := by
    have reg := affineMaterialReadings_regular atlas coords f₀ hf b (c : M)
    have hdim := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
    apply complementaryRankLoss_projection_null (dom c) (isOpen_univ.prod (isOpen_extChartAt_target (I := I) (c : M)))
      (A c) (banks.contDiff.comp_contDiffOn reg.1) _ hdim.le (by omega)
    intro z hz
    have hd := (reg.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) (c : M))).mem_nhds hz)).differentiableAt (by simp)
    have hslice : DifferentiableAt ℝ (fun t => jet c (t,z.2)) z.1 :=
      DifferentiableAt.comp (f := fun t : Fin p → ℝ => (t,z.2)) (g := jet c) z.1 hd
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
    change Surjective (fderiv ℝ (banks ∘ fun t : Fin p → ℝ => jet c (t,z.2)) z.1)
    rw [(banks.hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv]
    exact (readBothBasics_surjective pos ord).comp (reg.2 z hz)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbad)] with t ht
  intro raw
  apply Set.disjoint_left.mpr
  intro x hx₀ hx₁
  obtain ⟨c,hx,_⟩ := atlas.covers x
  let y := extChartAt I (c : M) x
  have hr (a : Fin 2) (ha : x ∈ intrinsicBankLoss (I := I) pos raw a) :
      (Matrix.of fun k (i : Fin (Fintype.card V)) => (jet c (t,y) (.inl (basicInput n I₀ U a (ord i)))).2 k).rank < Fintype.card V := by
    let α := rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _) (c : M) (t,y)
    let D := Matrix.of fun k (i : V) => α (basicInput n I₀ U a i) k
    have hi := (bankLoss_chart_iff pos atlas coords f₀ hf b (c : M) x hx t a).mp ha
    exact (D.rank_submatrix (Equiv.refl (Fin n)) ord).trans_lt hi
  exact ht (mem_iUnion.mpr ⟨c,(t,y),⟨⟨mem_univ _,(extChartAt I (c : M)).map_source hx⟩,hr 0 hx₀,hr 1 hx₁⟩,rfl⟩)

#print axioms ae_disjoint_bank_loss
#print axioms bankLoss_chart_iff

end CriticalEmbedding.Coefficients.FlagStarRows
