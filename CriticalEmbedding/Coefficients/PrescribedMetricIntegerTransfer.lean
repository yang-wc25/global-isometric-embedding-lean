import CriticalEmbedding.Coefficients.PrescribedMetricCoordinates
import CriticalEmbedding.Coefficients.DenseRewrittenFunding

/-!
# Prescribed metric with the restored integer rows and the elected cutoffs

The countable candidate and cutoff tests precede the common draw of the
material variables. An admissible cutoff can come from a different real
numerical seed. After a candidate is chosen, each measured scalar and
its supplementary fields receive the same positive restoration factor.
The subspace tested against the original metric is exactly preserved.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter Bundle Manifold MeasureTheory Matrix Incidence Continuation
  DenseFundedCharacters DenseRewrittenFunding Incidence.FundedBaseline Incidence.OldRows
  Incidence.OldClassification Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Scale

variable {T J : Type*} [AddCommGroup T] [Module ℝ T]

/-- A separate nonzero scale at each row preserves its complete actual
span and therefore its whole annihilator. -/
theorem scaledRowSpan (s : J → ℝ) (hs : ∀ i, s i ≠ 0) (row : J → T) :
    Submodule.span ℝ (range (fun i => s i • row i)) = Submodule.span ℝ (range row) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let S : Submodule ℝ T := Submodule.span ℝ (range (fun j => s j • row j))
    change row i ∈ S
    have hcell : s i • row i ∈ S := Submodule.subset_span ⟨i,rfl⟩
    have hmem : (s i)⁻¹ • (s i • row i) ∈ S := S.smul_mem _ hcell
    have heq : (s i)⁻¹ • (s i • row i) = row i := by
      rw [smul_smul, inv_mul_cancel₀ (hs i), one_smul]
    exact (congrArg (fun x : T => x ∈ S) heq).mp hmem

end Scale

variable {E H M K I₀ V U Mark : Type*} [Fintype I₀] [Fintype V] [Fintype U] [Fintype Mark]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n p q : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

theorem intrinsicPrescribedSeparation.scale
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (F : Fin q → M → ℝ) (hsmooth : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    (s : Fin q → ℝ) (hs : ∀ i, s i ≠ 0) (x : M) :
    intrinsicPrescribedSeparation g (fun i y => s i * F i y) x ↔ intrinsicPrescribedSeparation g F x := by
  have he := fun i => intrinsicSquare_const_mul (I := I) (F i) (hsmooth i) (s i) x
  unfold intrinsicPrescribedSeparation
  simp_rw [he]
  rw [scaledRowSpan (fun i => s i ^ 2) (fun i => pow_ne_zero 2 (hs i))
    (fun i : Fin q => intrinsicScalarSquare (I := I) (F i) x)]

/-- A full candidate may inherit an old cutoff whose critical cores
were chosen at another numerical seed. Only the geometric properties
of that cutoff enter its true first-jet identity. -/
theorem ae_originalMetricOnCutoffs [Countable K] (pos : 0 < n) (hn : 2 ≤ n) (hq : q = (n-1).choose 2)
    (w : K → CharacterNumbers n U V (Bank n)) (layout : K → Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : K → PhysicalShift n pos) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ : K → OldLine n → M → ℝ) (θ : K → Fin 2 → M → ℝ)
    (hρ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ k i)) (hθ : ∀ k i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ k i))
    (hnρ : ∀ k l y, 0 ≤ ρ k l y) (hd : ∀ k l j, l ≠ j → Disjoint (tsupport (ρ k l)) (tsupport (ρ k j)))
    (hnθ : ∀ k a x, 0 ≤ θ k a x) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : K,
      let raw := affineGlobalField atlas f₀ (coords t)
      let G := characterPhysicalFields (w k) (fun i => raw (.inl i))
      let F := scalar (layout k) (c k) G (ρ k) (fun j => raw (.inr (.inl j))) (θ k)
        (fun a j => raw (.inr (.inr (a,j))))
      ∀ x : M, intrinsicPrescribedSeparation g (F ∘ name) x := by
  let ord := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))).symm
  let inp := (Fintype.equivFin (Original n (I₀ ⊕ Edge (oldIncidence pos)) V U)).symm
  let met := fun c : atlas.centers => prescribedMaterialMetric g b (c : M)
  have h := ae_fullMaterialPrescribedMetric pos hn hq ord inp w layout c name ρ θ hρ hθ hnθ
    atlas coords f₀ hf b met (fun c => prescribedMaterialMetric_symm g b (c : M))
    (fun c => prescribedMaterialMetric_smooth g b (c : M))
    (fun c => prescribedMaterialMetric_posDef g b (c : M))
  filter_upwards [h] with t ht
  intro k raw G F x
  obtain ⟨center,hx,_⟩ := atlas.covers x
  have hphys := prescribedMetricStress_on_cutoffs pos (w k) (layout k) (c k) name (ρ k) (θ k)
    (hθ k) (hρ k) (hnρ k) (hd k) (hnθ k) raw
    (fun i => (hf i).add (finiteJetField_contMDiff atlas (coords t) i))
    x (materialChartBasis b hx) _ (ht k center x hx)
  exact scalarMetricSeparation.intrinsic name g b F hx hphys

/-- The scalar list after rebuilding the integer characters, restoring
the old directed shifts, and scaling each supplementary scalar only
within its original old line or paid master. -/
def restoredScalarList (pos : 0 < n) (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) : Fin q → M → ℝ :=
  let atoms := fun i => raw (.inl i)
  let supp := fun (j : Edge (oldIncidence pos)) (x : M) => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * raw (.inr (.inl j)) x
  let bank := fun (a : Fin 2) (j : PaidName (Quints n) (Triples n)) (x : M) => (z.masterScale a : ℝ) * raw (.inr (.inr (a,j))) x
  fun i => scalar (DenseRewrittenFunding.layout m) z.actualShift (characterPhysicalFields (z.integerRead axis) atoms)
    ρ supp θ bank (name i)

/-- The openness argument is performed on the normalized candidate.
This identity restores the integer rows before testing the original
metric. Every scale is nonzero and is constant on the whole manifold. -/
theorem normalizedMetric_iff_restored (pos : 0 < n) (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a))
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (x : M) :
    let G := characterPhysicalFields (z.normalized axis) (fun i => raw (.inl i))
    let F := scalar (DenseRewrittenFunding.layout m) z.normalizedShift G ρ (fun e => raw (.inr (.inl e))) θ
      (fun a j => raw (.inr (.inr (a,j))))
    intrinsicPrescribedSeparation g (F ∘ name) x ↔
      intrinsicPrescribedSeparation g (restoredScalarList pos axis z m name ρ θ raw) x := by
  intro G F
  let s : OldLine n → ℝ := oldBatchScale (n := n) z.oldScale₁ z.oldScale₂
  let d := fun a => (z.masterScale a : ℝ)
  let t := fun i : Fin q => heldScalarScale s d (name i)
  have ht (i : Fin q) : t i ≠ 0 := by
    rcases h : name i with (a | (j | k)) | ⟨a,k⟩
    · simp [t,h,heldScalarScale]
    · simpa [t,h,heldScalarScale,s] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 j.val.1).ne'
    · simp [t,h,heldScalarScale]
    · simpa [t,d,h,heldScalarScale] using (z.masterPositive a).1.ne'
  have hshift : z.actualShift = fun j => s j.val.1*z.normalizedShift j := funext z.restored
  have hG : characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun i => raw (.inl i)) =
      fun i x => vertexScalarScale s d i * G i x := by
    funext i y
    let atPoint (j : Original n I₀ V U) (_ : Unit) := raw (.inl j) y
    exact congrFun (characterPhysicalFields_integer z axis atPoint i) ()
  have he : restoredScalarList pos axis z m name ρ θ raw = fun i y => t i * F (name i) y := by
    funext i
    let assemble (shift : PhysicalShift n pos) (fields : PhysicalVertices n I₀ → M → ℝ) : M → ℝ :=
      scalar (m := codeDimension (oldDegree n)) (DenseRewrittenFunding.layout m) shift fields ρ
        (fun e x => s e.val.1 * raw (.inr (.inl e)) x) θ
        (fun a j x => d a * raw (.inr (.inr (a,j))) x) (name i)
    have transfer := congrArg₂ assemble hshift hG
    exact transfer.trans (rewrittenScalar_scaled (DenseRewrittenFunding.layout m) z.normalizedShift G ρ
      (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) s d (name i))
  have hsG (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun j => hraw (.inl j))
  have hFs (j) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F j) := by
    rcases j with (l | (e | i)) | ⟨a,j⟩
    · exact hsG _
    · have hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M => z.normalizedShift e) := contMDiff_const
      exact ((hsG _).sub (hc.mul (hsG _))).add ((hρ _).mul (hraw _))
    · exact hsG _
    · exact (linearMaterialPotential_smooth _ _ (fun v => hsG (.inr (a,v)))).add ((hθ _).mul (hraw _))
  rw [he]
  exact (intrinsicPrescribedSeparation.scale g (F ∘ name) (fun i => hFs _) t ht x).symm

/-- The exact pair of countable indices used in the funded prefix
selection is tested against every candidate in the old and bank cutoff
libraries. The indices, old cutoff and bank cutoff may all be chosen
after the material tuple is known. -/
theorem ae_restoredMetricCandidates (pos : 0 < n) (hn : 2 ≤ n) (hq : q = (n-1).choose 2)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable)
    (bank : Set (Fin 2 → M → ℝ)) (hbank : bank.Countable)
    (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ i : RegionIndex n pos U V (Bank n), ∀ j : MasterIndex n,
      let z := candidate pos axis T Nmin i
      let m := masterCandidate j
      let raw := affineGlobalField atlas f₀ (coords t)
      ∀ ρ ∈ old, ∀ θ ∈ bank,
        (∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) → (∀ l x, 0 ≤ ρ l x) →
        (∀ l k, l ≠ k → Disjoint (tsupport (ρ l)) (tsupport (ρ k))) →
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) → (∀ a x, 0 ≤ θ a x) →
        ∀ x : M, intrinsicPrescribedSeparation g (restoredScalarList pos axis z m name ρ θ raw) x := by
  classical
  let O := {ρ ∈ old | (∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) ∧ (∀ l x, 0 ≤ ρ l x) ∧
    (∀ l k, l ≠ k → Disjoint (tsupport (ρ l)) (tsupport (ρ k)))}
  let B := {θ ∈ bank | (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) ∧ (∀ a x, 0 ≤ θ a x)}
  letI : Countable ↥O := (hold.mono (fun _ h => h.1)).to_subtype
  letI : Countable ↥B := (hbank.mono (fun _ h => h.1)).to_subtype
  letI : Countable (MasterIndex n) := (TopologicalSpace.countable_countableBasis _).to_subtype
  letI : Countable (RegionIndex n pos U V (Bank n)) := (TopologicalSpace.countable_countableBasis _).to_subtype
  let Menu := (RegionIndex n pos U V (Bank n) × MasterIndex n) × ↥O × ↥B
  let z (k : Menu) := candidate pos axis T Nmin k.1.1
  let m (k : Menu) : MasterChoices n := masterCandidate k.1.2
  have hall := ae_originalMetricOnCutoffs (I := I) pos hn hq (fun k : Menu => (z k).normalized axis)
    (fun k => DenseRewrittenFunding.layout (m k)) (fun k => (z k).normalizedShift) name
    (fun k => k.2.1.val) (fun k => k.2.2.val) (fun k => k.2.1.property.2.1)
    (fun k => k.2.2.property.2.1) (fun k => k.2.1.property.2.2.1) (fun k => k.2.1.property.2.2.2)
    (fun k => k.2.2.property.2.2) atlas coords f₀ hf b g
  filter_upwards [hall] with t ht
  intro i j z₀ m₀ raw ρ hρ θ hθ hρs hρn hρd hθs hθn x
  let k : Menu := ((i,j),⟨ρ,hρ,hρs,hρn,hρd⟩,⟨θ,hθ,hθs,hθn⟩)
  exact (normalizedMetric_iff_restored pos axis z₀ m₀ name ρ θ hρs hθs raw
    (fun i => (hf i).add (finiteJetField_contMDiff atlas (coords t) i)) g x).mp (ht k x)

/-- A real flag program on any starting numerical family furnishes the
cutoff facts required for a completely different normalized or restored
candidate, on the identical affine material section. -/
theorem ae_restoredMetricFromSeedCutoffs (pos : 0 < n) (hn : 2 ≤ n) (hq : q = (n-1).choose 2)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable)
    (bank : Set (Fin 2 → M → ℝ)) (hbank : bank.Countable)
    (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ i : RegionIndex n pos U V (Bank n), ∀ j : MasterIndex n,
      let z := candidate pos axis T Nmin i
      let m := masterCandidate j
      let raw := affineGlobalField atlas f₀ (coords t)
      ∀ ρ ∈ old, ∀ θ ∈ bank, ∀ (c₀ : PhysicalShift n pos) (w₀ : CharacterNumbers n U V (Bank n)) sf,
        MaterialFlagProgram (I := I) (pointShift c₀) (originalFields
          (characterPhysicalFields w₀ (fun i => raw (.inl i)))) ρ sf →
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1) →
        ∀ x : M, intrinsicPrescribedSeparation g (restoredScalarList pos axis z m name ρ θ raw) x := by
  filter_upwards [ae_restoredMetricCandidates pos hn hq axis T Nmin name old hold bank hbank atlas coords f₀ hf b g]
    with t ht
  intro i j z m raw ρ hρ θ hθ c₀ w₀ sf prog hcut
  exact ht i j ρ hρ θ hθ prog.smooth (fun l x => (prog.range l ⟨x,rfl⟩).1) prog.disjoint
    (fun a => (hcut a).1) (fun a x => ((hcut a).2 ⟨x,rfl⟩).1)

end CriticalEmbedding.Coefficients.FlagStarRows
