import CriticalEmbedding.Coefficients.FundedRewriteScalars

/-! Flags of the material scalar potentials on the graph selected by the
old-line cutoffs. A line's entire critical set fits inside its unit
plateau. A positive multiplier deletes that line before its new
independent edge firsts are read. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Matrix Bundle Manifold Filter MeasureTheory Incidence Incidence.OldClassification Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {L A M E H : Type*} [Fintype L] [Fintype A] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {n : ℕ}

theorem flagReading_basis_eq_zero_iff {D : Type*} [AddCommGroup D] [Module ℝ D]
    (b : Module.Basis (Fin n) ℝ D) (α : L ⊕ A → D →ₗ[ℝ] ℝ) (r : L → A → ℝ) (j : FlagLabel L A) :
    flagReading r j (basisFirstMatrix b α) = 0 ↔ (∑ i, flagVector r j i • α i) = 0 := by
  rw [← mulVec_flagVector]
  constructor
  · intro h
    apply b.ext
    intro i
    exact (basisFirstMatrix_mulVec b α _ i).symm.trans (congrFun h i)
  · intro h
    funext i
    rw [basisFirstMatrix_mulVec]
    exact DFunLike.congr_fun h (b i)

/-- Each critical potential is listed on its own unit plateau. The
two conclusions about issued readings concern the original graph at a
zero pattern and the retained lines at a positive pattern, respectively.
They apply to every tangent basis at the same material point. -/
structure MaterialFlagProgram (r : L → A → ℝ) (G : L ⊕ A → M → ℝ)
    (ρ sf : L → M → ℝ) : Prop where
  smooth : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)
  switch_smooth : ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf l)
  range : ∀ l, Set.range (ρ l) ⊆ Icc 0 1
  switch_range : ∀ l, Set.range (sf l) ⊆ Icc 0 1
  plateau : ∀ l, tsupport (ρ l) ⊆ interior {x | sf l x = 1}
  disjoint : ∀ l k, l ≠ k → Disjoint (tsupport (ρ l)) (tsupport (ρ k))
  switch_disjoint : ∀ l k, l ≠ k → Disjoint (tsupport (sf l)) (tsupport (sf k))
  critical_plateau : ∀ x (j : FlagLabel L A), Issued r j →
    (∑ i, flagVector r j i • intrinsicScalarFirst (I := I) (G i) x) = 0 →
    x ∈ interior {y | ρ j.1 y = 1}
  other_regular : ∀ x l, x ∈ tsupport (ρ l) → ∀ j : FlagLabel L A,
    j.1 ≠ l → Issued r j → (∑ i, flagVector r j i • intrinsicScalarFirst (I := I) (G i) x) ≠ 0

theorem MaterialFlagProgram.other_zero {r : L → A → ℝ} {G : L ⊕ A → M → ℝ} {ρ sf : L → M → ℝ}
    (p : MaterialFlagProgram (I := I) r G ρ sf) {l k : L} {x : M} (hl : 0 < ρ l x) (hk : k ≠ l) :
    ρ k x = 0 := by
  by_contra h
  exact Set.disjoint_left.mp (p.disjoint k l hk) (subset_tsupport _ h) (subset_tsupport _ hl.ne')

theorem MaterialFlagProgram.zero_pattern {r : L → A → ℝ} {G : L ⊕ A → M → ℝ} {ρ sf : L → M → ℝ}
    (p : MaterialFlagProgram (I := I) r G ρ sf) (x : M) (h : ∀ l, ρ l x = 0)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (j : FlagLabel L A) (hj : Issued r j) :
    flagReading r j (basisFirstMatrix b (fun i => intrinsicScalarFirst (I := I) (G i) x)) ≠ 0 := by
  intro hz
  have hone : x ∈ {y : M | ρ j.1 y = 1} := interior_subset
    (p.critical_plateau x j hj ((flagReading_basis_eq_zero_iff b _ r j).mp hz))
  exact zero_ne_one ((h j.1).symm.trans hone)

theorem MaterialFlagProgram.positive_pattern {r : L → A → ℝ} {G : L ⊕ A → M → ℝ} {ρ sf : L → M → ℝ}
    (p : MaterialFlagProgram (I := I) r G ρ sf) (x : M) (l : L) (hl : 0 < ρ l x)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) {O : Type*} (F : Matrix (Fin n) O ℝ)
    (j : FlagLabel {k : L // k ≠ l} (A ⊕ O)) (hj : Issued (rewrittenShifts r l) j) :
    flagReading (rewrittenShifts r l) j (rewrittenFirsts
      (basisFirstMatrix b (fun i => intrinsicScalarFirst (I := I) (G i) x)) l F) ≠ 0 := by
  obtain ⟨u, hul, hu, he⟩ := rewrittenReading_from_other_line r l _ F j hj
  rw [he]
  exact fun hz => p.other_regular x l (subset_tsupport _ hl.ne') u hul hu
    ((flagReading_basis_eq_zero_iff b _ r u).mp hz)

variable [CompactSpace M]

/-- The two entire cutoff arrays are chosen from one menu fixed before
the scalar data. Disjointness holds on closed supports. Neither the
election nor the first test on the new graph requires isolated critical
points of the individual scalar potentials. -/
theorem exists_material_flag_program (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) :
    ∃ menu : Set (L → M → ℝ), menu.Countable ∧
      ∀ (r : L → A → ℝ) (G : L ⊕ A → M → ℝ), NoRectangle r →
      (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) →
      (∀ x (u v : L ⊕ A → ℝ), u ≠ 0 → supportCard u ≤ 3 →
        (∑ i, u i • intrinsicScalarFirst (I := I) (G i) x) = 0 →
        v ≠ 0 → supportCard v ≤ 3 → (∑ i, v i • intrinsicScalarFirst (I := I) (G i) x) = 0 →
        ∃ a : ℝ, a ≠ 0 ∧ v = a • u) →
      ∃ ρ ∈ menu, ∃ sf ∈ menu, MaterialFlagProgram (I := I) r G ρ sf := by
  obtain ⟨menu, hcount, hm, hselect⟩ := existsPreselectedIncidenceSiteCutoffs (D := L) (M := M) I
  refine ⟨menu,hcount,?_⟩
  intro r G hrect hG hshort
  let D := EuclideanSpace ℝ (AtlasDirection atlas n)
  let R (x : M) (i : L ⊕ A) : Bundle.Trivial M D x := atlasFirstSection atlas b (G i) x
  have hR i : Continuous (fun x => TotalSpace.mk' D x (R x i)) :=
    (Bundle.Trivial.homeomorphProd M D).symm.continuous.comp
      (continuous_id.prodMk (atlasFirstSection_continuous atlas b (G i) (hG i)))
  let P := fun x => fiberGram (R x)
  let K := criticalLine r P
  let U := fun l => regularRegion r P (fun j => j.1 ≠ l)
  obtain ⟨hKU, hdis, hcrit⟩ := physical_flag_cores r R hR hrect (le_refl 3)
    (fun x u v hu hsu hku hv hsv hkv => hshort x u v hu hsu
      ((atlasFirstSection_relation atlas b G hG x u).mp hku) hv hsv
      ((atlasFirstSection_relation atlas b G hG x v).mp hkv))
  obtain ⟨W,sf,hsf,hW,_,hplate,houter⟩ := hselect K U hKU
  let V (l : L) := interior {x | sf l x = 1} ∩ U l
  obtain ⟨W',ρ,hρ,hW',_,hρplate,hinc⟩ := hselect K V (fun l =>
    ⟨(hKU l).1, isOpen_interior.inter (hKU l).2.1,
     fun x hx => ⟨(hplate l).1 hx, (hKU l).2.2 hx⟩⟩)
  have hsub l : tsupport (ρ l) ⊆ V l :=
    (hρplate l).2.1.trans (subset_closure.trans (hW' l).2.2.1)
  have sep (s : L → M → ℝ)
      (inc : ∀ t : Finset L, (⋂ i ∈ t, tsupport (s i)) = ∅ ↔ (⋂ i ∈ t, K i) = ∅) :
      ∀ l k, l ≠ k → Disjoint (tsupport (s l)) (tsupport (s k)) := by
    intro l k hlk
    have he : (⋂ i ∈ ({l,k} : Finset L), K i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Set.disjoint_left.mp (hdis l k hlk) (mem_iInter₂.mp hx l (by simp))
        (mem_iInter₂.mp hx k (by simp))
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply eq_empty_iff_forall_notMem.mp ((inc {l,k}).mpr he) x
    refine mem_iInter₂.mpr fun i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hx
    · have h : i = k := Finset.mem_singleton.mp hi
      simpa only [h] using hy
  refine ⟨ρ,hρ,sf,hsf,fun l => (hm ρ hρ l).1,fun l => (hm sf hsf l).1,
    fun l => (hm ρ hρ l).2.1,fun l => (hm sf hsf l).2.1,fun l x hx => (hsub l hx).1,
    sep ρ hinc,sep sf houter,?_,?_⟩
  · intro x j hj hz
    exact (hρplate j.1).1 ((hcrit j.1 x).mpr ⟨j,rfl,hj,(atlasFirstSection_relation atlas b G hG x _).mpr hz⟩)
  · intro x l hx j hj hi hz
    apply (hsub l hx).2 j hj hi
    rw [← mulVec_flagVector]
    exact (fiberGram_mulVec_eq_zero_iff _ _).mpr ((atlasFirstSection_relation atlas b G hG x _).mpr hz)

section Registered

open Incidence.JointDetector

variable {O B₁ B₂ P₁ P₂ U J N : Type*} [Fintype O] [Fintype B₁] [Fintype B₂]
  [Fintype P₁] [Fintype P₂] [Fintype U] [Fintype J] [Fintype N] {p v : ℕ}

/-- The menu is fixed before the affine raw tuple. On a conull set the
actual registered firsts supply its separation certificate simultaneously
for every rectangle-free choice of flag coefficients. -/
theorem ae_registered_flag_program (hn : 12 ≤ n) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (oL : Matrix O P₁ ℝ) (oR : Matrix O P₂ ℝ) (w : RegisterCells O U B₁ P₁ B₂ P₂ → ℝ)
    {d : ℕ} (hd : 6 ≤ d) (hw : RegisteredShort.SmallRegisterRanks (J := J) d w)
    (inputs : RegisteredInputs P₁ P₂ U J ↪ N) (e : Fin v ≃ RegisteredNames O B₁ B₂ J)
    (f : (L ⊕ A) ↪ Fin v) :
    ∃ menu : Set (L → M → ℝ), menu.Countable ∧ ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let G j := registeredScalarFields oL oR w inputs (affineGlobalField atlas f₀ (coords t)) (e (f j))
      ∀ r : L → A → ℝ, NoRectangle r → ∃ ρ ∈ menu, ∃ sf ∈ menu,
        MaterialFlagProgram (I := I) r G ρ sf := by
  obtain ⟨menu,hmenu,hselect⟩ := exists_material_flag_program (L := L) (A := A) atlas b
  refine ⟨menu,hmenu,?_⟩
  filter_upwards [ae_registered_firsts_proportional hn atlas coords f₀ hf b oL oR w hd hw inputs e f]
    with t hshort
  intro G r hr
  exact hselect r G hr (fun i => registeredScalarFields_smooth oL oR w inputs _
    (fun j => (hf j).add (finiteJetField_contMDiff atlas (coords t) j)) _) hshort

end Registered

#print axioms ae_registered_flag_program
#print axioms MaterialFlagProgram.positive_pattern

end CriticalEmbedding.Coefficients
