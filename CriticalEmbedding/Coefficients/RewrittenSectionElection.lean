import CriticalEmbedding.Coefficients.RewrittenSparseTests

/-! Simultaneous numerical and material sections for a preselected
countable library of old-line and paid-bank interventions. The square
rank bounds and the two-support kernel estimate use the same original
affine tuple on every mark, with a pointwise choice of active pattern. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.LargeSupport Incidence.OldClassification Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {D S O U A L B R J E H M T : Type*} [Fintype D] [Fintype S] [Fintype O] [Fintype U]
  [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Countable T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n p q v h : ℕ}

theorem ae_joint_rewritten_sparse_sections
    (C : ℕ) (hnL : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee C).choose ≤ n) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdim : 2*(4*(Δ+1)) ≤ n)
    (idx : FullJointCells O U A L B R J n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R) (f₀ : D ⊕ S → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ D ⊕ S)
    (act : T → S → Prop) (base : T → JointNumberSpace O U A L B R → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ j i, ContDiff ℝ ∞ (fun z : JointNumberSpace O U A L B R × ScalarJets D E => base j z.1 z.2 i))
    (ρ : T → S → M → ℝ) (hρ : ∀ j i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j i)) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)), smallNumericalRegisters (J := J) (10000*(Δ+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ j : T, ∀ c : atlas.centers,
      ∀ y ∈ rewriteOpen (I := I) (c : M) (act j) (ρ j),
        let read := fixedFirsts atlas coords f₀ (c : M) (act j) (base j (num u)) (ρ j) b names (t,y)
        let P := realSparseMaterialColumns ord (num u) read
        (∀ g : SparseStarMenu n v C Δ, ∀ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm →
          (∀ i k, k ∉ g.val i → Z i k = 0) → P*Z*P.transpose = 0 → Z.rank ≤ 2) ∧
        (∀ g : Fin v → Finset (Fin v), (∀ i, (g i).card ≤ Δ+1) → ∀ Z Y : Matrix (Fin v) (Fin v) ℝ,
          Z.IsSymm → Y.IsSymm → Z.rank ≤ 2 → Y.rank ≤ 2 → (∀ i k, k ∉ g i → Z i k = 0) →
          (∀ i k, k ∉ g i → Y i k = 0) →
          Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet Z ∪ columnSet Y)) ≤ 1) := by
  let C₀ := (sparseJointSplit h p).trans (num.prodCongr coords)
  let Test := (T × atlas.centers) × SparseStarMenu n v C Δ
  let V (j : T) (c : atlas.centers) := rewriteOpen (I := I) (c : M) (act j) (ρ j)
  let F (j : T) (c : atlas.centers) := affineRewriteRaw atlas C₀ f₀ (c : M) (act j) (base j) (ρ j)
  let out := (assemblePhysicalJet idx).comp (orderedFirstRead b names)
  let PJ (j : T) (c : atlas.centers) (z : (Fin (h+p) → ℝ) × E) :=
    jointFullMaterial idx ord (realCoefficientSlice q (out (F j c z)))
  let big (i : Test) := Prod.fst '' {z ∈ univ ×ˢ V i.1.1 i.1.2 |
    ∃ G : Matrix (Fin n) (Fin n) ℂ, G.rank = n ∧ ∃ Z : Matrix (Fin v) (Fin v) ℂ,
      Z.IsSymm ∧ 10000 < Z.rank ∧ (∀ a k, k ∉ i.2.val a → Z a k = 0) ∧
      (G*PJ i.1.1 i.1.2 z)*Z*(G*PJ i.1.1 i.1.2 z).transpose = 0}
  have hbig (i : Test) : volume (big i) = 0 :=
    rewritten_large_sparse_null C hnL (Nat.sub_le _ _) le_rfl idx ord o l s i.2.val Δ hΔ
      i.2.property.1 i.2.property.2 atlas C₀ f₀ hf (i.1.2 : M) (act i.1.1) (base i.1.1)
      (hb i.1.1) (ρ i.1.1) (hρ i.1.1) b names
  have joint := (measurePreserving_jointParameterCoordinates h p).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbig))
  have sec := Measure.ae_ae_of_ae_prod (p := fun z => jointParameterCoordinates h p z ∉ ⋃ i, big i) joint
  filter_upwards [sec] with u hlarge
  intro hw
  have hbase (j : T) (i : S) : ContDiff ℝ ∞ (fun x => base j (num u) x i) :=
    (hb j i).comp (contDiff_const.prodMk contDiff_id)
  let read (j : T) (c : atlas.centers) := fixedFirsts atlas coords f₀ (c : M) (act j) (base j (num u)) (ρ j) b names
  let P (j : T) (c : atlas.centers) (z : (Fin p → ℝ) × E) := realSparseMaterialColumns ord (num u) (read j c z)
  let small (i : Test) := Prod.fst '' {z ∈ univ ×ˢ V i.1.1 i.1.2 | ∃ Z : Matrix (Fin v) (Fin v) ℝ,
      Z.IsSymm ∧ Z ≠ 0 ∧ (∀ a k, k ∉ i.2.val a → Z a k = 0) ∧ 3 ≤ Z.rank ∧ Z.rank ≤ 10000 ∧
      (P i.1.1 i.1.2 z)*Z*(P i.1.1 i.1.2 z).transpose = 0}
  have hsmall (i : Test) : volume (small i) = 0 :=
    rewritten_bounded_sparse_null C hnS ord (num u) i.2.val Δ hΔ i.2.property.1 hw
      atlas coords f₀ hf (i.1.2 : M) (act i.1.1) (base i.1.1 (num u)) (hbase i.1.1)
      (ρ i.1.1) (hρ i.1.1) b names
  have hw₄ : smallNumericalRegisters (J := J) (4*(Δ+1)) (num u) := fun Z hz =>
    hw Z (hz.trans (Nat.mul_le_mul_right (Δ+1) (by decide : 4 ≤ 10000)))
  have pairs (s : T × atlas.centers) := ae_rewritten_union_kernel Δ ord (num u) hw₄ hdim atlas coords f₀ hf
    (s.2 : M) (act s.1) (base s.1 (num u)) (hbase s.1) (ρ s.1) (hρ s.1) b names
  filter_upwards [hlarge,measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hsmall),ae_all_iff.mpr pairs]
    with t hL hS hp
  intro j c y hy
  refine ⟨?_,hp (j,c) y hy⟩
  intro g Z hZ hg hz
  let e := algebraMap ℝ ℂ
  let z := jointParameterCoordinates h p (u,t)
  have he : C₀ z = (num u,coords t) := congrArg (num.prodCongr coords) (sparseJointSplit_pair u t)
  have hout : orderedFirstRead b names (F j c (z,y)) = (num u,read j c (t,y)) := by
    change orderedFirstRead b names (rewriteRead (act j) (base j) _ _
      ((C₀ z).1,affineGlobalChartJets atlas f₀ (extChartAt I (c : M)).symm ((C₀ z).2,y))) = _
    rw [he]
    rfl
  have heq : PJ j c (z,y) = (P j c (t,y)).map e := by
    change jointFullMaterial idx ord (realCoefficientSlice q (assemblePhysicalJet idx
      (orderedFirstRead b names (F j c (z,y))))) = _
    rw [hout,jointFullMaterial_eq_actualSparseColumns]
    exact (realSparseMaterialColumns_map _ _ _).symm
  have hz' : (P j c (t,y)).map e * Z.map e * ((P j c (t,y)).map e).transpose = 0 := by
    let P₀ := P j c (t,y)
    change P₀*Z*P₀.transpose=0 at hz
    change P₀.map e * Z.map e * (P₀.map e).transpose=0
    rw [show (P₀.map e).transpose=P₀.transpose.map e from rfl,←Matrix.map_mul,←Matrix.map_mul,hz,Matrix.map_zero _ (map_zero _)]
  have hs : (Z.map e).IsSymm := by ext a k; exact congrArg e (hZ.apply a k)
  have hbound : Z.rank ≤ 10000 := by
    by_contra! h
    apply hL (mem_iUnion.mpr ⟨((j,c),g),(z,y),⟨⟨mem_univ _,hy⟩,1,by simp,Z.map e,hs,
      h.trans_le (realMatrixRank_le_complexRank Z),fun a k hh => by simp [Matrix.map_apply,hg a k hh],?_⟩,rfl⟩)
    simpa only [Matrix.one_mul,heq] using hz'
  by_contra! h
  have hnz : Z ≠ 0 := by rintro rfl; simp at h
  exact hS (mem_iUnion.mpr ⟨((j,c),g),(t,y),⟨⟨mem_univ _,hy⟩,Z,hZ,hnz,hg,by omega,hbound,hz⟩,rfl⟩)

#print axioms ae_joint_rewritten_sparse_sections

end CriticalEmbedding.Coefficients.FlagStarRows
