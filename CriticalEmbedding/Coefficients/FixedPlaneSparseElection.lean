import CriticalEmbedding.Coefficients.FixedMetricCongruence
import CriticalEmbedding.Coefficients.RewrittenSparseTests

/-!
# The real rank-two exclusion on prescribed proper material planes

The test plane is chosen independently of the elected firsts. Its full
row rank makes restriction of each independent elementary first onto.
The bounded-rank sparse Gram incidence then applies in a=n−1 or n−2
coordinates while retaining the original material host dimension n.
All high ranks are removed by the common complex-plane election at the
same material and numerical parameters. Only a countable fixed library
is charged for the stronger real rank-two conclusion.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation Function Incidence Incidence.LargeSupport Manifold
open scoped BigOperators Classical ContDiff Topology AtlasParameterInstances

section Projection

variable {n a v p : ℕ} {D O U A L B R J X : Type*} [Fintype D] [Fintype O] [Fintype U] [Fintype A]
  [Fintype L] [Fintype B] [Fintype R] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def restrictNamedFirsts (D : Type*) [Fintype D] (H : Matrix (Fin a) (Fin n) ℝ) :
    (D → Fin n → ℝ) →L[ℝ] (D → Fin a → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
    ∑ k, H i k • ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj j))

theorem restrictNamedFirsts_apply (H : Matrix (Fin a) (Fin n) ℝ) (α : D → Fin n → ℝ) (j : D) :
    restrictNamedFirsts D H α j = H.mulVec (α j) := by
  funext i
  simp [restrictNamedFirsts,Matrix.mulVec,dotProduct,ContinuousLinearMap.sum_apply,smul_eq_mul]

theorem restrictNamedFirsts_onto (H : Matrix (Fin a) (Fin n) ℝ) (hH : H.rank = a) :
    Surjective (restrictNamedFirsts D H) := by
  have h := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (show H.rank = Fintype.card (Fin a) by simpa using hH)
  intro y
  choose α hα using fun j : D => h (y j)
  exact ⟨α,funext fun j => (restrictNamedFirsts_apply H α j).trans (hα j)⟩

theorem restrictRegisteredSample (H : Matrix (Fin a) (Fin n) ℝ) (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ) :
    realSparseMaterialColumns ord w (restrictNamedFirsts _ H α) = H*realSparseMaterialColumns ord w α := by
  let e := (Fintype.equivFin (RegisteredInputs L R U J)).symm
  have he : rawElementaryMatrix e (restrictNamedFirsts _ H α) = H*rawElementaryMatrix e α := by
    ext i j
    change restrictNamedFirsts _ H α (e j) i = _
    rw [restrictNamedFirsts_apply]
    rfl
  rw [← rawElementary_physicalColumns e ord w,he,Matrix.mul_assoc,rawElementary_physicalColumns]

/-- At fixed numerical weights satisfying the small-register minors,
3 through 10000 are excluded on a prescribed real restriction, using
the actual rank-pivot stars and the genuine elementary first directions. -/
theorem fixedPlaneBoundedSparse_projection_null (C : ℕ) (hn : (absoluteBoundedSparseGramFee C).choose ≤ n)
    (H : Matrix (Fin a) (Fin n) ℝ) (hH : H.rank = a) (ha : n-2 ≤ a)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1)) (star : Fin v → Finset (Fin v)) (hdeg : ∀ i, (star i).card ≤ Δ+1)
    (hw : smallNumericalRegisters (J := J) (10000*(Δ+1)) w)
    (V : Set X) (hV : IsOpen V) (F : (Fin p → ℝ) × X → RegisteredInputs L R U J → Fin n → ℝ)
    (hs : ContDiffOn ℝ ∞ F (univ ×ˢ V)) (hl : ∀ t x, x ∈ V → Surjective (fderiv ℝ (fun u => F (u,x)) t))
    (hX : Module.finrank ℝ X ≤ n+n/20+C*(Nat.sqrt n+1)) :
    let P := fun z => H*realSparseMaterialColumns ord w (F z)
    volume (Prod.fst '' {z ∈ univ ×ˢ V | ∃ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm ∧ D ≠ 0 ∧
      (∀ i j, j ∉ star i → D i j = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧ P z*D*(P z).transpose = 0}) = 0 := by
  let L₀ := restrictNamedFirsts (RegisteredInputs L R U J) H
  let X₀ := L₀ ∘ F
  let T := FlagStarRows.sparseFrame (n := a) ord w
  have hX₀ : ContDiffOn ℝ ∞ X₀ (univ ×ˢ V) := L₀.contDiff.comp_contDiffOn hs
  have hnull : volume (Prod.fst '' {z ∈ univ ×ˢ V | ∃ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ star i → D i j = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧
      Matrix.of (T (X₀ z))*D*(Matrix.of (T (X₀ z))).transpose = 0}) = 0 := by
    apply boundedRealSparseGram_projection_null C n hn ha Δ hΔ hX star hdeg (univ ×ˢ V) (isOpen_univ.prod hV)
      (T ∘ X₀) (T.contDiff.comp_contDiffOn hX₀)
    intro r _ hr i z u hp y hy
    let used := (Finset.univ.biUnion fun k => star (i k)).map ord.toEmbedding
    have hsize : used.card ≤ 10000*(Δ+1) :=
      (sparseStarUnion_card star i ord Δ hdeg).trans (Nat.mul_le_mul_right _ hr)
    obtain ⟨ho,hl',hr'⟩ := hw used hsize
    have hd := (hs.contDiffAt ((isOpen_univ.prod hV).mem_nhds hy)).differentiableAt (by simp)
    have hF : DifferentiableAt ℝ (fun t => F (t,y.2)) y.1 :=
      hd.comp y.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2).differentiableAt
    have hdiff : DifferentiableAt ℝ (fun t => X₀ (t,y.2)) y.1 := L₀.differentiableAt.comp y.1 hF
    have honto : Surjective (fderiv ℝ (fun t => X₀ (t,y.2)) y.1) := by
      rw [show fderiv ℝ (fun t => X₀ (t,y.2)) y.1 = _ from (L₀.hasFDerivAt.comp y.1 hF.hasFDerivAt).fderiv]
      exact (restrictNamedFirsts_onto (D := RegisteredInputs L R U J) H hH).comp (hl y.1 y.2 hy.2)
    let G := effectiveSampleRead (a := a) (sparseWitnessRows star i z u)
    have he (t : Fin p → ℝ) : T (X₀ (t,y.2)) = fun k j => registerSynthesis
        (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j)))) (fun i j => w (.inr (.inr (.inl (i,j)))))
        (fun i j => w (.inr (.inr (.inr (.inl (i,j)))))) (fun i j => w (.inr (.inr (.inr (.inr (i,j))))))
        (X₀ (t,y.2)) (ord j) k := by
      funext k j
      exact congrFun (congrFun (registeredSampleMap_apply _ _ _ _ _ (X₀ (t,y.2))) (ord j)) k
    change Surjective (fderiv ℝ (fun t => G (T (X₀ (t,y.2)))) y.1)
    simp_rw [he]
    exact registeredSparseFrame_submersive star i z u ord _ _ _ _ _ _ y.1 hdiff honto hp ho hl' hr'
  apply measure_mono_null _ hnull
  rintro _ ⟨z,⟨hz,D,hD,hnz,hsupp,hr,hmax,hzero⟩,rfl⟩
  refine ⟨z,⟨hz,D,hD,hnz,hsupp,hr,hmax,?_⟩,rfl⟩
  change realSparseMaterialColumns ord w (restrictNamedFirsts _ H (F z))*D*
    (realSparseMaterialColumns ord w (restrictNamedFirsts _ H (F z))).transpose = 0
  rwa [restrictRegisteredSample]

/-- The surviving high-real ranks on a fixed real plane would also be
high complex ranks on that very plane. This comparison is only made
after both exclusions refer to the same material values. -/
theorem fixedPlaneRankTwo_of_commonExclusions (star : Fin v → Finset (Fin v))
    (P : Matrix (Fin n) (Fin v) ℝ) (H : Matrix (Fin a) (Fin n) ℝ) (hH : H.rank = a) (ha : n-2 ≤ a)
    (hc : realTwoComplexSixteen star P)
    (hs : ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → D ≠ 0 → (∀ i j, j ∉ star i → D i j = 0) →
      3 ≤ D.rank → D.rank ≤ 10000 → (H*P)*D*(H*P).transpose ≠ 0) :
    ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → (∀ i j, j ∉ star i → D i j = 0) →
      (H*P)*D*(H*P).transpose = 0 → D.rank ≤ 2 := by
  intro D hD hsupport hzero
  by_contra! hr
  have hD₀ : D ≠ 0 := by rintro rfl; simp at hr
  let φ := algebraMap ℝ ℂ
  have hHc : (H.map φ).rank = a := (complexifyFullRowRank H (hH.trans (Fintype.card_fin _).symm)).trans (Fintype.card_fin _)
  have hs₀ : (D.map φ).IsSymm := by
    ext i j
    exact congrArg φ (hD.apply i j)
  have hsup (i j : Fin v) (hh : j ∉ star i) : D.map φ i j = 0 := by
    simp only [Matrix.map_apply,hsupport i j hh,map_zero]
  have hzero' := congrArg (fun M : Matrix (Fin a) (Fin a) ℝ => M.map φ) hzero
  have hzeroC : ((H.map φ)*(P.map φ))*(D.map φ)*((H.map φ)*(P.map φ)).transpose = 0 := by
    have tr : (H*P).transpose.map φ=((H*P).map φ).transpose := rfl
    simpa only [tr,Matrix.map_mul,Matrix.map_zero _ (map_zero _)] using hzero'
  have h₁₆ := hc.2 a ha (H.map φ) hHc (D.map φ) hs₀ hsup hzeroC
  have hsmall := (realMatrixRank_le_complexRank D).trans h₁₆
  exact hs D hD hD₀ hsupport (by omega) (by omega) hzero

end Projection

section CommonLibrary

variable {O U A L B R J N E H M K : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Countable K]
  {n a v h d p q : ℕ}

/-- Extend the existing common numerical election on all graphs by the
proper real-plane tests, without replacing the previously elected
weights or the conull event for the complex conclusions. -/
theorem electFixedPlaneSparseLibrary (C : ℕ)
    (hn : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
    (joint : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (planes : K → Matrix (Fin a) (Fin n) ℝ) (hplanes : ∀ k, (planes k).rank = a) (ha : n-2 ≤ a)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R))
    (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, smallNumericalRegisters (J := J) (10000*(Δ+1)) w ∧
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (center : atlas.centers) x,
        x ∈ (extChartAt I (center : M)).target →
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding
          (center : M) (coords t,x)
        let P := realSparseMaterialColumns ord w α
        ∀ g : SparseStarMenu n v C Δ, realTwoComplexSixteen g.val P ∧
          ∀ k : K, ∀ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm → (∀ i j, j ∉ g.val i → Z i j = 0) →
            ((planes k)*P)*Z*((planes k)*P).transpose = 0 → Z.rank ≤ 2 := by
  obtain ⟨w,hw,hreg,hbase⟩ := electCommonSparseSupportMenu C hn joint idx ord o l s Δ hΔ atlas coords
    num f₀ hf b names V hV hne
  let Z := (Fin p → ℝ) × E
  let W := fun c : atlas.centers => (extChartAt I (c : M)).target
  let T₀ := (Equiv.refl (Fin n)).toEmbedding
  let first := fun c : atlas.centers => affineRestrictedElementaryReadings atlas f₀ b names T₀ (c : M)
  let read := fun (c : atlas.centers) (z : Z) => first c (coords z.1,z.2)
  let P := fun (k : K) (c : atlas.centers) (z : Z) => planes k*realSparseMaterialColumns ord w (read c z)
  let Test := (K × atlas.centers) × SparseStarMenu n v C Δ
  let bad := fun i : Test => Prod.fst '' {z ∈ univ ×ˢ W i.1.2 | ∃ D : Matrix (Fin v) (Fin v) ℝ,
    D.IsSymm ∧ D ≠ 0 ∧ (∀ j l, l ∉ i.2.val j → D j l = 0) ∧ 3 ≤ D.rank ∧ D.rank ≤ 10000 ∧
      P i.1.1 i.1.2 z*D*(P i.1.1 i.1.2 z).transpose = 0}
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hnul (i : Test) : volume (bad i) = 0 := by
    let c := i.1.2
    have h := affineRestrictedElementaryReadings_regular atlas f₀ hf b names T₀ (c : M)
    have hW := isOpen_extChartAt_target (I := I) (c : M)
    let π := fun z : Z => (coords z.1,z.2)
    have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hread : ContDiffOn ℝ ∞ (read c) (univ ×ˢ W c) := h.1.comp hπ.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩)
    apply fixedPlaneBoundedSparse_projection_null C ((le_max_right _ _).trans hn)
      (planes i.1.1) (hplanes i.1.1) ha ord w Δ hΔ i.2.val i.2.property.1 hreg (W c) hW (read c) hread
    · intro t x hx
      have hd := (h.1.contDiffAt ((isOpen_univ.prod hW).mem_nhds
        (show (coords t,x) ∈ univ ×ˢ W c from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
      have hslice := hd.comp (coords t) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords t) x).differentiableAt
      have he := (hslice.hasFDerivAt.comp t coords.toContinuousLinearMap.hasFDerivAt).fderiv
      rw [show fderiv ℝ (fun u => read c (u,x)) t = _ from he]
      exact (h.2 (coords t) x hx).comp coords.surjective
    · rw [hE]
      omega
  refine ⟨w,hw,hreg,?_⟩
  filter_upwards [hbase,measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hnul)] with t ht hb
  intro c x hx
  dsimp only
  intro g
  have hcomplex := ht c x hx g
  refine ⟨hcomplex,?_⟩
  intro k
  apply fixedPlaneRankTwo_of_commonExclusions g.val _ (planes k) (hplanes k) ha hcomplex
  intro D hD hnz hsupp hr hmax hzero
  exact hb (mem_iUnion.mpr ⟨((k,c),g),(t,x),⟨⟨mem_univ _,hx⟩,D,hD,hnz,hsupp,hr,hmax,hzero⟩,rfl⟩)

end CommonLibrary

section FixedPlanePublic

variable {a n v q k : ℕ}

/-- The public-block interface is consumed at the actual proper
restriction. The only extra diagonals charged to the menu are those
whose named unrelated coefficient is nonzero in this combination. -/
theorem fixedPlaneRankExclusion_of_projectedGraphTests (C : ℕ) (P : Matrix (Fin a) (Fin v) ℝ)
    (hall : ∀ g : SparseStarMenu n v (C+3) (C*(Nat.sqrt n+1)+1), ∀ D : Matrix (Fin v) (Fin v) ℝ,
      D.IsSymm → (∀ i j, j ∉ g.val i → D i j = 0) → P*D*P.transpose = 0 → D.rank ≤ 2)
    (base : Fin v → Finset (Fin v)) (hdeg : ∀ i, (base i).card ≤ C*(Nat.sqrt n+1)+1)
    (htotal : (∑ i : Fin v, (base i).card) ≤ C*n*(Nat.sqrt n+1)) (unrelated : Finset (Fin q))
    (owner : Fin q → Fin v) (rows : Fin q → Matrix (Fin v) (Fin v) ℝ)
    (blocks : Fin k → Matrix (Fin v) (Fin v) ℝ) (hrows : ∀ i, (rows i).IsSymm) (hbs : ∀ i, (blocks i).IsSymm)
    (hspecial : ∀ j ∉ unrelated, ∀ i l, l ∉ base i → rows j i l = 0)
    (hdiag : ∀ j ∈ unrelated, ∀ i l, i ≠ owner j ∨ l ≠ owner j → rows j i l = 0)
    (hblocks : ∀ j i l, l ∉ base i → blocks j i l = 0) :
    FixedPlaneRankExclusion n P rows blocks unrelated := by
  have sym {s : ℕ} (F : Fin s → Matrix (Fin v) (Fin v) ℝ) (hF : ∀ j, (F j).IsSymm) (u : Fin s → ℝ) :
      (combination F u).IsSymm := by
    ext i j
    change (∑ l : Fin s, u l • F l) j i = (∑ l : Fin s, u l • F l) i j
    simp only [Matrix.sum_apply,Matrix.smul_apply]
    exact Finset.sum_congr rfl fun l _ => congrArg (fun x : ℝ => u l • x) ((hF l).apply i j)
  intro u t hcount hzero
  let T := (unrelated.filter fun j => u j ≠ 0).image owner
  have h := combination_supported_on_its_named_diagonals base unrelated owner rows blocks hspecial hdiag hblocks u t
  let g : SparseStarMenu n v (C+3) (C*(Nat.sqrt n+1)+1) := ⟨includeIsolatedDiagonals base T,
    shortSupport_star_in_menu C base T hdeg htotal (h.1.trans hcount)⟩
  exact hall g _ ((sym rows hrows u).add (sym blocks hbs t)) h.2 hzero

end FixedPlanePublic

section NamedElection

variable {O U A L B R J N E H M K : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Countable K]
  {n a v h d p q : ℕ}

/-- The original fixed-plane Incidence interface for the common material
field, including arbitrary public-block weights. Names and permitted
blocks can be specified after the perturbation. The restriction is
taken in the given chart on the prescribed proper real plane. -/
theorem electNamedFixedPlaneRankExclusion (C : ℕ)
    (hn : max (sparseCommonTail (C+3)) (absoluteBoundedSparseGramFee (C+3)).choose ≤ n)
    (joint : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R)
    (planes : K → Matrix (Fin a) (Fin n) ℝ) (hplanes : ∀ k, (planes k).rank = a) (ha : n-2 ≤ a)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R))
    (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (center : atlas.centers) x,
      x ∈ (extChartAt I (center : M)).target →
      let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding
        (center : M) (coords t,x)
      let P := realSparseMaterialColumns ord w α
      ∀ k : K, ∀ (s₀ m₀ : ℕ) (base : Fin v → Finset (Fin v)), (∀ i, (base i).card ≤ C*(Nat.sqrt n+1)+1) →
        (∑ i, (base i).card) ≤ C*n*(Nat.sqrt n+1) → ∀ (unrelated : Finset (Fin s₀)) (owner : Fin s₀ → Fin v)
        (rows : Fin s₀ → Matrix (Fin v) (Fin v) ℝ) (blocks : Fin m₀ → Matrix (Fin v) (Fin v) ℝ),
        (∀ j, (rows j).IsSymm) → (∀ j, (blocks j).IsSymm) →
        (∀ j ∉ unrelated, ∀ i l, l ∉ base i → rows j i l = 0) →
        (∀ j ∈ unrelated, ∀ i l, i ≠ owner j ∨ l ≠ owner j → rows j i l = 0) →
        (∀ j i l, l ∉ base i → blocks j i l = 0) →
          FixedPlaneRankExclusion n (planes k*P) rows blocks unrelated := by
  let Δ := C*(Nat.sqrt n+1)+1
  have hΔ : Δ ≤ (C+3)*(Nat.sqrt n+1) := by dsimp [Δ]; nlinarith
  obtain ⟨w,hw,_,hall⟩ := electFixedPlaneSparseLibrary (C+3) hn joint idx ord o l s Δ hΔ planes hplanes ha
    atlas coords num f₀ hf b names V hV hne
  refine ⟨w,hw,?_⟩
  filter_upwards [hall] with t ht
  intro center x hx
  dsimp only
  intro k s₀ m₀ base hdeg htotal unrelated owner rows blocks hrows hblocks hspecial hdiag hpub
  exact fixedPlaneRankExclusion_of_projectedGraphTests C _ (fun g => (ht center x hx g).2 k)
    base hdeg htotal unrelated owner rows blocks hrows hblocks hspecial hdiag hpub

end NamedElection

namespace FlagStarRows

section Rewritten

variable {D S O U A L B R J E H M F K : Type*} [Fintype D] [Fintype S] [Fintype O] [Fintype U]
  [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Countable F] [Countable K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n p q v h a : ℕ}

/-- All graph tests on countably many prescribed real planes, on the
actual one-mark firsts, for a common numerical section and a common
raw section. Large formal rank is charged on the joint parameters;
the bounded stratum is charged on the fixed-numerical raw slice. -/
theorem ae_rewrittenFixedPlaneRankTwo
    (C : ℕ) (hnL : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee C).choose ≤ n) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (planes : K → Matrix (Fin a) (Fin n) ℝ) (hplanes : ∀ k, (planes k).rank = a) (ha : n-2 ≤ a) (han : a ≤ n)
    (idx : FullJointCells O U A L B R J n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R) (f₀ : D ⊕ S → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ D ⊕ S)
    (act : F → S → Prop) (base : F → JointNumberSpace O U A L B R → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ j i, ContDiff ℝ ∞ (fun z : JointNumberSpace O U A L B R × ScalarJets D E => base j z.1 z.2 i))
    (ρ : F → S → M → ℝ) (hρ : ∀ j i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j i)) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)), smallNumericalRegisters (J := J) (10000*(Δ+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ j : F, ∀ c : atlas.centers,
      ∀ y ∈ rewriteOpen (I := I) (c : M) (act j) (ρ j), ∀ k : K,
        let read := fixedFirsts atlas coords f₀ (c : M) (act j) (base j (num u)) (ρ j) b names (t,y)
        let P := planes k*realSparseMaterialColumns ord (num u) read
        ∀ g : SparseStarMenu n v C Δ, ∀ Z : Matrix (Fin v) (Fin v) ℝ, Z.IsSymm →
          (∀ i j, j ∉ g.val i → Z i j = 0) → P*Z*P.transpose = 0 → Z.rank ≤ 2 := by
  let C₀ := (sparseJointSplit h p).trans (num.prodCongr coords)
  let Test := (F × atlas.centers) × SparseStarMenu n v C Δ
  let V (j : F) (c : atlas.centers) := rewriteOpen (I := I) (c : M) (act j) (ρ j)
  let readJoint (j : F) (c : atlas.centers) := affineRewriteRaw atlas C₀ f₀ (c : M) (act j) (base j) (ρ j)
  let out := (assemblePhysicalJet idx).comp (orderedFirstRead b names)
  let PJ (j : F) (c : atlas.centers) (z : (Fin (h+p) → ℝ) × E) :=
    jointFullMaterial idx ord (realCoefficientSlice q (out (readJoint j c z)))
  let big (i : Test) := Prod.fst '' {z ∈ univ ×ˢ V i.1.1 i.1.2 |
    ∃ G : Matrix (Fin a) (Fin n) ℂ, G.rank = a ∧ ∃ Z : Matrix (Fin v) (Fin v) ℂ,
      Z.IsSymm ∧ 10000 < Z.rank ∧ (∀ s t, t ∉ i.2.val s → Z s t = 0) ∧
      (G*PJ i.1.1 i.1.2 z)*Z*(G*PJ i.1.1 i.1.2 z).transpose = 0}
  have hbig (i : Test) : volume (big i) = 0 :=
    rewritten_large_sparse_null C hnL ha han idx ord o l s i.2.val Δ hΔ i.2.property.1 i.2.property.2
      atlas C₀ f₀ hf (i.1.2 : M) (act i.1.1) (base i.1.1) (hb i.1.1) (ρ i.1.1) (hρ i.1.1) b names
  have joint := (measurePreserving_jointParameterCoordinates h p).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbig))
  have sectionGood := Measure.ae_ae_of_ae_prod (p := fun z => jointParameterCoordinates h p z ∉ ⋃ i, big i) joint
  filter_upwards [sectionGood] with u hlarge
  intro hw
  let read (j : F) (c : atlas.centers) := fixedFirsts atlas coords f₀ (c : M) (act j) (base j (num u)) (ρ j) b names
  let P (j : F) (c : atlas.centers) (z : (Fin p → ℝ) × E) := realSparseMaterialColumns ord (num u) (read j c z)
  let small (k : K) (i : Test) := Prod.fst '' {z ∈ univ ×ˢ V i.1.1 i.1.2 | ∃ Z : Matrix (Fin v) (Fin v) ℝ,
    Z.IsSymm ∧ Z ≠ 0 ∧ (∀ j l, l ∉ i.2.val j → Z j l = 0) ∧ 3 ≤ Z.rank ∧ Z.rank ≤ 10000 ∧
      (planes k*P i.1.1 i.1.2 z)*Z*(planes k*P i.1.1 i.1.2 z).transpose = 0}
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have hsmall (k : K) (i : Test) : volume (small k i) = 0 := by
    have hbase (j : S) : ContDiff ℝ ∞ (fun x => base i.1.1 (num u) x j) :=
      (hb i.1.1 j).comp (contDiff_const.prodMk contDiff_id)
    have hread := fixedFirsts_regular atlas coords f₀ hf (i.1.2 : M) (act i.1.1) (base i.1.1 (num u))
      hbase (ρ i.1.1) (hρ i.1.1) b names
    exact fixedPlaneBoundedSparse_projection_null C hnS (planes k) (hplanes k) ha ord (num u) Δ hΔ i.2.val
      i.2.property.1 hw (V i.1.1 i.1.2) hread.1 (read i.1.1 i.1.2) hread.2.1 hread.2.2 (by omega)
  have hsmallAE := measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null fun k => measure_iUnion_null (hsmall k))
  filter_upwards [hlarge,hsmallAE] with t hL hS
  intro j c x hx k
  dsimp only
  intro g Z hZ hgraph hzero
  let z := jointParameterCoordinates h p (u,t)
  let φ := algebraMap ℝ ℂ
  have hc : C₀ z = (num u,coords t) := congrArg (num.prodCongr coords) (sparseJointSplit_pair u t)
  have hout : orderedFirstRead b names (readJoint j c (z,x)) = (num u,read j c (t,x)) := by
    change orderedFirstRead b names (rewriteRead (act j) (base j) _ _
      ((C₀ z).1,affineGlobalChartJets atlas f₀ (extChartAt I (c : M)).symm ((C₀ z).2,x))) = _
    rw [hc]
    rfl
  have hP : PJ j c (z,x) = (P j c (t,x)).map φ := by
    change jointFullMaterial idx ord (realCoefficientSlice q (assemblePhysicalJet idx
      (orderedFirstRead b names (readJoint j c (z,x))))) = _
    rw [hout,jointFullMaterial_eq_actualSparseColumns]
    exact (realSparseMaterialColumns_map _ _ _).symm
  have hG : ((planes k).map φ).rank = a := (complexifyFullRowRank (planes k) ((hplanes k).trans (Fintype.card_fin _).symm)).trans (Fintype.card_fin _)
  have hsym : (Z.map φ).IsSymm := by ext i l; exact congrArg φ (hZ.apply i l)
  have realZero : ((planes k)*P j c (t,x))*Z*((planes k)*P j c (t,x)).transpose=0 := hzero
  let V := (planes k)*P j c (t,x)
  have hz : V.map φ * Z.map φ * (V.map φ).transpose=0 := by
    change V.map φ * Z.map φ * V.transpose.map φ=0
    rw [← Matrix.map_mul,← Matrix.map_mul,show V*Z*V.transpose=0 from realZero,Matrix.map_zero _ (map_zero _)]
  have hmax : Z.rank ≤ 10000 := by
    by_contra! h₂
    apply hL (mem_iUnion.mpr ⟨((j,c),g),(z,x),⟨⟨mem_univ _,hx⟩,(planes k).map φ,hG,Z.map φ,hsym,
      h₂.trans_le (realMatrixRank_le_complexRank Z),fun i b hh => by simp [Matrix.map_apply,hgraph i b hh],?_⟩,rfl⟩)
    rw [hP]
    simpa only [V,Matrix.map_mul] using hz
  by_contra! hr
  have hne : Z ≠ 0 := by rintro rfl; simp at hr
  exact hS (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨((j,c),g),(t,x),⟨⟨mem_univ _,hx⟩,Z,hZ,hne,hgraph,
    by omega,hmax,hzero⟩,rfl⟩⟩)

end Rewritten

end FlagStarRows

end CriticalEmbedding.Coefficients
