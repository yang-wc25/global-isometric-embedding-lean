import CriticalEmbedding.Coefficients.CommonSparseSupports
import CriticalEmbedding.Coefficients.Continuation.OldPlanePayments
import CriticalEmbedding.Coefficients.Continuation.NumericalRescaling
import Mathlib.Topology.ShrinkingLemma

/-!
# A numerical window on the full space of sparse material relations

The finite graph determines a fixed complex vector space of all formal
symmetric stresses supported by its stars. Its sampling kernel contains
the image of every injectively synthesized list of named stresses on
that graph. A uniform bound on this whole kernel is open over the
compact material manifold and every near-full complex plane. Thus the
normalized numerical coordinates can be replaced by integer arrays
with positive common scales.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Function Matrix Set MeasureTheory Manifold Continuation CriticalEmbedding.Incidence
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n v a m : ℕ}

/-- Use every formal stress on the graph at once. -/
def graphStressSpace (g : Fin v → Finset (Fin v)) : Submodule ℂ (Matrix (Fin v) (Fin v) ℂ) where
  carrier := {D | D.IsSymm ∧ ∀ i j, j ∉ g i → D i j = 0}
  zero_mem' := ⟨by ext; rfl,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro D F ⟨hd,hs⟩ ⟨hf,ht⟩
    exact ⟨hd.add hf,fun i j h => by simp [Matrix.add_apply,hs i j h,ht i j h]⟩
  smul_mem' := by
    rintro c D ⟨hd,hs⟩
    refine ⟨?_,fun i j h => by simp [Matrix.smul_apply,hs i j h]⟩
    ext i j
    exact congrArg (fun x : ℂ => c*x) (hd.apply i j)

abbrev graphStressDimension (g : Fin v → Finset (Fin v)) := Module.finrank ℂ (graphStressSpace g)

/-- Coordinates on the actual graph vector space, keeping empty or
asymmetric stars without a choice of unsupported entries. -/
def graphStressDecode (g : Fin v → Finset (Fin v)) :
    (Fin (graphStressDimension g) → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ :=
  (graphStressSpace g).subtype.comp ((Module.finBasis ℂ (graphStressSpace g)).equivFun.symm.toLinearMap)

theorem graphStressDecode_injective (g : Fin v → Finset (Fin v)) :
    Injective (graphStressDecode g) :=
  Subtype.val_injective.comp (Module.finBasis ℂ (graphStressSpace g)).equivFun.symm.injective

theorem graphStressDecode_mem (g : Fin v → Finset (Fin v)) (u : Fin (graphStressDimension g) → ℂ) :
    graphStressDecode g u ∈ graphStressSpace g :=
  ((Module.finBasis ℂ (graphStressSpace g)).equivFun.symm u).property

def sampledGraphNullity (g : Fin v → Finset (Fin v)) (P : Matrix (Fin a) (Fin v) ℂ) :=
  Module.finrank ℂ (materialCoefficientTable P (graphStressDecode g)).mulVecLin.ker

/-- One bound on the universal graph is inherited by each actual named
table, including arbitrary sums of the permitted public blocks. -/
theorem namedNullity_le_sampledGraphNullity (g : Fin v → Finset (Fin v)) (P : Matrix (Fin a) (Fin v) ℂ)
    (F : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin v) (Fin v) ℂ) (hF : Injective F)
    (hS : ∀ u, F u ∈ graphStressSpace g) :
    Module.finrank ℂ (materialCoefficientTable P F).mulVecLin.ker ≤ sampledGraphNullity g P := by
  let e := (Module.finBasis ℂ (graphStressSpace g)).equivFun
  let encode := e.toLinearMap.comp (F.codRestrict (graphStressSpace g) hS)
  have he (u) : graphStressDecode g (encode u) = F u := by
    change (e.symm (e (⟨F u,hS u⟩ : graphStressSpace g))).val = F u
    rw [e.symm_apply_apply]
  let K := (materialCoefficientTable P F).mulVecLin.ker
  let G := (materialCoefficientTable P (graphStressDecode g)).mulVecLin.ker
  let φ := (encode.comp K.subtype).codRestrict G (fun u => by
    apply (materialCoefficientTable_mem_kernel _ _ _).mpr
    rw [show graphStressDecode g ((encode.comp K.subtype) u) = F u.val from he _]
    exact (materialCoefficientTable_mem_kernel _ _ _).mp u.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := φ)
  intro u v huv
  apply Subtype.ext
  apply hF
  exact (he u.val).symm.trans ((congrArg (graphStressDecode g) (congrArg Subtype.val huv)).trans (he v.val))

section Atlas

variable {O U A L B R J N E H M : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [CompactSpace M]
  {p h q d : ℕ}

/-- A finite atlas has a compact core in each of its chart domains,
and these closed cores still cover the whole manifold. -/
theorem compactSparseAtlasCores (atlas : FiniteJetAtlas I M) :
    ∃ K : atlas.centers → Set M, (∀ c, IsCompact (K c)) ∧
      (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧ ∀ x, ∃ c, x ∈ K c := by
  let U (c : atlas.centers) := (extChartAt I (c : M)).source
  have cover : ⋃ c, U c = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨c,hx,_⟩ := atlas.covers x
    exact mem_iUnion.mpr ⟨c,hx⟩
  obtain ⟨K,hKC,hclosed,hsub⟩ := exists_iUnion_eq_closed_subset
    (u := U) (fun c => isOpen_extChartAt_source (I := I) (c : M)) (fun _ => Set.toFinite _) cover
  exact ⟨K,fun c => (hclosed c).isCompact,hsub,fun x => mem_iUnion.mp (hKC.ge (mem_univ x))⟩

private def namedSparseEntry (w : JointNumberSpace O U A L B R)
    (α : RegisteredInputs L R U J → Fin n → ℝ) (k : Fin n) : RegisteredNames O A B J → ℂ
  | .inl i => ((∑ t : L, (w (.inl (i,t)) : ℂ) * (α (.inl t) k : ℂ)) +
      ∑ t : R, (w (.inr (.inl (i,t))) : ℂ) * (α (.inr (.inl t)) k : ℂ)) +
      ∑ t : U, (w (.inr (.inr (.inl (i,t)))) : ℂ) * (α (.inr (.inr (.inl t))) k : ℂ)
  | .inr (.inl i) => ∑ t : L, (w (.inr (.inr (.inr (.inl (i,t))))) : ℂ) * (α (.inl t) k : ℂ)
  | .inr (.inr (.inl i)) => ∑ t : R, (w (.inr (.inr (.inr (.inr (i,t))))) : ℂ) * (α (.inr (.inl t)) k : ℂ)
  | .inr (.inr (.inr i)) => α (.inr (.inr (.inr i))) k

private theorem actualSparseColumns_entry (ord : Fin v ≃ RegisteredNames O A B J)
    (w : JointNumberSpace O U A L B R) (α : RegisteredInputs L R U J → Fin n → ℝ)
    (k : Fin n) (j : Fin v) : actualSparseColumns ord w α k j = namedSparseEntry w α k (ord j) := by
  unfold actualSparseColumns
  simp only [Matrix.of_apply]
  rcases ord j with i | (i | (i | i)) <;> rfl

/-- Entrywise continuity of the real numerical matrices and original
firsts in the complexified material frame. -/
theorem continuous_actualSparseColumns (ord : Fin v ≃ RegisteredNames O A B J) :
    Continuous (fun z : JointNumberSpace O U A L B R × (RegisteredInputs L R U J → Fin n → ℝ) =>
      actualSparseColumns ord z.1 z.2) := by
  let Y := JointNumberSpace O U A L B R × (RegisteredInputs L R U J → Fin n → ℝ)
  have hw (j : JointNumericalCells O U A L B R) : Continuous (fun z : Y => (z.1 j : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst)
  have ha (j : RegisteredInputs L R U J) (k : Fin n) : Continuous (fun z : Y => (z.2 j k : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply k).comp ((continuous_apply j).comp continuous_snd))
  apply continuous_pi
  intro k
  apply continuous_pi
  intro j
  simp only [actualSparseColumns_entry]
  rcases ord j with i | (i | (i | i))
  · exact ((continuous_finsetSum _ (fun t _ => (hw _).mul (ha (.inl t) k))).add
      (continuous_finsetSum _ (fun t _ => (hw _).mul (ha (.inr (.inl t)) k)))).add
      (continuous_finsetSum _ (fun t _ => (hw _).mul (ha (.inr (.inr (.inl t))) k)))
  · exact continuous_finsetSum _ (fun t _ => (hw _).mul (ha (.inl t) k))
  · exact continuous_finsetSum _ (fun t _ => (hw _).mul (ha (.inr (.inl t)) k))
  · exact ha (.inr (.inr (.inr i))) k

private theorem finiteSparseGraphWindow {P X : Type*} [PseudoMetricSpace P] [TopologicalSpace X] [CompactSpace X]
    (C Δ : ℕ) (w₀ : P) (A₀ : P × X → Matrix (Fin n) (Fin v) ℂ) (hA : Continuous A₀)
    (seed : ∀ x : X, ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2,
      ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank=a →
        ∀ D : Matrix (Fin v) (Fin v) ℂ,D∈graphStressSpace g.val →
          (H₀*A₀ (w₀,x))*D*(H₀*A₀ (w₀,x)).transpose=0 → D.rank≤16) :
    ∃ W : Set P,IsOpen W ∧ w₀∈W ∧ ∀ w∈W,∀ x : X,∀ g : SparseStarMenu n v C Δ,∀ a ≥ n-2,
      ∀ H₀ : Matrix (Fin a) (Fin n) ℂ,H₀.rank=a → sampledGraphNullity g.val (H₀*A₀ (w,x))≤16*(Δ+1) := by
  let T := SparseStarMenu n v C Δ × {i : Fin (n+1) // n-2 ≤ i.val}
  have each (j : T) : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.closedBall w₀ δ, ∀ x : X,
      ∀ H₀ : Matrix (Fin j.2.val.val) (Fin n) ℂ, H₀.rank = j.2.val.val →
        sampledGraphNullity j.1.val (H₀*A₀ (w,x)) ≤ 16*(Δ+1) := by
    let g := j.1.val
    let F := graphStressDecode g
    have hh := compactAllPlanes_sparseRelationWindow (a := j.2.val.val) (m := graphStressDimension g)
      (univ : Set X) isCompact_univ w₀ A₀ hA (fun _ => F) (fun _ => continuous_const) g Δ j.1.property.1
      (fun _ _ => graphStressDecode_injective g) (fun _ _ u => (graphStressDecode_mem g u).1)
      (fun _ _ u => (graphStressDecode_mem g u).2) (fun x _ H hr D hs ht =>
        seed x j.1 _ j.2.property H hr D ⟨hs,ht⟩)
    obtain ⟨δ,hδ,hwindow⟩ := hh
    exact ⟨δ,hδ,fun w hw x => hwindow w hw x (mem_univ _)⟩
  choose δ hδ hball using each
  let W := ⋂ j : T, Metric.ball w₀ (δ j)
  refine ⟨W,isOpen_iInter_of_finite (fun _ => Metric.isOpen_ball),
    mem_iInter.mpr (fun j => Metric.mem_ball_self (hδ j)),?_⟩
  intro w hw x g a ha H hr
  have dim : a≤n := by simpa [hr] using H.rank_le_card_width
  let j : T := (g,⟨⟨a,by omega⟩,ha⟩)
  exact hball j w (Metric.ball_subset_closedBall (mem_iInter.mp hw j)) x H hr

private theorem sparseRank_of_real_columns (g : Fin v → Finset (Fin v))
    (P : Matrix (Fin n) (Fin v) ℝ) (Q : Matrix (Fin n) (Fin v) ℂ)
    (complexify : P.map (algebraMap ℝ ℂ) = Q) (seed : realTwoComplexSixteen g P)
    (a : ℕ) (ha : n-2 ≤ a) (H : Matrix (Fin a) (Fin n) ℂ) (hr : H.rank = a)
    (D : Matrix (Fin v) (Fin v) ℂ) (hD : D ∈ graphStressSpace g)
    (eq : (H*Q)*D*(H*Q).transpose=0) : D.rank ≤ 16 := by
  subst Q
  exact seed.2 a ha H hr D hD.1 hD.2 eq

private theorem finiteNumericalColumnWindow {K Y X : Type*} [Fintype K]
    [TopologicalSpace Y] [TopologicalSpace X] [CompactSpace X] (C Δ : ℕ) (w₀ : K → ℝ)
    (realCol : (K → ℝ) → Y → Matrix (Fin n) (Fin v) ℝ)
    (col : (K → ℝ) × Y → Matrix (Fin n) (Fin v) ℂ) (hc : Continuous col)
    (same : ∀ w y, (realCol w y).map (algebraMap ℝ ℂ) = col (w,y))
    (data : X → Y) (hd : Continuous data)
    (seed : ∀ x : X,∀ g : SparseStarMenu n v C Δ,realTwoComplexSixteen g.val (realCol w₀ (data x))) :
    ∃ W : Set (K → ℝ),IsOpen W ∧ w₀∈W ∧
      ∀ w∈W,∀ x : X,∀ g : SparseStarMenu n v C Δ,∀ a ≥ n-2,∀ H : Matrix (Fin a) (Fin n) ℂ,
        H.rank=a → sampledGraphNullity g.val (H*col (w,data x))≤16*(Δ+1) := by
  let F (z : (K → ℝ) × X) := col (z.1,data z.2)
  have hF : Continuous F := hc.comp (continuous_fst.prodMk (hd.comp continuous_snd))
  exact finiteSparseGraphWindow (P := K → ℝ) (X := X) C Δ w₀ F hF
    (fun x g => sparseRank_of_real_columns g.val (realCol w₀ (data x))
      (col (w₀,data x)) (same w₀ (data x)) (seed x g))

private theorem registeredNumbersWindow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (ord : Fin v ≃ RegisteredNames O A B J) (w₀ : JointNumberSpace O U A L B R)
    (data : X → RegisteredInputs L R U J → Fin n → ℝ) (hd : Continuous data) (C Δ : ℕ)
    (seed : ∀ x : X,∀ g : SparseStarMenu n v C Δ,realTwoComplexSixteen g.val (realSparseMaterialColumns ord w₀ (data x))) :
    ∃ W : Set (JointNumberSpace O U A L B R),IsOpen W ∧ w₀∈W ∧
      ∀ w∈W,∀ x : X,∀ g : SparseStarMenu n v C Δ,∀ a ≥ n-2,∀ H : Matrix (Fin a) (Fin n) ℂ,
        H.rank=a → sampledGraphNullity g.val (H*actualSparseColumns ord w (data x))≤16*(Δ+1) :=
  finiteNumericalColumnWindow (K := JointNumericalCells O U A L B R)
    (Y := RegisteredInputs L R U J → Fin n → ℝ) (X := X) C Δ w₀
    (realSparseMaterialColumns ord) (fun z => actualSparseColumns ord z.1 z.2)
    (continuous_actualSparseColumns ord) (realSparseMaterialColumns_map ord) data hd seed

private theorem continuous_fixed_core_comp {P X Y Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (read : P × Y → Z) (u : Set X) (v : Set Y)
    (map : X → Y) (hmap : ContinuousOn map u) (K : Set X) (sub : K ⊆ u)
    (inside : MapsTo map u v) (t : P) (hr : ContinuousOn read (univ ×ˢ v)) :
    Continuous (fun x : ↥K => read (t,map x.val)) := by
  let chart : ↥K → Y := fun x => map x.val
  have hc : Continuous chart := hmap.comp_continuous (continuous_subtype_val : Continuous (Subtype.val : ↥K → X))
    (fun x => sub x.property)
  let arg : ↥K → P × Y := fun x => (t,chart x)
  have harg : Continuous arg := continuous_const.prodMk hc
  have target (x : ↥K) : arg x∈(univ : Set P) ×ˢ v := ⟨mem_univ _,inside (sub x.property)⟩
  exact hr.comp_continuous harg target

/-- For one genuine parameter and chart core, the free numerical tuple
has an open neighborhood valid on every material plane and every sparse
graph allowed by the actual two budgets. -/
theorem numericalSparseCoreNeighborhood
    (C Δ : ℕ) (atlas : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N) (ord : Fin v ≃ RegisteredNames O A B J)
    (center : M) (K : Set M) (hK : IsCompact K) (hsrc : K ⊆ (extChartAt I center).source)
    (t : FiniteJetParameters atlas N) (w₀ : JointNumberSpace O U A L B R) :
    let read := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding center
    (∀ x ∈ K, ∀ g : SparseStarMenu n v C Δ,
      realTwoComplexSixteen g.val (realSparseMaterialColumns ord w₀ (read (t,extChartAt I center x)))) →
    ∃ U₀ : Set (JointNumberSpace O U A L B R), IsOpen U₀ ∧ w₀ ∈ U₀ ∧
      ∀ w ∈ U₀, ∀ x ∈ K, ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2,
        ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
          sampledGraphNullity g.val (H₀*actualSparseColumns ord w (read (t,extChartAt I center x))) ≤ 16*(Δ+1) := by
  intro read hseed
  let e := extChartAt I center
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let data : ↥K → RegisteredInputs L R U J → Fin n → ℝ := fun x => read (t,e x.val)
  have hread : ContinuousOn read ((univ : Set (FiniteJetParameters atlas N)) ×ˢ e.target) :=
    (affineRestrictedElementaryReadings_regular atlas f₀ hf b names
      (Equiv.refl (Fin n)).toEmbedding center).1.continuousOn
  have hd : Continuous data := continuous_fixed_core_comp read e.source e.target e
    (continuousOn_extChartAt (I := I) center) K hsrc (fun _ hx => e.map_source hx) t hread
  have seed (x : ↥K) (g : SparseStarMenu n v C Δ) :
      realTwoComplexSixteen g.val (realSparseMaterialColumns ord w₀ (data x)) := hseed x.val x.property g
  obtain ⟨W,op,hw,all⟩ := registeredNumbersWindow ord w₀ data hd C Δ seed
  exact ⟨W,op,hw,fun w hw x hx => all w hw (⟨x,hx⟩ : ↥K)⟩

/-- The actual affine material fields are fixed before a nonempty open
joint numerical region is produced. All numerical points of this region
give the same relation-dimension conclusion for every allowed graph. -/
theorem electOpenSparseGraphWindow
    (C : ℕ) (hn : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
    (joint : FullJointCells O U A L B R J n ≃ Fin q) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J) (o : Fin (selectedRegisterWidth n) ↪ U)
    (la : Fin (selectedRegisterWidth n) ↪ L) (ra : Fin (selectedRegisterWidth n) ↪ R)
    (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ N) (V : Set (JointNumberSpace O U A L B R)) (hV : IsOpen V) (hne : V.Nonempty)
    (raw : Set (Fin p → ℝ)) (hraw : IsOpen raw) (hrne : raw.Nonempty) :
    ∃ t ∈ raw, ∃ W : Set (JointNumberSpace O U A L B R), IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ w ∈ W, smallNumericalRegisters (J := J) (10000*(Δ+1)) w ∧ ∀ x : M, ∃ center : atlas.centers,
      x ∈ (extChartAt I (center : M)).source ∧
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding (center : M)
          (coords t,extChartAt I (center : M) x)
        ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
          sampledGraphNullity g.val (H₀*actualSparseColumns ord w α) ≤ 16*(Δ+1) := by
  obtain ⟨w₀,hw₀,hr₀,hae⟩ := electCommonSparseSupportMenu C hn joint idx ord o la ra Δ hΔ atlas
    coords num f₀ hf b names V hV hne
  obtain ⟨t,ht,hgood⟩ := ((frequently_ae_mem_iff.mpr (hraw.measure_pos volume hrne).ne').and_eventually hae).exists
  obtain ⟨K,hK,hsrc,hcover⟩ := compactSparseAtlasCores atlas
  let e (j : atlas.centers) := extChartAt I (j : M)
  have each (j : atlas.centers) := numericalSparseCoreNeighborhood C Δ atlas f₀ hf b names ord (j : M)
    (K j) (hK j) (hsrc j) (coords t) w₀ (fun x hx => hgood j (e j x) ((e j).map_source (hsrc j hx)))
  choose O₀ hopen hmem hworks using each
  let W := (V ∩ {w | smallNumericalRegisters (J := J) (10000*(Δ+1)) w}) ∩ ⋂ j : atlas.centers, O₀ j
  refine ⟨t,ht,W,(hV.inter (smallNumericalRegisters_open _)).inter (isOpen_iInter_of_finite hopen),
    ⟨w₀,⟨⟨hw₀,hr₀⟩,mem_iInter.mpr hmem⟩⟩,fun _ hw => hw.1.1,?_⟩
  intro w hw
  refine ⟨hw.1.2,?_⟩
  intro x
  obtain ⟨j,hj⟩ := hcover x
  exact ⟨j,hsrc j hj,hworks j w (mem_iInter.mp hw.2 j) x hj⟩

end Atlas

section Integers

variable {U L B Name : Type*} [Fintype U] [Fintype L] [Fintype B] [Fintype Name] {n : ℕ}

abbrev CharacterLine (n : ℕ) := Fin (2*n) ⊕ Fin (2*n)
abbrev CharacterNumbers (n : ℕ) (U L B : Type*) := JointNumberSpace (CharacterLine n) U B L B L

/-- Read the three parts of every old row from one p-coordinate
character and the two banks from the elementary arrays of their own
respective integer master. -/
def packCharacterNumbers (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (old : OldRealArray n)
    (master : Fin 2 → B × L → ℝ) : CharacterNumbers n U L B
  | .inl (i,j) => old i (axis (.inl j))
  | .inr (.inl (i,j)) => old i (axis (.inr (.inl j)))
  | .inr (.inr (.inl (i,j))) => old i (axis (.inr (.inr j)))
  | .inr (.inr (.inr (.inl z))) => master 0 z
  | .inr (.inr (.inr (.inr z))) => master 1 z

theorem continuous_packCharacterNumbers (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) :
    Continuous (fun z : OldRealArray n × (Fin 2 → B × L → ℝ) => packCharacterNumbers axis z.1 z.2) := by
  apply continuous_pi
  rintro (⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩ | (j | j))))
  all_goals simp only [packCharacterNumbers]
  all_goals fun_prop

theorem packCharacterNumbers_surjective (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) :
    Surjective (fun z : OldRealArray n × (Fin 2 → B × L → ℝ) => packCharacterNumbers axis z.1 z.2) := by
  intro w
  let old : OldRealArray n := fun i j => Sum.elim (fun l => w (.inl (i,l)))
    (Sum.elim (fun r => w (.inr (.inl (i,r)))) (fun u => w (.inr (.inr (.inl (i,u)))))) (axis.symm j)
  let master (a : Fin 2) (z : B × L) := if a = 0 then w (.inr (.inr (.inr (.inl z))))
    else w (.inr (.inr (.inr (.inr z))))
  refine ⟨(old,master),?_⟩
  funext s
  rcases s with ⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩ | (j | j))) <;>
    simp [packCharacterNumbers,old,master,Sum.elim_inl,Sum.elim_inr]

/-- The actual arithmetic witnesses returned by the common two-batch
old-row and one-denominator-per-master elections. -/
structure SparseIntegerCharacters (n : ℕ) (hn : 0 < n) (B L Name : Type*)
    [Fintype B] (T : Fin 2 → Matrix Name B ℚ) (Nmin : Fin 2 → ℕ) where
  oldScale₁ : ℕ
  oldScale₂ : ℕ
  oldRows : Matrix (CharacterLine n) (Fin (n/20)) ℤ
  masterScale : Fin 2 → ℕ
  elementary : Fin 2 → B × L → ℤ
  named : Fin 2 → Matrix Name L ℤ
  normalizedShift : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ
  actualShift : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ
  oldPositive : 0 < oldScale₁ ∧ 0 < oldScale₂
  primeTests : ElectedOldRowTests n oldRows
  masterPositive : ∀ m, 0 < masterScale m ∧ Nmin m ≤ masterScale m
  templateExact : ∀ m i j, (named m i j : ℚ)/masterScale m =
    ∑ k, T m i k * ((elementary m (k,j) : ℚ)/masterScale m)
  restored : ∀ s, actualShift s = oldBatchScale oldScale₁ oldScale₂ s.val.1 * normalizedShift s
  shift_nonzero : ∀ s, actualShift s ≠ 0
  paidDenominator : ∀ (ij : DistinctOldPair (CharacterLine n)) (a b : OldHarmonic),
    ((a : ℤ) : ℝ)*actualShift (retainedPairLeft (oldRetainedLines n hn) ij) +
    ((b : ℤ) : ℝ)*actualShift (retainedPairRight (oldRetainedLines n hn) ij) ≠ 0

def SparseIntegerCharacters.normalized {hn : 0 < n} {T : Fin 2 → Matrix Name B ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n hn B L Name T Nmin) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) : CharacterNumbers n U L B :=
  packCharacterNumbers axis (fun i j => (z.oldRows i j : ℝ)/oldBatchScale z.oldScale₁ z.oldScale₂ i)
    (fun m => scaledIntegerVector (z.elementary m) (z.masterScale m))

/-- The seed required by the prime, template and restored-shift
elections is filled by every point of the open region in independent
registered coordinates, including all dependent named master outputs. -/
theorem electIntegerCharactersInRegion {hn : 0 < n} (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20))
    (T : Fin 2 → Matrix Name B ℚ) (Nmin : Fin 2 → ℕ) (V : Set (CharacterNumbers n U L B))
    (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ z : SparseIntegerCharacters n hn B L Name T Nmin, z.normalized axis ∈ V := by
  let Shift := RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ
  let MasterPair := MasterRealArrays (fun _ : Fin 2 => B) (fun _ => Name) (fun _ => L)
  let pull (y : OldRealArray n × MasterPair × Shift) := packCharacterNumbers axis y.1 y.2.1.1
  let W := pull ⁻¹' V
  have hW : IsOpen W := hV.preimage ((continuous_packCharacterNumbers (B := B) axis).comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_fst.comp continuous_snd))))
  obtain ⟨w,hw⟩ := hne
  obtain ⟨⟨old,basic⟩,he⟩ := packCharacterNumbers_surjective axis w
  have hseed : HasNumericalSeed n T W := by
    refine ⟨old,basic,(0 : Shift),?_⟩
    change packCharacterNumbers axis old basic ∈ V
    change packCharacterNumbers axis old basic = w at he
    exact he.symm ▸ hw
  obtain ⟨N₁,N₂,A,N,a,b,z,c,h₁,h₂,hA,hN,hmem,hexact,hscale,hc,hpair⟩ :=
    electInFiniteOldPlane hn T W hW hseed Nmin
  let elected : SparseIntegerCharacters n hn B L Name T Nmin :=
    ⟨N₁,N₂,A,N,a,b,z,c,⟨h₁,h₂⟩,hA,hN,hexact,hscale,hc,hpair⟩
  exact ⟨elected,hmem⟩

end Integers

section Scaling

/-- A diagonal column change preserves the full graph. The forward
direction takes a relation on the unnormalized integer sampling to a
relation on the normalized sampling. -/
def graphDiagonal (g : Fin v → Finset (Fin v)) (s : Fin v → ℂ) :
    graphStressSpace g →ₗ[ℂ] graphStressSpace g where
  toFun D := ⟨fun i j => s i*D.val i j*s j,by
    refine ⟨?_,?_⟩
    swap
    · intro i j h
      change s i * D.val i j * s j = 0
      have dz : D.val i j=0 := D.property.2 i j h
      rw [dz,mul_zero,zero_mul]
    ext i j
    change s j*D.val j i*s i = s i*D.val i j*s j
    rw [D.property.1.apply i j]
    ring⟩
  map_add' D F := by
    apply Subtype.ext
    ext i j
    change s i*(D.val i j + F.val i j)*s j = s i*D.val i j*s j + s i*F.val i j*s j
    ring
  map_smul' k D := by
    apply Subtype.ext
    ext i j
    change s i*(k*D.val i j)*s j = k*(s i*D.val i j*s j)
    ring

theorem graphDiagonal_injective (g : Fin v → Finset (Fin v)) (s : Fin v → ℂ) (hs : ∀ i, s i ≠ 0) :
    Injective (graphDiagonal g s) := by
  intro D F he
  apply Subtype.ext
  ext i j
  have h := congrArg (fun M : graphStressSpace g => M.val i j) he
  change s i*D.val i j*s j = s i*F.val i j*s j at h
  exact mul_left_cancel₀ (hs i) (mul_right_cancel₀ (hs j) h)

theorem sampledGraphNullity_diagonal_le (g : Fin v → Finset (Fin v)) (P : Matrix (Fin a) (Fin v) ℂ)
    (s : Fin v → ℂ) (hs : ∀ i, s i ≠ 0) :
    sampledGraphNullity g (rescaleSampling P s) ≤ sampledGraphNullity g P := by
  let e := (Module.finBasis ℂ (graphStressSpace g)).equivFun
  let lift := e.toLinearMap.comp ((graphDiagonal g s).comp e.symm.toLinearMap)
  have hinj : Injective lift := e.injective.comp ((graphDiagonal_injective g s hs).comp e.symm.injective)
  have hl (u) : graphStressDecode g (lift u) = Matrix.diagonal s * graphStressDecode g u * Matrix.diagonal s := by
    change (e.symm (e (graphDiagonal g s (e.symm u)))).val = _
    rw [e.symm_apply_apply]
    ext i j
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  let K := (materialCoefficientTable (rescaleSampling P s) (graphStressDecode g)).mulVecLin.ker
  let J := (materialCoefficientTable P (graphStressDecode g)).mulVecLin.ker
  let L := (lift.comp K.subtype).codRestrict J (fun u => by
    apply (materialCoefficientTable_mem_kernel _ _ _).mpr
    have h := (materialCoefficientTable_mem_kernel _ _ _).mp u.property
    change P * graphStressDecode g (lift u.val) * P.transpose = 0
    rw [hl]
    simpa [rescaleSampling,Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc] using h)
  have hL : Injective L := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hL

variable {O U A L B R J : Type*} [Fintype O] [Fintype U] [Fintype A] [Fintype L]
  [Fintype B] [Fintype R] [Fintype J]

def stretchNumbers (w : JointNumberSpace O U A L B R) (s : O → ℝ) (l : ℝ) (r : ℝ) :
    JointNumberSpace O U A L B R
  | .inl (i,j) => w (.inl (i,j))*s i
  | .inr (.inl (i,j)) => w (.inr (.inl (i,j)))*s i
  | .inr (.inr (.inl (i,j))) => w (.inr (.inr (.inl (i,j))))*s i
  | .inr (.inr (.inr (.inl j))) => w (.inr (.inr (.inr (.inl j))))*l
  | .inr (.inr (.inr (.inr j))) => w (.inr (.inr (.inr (.inr j))))*r

def formalScale (s : O → ℝ) (l r : ℝ) : RegisteredNames O A B J → ℂ :=
  Sum.elim (fun i => (s i : ℂ)) (Sum.elim (fun _ => (l : ℂ)) (Sum.elim (fun _ => (r : ℂ)) (fun _ => 1)))

theorem physicalStretch_columns (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (s : O → ℝ) (l r : ℝ) (α : RegisteredInputs L R U J → Fin n → ℝ) :
    actualSparseColumns ord (stretchNumbers w s l r) α =
      rescaleSampling (actualSparseColumns ord w α) (fun j => formalScale s l r (ord j)) := by
  ext k j
  rw [rescaleSampling,Matrix.mul_diagonal,actualSparseColumns_entry,actualSparseColumns_entry]
  rcases ord j with i | (i | (i | i)) <;>
    simp [namedSparseEntry,stretchNumbers,formalScale,mul_assoc,mul_left_comm,mul_comm] <;>
      simp only [mul_add,Finset.mul_sum]

end Scaling

namespace SparseIntegerCharacters

variable {U L B Name : Type*} [Fintype U] [Fintype L] [Fintype B] [Fintype Name]
  {n : ℕ} {hn : 0 < n} {T : Fin 2 → Matrix Name B ℚ} {Nmin : Fin 2 → ℕ}

def integerRead (z : SparseIntegerCharacters n hn B L Name T Nmin) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) :
    CharacterNumbers n U L B :=
  packCharacterNumbers axis (fun i j => (z.oldRows i j : ℝ)) (fun m j => (z.elementary m j : ℝ))

theorem integerRead_stretch (z : SparseIntegerCharacters n hn B L Name T Nmin) (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) :
    z.integerRead axis = stretchNumbers (z.normalized axis) (oldBatchScale z.oldScale₁ z.oldScale₂)
      (z.masterScale 0) (z.masterScale 1) := by
  have hold (i : CharacterLine n) := (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 i).ne'
  have hN (m : Fin 2) : (z.masterScale m : ℝ) ≠ 0 := by exact_mod_cast (z.masterPositive m).1.ne'
  funext j
  rcases j with ⟨i,j⟩ | (⟨i,j⟩ | (⟨i,j⟩ | (j | j))) <;>
    simp [integerRead,normalized,packCharacterNumbers,stretchNumbers,scaledIntegerVector,hold,hN]

theorem integerNullity_le_normalized {J : Type*} [Fintype J] (z : SparseIntegerCharacters n hn B L Name T Nmin)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (ord : Fin v ≃ RegisteredNames (CharacterLine n) B B J)
    (g : Fin v → Finset (Fin v)) (H₀ : Matrix (Fin a) (Fin n) ℂ) (α : RegisteredInputs L L U J → Fin n → ℝ) :
    sampledGraphNullity g (H₀*actualSparseColumns ord (z.integerRead axis) α) ≤
    sampledGraphNullity g (H₀*actualSparseColumns ord (z.normalized axis) α) := by
  let s (j : Fin v) := formalScale (oldBatchScale z.oldScale₁ z.oldScale₂) (z.masterScale 0) (z.masterScale 1) (ord j)
  have hnz (j : Fin v) : s j ≠ 0 := by
    rcases hj : ord j with i | (i | (i | i))
    · simpa [s,hj,formalScale,Sum.elim_inl] using (oldBatchScale_pos z.oldPositive.1 z.oldPositive.2 i).ne'
    · simp [s,hj,formalScale,Sum.elim_inr,Sum.elim_inl,(z.masterPositive 0).1.ne']
    · simp [s,hj,formalScale,Sum.elim_inr,Sum.elim_inl,(z.masterPositive 1).1.ne']
    · simp [s,hj,formalScale,Sum.elim_inr]
  rw [integerRead_stretch,physicalStretch_columns]
  simpa only [rescaleSampling,Matrix.mul_assoc,s] using
    sampledGraphNullity_diagonal_le g (H₀*actualSparseColumns ord (z.normalized axis) α) s hnz

end SparseIntegerCharacters

section MaterialIntegers

variable {U L B Name J N E H M : Type*} [Fintype U] [Fintype L] [Fintype B] [Fintype Name]
  [Fintype J] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [CompactSpace M] {n v d p q h : ℕ}

/-- The same compact manifold and one actual finite scalar perturbation
work with the normalized integers having all the old-prime tests and
exact master identities. No numerical seed or numerical window for the
projected sparse relations is assumed in this theorem. -/
theorem electIntegralSparseRelationWindow (C : ℕ) (hn₀ : 0 < n)
    (hn : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
    (axis : L ⊕ (L ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Name B ℚ) (Nmin : Fin 2 → ℕ)
    (joint : FullJointCells (CharacterLine n) U B L B L J n ≃ Fin q)
    (idx : RegisteredInputs L L U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames (CharacterLine n) B B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (la : Fin (selectedRegisterWidth n) ↪ L)
    (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U L B)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L L U J ↪ N) (V : Set (CharacterNumbers n U L B)) (hV : IsOpen V) (hne : V.Nonempty)
    (raw : Set (Fin p → ℝ)) (hraw : IsOpen raw) (hrne : raw.Nonempty) :
    ∃ t ∈ raw, ∃ z : SparseIntegerCharacters n hn₀ B L Name T Nmin, z.normalized axis ∈ V ∧
      smallNumericalRegisters (J := J) (10000*(Δ+1)) (z.normalized axis) ∧ ∀ x : M, ∃ center : atlas.centers,
      x ∈ (extChartAt I (center : M)).source ∧
        let α := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding (center : M)
          (coords t,extChartAt I (center : M) x)
        ∀ g : SparseStarMenu n v C Δ, ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
          sampledGraphNullity g.val (H₀*actualSparseColumns ord (z.integerRead axis) α) ≤ 16*(Δ+1) := by
  obtain ⟨t,ht,W,hW,hneW,hWV,hcanon⟩ := electOpenSparseGraphWindow C hn joint idx ord o la la Δ hΔ
    atlas coords num f₀ hf b names V hV hne raw hraw hrne
  obtain ⟨z,hz⟩ := electIntegerCharactersInRegion (hn := hn₀) axis T Nmin W hW hneW
  obtain ⟨hmin,hpoints⟩ := hcanon _ hz
  refine ⟨t,ht,z,hWV hz,hmin,?_⟩
  intro x
  obtain ⟨center,hc,hplanes⟩ := hpoints x
  refine ⟨center,hc,?_⟩
  dsimp only
  intro g a ha H₀ hr
  exact (z.integerNullity_le_normalized axis ord g.val H₀ _).trans (hplanes g a ha H₀ hr)

end MaterialIntegers

end CriticalEmbedding.Coefficients
