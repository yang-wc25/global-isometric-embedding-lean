import CriticalEmbedding.Coefficients.RegisteredMaterialSites

/-! Donor eligibility for the funded scalar family. The pure-point
minor is a principal submatrix of the funded formal combination. Two
old relations of support three use one union of at most six registered
firsts, in the order of the actual material derivatives. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Function Set Matrix Bundle Manifold Filter MeasureTheory Incidence Incidence.JointDetector
  Incidence.OldRows Incidence.OldClassification Incidence.BaselineBlocks Incidence.MasterGroup
  Incidence.FundedBaseline Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Pure

variable {L A I Q T : Type*} [Fintype L] [Fintype A] [Fintype I] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)] {q m : ℕ}

/-- The point-only relation reads the precise old formal block of the
full funded square, even when both paid registers are running. -/
theorem funded_purePoint_rank (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I) Q T) (w : Fin q → ℝ) :
    let ren := name.trans (expandName (inc := inc) (I := I) (Q := Q) (T := T))
    (∀ i ∉ range (oldPointSlot ren), w i = 0) →
    (combination (fun i => formalRow c (ren i)) w).rank ≤
      (combination (SharpBaseline.fundedSquares layout enabled c name) w).rank := by
  intro ren hp
  let B := SharpBaseline.fundedSquares layout enabled c name
  have item (i : Fin q) : w i • formalRow c (ren i) = w i • oldBlock (B i) := by
    cases h : name i with
    | inl j =>
      have he : oldBlock (B i) = formalRow c (ren i) := by
        change oldBlock (Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) (name i))) =
          formalRow c (expandName (name i))
        rw [h]
        exact square_oldReading _ _
      rw [he]
    | inr p =>
      have hi : i ∉ range (oldPointSlot ren) := by
        rintro ⟨a,ha⟩
        have hh : (Sum.inl a : Name inc (OldIsolates I Q T)) = ren i :=
          (ren.apply_symm_apply (.inl a)).symm.trans (congrArg ren ha)
        change Sum.inl a = expandName (name i) at hh
        rw [h] at hh
        cases hh
      simp [hp i hi]
  have he : combination (fun i => formalRow c (ren i)) w = oldBlock (combination B w) := by
    ext a b
    simp only [combination,oldBlock,Matrix.sum_apply,Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (congrFun (item i) a) b
  rw [he]
  exact (combination B w).rank_submatrix_le Sum.inl Sum.inl

/-- Funding in the two physical handoff registers has its original paid
positions. Their receiver is the opposite bank. -/
def fundedPositions (name : Fin q ≃ FullName (Name inc I) Q T) (a : Fin 2) : Set (Fin q) :=
  {i | ∃ j, name i = .inr (a,j)}

def fundedReceiver (name : Fin q ≃ FullName (Name inc I) Q T) (i : Fin q) : Fin 2 :=
  match name i with
  | .inl _ => 0
  | .inr (a,_) => Fin.rev a

theorem fundedPositions_eligible (name : Fin q ≃ FullName (Name inc I) Q T) (a : Fin 2) :
    Disjoint (fundedPositions name a) (range (oldPointSlot (name.trans expandName))) ∧
      ∀ i ∈ fundedPositions name a, fundedReceiver name i ≠ a := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro i ⟨j,hj⟩ ⟨p,hp⟩
    have h : name.symm (.inl (.inl p)) = i := hp
    have hn := (name.apply_symm_apply (.inl (.inl p))).symm.trans (congrArg name h)
    rw [hj] at hn
    cases hn
  · rintro i ⟨j,hj⟩
    simp only [fundedReceiver,hj]
    fin_cases a <;> decide

end Pure

section Short

variable {V W : Type*} [Fintype V] [Fintype W] {n : ℕ}

/-- The actual rank tests on all registered names restrict to old names
through their fixed injection, without replacing any material column. -/
theorem shortRanks_submatrix (P : Matrix (Fin n) V ℝ) (f : W ↪ V) {k : ℕ}
    (h : ∀ S : Finset V, S.card ≤ k → S.card ≤ (P.submatrix id (Subtype.val : S → V)).rank+1) :
    ∀ S : Finset W, S.card ≤ k → S.card ≤ ((P.submatrix id f).submatrix id (Subtype.val : S → W)).rank+1 := by
  intro S hS
  let T := S.map f
  let g : S → T := fun j => ⟨f j.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩
  let e : S ≃ T := Equiv.ofBijective g ⟨fun _ _ he => Subtype.ext (f.injective (congrArg Subtype.val he)),by
    intro u
    rcases Finset.mem_map.mp u.property with ⟨i,hi,he⟩
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩⟩
  let X := P.submatrix id (Subtype.val : T → V)
  have he : ((P.submatrix id f).submatrix id (Subtype.val : S → W)).rank = X.rank :=
    X.rank_submatrix (Equiv.refl _) e
  have hc : T.card = S.card := by simp [T]
  rw [he,← hc]
  exact h T (hc.le.trans hS)

/-- The union of the two live supports has at most six members. Rank
loss at most one on that union forces the same real projective null. -/
theorem threeFirsts_proportional (P : Matrix (Fin n) V ℝ)
    (hr : ∀ S : Finset V, S.card ≤ 6 → S.card ≤ (P.submatrix id (Subtype.val : S → V)).rank+1) :
    UniqueShortNull P 3 := by
  rintro u v ⟨hu,hsu,hku⟩ ⟨hv,hsv,hkv⟩
  let S := SharpBaseline.live u ∪ SharpBaseline.live v
  have hcard : S.card ≤ 6 := by
    have h := Finset.card_union_le (SharpBaseline.live u) (SharpBaseline.live v)
    change (SharpBaseline.live u).card ≤ 3 at hsu
    change (SharpBaseline.live v).card ≤ 3 at hsv
    dsimp only [S]
    omega
  let K := Funded.supportedFirstKernel P (S : Set V)
  have bound : Module.finrank ℝ K ≤ 1 := by
    have h := RegisteredShort.supported_kernel_dim P S
    have h' := hr S hcard
    change Module.finrank ℝ (Funded.supportedFirstKernel P (S : Set V)) ≤ 1
    omega
  let U : K := ⟨u,hku,fun i hi => by
    by_contra hn
    exact hi (Finset.mem_union_left _ ((SharpBaseline.mem_live _ _).mpr hn))⟩
  let W : K := ⟨v,hkv,fun i hi => by
    by_contra hn
    exact hi (Finset.mem_union_right _ ((SharpBaseline.mem_live _ _).mpr hn))⟩
  have hU : U ≠ 0 := fun he => hu (congrArg Subtype.val he)
  letI : Nontrivial K := ⟨⟨U,0,hU⟩⟩
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one
    (Nat.le_antisymm bound (Module.finrank_pos (R := ℝ) (M := K))) hU W
  have hav : v = a • u := (congrArg Subtype.val ha).symm
  exact ⟨a,fun h => hv (by simpa [h] using hav),hav⟩

end Short

section Intrinsic

variable {O A B L R U J E H M N V : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J] [Fintype N] [Fintype V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n p v : ℕ}

/-- Actual three-term relations on any fixed subset of the registered
scalar fields, simultaneously at every material point. -/
theorem ae_registered_firsts_proportional (hn : 12 ≤ n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (w : RegisterCells O U A L B R → ℝ)
    {d : ℕ} (hd : 6 ≤ d) (hw : RegisteredShort.SmallRegisterRanks (J := J) d w)
    (inputs : RegisteredInputs L R U J ↪ N) (e : Fin v ≃ RegisteredNames O A B J) (f : V ↪ Fin v) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let G (j : V) := registeredScalarFields oL oR w inputs (affineGlobalField atlas f₀ (coords t)) (e (f j))
      ∀ x u v, u ≠ 0 → supportCard u ≤ 3 → (∑ i, u i • intrinsicScalarFirst (I := I) (G i) x) = 0 →
        v ≠ 0 → supportCard v ≤ 3 → (∑ i, v i • intrinsicScalarFirst (I := I) (G i) x) = 0 →
        ∃ a : ℝ, a ≠ 0 ∧ v = a • u := by
  have hw₆ : RegisteredShort.SmallRegisterRanks (J := J) 6 w := fun S h => hw S (h.trans hd)
  let P (k : atlas.centers) := affineRegisteredPlaneTable atlas coords f₀ b inputs
    (Equiv.refl (Fin n)).toEmbedding k.val e oL oR w
  have hall : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ k : atlas.centers,
      ∀ y ∈ (extChartAt I k.val).target, ∀ S : Finset (Fin v), S.card ≤ 6 →
        S.card ≤ ((Matrix.of (P k (t,y))).submatrix id (Subtype.val : S → Fin v)).rank+1 :=
    ae_all_iff.mpr fun k => RegisteredShort.ae_short_column_ranks w hw₆ oL oR e (by omega)
      atlas coords f₀ hf b inputs k.val
  filter_upwards [hall] with t h
  intro G x u z hu hsu hku hz hsz hkz
  obtain ⟨k,hx,_⟩ := atlas.covers x
  let y := extChartAt I k.val x
  have hy : y ∈ (extChartAt I k.val).target := (extChartAt I k.val).map_source hx
  let β := materialChartBasis b hx
  let α (j : V) := intrinsicScalarFirst (I := I) (G j) x
  have he : (Matrix.of (P k (t,y))).submatrix id f = basisFirstMatrix β α := by
    ext i j
    exact affineRegisteredPlaneTable_intrinsic atlas coords f₀ hf b oL oR w inputs e t k.val x hx i (f j)
  have kill (a : V → ℝ) (hh : (∑ i, a i • α i) = 0) :
      ((Matrix.of (P k (t,y))).submatrix id f).mulVec a = 0 := by
    rw [he]
    funext i
    rw [basisFirstMatrix_mulVec]
    exact DFunLike.congr_fun hh (β i)
  exact threeFirsts_proportional _ (shortRanks_submatrix _ f (h k y hy)) u z
    ⟨hu,hsu,kill u hku⟩ ⟨hz,hsz,kill z hkz⟩

end Intrinsic

section PhysicalRank

variable {E H M L A I₀ Q T : Type*} [Fintype L] [Fintype A] [Fintype I₀] [Fintype Q] [Fintype T]
  {inc : L → A → Prop} [Fintype (Edge inc)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {q m n : ℕ}

/-- A true relation between the named physical squares gives the same
coefficient relation in the material matrix. This also applies to a
sublist of names, retaining its original indices. -/
theorem funded_material_relation_iff (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) {J : Type*} [Fintype J] (r : J → FullName (Name inc I₀) Q T)
    (G : FullVertex (OldVertices L A I₀ Q T) (Fin (m+12)) Q T → M → ℝ)
    (hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (w : J → ℝ) :
    let a i := tableFirst layout enabled (old c) (fallback c) (r i)
    let F i := linearMaterialPotential (a i) G
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (G j) x)
    (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 ↔
      (∑ i, w i • evaluate P (Funded.covectorSquare (a i))) = 0 := by
  intro a F P
  let ord := (Fintype.equivFin J).symm
  let α j := intrinsicScalarFirst (I := I) (G j) x
  have hfirst (i : J) : intrinsicScalarFirst (I := I) (F i) x = linearMaterialFirst (a i) α :=
    linearMaterialPotential_first _ G hg x
  have h := (actualRows_kernel_iff_intrinsic b α (a ∘ ord) (w ∘ ord)).symm
  have hl := ord.sum_comp (fun i : J => w i • (linearMaterialFirst (a i) α).smulRight (linearMaterialFirst (a i) α))
  have hr := ord.sum_comp (fun i : J =>
    w i • evaluate (basisFirstMatrix b α) (Funded.covectorSquare (a i)))
  simp only [combination,actualRows,Function.comp_apply] at h
  rw [hl, hr] at h
  simpa only [intrinsicScalarSquare,hfirst] using h

theorem intrinsic_purePoint_rank (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T)
    (G : FullVertex (OldVertices L A I₀ Q T) (Fin (m+12)) Q T → M → ℝ)
    (hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) :
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (G j) x)
    let B := SharpBaseline.fundedSquares layout enabled c name
    let F i := linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (name i)) G
    let ren := name.trans (expandName (inc := inc) (I := I₀) (Q := Q) (T := T))
    (∀ w, combination (actualRows P B) w = 0 → (combination B w).rank ≤ 2) →
      ∀ w, (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
        (∀ i ∉ range (oldPointSlot ren), w i = 0) →
          (combination (fun i => formalRow c (ren i)) w).rank ≤ 2 := by
  intro P B F ren hr w hnull hp
  exact (funded_purePoint_rank layout enabled c name w hp).trans
    (hr w ((funded_material_relation_iff x b layout enabled c name G hg w).mp hnull))

/-- Evaluate a bilinear form on both vectors of the same tangent basis. -/
private def donorBasisRead {U : Type*} [AddCommGroup U] [Module ℝ U]
    (b : Module.Basis (Fin n) ℝ U) : LinearMap.BilinForm ℝ U →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun S j k := S (b j) (b k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem donorBasisRead_square {J : Type*} [Fintype J] (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (a : J → ℝ) (G : J → M → ℝ)
    (hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) :
    donorBasisRead b (intrinsicScalarSquare (I := I) (linearMaterialPotential a G) x)=
      evaluate (basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (G j) x)) (Funded.covectorSquare a) := by
  let α (j : J) := intrinsicScalarFirst (I := I) (G j) x
  have read : intrinsicScalarFirst (I := I) (linearMaterialPotential a G) x=linearMaterialFirst a α :=
    linearMaterialPotential_first a G hg x
  rw [LargeSupport.FundedMaterial.evaluate_square]
  ext j k
  change intrinsicScalarFirst (I := I) (linearMaterialPotential a G) x (b j) *
      intrinsicScalarFirst (I := I) (linearMaterialPotential a G) x (b k)=
    (basisFirstMatrix b α).mulVec a j * (basisFirstMatrix b α).mulVec a k
  rw [read,basisFirstMatrix_mulVec,basisFirstMatrix_mulVec]

/-- Transport independence before specializing the elementary index and
the retained names. This only uses the forward linear map on tensors. -/
private theorem donor_independence_of_read {J K : Type*} [Fintype J] (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (a : K → J → ℝ) (G : J → M → ℝ)
    (hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (independent : LinearIndependent ℝ (fun i => evaluate
      (basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (G j) x)) (Funded.covectorSquare (a i)))) :
    LinearIndependent ℝ (fun i => intrinsicScalarSquare (I := I) (linearMaterialPotential (a i) G) x) := by
  let V (i : K) := intrinsicScalarSquare (I := I) (linearMaterialPotential (a i) G) x
  let W (i : K) := evaluate (basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (G j) x)) (Funded.covectorSquare (a i))
  have eq : donorBasisRead b ∘ V=W := funext fun i => donorBasisRead_square x b (a i) G hg
  exact LinearIndependent.of_comp (donorBasisRead b) (eq.symm ▸ independent)

/-- Complementary independence is transported from the elected matrix
on the exact paid-name complement to the same material quadratic forms. -/
theorem intrinsic_funding_complement (x : M) (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I₀) Q T)
    (G : FullVertex (OldVertices L A I₀ Q T) (Fin (m+12)) Q T → M → ℝ)
    (hg : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (a : Fin 2) :
    let P := basisFirstMatrix b (fun j => intrinsicScalarFirst (I := I) (G j) x)
    let B := SharpBaseline.fundedSquares layout enabled c name
    let F i := linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (name i)) G
    LinearIndependent ℝ (fun i : {j : Fin q // j ∉ fundedPositions name a} => actualRows P B i.val) →
      LinearIndependent ℝ (fun i : {j : Fin q // j ∉ fundedPositions name a} => intrinsicScalarSquare (I := I) (F i.val) x) := by
  intro P B F h
  let r (i : {j : Fin q // j ∉ fundedPositions name a}) := tableFirst layout enabled (old c) (fallback c) (name i.val)
  exact donor_independence_of_read x b r G hg h

end PhysicalRank

#print axioms funded_purePoint_rank
#print axioms ae_registered_firsts_proportional
#print axioms intrinsic_purePoint_rank
#print axioms intrinsic_funding_complement

end CriticalEmbedding.Coefficients
