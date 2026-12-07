import CriticalEmbedding.Coefficients.RewrittenJetSubmersion
import CriticalEmbedding.Coefficients.CommonSparseSupports

/-! Sparse projection tests for the chart derivatives after old-edge and
bank interventions. The short-rank projections use fixed numerical data;
the large-rank incidence uses their joint coordinates with the original
material and supplementary jet family. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Matrix Manifold MeasureTheory Filter Incidence Incidence.LargeSupport
  Incidence.OldRows Incidence.FundedBaseline Continuation
open scoped Classical Topology ContDiff BigOperators AtlasParameterInstances

variable {D S O U A L B R J E H M : Type*} [Fintype D] [Fintype S] [Fintype O] [Fintype U]
  [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n p q v a : ℕ}

def supplyRawOrder {P Q T I₀ Line : Type*} (inc : Line → P → Prop) :
    (RegisteredInputs L R U (P ⊕ I₀) ⊕ SupplyName inc Q T) ≃
      RegisteredInputs L R U (P ⊕ OldIsolates (I₀ ⊕ Edge inc) Q T) where
  toFun
    | .inl (.inl l) => .inl l
    | .inl (.inr (.inl r)) => .inr (.inl r)
    | .inl (.inr (.inr (.inl u))) => .inr (.inr (.inl u))
    | .inl (.inr (.inr (.inr (.inl p)))) => .inr (.inr (.inr (.inl p)))
    | .inl (.inr (.inr (.inr (.inr i)))) => .inr (.inr (.inr (.inr (.inl (.inl i)))))
    | .inr (.inl e) => .inr (.inr (.inr (.inr (.inl (.inr e)))))
    | .inr (.inr z) => .inr (.inr (.inr (.inr (.inr z))))
  invFun
    | .inl l => .inl (.inl l)
    | .inr (.inl r) => .inl (.inr (.inl r))
    | .inr (.inr (.inl u)) => .inl (.inr (.inr (.inl u)))
    | .inr (.inr (.inr (.inl p))) => .inl (.inr (.inr (.inr (.inl p))))
    | .inr (.inr (.inr (.inr (.inl (.inl i))))) => .inl (.inr (.inr (.inr (.inr i))))
    | .inr (.inr (.inr (.inr (.inl (.inr e))))) => .inr (.inl e)
    | .inr (.inr (.inr (.inr (.inr z)))) => .inr (.inr z)
  left_inv := by rintro ((l | (r | (u | (p | i)))) | (e | z)) <;> rfl
  right_inv := by rintro (l | (r | (u | (p | ((i | e) | z))))) <;> rfl

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The numerical coordinates are untouched while the effective firsts
are read on the true material basis and ordered by the registered input
names. The enumeration needs only the actually used raw slots. -/
def orderedFirstRead (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    FirstTuple W D S E →L[ℝ] W × (RegisteredInputs L R U J → Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ W _).prod (ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (b k)).comp
      ((ContinuousLinearMap.proj (names j)).comp (ContinuousLinearMap.snd ℝ W _)))

theorem orderedFirstRead_surjective (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    Surjective (orderedFirstRead (W := W) b names) := by
  rintro ⟨w,α⟩
  let cov (j : RegisteredInputs L R U J) := (b.constr ℝ (α j)).toContinuousLinearMap
  let col := Function.extend names cov (fun _ => 0)
  refine ⟨(w,col),Prod.ext rfl ?_⟩
  funext j k
  change col (names j) (b k) = α j k
  rw [show col (names j) = cov j from names.injective.extend_apply _ _ j]
  exact b.constr_basis ℝ (α j) k

private theorem postRead_regular {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (V : Set X) (hV : IsOpen V) (F : (Fin p → ℝ) × X → Y) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ V))
    (hl : ∀ t x, x ∈ V → Surjective (fderiv ℝ (fun u => F (u,x)) t)) (T : Y →L[ℝ] Z) (hs : Surjective T) :
    ContDiffOn ℝ ∞ (T ∘ F) (univ ×ˢ V) ∧ ∀ t x, x ∈ V →
      Surjective (fderiv ℝ (fun u => T (F (u,x))) t) := by
  refine ⟨T.contDiff.comp_contDiffOn hF,?_⟩
  intro t x hx
  have hd := (hF.contDiffAt ((isOpen_univ.prod hV).mem_nhds
    (show (t,x) ∈ univ ×ˢ V from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)
  have d : DifferentiableAt ℝ (fun u => F (u,x)) t :=
    hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  change Surjective (fderiv ℝ (T ∘ fun u => F (u,x)) t)
  rw [(T.hasFDerivAt.comp t d.hasFDerivAt).fderiv]
  exact hs.comp (hl t x hx)

def fixedCoords {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : (Fin p → ℝ) ≃L[ℝ] P) : (Fin p → ℝ) ≃L[ℝ] ((Fin 0 → ℝ) × P) :=
  c.trans
    { toFun := fun t => (0,t)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun t => Prod.ext (Subsingleton.elim _ _) rfl
      map_add' := fun t u => Prod.ext (Subsingleton.elim _ _) rfl
      map_smul' := fun r t => Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := continuous_const.prodMk continuous_id
      continuous_invFun := continuous_snd }

def rewriteOpen (center : M) (act : S → Prop) (ρ : S → M → ℝ) : Set E :=
  (extChartAt I center).target ∩ ⋂ i : {i : S // act i}, {x | 0 < ρ i.val ((extChartAt I center).symm x)}

private def fixedFirstRead (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    FirstTuple (Fin 0 → ℝ) D S E →L[ℝ] (RegisteredInputs L R U J → Fin n → ℝ) :=
  (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (RegisteredInputs L R U J → Fin n → ℝ)).comp
    (orderedFirstRead (W := Fin 0 → ℝ) b names)

private theorem fixedFirstRead_onto (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    Surjective (fixedFirstRead b names) := by
  intro j
  obtain ⟨v,hv⟩ := orderedFirstRead_surjective (W := Fin 0 → ℝ) b names (0,j)
  exact ⟨v,congrArg Prod.snd hv⟩

private theorem postRead_on_region {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (V : Set X) (F : (Fin p → ℝ) × X → Y) (T : Y →L[ℝ] Z) (onto : Surjective T)
    (data : IsOpen V ∧ ContDiffOn ℝ ∞ F (univ ×ˢ V) ∧
      ∀ t x, x∈V → Surjective (fderiv ℝ (fun u => F (u,x)) t)) :
    IsOpen V ∧ ContDiffOn ℝ ∞ (T ∘ F) (univ ×ˢ V) ∧
      ∀ t x, x∈V → Surjective (fderiv ℝ (fun u => T (F (u,x))) t) :=
  ⟨data.1,postRead_regular V data.1 F data.2.1 data.2.2 T onto⟩

/-- At a fixed numerical point the parameter remains just the one
original affine scalar array on raw and supply slots. -/
def fixedFirsts (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (center : M) (act : S → Prop) (base : ScalarJets D E → S → E →L[ℝ] ℝ)
    (ρ : S → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S)
    (z : (Fin p → ℝ) × E) : RegisteredInputs L R U J → Fin n → ℝ :=
  fixedFirstRead b names (affineRewriteRaw atlas (fixedCoords coords) f₀ center act (fun _ => base) ρ z)

theorem fixedFirsts_regular (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M) (act : S → Prop)
    (base : ScalarJets D E → S → E →L[ℝ] ℝ) (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    let V := rewriteOpen (I := I) center act ρ
    let F := fixedFirsts atlas coords f₀ center act base ρ b names
    IsOpen V ∧ ContDiffOn ℝ ∞ F (univ ×ˢ V) ∧ ∀ t x, x ∈ V → Surjective (fderiv ℝ (fun u => F (u,x)) t) := by
  intro V F
  let W := Fin 0 → ℝ
  let c₀ : (Fin p → ℝ) ≃L[ℝ] (W × FiniteJetParameters atlas (D ⊕ S)) := fixedCoords coords
  let B₀ (_ : W) := base
  let F₀ : (Fin p → ℝ) × E → FirstTuple W D S E := affineRewriteRaw atlas c₀ f₀ center act B₀ ρ
  let T := fixedFirstRead b names
  have smooth (i : S) : ContDiff ℝ ∞ (fun z : W × ScalarJets D E => B₀ z.1 z.2 i) :=
    ContDiff.comp (g := fun j : ScalarJets D E => base j i) (f := Prod.snd) (hb i) contDiff_snd
  have data : IsOpen V ∧ ContDiffOn ℝ ∞ F₀ (univ ×ˢ V) ∧
      ∀ t x, x∈V → Surjective (fderiv ℝ (fun u => F₀ (u,x)) t) :=
    affineRewriteRaw_regular atlas c₀ f₀ hf center act B₀ smooth ρ hρ
  exact postRead_on_region V F₀ T (fixedFirstRead_onto b names) data

def sparseFrame (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R) :
    (RegisteredInputs L R U J → Fin n → ℝ) →L[ℝ] RectBlock n v :=
  (registeredMaterialOrder ord).comp (registeredSampleMap n (fun i j => w (.inl (i,j)))
    (fun i j => w (.inr (.inl (i,j)))) (fun i j => w (.inr (.inr (.inl (i,j)))))
    (fun i j => w (.inr (.inr (.inr (.inl (i,j)))))) (fun i j => w (.inr (.inr (.inr (.inr (i,j)))))))

/-- Rank three through ten thousand is excluded on the genuine one-mark
firsts of the rewritten array. The fixed numerical register minors give
the shorter effective rectangular variations inside every sparse graph. -/
theorem rewritten_bounded_sparse_null (C : ℕ) (hn : (absoluteBoundedSparseGramFee C).choose ≤ n)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1) (hw : smallNumericalRegisters (J := J) (10000*(Δ+1)) w)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M) (act : S → Prop)
    (base : ScalarJets D E → S → E →L[ℝ] ℝ) (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    let V := rewriteOpen (I := I) center act ρ
    let F := fixedFirsts atlas coords f₀ center act base ρ b names
    let P := fun z => Matrix.of (sparseFrame ord w (F z))
    volume (Prod.fst '' {z ∈ univ ×ˢ V | ∃ T : Matrix (Fin v) (Fin v) ℝ,
      T.IsSymm ∧ T ≠ 0 ∧ (∀ i j, j ∉ star i → T i j = 0) ∧ 3 ≤ T.rank ∧ T.rank ≤ 10000 ∧
        P z*T*(P z).transpose = 0}) = 0 := by
  intro V F P
  obtain ⟨hV,hs,hl⟩ := fixedFirsts_regular atlas coords f₀ hf center act base hb ρ hρ b names
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  let T := sparseFrame (n := n) ord w
  apply boundedRealSparseGram_projection_null C n hn (Nat.sub_le _ _) Δ hΔ
    (by rw [hE]; omega) star hdegree (univ ×ˢ V) (isOpen_univ.prod hV) (T ∘ F) (T.contDiff.comp_contDiffOn hs)
  intro r _ hr i z u hp y hy
  let used := (Finset.univ.biUnion fun k => star (i k)).map ord.toEmbedding
  have hsize : used.card ≤ 10000*(Δ+1) :=
    (sparseStarUnion_card star i ord Δ hdegree).trans (Nat.mul_le_mul_right _ hr)
  obtain ⟨ho,hl',hr'⟩ := hw used hsize
  have hdiff := (hs.contDiffAt ((isOpen_univ.prod hV).mem_nhds hy)).differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (fun t => F (t,y.2)) y.1 :=
    DifferentiableAt.comp (f := fun t : Fin p → ℝ => (t,y.2)) (g := F) y.1 hdiff
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2).differentiableAt
  let G := effectiveSampleRead (a := n) (sparseWitnessRows star i z u)
  have he (t : Fin p → ℝ) : T (F (t,y.2)) = fun a j => registerSynthesis
      (fun i j => w (.inl (i,j))) (fun i j => w (.inr (.inl (i,j)))) (fun i j => w (.inr (.inr (.inl (i,j)))))
      (fun i j => w (.inr (.inr (.inr (.inl (i,j)))))) (fun i j => w (.inr (.inr (.inr (.inr (i,j))))))
      (F (t,y.2)) (ord j) a := by
    funext a j
    exact congrFun (congrFun (registeredSampleMap_apply _ _ _ _ _ (F (t,y.2))) (ord j)) a
  change Surjective (fderiv ℝ (fun t => G (T (F (t,y.2)))) y.1)
  simp_rw [he]
  exact registeredSparseFrame_submersive star i z u ord _ _ _ _ _ (fun t => F (t,y.2)) y.1
    hslice (hl y.1 y.2 hy.2) hp ho hl' hr'

/-- The large formal rank stratum is excluded on the joint numerical
and raw tuple. The finite set of active multipliers is fixed on this
projection. The cutoff functions may later be elected from a countable
menu by taking a union of these null sets. -/
theorem rewritten_large_sparse_null (C : ℕ)
    (hn : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (idx : FullJointCells O U A L B R J n ≃ Fin q)
    (ord : Fin v ≃ RegisteredNames O A B J) (o : Fin (selectedRegisterWidth n) ↪ U)
    (l : Fin (selectedRegisterWidth n) ↪ L) (s : Fin (selectedRegisterWidth n) ↪ R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1)) (hdeg : ∀ i, (star i).card ≤ Δ+1)
    (htotal : (∑ i : Fin v, (star i).card) ≤ C*n*(Nat.sqrt n+1))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ]
      (JointNumberSpace O U A L B R × FiniteJetParameters atlas (D ⊕ S)))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M) (act : S → Prop)
    (base : JointNumberSpace O U A L B R → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ i, ContDiff ℝ ∞ (fun z : JointNumberSpace O U A L B R × ScalarJets D E => base z.1 z.2 i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    let V := rewriteOpen (I := I) center act ρ
    let F := affineRewriteRaw atlas coords f₀ center act base ρ
    let read := (assemblePhysicalJet idx).comp (orderedFirstRead b names)
    let P := fun y => jointFullMaterial idx ord (realCoefficientSlice q (read (F y)))
    volume (Prod.fst '' {y ∈ univ ×ˢ V | ∃ T : Matrix (Fin a) (Fin n) ℂ, T.rank = a ∧
      ∃ Z : Matrix (Fin v) (Fin v) ℂ, Z.IsSymm ∧ 10000 < Z.rank ∧
        (∀ i j, j ∉ star i → Z i j = 0) ∧ (T*P y)*Z*(T*P y).transpose = 0}) = 0 := by
  intro V F read P
  obtain ⟨hV,hs,hl⟩ := affineRewriteRaw_regular atlas coords f₀ hf center act base hb ρ hρ
  have h := postRead_regular V hV F hs hl read ((assemblePhysicalJet_onto idx).comp (orderedFirstRead_surjective b names))
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  exact jointLargeAllComplexPlanes_projection_null C hn ha han idx ord o l s star Δ hΔ hdeg htotal
    V hV (read ∘ F) h.1 h.2 (by rw [hE]; omega)

/-- On the same unaltered parameter space the derivative test for every
short list of genuine registered columns has its required codimension.
The list can contain both surviving readings and moved-edge isolates. -/
theorem ae_rewritten_short_columns {K : ℕ} (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (hw : smallNumericalRegisters (J := J) K w) (hsize : 2*K ≤ n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M) (act : S → Prop)
    (base : ScalarJets D E → S → E →L[ℝ] ℝ) (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    let V := rewriteOpen (I := I) center act ρ
    let F := fixedFirsts atlas coords f₀ center act base ρ b names
    let P := fun z => Matrix.of (sparseFrame ord w (F z))
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ V, ∀ Z : Finset (Fin v), Z.card ≤ K →
      Z.card ≤ ((P (t,y)).submatrix id (Subtype.val : Z → Fin v)).rank + 1 := by
  intro V F P
  obtain ⟨hV,hs,hl⟩ := fixedFirsts_regular atlas coords f₀ hf center act base hb ρ hρ b names
  let Test := {Z : Finset (Fin v) // 2 ≤ Z.card ∧ Z.card ≤ K}
  let order (h : Test) : Fin h.val.card ≃ h.val := Fintype.equivOfCardEq (by simp)
  let select (h : Test) := (order h).toEmbedding.trans (Function.Embedding.subtype _)
  let reg := fun j => w (.inr (.inr j))
  let left := fun i l => w (.inl (i,l))
  let right := fun i r => w (.inr (.inl (i,r)))
  let C₀ (h : Test) := RegisteredShort.selectedRead (n := n) reg left right ord (select h)
  let bad (h : Test) := {t : Fin p → ℝ | ∃ y ∈ V, (Matrix.of (C₀ h (F (t,y)))).rank ≤ h.val.card-2}
  have hbad (h : Test) : volume (bad h) = 0 := by
    have hC := RegisteredShort.selectedRead_surjective (n := n) reg hw left right ord (select h) h.property.2
    have hread := postRead_regular V hV F hs hl (C₀ h) hC
    apply jointFirstRankProjectionNull V hV (C₀ h ∘ F) hread.1 hread.2
    have hd : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
    have ha := h.property.1
    have hb' := h.property.2
    rw [hd,show (h.val.card - (h.val.card - 2)) = 2 by omega]
    omega
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbad)] with t ht
  intro y hy Z hK
  by_cases hsmall : Z.card < 2
  · omega
  let z : Test := ⟨Z,by omega,hK⟩
  let T := (P (t,y)).submatrix id (Subtype.val : Z → Fin v)
  have he : (Matrix.of (C₀ z (F (t,y)))).rank = T.rank := T.rank_submatrix (Equiv.refl (Fin n)) (order z)
  have hno : ¬ (Matrix.of (C₀ z (F (t,y)))).rank ≤ Z.card-2 :=
    fun hh => ht (mem_iUnion.mpr ⟨z,y,hy,hh⟩)
  change Z.card ≤ T.rank+1
  omega

/-- Single-chart two-support kernel test. It is first elected on the
effective affine fields; its formal symmetric arguments and their
actual column supports are universally quantified afterwards. -/
theorem ae_rewritten_union_kernel (Δ : ℕ) (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (hw : smallNumericalRegisters (J := J) (4*(Δ+1)) w) (hsize : 2*(4*(Δ+1)) ≤ n)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M) (act : S → Prop)
    (base : ScalarJets D E → S → E →L[ℝ] ℝ) (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    let V := rewriteOpen (I := I) center act ρ
    let F := fixedFirsts atlas coords f₀ center act base ρ b names
    let P := fun z => Matrix.of (sparseFrame ord w (F z))
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ y ∈ V, ∀ star : Fin v → Finset (Fin v),
      (∀ i, (star i).card ≤ Δ+1) → ∀ Z T : Matrix (Fin v) (Fin v) ℝ,
      Z.IsSymm → T.IsSymm → Z.rank ≤ 2 → T.rank ≤ 2 →
      (∀ i j, j ∉ star i → Z i j = 0) → (∀ i j, j ∉ star i → T i j = 0) →
      Module.finrank ℝ (Funded.supportedFirstKernel (P (t,y)) (OldClassification.columnSet Z ∪ OldClassification.columnSet T)) ≤ 1 := by
  intro V F P
  filter_upwards [ae_rewritten_short_columns ord w hw hsize atlas coords f₀ hf center act base hb ρ hρ b names] with t ht
  intro y hy star hdeg Z T hZ hT hz₀ ht₀ hz' ht'
  exact RegisteredShort.pair_kernel_dim (P (t,y)) Z T hZ hT hz₀ ht₀ star hdeg hz' ht' (ht y hy)

#print axioms rewritten_large_sparse_null
#print axioms rewritten_bounded_sparse_null
#print axioms ae_rewritten_union_kernel

end CriticalEmbedding.Coefficients.FlagStarRows
