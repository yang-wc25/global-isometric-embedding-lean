import CriticalEmbedding.Coefficients.FundedRawScoreInput
import CriticalEmbedding.Coefficients.FundedInertiaReservation
import CriticalEmbedding.Coefficients.IntegerFundedPrefixTables

/-!
# Prefix stalls of the actual restored scalar functions

The first of a rewritten special scalar depends on the raw values as
well as their firsts. The chronological incidence holds this full
readout fixed. The reserve and all remaining ordinary scalar names
come from the original parameter. The special chart maps only require
regularity over the actual source chart of the manifold.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.RewrittenPrefix

open Matrix Set Function Filter Manifold MeasureTheory AffineFundedStall ComplexStall ComplexPrefix
  PhysicalPrefix FundedPrefixInventory MaterialDirection Continuation Incidence FlagStarRows
  Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph Incidence.OldRows
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.MasterGroup Incidence.PhysicalRegister DenseRewrittenFunding DenseFundedCharacters
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Initial

variable {n a d h r m : ℕ} {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype K]

private def specialBlock (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (special : X × Raw K n → Fin h → Fin n → ℝ) (w : X × Raw K n) : ComplexRectBlock h (slots a) :=
  fun i => squareRow ((Matrix.of (graphPlane e graph w.1)).mulVec (realCoefficientSlice n (special w i)))

def chartTable (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (special : X × Raw K n → Fin h → Fin n → ℝ) (saved : Fin r → K) (w : X × Raw K n) : Mark (h+r) a n :=
  (appendOrdinary (specialBlock e graph special w) (Matrix.of (graphPlane e graph w.1))
    (realBlockSlice r n (reserveFirst saved w)),graphPlane e graph w.1)

/-- Exact restricted material rows, including the special firsts read from
the whole first jet and the independently saved ordinary reserve. -/
theorem chartTable_restricted (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (special : X × Raw K n → Fin h → Fin n → ℝ) (saved : Fin r → K) (w : X × Raw K n) :
    (chartTable e graph special saved w).1 = restrictedInitial (Matrix.of (graphPlane e graph w.1))
      (withReserve (fun i => ordinaryRow (realCoefficientSlice n (special w i))) (reserveFirst saved w)) := by
  rw [restrictedInitial_withReserve]
  let T := Matrix.of (graphPlane e graph w.1)
  let C := fun i => ordinaryRow (realCoefficientSlice n (special w i))
  have block : specialBlock e graph special w=restrictedInitial T C := by
    funext i l
    exact (restricted_square T (realCoefficientSlice n (special w i)) l).symm
  exact congrArg (fun block => appendOrdinary block T
    (fun j => realCoefficientSlice n (reserveFirst saved w j))) block

private theorem chartTable_smooth (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (hg : ContDiff ℝ ∞ graph) (special : X × Raw K n → Fin h → Fin n → ℝ) (U : Set (X × Raw K n))
    (hs : ContDiffOn ℝ ∞ special U) (saved : Fin r → K) : ContDiffOn ℝ ∞ (chartTable e graph special saved) U := by
  let T := fun w : X × Raw K n => graphPlane e graph w.1
  have hT : ContDiff ℝ ∞ T := (contDiff_graphPlane e graph hg).comp contDiff_fst
  have hB : ContDiffOn ℝ ∞ (specialBlock e graph special) U := by
    apply contDiffOn_pi.mpr
    intro i
    apply (contDiff_squareRow.restrict_scalars ℝ).comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro j
    change ContDiffOn ℝ ∞ (fun w : X × Raw K n => ∑ l, T w j l * realCoefficientSlice n (special w i) l) U
    exact ContDiffOn.sum fun l _ => ((contDiff_pi.mp (contDiff_pi.mp hT j) l).contDiffOn).mul
      (contDiffOn_pi.mp ((realCoefficientSlice n).contDiff.comp_contDiffOn (contDiffOn_pi.mp hs i)) l)
  have h₁ : ContDiff ℂ ∞ (@Prod.fst (ComplexRectBlock h (slots a)) (ComplexRectBlock a n)) := contDiff_fst
  have h₂ : ContDiff ℂ ∞ (@Prod.snd (ComplexRectBlock h (slots a)) (ComplexRectBlock a n)) := contDiff_snd
  have hb := (contDiff_causalTable (l := r) (@Prod.fst _ _) (@Prod.snd _ _) h₁ h₂).restrict_scalars ℝ
  have hr := (realBlockSlice r n).contDiff.comp (contDiff_reserveFirst (X := X) saved)
  exact (hb.comp_contDiffOn ((hB.prodMk hT.contDiffOn).prodMk hr.contDiffOn)).prodMk hT.contDiffOn

end Initial

section Projection

variable {E H M X K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype N] [Fintype K] {n p a d h r m : ℕ}

/-- The actual outside values and firsts may enter the initial rows
through any smooth chart read. Their derivative is fixed when lifting
all remaining ordinary slots in the chronological pencil argument. -/
theorem ae_chartTable_stalls (C : ℕ) (hn : (absoluteComplexStallRealFee C).choose ≤ n)
    (hdim : Module.finrank ℝ X ≤ 5*n+n/20+C*(Nat.sqrt n+1))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E) (c : M)
    (foot : X →L[ℝ] E) (names : K ⊕ Fin m ↪ N) (saved : Fin r → K)
    (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d) (hg : ContDiff ℝ ∞ graph)
    (special : X × Raw K n → Fin h → Fin n → ℝ)
    (hs : ContDiffOn ℝ ∞ special ((foot ⁻¹' (extChartAt I c).target) ×ˢ univ)) :
    let raw := affineMaterialReadings A coords f₀ b c
    let input := markedInputs raw foot names
    let jet := ordinaryInputs raw foot names
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x : X, foot x ∈ (extChartAt I c).target →
      Reserve (Nat.sqrt n+1) (reserveFirst saved (input (t,x))) →
      stallCount (Nat.sqrt n+1) (chartTable e graph special saved (input (t,x))) (jet (t,x)) < 32*(Nat.sqrt n+1) := by
  intro raw input jet
  let S := Nat.sqrt n+1
  let U := (evaluate (p := p) foot) ⁻¹' ((univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target)
  let O : Set (X × Raw K n) := (foot ⁻¹' (extChartAt I c).target) ×ˢ univ
  let table := chartTable e graph special saved
  let bank := table ∘ input
  let B := @Prod.fst (ComplexRectBlock (h+r) (slots a)) (ComplexRectBlock a n)
  let T := @Prod.snd (ComplexRectBlock (h+r) (slots a)) (ComplexRectBlock a n)
  obtain ⟨hU,hjet,hinput,hlift⟩ := affine_readers A coords f₀ hf b c foot names
  have hO : IsOpen O := ((isOpen_extChartAt_target (I := I) c).preimage foot.continuous).prod isOpen_univ
  have hmap : MapsTo input U O := fun z hz => ⟨hz.2,mem_univ _⟩
  have htable := chartTable_smooth e graph hg special O hs saved
  have hbank : ContDiffOn ℝ ∞ bank U := htable.comp hinput hmap
  have lift (z) (hz : z ∈ U) (w : Fin m → Fin n → ℝ) : ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = w ∧ fderiv ℝ bank z (t,0) = 0 := by
    obtain ⟨t,ht,hi⟩ := hlift z hz w
    have hd := (htable.contDiffAt (hO.mem_nhds (hmap hz))).differentiableAt (by simp)
    have hdi := (hinput.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    refine ⟨t,ht,?_⟩
    rw [show fderiv ℝ bank z = _ from (hd.hasFDerivAt.comp z hdi.hasFDerivAt).fderiv]
    change fderiv ℝ table (input z) (fderiv ℝ input z (t,0)) = 0
    rw [hi,map_zero]
  have hfee := (absoluteComplexStallRealFee C).choose_spec n hn S (Nat.lt_succ_sqrt' n).le le_rfl
  have hnul := highRankPatterns_projection_null B T contDiff_fst contDiff_snd jet bank U hU hjet hbank lift
    (quarterRoot_radical_budget S) (hdim.trans_lt hfee)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnul] with t ht
  intro x hx hr
  by_contra! hcount
  let z := (t,x)
  let w := input z
  let F := realBlockSlice m n (jet z)
  obtain ⟨u,ch,hu⟩ := select_funded (S/4) (32*S) (specialBlock e graph special w) e (Matrix.of (graph x))
    (reserveFirst saved w) hr F hcount
  apply ht
  refine ⟨z,⟨⟨mem_univ _,hx⟩,u,ch,?_⟩,rfl⟩
  intro i
  obtain ⟨_,_,hp,hq,_⟩ := hu i
  exact ⟨hp,hq⟩

end Projection

section Named

variable {E H M N K W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [Fintype N] [Fintype K] [Fintype W] {n q p a d : ℕ}

private def outsideName {m : ℕ} (fresh : Fin m ↪ N) (names : K → N)
    (hne : ∀ k i, names k ≠ fresh i) (k : K) : Outside fresh :=
  ⟨names k,fun ⟨i,h⟩ => hne k i h.symm⟩

/-- The fully chronological system on the actual global scalar functions. -/
def actualChartTable (b : Module.Basis (Fin n) ℝ E) (c : M) (F : Fin q → M → ℝ)
    (slot : W ↪ Fin q) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (del : Finset (Fin q))
    (e : (Fin a ⊕ Fin d) ≃ Fin n) (G : ComplexRectBlock a d) (x : E) :=
  let jet (i : Fin q) (j : Fin n) := fderiv ℝ (F i ∘ (extChartAt I c).symm) x (b j)
  let T := materialGraphPlane e (Matrix.of G)
  restrictedInitial T (fun i => ordinaryRow (realCoefficientSlice n (jet (initial slot reserve del i))))

def actualChartStalls (b : Module.Basis (Fin n) ℝ E) (c : M) (F : Fin q → M → ℝ)
    (slot : W ↪ Fin q) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (del : Finset (Fin q))
    (e : (Fin a ⊕ Fin d) ≃ Fin n) (G : ComplexRectBlock a d) (x : E) : ℕ :=
  let jet (i : Fin q) (j : Fin n) := fderiv ℝ (F i ∘ (extChartAt I c).symm) x (b j)
  let T := materialGraphPlane e (Matrix.of G)
  largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of (actualChartTable (I := I) b c F slot reserve del e G x)).mulVecLin.ker
    (List.ofFn fun i => reading T (realCoefficientSlice n (jet (slot (remainingNames slot reserve del i)))))

/-- One scalar family with fixed smooth nonlinear protected potentials.
Its ordinary coordinates are real original scalar coordinates, while the
entire derivative of the protected potential is computed on the chart.
Only the open material chart is used in the incidence projection. -/
theorem ae_named_chart_stalls (Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (ha : a ≤ n) (hd : d ≤ 2)
    (slot : W ↪ Fin q) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (label : W ↪ N)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (names : K ⊕ OrdinaryScoreName (ordinary slot)ᶜ ↪ N) (hdis : ∀ k j, names (.inl k) ≠ label j)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (F : (Fin p → ℝ) → Fin q → M → ℝ)
    (hsp : ∀ t, namedPotential (ordinary slot)ᶜ names recipe (affineGlobalField A f₀ (coords t)) = F t)
    (hor : ∀ t i, F t (slot i) = affineGlobalField A f₀ (coords t) (label i)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (del : Finset (Fin q)),
      del.card ≤ Cdrop*(Nat.sqrt n+1) → ∀ (e : (Fin a ⊕ Fin d) ≃ Fin n) (x : E), x ∈ (extChartAt I (c : M)).target →
        ∀ G : ComplexRectBlock a d, actualChartStalls (I := I) b (c : M) (F t) slot reserve del e G x < 32*(Nat.sqrt n+1) := by
  let X := GraphMark E (Fin 0 → ℝ) a d
  let foot : X →L[ℝ] E := ContinuousLinearMap.fst ℝ _ _
  let graph (u : X) := u.2.2
  have hg : ContDiff ℝ ∞ graph := contDiff_snd.comp contDiff_snd
  have hdim := graph_mark_bill (Y := Fin 0 → ℝ) b ha hd 0 (by simp)
  have sectionAt (c : A.centers) (del : Finset (Fin q)) (e : (Fin a ⊕ Fin d) ≃ Fin n) :
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (x : E), x ∈ (extChartAt I (c : M)).target →
        ∀ G : ComplexRectBlock a d,
        let raw := affineMaterialReadings A coords f₀ b (c : M) (t,x)
        Reserve (Nat.sqrt n+1) (fun j => (raw (label (reserveNames slot reserve del j))).2) →
        actualChartStalls (I := I) b (c : M) (F t) slot reserve del e G x < 32*(Nat.sqrt n+1) := by
    let fresh := freshLabels slot reserve del label
    let obs := splitNames fresh
    let saved := savedLabels slot reserve del label
    let anc (k : K) : Outside fresh := outsideName fresh (fun k => names (.inl k))
      (fun k i => hdis k (remainingNames slot reserve del i)) k
    let U := (foot ⁻¹' (extChartAt I (c : M)).target) ×ˢ (univ : Set (Raw (Outside fresh) n))
    let data (w : X × Raw (Outside fresh) n) : E × Raw K n := (foot w.1,fun k => w.2 (anc k))
    let special (w : X × Raw (Outside fresh) n) (i : Fin (specials slot del).card) :=
      protectedChartFirst (I := I) b (c : M) (recipe (ordered (specials slot del) i)) (data w)
    have hdata : ContDiff ℝ ∞ data :=
      (foot.contDiff.comp contDiff_fst).prodMk
        (contDiff_pi.mpr fun k => (contDiff_apply ℝ _ (anc k)).comp contDiff_snd)
    have hs : ContDiffOn ℝ ∞ special U := by
      apply contDiffOn_pi.mpr
      intro i
      exact (protectedChartFirst_smooth b (c : M) _ (hr _)).comp hdata.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
    have h := ae_chartTable_stalls 0 hn hdim A coords f₀ hf b (c : M) foot obs saved e graph hg special hs
    filter_upwards [h] with t ht
    intro x hx G raw hsaved
    let y : X := (x,(0,G))
    let input := markedInputs (affineMaterialReadings A coords f₀ b (c : M)) foot obs (t,y)
    let ordinaryJet := ordinaryInputs (affineMaterialReadings A coords f₀ b (c : M)) foot obs (t,y)
    have use := ht y hx hsaved
    let jet (i : Fin q) (j : Fin n) := fderiv ℝ (F t i ∘ (extChartAt I (c : M)).symm) x (b j)
    have hsrow (i : Fin (specials slot del).card) : special input i = jet (ordered (specials slot del) i) := by
      let j := ordered (specials slot del) i
      have hj : j ∈ (ordinary slot)ᶜ := Finset.mem_compl.mpr
        (specials_not_ordinary slot del (ordered_mem _ i))
      have hfirst := protectedChartFirst_affine A coords f₀ hf b (c : M) (ordinary slot)ᶜ names recipe hr t x hx j hj
      dsimp only at hfirst
      rw [hsp t] at hfirst
      exact hfirst
    have hordinary (i : W) : jet (slot i) = (raw (label i)).2 := by
      dsimp only [jet]
      rw [hor]
      rfl
    have hfresh (i) : ordinaryJet i = jet (slot (remainingNames slot reserve del i)) :=
      (hordinary _).symm
    let B := chartTable e graph special saved input
    have hB : B.1 = actualChartTable (I := I) b (c : M) (F t) slot reserve del e G x := by
      unfold actualChartTable
      dsimp only
      rw [show B.1 = _ from chartTable_restricted e graph special saved input]
      apply congrArg (restrictedInitial (materialGraphPlane e (Matrix.of G)))
      funext j
      obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective j
      cases k with
      | inl i =>
        rw [initial_left]
        simp only [withReserve,Equiv.symm_apply_apply,Sum.elim_inl]
        change ordinaryRow (realCoefficientSlice n (special input i)) =
          ordinaryRow (realCoefficientSlice n (jet (ordered (specials slot del) i)))
        exact congrArg (fun v => ordinaryRow (realCoefficientSlice n v)) (hsrow i)
      | inr i =>
        rw [initial_right]
        simp only [withReserve,Equiv.symm_apply_apply,Sum.elim_inr]
        exact congrArg (fun v => ordinaryRow (realCoefficientSlice n v))
          (hordinary (reserveNames slot reserve del i)).symm
    change largePrefixStalls ((Nat.sqrt n+1)/4) (Matrix.of B.1).mulVecLin.ker
      (List.ofFn fun i => reading (materialGraphPlane e (Matrix.of G)) (realCoefficientSlice n (ordinaryJet i))) < _ at use
    rw [hB] at use
    simpa only [actualChartStalls,hfresh] using use
  have all : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (del : Finset (Fin q))
      (e : (Fin a ⊕ Fin d) ≃ Fin n), ∀ x ∈ (extChartAt I (c : M)).target, ∀ G : ComplexRectBlock a d,
      Reserve (Nat.sqrt n+1) (fun j => (affineMaterialReadings A coords f₀ b (c : M) (t,x)
        (label (reserveNames slot reserve del j))).2) →
      actualChartStalls (I := I) b (c : M) (F t) slot reserve del e G x < 32*(Nat.sqrt n+1) :=
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun del => ae_all_iff.mpr fun e => sectionAt c del e
  filter_upwards [all,ae_physical_reserve Cdrop slot reserve label A coords f₀ hf b hreserve] with t ht hres
  intro c del hdel e x hx G
  exact ht c del e x hx G (hres c del hdel x hx)

end Named

section IntegerTables

variable {I₀ V U Mark E H M : Type*} [Fintype I₀] [Fintype V] [Fintype U] [Fintype Mark]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n q p a d : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- A prefix statement entirely on the true restored scalar list.
The matrix of the special rows includes the translated old flags, both
paid registers, and the derivatives of their cutoffs. -/
def RestoredPrefixPass (Cdrop : ℕ) (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) (A : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (F : Fin q → M → ℝ) : Prop :=
  ∀ (c : A.centers) (del : Finset (Fin q)), del.card ≤ Cdrop*(Nat.sqrt n+1) →
    ∀ (a d : ℕ), a ≤ n → d ≤ 2 → ∀ (e : (Fin a ⊕ Fin d) ≃ Fin n)
      (x : E), x ∈ (extChartAt I (c : M)).target → ∀ G : ComplexRectBlock a d,
      actualChartStalls (I := I) b (c : M) F (ordinarySlot name) reserve del e G x < 32*(Nat.sqrt n+1)

/-- One restored candidate, including its actual integer shifts and
nonconstant terms, is generic on the originally supplied affine family. -/
theorem ae_restored_prefix (Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : ScoreAxes V U ≃ Fin (n/20)) {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n)
    (name : Fin q ≃ FullPositions n pos I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), RestoredPrefixPass Cdrop pos name reserve A b
      (restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t))) := by
  let F (t : Fin p → ℝ) := restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t))
  let label : I₀ ↪ Original n I₀ V U ⊕ Supplies pos := ordinaryRawInput.trans Function.Embedding.inl
  let dim₁ := {a : ℕ // a ≤ n}
  let dim₂ := {d : ℕ // d ≤ 2}
  have hall : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (a : dim₁) (d : dim₂),
      ∀ (c : A.centers) (del : Finset (Fin q)), del.card ≤ Cdrop*(Nat.sqrt n+1) →
      ∀ (e : (Fin a.val ⊕ Fin d.val) ≃ Fin n) (x : E), x ∈ (extChartAt I (c : M)).target →
        ∀ G : ComplexRectBlock a.val d.val, actualChartStalls (I := I) b (c : M) (F t)
          (ordinarySlot name) reserve del e G x < 32*(Nat.sqrt n+1) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun d => ?_
    exact ae_named_chart_stalls Cdrop hn hreserve a.property d.property (ordinarySlot name) reserve label
      A coords f₀ hf b (fundedScoreNames pos name) (fundedScoreNames_special_ne_ordinary pos name)
      (fundedProtectedRecipe pos axis z m name ρ θ) (fundedProtectedRecipe_smooth pos axis z m name ρ θ hρ hθ) F
      (fun t => fundedNamedPotential_eq pos axis z m name ρ θ _) (fun t => FundedInertia.restored_ordinary pos axis z m name ρ θ _)
  filter_upwards [hall] with t ht
  intro c del hdel a d ha hd e x hx G
  exact ht ⟨a,ha⟩ ⟨d,hd⟩ c del hdel e x hx G

/-- All potential integer choices and both independently chosen countable
cutoff libraries are tested at one material parameter. This permits the
cutoff selection and the final neighborhood to depend on that parameter. -/
theorem ae_candidate_rewritten_prefix (Cdrop : ℕ) (hn : (absoluteComplexStallRealFee 0).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (pos : 0<n)
    (axis : ScoreAxes V U ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (name : Fin q ≃ FullPositions n pos I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable) (bank : Set (Fin 2 → M → ℝ)) (hbank : bank.Countable)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ ρ ∈ old, (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) →
      ∀ θ ∈ bank, (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) →
      ∀ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
        IsCandidatePair pos axis T Nmin z m → RestoredPrefixPass Cdrop pos name reserve A b
          (restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t))) := by
  let Old := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)}
  let BankCut := {θ : Fin 2 → M → ℝ | θ ∈ bank ∧ ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)}
  letI : Countable Old := (hold.mono (fun _ h => h.1)).to_subtype
  letI : Countable BankCut := (hbank.mono (fun _ h => h.1)).to_subtype
  have hall : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (r : Old) (s : BankCut)
      (i : RegionIndex n pos U V (Bank n)) (j : MasterIndex n),
      RestoredPrefixPass Cdrop pos name reserve A b (restoredScalarList pos axis (candidate pos axis T Nmin i)
        (masterCandidate j) name r.val s.val (affineGlobalField A f₀ (coords t))) :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun s => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_restored_prefix Cdrop hn hreserve pos axis (candidate pos axis T Nmin i) (masterCandidate j)
        name reserve r.val s.val r.property.2 s.property.2 A coords f₀ hf b
  filter_upwards [hall] with t ht
  rintro ρ hr₀ hr θ hs₀ hs z m ⟨i,j,rfl,rfl⟩
  exact ht ⟨ρ,hr₀,hr⟩ ⟨θ,hs₀,hs⟩ i j

end IntegerTables

#print axioms chartTable_restricted
#print axioms ae_chartTable_stalls
#print axioms ae_named_chart_stalls
#print axioms ae_restored_prefix
#print axioms ae_candidate_rewritten_prefix

end CriticalEmbedding.Coefficients.RewrittenPrefix
