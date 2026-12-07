import CriticalEmbedding.Coefficients.FundedPrefixInventory
import CriticalEmbedding.Coefficients.ComplexPrefixElection

/-!
# The 32S election on the original affine scalar family

The special readings are material firsts with their actual coefficients;
the reserve consists of separate unchanged scalar firsts. The chronological
ordinary list comes from the same affine atlas. Its derivative varies
every ordinary covector while fixing all values and firsts used by the
material recipe. The quotient chart varies in the marked base.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.AffineFundedStall

open Function Set Matrix MeasureTheory Manifold ComplexPrefix ComplexStall PhysicalPrefix
  CriticalEmbedding.Incidence Continuation FundedPrefixInventory
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Material

variable {X K : Type*} [Fintype K] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {h r n a d : ℕ}

abbrev Raw (K : Type*) (n : ℕ) := K → ℝ × (Fin n → ℝ)

def graphPlane (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (x : X) : ComplexRectBlock a n := materialGraphPlane e (Matrix.of (graph x))

theorem contDiff_graphPlane (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (hg : ContDiff ℝ ∞ graph) : ContDiff ℝ ∞ (graphPlane e graph) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  cases hh : e.symm j with
  | inl l =>
    change ContDiff ℝ ∞ fun x : X => Matrix.fromCols (1 : Matrix (Fin a) (Fin a) ℂ)
      (Matrix.of (graph x)) i (e.symm j)
    rw [hh]
    exact contDiff_const
  | inr l =>
    change ContDiff ℝ ∞ fun x : X => Matrix.fromCols (1 : Matrix (Fin a) (Fin a) ℂ)
      (Matrix.of (graph x)) i (e.symm j)
    rw [hh]
    exact contDiff_pi.mp (contDiff_pi.mp hg i) l

/-- A special name reads the first of its own original material linear
combination. Its coefficients may depend on all the fixed special jets
and on the marking, including the material base point. -/
def specialFirst (weights : X × Raw K n → Fin h → K → ℝ) (z : X × Raw K n) : Fin h → Fin n → ℝ :=
  fun i j => ∑ k, weights z i k * (z.2 k).2 j

theorem contDiff_specialFirst (weights : X × Raw K n → Fin h → K → ℝ) (hw : ContDiff ℝ ∞ weights) :
    ContDiff ℝ ∞ (specialFirst weights) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact ContDiff.sum fun k _ => (contDiff_pi.mp (contDiff_pi.mp hw i) k).mul
    (((contDiff_apply ℝ (fun _ : Fin n => ℝ) j).comp contDiff_snd).comp
      ((contDiff_apply ℝ (fun _ : K => ℝ × (Fin n → ℝ)) k).comp contDiff_snd))

def reserveFirst (saved : Fin r → K) (z : X × Raw K n) : Fin r → Fin n → ℝ := fun i => (z.2 (saved i)).2

theorem contDiff_reserveFirst (saved : Fin r → K) : ContDiff ℝ ∞ (reserveFirst (X := X) (n := n) saved) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_snd.comp ((contDiff_apply ℝ (fun _ : K => ℝ × (Fin n → ℝ)) (saved i)).comp contDiff_snd)

def specialBlock (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (weights : X × Raw K n → Fin h → K → ℝ) (z : X × Raw K n) : ComplexRectBlock h (slots a) :=
  fun i => squareRow ((Matrix.of (graphPlane e graph z.1)).mulVec (realCoefficientSlice n (specialFirst weights z i)))

theorem contDiff_specialBlock (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (hg : ContDiff ℝ ∞ graph) (weights : X × Raw K n → Fin h → K → ℝ) (hw : ContDiff ℝ ∞ weights) :
    ContDiff ℝ ∞ (specialBlock e graph weights) := by
  have hT := (contDiff_graphPlane e graph hg).comp (contDiff_fst : ContDiff ℝ ∞ (@Prod.fst X (Raw K n)))
  have hraw := contDiff_specialFirst weights hw
  apply contDiff_pi.mpr
  intro i
  apply (contDiff_squareRow.restrict_scalars ℝ).comp
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ∞ fun z : X × Raw K n =>
    ∑ l, graphPlane e graph z.1 j l * (realCoefficientSlice n (specialFirst weights z i)) l
  exact ContDiff.sum fun l _ => (contDiff_pi.mp (contDiff_pi.mp hT j) l).mul
    (contDiff_pi.mp ((realCoefficientSlice n).contDiff.comp (contDiff_pi.mp hraw i)) l)

def recipe (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (weights : X × Raw K n → Fin h → K → ℝ) (saved : Fin r → K)
    (z : X × Raw K n) : Mark (h+r) a n :=
  (appendOrdinary (specialBlock e graph weights z) (Matrix.of (graphPlane e graph z.1))
      (realBlockSlice r n (reserveFirst saved z)),graphPlane e graph z.1)

theorem contDiff_recipe (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (hg : ContDiff ℝ ∞ graph) (weights : X × Raw K n → Fin h → K → ℝ) (hw : ContDiff ℝ ∞ weights)
    (saved : Fin r → K) : ContDiff ℝ ∞ (recipe e graph weights saved) := by
  have hb : ContDiff ℂ ∞ (@Prod.fst (ComplexRectBlock h (slots a)) (ComplexRectBlock a n)) := contDiff_fst
  have ht : ContDiff ℂ ∞ (@Prod.snd (ComplexRectBlock h (slots a)) (ComplexRectBlock a n)) := contDiff_snd
  have ha := (contDiff_causalTable (l := r) (@Prod.fst _ _) (@Prod.snd _ _) hb ht).restrict_scalars ℝ
  have hT := (contDiff_graphPlane e graph hg).comp (contDiff_fst : ContDiff ℝ ∞ (@Prod.fst X (Raw K n)))
  have hs := contDiff_specialBlock e graph hg weights hw
  have hr := (realBlockSlice r n).contDiff.comp (contDiff_reserveFirst (X := X) saved)
  exact (ha.comp ((hs.prodMk hT).prodMk hr)).prodMk hT

/-- The displayed special row is exactly the restriction of the genuine
ambient square. The full initial table includes every retained reserve
first as an additional ambient square, in the prescribed order. -/
theorem recipe_eq_restricted (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d)
    (weights : X × Raw K n → Fin h → K → ℝ) (saved : Fin r → K) (z : X × Raw K n) :
    let T := Matrix.of (graphPlane e graph z.1)
    let C := fun i => MaterialDirection.ordinaryRow (realCoefficientSlice n (specialFirst weights z i))
    (recipe e graph weights saved z).1 =
      MaterialDirection.restrictedInitial T (MaterialDirection.withReserve C (reserveFirst saved z)) := by
  dsimp only
  rw [MaterialDirection.restrictedInitial_withReserve]
  let T := Matrix.of (graphPlane e graph z.1)
  let C := fun i => MaterialDirection.ordinaryRow (realCoefficientSlice n (specialFirst weights z i))
  have hblock : specialBlock e graph weights z = MaterialDirection.restrictedInitial T C := by
    funext i l
    exact (MaterialDirection.restricted_square T (realCoefficientSlice n (specialFirst weights z i)) l).symm
  exact congrArg (fun block => appendOrdinary block T (fun j => realCoefficientSlice n (reserveFirst saved z j))) hblock

end Material

section Affine

variable {E H M X K J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype K] [Fintype J]
variable {p n m : ℕ}

/-- Pull the original atlas firsts to a moving marked point. All
additional plane, phase and shift coordinates remain part of X. -/
def evaluate (base : X →L[ℝ] E) :
    ((Fin p → ℝ) × X) →L[ℝ] ((Fin p → ℝ) × E) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (base.comp (ContinuousLinearMap.snd ℝ _ _))

def markedInputs (raw : (Fin p → ℝ) × E → Raw J n) (base : X →L[ℝ] E)
    (names : K ⊕ Fin m ↪ J) (z : (Fin p → ℝ) × X) : X × Raw K n :=
  (z.2,specialJetReadout names (raw (evaluate base z)))

def ordinaryInputs (raw : (Fin p → ℝ) × E → Raw J n) (base : X →L[ℝ] E)
    (names : K ⊕ Fin m ↪ J) (z : (Fin p → ℝ) × X) : Fin m → Fin n → ℝ :=
  ordinaryFirstReadout names (raw (evaluate base z))

/-- The original affine jet map gives the whole-ordinary lift, holding
all inputs of the marked material recipe fixed. The directions are
taken only in the original real parameter coordinates. -/
theorem affine_readers (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J) (f₀ : J → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E) (c : M)
    (base : X →L[ℝ] E) (names : K ⊕ Fin m ↪ J) :
    let raw := affineMaterialReadings A coords f₀ basis c
    let O := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target
    let U := (evaluate base) ⁻¹' O
    let jet := ordinaryInputs raw base names
    let inputs := markedInputs raw base names
    IsOpen U ∧ ContDiffOn ℝ ∞ jet U ∧ ContDiffOn ℝ ∞ inputs U ∧
      ∀ z ∈ U, ∀ w : Fin m → Fin n → ℝ, ∃ t : Fin p → ℝ,
        fderiv ℝ jet z (t,0) = w ∧ fderiv ℝ inputs z (t,0) = 0 := by
  intro raw O U jet inputs
  let ev := evaluate (p := p) base
  let sp := specialJetReadout names (E := Fin n → ℝ)
  let ord := ordinaryFirstReadout names (E := Fin n → ℝ)
  have hO : IsOpen O := isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)
  have hU : IsOpen U := hO.preimage ev.continuous
  obtain ⟨hs,hu⟩ := affineMaterialReadings_regular A coords f₀ hf basis c
  have hr : ContDiffOn ℝ ∞ (raw ∘ ev) U := hs.comp ev.contDiff.contDiffOn (fun _ hz => hz)
  refine ⟨hU,ord.contDiff.comp_contDiffOn hr,contDiff_snd.contDiffOn.prodMk
    (sp.contDiff.comp_contDiffOn hr),?_⟩
  intro z hz w
  have hD : DifferentiableAt ℝ raw (ev z) := (hs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  let point := (ev z).2
  let sectionRaw := fun t => raw (t,point)
  have hsec := hD.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 point)
  have hsub : Surjective (fderiv ℝ sectionRaw z.1) := hu (ev z) hz
  obtain ⟨t,hspec,hord⟩ := selectOrdinaryFirsts_fix_special names sectionRaw z.1 hsec.differentiableAt hsub w
  have ho := (ord.hasFDerivAt.comp z.1 hsec).fderiv
  have hs' := (sp.hasFDerivAt.comp z.1 hsec).fderiv
  change fderiv ℝ (fun t => sp (raw (t,point))) z.1 t = 0 at hspec
  change fderiv ℝ (fun t => ord (raw (t,point))) z.1 t = w at hord
  change fderiv ℝ (ord ∘ raw ∘ (fun t => (t,point))) z.1 t = w at hord
  change fderiv ℝ (sp ∘ raw ∘ (fun t => (t,point))) z.1 t = 0 at hspec
  rw [ho] at hord
  rw [hs'] at hspec
  have he' := hD.hasFDerivAt.comp z ev.hasFDerivAt
  refine ⟨t,?_,?_⟩
  · have hh : fderiv ℝ jet z = _ := (ord.hasFDerivAt.comp z he').fderiv
    rw [hh]
    change ord (fderiv ℝ raw (ev z) (t,base 0)) = w
    rw [map_zero]
    exact hord
  · have hh : fderiv ℝ inputs z = _ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk
      (sp.hasFDerivAt.comp z he')).fderiv
    rw [hh]
    change ((0 : X),sp (fderiv ℝ raw (ev z) (t,base 0))) = 0
    rw [map_zero]
    exact Prod.ext rfl hspec

end Affine

section Election

variable {E H M X K J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype K] [Fintype J]
variable {p n m h r a d : ℕ}

def stallCount (S : ℕ) (bank : Mark (h+r) a n) (first : Fin m → Fin n → ℝ) : ℕ :=
  largePrefixStalls (S/4) (Matrix.of bank.1).mulVecLin.ker
    (List.ofFn fun j => reading (Matrix.of bank.2) (realCoefficientSlice n (first j)))

/-- Excessive chronological stalls produce one of the joint patterns at
the *same* first tuple and the *same* material mark. The reserve supplies
the rank floor by testing actual rows of the prefix. -/
theorem excess_is_pattern {P V K : Type*} [Fintype K] {p S : ℕ}
    (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : V → ComplexRectBlock a d)
    (weights : V × Raw K n → Fin h → K → ℝ) (saved : Fin r → K)
    (inputs : (Fin p → ℝ) × P → V × Raw K n)
    (jet : (Fin p → ℝ) × P → Fin m → Fin n → ℝ) (U : Set ((Fin p → ℝ) × P))
    (z : (Fin p → ℝ) × P) (hz : z ∈ U) (hs : Reserve S (reserveFirst saved (inputs z)))
    (hc : 32*S ≤ stallCount S (recipe e graph weights saved (inputs z)) (jet z)) :
    z ∈ highRankPatterns (@Prod.fst (ComplexRectBlock (h+r) (slots a)) (ComplexRectBlock a n))
      (@Prod.snd (ComplexRectBlock (h+r) (slots a)) (ComplexRectBlock a n))
      jet (recipe e graph weights saved ∘ inputs) U (32*S) (S/4) (S+3) := by
  let w := inputs z
  let T := Matrix.of (graphPlane e graph w.1)
  let B := specialBlock e graph weights w
  let reserve := reserveFirst saved w
  let first := realBlockSlice m n (jet z)
  obtain ⟨u,ch,hu⟩ := select_funded (S/4) (32*S) B e (Matrix.of (graph w.1)) reserve hs first hc
  refine ⟨hz,u,ch,?_⟩
  intro i
  obtain ⟨_,_,hr,hq,_⟩ := hu i
  exact ⟨hr,hq⟩

/-- Genuine original real raw parameters for which every marked quotient
has fewer than 32S chronological stalls when its physical reserve is
good. Neither a lift nor an independently adjustable future first is
an input to the statement. -/
theorem ae_affine_stalls (C : ℕ) (hn : (absoluteComplexStallRealFee C).choose ≤ n)
    (hdim : Module.finrank ℝ X ≤ 5*n+n/20+C*(Nat.sqrt n+1))
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J)
    (f₀ : J → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (basis : Module.Basis (Fin n) ℝ E) (c : M) (base : X →L[ℝ] E)
    (names : K ⊕ Fin m ↪ J) (saved : Fin r → K)
    (e : (Fin a ⊕ Fin d) ≃ Fin n) (graph : X → ComplexRectBlock a d) (hg : ContDiff ℝ ∞ graph)
    (weights : X × Raw K n → Fin h → K → ℝ) (hw : ContDiff ℝ ∞ weights) :
    let raw := affineMaterialReadings A coords f₀ basis c
    let input := markedInputs raw base names
    let jet := ordinaryInputs raw base names
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x : X, base x ∈ (extChartAt I c).target →
      Reserve (Nat.sqrt n+1) (reserveFirst saved (input (t,x))) →
      stallCount (Nat.sqrt n+1) (recipe e graph weights saved (input (t,x))) (jet (t,x)) < 32*(Nat.sqrt n+1) := by
  intro raw input jet
  let S := Nat.sqrt n+1
  let U := (evaluate (p := p) base) ⁻¹' ((univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target)
  let material := recipe e graph weights saved ∘ input
  let B := @Prod.fst (ComplexRectBlock (h+r) (slots a)) (ComplexRectBlock a n)
  let T := @Prod.snd (ComplexRectBlock (h+r) (slots a)) (ComplexRectBlock a n)
  obtain ⟨hU,hj,hi,hl⟩ := affine_readers A coords f₀ hf basis c base names
  have hrecipe := contDiff_recipe e graph hg weights hw saved
  have hmaterial : ContDiffOn ℝ ∞ material U := hrecipe.comp_contDiffOn hi
  have hlift (z) (hz : z ∈ U) (w : Fin m → Fin n → ℝ) : ∃ t : Fin p → ℝ,
      fderiv ℝ jet z (t,0) = w ∧ fderiv ℝ material z (t,0) = 0 := by
    obtain ⟨t,ht,ht'⟩ := hl z hz w
    have hdi : DifferentiableAt ℝ input z := (hi.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hdr := (hrecipe.differentiable (by simp) (input z)).hasFDerivAt
    refine ⟨t,ht,?_⟩
    rw [show fderiv ℝ material z = _ from (hdr.comp z hdi.hasFDerivAt).fderiv]
    change fderiv ℝ (recipe e graph weights saved) (input z) (fderiv ℝ input z (t,0)) = 0
    rw [ht',map_zero]
  have hsize := (absoluteComplexStallRealFee C).choose_spec n hn S (Nat.lt_succ_sqrt' n).le le_rfl
  have hnull := highRankPatterns_projection_null B T contDiff_fst contDiff_snd jet material U hU hj hmaterial hlift
    (quarterRoot_radical_budget S) (hdim.trans_lt hsize)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
  intro x hx hs
  by_contra! hc
  exact ht ⟨(t,x),excess_is_pattern e graph weights saved input jet U _ ⟨mem_univ _,hx⟩ hs hc,rfl⟩

end Election

section OriginalNames

variable {W J : Type*} [Fintype W] [Fintype J] {q r m : ℕ}

/-- Raw indices used independently in the current ordinary list are
excluded from the material readout. Every other raw index remains
available to the funded special recipes. -/
abbrev Outside (fresh : Fin m ↪ J) := {j : J // j ∉ Set.range fresh}

def splitNames (fresh : Fin m ↪ J) : Outside fresh ⊕ Fin m ↪ J where
  toFun := Sum.elim Subtype.val fresh
  inj' := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (i.property ⟨j,he.symm⟩).elim
    · exact (j.property ⟨i,he⟩).elim
    · exact congrArg Sum.inr (fresh.injective he)

def freshLabels (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) (label : W ↪ J) :
    Fin (remaining slot reserve erased).card ↪ J := (remainingNames slot reserve erased).trans label

def savedLabels (slot : W ↪ Fin q) (reserve : Fin r ↪ W) (erased : Finset (Fin q)) (label : W ↪ J) :
    Fin (isolates slot reserve erased).card → Outside (freshLabels slot reserve erased label) :=
  fun j => ⟨label (reserveNames slot reserve erased j),by
    rintro ⟨i,hi⟩
    exact remainingNames_ne_reserveNames slot reserve erased i j (label.injective hi)⟩

variable {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {n p a d : ℕ}

/-- All allowed erased sets, material charts, quotient pivots and moving
graphs are tested at one and the same affine parameter. The selected
reserve and every initial or appended row are numbered by original
physical names. Every surviving special position enters its funded
material first with its actual prescribed scalar coefficients. -/
theorem ae_physical_stalls (C Cdrop : ℕ) (hn : (absoluteComplexStallRealFee C).choose ≤ n)
    (hreserve : max 36 (4*Cdrop+4) ≤ n) (hdim : Module.finrank ℝ X ≤ 5*n+n/20+C*(Nat.sqrt n+1))
    (slot : W ↪ Fin q) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (label : W ↪ J)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J)
    (f₀ : J → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E)
    (base : X →L[ℝ] E) (graph : X → ComplexRectBlock a d) (hg : ContDiff ℝ ∞ graph)
    (weights : (c : A.centers) → (erased : Finset (Fin q)) → (e : (Fin a ⊕ Fin d) ≃ Fin n) →
      X × Raw (Outside (freshLabels slot reserve erased label)) n → Fin (specials slot erased).card →
        Outside (freshLabels slot reserve erased label) → ℝ)
    (hw : ∀ c erased e, ContDiff ℝ ∞ (weights c erased e)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (erased : Finset (Fin q)),
      erased.card ≤ Cdrop*(Nat.sqrt n+1) → ∀ (e : (Fin a ⊕ Fin d) ≃ Fin n) (x : X),
      base x ∈ (extChartAt I (c : M)).target →
      let raw := affineMaterialReadings A coords f₀ basis c
      let names := splitNames (freshLabels slot reserve erased label)
      let w := markedInputs raw base names (t,x)
      let B := recipe e graph (weights c erased e) (savedLabels slot reserve erased label) w
      stallCount (Nat.sqrt n+1) B (ordinaryInputs raw base names (t,x)) < 32*(Nat.sqrt n+1) := by
  have hall : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (erased : Finset (Fin q))
      (e : (Fin a ⊕ Fin d) ≃ Fin n) (x : X), base x ∈ (extChartAt I (c : M)).target →
      let raw := affineMaterialReadings A coords f₀ basis c
      let names := splitNames (freshLabels slot reserve erased label)
      let w := markedInputs raw base names (t,x)
      Reserve (Nat.sqrt n+1) (reserveFirst (savedLabels slot reserve erased label) w) →
      stallCount (Nat.sqrt n+1) (recipe e graph (weights c erased e) (savedLabels slot reserve erased label) w)
        (ordinaryInputs raw base names (t,x)) < 32*(Nat.sqrt n+1) := by
    refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun erased => ae_all_iff.mpr fun e => ?_
    exact ae_affine_stalls C hn hdim A coords f₀ hf basis (c : M) base
      (splitNames (freshLabels slot reserve erased label)) (savedLabels slot reserve erased label)
      e graph hg (weights c erased e) (hw c erased e)
  filter_upwards [hall,ae_physical_reserve Cdrop slot reserve label A coords f₀ hf basis hreserve] with t ht hr
  intro c erased he e x hx
  exact ht c erased e x hx (hr c erased he (base x) hx)

end OriginalNames


section Quotient

variable {E Y H M J W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Fintype J] [Fintype W]
variable {n p q a d : ℕ}

abbrev GraphMark (E Y : Type*) (a d : ℕ) := E × (Y × ComplexRectBlock a d)

theorem graph_mark_bill (basis : Module.Basis (Fin n) ℝ E) (ha : a ≤ n) (hd : d ≤ 2)
    (C : ℕ) (hY : Module.finrank ℝ Y ≤ n/20+C*(Nat.sqrt n+1)) :
    Module.finrank ℝ (GraphMark E Y a d) ≤ 5*n+n/20+C*(Nat.sqrt n+1) := by
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis basis
  have hP : Module.finrank ℂ (ComplexRectBlock a d) = a*d := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  have hbill := Nat.mul_le_mul ha hd
  change Module.finrank ℝ (E × (Y × ComplexRectBlock a d)) ≤ _
  rw [Module.finrank_prod,Module.finrank_prod,hE,finrank_real_of_complex (ComplexRectBlock a d),hP]
  omega

/-- The matrix coordinate belongs to the marking, so this one election
tests every point of every graph chart. All countably many coefficient
recipes share it, in particular the eventual integer array can be
selected afterwards. The size and raw derivative of that numerical
array never enter the parameter bill. -/
theorem ae_all_numerical_graphs {Z : Type*} [Countable Z] (C Cdrop : ℕ)
    (hn : (absoluteComplexStallRealFee C).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (ha : a ≤ n) (hd : d ≤ 2) (hY : Module.finrank ℝ Y ≤ n/20+C*(Nat.sqrt n+1))
    (slot : W ↪ Fin q) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ W) (label : W ↪ J)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J)
    (f₀ : J → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (basis : Module.Basis (Fin n) ℝ E)
    (weights : Z → (c : A.centers) → (erased : Finset (Fin q)) → (e : (Fin a ⊕ Fin d) ≃ Fin n) →
      GraphMark E Y a d × Raw (Outside (freshLabels slot reserve erased label)) n →
      Fin (specials slot erased).card → Outside (freshLabels slot reserve erased label) → ℝ)
    (hw : ∀ z c erased e, ContDiff ℝ ∞ (weights z c erased e)) :
    let base := ContinuousLinearMap.fst ℝ E (Y × ComplexRectBlock a d)
    let graph := fun x : GraphMark E Y a d => x.2.2
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (z : Z) (c : A.centers) (erased : Finset (Fin q)),
      erased.card ≤ Cdrop*(Nat.sqrt n+1) → ∀ (e : (Fin a ⊕ Fin d) ≃ Fin n)
      (x : E) (y : Y) (G : ComplexRectBlock a d), x ∈ (extChartAt I (c : M)).target →
      let raw := affineMaterialReadings A coords f₀ basis c
      let names := splitNames (freshLabels slot reserve erased label)
      let w := markedInputs raw base names (t,(x,(y,G)))
      let B := recipe e graph (weights z c erased e) (savedLabels slot reserve erased label) w
      stallCount (Nat.sqrt n+1) B (ordinaryInputs raw base names (t,(x,(y,G)))) < 32*(Nat.sqrt n+1) := by
  intro base graph
  refine ae_all_iff.mpr fun z => ?_
  have hg : ContDiff ℝ ∞ graph := contDiff_snd.comp contDiff_snd
  have hdim := graph_mark_bill (Y := Y) basis ha hd C hY
  filter_upwards [ae_physical_stalls C Cdrop hn hreserve hdim slot reserve label A coords f₀ hf basis
    base graph hg (weights z) (hw z)] with t ht
  exact fun c erased he e x y G hx => ht c erased he e (x,(y,G)) hx

end Quotient

end CriticalEmbedding.Coefficients.AffineFundedStall
