import CriticalEmbedding.Coefficients.MaterialRelationSites
import CriticalEmbedding.Coefficients.PhysicalCoefficientWindow

/-! Install the actual colored cores and both nested selectors. Only an
old point or old edge turns off an old optional line. Ordinary and bank
donors still enter the measuring equation on their actual site. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Bundle Manifold Filter Incidence Incidence.OldClassification Continuation
open scoped Classical Topology BigOperators ContDiff

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance {n : ℕ} (hn : 0 < n) : Fintype (OldRows.Edge (OldRetainedInc (n := n) hn)) := Fintype.ofFinite _

abbrev RetainedSite (n q : ℕ) := UpperSite q (siteColorBound (2^retainedPlaneExponent n+1))

section Tags

variable {L A O : Type*} {inc : L → A → Prop} {q : ℕ}

/-- The point and edge cases are the true original star and the true
named line. The default is internal to the counting majorant. -/
def boundedOldTag (fallback : L) : OldRows.Name inc O → A ⊕ L
  | .inl p => .inl p
  | .inr (.inl e) => .inr e.val.1
  | .inr (.inr _) => .inr fallback

def usesOldDonor : OldRows.Name inc O → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr _) => false

theorem boundedOldTag_point (fallback : L) (name : Fin q ≃ OldRows.Name inc O)
    (i : Fin q) (p : A) (h : boundedOldTag fallback (name i) = .inl p) : i = oldPointSlot name p := by
  apply name.injective
  change name i = name (name.symm (.inl p))
  rw [name.apply_symm_apply]
  cases e : name i with
  | inl a =>
    rw [e] at h
    exact congrArg Sum.inl (Sum.inl.inj h)
  | inr x => cases x <;> simp [e,boundedOldTag] at h

def oldDonorSelectors {X Site : Type*} (name : Fin q ≃ OldRows.Name inc O) (target : Site → Fin q)
    (sw : Site → X → ℝ) (s : Site) : X → ℝ :=
  if usesOldDonor (name (target s)) then sw s else 0

end Tags

section Sites

variable {O E H M S B T : Type*} [Fintype O] [Countable T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {W D : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace S W)] [FiberBundle S W] [VectorBundle ℝ S W] [IsContinuousRiemannianBundle S W]
  [TopologicalSpace (TotalSpace B D)] [FiberBundle B D] [VectorBundle ℝ B D] [IsContinuousRiemannianBundle B D]
  {n q : ℕ}

/-- The same selected point regions, old critical flags, eligible targets
and material host charts install actual inner and outer fields. The
target, the color and all their subordination properties are derived. -/
theorem exists_installed_retained_sites (htail : 6400*(2048+1) ≤ n)
    (c : OldRows.Edge (OldRetainedInc (n := n) (by omega)) → ℝ)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (by omega)) O)
    (held : (x : M) → Fin q → W x)
    (firsts : (x : M) → OldRows.Vertex (RetainedOldLineName n) (RetainedPlanePoint n) O → D x)
    (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i)))
    (hf : ∀ i, Continuous (fun x => TotalSpace.mk' B x (firsts x i)))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • held x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (hshort : ∀ x u v, u ≠ 0 → supportCard u ≤ 3 → (∑ i, u i • firsts x i) = 0 →
      v ≠ 0 → supportCard v ≤ 3 → (∑ i, v i • firsts x i) = 0 → ∃ c : ℝ, c ≠ 0 ∧ v = c • u)
    (receiver : Fin q → Fin 2) (disabled : Fin 2 → Set M) (hD : ∀ a, IsClosed (disabled a))
    (hdis : ∀ a b, a ≠ b → Disjoint (disabled a) (disabled b))
    (funding : Fin 2 → Set (Fin q)) (hpoint : ∀ a, Disjoint (funding a) (range (oldPointSlot name)))
    (hpay : ∀ a i, i ∈ funding a → receiver i ≠ a)
    (hcomp : ∀ a x, x ∈ disabled a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => held x i.val))
    (hcolored : HasColoredMaterialSites q (siteColorBound (2^retainedPlaneExponent n+1)) (materialLoss held)) :
    let fallback : RetainedOldLineName n := .inl ⟨0,by omega⟩
    let tag (s : RetainedSite n q) := boundedOldTag fallback (name (upperSiteLabel s))
    let r := inverseShifts (O := O) c
    let P := fun x => fiberGram (firsts x)
    let F := criticalLine r P
    let Vf := fun l => regularRegion r P (fun j => j.1 ≠ l)
    ∃ S₀ : Set (RetainedSite n q → M → ℝ), ∃ L₀ : Set (RetainedOldLineName n → M → ℝ),
      S₀.Countable ∧ L₀.Countable ∧ ∃ core allowed : RetainedSite n q → Set M, ∃ η : ℝ, 0 < η ∧
      (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ materialLoss held ∩ allowed s ∧
        Disjoint (allowed s) (disabled (receiver (upperSiteLabel s)))) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (core s) (core t)) ∧
      (∀ x ∈ materialLoss held, ∃ s : RetainedSite n q, ∃ G : Set M, IsOpen G ∧ x ∈ G ∧ materialLoss held ∩ G ⊆ core s) ∧
      (∀ s x, x ∈ core s → ∀ w, (x,w) ∈ normalizedHeldRelations held → η ≤ |w (upperSiteLabel s)|) ∧
      ∃ f ∈ L₀, ∃ sf ∈ L₀, ∃ donor ∈ S₀, ∃ sw ∈ S₀,
        OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag core allowed F Vf (retainedOldMaskLoss n)
          f sf donor sw := by
  intro fb tag r P F Vf
  let Vpt (_ : RetainedPlanePoint n) := (⋃ a, disabled a)ᶜ
  have hopen (a : RetainedPlanePoint n) : IsOpen (Vpt a) := (isClosed_iUnion_of_finite hD).isOpen_compl
  obtain ⟨S₀,L₀,hS,hL,A,hA,hAc,hAs,_,select⟩ := exists_physical_retained_masks
    (Site := RetainedSite n q) I htail (d := 3) (by decide) c name held firsts hh hf hcor hformal hshort
    Vpt hopen (purePointCore_outside_disabled (oldPointSlot name) held disabled funding hpoint hcomp)
  have hstrong (a x) (hx : x ∈ A a) (w) (hw : (x,w) ∈ normalizedHeldRelations held) :
      w (oldPointSlot name a) ≠ 0 := by
    have h := hAs a x (subset_closure hx) w hw.1 hw.2.1 hw.2.2
    exact abs_pos.mp (lt_trans (by norm_num) h)
  obtain ⟨K,U,η,hη,hK,hsep,hcov,hfloor⟩ := exists_colored_eligible_held_sites (oldPointSlot name) A
    (fun a => (hA a).1) receiver disabled hD hdis funding hpoint hpay held hh hcor hcomp hAc hstrong
    hcolored
  have hp s a (hs : tag s = .inl a) : K s ⊆ closure (A a) := by
    have he := boundedOldTag_point fb name (upperSiteLabel s) a hs
    intro x hx
    have hm := ((hK s).2.2.2 ((hK s).2.2.1 hx).2).1.1
    rw [he,pointApproval_slot] at hm
    exact subset_closure hm
  obtain ⟨f,hf,sf,hsf,donor,hdonor,sw,hsw,hm,_,_⟩ := select tag K U upperSiteColor
    (fun s => ⟨(hK s).1,(hK s).2.1,(hK s).2.2.1.trans inter_subset_right⟩) hsep hp
  refine ⟨S₀,L₀,hS,hL,K,U,η,hη,?_,hsep,hcov,hfloor,f,hf,sf,hsf,donor,hdonor,sw,hsw,hm⟩
  intro s
  exact ⟨(hK s).1,(hK s).2.1,(hK s).2.2.1,
    Set.disjoint_left.mpr fun _ hu hx => ((hK s).2.2.2 hu).1.2 hx⟩

end Sites

section ExactMasks

variable {Site A L O X : Type*} [Fintype Site] [DecidableEq A] [DecidableEq L]
  {inc : L → A → Prop} {q : ℕ}

/-- An ordinary or bank donor contributes the unit factor in the real
mask product. Removing such factors from the counting majorant only
increases the nonnegative mask. -/
theorem oldOptionalMask_le_actual (star : A → Finset L) (fallback : L)
    (name : Fin q ≃ OldRows.Name inc O) (target : Site → Fin q)
    (sf : L → X → ℝ) (sw : Site → X → ℝ)
    (hf : ∀ i, range (sf i) ⊆ Icc 0 1) (hs : ∀ s, range (sw s) ⊆ Icc 0 1) (i : L) (x : X) :
    let tag s := boundedOldTag fallback (name (target s))
    oldOptionalMask star tag sf sw i x ≤ oldOptionalMask star tag sf (oldDonorSelectors name target sw) i x := by
  intro tag
  unfold oldOptionalMask
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hf i (mem_range_self x)).2)
  apply Finset.prod_le_prod₀
  · intro s _
    exact sub_nonneg.mpr (hs s (mem_range_self x)).2
  · intro s _
    by_cases h : usesOldDonor (name (target s)) = true
    · simp [oldDonorSelectors,h]
    · simpa [oldDonorSelectors,h] using sub_le_self (1:ℝ) (hs s (mem_range_self x)).1

end ExactMasks

section Windows

variable {Site Color Mark E H M : Type*} [Fintype Site]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [TopologicalSpace Mark] [CompactSpace Mark] {n q : ℕ}
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- Enlarge the squared scores with the same fields, held operator,
chart buffers, constants of every order, coupling radius and score floor. -/
theorem physicalWindow_of_mask_le (hn : 100 ≤ n) (hq : q = (n-1).choose 2)
    (layout : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ) (base : M → Fin q → ℝ)
    (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → RetainedOldLineName n → V z →L[ℝ] ℝ)
    (m₀ m₁ : ℝ × Mark → RetainedOldLineName n → ℝ)
    (hm : ∀ z i, 0 ≤ m₀ z i ∧ m₀ z i ≤ m₁ z i)
    (h : PhysicalWindow (I := I) layout sw base B row m₀) :
    PhysicalWindow (I := I) layout sw base B row m₁ := by
  letI : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  obtain ⟨t,K,a,κ,ha,hκ,hK,he,hcov,hjets,hmain⟩ := h
  refine ⟨t,K,a,κ,ha,hκ,hK,he,hcov,hjets,?_⟩
  intro ε hε
  obtain ⟨hs,hsol,hheld⟩ := hmain ε hε
  refine ⟨hs,hsol,?_⟩
  intro mark
  let z := (ε,mark)
  have hfixed (s : Finset (RetainedOldLineName n)) (hst : s.card = (31*n+9)/10) (v : V z) (hv : B z v = 0) :
      κ*‖v‖^2 ≤ ∑ i ∈ s, (m₁ z i * row z i v)^2 := by
    apply ((hheld mark).1 s hst v hv).trans
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hm z i).1 (hm z i).2 2) (sq_nonneg _)
  have hsize : (31*n+9)/10 ≤ Fintype.card (RetainedOldLineName n) := by
    simp only [RetainedOldLineName, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨hl,hshort⟩ := masked_activation_and_completion (B z) (row z) (m₁ z) _ hsize κ hκ hfixed
  have hdV : Module.finrank ℝ (V z) = (n+1).choose 2 := by
    let e := (trivializationAt (StressCoordinateModel n) V z).continuousLinearEquivAt ℝ z
      (mem_baseSet_trivializationAt (StressCoordinateModel n) V z)
    simpa [StressCoordinateModel] using e.toLinearEquiv.finrank_eq
  have htwo := physical_marked_score_consequences hn hq hdV (B z) (row z) (m₁ z) κ hκ hfixed
  exact ⟨hfixed,hl,hshort,fun s hcard => (htwo.2 s hcard).2⟩

end Windows

section Realized

variable {Mark E H M O : Type*} [Fintype O]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [TopologicalSpace Mark] [CompactSpace Mark] {n q k m : ℕ}
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- Use the installed target of every upper site in the solved measuring
system. The actual mask tests its old donor kind before multiplying a
factor; all non-old donors retain their measuring and harmonic effects. -/
theorem actualWindow_of_retained_cutoffs (htail : 6400*(2048+1) ≤ n) (hq : q = (n-1).choose 2)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (by omega)) O)
    (b : Module.Basis (Fin n) ℝ E)
    (slot : Fin q → Option (Fin (siteColorBound (2^retainedPlaneExponent n+1)) × Fin 5))
    (K U : RetainedSite n q → Set M) (F Vf : RetainedOldLineName n → Set M)
    (f sf : RetainedOldLineName n → M → ℝ) (donor sw : RetainedSite n q → M → ℝ)
    (base : M → Fin q → ℝ) (hb : ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base)
    (opt : RetainedOldLineName n → M → ℝ) (ho : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (opt i))
    (hraw : MaterialDeletedSquares (I := I) base opt (siteColorBound (2^retainedPlaneExponent n+1)) ((123*n+39)/40))
    (foot : Mark → M) (hfoot : Continuous foot)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (hσ : ∀ z, Injective (σ z)) (hσc : NativeStressContinuous (V := V) b foot σ)
    (receiver : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (hD : ∀ i, Continuous (fun z => diag z i)) (hdiag : ∀ mark j, diag (0,mark) j ≠ 0)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ)
    (hh : ∀ (mark : Mark) (u : StressCoordinateModel n) i j,
      ContinuousAt (fun z => harm z i j (localStressVector (V := V) mark u z)) (0,mark)) :
    let layout : MeasuringLayout (RetainedSite n q) _ (Fin q) := ⟨upperSiteColor,upperSiteLabel,slot⟩
    let fb : RetainedOldLineName n := .inl ⟨0,by omega⟩
    let star := retainedPointStar (n := n) (by omega)
    let tag (s : RetainedSite n q) := boundedOldTag fb (name (upperSiteLabel s))
    OldMaskLayout I star tag K U F Vf (retainedOldMaskLoss n) f sf donor sw →
    (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (K s) (K t)) →
    PhysicalWindow (I := I) layout sw base
      (coupledPhysicalHeld (n := n) foot σ layout sw donor base receiver diag δ code detector harm)
      (physicalOptionalReading (n := n) foot σ opt)
      (fun z i => oldOptionalMask star tag sf (oldDonorSelectors name upperSiteLabel sw) i (foot z.2)) := by
  intro layout fb star tag hm hc
  apply physicalWindow_of_mask_le (by omega : 100 ≤ n) hq layout sw base _ _
    (fun (z : ℝ × Mark) i => oldOptionalMask star tag sf sw i (foot z.2))
  · intro z i
    exact ⟨(hm.mask_range i (mem_range_self (foot z.2))).1,
      oldOptionalMask_le_actual star fb name upperSiteLabel sf sw hm.flag_selector_range hm.selector_range i (foot z.2)⟩
  · apply physicalWindow_of_material_election htail hq layout tag K U F Vf f sf donor sw hm hc
      base hb opt hraw foot σ hσ receiver diag hdiag δ code detector harm
    exact fun s _ mark => coupled_named_readout_continuousAt b foot hfoot σ hσc layout sw donor hm.selector_smooth
      hm.donor_smooth base hb opt ho _ (fun i => (hm.mask_smooth i).continuous) receiver diag hD δ code detector harm hh s mark

end Realized

#print axioms exists_installed_retained_sites
#print axioms actualWindow_of_retained_cutoffs

end CriticalEmbedding.Coefficients
