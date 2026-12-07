import CriticalEmbedding.Coefficients.QuadraticIncidence
import CriticalEmbedding.Coefficients.OptionalMaskBudget

/-! Colored compact cores on the smooth dependence hosts of TeX 634–685.
A small independent additive shift of each subordinate cutoff removes all
ties of length d+1 on the hosts. Strictly separated upper level sets of
the remaining scores give disjoint open stars of each fixed cardinality.
Their cardinalities, from one through d, give the actual site colors. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set MeasureTheory Function Manifold Module Incidence Continuation
open scoped Classical ContDiff BigOperators Topology

def tieDifferences {d p : ℕ} (e : Fin (d+1) ↪ Fin p) : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin d =>
    (ContinuousLinearMap.proj (e i.succ) : (Fin p → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj (e 0) : (Fin p → ℝ) →L[ℝ] ℝ)

theorem tieDifferences_surjective {d p : ℕ} (e : Fin (d+1) ↪ Fin p) :
    Surjective (tieDifferences e) := by
  intro y
  let a : Fin (d+1) → ℝ := Fin.cases 0 y
  let t := Function.extend e a (fun _ => 0)
  have he (i : Fin (d+1)) : t (e i) = a i := e.injective.extend_apply _ _ i
  refine ⟨t, ?_⟩
  funext i
  change t (e i.succ) - t (e 0) = y i
  simp [he,a]

/-- Codimension d is paid by the independent label offsets alone on
every smooth dependence host, even at higher multiple ties. -/
theorem tie_projection_null {d p : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (e : Fin (d+1) ↪ Fin p) (O : Set X) (hO : IsOpen O)
    (w : X → Fin p → ℝ) (hw : ContDiffOn ℝ ∞ w O) (hd : Module.finrank ℝ X < d) :
    volume (Prod.fst '' {z : (Fin p → ℝ) × X | z.2 ∈ O ∧ tieDifferences e (z.1 + w z.2) = 0}) = 0 := by
  let P := Fin p → ℝ
  let eqn (z : P × X) := tieDifferences e (z.1 + w z.2)
  let Z := {z : P × X | z.2 ∈ O ∧ eqn z = 0}
  let U := (univ : Set P) ×ˢ O
  have hU : IsOpen U := isOpen_univ.prod hO
  have he : ContDiffOn ℝ ∞ eqn U := (tieDifferences e).contDiff.comp_contDiffOn
    (contDiff_fst.contDiffOn.add (hw.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)))
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume Z Prod.fst
  intro z hz
  have hzu : z ∈ U := ⟨mem_univ _,hz.1⟩
  have hD := ((he.contDiffAt (hU.mem_nhds hzu)).differentiableAt (by simp)).hasFDerivAt
  have hfreeze := (hD.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have hslice : HasFDerivAt (fun t : P => eqn (t,z.2)) (tieDifferences e) z.1 := by
    simpa [eqn,map_add] using ((tieDifferences e).hasFDerivAt.add_const (tieDifferences e (w z.2)))
  have hs : Surjective (fderiv ℝ eqn z) := by
    intro a
    obtain ⟨t,ht⟩ := tieDifferences_surjective e a
    refine ⟨(t,0), ?_⟩
    change fderiv ℝ eqn z (t,0) = a
    rw [← ht, ← hslice.fderiv]
    exact (DFunLike.congr_fun hfreeze t).symm
  have hdim : Module.finrank ℝ (P × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ eqn z).toLinearMap) := by
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    omega
  obtain ⟨N, hN, hzN, _, hnull⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
    hU he contDiff_fst.contDiffOn hzu hz.2 hdim
  refine ⟨N, hN, hzN, measure_mono_null ?_ hnull⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v, ⟨hv.2,hv.1.2⟩,rfl⟩

/-- A single vector of shifts in a fixed small open box works on all
the countably many (possibly overlapping) smooth host charts. -/
theorem exists_shifts_without_long_ties {M T : Type*} [Countable T] {p d : ℕ}
    (Z : Set M) (weights : M → Fin p → ℝ) (dim : T → ℕ) (O : ∀ t, Set (Fin (dim t) → ℝ))
    (hO : ∀ t, IsOpen (O t)) (atlas : ∀ t, (Fin (dim t) → ℝ) → M)
    (hw : ∀ t, ContDiffOn ℝ ∞ (weights ∘ atlas t) (O t)) (hd : ∀ t, dim t < d)
    (hcover : Z ⊆ ⋃ t, atlas t '' O t) :
    ∃ a : Fin p → ℝ, (∀ i, |a i| < 1/4) ∧
      ∀ x ∈ Z, ∀ e : Fin (d+1) ↪ Fin p, ¬ ∀ i, a (e i) + weights x (e i) = a (e 0) + weights x (e 0) := by
  let region := ⋂ i : Fin p, {a : Fin p → ℝ | |a i| < 1/4}
  have hregion : IsOpen region := isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const
  have hpos : 0 < volume region := hregion.measure_pos volume ⟨0,mem_iInter.mpr (fun _ => by norm_num)⟩
  let bad (l : T × (Fin (d+1) ↪ Fin p)) := Prod.fst '' {z : (Fin p → ℝ) × (Fin (dim l.1) → ℝ) |
    z.2 ∈ O l.1 ∧ tieDifferences l.2 (z.1 + weights (atlas l.1 z.2)) = 0}
  obtain ⟨a,ha,hgood⟩ := existsAvoidingCountableNull region hpos bad (fun l =>
    tie_projection_null l.2 (O l.1) (hO l.1) (weights ∘ atlas l.1) (hw l.1)
      (by simpa only [Module.finrank_fin_fun] using hd l.1))
  refine ⟨a,fun i => mem_iInter.mp ha i,?_⟩
  intro x hx e he
  obtain ⟨t,y,hy,rfl⟩ := mem_iUnion.mp (hcover hx)
  apply hgood (t,e)
  refine ⟨(a,y),⟨hy,?_⟩,rfl⟩
  funext i
  change (a (e i.succ) + weights (atlas t y) (e i.succ)) - (a (e 0) + weights (atlas t y) (e 0)) = 0
  exact sub_eq_zero.mpr (he i.succ)

/-- A site is indexed by a nonempty upper level set with its original
labels retained. Its color is the cardinality minus one. -/
abbrev UpperSite (p d : ℕ) := {s : Finset (Fin p) // s.Nonempty ∧ s.card ≤ d}

def upperSiteColor {p d : ℕ} (s : UpperSite p d) : Fin d :=
  ⟨s.val.card - 1, by have := Finset.card_pos.mpr s.property.1; have := s.property.2; omega⟩

def upperSiteLabel {p d : ℕ} (s : UpperSite p d) : Fin p := s.property.1.choose

private def upperRegion {M : Type*} {p d : ℕ} (f : M → Fin p → ℝ) (s : UpperSite p d) : Set M :=
  (⋂ i : s.val, {x | 1/2 < f x i.val}) ∩
  ⋂ i : s.val, ⋂ j : {j // j ∉ s.val}, {x | f x j.val < f x i.val}

private theorem upperRegion_open {M : Type*} [TopologicalSpace M] {p d : ℕ}
    (f : M → Fin p → ℝ) (hf : ∀ i, Continuous (fun x => f x i)) (s : UpperSite p d) :
    IsOpen (upperRegion f s) :=
  (isOpen_iInter_of_finite (fun i : s.val => isOpen_lt continuous_const (hf i.val))).inter
    (isOpen_iInter_of_finite (fun i : s.val => isOpen_iInter_of_finite
      (fun j : {j // j ∉ s.val} => isOpen_lt (hf j.val) (hf i.val))))

private theorem upperRegion_disjoint {M : Type*} {p d : ℕ} (f : M → Fin p → ℝ)
    (s t : UpperSite p d) (hne : s ≠ t) (hc : upperSiteColor s = upperSiteColor t) :
    Disjoint (upperRegion f s) (upperRegion f t) := by
  have hsn := Finset.card_pos.mpr s.property.1
  have htn := Finset.card_pos.mpr t.property.1
  have eqc := congrArg Fin.val hc
  change s.val.card - 1 = t.val.card - 1 at eqc
  have hcard : s.val.card = t.val.card := by omega
  have hs : ¬ s.val ⊆ t.val := fun h =>
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le h hcard.symm.le))
  have ht : ¬ t.val ⊆ s.val := fun h =>
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le h hcard.le).symm)
  obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hs
  obtain ⟨j, hjt, hjs⟩ := Finset.not_subset.mp ht
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h₁ := mem_iInter.mp (mem_iInter.mp hx.2 ⟨i,his⟩) ⟨j,hjs⟩
  have h₂ := mem_iInter.mp (mem_iInter.mp hy.2 ⟨j,hjt⟩) ⟨i,hit⟩
  change f x j < f x i at h₁
  change f x i < f x j at h₂
  exact (lt_asymm h₁ h₂)

private theorem upperRegion_cover {M : Type*} {p d : ℕ} (Z : Set M)
    (w : M → Fin p → ℝ) (a : Fin p → ℝ) (ha : ∀ i, |a i| < 1/4)
    (hplate : ∀ x ∈ Z, ∃ j, w x j = 1)
    (htie : ∀ x ∈ Z, ∀ e : Fin (d+1) ↪ Fin p, ¬ ∀ i, a (e i)+w x (e i) = a (e 0)+w x (e 0)) :
    Z ⊆ ⋃ s : UpperSite p d, upperRegion (fun x j => a j + w x j) s := by
  intro x hx
  obtain ⟨j,hj⟩ := hplate x hx
  let F := fun i => a i + w x i
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p)) F ⟨j,Finset.mem_univ _⟩
  let s := Finset.univ.filter fun b => F b = F i
  have hne : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hfee : s.card ≤ d := by
    by_contra! hbig
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (d+1)) ≤ Fintype.card s by simp only [Fintype.card_fin,Fintype.card_coe]; omega)
    let e := emb.trans (Function.Embedding.subtype (fun q => q ∈ s))
    exact htie x hx e (fun k =>
      ((Finset.mem_filter.mp (emb k).property).2).trans ((Finset.mem_filter.mp (emb 0).property).2).symm)
  have hhigh : 1/2 < F i := by
    have h := hmax j (Finset.mem_univ _)
    have hlow := (abs_lt.mp (ha j)).1
    change a j + w x j ≤ F i at h
    rw [hj] at h
    linarith
  refine mem_iUnion.mpr ⟨⟨s,hne,hfee⟩,mem_iInter.mpr ?_, mem_iInter.mpr ?_⟩
  · intro k
    change 1/2 < F k.val
    rwa [(Finset.mem_filter.mp k.property).2]
  · intro k
    apply mem_iInter.mpr
    intro l
    change F l.val < F k.val
    rw [(Finset.mem_filter.mp k.property).2]
    exact lt_of_le_of_ne (hmax _ (Finset.mem_univ _))
      (fun h => l.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

/-- This property quantifies over the eligible open sets only after the
fixed raw tuple. All output cores retain their actual eligible labels. -/
def HasColoredMaterialSites {M : Type*} [TopologicalSpace M] (q d : ℕ) (Z : Set M) : Prop :=
  ∀ U : Fin q → Set M, (∀ i, IsOpen (U i)) → Z ⊆ ⋃ i, U i →
    ∃ core allowed : UpperSite q d → Set M,
      (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ Z ∩ allowed s ∧ allowed s ⊆ U (upperSiteLabel s)) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (core s) (core t)) ∧
      ∀ x ∈ Z, ∃ s : UpperSite q d, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ Z ∩ W ⊆ core s

/-- Before the material parameter or its eligible open cover is chosen,
fix one countable menu. Its tie property can subsequently be purchased
on the actual short-dependence locus by a joint parameter projection. -/
theorem preselect_colored_site_test {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] (p d : ℕ) :
    ∃ menu : Set (Fin p → M → ℝ), menu.Countable ∧
      (∀ f ∈ menu, ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f i)) ∧
      ∀ (Z : Set M), IsCompact Z → ∀ (U : Fin p → Set M), (∀ i, IsOpen (U i)) → Z ⊆ ⋃ i, U i →
      (∀ f ∈ menu, ∃ a : Fin p → ℝ, (∀ i, |a i| < 1/4) ∧ ∀ x ∈ Z, ∀ e : Fin (d+1) ↪ Fin p,
        ¬ ∀ i, a (e i)+f (e i) x = a (e 0)+f (e 0) x) →
      ∃ core allowed : UpperSite p d → Set M,
        (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ Z ∩ allowed s ∧ allowed s ⊆ U (upperSiteLabel s)) ∧
        (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (core s) (core t)) ∧
        ∀ x ∈ Z, ∃ s : UpperSite p d, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ Z ∩ W ⊆ core s := by
  letI : SecondCountableTopology H := I.secondCountableTopology
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨menu,hcount,hm,select⟩ := existsPreselectedIncidenceSiteCutoffs (D := Fin p) (M := M) I
  refine ⟨menu,hcount,fun f h i => (hm f h i).1,?_⟩
  intro Z hZ U hU hcover ht
  obtain ⟨_,K,hK,hKC⟩ := exists_finite_compact_cores Z hZ U hU hcover
  obtain ⟨V,f,hf,hV,_,hp,_⟩ := select K U (fun i => ⟨(hK i).1,hU i,(hK i).2.trans inter_subset_right⟩)
  let w (x : M) (i : Fin p) := f i x
  have hs (i : Fin p) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (f i) := (hm f hf i).1
  have hplate (x : M) (hx : x ∈ Z) : ∃ i, w x i = 1 := by
    obtain ⟨i,_,B,_,hxB,hBK⟩ := hKC x hx
    exact ⟨i, interior_subset (s := {y : M | f i y = 1}) ((hp i).1 (hBK ⟨hx,hxB⟩))⟩
  obtain ⟨a,ha,htie⟩ := ht f hf
  let score (x : M) (i : Fin p) := a i+w x i
  let G := upperRegion (d := d) score
  have hopen (s : UpperSite p d) : IsOpen (G s) :=
    upperRegion_open score (fun i => continuous_const.add (hs i).continuous) s
  have hGsub (s : UpperSite p d) : G s ⊆ U (upperSiteLabel s) := by
    intro x hx
    let i := upperSiteLabel s
    have hi : i ∈ s.val := s.property.1.choose_spec
    have hhigh : 1/2 < a i + w x i := mem_iInter.mp hx.1 ⟨i,hi⟩
    have hsmall := (abs_lt.mp (ha i)).2
    have hpos : 0 < f i x := by change 0 < w x i; linarith
    exact (hV i).2.2.1 (subset_closure ((hp i).2.1 (subset_tsupport _ hpos.ne')))
  obtain ⟨_,core,hcore,hcover'⟩ := exists_finite_compact_cores Z hZ G hopen (upperRegion_cover Z w a ha hplate htie)
  refine ⟨core,G,fun s => ⟨(hcore s).1,hopen s,(hcore s).2,hGsub s⟩,?_,?_⟩
  · intro s t hne hcol
    exact (upperRegion_disjoint score s t hne hcol).mono ((hcore s).2.trans inter_subset_right)
      ((hcore t).2.trans inter_subset_right)
  · intro x hx
    obtain ⟨s,_,W,hW,hxW,hsub⟩ := hcover' x hx
    exact ⟨s,W,hW,hxW,hsub⟩

/-- Every smooth low-dimensional host cover of the loss locus yields
actual compact sites subordinate to a *given* finite eligible cover.
Same-color closed cores are disjoint and their relative interiors cover
the full loss set, including any singular activation boundaries. -/
theorem exists_colored_material_sites {E H M T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [Countable T] {p d : ℕ}
    (Z : Set M) (hZ : IsCompact Z) (U : Fin p → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : Z ⊆ ⋃ i, U i) (dim : T → ℕ) (O : ∀ t, Set (Fin (dim t) → ℝ))
    (hO : ∀ t, IsOpen (O t)) (atlas : ∀ t, (Fin (dim t) → ℝ) → M)
    (hsmooth : ∀ t, ContMDiffOn 𝓘(ℝ,Fin (dim t) → ℝ) I ∞ (atlas t) (O t))
    (hd : ∀ t, dim t < d) (hhost : Z ⊆ ⋃ t, atlas t '' O t) :
    ∃ core allowed : UpperSite p d → Set M,
      (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ Z ∩ allowed s ∧
        allowed s ⊆ U (upperSiteLabel s)) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (core s) (core t)) ∧
      ∀ x ∈ Z, ∃ s : UpperSite p d, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ Z ∩ W ⊆ core s := by
  obtain ⟨menu,_,hm,select⟩ := preselect_colored_site_test (M := M) I p d
  apply select Z hZ U hU hcover
  intro f hf
  let w (x : M) (i : Fin p) := f i x
  have hw (t : T) : ContDiffOn ℝ ∞ (w ∘ atlas t) (O t) := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((hm f hf i).comp_contMDiffOn (hsmooth t)).contDiffOn
  exact exists_shifts_without_long_ties Z w dim O hO atlas hw hd hhost

#print axioms tie_projection_null
#print axioms exists_colored_material_sites

end CriticalEmbedding.Coefficients
