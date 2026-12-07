import CriticalEmbedding.Coefficients.FlagStarElection
import CriticalEmbedding.Coefficients.InstalledSiteWindow

/-! The optional line masks use the old-line switches already frozen in
the rewritten scalar potentials. Only the point and edge donor selectors
are chosen after the colored material cores are known. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Bundle Function Manifold Filter Incidence Incidence.OldClassification Continuation
open scoped Classical Topology BigOperators ContDiff

variable {E H M L P Site : Type*} [Fintype L] [Fintype P] [Fintype Site]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M] {n q : ℕ}

def materialCriticalFlags (r : L → P → ℝ) (G : L ⊕ P → M → ℝ) (l : L) : Set M :=
  {x | ∃ j : FlagLabel L P, j.1 = l ∧ Issued r j ∧
    (∑ i, flagVector r j i • intrinsicScalarFirst (I := I) (G i) x) = 0}

theorem materialCriticalFlags_compact (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (r : L → P → ℝ) (G : L ⊕ P → M → ℝ) (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i)) (l : L) :
    IsCompact (materialCriticalFlags (I := I) r G l) := by
  let J := {j : FlagLabel L P // j.1 = l ∧ Issued r j}
  let v (j : J) (x : M) := ∑ i, flagVector r j.val i • atlasFirstSection atlas b (G i) x
  have hv (j : J) : Continuous (v j) :=
    continuous_finsetSum _ (fun i _ => (continuous_const (y := flagVector r j.val i)).smul
      (atlasFirstSection_continuous atlas b (G i) (hG i)))
  have he : materialCriticalFlags (I := I) r G l = ⋃ j : J, {x | v j x = 0} := by
    ext x
    constructor
    · rintro ⟨j,hjl,hi,hz⟩
      exact mem_iUnion.mpr ⟨⟨j,hjl,hi⟩,(atlasFirstSection_relation atlas b G hG x _).mpr hz⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨j.val,j.property.1,j.property.2,(atlasFirstSection_relation atlas b G hG x _).mp hj⟩
  rw [he]
  exact (isClosed_iUnion_of_finite fun j => isClosed_eq (hv j) continuous_const).isCompact

/-- The site menu is fixed for all possible material inputs and all later
old cutoff programs and site cores. The old mask uses exactly the outer
switch of the supplied scalar program. -/
theorem exists_donor_masks_on_flag_program {Color : Type*} [Fintype Color] :
    ∃ menu : Set (Site → M → ℝ), menu.Countable ∧
    ∀ (r : L → P → ℝ) (G : L ⊕ P → M → ℝ) (ρ sf : L → M → ℝ), MaterialFlagProgram (I := I) r G ρ sf →
    ∀ (star : P → Finset L) (tag : Site → P ⊕ L) (Δ : ℕ), (∀ p, (star p).card ≤ Δ) →
    ∀ (K U : Site → Set M) (color : Site → Color), (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ U s) →
    (∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t)) →
    (∀ x, (pointTurnoffNames tag (siteCoreNames K x)).card ≤ 2) →
    ∃ d ∈ menu, ∃ sw ∈ menu, OldMaskLayout I star tag K U (materialCriticalFlags (I := I) r G)
      (fun l => interior {x | sf l x = 1}) (1+2*Δ+Fintype.card Color) ρ sf d sw := by
  obtain ⟨menu,hc,regular,pick⟩ := existsPreselectedIncidenceSiteCutoffs (D := Site) (M := M) I
  refine ⟨menu,hc,?_⟩
  intro r G ρ sf prog star tag Δ hΔ K U color hKU hcolor hp
  obtain ⟨O,sw,hsw,hO,_,hco,hiso⟩ := pick K U hKU
  let V (s : Site) := interior {x | sw s x = 1} ∩ U s
  obtain ⟨N,d,hd,hN,_,hci,hisi⟩ := pick K V (fun s =>
    ⟨(hKU s).1,isOpen_interior.inter (hKU s).2.1,fun x hx => ⟨(hco s).1 hx,(hKU s).2.2 hx⟩⟩)
  have hbuf s : tsupport (d s) ⊆ V s := (hci s).2.1.trans (subset_closure.trans (hN s).2.2.1)
  have hdf l : materialCriticalFlags (I := I) r G l ⊆ interior {x | ρ l x = 1} := by
    rintro x ⟨j,hj,hi,hz⟩
    exact hj ▸ prog.critical_plateau x j hi hz
  refine ⟨d,hd,sw,hsw,fun s => (regular d hd s).1,prog.smooth,
    fun s => (regular d hd s).2.1,prog.range,fun s => (hci s).1,hdf,
    fun s x hx => (hbuf s hx).2,prog.plateau,hisi,?_,?_,?_,?_,?_,
    fun s => (regular sw hsw s).1,fun s x hx => (hbuf s hx).1,hiso,
    fun s => (regular sw hsw s).2.1,prog.switch_range,prog.switch_smooth,prog.plateau⟩
  · exact oldOptionalMask_contMDiff I star tag sf sw prog.switch_smooth (fun s => (regular sw hsw s).1)
  · exact oldOptionalMask_range star tag sf sw prog.switch_range (fun s => (regular sw hsw s).2.1)
  · intro s i hi
    exact (fun x hx => interior_mono (fun y hy => oldOptionalMask_zero_at_donor star tag sf sw i s y hi hy) (hbuf s hx).1)
  · intro l
    exact (fun x hx => interior_mono (fun y hy => oldOptionalMask_zero_at_flag star tag sf sw l y hy) (prog.plateau l hx))
  · exact oldOptionalMask_budget star tag Δ hΔ K (fun l => tsupport (sf l)) color hcolor prog.switch_disjoint hp
      sf sw (fun s => (hiso s).mpr) (fun _ h => h)

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance {n : ℕ} (hn : 0 < n) : Fintype (OldRows.Edge (OldRetainedInc (n := n) hn)) := Fintype.ofFinite _

variable {O S : Type*} [Fintype O] [NormedAddCommGroup S] [NormedSpace ℝ S]
  {B : M → Type*} [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace S B)] [FiberBundle S B] [VectorBundle ℝ S B] [IsContinuousRiemannianBundle S B]

/-- This countable collection of complete site arrays depends only on the manifold,
dimension and inventory size. It is fixed before any numerical or affine draw. -/
def retainedDonorMenu (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] (n q : ℕ) : Set (RetainedSite n q → M → ℝ) :=
  (exists_donor_masks_on_flag_program (I := I) (M := M) (Site := RetainedSite n q)
    (Color := Fin (siteColorBound (2^retainedPlaneExponent n+1)))
    (P := RetainedPlanePoint n) (L := RetainedOldLineName n)).choose

theorem retainedDonorMenu_countable (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] (n q : ℕ) :
    (retainedDonorMenu (M := M) I n q).Countable :=
  (exists_donor_masks_on_flag_program (I := I) (M := M) (Site := RetainedSite n q)
    (Color := Fin (siteColorBound (2^retainedPlaneExponent n+1)))
    (P := RetainedPlanePoint n) (L := RetainedOldLineName n)).choose_spec.1

/-- Freeze the scalar rewrite first, then select eligible colored donor
cores with their material floors and both actual smooth selectors. -/
theorem installed_sites_on_flag_program_in_menu (htail : 6400*(2048+1) ≤ n)
    (c : OldRows.Edge (OldRetainedInc (n := n) (by omega)) → ℝ)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (by omega)) O)
    (held : (x : M) → Fin q → B x) (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i)))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • held x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (receiver : Fin q → Fin 2) (D : Fin 2 → Set M) (hD : ∀ a, IsClosed (D a))
    (hdis : ∀ a b, a ≠ b → Disjoint (D a) (D b))
    (funding : Fin 2 → Set (Fin q)) (hpt : ∀ a, Disjoint (funding a) (range (oldPointSlot name)))
    (hpay : ∀ a i, i ∈ funding a → receiver i ≠ a)
    (hcomp : ∀ a x, x ∈ D a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => held x i.val))
    (hc : HasColoredMaterialSites q (siteColorBound (2^retainedPlaneExponent n+1)) (materialLoss held)) :
    let menu := retainedDonorMenu (M := M) I n q
    ∀ (r : RetainedOldLineName n → RetainedPlanePoint n → ℝ) (G : RetainedOldLineName n ⊕ RetainedPlanePoint n → M → ℝ)
      (ρ sf : RetainedOldLineName n → M → ℝ), MaterialFlagProgram (I := I) r G ρ sf →
    let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : RetainedOldLineName n) (name (upperSiteLabel s))
    ∃ K U : RetainedSite n q → Set M, ∃ η : ℝ, 0 < η ∧
      (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ materialLoss held ∩ U s ∧ Disjoint (U s) (D (receiver (upperSiteLabel s)))) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (K s) (K t)) ∧
      (∀ x ∈ materialLoss held, ∃ s : RetainedSite n q, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ materialLoss held ∩ O ⊆ K s) ∧
      (∀ s x, x ∈ K s → ∀ w, (x,w) ∈ normalizedHeldRelations held → η ≤ |w (upperSiteLabel s)|) ∧
      ∃ d ∈ menu, ∃ sw ∈ menu, OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag K U (materialCriticalFlags (I := I) r G)
        (fun l => interior {x | sf l x = 1}) (retainedOldMaskLoss n) ρ sf d sw := by
  letI : SecondCountableTopology H := I.secondCountableTopology
  let Δ := 2^retainedPlaneExponent n+1
  have pick := (exists_donor_masks_on_flag_program (I := I) (M := M) (Site := RetainedSite n q)
    (Color := Fin (siteColorBound Δ)) (P := RetainedPlanePoint n) (L := RetainedOldLineName n)).choose_spec.2
  intro menu r G ρ sf prog tag
  let Vpt (_ : RetainedPlanePoint n) := (⋃ a, D a)ᶜ
  obtain ⟨A,hA,hAc,hcount,hAs⟩ := physical_point_neighborhoods (H := H) name c held hh hcor hformal Vpt
    (fun _ => (isClosed_iUnion_of_finite hD).isOpen_compl)
    (purePointCore_outside_disabled (oldPointSlot name) held D funding hpt hcomp)
  have hstrong a x (hx : x ∈ A a) w (hw : (x,w) ∈ normalizedHeldRelations held) : w (oldPointSlot name a) ≠ 0 := by
    have h := hAs a x (subset_closure hx) w hw.1 hw.2.1 hw.2.2
    exact abs_pos.mp (lt_trans (by norm_num) h)
  obtain ⟨K,U,η,hη,hK,hsep,hcov,hfloor⟩ := exists_colored_eligible_held_sites (oldPointSlot name) A
    (fun a => (hA a).1) receiver D hD hdis funding hpt hpay held hh hcor hcomp hAc hstrong hc
  have hp s a (h : tag s = .inl a) : K s ⊆ closure (A a) := by
    have he := boundedOldTag_point (.inl ⟨0,by omega⟩ : RetainedOldLineName n) name (upperSiteLabel s) a h
    intro x hx
    have hm := ((hK s).2.2.2 ((hK s).2.2.1 hx).2).1.1
    rw [he,pointApproval_slot] at hm
    exact subset_closure hm
  obtain ⟨d,hd,sw,hsw,h⟩ := pick r G ρ sf prog (retainedPointStar (n := n) (by omega)) tag Δ
    (retainedPointStar_card (by omega)) K U upperSiteColor (fun s => ⟨(hK s).1,(hK s).2.1,(hK s).2.2.1.trans inter_subset_right⟩)
    hsep (pointTurnoffNames_card_of_subordinate tag K A hp hcount)
  refine ⟨K,U,η,hη,?_,hsep,hcov,hfloor,d,hd,sw,hsw,?_⟩
  · intro s
    exact ⟨(hK s).1,(hK s).2.1,(hK s).2.2.1,
      Set.disjoint_left.mpr fun _ hu hx => ((hK s).2.2.2 hu).1.2 hx⟩
  · let withDecision (dec : DecidableEq (RetainedOldLineName n)) : Prop :=
      @OldMaskLayout _ _ _ dec _ _ _ _ _ _ _ _ I _ _ (retainedPointStar (n := n) (by omega))
        tag K U (materialCriticalFlags (I := I) r G) (fun l => interior {x | sf l x = 1})
        (retainedOldMaskLoss n) ρ sf d sw
    have elected : withDecision (fun a b => Classical.propDecidable (a = b)) := by
      simpa only [withDecision,Fintype.card_fin,retainedOldMaskLoss,Δ] using h
    change withDecision (inferInstance : DecidableEq (RetainedOldLineName n))
    exact (congrArg withDecision (Subsingleton.elim _ _)).mp elected

/-- Freeze the scalar rewrite first, then select eligible colored donor
cores with their material floors and both actual smooth selectors. -/
theorem exists_installed_sites_on_flag_program (htail : 6400*(2048+1) ≤ n)
    (c : OldRows.Edge (OldRetainedInc (n := n) (by omega)) → ℝ)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (by omega)) O)
    (held : (x : M) → Fin q → B x) (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i)))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • held x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (receiver : Fin q → Fin 2) (D : Fin 2 → Set M) (hD : ∀ a, IsClosed (D a))
    (hdis : ∀ a b, a ≠ b → Disjoint (D a) (D b))
    (funding : Fin 2 → Set (Fin q)) (hpt : ∀ a, Disjoint (funding a) (range (oldPointSlot name)))
    (hpay : ∀ a i, i ∈ funding a → receiver i ≠ a)
    (hcomp : ∀ a x, x ∈ D a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => held x i.val))
    (hc : HasColoredMaterialSites q (siteColorBound (2^retainedPlaneExponent n+1)) (materialLoss held)) :
    ∃ menu : Set (RetainedSite n q → M → ℝ), menu.Countable ∧
    ∀ (r : RetainedOldLineName n → RetainedPlanePoint n → ℝ) (G : RetainedOldLineName n ⊕ RetainedPlanePoint n → M → ℝ)
      (ρ sf : RetainedOldLineName n → M → ℝ), MaterialFlagProgram (I := I) r G ρ sf →
    let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : RetainedOldLineName n) (name (upperSiteLabel s))
    ∃ K U : RetainedSite n q → Set M, ∃ η : ℝ, 0 < η ∧
      (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ materialLoss held ∩ U s ∧ Disjoint (U s) (D (receiver (upperSiteLabel s)))) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (K s) (K t)) ∧
      (∀ x ∈ materialLoss held, ∃ s : RetainedSite n q, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ materialLoss held ∩ O ⊆ K s) ∧
      (∀ s x, x ∈ K s → ∀ w, (x,w) ∈ normalizedHeldRelations held → η ≤ |w (upperSiteLabel s)|) ∧
      ∃ d ∈ menu, ∃ sw ∈ menu, OldMaskLayout I (retainedPointStar (n := n) (by omega)) tag K U (materialCriticalFlags (I := I) r G)
        (fun l => interior {x | sf l x = 1}) (retainedOldMaskLoss n) ρ sf d sw := by
  exact ⟨retainedDonorMenu (M := M) I n q,retainedDonorMenu_countable (M := M) I n q,
    installed_sites_on_flag_program_in_menu htail c name held hh hcor hformal receiver D hD hdis funding hpt hpay hcomp hc⟩

#print axioms exists_installed_sites_on_flag_program

end CriticalEmbedding.Coefficients
