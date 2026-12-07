import CriticalEmbedding.Coefficients.ColoredSiteElection
import CriticalEmbedding.Coefficients.RetainedMaskElection

/-! The compact material loss set and the eligible donors of TeX 640–687.
The coefficient of each donor is read on the actual, unoriented kernel
line of the physical held rows. The two disabled-tube exclusions are
expressed using the independent complementary held families. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Bundle Manifold Incidence Continuation
open scoped Classical BigOperators Topology InnerProductSpace ContDiff

section Graph

variable {M S : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] {W : M → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace S W)] [FiberBundle S W] [VectorBundle ℝ S W] [IsContinuousRiemannianBundle S W]
  {q : ℕ}

def normalizedHeldRelations (held : (x : M) → Fin q → W x) : Set (M × (Fin q → ℝ)) :=
  {z | (∀ i, |z.2 i| ≤ 1) ∧ (∃ j, |z.2 j| = 1) ∧ (∑ i, z.2 i • held z.1 i) = 0}

def materialLoss (held : (x : M) → Fin q → W x) : Set M := Prod.fst '' normalizedHeldRelations held

theorem normalizedHeldRelations_compact (held : (x : M) → Fin q → W x)
    (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i))) :
    IsCompact (normalizedHeldRelations held) := by
  let B := Set.pi (univ : Set (Fin q)) (fun _ => Icc (-1:ℝ) 1)
  let T := ⋃ j : Fin q, {z : M × (Fin q → ℝ) | |z.2 j| = 1}
  let K := {z : M × (Fin q → ℝ) | combination (fiberHeldRows (held z.1)) z.2 = 0}
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hT : IsClosed T := isClosed_iUnion_of_finite fun j =>
    isClosed_eq (((continuous_apply j).comp continuous_snd).abs) continuous_const
  have hK : IsClosed K := isClosed_materialCombination _ (continuous_fiberHeldRows held hh)
  have he : normalizedHeldRelations held = ((univ : Set M) ×ˢ B) ∩ (T ∩ K) := by
    ext z
    constructor
    · rintro ⟨hb,⟨j,hj⟩,hk⟩
      exact ⟨⟨mem_univ _,fun i _ => abs_le.mp (hb i)⟩, mem_iUnion.mpr ⟨j,hj⟩,
        (fiberHeldRows_combination_iff _ _).mpr hk⟩
    · rintro ⟨⟨_,hb⟩,ht,hk⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (show z ∈ ⋃ j : Fin q, {y : M × (Fin q → ℝ) | |y.2 j| = 1} from ht)
      exact ⟨fun i => abs_le.mpr (hb i (mem_univ i)),⟨j,hj⟩,
        (fiberHeldRows_combination_iff _ _).mp hk⟩
  rw [he]
  exact (isCompact_univ.prod hB).inter_right (hT.inter hK)

theorem materialLoss_compact (held : (x : M) → Fin q → W x)
    (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i))) :
    IsCompact (materialLoss held) := (normalizedHeldRelations_compact held hh).image continuous_fst

private theorem normalizedHeld_ne_zero {held : (x : M) → Fin q → W x} {x w}
    (h : (x,w) ∈ normalizedHeldRelations held) : w ≠ 0 := by
  obtain ⟨j,hj⟩ := h.2.1
  rintro rfl
  simpa using hj

/-- The use of a compact coordinate sphere in the definition does not
restrict the material locus, even if the row inventory is empty. -/
theorem mem_materialLoss_iff (held : (x : M) → Fin q → W x) (x : M) :
    x ∈ materialLoss held ↔ ∃ w : Fin q → ℝ, w ≠ 0 ∧ (∑ i, w i • held x i) = 0 := by
  constructor
  · rintro ⟨⟨_,w⟩,hw,rfl⟩
    exact ⟨w,normalizedHeld_ne_zero hw,hw.2.2⟩
  · rintro ⟨w,hw,hk⟩
    obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by by_contra! h; exact hw (funext h)
    obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun a => |w a|)
      ⟨j,Finset.mem_univ _⟩
    have hi := (abs_pos.mpr hj).trans_le (hmax j (Finset.mem_univ _))
    let c := |w i|⁻¹
    have hc : 0 < c := inv_pos.mpr hi
    have hi' : c * |w i| = 1 := inv_mul_cancel₀ hi.ne'
    refine ⟨(x,c • w),⟨?_,⟨i,?_⟩,?_⟩,rfl⟩
    · intro a
      change |c * w a| ≤ 1
      rw [abs_mul,abs_of_pos hc,← hi']
      exact mul_le_mul_of_nonneg_left (hmax a (Finset.mem_univ _)) hc.le
    · change |c * w i| = 1
      simpa only [abs_mul,abs_of_pos hc] using hi'
    · change (∑ a, (c * w a) • held x a) = 0
      simp only [mul_smul,← Finset.smul_sum,hk,smul_zero]

/-- Every normalized relation has a nonzero named coordinate on this
open material region. Its definition uses neither a gauge nor a sign. -/
def nonvanishingHeld (held : (x : M) → Fin q → W x) (i : Fin q) : Set M :=
  (Prod.fst '' (normalizedHeldRelations held ∩ {z | z.2 i = 0}))ᶜ

theorem nonvanishingHeld_open (held : (x : M) → Fin q → W x)
    (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i))) (i : Fin q) :
    IsOpen (nonvanishingHeld held i) :=
  (((normalizedHeldRelations_compact held hh).inter_right
    (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const)).image continuous_fst).isClosed.isOpen_compl

theorem mem_nonvanishingHeld_iff (held : (x : M) → Fin q → W x) (x : M) (i : Fin q) :
    x ∈ nonvanishingHeld held i ↔ ∀ w, (x,w) ∈ normalizedHeldRelations held → w i ≠ 0 := by
  constructor
  · intro h w hw hi
    exact h ⟨(x,w),⟨hw,hi⟩,rfl⟩
  · rintro h ⟨⟨_,w⟩,⟨hw,hi⟩,rfl⟩
    exact h w hw hi

theorem mem_nonvanishingHeld_of_one (held : (x : M) → Fin q → W x) {x : M}
    (hcor : Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    {w : Fin q → ℝ} (hr : (∑ i, w i • held x i) = 0) {i : Fin q} (hi : w i ≠ 0) :
    x ∈ nonvanishingHeld held i := by
  apply (mem_nonvanishingHeld_iff held x i).mpr
  intro v hv
  have hcor' : BaselineCorankAtMostOne (fiberHeldRows (held x)) := by
    unfold BaselineCorankAtMostOne
    rwa [fiberHeldRows_ker]
  obtain ⟨a,ha⟩ := baselineRelations_proportional hcor'
    (show w ≠ 0 by intro h; exact hi (congrFun h i))
    ((fiberHeldRows_combination_iff _ _).mpr hr) ((fiberHeldRows_combination_iff _ _).mpr hv.2.2)
  have han : a ≠ 0 := by intro h; exact normalizedHeld_ne_zero hv (by simpa [h] using ha)
  intro hzero
  exact (mul_ne_zero han hi) ((congrFun ha i).symm.trans hzero)

/-- A single strictly positive lower bound holds for the nominated
coordinates on all the compact site cores, including repeated names. -/
theorem heldSite_uniform_floor {J : Type*} [Fintype J] (held : (x : M) → Fin q → W x)
    (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i)))
    (K : J → Set M) (hk : ∀ j, IsCompact (K j)) (target : J → Fin q)
    (hsub : ∀ j, K j ⊆ nonvanishingHeld held (target j)) :
    ∃ η : ℝ, 0 < η ∧ ∀ j x, x ∈ K j → ∀ w, (x,w) ∈ normalizedHeldRelations held → η ≤ |w (target j)| := by
  let P (j : J) := normalizedHeldRelations held ∩ Prod.fst ⁻¹' K j
  have hP (j : J) : IsCompact (P j) := (normalizedHeldRelations_compact held hh).inter_right
    ((hk j).isClosed.preimage continuous_fst)
  let values := ⋃ j : J, (fun z : M × (Fin q → ℝ) => |z.2 (target j)|) '' P j
  have hval : IsCompact values := isCompact_iUnion fun j => (hP j).image
    (((continuous_apply (target j)).comp continuous_snd).abs)
  obtain ⟨η,hη,hbound⟩ := hval.exists_forall_le' continuous_id.continuousOn (by
    intro r hr
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show r ∈ ⋃ j : J,
      (fun z : M × (Fin q → ℝ) => |z.2 (target j)|) '' P j from hr)
    obtain ⟨z,hz,rfl⟩ := hj
    exact abs_pos.mpr ((mem_nonvanishingHeld_iff held z.1 (target j)).mp (hsub j hz.2) z.2 hz.1))
  exact ⟨η,hη,fun j x hx w hw => hbound _ (mem_iUnion.mpr ⟨j,(x,w),⟨hw,hx⟩,rfl⟩)⟩

end Graph

section Eligibility

variable {M S A : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [Fintype A]
  [NormedAddCommGroup S] [NormedSpace ℝ S] {W : M → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace S W)] [FiberBundle S W] [VectorBundle ℝ S W] [IsContinuousRiemannianBundle S W]
  {q : ℕ}

def pointApproval (slot : A ↪ Fin q) (V : A → Set M) (i : Fin q) : Set M :=
  if h : i ∈ range slot then V h.choose else univ

theorem pointApproval_slot (slot : A ↪ Fin q) (V : A → Set M) (a : A) :
    pointApproval slot V (slot a) = V a := by
  have h : slot a ∈ range slot := ⟨a,rfl⟩
  have he : h.choose = a := slot.injective h.choose_spec
  simp [pointApproval,h,he]

def eligibleHeld (slot : A ↪ Fin q) (V : A → Set M) (receiver : Fin q → Fin 2)
    (disabled : Fin 2 → Set M) (held : (x : M) → Fin q → W x) (i : Fin q) : Set M :=
  pointApproval slot V i ∩ (disabled (receiver i))ᶜ ∩ nonvanishingHeld held i

theorem eligibleHeld_open (slot : A ↪ Fin q) (V : A → Set M) (hV : ∀ a, IsOpen (V a))
    (receiver : Fin q → Fin 2) (disabled : Fin 2 → Set M) (hd : ∀ a, IsClosed (disabled a))
    (held : (x : M) → Fin q → W x) (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i))) (i : Fin q) :
    IsOpen (eligibleHeld slot V receiver disabled held i) := by
  apply IsOpen.inter _ (nonvanishingHeld_open held hh i)
  apply IsOpen.inter _ (hd _).isOpen_compl
  unfold pointApproval
  split <;> first | exact hV _ | exact isOpen_univ

private theorem funding_witness {D : Type*} [AddCommGroup D] [Module ℝ D] (held : Fin q → D)
    (F : Set (Fin q)) (hind : LinearIndependent ℝ (fun j : {i : Fin q // i ∉ F} => held j.val))
    {w : Fin q → ℝ} (hw : w ≠ 0) (hker : (∑ i, w i • held i) = 0) :
    ∃ i ∈ F, w i ≠ 0 := by
  by_contra! h
  let f (i : Fin q) := w i • held i
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ Fᶜ) f
  have hrest : (∑ i : {i : Fin q // i ∉ Fᶜ}, f i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [f,h _ (by simpa using i.property)]
  rw [hrest,add_zero] at hsplit
  have hzero := Fintype.linearIndependent_iff.mp hind (fun i : {i : Fin q // i ∉ F} => w i.val) (hsplit.trans hker)
  apply hw
  funext i
  by_cases hi : i ∈ F
  · exact h i hi
  · exact hzero ⟨i,hi⟩

/-- At a disabled tube the independent complementary actual sublist
forces a funding name whose other receiver is enabled. Off both tubes
one may use a nonpoint coefficient, except on the pure-point locus,
which is covered by the already elected point neighborhoods. -/
theorem eligibleHeld_cover (slot : A ↪ Fin q) (V : A → Set M) (receiver : Fin q → Fin 2)
    (disabled : Fin 2 → Set M) (hdis : ∀ a b, a ≠ b → Disjoint (disabled a) (disabled b))
    (funding : Fin 2 → Set (Fin q)) (hpoint : ∀ a, Disjoint (funding a) (range slot))
    (hpay : ∀ a i, i ∈ funding a → receiver i ≠ a)
    (held : (x : M) → Fin q → W x)
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    (hcomp : ∀ a x, x ∈ disabled a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => held x i.val))
    (hcover : ∀ x (w : Fin q → ℝ), w ≠ 0 → (∑ i, w i • held x i) = 0 → (∀ i ∉ range slot, w i = 0) → ∃ a, x ∈ V a)
    (hstrong : ∀ a x, x ∈ V a → ∀ w, (x,w) ∈ normalizedHeldRelations held → w (slot a) ≠ 0) :
    materialLoss held ⊆ ⋃ i, eligibleHeld slot V receiver disabled held i := by
  rintro _ ⟨⟨x,w⟩,hw,rfl⟩
  have hn := normalizedHeld_ne_zero hw
  by_cases hde : ∃ a, x ∈ disabled a
  · obtain ⟨a,ha⟩ := hde
    obtain ⟨i,hi,hwi⟩ := funding_witness (held x) (funding a) (hcomp a x ha) hn hw.2.2
    have hnpt : i ∉ range slot := fun h => Set.disjoint_left.mp (hpoint a) hi h
    refine mem_iUnion.mpr ⟨i,⟨?_,?_⟩,mem_nonvanishingHeld_of_one held (hcor x) hw.2.2 hwi⟩
    · simp [pointApproval,hnpt]
    · exact fun hb => Set.disjoint_left.mp (hdis (receiver i) a (hpay a i hi)) hb ha
  · have hen (i : Fin q) : x ∉ disabled (receiver i) := fun h => hde ⟨receiver i,h⟩
    by_cases hmix : ∃ i ∉ range slot, w i ≠ 0
    · obtain ⟨i,hi,hwi⟩ := hmix
      refine mem_iUnion.mpr ⟨i,⟨?_,hen i⟩,mem_nonvanishingHeld_of_one held (hcor x) hw.2.2 hwi⟩
      simp [pointApproval,hi]
    · push_neg at hmix
      obtain ⟨a,ha⟩ := hcover x w hn hw.2.2 hmix
      refine mem_iUnion.mpr ⟨slot a,⟨?_,hen _⟩,mem_nonvanishingHeld_of_one held (hcor x) hw.2.2 (hstrong a x ha w hw)⟩
      rwa [pointApproval_slot]

/-- The pure compact relation core stays outside both receiving tubes
using exactly the same complementary independence as the mixed case. -/
theorem purePointCore_outside_disabled (slot : A ↪ Fin q) (held : (x : M) → Fin q → W x)
    (disabled : Fin 2 → Set M) (funding : Fin 2 → Set (Fin q))
    (hpoint : ∀ a, Disjoint (funding a) (range slot))
    (hcomp : ∀ a x, x ∈ disabled a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => held x i.val))
    (p : A) : purePointCore slot (fun x => fiberHeldRows (held x)) p ⊆ (⋃ a, disabled a)ᶜ := by
  rintro x ⟨w,_,hp,hk,hs⟩ hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  have hw : w ≠ 0 := by intro h; simpa [h] using hp
  obtain ⟨i,hi,hwi⟩ := funding_witness (held x) (funding a) (hcomp a x ha) hw
    ((fiberHeldRows_combination_iff _ _).mp hk)
  exact hwi (hs i fun h => Set.disjoint_left.mp (hpoint a) hi h)

end Eligibility

section Colored

variable {M S E H A T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [Fintype A] [Countable T]
  [NormedAddCommGroup S] [NormedSpace ℝ S] {W : M → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace S W)] [FiberBundle S W] [VectorBundle ℝ S W] [IsContinuousRiemannianBundle S W]
  {q d : ℕ}

/-- The physical held tuple itself determines the compact loss locus.
All donors have one common positive coefficient bound in all normalized
relations over their cores, and retain their own enabled receiver. -/
theorem exists_colored_eligible_held_sites (slot : A ↪ Fin q) (V : A → Set M) (hV : ∀ a, IsOpen (V a))
    (receiver : Fin q → Fin 2) (disabled : Fin 2 → Set M) (hD : ∀ a, IsClosed (disabled a))
    (hdis : ∀ a b, a ≠ b → Disjoint (disabled a) (disabled b))
    (funding : Fin 2 → Set (Fin q)) (hpoint : ∀ a, Disjoint (funding a) (range slot))
    (hpay : ∀ a i, i ∈ funding a → receiver i ≠ a)
    (held : (x : M) → Fin q → W x) (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i)))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    (hcomp : ∀ a x, x ∈ disabled a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => held x i.val))
    (hcover : ∀ x (w : Fin q → ℝ), w ≠ 0 → (∑ i, w i • held x i) = 0 → (∀ i ∉ range slot, w i = 0) → ∃ a, x ∈ V a)
    (hstrong : ∀ a x, x ∈ V a → ∀ w, (x,w) ∈ normalizedHeldRelations held → w (slot a) ≠ 0)
    (hcolored : HasColoredMaterialSites q d (materialLoss held)) :
    ∃ core allowed : UpperSite q d → Set M, ∃ η : ℝ, 0 < η ∧
      (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ materialLoss held ∩ allowed s ∧
        allowed s ⊆ eligibleHeld slot V receiver disabled held (upperSiteLabel s)) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (core s) (core t)) ∧
      (∀ x ∈ materialLoss held, ∃ s : UpperSite q d, ∃ G : Set M, IsOpen G ∧ x ∈ G ∧ materialLoss held ∩ G ⊆ core s) ∧
      ∀ s x, x ∈ core s → ∀ w, (x,w) ∈ normalizedHeldRelations held → η ≤ |w (upperSiteLabel s)| := by
  let U := eligibleHeld slot V receiver disabled held
  obtain ⟨K,G,hK,hsep,hcov⟩ := hcolored U (eligibleHeld_open slot V hV receiver disabled hD held hh)
    (eligibleHeld_cover slot V receiver disabled hdis funding hpoint hpay held hcor hcomp hcover hstrong)
  obtain ⟨η,hη,hfloor⟩ := heldSite_uniform_floor held hh K (fun s => (hK s).1) upperSiteLabel
    (fun s x hx => ((hK s).2.2.2 ((hK s).2.2.1 hx).2).2)
  exact ⟨K,G,η,hη,hK,hsep,hcov,hfloor⟩

end Colored

#print axioms mem_materialLoss_iff
#print axioms exists_colored_eligible_held_sites

end CriticalEmbedding.Coefficients
