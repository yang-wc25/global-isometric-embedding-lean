import CriticalEmbedding.Convergence.PhysicalMixedChartSources
import CriticalEmbedding.Convergence.Smoothing.NativeGridOverlap

/-! Every native spatial cell carries exactly one orientation of each
nonzero folded word detected on that cell. The finite indexing,
zero-frequency term and multiplicity of the actual partition are kept
in the same spatial sum. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {κ J : Type*} [DecidableEq κ]
local notation "Row" => κ →₀ ℤ
local notation "Coeffs" => (Row →₀ ℝ) × (Row →₀ ℝ)

/-- Signed-frequency contribution before folding. -/
def integerRealTerm (θ : Row →+ ℝ) (f : Coeffs) (m : Row) : ℝ :=
  f.1 m*Real.cos (θ m)+f.2 m*Real.sin (θ m)

theorem integerRealTerm_fold (θ : Row →+ ℝ) (f : Coeffs) (m : Row) :
    integerRealTerm θ f m+integerRealTerm θ f (-m) =
      (Complex.exp ((θ m:ℂ)*Complex.I)*foldedIntegerSource f m).re := by
  simp [integerRealTerm,foldedIntegerSource,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg] <;> ring

theorem trigRealize_on_words (P : Finset κ) (k : ℕ) (θ : Row →+ ℝ) (f : Coeffs) (words : IntegerTableOn P k f) :
    trigRealize θ f = ∑ m ∈ integerPrimaryWords P k, integerRealTerm θ f m := by
  classical
  have bounded (g : Row →₀ ℝ) (off : ∀ x, x ∉ integerPrimaryWords P k → g x = 0) :
      g.support ⊆ integerPrimaryWords P k := fun x hx ↦ by
    by_contra no
    exact (Finsupp.mem_support_iff.mp hx) (off x no)
  have eval (g : Row →₀ ℝ) (φ : Row → ℝ) (off : ∀ x, x ∉ integerPrimaryWords P k → g x = 0) :
      Finsupp.linearCombination ℝ φ g = ∑ m ∈ integerPrimaryWords P k, g m*φ m := by
    rw [Finsupp.linearCombination_apply]
    change (∑ m ∈ g.support, g m*φ m) = _
    exact Finset.sum_subset (bounded g off) (fun a _ absent ↦ by rw [Finsupp.notMem_support_iff.mp absent,zero_mul])
  rw [trigRealize,LinearMap.coprod_apply,eval _ _ (fun x hx ↦ (words x hx).1),eval _ _ (fun x hx ↦ (words x hx).2),
    ← Finset.sum_add_distrib] <;> rfl

private theorem integerRow_ne_neg_of_ne_zero {m : Row} (nz : m ≠ 0) : m ≠ -m := by
  intro same
  apply nz
  ext i
  have slot := DFunLike.congr_fun same i
  change m i = -(m i) at slot
  change m i = 0
  omega

section Fold
variable {n : ℕ}
local notation "X" => E n
local notation "Source" => X → X → X → Coeffs

/-- Include each detected sign class once, even when a class chosen on
the cell happens to vanish at the point. Unrepresented opposite terms
cancel in pairs. The zero row is kept once as the scalar mean. -/
theorem trigRealize_selectedReturnWordSet (P : Finset κ) (k : ℕ) (O : Set X) (f : Source)
    (words : ∀ y ∈ O, ∀ u v, IntegerTableOn P k (f u v y))
    (θ : Row →+ ℝ) (z : X) (hz : z ∈ O) (u v : X) :
    trigRealize θ (f u v z) = (f u v z).1 0+∑ m ∈ selectedReturnWordSet P k O f,
      (Complex.exp ((θ m:ℂ)*Complex.I)*foldedIntegerSource (f u v z) m).re := by
  classical
  let R := selectedReturnWordSet P k O f
  let T := integerPrimaryWords P k
  let B := insert 0 (R ∪ R.image Neg.neg)
  let t := integerRealTerm θ (f u v z)
  have inT {m : Row} (hm : m ∈ R) : m ∈ T := (Finset.mem_filter.mp (orientIntegerRows_subset _ hm)).1
  have disjoint : Disjoint R (R.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨nz,_,_,y,hy,a,b,active⟩ := selectedReturnWordSet_spec hm
    obtain ⟨rep,_,unique⟩ := selectedReturnWordSet_complete words hy a b nz active
    have refl := unique m ⟨hm,Or.inl rfl⟩
    have other := unique (-m) ⟨hx,Or.inr (by simp)⟩
    exact integerRow_ne_neg_of_ne_zero nz (refl.trans other.symm)
  have notZero : 0 ∉ R := fun h ↦ (selectedReturnWordSet_spec h).1 rfl
  have zeroOut : 0 ∉ R ∪ R.image Neg.neg := by
    intro found
    rcases Finset.mem_union.mp found with direct | inverse
    · exact notZero direct
    · obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp inverse
      exact (selectedReturnWordSet_spec hq).1 (neg_eq_zero.mp eq)
  have subset : B ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact integerPrimaryWords_zero_mem P k
    rcases Finset.mem_union.mp h with h | h
    · exact inT h
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
      exact integerPrimaryWords_neg (inT hm)
  have swap (x : Row) : -x ∈ B ↔ x ∈ B := by
    change -x ∈ insert 0 (R ∪ R.image Neg.neg) ↔ x ∈ insert 0 (R ∪ R.image Neg.neg)
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_image,neg_eq_zero]
    constructor
    · rintro (h | h | ⟨m,hm,he⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨-x,h,neg_neg x⟩)
      · exact Or.inr (Or.inl (neg_injective he ▸ hm))
    · rintro (h | h | ⟨m,hm,rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨x,h,rfl⟩)
      · exact Or.inr (Or.inl (by simpa using hm))
  let rest := T \ B
  have restSwap (m : Row) : -m ∈ rest ↔ m ∈ rest := by
    simp only [rest,Finset.mem_sdiff,swap]
    exact and_congr ⟨fun y ↦ by simpa using integerPrimaryWords_neg y,integerPrimaryWords_neg⟩ Iff.rfl
  have negImage : rest.image Neg.neg = rest := by
    ext m
    constructor
    · rintro h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      exact (restSwap _).2 ht
    · intro hm
      exact Finset.mem_image.mpr ⟨-m,(restSwap _).2 hm,neg_neg _⟩
  have pairZero (m : Row) (hm : m ∈ rest) : t m+t (-m) = 0 := by
    have absent : m ∉ B := (Finset.mem_sdiff.mp hm).2
    have nz : m ≠ 0 := fun h ↦ absent (Finset.mem_insert.mpr (Or.inl h))
    have off : foldedIntegerSource (f u v z) m = 0 := by
      by_contra active
      obtain ⟨a,⟨ha,h | h⟩,_⟩ := selectedReturnWordSet_complete words hz u v nz active
      · exact absent (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa only [h] using ha)))
      · exact absent (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,ha,h.symm⟩)))
    change integerRealTerm θ (f u v z) m+integerRealTerm θ (f u v z) (-m) = 0
    rw [integerRealTerm_fold,off,mul_zero,Complex.zero_re]
  have equalSum : (∑ x ∈ rest, t (-x)) = ∑ x ∈ rest, t x := by
    calc
      _ = ∑ x ∈ rest.image Neg.neg, t x := (Finset.sum_image (fun _ _ _ _ eq ↦ neg_injective eq)).symm
      _ = _ := by rw [negImage]
  have removed : ∑ x ∈ rest, t x = 0 := by
    have h := Finset.sum_eq_zero (s := rest) (f := fun x ↦ t x+t (-x)) pairZero
    rw [Finset.sum_add_distrib,equalSum] at h
    linarith
  rw [trigRealize_on_words P k θ (f u v z) (words z hz u v)]
  change (∑ x ∈ T,t x) = _
  calc
    _ = (∑ x ∈ rest,t x)+∑ x ∈ B,t x := (Finset.sum_sdiff subset).symm
    _ = t 0+((∑ m ∈ R, t m)+∑ m ∈ R, t (-m)) := by
      rw [removed,zero_add,Finset.sum_insert zeroOut,Finset.sum_union disjoint,
        Finset.sum_image (fun _ _ _ _ eq ↦ neg_injective eq)]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      have term0 : t 0 = (f u v z).1 0 := by simp [t,integerRealTerm]
      rw [term0]
      exact congrArg (_+·) (Finset.sum_congr rfl (fun m _ ↦ integerRealTerm_fold θ (f u v z) m))

end Fold

section Index
variable {Cut : Type*} [Fintype Cut]

abbrev MixedGridEntries (S : Cut → Finset Row) := (c : Cut) × ↥(S c)

def mixedGridIndex (S : Cut → Finset Row) : Fin (Fintype.card (MixedGridEntries S)) ≃ MixedGridEntries S :=
  (Fintype.equivFin _).symm

def mixedGridCell (S : Cut → Finset Row) (a : Fin (Fintype.card (MixedGridEntries S))) : Cut :=
  (mixedGridIndex S a).1

def mixedGridLabel (S : Cut → Finset Row) (a : Fin (Fintype.card (MixedGridEntries S))) : Row :=
  (mixedGridIndex S a).2.val

theorem mixedGridCell_label_injective (S : Cut → Finset Row) :
    Injective (fun a ↦ (mixedGridCell S a,mixedGridLabel S a)) := by
  intro a b eq
  apply (mixedGridIndex S).injective
  have unique : Injective (fun q : MixedGridEntries S ↦ (q.1,q.2.val)) := by
    rintro ⟨c,⟨m,hm⟩⟩ ⟨d,⟨v,hv⟩⟩ same
    cases same
    rfl
  exact unique eq

theorem mixedGridIndex_sum (S : Cut → Finset Row) (f : Cut → Row → ℝ) :
    (∑ a, f (mixedGridCell S a) (mixedGridLabel S a)) = ∑ c, ∑ m ∈ S c, f c m := by
  classical
  calc
    _ = ∑ q : MixedGridEntries S, f q.1 q.2 := (mixedGridIndex S).sum_comp (fun q ↦ f q.1 q.2)
    _ = _ := by rw [Fintype.sum_sigma]; simp [Finset.sum_attach]

theorem mixedGridIndex_covers {n : ℕ} (P : Cut → Finset κ) (k : ℕ) (O : Cut → Set (E n))
    (f : Cut → E n → E n → E n → Coeffs)
    (support : ∀ c y, y ∈ O c → ∀ u v, IntegerTableOn (P c) k (f c u v y)) :
    let S := fun c ↦ selectedReturnWordSet (P c) k (O c) (f c)
    (∀ a, mixedGridLabel S a ≠ 0 ∧ (mixedGridLabel S a).support ⊆ P (mixedGridCell S a) ∧
      (∑ l ∈ (mixedGridLabel S a).support, |(mixedGridLabel S a l : ℝ)|) ≤ (k:ℝ) ∧
      ∃ y ∈ O (mixedGridCell S a), ∃ u v, foldedIntegerSource (f (mixedGridCell S a) u v y) (mixedGridLabel S a) ≠ 0) ∧
    ∀ c y, y ∈ O c → ∀ u v m, m ≠ 0 → foldedIntegerSource (f c u v y) m ≠ 0 →
      ∃! a, mixedGridCell S a = c ∧ (m = mixedGridLabel S a ∨ m = -mixedGridLabel S a) := by
  intro S
  constructor
  · intro a
    exact selectedReturnWordSet_spec (mixedGridIndex S a).2.property
  · intro c y hy u v m nz active
    obtain ⟨r,⟨hr,rep⟩,unique⟩ := selectedReturnWordSet_complete (support c) hy u v nz active
    let a := (mixedGridIndex S).symm ⟨c,⟨r,hr⟩⟩
    have ca : mixedGridCell S a = c := by
      change ((mixedGridIndex S) ((mixedGridIndex S).symm ⟨c,⟨r,hr⟩⟩)).1 = c
      rw [Equiv.apply_symm_apply]
    have la : mixedGridLabel S a = r := by
      change ((mixedGridIndex S) ((mixedGridIndex S).symm ⟨c,⟨r,hr⟩⟩)).2.1 = r
      rw [Equiv.apply_symm_apply]
    refine ⟨a,⟨ca,by simpa only [la] using rep⟩,?_⟩
    intro b hb
    apply mixedGridCell_label_injective S
    have has : mixedGridLabel S b ∈ S c := by
      rw [← hb.1]
      exact (mixedGridIndex S b).2.property
    apply Prod.ext (hb.1.trans ca.symm)
    exact (unique _ ⟨has,hb.2⟩).trans la.symm

/-- Reindex the very same spatially weighted signed Fourier sum. A
missing sign class contributes zero on that cell; the zero row remains
under the same spatial weight as that cell's nonzero rows. -/
theorem mixedGridIndex_fourier_sum {n : ℕ} (P : Cut → Finset κ) (k : ℕ) (O : Cut → Set (E n))
    (f : Cut → E n → E n → E n → Coeffs)
    (support : ∀ c y, y ∈ O c → ∀ u v, IntegerTableOn (P c) k (f c u v y))
    (mask : Cut → ℝ) (θ : Cut → Row →+ ℝ) (z u v : Cut → E n) (hit : ∀ c, mask c ≠ 0 → z c ∈ O c) :
    let S := fun c ↦ selectedReturnWordSet (P c) k (O c) (f c)
    let table := fun c ↦ f c (u c) (v c) (z c)
    (∑ c, mask c*trigRealize (θ c) (table c)) = (∑ c, mask c*(table c).1 0)+
      ∑ a, mask (mixedGridCell S a)*(Complex.exp (((θ (mixedGridCell S a) (mixedGridLabel S a):ℝ):ℂ)*Complex.I)*
        foldedIntegerSource (table (mixedGridCell S a)) (mixedGridLabel S a)).re := by
  classical
  intro S table
  let φ := fun c m ↦ (Complex.exp ((θ c m:ℂ)*Complex.I)*foldedIntegerSource (table c) m).re
  change _ = (∑ c, mask c*(table c).1 0)+∑ a, mask (mixedGridCell S a)*φ (mixedGridCell S a) (mixedGridLabel S a)
  rw [mixedGridIndex_sum S (fun c m ↦ mask c*φ c m),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases zero : mask c = 0
  · simp [zero]
  · have row := trigRealize_selectedReturnWordSet (P c) k (O c) (f c) (support c) (θ c) (z c) (hit c zero) (u c) (v c)
    change trigRealize (θ c) (table c) = (table c).1 0+∑ m ∈ S c,φ c m at row
    rw [row,mul_add,Finset.mul_sum]

end Index

section Geometry
variable {n : ℕ} {Cut «ι» M V F : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,E n)
local notation "Word" => MixedIntegerWord κ «ι» V F n q
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- At a point in the closure of the nonzero incoming rows, continuity
of the inverse chart moves every complement neighborhood back to the
solving chart. This retains the true closed support of its cutoff. -/
theorem mixedWordBody_subset_material_support (e : OpenPartialHomeomorph M X) («D» : Word) (mask : M → ℝ)
    (inside : «D».body ⊆ e.target)
    (zero : ∀ y ∈ «D».domain, mask (e.symm y) = 0 → «D».forcing.1 y = 0 ∧ «D».forcing.2 y = 0) :
    e.symm '' «D».body ⊆ tsupport mask := by
  rintro _ ⟨y,hy,rfl⟩
  by_contra outside
  have hnear : ∀ᶠ z in 𝓝 y, e.symm z ∉ tsupport mask :=
    (e.continuousAt_symm (inside hy)) ((isClosed_tsupport mask).isOpen_compl.mem_nhds outside)
  have often : ∃ᶠ z in 𝓝 y, z ∈ «D».domain ∧ («D».forcing.1 z ≠ 0 ∨ «D».forcing.2 z ≠ 0) :=
    mem_closure_iff_frequently.mp hy
  obtain ⟨z,⟨hd,nonzero⟩,off⟩ := (often.and_eventually hnear).exists
  have fixed := zero z hd (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
  exact nonzero.elim (fun bad ↦ bad fixed.1) (fun bad ↦ bad fixed.2)

theorem mixedFoldedBody_subset_partition («D» : Word) (j : V ≃ₗ[ℝ] SymmetricSquare X) (L : Site)
    (U B C : Weight) (i : Fin 3) («π» : SmoothPartitionOfUnity Cut IM M univ) (c : Cut)
    (mask : X → ℝ) (vanishes : ∀ y ∈ «D».domain, «π» c ((L.chart «D».source).symm y) = 0 → mask y = 0) :
    let W := «D».withFoldedSource j L U B C i mask
    W.body ⊆ (L.chart W.source).target → (L.chart W.source).symm '' W.body ⊆ tsupport («π» c) := by
  intro W inside
  apply mixedWordBody_subset_material_support (L.chart W.source) W («π» c) inside
  intro y hy zero
  have killed := vanishes y hy zero
  simp [W,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,killed]

theorem mixedGrid_active_cuts {N : ℕ} [DecidableEq Cut] (chart : «ι» → OpenPartialHomeomorph M X)
    (W : Fin N → Word) (cut : Fin N → Cut) («π» : SmoothPartitionOfUnity Cut IM M univ)
    (carried : ∀ a, (chart (W a).source).symm '' (W a).body ⊆ tsupport («π» (cut a))) (b : «ι») (z : X) :
    (activeIntegerPacketModes chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image cut ⊆
      «π».fintsupport ((chart b).symm z) := by
  classical
  intro c hc
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
  exact («π».mem_fintsupport_iff _ _).mpr (carried a (Finset.mem_filter.mp ha).2)

/-- The physical grid pays the possible cutoff multiplicity without
counting all the words allocated on the grid. No dependence on the
native spacing or on the number of surviving signed frequencies arises. -/
theorem mixedGrid_cutCount_of_partition {P : Type*} [Fintype P] [DecidableEq P] {N : ℕ}
    (base : P → OpenPartialHomeomorph M X) (window : P → Set M) (origin : P → X)
    (spacing : {a : ℝ // 0 < a}) (I : Finset (P × (Fin n → ℤ)))
    («π» : SmoothPartitionOfUnity I IM M univ)
    (subordinate : «π».IsSubordinate (fun a ↦ nativeGridWindow (base a.val.1) (window a.val.1) (origin a.val.1) spacing a.val.2))
    (L : Site) (j : V ≃ₗ[ℝ] SymmetricSquare X) (U B C : Weight) (i : Fin 3)
    (cells : Fin N → Word) (cut : Fin N → I) (mask : Fin N → X → ℝ)
    (vanishes : ∀ a y, y ∈ (cells a).domain → «π» (cut a) ((L.chart (cells a).source).symm y) = 0 → mask a y = 0) :
    let W := fun a ↦ (cells a).withFoldedSource j L U B C i (mask a)
    (∀ a, (W a).body ⊆ (L.chart (W a).source).target) →
    ∀ b z, (((activeIntegerPacketModes L.chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image cut).card:ℝ) ≤
      (Fintype.card P:ℝ)*2^n := by
  classical
  intro W inside b z
  exact_mod_cast (Finset.card_le_card (mixedGrid_active_cuts L.chart W cut «π»
    (fun a ↦ mixedFoldedBody_subset_partition (cells a) j L U B C i «π» (cut a) (mask a) (vanishes a) (inside a)) b z)).trans
      (nativeGrid_partition_overlap base window origin spacing I «π» subordinate _)

end Geometry

section Installed
variable {n : ℕ} {Cut «ι» M V F : Type*} [Fintype Cut] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,E n)
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» V F n q

/-- Use the selected label and its native chart in the geometric record.
Its integer carrier uses these same material phases and wavelengths. -/
def mixedGridWord (L : Site) (S : Cut → Finset Row) (origin : Cut → «ι») (geometry : Cut → Row → Word)
    (a : Fin (Fintype.card (MixedGridEntries S))) : Word :=
  let c := mixedGridCell S a
  let m := mixedGridLabel S a
  {geometry c m with source := origin c,label := m,phase := L.phase (origin c),wavelength := L.wavelength (origin c)}

theorem mixedGridWord_unique (L : Site) (S : Cut → Finset Row) (origin : Cut → «ι») (geometry : Cut → Row → Word) :
    Injective (fun a ↦ (mixedGridCell S a,(mixedGridWord L S origin geometry a).label)) :=
  mixedGridCell_label_injective S

private theorem materialAngle_same (site : Site) (phase : κ → M → ℝ) (wavelength : κ → ℝ)
    (a b : «ι») (z : X) (hit : (site.chart a).symm z ∈ (site.chart b).source) :
    let L := site.withMaterialPhases phase wavelength
    materialIntegerAngle (L.phase a) (L.wavelength a) z =
      materialIntegerAngle (L.phase b) (L.wavelength b) (L.chart b ((L.chart a).symm z)) := by
  intro L
  apply AddMonoidHom.ext
  intro r
  change (∑ l ∈ r.support, (r l:ℝ)*phase l ((site.chart a).symm z)/wavelength l) =
    ∑ l ∈ r.support, (r l:ℝ)*phase l ((site.chart b).symm ((site.chart b) ((site.chart a).symm z)))/wavelength l
  rw [(site.chart b).left_inv hit]

private theorem materialIntegerPhase_value (m : Row) (φ : κ → X → ℝ) (wavelength : κ → ℝ) (z : X) :
    Complex.exp ((materialIntegerAngle φ wavelength z m:ℂ)*Complex.I) = materialIntegerPhase m φ wavelength z := by
  change _ = ∏ l ∈ m.support, Complex.exp (Complex.I*((φ l z/wavelength l:ℝ):ℂ))^(m l)
  rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ wavelength) z,mul_comm Complex.I] <;> rfl

/-- Reconstruct the physical signed table at the observation using the
actual partition of unity and the material chart of each selected word.
Its zero coefficient is the unique mean term at this observation. -/
theorem mixedGrid_physical_fourier_sum (site : Site) (phase : κ → M → ℝ) (wavelength : κ → ℝ)
    (U B C : Weight) (i : Fin 3) (origin : Cut → «ι») (P : Cut → Finset κ) (O : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ) :
    let L := site.withMaterialPhases phase wavelength
    let f := fun c ↦ L.forcing U B C i (origin c)
    let S := fun c ↦ selectedReturnWordSet (P c) (i.val+2) (O c) (f c)
    (∀ c y, y ∈ O c → ∀ u v, IntegerTableOn (P c) (i.val+2) (f c u v y)) →
    (∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ O c) →
    ∀ (b : «ι») (z u v : X), z ∈ (L.chart b).target →
    let x := (L.chart b).symm z
    let center := fun c ↦ L.chart (origin c) x
    let J := fun c ↦ fderiv ℝ ((L.chart (origin c) : M → X) ∘ ((L.chart b).symm : X → M)) z
    let table := L.forcing U B C i b u v z
    let θ := materialIntegerAngle (L.phase b) (L.wavelength b) z
    trigRealize θ table = table.1 0+
      ∑ a : Fin (Fintype.card (MixedGridEntries S)),
        let c := mixedGridCell S a
        let m := mixedGridLabel S a
        «π» c x*(materialIntegerPhase m (L.phase (origin c)) (L.wavelength (origin c)) (center c)*
          foldedIntegerSource (f c (J c u) (J c v) (center c)) m).re := by
  classical
  intro L f S support hit b z u v hz x center J table θ
  let angles := fun c ↦ materialIntegerAngle (L.phase (origin c)) (L.wavelength (origin c)) (center c)
  let rows := fun c ↦ f c (J c u) (J c v) (center c)
  have total : ∑ c, «π» c x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using «π».sum_eq_one (Set.mem_univ x)
  have compare (c : Cut) (paid : «π» c x ≠ 0) : table = rows c ∧ θ = angles c := by
    have inside := (hit c x paid).1
    exact ⟨L.forcing_chart_transition U B C i b (origin c) z u v hz inside
      (U.materialAgreement_of_pullback site phase wavelength hz inside)
      (fun _ ↦ B.materialAgreement_of_pullback site phase wavelength hz inside)
      (fun _ ↦ C.materialAgreement_of_pullback site phase wavelength hz inside),
      materialAngle_same site phase wavelength b (origin c) z inside⟩
  have purchase := mixedGridIndex_fourier_sum P (i.val+2) O f support (fun c ↦ «π» c x) angles center (fun c ↦ J c u)
    (fun c ↦ J c v) (fun c paid ↦ (hit c x paid).2)
  have value : (∑ c, «π» c x*trigRealize (angles c) (rows c)) = trigRealize θ table := by
    calc
      _ = ∑ c, «π» c x*trigRealize θ table := Finset.sum_congr rfl (fun c _ ↦ by
        by_cases paid : «π» c x = 0
        · simp only [paid,zero_mul]
        · rw [(compare c paid).1,(compare c paid).2])
      _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  have zero : (∑ c, «π» c x*(rows c).1 0) = table.1 0 := by
    calc
      _ = ∑ c, «π» c x*table.1 0 := Finset.sum_congr rfl (fun c _ ↦ by
        by_cases paid : «π» c x = 0
        · simp only [paid,zero_mul]
        · rw [(compare c paid).1])
      _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  rw [← value,purchase,zero]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [angles,rows,materialIntegerPhase_value,S]

end Installed

section Symbols
variable {n q : ℕ} {M Cut «ι» V F : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype Cut] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,E n)
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» V F n q

private theorem grid_real_principal (a b c : ℂ) (t : ℝ) :
    (a*((t:ℂ)*(b+c)/2)).re = (t*(a*b).re+t*(a*c).re)/2 := by
  have split : a*((t:ℂ)*(b+c)/2) = ((t/2:ℝ):ℂ)*(a*b+a*c) := by push_cast; ring
  rw [split]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero]
  ring

/-- The canonical observed principal of one globally installed dual
is exactly the same partition weight times the symmetric folded source.
The branch outside the solving chart or domain charges zero. -/
theorem mixedGrid_observed_principal (L : Site) (j : V ≃ₗ[ℝ] SymmetricSquare X) (U B C : Weight)
    (i : Fin 3) («π» : SmoothPartitionOfUnity Cut IM M univ) (S : Cut → Finset Row)
    (origin : Cut → «ι») (geometry : Cut → Row → Word) (a : Fin (Fintype.card (MixedGridEntries S))) :
    let c := mixedGridCell S a
    let m := mixedGridLabel S a
    let raw := mixedGridWord L S origin geometry a
    let e := L.chart (origin c)
    let mask := fun y : X ↦ «π» c (e.symm y)
    let W := raw.withFoldedSource j L U B C i mask
    (∀ x, «π» c x ≠ 0 → x ∈ e.source ∧ e x ∈ raw.domain) →
    ∀ (b : «ι») (z u v : X), z ∈ (L.chart b).target →
    let ob := L.chart b
    let x := ob.symm z
    let y := e x
    let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
    let p := W.carrier y
    let f := fun u v ↦ foldedIntegerSource (L.forcing U B C i (origin c) (J u) (J v) y) m
    (observedIntegerCarrier e ob W.domain W.carrier z*
      observedIntegerPrincipal e ob W.domain (integerReturnPrincipal j W.forcing) u v z).re =
      («π» c x*(p*f u v).re+«π» c x*(p*f v u).re)/2 := by
  classical
  intro c m raw e mask W covers b z u v hz ob x y J p f
  by_cases h : z ∈ integerModeSolveOverlap e ob W.domain
  · have hit : x ∈ e.source := h.1.2
    have target : y ∈ e.target := e.map_source hit
    have idNear : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 y] id :=
      (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target from fun t ht ↦ e.right_inv ht).eventuallyEq_of_mem
        (e.open_target.mem_nhds target)
    have idJ (t : X) : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y t = t := by
      rw [idNear.fderiv_eq,fderiv_id] <;> rfl
    have read := quarticFoldedSourceRows_principal j (U.carriers (L.phase (origin c)) (L.wavelength (origin c)))
      (B.carriers (L.phase (origin c)) (L.wavelength (origin c))) (C.carriers (L.phase (origin c)) (L.wavelength (origin c)))
      e e m i mask y (J u) (J v)
    change integerReturnPrincipal j W.forcing (J u) (J v) y = _ at read
    have same : mask y = «π» c x := congrArg («π» c) (e.left_inv hit)
    have principal : integerReturnPrincipal j W.forcing (J u) (J v) y = ((«π» c x:ℝ):ℂ)*(f u v+f v u)/2 := by
      simpa only [f,MixedPhysicalSite.forcing,idJ,Function.comp_apply,e.right_inv target,same] using read
    simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos h]
    change (p*integerReturnPrincipal j W.forcing (J u) (J v) y).re = _
    rw [principal,grid_real_principal]
  · have noPay : «π» c x = 0 := by
      by_contra nonzero
      obtain ⟨hit,inside⟩ := covers x nonzero
      exact h ⟨⟨hz,hit⟩,inside⟩
    simp [observedIntegerCarrier,observedIntegerPrincipal,h,noPay]

/-- Subtracting the actual finite principal family leaves precisely the
mean of the two tangent-slot orders. All three quantities use the same
observing chart, the same old fields and the same spatial partition. -/
theorem mixedGrid_physical_principal_sum (site : Site) (phase : κ → M → ℝ) (wavelength : κ → ℝ)
    (U B C : Weight) (i : Fin 3) (origin : Cut → «ι») (P : Cut → Finset κ) (O : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ) (j : V ≃ₗ[ℝ] SymmetricSquare X) (geometry : Cut → Row → Word) :
    let L := site.withMaterialPhases phase wavelength
    let f := fun c ↦ L.forcing U B C i (origin c)
    let S := fun c ↦ selectedReturnWordSet (P c) (i.val+2) (O c) (f c)
    (∀ c y, y ∈ O c → ∀ u v, IntegerTableOn (P c) (i.val+2) (f c u v y)) →
    (∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ O c) →
    (∀ c m, m ∈ S c → O c ⊆ (geometry c m).domain) →
    ∀ (b : «ι») (z u v : X), z ∈ (L.chart b).target →
    let θ := materialIntegerAngle (L.phase b) (L.wavelength b) z
    let obs := fun u v ↦ L.forcing U B C i b u v z
    let W := fun a : Fin (Fintype.card (MixedGridEntries S)) ↦
      let c := mixedGridCell S a
      let raw := mixedGridWord L S origin geometry a
      raw.withFoldedSource j L U B C i (fun y ↦ «π» c ((L.chart (origin c)).symm y))
    (trigRealize θ (obs u v)+trigRealize θ (obs v u))/2-
      (∑ a, (observedIntegerCarrier (L.chart (W a).source) (L.chart b) (W a).domain (W a).carrier z*
        observedIntegerPrincipal (L.chart (W a).source) (L.chart b) (W a).domain
          (integerReturnPrincipal j (W a).forcing) u v z).re) = ((obs u v).1 0+(obs v u).1 0)/2 := by
  classical
  intro L f S words covered domains b z u v hz θ obs W
  let x := (L.chart b).symm z
  let center := fun c ↦ L.chart (origin c) x
  let J := fun c ↦ fderiv ℝ ((L.chart (origin c) : M → X) ∘ ((L.chart b).symm : X → M)) z
  let t := fun (u v : X) (a : Fin (Fintype.card (MixedGridEntries S))) ↦
    let c := mixedGridCell S a
    let m := mixedGridLabel S a
    «π» c x*(materialIntegerPhase m (L.phase (origin c)) (L.wavelength (origin c)) (center c)*
      foldedIntegerSource (f c (J c u) (J c v) (center c)) m).re
  have each (u v : X) : trigRealize θ (obs u v) = (obs u v).1 0+∑ a, t u v a :=
    mixedGrid_physical_fourier_sum site phase wavelength U B C i origin P O «π» words covered b z u v hz
  let term := fun a ↦ (observedIntegerCarrier (L.chart (W a).source) (L.chart b) (W a).domain (W a).carrier z*
    observedIntegerPrincipal (L.chart (W a).source) (L.chart b) (W a).domain (integerReturnPrincipal j (W a).forcing) u v z).re
  have sym (a) : term a = (t u v a+t v u a)/2 := by
    exact mixedGrid_observed_principal L j U B C i «π» S origin geometry a (fun x active ↦
      ⟨(covered _ x active).1,domains _ _ (mixedGridIndex S a).2.property (covered _ x active).2⟩) b z u v hz
  have ledger : (∑ a, term a) = ((∑ a, t u v a)+(∑ a, t v u a))/2 := by
    calc
      _ = ∑ a, (t u v a+t v u a)/2 := Finset.sum_congr rfl (fun a _ ↦ sym a)
      _ = _ := by rw [← Finset.sum_add_distrib,Finset.sum_div]
  change (trigRealize θ (obs u v)+trigRealize θ (obs v u))/2-(∑ a,term a) = _
  rw [each u v,each v u,ledger]
  ring

end Symbols

section Palette
variable {n : ℕ} {M «ι» Cut : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype Cut]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

theorem integerPrimaryWords_mono_palette {P Q : Finset κ} (subset : P ⊆ Q) (k : ℕ) :
    integerPrimaryWords P k ⊆ integerPrimaryWords Q k := by
  induction k with
  | zero => exact fun _ h ↦ h
  | succ k ih =>
    intro m hm
    obtain ⟨a,ha,b,hb,eq⟩ := (mem_integerPrimaryWords_succ _ _ _).mp hm
    refine (mem_integerPrimaryWords_succ _ _ _).2 ⟨a,ih ha,b,?_,eq⟩
    apply (mem_integerPrimaryLetters _ _).2
    rcases (mem_integerPrimaryLetters _ _).1 hb with h | ⟨t,ht,sig⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,subset ht,sig⟩

theorem mixedGridLabel_ancestry (P : Cut → Finset κ) (k : ℕ) (O : Cut → Set X)
    (f : Cut → X → X → X → Coeffs) (all : Finset κ) (incl : ∀ c, P c ⊆ all) :
    let S := fun c ↦ selectedReturnWordSet (P c) k (O c) (f c)
    ∀ a, mixedGridLabel S a ∈ integerPrimaryWords all k := by
  classical
  intro S a
  apply integerPrimaryWords_mono_palette (incl (mixedGridCell S a)) k
  exact (Finset.mem_filter.mp (orientIntegerRows_subset _ (mixedGridIndex S a).2.property)).1

/-- Prior labels determine a finite search set for every nonzero source
on the native cell. Its global size is not used for the price estimate. -/
theorem mixedForcing_supported_by_prior_words (L : Site) (U B C : Weight) (i : Fin 3) (P : Finset κ)
    (one : ∀ a, U.label a ∈ integerPrimaryWords P 1)
    (two : 1 ≤ i.val → ∀ a, B.label a ∈ integerPrimaryWords P 2)
    (three : 2 ≤ i.val → ∀ a, C.label a ∈ integerPrimaryWords P 3) (b : «ι») (z u v : X) :
    IntegerTableOn P (i.val+2) (L.forcing U B C i b u v z) := by
  have support (W : Weight) (r : ℕ) (labels : ∀ a, W.label a ∈ integerPrimaryWords P r) (t : X) :
      IntegerVelocityWordsAt (W.carriers (L.phase b) (L.wavelength b)) P r (L.chart b) z t := by
    apply integerVelocityWords_of_closed_carriers _ P r _ z t (fun _ ↦ Set.univ)
      (fun _ ↦ Set.subset_univ _) (fun _ ↦ Set.subset_univ _)
    exact fun a _ ↦ labels a
  let ka := U.carriers (L.phase b) (L.wavelength b)
  let kb := B.carriers (L.phase b) (L.wavelength b)
  let kc := C.carriers (L.phase b) (L.wavelength b)
  fin_cases i
  · exact (physicalGram_integerTableOn ka ka P 1 1 _ z u v (support U 1 one u) (support U 1 one v)).neg
  · exact ((physicalGram_integerTableOn ka kb P 1 2 _ z u v (support U 1 one u) (support B 2 (two (by decide)) v)).add
      (physicalGram_integerTableOn kb ka P 2 1 _ z u v (support B 2 (two (by decide)) u) (support U 1 one v))).neg
  · exact (quartic_physical_integer_word_tables ka kb kc P _ z u v (support U 1 one)
      (support B 2 (two (by decide))) (support C 3 (three (by decide)))).2.2

end Palette

section Stage
variable {n q : ℕ} {Base «ι» M V F : Type*} [DecidableEq Base] [Fintype Base] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Fintype J] [DecidableEq J]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,E n)
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» V F n q

variable (j : V ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
variable (base : Base → OpenPartialHomeomorph M (E n)) (window : Base → Set M) (o : Base → E n)
  (s : {a : ℝ // 0 < a}) (I : Finset (Base × (Fin n → ℤ)))
  («π» : SmoothPartitionOfUnity I 𝓘(ℝ,E n) M univ)
  (subordinate : «π».IsSubordinate (fun c ↦ nativeGridWindow (base c.val.1) (window c.val.1) (o c.val.1) s c.val.2))
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wavelength : κ → ℝ) (R : MixedInverseRates) (c : MixedStageRates)
  (m d : ℕ) (U B C : MixedPhysicalWeight κ n M) (i : Fin 3)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wavelength) U)
  (origin : I → «ι») (P : I → Finset κ) (O : I → Set (E n)) (geometry : I → (κ →₀ ℤ) → MixedIntegerWord κ «ι» V F n q)
set_option quotPrecheck false
local notation "Lₘ" => site.withMaterialPhases phase wavelength
local notation "labels" => (fun cut : I ↦ selectedReturnWordSet (P cut) (i.val+2) (O cut) ((Lₘ).forcing U B C i (origin cut)))
local notation "Nₘ" => Fintype.card (MixedGridEntries labels)
local notation "cell" => mixedGridCell labels
local notation "word" => mixedGridWord Lₘ labels origin geometry
local notation "mask" => (fun (a : Fin Nₘ) (y : X) ↦ «π» (cell a) (((Lₘ).chart (word a).source).symm y))
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m d

/-- Feed the elected finite grid directly to the stage constructor.
Only raw per-cell geometry, slow signed source charges and the mean
sampler remain. The number of cells, label uniqueness and the final
cutoff count are derived uniformly from the indicated partition. -/
def mixedStageInput_of_native_grid
    (raw : ∀ a, R.words j β basis (word a).blank ((Lₘ).chart (word a).source) (Lₘ).G (Lₘ).slope (Lₘ).amplitude (m+3+d))
    (slow : ∀ a, MixedWordNativeSource j (word a) Lₘ U B C i (m+3+d) (mask a))
    (inWindow : ∀ a, ((Lₘ).chart (word a).source).symm '' (word a).outerBody ⊆ (Lₘ).window (word a).source)
    (band : ∀ a, let w := (Lₘ).amplitude^(word a).exponent
      (Lₘ).δ ≤ w ∧ w ≤ 1 ∧ 0 < (word a).determinant ∧ (Lₘ).δ^(1/2:ℝ) ≤ c.determinant*(word a).determinant ∧
        w/(Real.sqrt w*(word a).determinant) ≤ c.determinant*(Lₘ).amplitude^c.gap)
    (depth : 3 ≤ c.gap*((d+1:ℕ):ℝ)) (gain : fees.1*((c.determinant:ℝ)*(Lₘ).amplitude^c.gap) ≤ 1)
    (reserve : c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss ≤ 1/40)
    (seed : ∀ a, (word a).seed ≤ (c.seed:ℝ)*(Lₘ).amplitude^(-c.seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2))
    (cutRate : (Fintype.card Base:ℝ)*2^n ≤ c.cut) (loss : 0 ≤ c.cutLoss) :=
  let W := fun a ↦ (word a).withFoldedSource j Lₘ U B C i (mask a)
  have target (a : Fin Nₘ) : (W a).body ⊆ ((Lₘ).chart (W a).source).target := by
    have contains : (W a).body ⊆ (word a).outerBody := by
      apply mixedWordBody_subset _ (raw a).compact.isClosed
      intro y hy outside
      have dead := (slow a).bounds.2.1 y hy outside
      simp [W,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,dead]
    exact contains.trans ((raw a).sampledBody.trans ((raw a).sample.trans (raw a).inChart))
  have count := mixedGrid_cutCount_of_partition base window o s I «π» subordinate Lₘ j U B C i word cell mask
    (fun _ _ _ h ↦ h) target
  have bound (b : «ι») (z : X) (_ : z ∈ (Lₘ).obs b) :
      (((activeIntegerPacketModes (Lₘ).chart (fun a ↦ (W a).source) (fun a ↦ (W a).body) b z).image cell).card:ℝ) ≤
        (c.cut:ℝ)*(Lₘ).amplitude^(-c.cutLoss) := by
    have large : (1:ℝ) ≤ (Lₘ).amplitude^(-c.cutLoss) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge (Lₘ).positive (Lₘ).small
        (show -c.cutLoss ≤ 0 by linarith)
    exact ((count b z).trans cutRate).trans (le_mul_of_one_le_right c.cut.2 large)
  mixedStageInput_of_material_cells j β basis site phase wavelength R c m d U B C i cover Nₘ word cell mask
    (mixedGridWord_unique Lₘ labels origin geometry) raw slow inWindow band depth gain reserve seed bound

end Stage

#print axioms trigRealize_selectedReturnWordSet
#print axioms mixedGridIndex_covers
#print axioms mixedGrid_cutCount_of_partition
#print axioms mixedGrid_physical_principal_sum
#print axioms mixedForcing_supported_by_prior_words
#print axioms mixedStageInput_of_native_grid

end CriticalEmbedding.Convergence
end
