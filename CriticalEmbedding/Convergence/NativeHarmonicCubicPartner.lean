import CriticalEmbedding.Convergence.NativeHarmonicOrderedRows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# Which third-order slots pay for a fourth-order pure harmonic?

The primary operand has either the mean label or a single signed letter.
When it misses the selected letter, both mixed orders force the cubic
partner to differ from the signed output by at most that one letter.
The cubic mass budget excludes even that extra letter at the third
harmonic and excludes the entire partner table at the fourth.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ : Type*} [DecidableEq κ]

/-- Both signs share the same paid set. In particular the second harmonic
retains every mixed slot of the form ±2eₗ ± eⱼ with j ≠ l. -/
def NativeHarmonicCubicPartner (l : κ) (m z : κ →₀ ℤ) : Prop :=
  ∃ w, (w = m ∨ w = -m) ∧
    ((z = w ∧ |(m l : ℝ)| ≤ 3) ∨
      (|(m l : ℝ)| ≤ 2 ∧ ∃ j, j ≠ l ∧ ∃ s : ℤ, |(s : ℝ)| = 1 ∧ z = w + Finsupp.single j s))

private def nativeCubicOffset (l : κ) (u : κ →₀ ℤ) : Prop :=
  u = 0 ∨ ∃ j, j ≠ l ∧ ∃ s : ℤ, |(s : ℝ)| = 1 ∧ u = Finsupp.single j s

private theorem native_cubic_offset_neg {l : κ} {u : κ →₀ ℤ} (small : nativeCubicOffset l u) :
    nativeCubicOffset l (-u) := by
  rcases small with rfl | ⟨j,hj,s,unit,rfl⟩
  · exact Or.inl neg_zero
  refine Or.inr ⟨j,hj,-s,by rw [Int.cast_neg,abs_neg,unit],?_⟩
  ext t
  by_cases h : j = t <;> simp [Finsupp.single_apply,h]

private theorem native_cubic_offset_hit
    {l : κ} {u z m t : κ →₀ ℤ} (small : nativeCubicOffset l u) (sign : t=m ∨ t= -m)
    (hit : u-z=t ∨ u+z=t ∨ z-u=t ∨ z+u=t) :
    ∃ w, (w=m ∨ w= -m) ∧ nativeCubicOffset l (z-w) := by
  have other : -t=m ∨ -t= -m := by
    rcases sign with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  rcases hit with h | h | h | h
  · refine ⟨-t,other,?_⟩
    rw [show z - -t = u by rw [← h]; abel]
    exact small
  · refine ⟨t,sign,?_⟩
    rw [show z-t = -u by rw [← h]; abel]
    exact native_cubic_offset_neg small
  · refine ⟨t,sign,?_⟩
    rw [show z-t = u by rw [← h]; abel]
    exact small
  · refine ⟨t,sign,?_⟩
    rw [show z-t = -u by rw [← h]; abel]
    exact native_cubic_offset_neg small

private theorem native_cubic_partner_mass
    {l : κ} {m z w : κ →₀ ℤ} (live : m l ≠ 0) (single : m.support.card ≤ 1)
    (mass : (∑ a ∈ z.support, |(z a : ℝ)|) ≤ 3)
    (sign : w=m ∨ w= -m) (small : nativeCubicOffset l (z-w)) :
    NativeHarmonicCubicPartner l m z := by
  have absw : |(w l : ℝ)| = |(m l : ℝ)| := by
    rcases sign with rfl | rfl
    · rfl
    · rw [Finsupp.neg_apply,Int.cast_neg,abs_neg]
  have nonzero : w l ≠ 0 := by
    rcases sign with rfl | rfl
    · exact live
    · exact neg_ne_zero.mpr live
  refine ⟨w,sign,?_⟩
  rcases small with h | ⟨j,diff,s,unit,h⟩
  · have equal := sub_eq_zero.mp h
    subst z
    exact Or.inl ⟨rfl,absw.ge.trans ((Finset.single_le_sum (f := fun a ↦ |(w a : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finsupp.mem_support_iff.mpr nonzero)).trans mass)⟩
  have off : m j = 0 := by
    by_contra hj
    exact diff (Finset.card_le_one.mp single j (Finsupp.mem_support_iff.mpr hj) l
      (Finsupp.mem_support_iff.mpr live))
  have zero : w j = 0 := by
    rcases sign with rfl | rfl
    · exact off
    · rw [Finsupp.neg_apply,off,neg_zero]
  have eq : z = w + Finsupp.single j s := by
    rw [← h]
    abel
  have atL : z l = w l := by rw [eq,Finsupp.add_apply,Finsupp.single_eq_of_ne diff.symm,add_zero]
  have atJ : z j = s := by rw [eq,Finsupp.add_apply,Finsupp.single_eq_same,zero,zero_add]
  have memL : l ∈ z.support := Finsupp.mem_support_iff.mpr (by rw [atL]; exact nonzero)
  have memJ : j ∈ z.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [atJ]
    intro bad
    simp [bad] at unit
  have extra := Finset.single_le_sum (f := fun a ↦ |(z a : ℝ)|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_erase.mpr ⟨diff,memJ⟩ : j ∈ z.support.erase l)
  rw [atJ,unit] at extra
  rw [← Finset.add_sum_erase _ _ memL,atL,absw] at mass
  exact Or.inr ⟨by linarith, j,diff,s,unit,eq⟩

variable {n : ℕ} {idx M : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U W : MixedPhysicalWeight κ n M}
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}

private theorem native_cubic_primary
    (cover : MixedPrimaryCover L U) (b : idx) (l : κ) (i : Option (Fin U.weight.count)) :
    let u := (U.carriers (L.phase b) (L.wavelength b)).slotLabel i
    u l = 0 → nativeCubicOffset l u := by
  cases i with
  | none => exact fun _ ↦ Or.inl rfl
  | some i =>
    change U.label i l = 0 → nativeCubicOffset l (U.label i)
    intro missing
    have different : cover.primary i ≠ l := by
      intro same
      rcases cover.label i with h|h <;> rw [h,same,Finsupp.single_eq_same] at missing <;>
        norm_num at missing
    rcases cover.label i with h|h
    · exact Or.inr ⟨_,different,1,by norm_num,h⟩
    · exact Or.inr ⟨_,different,-1,by norm_num,h⟩

private theorem native_cubic_mass
    (L : MixedPhysicalSite κ idx n M) (three : W.hasLetterOrder 3) (b : idx)
    (i : Option (Fin W.weight.count)) :
    let z := (W.carriers (L.phase b) (L.wavelength b)).slotLabel i
    (∑ a ∈ z.support, |(z a : ℝ)|) ≤ 3 := by
  cases i with
  | none =>
    change (∑ a ∈ (0 : κ →₀ ℤ).support, |((0 : κ →₀ ℤ) a : ℝ)|) ≤ 3
    simp
  | some i =>
    change (∑ a ∈ (W.label i).support, |(W.label i a : ℝ)|) ≤ 3
    obtain ⟨_,mem⟩ := three i
    simpa using (integerPrimaryWords_support_mass mem).2

/-- The cubic charge is needed only in the indicated slots of the actual
weight. The slot labels and clocks themselves are left unchanged. -/
def nativeHarmonicCubicTable {I : Type*} (labels : I → κ →₀ ℤ)
    (l : κ) (m : κ →₀ ℤ) (fees : I → ℝ) (R : ℝ) (i : I) : ℝ :=
  if NativeHarmonicCubicPartner l m (labels i) then min (fees i) (fees i/R) else fees i

/-- Away from the occupied part of either quadrature the ordinary clock jet
already implies the higher moment, because the corresponding germ vanishes. -/
theorem native_harmonic_cubic_clocks
    {count N : ℕ} {ell : Pos} {O Z : Set X} {R : ℝ}
    (F : PurchasedClocks n count) (a : Option (Fin count) → ℝ)
    (labels : Option (Fin count) → κ →₀ ℤ) (l : κ) (m : κ →₀ ℤ) (live : m l ≠ 0) (pos : 0 < R)
    (ordinary : PurchasedClockJets N ell O Z F a)
    (occupied : ∀ i, NativeHarmonicCubicPartner l m (labels i) →
      let re := fun z ↦ (F z i).1
      let im := fun z ↦ (F z i).2
      ∀ z ∈ Z, z ∈ tsupport re ∪ tsupport im →
        ForcingJet N ell O {z} re (a i/R) ∧ ForcingJet N ell O {z} im (a i/R)) :
    (∀ i, 0 ≤ a i) ∧ PurchasedClockJets N ell O Z F (nativeHarmonicCubicTable labels l m a R) := by
  refine ⟨fun i ↦ (ordinary i).1.budget.2.1,?_⟩
  intro i
  unfold nativeHarmonicCubicTable
  split
  · rename_i hit
    rw [show min (a i) (a i/R) = nativeHarmonicLetterPrice m l (a i) R by
      rw [nativeHarmonicLetterPrice,if_neg live]]
    exact ⟨ForcingJet.native_harmonic_letter (N:=N) (ordinary i).1 m l pos
      (fun _ z hz used ↦ (occupied i hit z hz (Or.inl used)).1),
      ForcingJet.native_harmonic_letter (N:=N) (ordinary i).2 m l pos
      (fun _ z hz used ↦ (occupied i hit z hz (Or.inr used)).2)⟩
  · exact ordinary i

private theorem native_cubic_mixed_price
    {A C : QuarticWeight n M} {pa : WeightCarrierTable A} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (N : ℕ) (l : κ) (m t : κ →₀ ℤ) {R : ℝ} (pos : 0 < R)
    (live : m l ≠ 0) (single : m.support.card ≤ 1) (sign : t=m ∨ t= -m)
    (first : ∀ i, ka.slotLabel i l = 0 → nativeCubicOffset l (ka.slotLabel i))
    (third : ∀ j, (∑ x ∈ (kc.slotLabel j).support, |(kc.slotLabel j x : ℝ)|) ≤ 3)
    {a : Option (Fin A.count) → ℝ} {c : Option (Fin C.count) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ j, 0 ≤ c j) :
    let u := nativeHarmonicOperandTable true ka.slotLabel l (m l) a R
    let v := nativeHarmonicCubicTable kc.slotLabel l m c R
    integerGramSourcePrice ka kc N u v t ≤ integerGramSourcePrice ka kc N a c t/R ∧
    integerGramSourcePrice kc ka N v u t ≤ integerGramSourcePrice kc ka N c a t/R := by
  intro u v
  have left (i) : 0 ≤ u i ∧ u i ≤ a i := by
    unfold u nativeHarmonicOperandTable nativeHarmonicOperandPrice nativeHarmonicLetterPrice
    split_ifs
    all_goals first | exact ⟨ha i,le_rfl⟩
                    | exact ⟨le_min (ha i) (div_nonneg (ha i) pos.le),min_le_left _ _⟩
  have right (j) : 0 ≤ v j ∧ v j ≤ c j := by
    unfold v nativeHarmonicCubicTable
    split
    · exact ⟨le_min (hc j) (div_nonneg (hc j) pos.le),min_le_left _ _⟩
    · exact ⟨hc j,le_rfl⟩
  have pay (i j)
      (hit : ka.slotLabel i-kc.slotLabel j=t ∨ ka.slotLabel i+kc.slotLabel j=t ∨
         kc.slotLabel j-ka.slotLabel i=t ∨ kc.slotLabel j+ka.slotLabel i=t) :
      u i ≤ a i/R ∨ v j ≤ c j/R := by
    by_cases missing : ka.slotLabel i l = 0
    · obtain ⟨w,sw,short⟩ := native_cubic_offset_hit (first i missing) sign hit
      have eligible := native_cubic_partner_mass live single (third j) sw short
      right
      rw [show v j = min (c j) (c j/R) by unfold v nativeHarmonicCubicTable; rw [if_pos eligible]]
      exact min_le_right _ _
    · left
      unfold u nativeHarmonicOperandTable nativeHarmonicOperandPrice
      rw [if_pos (Or.inl rfl),nativeHarmonicLetterPrice,if_neg missing]
      exact min_le_right _ _
  constructor
  · refine native_integer_gram_selected ka kc N left right ?_
    rintro i j (h|h)
    · exact pay i j (Or.inl h)
    · exact pay i j (Or.inr (Or.inl h))
  · exact native_integer_gram_selected kc ka N right left
      (fun j i hit ↦ (pay i j (Or.inr (Or.inr hit))).symm)

section Physical

variable (V : MixedPhysicalWeight κ n M)

/-- Price the three ordered products on the same observation chart.
Only the two cross products see cubic slots. The quadratic self product
uses its original signed letter test. -/
theorem native_harmonic_cubic_price
    (cover : MixedPrimaryCover L U) (three : W.hasLetterOrder 3) (b : idx)
    (N : ℕ) (l : κ) (m t : κ →₀ ℤ) {R : ℝ} (pos : 0 < R)
    (live : m l ≠ 0) (single : m.support.card ≤ 1) (sign : t=m ∨ t= -m)
    {a a' : Option (Fin U.weight.count) → ℝ} {g g' : Option (Fin V.weight.count) → ℝ}
    {c c' : Option (Fin W.weight.count) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, 0 ≤ a' i) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, 0 ≤ g' i)
    (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, 0 ≤ c' i) :
    let ka := U.carriers (L.phase b) (L.wavelength b)
    let kb := V.carriers (L.phase b) (L.wavelength b)
    let kc := W.carriers (L.phase b) (L.wavelength b)
    purchasedOrderedPrice ka kb kc N
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a R)
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a' R)
      (nativeHarmonicOperandTable true kb.slotLabel l (m l) g R)
      (nativeHarmonicOperandTable false kb.slotLabel l (m l) g' R)
      (nativeHarmonicCubicTable kc.slotLabel l m c R)
      (nativeHarmonicCubicTable kc.slotLabel l m c' R) t 2 ≤
        purchasedOrderedPrice ka kb kc N a a' g g' c c' t 2/R := by
  intro ka kb kc
  have first := native_cubic_primary cover b l
  have third := native_cubic_mass L three b
  have ac := (native_cubic_mixed_price ka kc N l m t pos live single sign first third ha hc').1
  have ca := (native_cubic_mixed_price ka kc N l m t pos live single sign first third ha' hc).2
  have active : t l ≠ 0 := by
    rcases sign with rfl | rfl
    · exact live
    · exact neg_ne_zero.mpr live
  have signed : t l = m l ∨ t l = -(m l) := by
    rcases sign with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have bb := native_integer_gram_operands kb kb N l (m l) true false (Or.inl rfl)
    active signed pos hg hg'
  have mixed := (add_le_add ac ca).trans_eq (add_div _ _ _).symm
  exact (add_le_add mixed bb).trans_eq (add_div _ _ _).symm

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem native_harmonic_cubic_folded_price
    (cover : MixedPrimaryCover L U) (three : W.hasLetterOrder 3) (b : idx)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (l : κ) (m : κ →₀ ℤ)
    {R T P : ℝ} (pos : 0 < R) (live : m l ≠ 0) (single : m.support.card ≤ 1)
    (ht : 0 ≤ T) (hp : 0 ≤ P)
    {a a' : Option (Fin U.weight.count) → ℝ} {g g' : Option (Fin V.weight.count) → ℝ}
    {c c' : Option (Fin W.weight.count) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, 0 ≤ a' i) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, 0 ≤ g' i)
    (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, 0 ≤ c' i) :
    let ka := U.carriers (L.phase b) (L.wavelength b)
    let kb := V.carriers (L.phase b) (L.wavelength b)
    let kc := W.carriers (L.phase b) (L.wavelength b)
    purchasedFoldedPrice ka kb kc j N
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a R)
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a' R)
      (nativeHarmonicOperandTable true kb.slotLabel l (m l) g R)
      (nativeHarmonicOperandTable false kb.slotLabel l (m l) g' R)
      (nativeHarmonicCubicTable kc.slotLabel l m c R)
      (nativeHarmonicCubicTable kc.slotLabel l m c' R) m 2 T P ≤
        purchasedFoldedPrice ka kb kc j N a a' g g' c c' m 2 T P/R := by
  intro ka kb kc
  have plus := native_harmonic_cubic_price V cover three b N l m m pos live single
    (Or.inl rfl) ha ha' hg hg' hc hc'
  have minus := native_harmonic_cubic_price V cover three b N l m (-m) pos live single
    (Or.inr rfl) ha ha' hg hg' hc hc'
  exact native_harmonic_fold_of_ordered ka kb kc j N ht hp plus minus

#print axioms native_harmonic_cubic_clocks
#print axioms native_harmonic_cubic_price
#print axioms native_harmonic_cubic_folded_price

/-- Use the original chart, clocks and mask to read both rows. The total
fee is the original folded price divided by the same radial weight. -/
theorem native_harmonic_cubic_rows
    {Cut : Type*} [Fintype Cut] (cover : MixedPrimaryCover L U)
    (third : RegisteredGridSpectrum L U V U 1 Cut) (w : Fin third.count → ℝ)
    (Q : QuarticMeanField n M) (q : Fin third.count → QuarticModeField n M) (b : idx)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (e : OpenPartialHomeomorph M X)
    (m : κ →₀ ℤ) (l : κ) (live : m l ≠ 0) (single : m.support.card ≤ 1) (mask : X → ℝ)
    (F F' : PurchasedClocks n U.weight.count) (G G' : PurchasedClocks n V.weight.count)
    (H H' : PurchasedClocks n third.count)
    {N : ℕ} {ell : Pos} (one : (ell:ℝ) ≤ 1) {O Ω Z : Set X}
    (openO : IsOpen O) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (a a' : Option (Fin U.weight.count) → ℝ) (g g' : Option (Fin V.weight.count) → ℝ)
    (c c' : Option (Fin third.count) → ℝ) {T P R : ℝ} (pos : 0 < R) (ht : 0 ≤ T)
    (cutoff : ForcingJet N ell Ω Z mask P) :
    let W : MixedPhysicalWeight κ n M := ⟨QuarticWeight.fromComponents w Q q,mixedGridLabel third.labels⟩
    let ka := U.carriers (L.phase b) (L.wavelength b)
    let kb := V.carriers (L.phase b) (L.wavelength b)
    let kc := W.carriers (L.phase b) (L.wavelength b)
    let φ := (L.chart b : M → X) ∘ (e.symm : X → M)
    let fee := purchasedFoldedPrice ka kb kc j N a a' g g' c c' m 2 T P
    let rows := purchasedOrderedRows ka kb kc j e (L.chart b) m 2 mask F F' G G' H H'
    ContDiffOn ℝ ∞ φ Ω → MapsTo φ Ω O →
    (∀ z ∈ Z, ∀ d, 1 ≤ d → d ≤ N+1 → ‖iteratedFDeriv ℝ d φ z‖ ≤ T^d) →
    ((∀ t, 0 ≤ a t) ∧ PurchasedClockJets N ell O (φ '' Z) F
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a R)) →
    ((∀ t, 0 ≤ a' t) ∧ PurchasedClockJets N ell O (φ '' Z) F'
      (nativeHarmonicOperandTable true ka.slotLabel l (m l) a' R)) →
    ((∀ t, 0 ≤ g t) ∧ PurchasedClockJets N ell O (φ '' Z) G
      (nativeHarmonicOperandTable true kb.slotLabel l (m l) g R)) →
    ((∀ t, 0 ≤ g' t) ∧ PurchasedClockJets N ell O (φ '' Z) G'
      (nativeHarmonicOperandTable false kb.slotLabel l (m l) g' R)) →
    ((∀ t, 0 ≤ c t) ∧ PurchasedClockJets N ell O (φ '' Z) H
      (nativeHarmonicCubicTable kc.slotLabel l m c R)) →
    ((∀ t, 0 ≤ c' t) ∧ PurchasedClockJets N ell O (φ '' Z) H'
      (nativeHarmonicCubicTable kc.slotLabel l m c' R)) →
    0 ≤ fee ∧ (∀ y ∉ tsupport mask, rows.1 y = 0 ∧ rows.2 y = 0) ∧
      IntegerReturnInput Ω Z (tsupport mask) (ell:ℝ) N (fee/R) rows := by
  intro W ka kb kc φ fee rows reg maps transition fa fa' gb gb' hc hc'
  have three : W.hasLetterOrder 3 := third.hasLetterOrder w Q q
  have charged := purchased_ordered_rows_jet ka kb kc j e (L.chart b) m 2 mask F F' G G' H H'
    one openO openΩ inside
    (nativeHarmonicOperandTable true ka.slotLabel l (m l) a R)
    (nativeHarmonicOperandTable true ka.slotLabel l (m l) a' R)
    (nativeHarmonicOperandTable true kb.slotLabel l (m l) g R)
    (nativeHarmonicOperandTable false kb.slotLabel l (m l) g' R)
    (nativeHarmonicCubicTable kc.slotLabel l m c R)
    (nativeHarmonicCubicTable kc.slotLabel l m c' R)
    T P ht cutoff reg maps transition fa.2 fa'.2
    (fun _ ↦ gb.2) (fun _ ↦ gb'.2) (fun _ ↦ hc.2) (fun _ ↦ hc'.2)
  have bound := native_harmonic_cubic_folded_price V cover three b j N l m pos live single ht
    cutoff.budget.2.1 fa.1 fa'.1 gb.1 gb'.1 hc.1 hc'.1
  have paid : 0 ≤ fee/R := charged.1.budget.2.1.trans bound
  have nonneg : 0 ≤ fee := by simpa only [zero_mul] using (le_div_iff₀ pos).mp paid
  have off (y : X) (hy : y ∉ tsupport mask) : rows.1 y = 0 ∧ rows.2 y = 0 := by
    have zero : mask y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp only [rows,purchasedOrderedRows,zero,zero_smul,and_self]
  exact ⟨nonneg,off,charged.1.smooth,charged.2.smooth,fun y _ hy ↦ off y hy,
    fun d hd z hz ↦ ⟨(charged.1.budget.2.2 d hd z hz).trans bound,
      (charged.2.budget.2.2 d hd z hz).trans bound⟩⟩

#print axioms native_harmonic_cubic_rows

end Physical
end CriticalEmbedding.Convergence
end
