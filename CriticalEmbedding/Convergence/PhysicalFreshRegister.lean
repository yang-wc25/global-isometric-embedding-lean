import CriticalEmbedding.Convergence.PhysicalMixedGridWords
import CriticalEmbedding.Convergence.PhysicalPrimaryGridCounts

/-! Pointwise single-register analysis of the actual fourth physical Gram.
No global bound on the old words, and no support hypothesis on a
hypothetical right inverse, are used. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff Topology Classical

namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "FRow" => (Key →₀ ℤ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

/-- The support of the actual two quadratures, before taking velocities. -/
def body (A : Weight) (i : Fin A.weight.count) : Set M :=
  tsupport (A.weight.realField i) ∪ tsupport (A.weight.imagField i)

/-- A joined list may have arbitrary old letters and any number of
copies of each new slot, but each live copy must come from a live slot
at the very same material point. -/
def Joined (A W : Weight) : Prop :=
  ∀ (i : Fin A.weight.count) (x : M), x ∈ body A i →
    (∀ j : ℕ, A.label i (.inr j) = 0) ∨
      ∃ k : Fin W.weight.count, A.label i = W.label k ∧ x ∈ body W k

/-- The sum calculation occurs privately in PhysicalIntegerActiveCounts.
Here it is needed with a coordinate exclusion instead of a word budget. -/
private theorem sum_miss {J G V : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Finset J) (label : J → G)
    (L R : J → V × V) (x : G) (miss : ∀ i ∈ S, ∀ j ∈ S, L i ≠ 0 → R j ≠ 0 →
      x ≠ label i-label j ∧ x ≠ label i+label j) :
    let table := trigGramCoefficients S label (fun i ↦ (L i).1) (fun i ↦ (L i).2) (fun i ↦ (R i).1) (fun i ↦ (R i).2)
    table.1 x = 0 ∧ table.2 x = 0 := by
  classical
  intro table
  let eval : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 x,p.2 x), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have zero : eval table = 0 := by
    simp only [table,trigGramCoefficients,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have read (p : (G →₀ ℝ) × (G →₀ ℝ)) : eval p = (p.1 x,p.2 x) := rfl
    rw [read]
    by_cases hl : L i = 0
    · simp [hl]
    by_cases hr : R j = 0
    · simp [hr]
    obtain ⟨hd,hs⟩ := miss i hi j hj hl hr
    simp [Finsupp.single_apply,Ne.symm hd,Ne.symm hs]
  exact ⟨congrArg Prod.fst zero,congrArg Prod.snd zero⟩


private theorem gram_miss {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa FRow) (kb : LiftedWeightCarriers pb FRow)
    (e : OpenPartialHomeomorph M X) (z u v : X) (m : FRow)
    (miss : ∀ i j, realVelocityCoefficients pa e z u i ≠ 0 →
      realVelocityCoefficients pb e z v j ≠ 0 →
      m ≠ ka.slotLabel i - kb.slotLabel j ∧ m ≠ ka.slotLabel i + kb.slotLabel j) :
    let g := physicalGramCoefficients ka kb e z u v
    g.1 m = 0 ∧ g.2 m = 0 := by
  intro g
  apply sum_miss Finset.univ (jointVelocityLabels ka kb)
    (jointLeftVelocity (B := B) pa e z u) (jointRightVelocity (A := A) pb e z v) m
  intro i _ j _ li rj
  cases i with
  | inr i => exact (li rfl).elim
  | inl i =>
    cases j with
    | inl j => exact (rj rfl).elim
    | inr j => exact miss i j li rj

private theorem zero_off_body {W : QuarticWeight n M} (table : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (z u : X) (j : Fin W.count)
    (realOff : e.symm z ∉ tsupport (W.realField j)) (imagOff : e.symm z ∉ tsupport (W.imagField j)) :
    realVelocityCoefficients table e z u (some j) = 0 := by
  have killed (f : M → Y) (h : e.symm z ∉ tsupport f) : weightChartVelocity e f z u = 0 := by
    have germ : f =ᶠ[nhds (e.symm z)] (fun _ ↦ (0:Y)) := notMem_tsupport_iff_eventuallyEq.mp h
    have eq := germ.mfderiv_eq (I := IM) (I' := IY)
    change (mfderiv IM IY f (e.symm z)) (inverseChartTangent e z u) = 0
    rw [eq]
    simp
  have re := killed _ realOff
  have im := killed _ imagOff
  apply Prod.ext <;> ext c <;>
    simp [realVelocityCoefficients,weightFourierVelocity,weightRealSlot,weightImagSlot,demodulatedVelocity,re,im]


private theorem slot {A : Weight} (site : Site)
    (o : L) (z u : X) (P : FRow → Prop)
    (mean : P 0) (active : ∀ i, (site.chart o).symm z ∈ body A i → P (A.label i)) :
    let k := A.carriers (site.phase o) (site.wavelength o)
    let t := WeightCarrierTable.integer A.weight A.label (site.phase o) (site.wavelength o)
    ∀ i, realVelocityCoefficients t (site.chart o) z u i ≠ 0 → P (k.slotLabel i) := by
  intro k t i nz
  cases i with
  | none => exact mean
  | some i =>
    apply active i
    by_contra h
    exact nz (zero_off_body t (site.chart o) z u i
      (fun r ↦ h (Or.inl r)) (fun r ↦ h (Or.inr r)))

private def BoundedAt (A : Weight) (j : ℕ) (x : M) (p : ℤ) : Prop :=
  ∀ i, x ∈ body A i → |A.label i (.inr j)| ≤ p

private theorem coord (site : Site) (A E₀ : Weight) (j : ℕ)
    (o : L) (z u v : X) {a d : ℤ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (left : BoundedAt A j ((site.chart o).symm z) a)
    (right : BoundedAt E₀ j ((site.chart o).symm z) d)
    (m : FRow) (miss : a + d < |m (.inr j)|) :
    let k := fun T : Weight ↦ T.carriers (site.phase o) (site.wavelength o)
    let g := physicalGramCoefficients (k A) (k E₀) (site.chart o) z u v
    g.1 m = 0 ∧ g.2 m = 0 := by
  intro k g
  have low := slot (A:=A) site o z u (fun r ↦ |r (.inr j)| ≤ a)
    (by simpa using ha) left
  have high := slot (A:=E₀) site o z v (fun r ↦ |r (.inr j)| ≤ d)
    (by simpa using hd) right
  refine gram_miss (k A) (k E₀) (site.chart o) z u v m ?_
  intro i t hi ht
  have cap := add_le_add (low i hi) (high t ht)
  constructor
  · intro he
    rw [he,Finsupp.sub_apply,sub_eq_add_neg] at miss
    exact miss.not_ge ((abs_add_le _ _).trans (by rw [abs_neg]; exact cap))
  · intro he
    rw [he,Finsupp.add_apply] at miss
    exact miss.not_ge ((abs_add_le _ _).trans cap)

private theorem shrink (W : Weight) (j : ℕ) (x : M) {p : ℤ}
    (bound : BoundedAt W j x p) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, BoundedAt W j y p := by
  let ok := fun i ↦ {y : M | y ∈ body W i → |W.label i (.inr j)| ≤ p}
  have opened (i) : IsOpen (ok i) := by
    by_cases h : |W.label i (.inr j)| ≤ p
    · have eq : ok i = univ := Set.eq_univ_of_forall (fun _ _ ↦ h)
      rw [eq]; exact isOpen_univ
    · have eq : ok i = (body W i)ᶜ := by
        ext y
        exact ⟨fun a b ↦ h (a b), fun a b ↦ (a b).elim⟩
      rw [eq]
      exact ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl
  exact ⟨⋂ i, ok i, isOpen_iInter_of_finite opened,
    Set.mem_iInter.mpr bound, fun _ hy i ↦ Set.mem_iInter.mp hy i⟩

/-- The mixed cubic uses an actual source in *every* neighbourhood.
Shrink before invoking it: a boundary zero of that source is harmless. -/
private theorem cubic [Fintype L] (site : Site) (U W C : Weight)
    (uses : site.uses C (site.forcing U W U 1))
    (x : M) (j : ℕ) {p : ℤ} (hp : 0 ≤ p)
    (old : ∀ i, U.label i (.inr j) = 0)
    (bound : BoundedAt W j x p) : BoundedAt C j x p := by
  obtain ⟨N,isop,here,nearby⟩ := shrink W j x bound
  obtain ⟨o,pos⟩ := site.atlas.part.exists_pos_of_mem (mem_univ x)
  let e := site.chart o
  have hit : x ∈ e.source := site.atlas.subordinate o (subset_tsupport (site.atlas.part o) pos.ne')
  let O := e.target ∩ (e.symm : X → M) ⁻¹' N
  have op : IsOpen O := e.isOpen_inter_preimage_symm isop
  have inside : e x ∈ O := ⟨e.map_source hit,by
    change e.symm (e x) ∈ N
    rw [e.left_inv hit]
    exact here⟩
  intro i live
  have active : e.symm (e x) ∈ body C i := by rw [e.left_inv hit]; exact live
  rcases uses o O op inter_subset_left (e x) inside i active with zero | ⟨z,hz,u,v,amp⟩
  · change C.label i = 0 at zero
    rw [zero]; simpa using hp
  by_contra! large
  let k := fun T : Weight ↦ T.carriers (site.phase o) (site.wavelength o)
  let g := fun A B ↦ physicalGramCoefficients (k A) (k B) e z u v
  have first : BoundedAt U j (e.symm z) 0 := by intro t _; simp [old]
  have last := nearby (e.symm z) hz.2
  have off (m : FRow) (outside : p < |m (.inr j)|) :
      (g U W).1 m = 0 ∧ (g U W).2 m = 0 ∧ (g W U).1 m = 0 ∧ (g W U).2 m = 0 := by
    have a := coord site U W j o z u v le_rfl hp first last m
      (by simpa only [zero_add] using outside)
    exact ⟨a.1,a.2,coord site W U j o z u v hp le_rfl last first m
      (by simpa only [add_zero] using outside)⟩
  obtain ⟨a,b,c,d⟩ := off (C.label i) large
  obtain ⟨a',b',c',d'⟩ := off (-(C.label i)) (by simpa using large)
  let table := -(g U W + g W U)
  change table.1 (C.label i) + table.1 (-(C.label i)) ≠ 0 ∨
    table.2 (C.label i) - table.2 (-(C.label i)) ≠ 0 at amp
  simp [table,a,b,c,d,a',b',c',d'] at amp

private theorem joined_bound (A W : Weight) (joined : Joined A W)
    (x : M) (j : ℕ) {p : ℤ} (hp : 0 ≤ p) (bound : BoundedAt W j x p) :
    BoundedAt A j x p := by
  intro i hi
  rcases joined i x hi with old | ⟨k,eq,hit⟩
  · rw [old,abs_zero]; exact hp
  · rw [eq]; exact bound k hit

private theorem missing (site : Site) (U T R : Weight) (o : L)
    (z u v : X) (j : ℕ) (m : FRow)
    (a : BoundedAt U j ((site.chart o).symm z) 0)
    (b : BoundedAt T j ((site.chart o).symm z) 0)
    (c : BoundedAt R j ((site.chart o).symm z) 0)
    (used : foldedIntegerSource (site.forcing U T R 2 o u v z) m ≠ 0) :
    m (.inr j) = 0 := by
  by_contra bad
  let k := fun A : Weight ↦ A.carriers (site.phase o) (site.wavelength o)
  let g := fun A B ↦ physicalGramCoefficients (k A) (k B) (site.chart o) z u v
  have off (l : FRow) (nz : l (.inr j) ≠ 0) :
      (g U R).1 l = 0 ∧ (g U R).2 l = 0 ∧ (g R U).1 l = 0 ∧
        (g R U).2 l = 0 ∧ (g T T).1 l = 0 ∧ (g T T).2 l = 0 := by
    have h : (0:ℤ) + 0 < |l (.inr j)| := by rw [add_zero]; exact abs_pos.mpr nz
    have one := coord site U R j o z u v le_rfl le_rfl a c l h
    have two := coord site R U j o z u v le_rfl le_rfl c a l h
    exact ⟨one.1,one.2,two.1,two.2,coord site T T j o z u v le_rfl le_rfl b b l h⟩
  obtain ⟨s,t,h,d,p,q⟩ := off m bad
  obtain ⟨s',t',h',d',p',q'⟩ := off (-m) (by simpa using bad)
  change foldedIntegerSource (-(g U R + g R U + g T T)) m ≠ 0 at used
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 used
  simp [s,t,h,d,p,q,s',t',h',d',p',q'] at present

private theorem radial_fresh_pair (x y m : FRow) (j : ℕ)
    (hx : x (.inr j) = 0 ∨ x = Finsupp.single (.inr j) 1)
    (hy : y (.inr j) = 0 ∨ y = Finsupp.single (.inr j) 1)
    (large : 1 < |m (.inr j)|) (other : m ≠ Finsupp.single (.inr j) 2) :
    m ≠ x - y ∧ m ≠ x + y := by
  constructor
  · intro eq
    rw [eq,Finsupp.sub_apply] at large
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> norm_num [hx,hy] at large
  · intro eq
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · rw [eq,Finsupp.add_apply] at large
      norm_num [hx,hy] at large
    · rw [eq,Finsupp.add_apply] at large
      norm_num [hx,hy] at large
    · rw [eq,Finsupp.add_apply] at large
      norm_num [hx,hy] at large
    · apply other
      rw [eq,hx,hy]
      ext t
      simp only [Finsupp.add_apply,Finsupp.single_apply]
      split <;> norm_num

/-- Only two copies of the very same fresh slot can give its second
harmonic: in that case the entire row is pure. All phases and wavelengths
are those of the original two summed Gram blocks. -/
private theorem fourth (live : Site) (U T R : Weight) (j : ℕ)
    (b : L) (z u v : X) (l : FRow)
    (one : BoundedAt U j ((live.chart b).symm z) 0)
    (second : ∀ i, (live.chart b).symm z ∈ body T i →
      T.label i (.inr j) = 0 ∨ T.label i = Finsupp.single (.inr j) 1)
    (third : BoundedAt R j ((live.chart b).symm z) 1)
    (active : foldedIntegerSource (live.forcing U T R 2 b u v z) l ≠ 0) :
    |l (.inr j)| ≤ 1 ∨ l = Finsupp.single (.inr j) 2 ∨ l = -Finsupp.single (.inr j) 2 := by
  by_cases small : |l (.inr j)| ≤ 1
  · exact Or.inl small
  right
  by_contra absent
  have bad : 1 < |l (.inr j)| := lt_of_not_ge small
  let k := fun A : Weight ↦ A.carriers (live.phase b) (live.wavelength b)
  let g := fun A «D» ↦ physicalGramCoefficients (k A) (k «D») (live.chart b) z u v
  let valid := fun a : FRow ↦ a (.inr j) = 0 ∨ a = Finsupp.single (.inr j) 1
  have lu := slot (A:=T) live b z u valid (Or.inl rfl) second
  have lv := slot (A:=T) live b z v valid (Or.inl rfl) second
  have gone (m : FRow) (hm : 1 < |m (.inr j)|) (other : m ≠ Finsupp.single (.inr j) 2) :
      (g U R).1 m = 0 ∧ (g U R).2 m = 0 ∧ (g R U).1 m = 0 ∧
        (g R U).2 m = 0 ∧ (g T T).1 m = 0 ∧ (g T T).2 m = 0 := by
    have a := coord live U R j b z u v le_rfl zero_le_one one third m
      (by simpa only [zero_add] using hm)
    have d := coord live R U j b z u v zero_le_one le_rfl third one m
      (by simpa only [add_zero] using hm)
    refine ⟨a.1,a.2,d.1,d.2,gram_miss (k T) (k T) (live.chart b) z u v m ?_⟩
    intro i s hi hs
    exact radial_fresh_pair _ _ m j (lu i hi) (lv s hs) hm other
  obtain ⟨a,c,d,f,p,q⟩ := gone l bad (fun eq ↦ absent (Or.inl eq))
  obtain ⟨a',c',d',f',p',q'⟩ := gone (-l)
    (by simpa only [Finsupp.neg_apply,abs_neg] using bad)
    (fun eq ↦ absent (Or.inr (by simpa only [neg_neg] using congrArg Neg.neg eq)))
  change foldedIntegerSource (-(g U R + g R U + g T T)) l ≠ 0 at active
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [a,c,d,f,p,q,a',c',d',f',p',q'] at present

/-- A fourth row with any fresh coordinate is seen by the unique
matching fresh slot at that material point. The only multiplicity
greater than one is the pure double, including its negative orientation.
There is no assumption of a third-word order, a whole-cell lower bound,
or a choice of the original (rather than a compressed) grid. -/
theorem live_slot [Fintype L] (site : Site) (U T R W C : Weight)
    (old : ∀ i j, U.label i (.inr j) = 0)
    (fresh : ∀ i, W.label i = Finsupp.single (.inr i.val) 1)
    (second : Joined T W) (third : Joined R C)
    (uses : site.uses C (site.forcing U W U 1))
    (o : L) (z u v : X) (l : FRow)
    (active : foldedIntegerSource (site.forcing U T R 2 o u v z) l ≠ 0) :
    ∀ j : ℕ, l (.inr j) ≠ 0 →
      (l (.inr j) = -1 ∨ l (.inr j) = 1 ∨ l = Finsupp.single (.inr j) 2 ∨
        l = -Finsupp.single (.inr j) 2) ∧
      ∃ i : Fin W.weight.count, i.val = j ∧ (site.chart o).symm z ∈ body W i := by
  intro j nz
  let x := (site.chart o).symm z
  have first : BoundedAt U j x 0 := by intro i _; simp [old]
  have range₀ : BoundedAt W j x 1 := by
    intro i _
    rw [fresh,Finsupp.single_apply]
    split <;> norm_num
  have unit := joined_bound R C third x j zero_le_one
    (cubic site U W C uses x j zero_le_one (fun i ↦ old i j) range₀)
  have special (i) (h : x ∈ body T i) :
      T.label i (.inr j) = 0 ∨ T.label i = Finsupp.single (.inr j) 1 := by
    rcases second i x h with onlyOld|⟨a,eq,_⟩
    · exact Or.inl (onlyOld j)
    rw [eq,fresh]
    by_cases same : a.val = j
    · exact Or.inr (by rw [same])
    · exact Or.inl (by simp [Finsupp.single_apply,same,Ne.symm same])
  constructor
  · rcases fourth site U T R j o z u v l first special unit active with low|large
    · obtain ⟨lo,hi⟩ := abs_le.mp low
      have one : l (.inr j) = -1 ∨ l (.inr j) = 1 := by omega
      exact one.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · exact Or.inr (Or.inr large)
  by_contra absent
  have noneHere : BoundedAt W j x 0 := by
    intro a ha
    have ne : a.val ≠ j := fun eq ↦ absent ⟨a,eq,ha⟩
    simp [fresh,Finsupp.single_apply,ne,Ne.symm ne]
  exact nz (missing site U T R o z u v j l first
    (joined_bound T W second x j le_rfl noneHere)
    (joined_bound R C third x j le_rfl
      (cubic site U W C uses x j le_rfl (fun i ↦ old i j) noneHere)) active)

variable {B : ℕ}

def residue (pos : 0 < B) (a : Fin n → ℤ) : Fin n → Fin B :=
  fun k ↦ ⟨(a k % (B:ℤ)).toNat, by
    have lower := Int.emod_nonneg (a k) (show (B:ℤ) ≠ 0 by omega)
    have upper := Int.emod_lt_of_pos (a k) (show 0 < (B:ℤ) by omega)
    omega⟩

private theorem same_residue {x y : ℤ} (pos : 0 < B)
    (same : (x % (B:ℤ)).toNat = (y % (B:ℤ)).toNat)
    (close : |(x:ℝ) - (y:ℝ)| < (B:ℝ)) : x = y := by
  have hp : (0:ℤ) < B := by omega
  have nonnegX := Int.emod_nonneg x hp.ne'
  have nonnegY := Int.emod_nonneg y hp.ne'
  have eq : x % (B:ℤ) = y % (B:ℤ) := by omega
  have div : (B:ℤ) ∣ x-y := by
    refine ⟨x / (B:ℤ) - y / (B:ℤ), ?_⟩
    rw [mul_sub]
    linear_combination eq - Int.emod_add_mul_ediv x (B:ℤ) + Int.emod_add_mul_ediv y (B:ℤ)
  have small : |x-y| < (B:ℤ) := by exact_mod_cast close
  obtain ⟨k,hk⟩ := div
  by_cases zero : k = 0
  · rw [zero,mul_zero] at hk
    exact sub_eq_zero.mp hk
  · have one : (1:ℤ) ≤ |k| := by
      rcases lt_or_gt_of_ne zero with h|h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    rw [hk,abs_mul,abs_of_pos hp] at small
    exact (small.not_ge (le_mul_of_one_le_right hp.le one)).elim



/-- One reading supplies a common physical point for all its fresh
letters. Thus the full signed index may be replaced, on this row, by
a bounded periodic key. Origins and widths may differ across tags. -/
theorem selected_injective [Fintype L] (site : Site) (U T R W C : Weight)
    (old : ∀ i j, U.label i (.inr j) = 0)
    (fresh : ∀ i, W.label i = Finsupp.single (.inr i.val) 1)
    (second : Joined T W) (third : Joined R C)
    (uses : site.uses C (site.forcing U W U 1))
    {Tag : Type*} (tag : Fin W.weight.count → Tag)
    (view : Tag → M → X) (origin : Tag → X) (step : Tag → Pos)
    (idx : Fin W.weight.count → Fin n → ℤ)
    (address : Injective (fun i ↦ (tag i,idx i)))
    (pos : 0 < B) (radius : Tag → ℝ)
    (gap : ∀ t, 2*radius t < (B:ℝ))
    (located : ∀ i x, x ∈ body W i → ∀ k,
      |(view (tag i) x - nativeGridCenter (origin (tag i)) (step (tag i)) (idx i)) k| ≤
        (step (tag i) : ℝ) * radius (tag i))
    (o : L) (P : Finset Key) (O : Set X) (l : FRow)
    (selected : l ∈ selectedReturnWordSet P 4 O (site.forcing U T R 2 o)) :
    Set.InjOn (fun i ↦ (tag i,residue pos (idx i)))
      {i : Fin W.weight.count | l (.inr i.val) ≠ 0} := by
  obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec selected
  have trace := live_slot site U T R W C old fresh second third uses o z u v l active
  let x := (site.chart o).symm z
  have atPoint (i : Fin W.weight.count) (hi : l (.inr i.val) ≠ 0) :
      x ∈ body W i := by
    obtain ⟨a,eq,hit⟩ := (trace i.val hi).2
    exact (Fin.ext eq : a = i) ▸ hit
  have close (i : Fin W.weight.count) (hi : l (.inr i.val) ≠ 0) :=
    primaryGrid_coordinate_bound (origin (tag i)) (view (tag i) x) (step (tag i)) (idx i)
      (R:=radius (tag i)) (located i x (atPoint i hi))
  intro i hi j hj eq
  obtain ⟨same,key⟩ := Prod.mk.inj eq
  apply address
  refine Prod.ext same ?_
  funext k
  apply same_residue pos (congrArg Fin.val (congrFun key k))
  have large := gap (tag i)
  have left := close i hi k
  have right := close j hj k
  rw [←same] at right
  obtain ⟨x₁,x₂⟩ := abs_le.mp left
  obtain ⟨y₁,y₂⟩ := abs_le.mp right
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

open scoped ComplexConjugate

/-- A *multiset* of copies of a particular register letter is allowed:
sum all its observed physical velocities before forming the square. -/
def along (site : Site) (T : Weight) (o : L) (z u : X) (j : ℕ) : Y × Y :=
  let table := WeightCarrierTable.integer T.weight T.label (site.phase o) (site.wavelength o)
  ∑ i : Fin T.weight.count, if T.label i = Finsupp.single (.inr j) 1 then
    realVelocityCoefficients table (site.chart o) z u (some i) else 0

def squareRead (a b : Y × Y) : ℂ :=
  -(((inner ℝ a.1 b.1 - inner ℝ a.2 b.2)/2 : ℝ) : ℂ)
  + Complex.I * (((inner ℝ a.2 b.1 + inner ℝ a.1 b.2)/2 : ℝ) : ℂ)

private theorem square_add (x y z : Y × Y) :
    squareRead (x+y) z = squareRead x z + squareRead y z ∧
    squareRead z (x+y) = squareRead z x + squareRead z y := by
  constructor <;> simp [squareRead,inner_add_left,inner_add_right] <;> ring

private theorem sum_square {J : Type*} [Fintype J] (a b : J → Y × Y) :
    (∑ i, ∑ j, squareRead (a i) (b j)) = squareRead (∑ i, a i) (∑ j, b j) := by
  let L₀ (x : Y × Y) : Y × Y →+ ℂ :=
    { toFun := fun z ↦ squareRead x z
      map_zero' := by simp [squareRead]
      map_add' := fun y z ↦ (square_add y z x).2 }
  let R₀ (y : Y × Y) : Y × Y →+ ℂ :=
    { toFun := fun z ↦ squareRead z y
      map_zero' := by simp [squareRead]
      map_add' := fun x z ↦ (square_add x z y).1 }
  have small (x) : (∑ j, squareRead x (b j)) = squareRead x (∑ j, b j) :=
    (map_sum (L₀ x) b Finset.univ).symm
  simp only [small]
  exact (map_sum (R₀ (∑ j, b j)) a Finset.univ).symm

local notation "Full" => ((FRow →₀ ℝ) × (FRow →₀ ℝ))

private def readNeg (m : FRow) : Full →+ ℂ where
  toFun t := foldedIntegerSource (-t) m
  map_zero' := by simp [foldedIntegerSource]
  map_add' x y := by simp [foldedIntegerSource] <;> ring

private def raw (l : FRow) (x : Y × Y) (r : FRow) (y : Y × Y) : Full :=
  (Finsupp.single (l-r) ((inner ℝ x.1 y.1 + inner ℝ x.2 y.2)/2) +
    Finsupp.single (l+r) ((inner ℝ x.1 y.1 - inner ℝ x.2 y.2)/2),
   Finsupp.single (l-r) ((inner ℝ x.2 y.1 - inner ℝ x.1 y.2)/2) +
    Finsupp.single (l+r) ((inner ℝ x.2 y.1 + inner ℝ x.1 y.2)/2))

private def atKey (site : Site) (T : Weight) (o : L) (z u : X) (j : Key) : Y × Y :=
  let table := WeightCarrierTable.integer T.weight T.label (site.phase o) (site.wavelength o)
  ∑ i : Fin T.weight.count, if T.label i = Finsupp.single j 1 then
    realVelocityCoefficients table (site.chart o) z u (some i) else 0

private theorem raw_square (j : Key) (l r : FRow) (x y : Y × Y)
    (hl : x ≠ 0 → l j = 0 ∨ l = Finsupp.single j 1)
    (hr : y ≠ 0 → r j = 0 ∨ r = Finsupp.single j 1) :
    let e : FRow := Finsupp.single j 1
    let m : FRow := Finsupp.single j 2
    readNeg m (raw l x r y) = squareRead (if l = e then x else 0) (if r = e then y else 0) := by
  intro e m
  change foldedIntegerSource (-(raw l x r y)) m = _
  by_cases a : x = 0
  · simp [a,raw,foldedIntegerSource,squareRead]
  by_cases b : y = 0
  · simp [b,raw,foldedIntegerSource,squareRead]
  have forbid (p : FRow) (h : -1 ≤ p j ∧ p j ≤ 1) :
      p ≠ m ∧ p ≠ -m := by
    constructor <;> intro eq <;> rw [eq] at h <;> norm_num [m] at h
  have doub : e+e = m := by
    ext k; simp only [e,m,Finsupp.add_apply,Finsupp.single_apply]; split <;> norm_num
  have ne : m ≠ -m := by
    intro h
    have val := congrArg (fun a : FRow ↦ a j) h
    norm_num [m] at val
  have entry : e j = 1 := by simp [e]
  have u := hl a
  have v := hr b
  change l j = 0 ∨ l = e at u
  change r j = 0 ∨ r = e at v
  obtain ⟨diff,diff'⟩ := forbid (l-r) (by
    rw [Finsupp.sub_apply]
    rcases u with u|u <;> rcases v with v|v <;> norm_num [u,v,entry])
  by_cases same : l = e ∧ r = e
  · rw [same.1,same.2] at diff diff' ⊢
    simp only [foldedIntegerSource,raw,Prod.fst_neg,Prod.snd_neg,Finsupp.neg_apply,
      Finsupp.add_apply,doub,Finsupp.single_apply,diff,diff',ne,if_true,if_false]
    simp [squareRead] <;> ring
  obtain ⟨sum₀,sum₁⟩ := forbid (l+r) (by
    rw [Finsupp.add_apply]
    rcases u with u|u <;> rcases v with v|v
    · norm_num [u,v]
    · norm_num [u,v,entry]
    · norm_num [u,v,entry]
    · exact (same ⟨u,v⟩).elim)
  simp only [foldedIntegerSource,raw]
  by_cases eq : l = e
  · have other : r ≠ e := fun h ↦ same ⟨eq,h⟩
    simp [Finsupp.single_apply,diff,diff',sum₀,sum₁,other,squareRead]
  · simp [Finsupp.single_apply,diff,diff',sum₀,sum₁,eq,squareRead]


private theorem slot_square (site : Site) (T : Weight) (o : L) (z u v : X) (j : Key)
    (clean : ∀ i, (site.chart o).symm z ∈ body T i →
      T.label i j = 0 ∨ T.label i = Finsupp.single j 1) :
    let k := T.carriers (site.phase o) (site.wavelength o)
    let m : FRow := Finsupp.single j 2
    readNeg m (physicalGramCoefficients k k (site.chart o) z u v) =
      squareRead (atKey site T o z u j) (atKey site T o z v j) := by
  intro k m
  let e : FRow := Finsupp.single j 1
  let tab := WeightCarrierTable.integer T.weight T.label (site.phase o) (site.wavelength o)
  let read := fun y i ↦ realVelocityCoefficients tab (site.chart o) z y i
  let B := fun y i ↦ if k.slotLabel i = e then read y i else 0
  have total (y) : (∑ i, B y i) = atKey site T o z y j := by
    have nz : (0 : FRow) ≠ e := by
      intro eq
      have unit := congrArg (fun t : FRow ↦ t j) eq
      norm_num [e] at unit
    rw [Fintype.sum_option]
    have off : B y none = 0 := by
      change (if (0:FRow) = e then read y none else 0) = 0
      exact if_neg nz
    rw [off,zero_add]
    rfl
  let g := physicalGramCoefficients k k (site.chart o) z u v
  have expand : g = ∑ i, ∑ t, raw (k.slotLabel i) (read u i) (k.slotLabel t) (read v t) := by
    apply Prod.ext <;> ext a
    all_goals
      simp only [g,physicalGramCoefficients,trigGramCoefficients,
        Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity,
        Sum.elim_inl,Sum.elim_inr,raw,Prod.fst_zero,Prod.snd_zero,inner_zero_left,inner_zero_right,
        add_zero,zero_add,sub_zero,zero_div,Prod.fst_sum,Prod.snd_sum,Prod.fst_add,Prod.snd_add,
        Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply,Finsupp.zero_apply,
        ite_self,Finset.sum_const_zero] <;> rfl
  have valid := fun y ↦ slot (A:=T) site o z y (fun l ↦ l j = 0 ∨ l = e) (Or.inl rfl) clean
  change readNeg m g = _
  rw [expand,map_sum,←total u,←total v,←sum_square]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  exact raw_square j _ _ (read u i) (read v t) (valid u i) (valid v t)

/-- Complete physical ±2 read, without throwing away any colliding
copies of the same fresh letter and without a disjointness assumption. -/
theorem doubled_reading [Fintype L] (site : Site) (U T R W C : Weight)
    (old : ∀ i j, U.label i (.inr j) = 0)
    (fresh : ∀ i, W.label i = Finsupp.single (.inr i.val) 1)
    (second : Joined T W) (third : Joined R C)
    (uses : site.uses C (site.forcing U W U 1))
    (o : L) (z u v : X) (j : ℕ) :
    let m : FRow := Finsupp.single (.inr j) 2
    let f := site.forcing U T R 2 o u v z
    let h := squareRead (along site T o z u j) (along site T o z v j)
    foldedIntegerSource f m = h ∧ foldedIntegerSource f (-m) = conj h := by
  intro m f h
  let x := (site.chart o).symm z
  have first : BoundedAt U j x 0 := by intro i _; simp [old]
  have range₀ : BoundedAt W j x 1 := by
    intro i _
    rw [fresh,Finsupp.single_apply]
    split <;> norm_num
  have unit := joined_bound R C third x j zero_le_one
    (cubic site U W C uses x j zero_le_one (fun i ↦ old i j) range₀)
  have special (i) (hi : x ∈ body T i) :
      T.label i (.inr j) = 0 ∨ T.label i = Finsupp.single (.inr j) 1 := by
    rcases second i x hi with onlyOld|⟨a,eq,_⟩
    · exact Or.inl (onlyOld j)
    rw [eq,fresh]
    by_cases same : a.val = j
    · exact Or.inr (by rw [same])
    · exact Or.inl (by simp [Finsupp.single_apply,same,Ne.symm same])
  let k := fun A : Weight ↦ A.carriers (site.phase o) (site.wavelength o)
  let g := fun A B ↦ physicalGramCoefficients (k A) (k B) (site.chart o) z u v
  have gone (l : FRow) (two : |l (.inr j)| = 2) :
      (g U R).1 l = 0 ∧ (g U R).2 l = 0 ∧ (g R U).1 l = 0 ∧ (g R U).2 l = 0 := by
    have a := coord site U R j o z u v le_rfl zero_le_one first unit l (by rw [two]; norm_num)
    exact ⟨a.1,a.2,coord site R U j o z u v zero_le_one le_rfl unit first l
      (by rw [two]; norm_num)⟩
  obtain ⟨a,b,c,d⟩ := gone m (by norm_num [m])
  obtain ⟨a',b',c',d'⟩ := gone (-m) (by norm_num [m])
  have pos : foldedIntegerSource f m = h := by
    refine Eq.trans ?_ (slot_square site T o z u v (.inr j) special)
    change foldedIntegerSource (-(g U R + g R U + g T T)) m = foldedIntegerSource (-(g T T)) m
    simp [foldedIntegerSource,a,b,c,d,a',b',c',d']
  exact ⟨pos,(foldedIntegerSource_neg _ _).trans (congrArg conj pos)⟩

private theorem primary_single (site : Site) (U : Weight) (o : L) (z u : X)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count) :
    let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
    atKey site U o z u (.inl slot.val) =
      realVelocityCoefficients tab (site.chart o) z u (some slot) := by
  intro tab
  change (∑ i : Fin U.weight.count, if U.label i = Finsupp.single (.inl slot.val) 1 then
    realVelocityCoefficients tab (site.chart o) z u (some i) else 0) = _
  rw [Finset.sum_eq_single slot]
  · simp only [named,if_true,tab]
  · intro i _ ne
    have h : U.label i ≠ Finsupp.single (.inl slot.val) 1 := by
      intro eq
      have miss : i.val ≠ slot.val := fun h ↦ ne (Fin.ext h)
      have val := congrArg (fun l : FRow ↦ l (.inl slot.val)) eq
      simp [named,Finsupp.single_apply,miss,Ne.symm miss] at val
    rw [if_neg h]
  · simp

/-- The same calculation at stage zero, in the original register.
The coefficient of the complete primary source is the square of the
single indexed, demodulated velocity, not a chosen geometric summand. -/
theorem primary_reading (site : Site) (U : Weight) (o : L) (z u v : X)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count) :
    let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
    let read := fun y ↦ realVelocityCoefficients tab (site.chart o) z y (some slot)
    let m : FRow := Finsupp.single (.inl slot.val) 2
    foldedIntegerSource (site.forcing U U U 0 o u v z) m = squareRead (read u) (read v) := by
  intro tab read m
  have clean (i) (_ : (site.chart o).symm z ∈ body U i) :
      U.label i (.inl slot.val) = 0 ∨ U.label i = Finsupp.single (.inl slot.val) 1 := by
    by_cases same : i = slot
    · subst i; exact Or.inr (named slot)
    have ne : i.val ≠ slot.val := fun eq ↦ same (Fin.ext eq)
    exact Or.inl (by simp [named,Finsupp.single_apply,ne,Ne.symm ne])
  have exactRead := slot_square site U o z u v (.inl slot.val) clean
  rw [primary_single site U o z u named slot,primary_single site U o z v named slot] at exactRead
  exact exactRead

private theorem squareRead_comm (a b : Y × Y) : squareRead b a = squareRead a b := by
  unfold squareRead
  have sym (x y : Y) : inner ℝ x y = inner ℝ y x := by rw [real_inner_comm]
  rw [sym b.1 a.1,sym b.2 a.2,sym b.2 a.1,sym b.1 a.2,add_comm (inner ℝ a.1 b.2)]

/-- Root normalization of the *actual* two-row field W of the primary
ordinary solve. The symmetry average disappears. Only the real-to-complex
Gram factor inside squareRead and the kernel-solve half remain. -/
theorem primary_half_principal {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (mask : X → ℝ) (z : X) (hz : z ∈ (site.chart «D».source).target) (u v : X) :
    let W := «D».withFoldedSource j site U U U 0 mask
    let tensor := j.symm (symmetricSquareProduct X u v)
    let tab := WeightCarrierTable.integer U.weight U.label (site.phase «D».source) (site.wavelength «D».source)
    let read := fun y ↦ realVelocityCoefficients tab (site.chart «D».source) z y (some slot)
    ((W.forcing.1 z tensor : ℂ)+Complex.I*(W.forcing.2 z tensor : ℂ))/2 =
      (mask z : ℂ)*squareRead (read u) (read v)/2 := by
  intro W tensor tab read
  let o := «D».source
  let e := site.chart o
  let k := U.carriers (site.phase o) (site.wavelength o)
  have idNear : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 z] id :=
    (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target from
      fun x h ↦ e.right_inv h).eventuallyEq_of_mem (e.open_target.mem_nhds hz)
  have idJ (t : X) : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) z t = t := by
    rw [idNear.fderiv_eq,fderiv_id] <;> rfl
  have formula := quarticFoldedSourceRows_principal j k k k e e «D».label 0 mask z u v
  change integerReturnPrincipal j W.forcing u v z = _ at formula
  have shape : integerReturnPrincipal j W.forcing u v z =
      (mask z : ℂ)*(squareRead (read u) (read v) + squareRead (read v) (read u))/2 := by
    have first : foldedIntegerSource (site.forcing U U U 0 o u v z) «D».label =
        squareRead (read u) (read v) := by
      rw [dbl]; exact primary_reading site U o z u v named slot
    have second : foldedIntegerSource (site.forcing U U U 0 o v u z) «D».label =
        squareRead (read v) (read u) := by
      rw [dbl]; exact primary_reading site U o z v u named slot
    rw [← first,← second]
    have here : e (e.symm z) = z := e.right_inv hz
    simp only [idJ,Function.comp_apply,here] at formula
    exact formula
  change integerReturnPrincipal j W.forcing u v z / 2 = _
  rw [shape,squareRead_comm (read u) (read v)]
  ring

#print axioms primary_reading
#print axioms primary_half_principal


open scoped TensorProduct

section Principal

variable {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual complex Gram stress on the symmetric quotient. -/
def squareStress (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (A : (X →L[ℝ] Y) × (X →L[ℝ] Y)) (s : S) : ℂ :=
  let g := fun (a b : X →L[ℝ] Y) ↦ (innerSL ℝ (E := Y)).bilinearComp a b
  (-((integerFeedbackStressRead j (g A.1 A.1 - g A.2 A.2) s : ℝ) : ℂ)/2 +
    Complex.I*((integerFeedbackStressRead j (g A.2 A.1 + g A.1 A.2) s : ℝ) : ℂ)/2)

theorem squareStress_read (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (A : (X →L[ℝ] Y) × (X →L[ℝ] Y)) (u v : X) :
    squareStress j A (j.symm (symmetricSquareProduct X u v)) =
      squareRead (A.1 u,A.2 u) (A.1 v,A.2 v) := by
  have sym (x y : Y) : inner ℝ x y = inner ℝ y x := by rw [real_inner_comm]
  simp only [squareStress,squareRead,integerFeedbackStressRead_product,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.bilinearComp_apply,innerSL_apply_apply]
  rw [sym (A.1 v) (A.1 u),sym (A.2 v) (A.2 u),sym (A.2 v) (A.1 u),sym (A.1 v) (A.2 u)]
  push_cast
  ring

/-- At every material point, for every stress (including the moving
projection of a fixed central kernel vector), the actual source divided
by two reads the very same masked square, also divided by two. No
restriction on the chart point outside the closed support is needed. -/
theorem primary_half_pulled (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (mask : X → ℝ) (inside : tsupport mask ⊆ (site.chart «D».source).target)
    (z : X) (s : S) :
    let W := «D».withFoldedSource j site U U U 0 mask
    let tab := WeightCarrierTable.integer U.weight U.label (site.phase «D».source) (site.wavelength «D».source)
    let A := fullIntegerVelocityOperators tab (site.chart «D».source) z (some slot)
    ((W.forcing.1 z s : ℂ)+Complex.I*(W.forcing.2 z s : ℂ))/2 =
      (mask z : ℂ)*squareStress j A s/2 := by
  intro W tab A
  by_cases hz : mask z = 0
  · simp [W,MixedIntegerWord.withFoldedSource,quarticFoldedSourceRows,hz]
  have chart := inside (subset_tsupport mask hz)
  let left := fun t ↦ ((W.forcing.1 z t : ℂ)+Complex.I*(W.forcing.2 z t : ℂ))/2
  let right := fun t ↦ (mask z : ℂ)*squareStress j A t/2
  have readsOnTensor (t : X ⊗[ℝ] X) :
      left (j.symm (symmetricSquareQuotient X t)) = right (j.symm (symmetricSquareQuotient X t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp [left,right,squareStress]
    | tmul u v =>
      change left (j.symm (symmetricSquareProduct X u v)) = (mask z : ℂ)*
        squareStress j A (j.symm (symmetricSquareProduct X u v))/2
      rw [squareStress_read]
      have ev (w : X) : (A.1 w,A.2 w) =
          realVelocityCoefficients tab (site.chart «D».source) z w (some slot) :=
        fullIntegerVelocityOperators_apply tab _ _ w _
      rw [ev,ev]
      exact primary_half_principal j site U named slot «D» dbl mask z chart u v
    | add x y hx hy =>
      have la (a b : S) : left (a+b) = left a + left b := by
        simp only [left,map_add,Complex.ofReal_add]
        ring
      have ra (a b : S) : right (a+b) = right a + right b := by
        simp only [right,squareStress,map_add,Complex.ofReal_add]
        ring
      rw [map_add,map_add,la,ra,hx,hy]
  have any (t : SymmetricSquare X) : left (j.symm t) = right (j.symm t) := by
    induction t using Submodule.Quotient.induction_on with
    | _ v => exact readsOnTensor v
  have done₀ := any (j s)
  rw [j.symm_apply_apply] at done₀
  exact done₀

end Principal

#print axioms primary_half_pulled

#print axioms doubled_reading

#print axioms live_slot
#print axioms selected_injective
end CriticalEmbedding.Convergence.FreshRegister
end
