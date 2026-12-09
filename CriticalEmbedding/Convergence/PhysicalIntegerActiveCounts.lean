import CriticalEmbedding.Convergence.PhysicalIntegerPriceBudget
import CriticalEmbedding.Endpoint.MeanFourierAssembly

/-!
# Active integer words of the physical quartic Gram

The zero-padded signed words are built from the primary indices on an
observation patch. Their images bound the labels of the full velocities
and their product-to-sum coefficients. Counting the images allows repeated
letters and collisions. Signs are combined before counting a real mode.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Endpoint

variable {κ : Type*} [DecidableEq κ]
local notation "Row" => κ →₀ ℤ

/-- One primary, its opposite, or the zero slot of a smooth mean. -/
def integerPrimaryLetters (P : Finset κ) : Finset Row :=
  insert 0 ((P.image (fun j ↦ Finsupp.single j (1:ℤ))) ∪ (P.image (fun j ↦ Finsupp.single j (-1:ℤ))))

/-- Every slot has the declared number of signed primary letters after
padding with zeros. Addition combines occurrences at identical indices. -/
def integerPrimaryWords (P : Finset κ) : ℕ → Finset Row
  | 0 => {0}
  | k+1 => ((integerPrimaryWords P k) ×ˢ (integerPrimaryLetters P)).image (fun p ↦ p.1+p.2)

theorem mem_integerPrimaryLetters (P : Finset κ) (x : Row) :
    x ∈ integerPrimaryLetters P ↔ x = 0 ∨ ∃ j ∈ P, x = Finsupp.single j 1 ∨ x = Finsupp.single j (-1) := by
  simp only [integerPrimaryLetters,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  aesop

theorem mem_integerPrimaryWords_succ (P : Finset κ) (k : ℕ) (x : Row) :
    x ∈ integerPrimaryWords P (k+1) ↔
      ∃ a ∈ integerPrimaryWords P k, ∃ b ∈ integerPrimaryLetters P, x = a+b := by
  simp only [integerPrimaryWords,Finset.mem_image,Finset.mem_product,Prod.exists]
  aesop

theorem integerPrimaryWords_zero_mem (P : Finset κ) (k : ℕ) : (0 : Row) ∈ integerPrimaryWords P k := by
  induction k with
  | zero => simp [integerPrimaryWords]
  | succ k ih =>
    apply (mem_integerPrimaryWords_succ P k 0).2
    exact ⟨0,ih,0,(mem_integerPrimaryLetters P 0).2 (Or.inl rfl),(zero_add 0).symm⟩

theorem integerPrimaryWords_of_letter {P : Finset κ} {x : Row} (h : x ∈ integerPrimaryLetters P) :
    x ∈ integerPrimaryWords P 1 :=
  (mem_integerPrimaryWords_succ P 0 _).2 ⟨0,integerPrimaryWords_zero_mem P 0,x,h,(zero_add x).symm⟩

private theorem integerPrimaryLetters_neg {P : Finset κ} {x : Row} (hx : x ∈ integerPrimaryLetters P) :
    -x ∈ integerPrimaryLetters P := by
  rcases (mem_integerPrimaryLetters P _).mp hx with rfl | ⟨j,hj,rfl | rfl⟩
  · simpa using (mem_integerPrimaryLetters P _).2 (Or.inl (rfl : (0 : Row) = 0))
  · exact (mem_integerPrimaryLetters P _).2 (Or.inr ⟨j,hj,Or.inr (by simp)⟩)
  · exact (mem_integerPrimaryLetters P _).2 (Or.inr ⟨j,hj,Or.inl (by simp)⟩)

theorem integerPrimaryWords_neg {P : Finset κ} {k : ℕ} {x : Row} (hx : x ∈ integerPrimaryWords P k) :
    -x ∈ integerPrimaryWords P k := by
  induction k generalizing x with
  | zero => simpa [integerPrimaryWords] using hx
  | succ k ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_integerPrimaryWords_succ P k _).1 hx
    exact (mem_integerPrimaryWords_succ P k _).2 ⟨-a,ih ha,-b,integerPrimaryLetters_neg hb,by abel⟩

theorem integerPrimaryWords_add {P : Finset κ} {r s : ℕ} {x y : Row}
    (hx : x ∈ integerPrimaryWords P r) (hy : y ∈ integerPrimaryWords P s) :
    x+y ∈ integerPrimaryWords P (r+s) := by
  induction s generalizing y with
  | zero =>
    have h : y = 0 := by simpa [integerPrimaryWords] using hy
    simpa [h] using hx
  | succ s ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_integerPrimaryWords_succ P s _).1 hy
    exact (mem_integerPrimaryWords_succ P (r+s) _).2 ⟨x+a,ih ha,b,hb,(add_assoc x a b).symm⟩

theorem integerPrimaryWords_sub {P : Finset κ} {r s : ℕ} {x y : Row}
    (hx : x ∈ integerPrimaryWords P r) (hy : y ∈ integerPrimaryWords P s) :
    x-y ∈ integerPrimaryWords P (r+s) := by
  simpa only [sub_eq_add_neg] using integerPrimaryWords_add hx (integerPrimaryWords_neg hy)

theorem integerPrimaryWords_card (P : Finset κ) (k : ℕ) :
    (integerPrimaryWords P k).card ≤ (1+2*P.card)^k := by
  have ins := Finset.card_insert_le (0 : Row)
    ((P.image (fun j ↦ Finsupp.single j (1:ℤ))) ∪ (P.image (fun j ↦ Finsupp.single j (-1:ℤ))))
  have both := Finset.card_union_le (P.image (fun j ↦ Finsupp.single j (1:ℤ))) (P.image (fun j ↦ Finsupp.single j (-1:ℤ)))
  have plus : (P.image (fun j ↦ Finsupp.single j (1:ℤ))).card ≤ P.card := Finset.card_image_le
  have minus : (P.image (fun j ↦ Finsupp.single j (-1:ℤ))).card ≤ P.card := Finset.card_image_le
  have letters : (integerPrimaryLetters P).card ≤ 1+2*P.card := by
    unfold integerPrimaryLetters
    omega
  induction k with
  | zero => simp [integerPrimaryWords]
  | succ k ih =>
    calc
      _ ≤ ((integerPrimaryWords P k) ×ˢ (integerPrimaryLetters P)).card := Finset.card_image_le
      _ ≤ _ := by rw [Finset.card_product,pow_succ]; exact Nat.mul_le_mul ih letters

/-- The integral row has no coordinates outside the local primary set,
and has true coordinate l¹ mass at most its number of letters. -/
theorem integerPrimaryWords_support_mass {P : Finset κ} {k : ℕ} {x : Row}
    (hx : x ∈ integerPrimaryWords P k) :
    x.support ⊆ P ∧ (∑ j ∈ x.support, |(x j : ℝ)|) ≤ (k:ℝ) := by
  have localRow {q : ℕ} {v : Row} (h : v ∈ integerPrimaryWords P q) :
      (∀ j, j ∉ P → v j = 0) ∧ (∑ j ∈ P, |(v j : ℝ)|) ≤ (q:ℝ) := by
    induction q generalizing v with
    | zero =>
      have h₀ : v = 0 := by simpa [integerPrimaryWords] using h
      simp [h₀]
    | succ q ih =>
      obtain ⟨a,ha,b,hb,rfl⟩ := (mem_integerPrimaryWords_succ P q _).mp h
      obtain ⟨outA,massA⟩ := ih ha
      have oneLetter (j : κ) (hj : j ∈ P) (s : ℤ) (unit : |(s:ℝ)| = 1) :
          (∀ d, d ∉ P → (Finsupp.single j s : Row) d = 0) ∧
            (∑ d ∈ P, |((Finsupp.single j s : Row) d : ℝ)|) ≤ 1 := by
        constructor
        · intro d hd
          have neq : j ≠ d := fun eq ↦ hd (eq ▸ hj)
          simp [Finsupp.single_apply,neq,Ne.symm neq]
        · rw [Finset.sum_eq_single j]
          · simp [unit]
          · intro d _ hd
            simp [Finsupp.single_apply,Ne.symm hd,hd]
          · exact fun bad ↦ (bad hj).elim
      have letter : (∀ j, j ∉ P → b j = 0) ∧ (∑ j ∈ P, |(b j : ℝ)|) ≤ 1 := by
        rcases (mem_integerPrimaryLetters P _).mp hb with rfl | ⟨j,hj,rfl | rfl⟩
        · simp
        · exact oneLetter j hj 1 (by norm_num)
        · exact oneLetter j hj (-1) (by norm_num)
      refine ⟨fun j hj ↦ by simp [outA j hj,letter.1 j hj],?_⟩
      calc
        _ ≤ ∑ j ∈ P, (|(a j:ℝ)| + |(b j:ℝ)|) := Finset.sum_le_sum (fun j _ ↦ by
          simp only [Finsupp.add_apply, Int.cast_add]; exact abs_add_le _ _)
        _ ≤ _ := by rw [Finset.sum_add_distrib,Nat.cast_succ]; exact add_le_add massA letter.2
  obtain ⟨out,mass⟩ := localRow hx
  have sub : x.support ⊆ P := by
    intro j hj
    by_contra h
    exact (Finsupp.mem_support_iff.mp hj) (out j h)
  exact ⟨sub,(Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ ↦ abs_nonneg _)).trans mass⟩

/-- The support of the *combined* two-real-coefficient table, before
selecting an orientation. The zero row belongs to the mean. -/
def integerOscillatorySupport (f : (Row →₀ ℝ) × (Row →₀ ℝ)) : Finset Row :=
  ((f.1.support ∪ f.2.support).erase 0).filter (fun x ↦ f.1 x+f.1 (-x) ≠ 0 ∨ f.2 x-f.2 (-x) ≠ 0)

theorem mem_integerOscillatorySupport {f : (Row →₀ ℝ) × (Row →₀ ℝ)} {x : Row} :
    x ∈ integerOscillatorySupport f ↔ x ≠ 0 ∧ (f.1 x ≠ 0 ∨ f.2 x ≠ 0) ∧
      (f.1 x+f.1 (-x) ≠ 0 ∨ f.2 x-f.2 (-x) ≠ 0) := by
  simp only [integerOscillatorySupport,Finset.mem_filter,Finset.mem_erase,Finset.mem_union,Finsupp.mem_support_iff]
  tauto

private def signedIntegerOrbit (κ : Type*) : Setoid (κ →₀ ℤ) where
  r x y := x = y ∨ x = -y
  iseqv := ⟨fun _ ↦ Or.inl rfl,by
    intro x y h
    rcases h with rfl | rfl <;> simp,
    by
      intro x y z h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp⟩

local instance : DecidableEq (Quotient (signedIntegerOrbit κ)) := Classical.decEq _

private def integerOrbitRow (x : Row) : Quotient (signedIntegerOrbit κ) := Quotient.mk _ x

private noncomputable def chooseIntegerOrbitRow (S : Finset Row)
    (o : {a // a ∈ S.image integerOrbitRow}) : Row :=
  Classical.choose (Finset.mem_image.mp o.property)

private theorem chooseIntegerOrbitRow_spec (S : Finset Row)
    (o : {a // a ∈ S.image integerOrbitRow}) :
    chooseIntegerOrbitRow S o ∈ S ∧ integerOrbitRow (chooseIntegerOrbitRow S o) = o.1 :=
  Classical.choose_spec (Finset.mem_image.mp o.property)

/-- Pick a single row from each sign class present in a finite set. -/
noncomputable def orientIntegerRows (S : Finset Row) : Finset Row := by
  classical
  exact (S.image integerOrbitRow).attach.image (chooseIntegerOrbitRow S)

theorem orientIntegerRows_subset (S : Finset Row) : orientIntegerRows S ⊆ S := by
  classical
  intro x hx
  obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hx
  exact (chooseIntegerOrbitRow_spec _ o).1

theorem orientIntegerRows_complete {S : Finset Row} {x : Row} (hx : x ∈ S) :
    ∃! y, y ∈ orientIntegerRows S ∧ (x = y ∨ x = -y) := by
  classical
  let o : {a // a ∈ S.image integerOrbitRow} := ⟨integerOrbitRow x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  have rep := chooseIntegerOrbitRow_spec S o
  refine ⟨chooseIntegerOrbitRow S o,⟨Finset.mem_image.mpr ⟨o,Finset.mem_attach _ _,rfl⟩,?_⟩,?_⟩
  · exact Quotient.exact rep.2.symm
  · intro y hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy.1
    have same : integerOrbitRow x = integerOrbitRow (chooseIntegerOrbitRow S p) := Quotient.sound hy.2
    have eq : p.1 = o.1 := (chooseIntegerOrbitRow_spec S p).2.symm.trans same.symm
    exact congrArg (chooseIntegerOrbitRow S) (Subtype.ext eq)

/-- Exactly one of the actually present orientations of every surviving
real mode. The choice is made only after all signed sums have been formed. -/
noncomputable def integerActiveLabels (f : (Row →₀ ℝ) × (Row →₀ ℝ)) : Finset Row :=
  orientIntegerRows (integerOscillatorySupport f)

theorem integerActiveLabels_subset (f : (Row →₀ ℝ) × (Row →₀ ℝ)) :
    integerActiveLabels f ⊆ integerOscillatorySupport f := orientIntegerRows_subset _

theorem integerActiveLabels_complete {f : (Row →₀ ℝ) × (Row →₀ ℝ)} {x : Row}
    (hx : x ∈ integerOscillatorySupport f) :
    ∃! y, y ∈ integerActiveLabels f ∧ (x = y ∨ x = -y) := orientIntegerRows_complete hx

/-- Coefficient rows vanish off a set of actual words. This statement
allows a zero coefficient at any permitted word. -/
def IntegerTableOn (P : Finset κ) (k : ℕ) (f : (Row →₀ ℝ) × (Row →₀ ℝ)) : Prop :=
  ∀ x, x ∉ integerPrimaryWords P k → f.1 x = 0 ∧ f.2 x = 0

theorem IntegerTableOn.add {P : Finset κ} {k : ℕ} {f g : (Row →₀ ℝ) × (Row →₀ ℝ)}
    (hf : IntegerTableOn P k f) (hg : IntegerTableOn P k g) : IntegerTableOn P k (f+g) := by
  intro x hx
  obtain ⟨f₁,f₂⟩ := hf x hx
  obtain ⟨g₁,g₂⟩ := hg x hx
  simp [f₁,f₂,g₁,g₂]

theorem IntegerTableOn.neg {P : Finset κ} {k : ℕ} {f : (Row →₀ ℝ) × (Row →₀ ℝ)}
    (hf : IntegerTableOn P k f) : IntegerTableOn P k (-f) := by
  intro x hx
  obtain ⟨a,b⟩ := hf x hx
  simp [a,b]

theorem IntegerTableOn.active_subset {P : Finset κ} {k : ℕ} {f : (Row →₀ ℝ) × (Row →₀ ℝ)}
    (h : IntegerTableOn P k f) : integerActiveLabels f ⊆ integerPrimaryWords P k := by
  intro x hx
  obtain ⟨_,nz,_⟩ := mem_integerOscillatorySupport.mp (integerActiveLabels_subset f hx)
  by_contra ho
  exact nz.elim (fun hn ↦ hn (h x ho).1) (fun hn ↦ hn (h x ho).2)

private theorem trigGram_zero_outside {J G V : Type*} [AddCommGroup G] [DecidableEq G]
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

section Physical
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Word ancestry is needed only for a nonzero pair of full chart
velocities. The mean slot is always the zero word. -/
def IntegerVelocityWordsAt {W : QuarticWeight n M} {table : WeightCarrierTable W}
    (K : LiftedWeightCarriers table Row) (P : Finset κ) (k : ℕ) (e : OpenPartialHomeomorph M X) (z u : X) : Prop :=
  ∀ j, realVelocityCoefficients table e z u j ≠ 0 → K.slotLabel j ∈ integerPrimaryWords P k

private theorem physicalVelocity_zero_off_body {W : QuarticWeight n M} (table : WeightCarrierTable W)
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

/-- Convert the actual compact supports of both quadratures to the word
budget. No derivative bound or slot count is needed here. -/
theorem integerVelocityWords_of_closed_carriers {W : QuarticWeight n M} {table : WeightCarrierTable W}
    (K : LiftedWeightCarriers table Row) (P : Finset κ) (k : ℕ) (e : OpenPartialHomeomorph M X) (z u : X)
    (body : Fin W.count → Set M)
    (realBody : ∀ j, tsupport (W.realField j) ⊆ body j) (imagBody : ∀ j, tsupport (W.imagField j) ⊆ body j)
    (ancestry : ∀ j, e.symm z ∈ body j → K.label j ∈ integerPrimaryWords P k) :
    IntegerVelocityWordsAt K P k e z u := by
  intro slot active
  cases slot with
  | none => exact integerPrimaryWords_zero_mem P k
  | some j =>
    apply ancestry j
    by_contra off
    exact active (physicalVelocity_zero_off_body table e z u j
      (fun a ↦ off (realBody j a)) (fun a ↦ off (imagBody j a)))

/-- The primary palette comes from the actual atlas placement bodies.
Several bodies may use the same primary coordinate. Their finite image
can only reduce the number of distinct coordinates. -/
def integerObservedPrimaries {N : ℕ} {«ι» : Type*} (chart : «ι» → OpenPartialHomeomorph M X) (source : Fin N → «ι»)
    (K : Fin N → Set X) (primary : Fin N → κ) (b : «ι») (z : X) : Finset κ :=
  (activeIntegerPacketModes chart source K b z).image primary

theorem integerObservedPrimaries_card {N : ℕ} {«ι» : Type*} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin N → «ι») (K : Fin N → Set X) (primary : Fin N → κ) (b : «ι») (z : X) :
    (integerObservedPrimaries chart source K primary b z).card ≤ (activeIntegerPacketModes chart source K b z).card :=
  Finset.card_image_le

theorem integerPrimaryVelocity_of_placements {W : QuarticWeight n M} {table : WeightCarrierTable W}
    (K : LiftedWeightCarriers table Row) {«ι» : Type*} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin W.count → «ι») (compact : Fin W.count → Set X) (primary : Fin W.count → κ)
    (b : «ι») (z u : X) (realBody : ∀ j, tsupport (W.realField j) ⊆ (chart (source j)).symm '' compact j)
    (imagBody : ∀ j, tsupport (W.imagField j) ⊆ (chart (source j)).symm '' compact j)
    (label : ∀ j, K.label j = Finsupp.single (primary j) 1 ∨ K.label j = Finsupp.single (primary j) (-1)) :
    IntegerVelocityWordsAt K (integerObservedPrimaries chart source compact primary b z) 1 (chart b) z u := by
  apply integerVelocityWords_of_closed_carriers K _ 1 _ z u _ realBody imagBody
  intro j active
  have row : j ∈ activeIntegerPacketModes chart source compact b z := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩
  exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2 (Or.inr
    ⟨primary j,Finset.mem_image.mpr ⟨j,row,rfl⟩,label j⟩))

/-- Use the true Gram coefficient table of the two physical weights.
The joint table has two disjoint sets of slots. Only left inputs from
the first and right inputs from the second contribute. -/
theorem physicalGram_integerTableOn {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row)
    (P : Finset κ) (r s : ℕ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (left : IntegerVelocityWordsAt ka P r e z u) (right : IntegerVelocityWordsAt kb P s e z v) :
    IntegerTableOn P (r+s) (physicalGramCoefficients ka kb e z u v) := by
  intro x outside
  apply trigGram_zero_outside Finset.univ (jointVelocityLabels ka kb)
    (jointLeftVelocity (B := B) pa e z u) (jointRightVelocity (A := A) pb e z v) x
  intro i _ j _ li rj
  cases i with
  | inr i => exact (li rfl).elim
  | inl i =>
    cases j with
    | inl j => exact (rj rfl).elim
    | inr j =>
      have first := left i li
      have second := right j rj
      exact ⟨fun eq ↦ outside (eq.symm ▸ integerPrimaryWords_sub first second),
        fun eq ↦ outside (eq.symm ▸ integerPrimaryWords_add first second)⟩

/-- Inverting a source word can select either real orientation. Its
position and every later feedback on that same label have the word
degree already derived from the physical source. -/
theorem integerVelocityWords_of_solved_rows {W : QuarticWeight n M} {tab : WeightCarrierTable W}
    (K : LiftedWeightCarriers tab Row) (P : Finset κ) (k : ℕ) (e : OpenPartialHomeomorph M X) (z u : X)
    (body : Fin W.count → Set M) (re : ∀ j, tsupport (W.realField j) ⊆ body j)
    (im : ∀ j, tsupport (W.imagField j) ⊆ body j)
    (chooseRow : ∀ j, e.symm z ∈ body j → ∃ f : (Row →₀ ℝ) × (Row →₀ ℝ),
      IntegerTableOn P k f ∧ ∃ x ∈ integerActiveLabels f, K.label j = x ∨ K.label j = -x) :
    IntegerVelocityWordsAt K P k e z u := by
  apply integerVelocityWords_of_closed_carriers K P k e z u body re im
  intro j inside
  obtain ⟨f,hf,x,hx,eq | eq⟩ := chooseRow j inside
  · rw [eq]; exact hf.active_subset hx
  · rw [eq]; exact integerPrimaryWords_neg (hf.active_subset hx)

/-- The nonconstant parts in the three exact physical quartic forcing
rows: -(A,A), -(A,B)-(B,A), and -(A,C)-(C,A)-(B,B). Smooth prescribed
data in the second row contributes only at the zero character. -/
theorem quartic_physical_integer_word_tables
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (kc : LiftedWeightCarriers pc Row)
    (P : Finset κ) (e : OpenPartialHomeomorph M X) (z u v : X)
    (A₁ : ∀ d, IntegerVelocityWordsAt ka P 1 e z d) (B₂ : ∀ d, IntegerVelocityWordsAt kb P 2 e z d)
    (C₃ : ∀ d, IntegerVelocityWordsAt kc P 3 e z d) :
    IntegerTableOn P 2 (-physicalGramCoefficients ka ka e z u v) ∧
    IntegerTableOn P 3 (-(physicalGramCoefficients ka kb e z u v + physicalGramCoefficients kb ka e z u v)) ∧
    IntegerTableOn P 4 (-(physicalGramCoefficients ka kc e z u v + physicalGramCoefficients kc ka e z u v +
      physicalGramCoefficients kb kb e z u v)) := by
  have aa := physicalGram_integerTableOn ka ka P 1 1 e z u v (A₁ u) (A₁ v)
  have ab := physicalGram_integerTableOn ka kb P 1 2 e z u v (A₁ u) (B₂ v)
  have ba := physicalGram_integerTableOn kb ka P 2 1 e z u v (B₂ u) (A₁ v)
  have ac := physicalGram_integerTableOn ka kc P 1 3 e z u v (A₁ u) (C₃ v)
  have ca := physicalGram_integerTableOn kc ka P 3 1 e z u v (C₃ u) (A₁ v)
  have bb := physicalGram_integerTableOn kb kb P 2 2 e z u v (B₂ u) (B₂ v)
  exact ⟨aa.neg,(ab.add ba).neg,((ac.add ca).add bb).neg⟩

end Physical

/-- An entire open observation patch is allowed by taking a finite union
of material words whose folded coefficient is nonzero somewhere on it.
A zero of the coefficient at the test point does not remove its jets. -/
noncomputable def integerPatchRows {Z : Type*} (P : Finset κ) (k : ℕ) (O : Set Z)
    (f : Z → (Row →₀ ℝ) × (Row →₀ ℝ)) : Finset Row := by
  classical
  exact (integerPrimaryWords P k).filter (fun x ↦ x ≠ 0 ∧
    ∃ z ∈ O, (f z).1 x+(f z).1 (-x) ≠ 0 ∨ (f z).2 x-(f z).2 (-x) ≠ 0)

noncomputable def integerPatchActive {Z : Type*} (P : Finset κ) (k : ℕ) (O : Set Z)
    (f : Z → (Row →₀ ℝ) × (Row →₀ ℝ)) : Finset Row :=
  orientIntegerRows (integerPatchRows P k O f)

theorem integerPatchActive_subset {Z : Type*} (P : Finset κ) (k : ℕ) (O : Set Z)
    (f : Z → (Row →₀ ℝ) × (Row →₀ ℝ)) : integerPatchActive P k O f ⊆ integerPrimaryWords P k := by
  classical
  exact (orientIntegerRows_subset _).trans (Finset.filter_subset _ _)

theorem integerPatchActive_complete {Z : Type*} {P : Finset κ} {k : ℕ} {O : Set Z}
    {f : Z → (Row →₀ ℝ) × (Row →₀ ℝ)} (words : ∀ z ∈ O, IntegerTableOn P k (f z))
    {z : Z} (hz : z ∈ O) {x : Row} (hx : x ≠ 0)
    (present : (f z).1 x+(f z).1 (-x) ≠ 0 ∨ (f z).2 x-(f z).2 (-x) ≠ 0) :
    ∃! y, y ∈ integerPatchActive P k O f ∧ (x = y ∨ x = -y) := by
  classical
  apply orientIntegerRows_complete
  apply Finset.mem_filter.mpr
  refine ⟨?_,hx,z,hz,present⟩
  by_contra no
  have opp : -x ∉ integerPrimaryWords P k := fun yes ↦ no (by simpa using integerPrimaryWords_neg yes)
  obtain ⟨a,b⟩ := words z hz x no
  obtain ⟨c,d⟩ := words z hz (-x) opp
  simp [a,b,c,d] at present

/-- Missing sign classes vanish on the whole patch, including spatial
jets tested at an interior point. Both real quadratures are retained. -/
theorem integerPatchActive_missing_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Finset κ} {k : ℕ} {O : Set E} (openO : IsOpen O)
    {f : E → (Row →₀ ℝ) × (Row →₀ ℝ)} (words : ∀ z ∈ O, IntegerTableOn P k (f z))
    {x : Row} (hx : x ≠ 0) (missing : ∀ y ∈ integerPatchActive P k O f, x ≠ y ∧ x ≠ -y)
    (z : E) (hz : z ∈ O) (d : ℕ) :
    iteratedFDeriv ℝ d (fun w ↦ (f w).1 x+(f w).1 (-x)) z = 0 ∧
    iteratedFDeriv ℝ d (fun w ↦ (f w).2 x-(f w).2 (-x)) z = 0 := by
  have vanishes (w : E) (hw : w ∈ O) : (f w).1 x+(f w).1 (-x) = 0 ∧ (f w).2 x-(f w).2 (-x) = 0 := by
    by_contra no
    have bad : (f w).1 x+(f w).1 (-x) ≠ 0 ∨ (f w).2 x-(f w).2 (-x) ≠ 0 := by
      by_cases cosine : (f w).1 x+(f w).1 (-x) = 0
      · exact Or.inr (fun sine ↦ no ⟨cosine,sine⟩)
      · exact Or.inl cosine
    obtain ⟨y,⟨hy,eq⟩,_⟩ := integerPatchActive_complete words hw hx bad
    exact eq.elim (missing y hy).1 (missing y hy).2
  have left : (fun w ↦ (f w).1 x+(f w).1 (-x)) =ᶠ[nhds z] (fun _ ↦ (0:ℝ)) :=
    Filter.mem_of_superset (openO.mem_nhds hz) (fun w hw ↦ (vanishes w hw).1)
  have right : (fun w ↦ (f w).2 x-(f w).2 (-x)) =ᶠ[nhds z] (fun _ ↦ (0:ℝ)) :=
    Filter.mem_of_superset (openO.mem_nhds hz) (fun w hw ↦ (vanishes w hw).2)
  constructor
  · simpa using (left.iteratedFDeriv ℝ d).eq_of_nhds
  · simpa using (right.iteratedFDeriv ℝ d).eq_of_nhds

/-- The only h-dependent count is the number of primary placement bodies.
A mixed word of degree k costs k copies of its primary-count exponent. -/
theorem integerWords_count_of_overlap (P : Finset κ) (k : ℕ) {h C loss : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (hc : 0 ≤ C) (hl : 0 ≤ loss)
    (overlap : (P.card:ℝ) ≤ C*h^(-loss)) :
    ((integerPrimaryWords P k).card:ℝ) ≤ (1+2*C)^k*h^(-((k:ℝ)*loss)) := by
  have one : 1 ≤ h^(-loss) := by
    simpa using (Real.rpow_le_rpow_of_exponent_ge hh h₁ (show -loss ≤ (0:ℝ) by linarith))
  have linear : 1+2*(P.card:ℝ) ≤ (1+2*C)*h^(-loss) := by linarith only [one,overlap]
  have base : ((integerPrimaryWords P k).card:ℝ) ≤ (1+2*(P.card:ℝ))^k := by
    exact_mod_cast integerPrimaryWords_card P k
  apply (base.trans (pow_le_pow_left₀ (by positivity) linear k)).trans_eq
  rw [mul_pow,← Real.rpow_natCast (h^(-loss)) k,← Real.rpow_mul hh.le]
  congr 2 <;> ring

/-- Pay the actual nonzero labels of an entire local coefficient field
at the integer return. The primary geometry alone supplies the overlap
hypothesis. An active word also has its true support in that primary
set and l¹ norm at most k. -/
theorem integerReturn_forcing_of_primary_overlap {Z : Type*} (P : Finset κ) (degree : ℕ) (O : Set Z)
    (f : Z → (Row →₀ ℝ) × (Row →₀ ℝ)) (u : Row → ℝ)
    {h v C B count loss : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hv : 0 < v) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : 0 ≤ count) (overlap : (P.card:ℝ) ≤ C*h^(-count)) (r : ℕ)
    (raw : ∀ x ∈ integerPatchActive P degree O f, u x ≤ B*h^(-loss)*v^(-3*(r:ℝ)/2)) :
    (∀ x ∈ integerPatchActive P degree O f, x.support ⊆ P ∧ (∑ j ∈ x.support, |(x j : ℝ)|) ≤ (degree:ℝ)) ∧
    (∑ x ∈ integerPatchActive P degree O f, u x) ≤
      ((1+2*C)^degree*B)*h^(-((degree:ℝ)*count+loss))*v^(-3*(r:ℝ)/2) := by
  have sub := integerPatchActive_subset P degree O f
  have countBound : ((integerPatchActive P degree O f).card:ℝ) ≤ ((integerPrimaryWords P degree).card:ℝ) := by
    exact_mod_cast Finset.card_le_card sub
  exact ⟨fun x hx ↦ integerPrimaryWords_support_mass (sub hx),
    integerReturn_active_forcing _ u hh hv hB r
      (countBound.trans (integerWords_count_of_overlap P degree hh h₁ hC hc overlap)) raw⟩


section QuarticBudget
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n

/-- For a finite closed placement family, every slot active in a
sufficiently small chart neighborhood was already counted at the center.
This uses the actual carrying bodies, including their boundaries. -/
theorem exists_primary_patch_at_observation {N : ℕ} {«ι» : Type*} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin N → «ι») (K : Fin N → Set X)
    (closed : ∀ i, IsClosed ((chart (source i)).symm '' K i)) (b : «ι») (z : X) (hz : z ∈ (chart b).target) :
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ∀ w ∈ O,
      activeIntegerPacketModes chart source K b w ⊆ activeIntegerPacketModes chart source K b z := by
  classical
  let body := fun i : Fin N ↦ (chart (source i)).symm '' K i
  let U : Set M := ⋂ i : {i : Fin N // (chart b).symm z ∉ body i}, (body i.1)ᶜ
  have op : IsOpen U := isOpen_iInter_of_finite (fun i ↦ (closed i.1).isOpen_compl)
  have center : (chart b).symm z ∈ U := Set.mem_iInter.mpr (fun i ↦ i.2)
  have near := (chart b).continuousAt_symm hz (op.mem_nhds center)
  obtain ⟨O,into,openO,zO⟩ := mem_nhds_iff.mp near
  refine ⟨O,openO,zO,?_⟩
  intro w hw j active
  have atW : (chart b).symm w ∈ body j := (Finset.mem_filter.mp active).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_contra absent
  have nearW : (chart b).symm w ∈ U := into hw
  exact (Set.mem_iInter.mp nearW ⟨j,absent⟩) atW

/-- These are the oscillatory coefficient tables in C's physical forcing
identity in increasing order of the three nonlinear weights. -/
def integerQuarticForcingTable {A B C : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (kc : LiftedWeightCarriers pc Row)
    (e : OpenPartialHomeomorph M X) (u v z : X) : Fin 3 → (Row →₀ ℝ) × (Row →₀ ℝ)
  | 0 => -physicalGramCoefficients ka ka e z u v
  | 1 => -(physicalGramCoefficients ka kb e z u v + physicalGramCoefficients kb ka e z u v)
  | 2 => -(physicalGramCoefficients ka kc e z u v + physicalGramCoefficients kc ka e z u v +
      physicalGramCoefficients kb kb e z u v)

/-- A lower weight uses a character of its actual forcing on the
observation neighborhood. The source may vanish at the particular point
where the placed return is differentiated. The index refers to the same
position that supplies the next full real and imaginary velocities. -/
def PhysicalReturnUsesSource {W : QuarticWeight n M} {tab : WeightCarrierTable W}
    (K : LiftedWeightCarriers tab Row) (e : OpenPartialHomeomorph M X) (O : Set X)
    (f : X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)) : Prop :=
  ∀ z ∈ O, ∀ j, e.symm z ∈ tsupport (W.realField j) ∪ tsupport (W.imagField j) →
    K.label j = 0 ∨ ∃ w ∈ O, ∃ u v : X,
      (f u v w).1 (K.label j)+(f u v w).1 (-K.label j) ≠ 0 ∨
      (f u v w).2 (K.label j)-(f u v w).2 (-K.label j) ≠ 0

private theorem returned_velocity_word {W : QuarticWeight n M} {tab : WeightCarrierTable W}
    (K : LiftedWeightCarriers tab Row) (P : Finset κ) (k : ℕ) (e : OpenPartialHomeomorph M X) (O : Set X)
    (f : X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)) (uses : PhysicalReturnUsesSource K e O f)
    (support : ∀ w ∈ O, ∀ u v, IntegerTableOn P k (f u v w)) :
    ∀ z ∈ O, ∀ u, IntegerVelocityWordsAt K P k e z u := by
  intro z hz u
  apply integerVelocityWords_of_closed_carriers K P k e z u
    (fun j ↦ tsupport (W.realField j) ∪ tsupport (W.imagField j))
    (fun _ ↦ Set.subset_union_left) (fun _ ↦ Set.subset_union_right)
  intro j active
  rcases uses z hz j active with zero | ⟨w,hw,a,b,amp⟩
  · rw [zero]; exact integerPrimaryWords_zero_mem P k
  · by_contra outside
    have opp : -K.label j ∉ integerPrimaryWords P k :=
      fun yes ↦ outside (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p,q⟩ := support w hw a b _ outside
    obtain ⟨p',q'⟩ := support w hw a b _ opp
    simp [p,q,p',q'] at amp

/-- Start at the actual partition overlap at the chart center. Use the
already constructed weight-one Gram to price weight two, and the two
ordered weight-one/weight-two Grams to price weight three. Only the
actual label choices of the two returns are needed. -/
theorem quartic_velocity_words_of_physical_returns
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (kc : LiftedWeightCarriers pc Row)
    {«ι» : Type*} (chart : «ι» → OpenPartialHomeomorph M X) (source : Fin A.count → «ι») (body : Fin A.count → Set X)
    (primary : Fin A.count → κ) (b : «ι») (center : X) (O : Set X)
    (near : ∀ w ∈ O, activeIntegerPacketModes chart source body b w ⊆ activeIntegerPacketModes chart source body b center)
    (realBody : ∀ j, tsupport (A.realField j) ⊆ (chart (source j)).symm '' body j)
    (imagBody : ∀ j, tsupport (A.imagField j) ⊆ (chart (source j)).symm '' body j)
    (label : ∀ j, ka.label j = Finsupp.single (primary j) 1 ∨ ka.label j = Finsupp.single (primary j) (-1))
    (second : PhysicalReturnUsesSource kb (chart b) O (fun u v z ↦ -physicalGramCoefficients ka ka (chart b) z u v))
    (third : PhysicalReturnUsesSource kc (chart b) O (fun u v z ↦
      -(physicalGramCoefficients ka kb (chart b) z u v+physicalGramCoefficients kb ka (chart b) z u v))) :
    let P := integerObservedPrimaries chart source body primary b center
    (∀ z ∈ O, ∀ d, IntegerVelocityWordsAt ka P 1 (chart b) z d) ∧
    (∀ z ∈ O, ∀ d, IntegerVelocityWordsAt kb P 2 (chart b) z d) ∧
    (∀ z ∈ O, ∀ d, IntegerVelocityWordsAt kc P 3 (chart b) z d) := by
  classical
  intro P
  have first (z : X) (hz : z ∈ O) (u : X) : IntegerVelocityWordsAt ka P 1 (chart b) z u := by
    apply integerVelocityWords_of_closed_carriers ka P 1 (chart b) z u _ realBody imagBody
    intro j inside
    have active : j ∈ activeIntegerPacketModes chart source body b z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩
    have index : primary j ∈ P := Finset.mem_image.mpr ⟨j,near z hz active,rfl⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2 (Or.inr ⟨primary j,index,label j⟩))
  have two := returned_velocity_word kb P 2 (chart b) O _ second (fun w hw u v ↦
    (physicalGram_integerTableOn ka ka P 1 1 (chart b) w u v (first w hw u) (first w hw v)).neg)
  refine ⟨first,two,returned_velocity_word kc P 3 (chart b) O _ third ?_⟩
  intro w hw u v
  exact ((physicalGram_integerTableOn ka kb P 1 2 (chart b) w u v (first w hw u) (two w hw v)).add
    (physicalGram_integerTableOn kb ka P 2 1 (chart b) w u v (two w hw u) (first w hw v))).neg

/-- For each nonlinear weight the same physical table provides coverage,
the support bound, the l¹≤4 bound and the active-forcing payment. -/
theorem quartic_integerReturn_active_forcing
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (kc : LiftedWeightCarriers pc Row)
    (P : Finset κ) (O : Set X) (e : OpenPartialHomeomorph M X) (u v : X) (i : Fin 3)
    (primary : ∀ z ∈ O, ∀ d, IntegerVelocityWordsAt ka P 1 e z d)
    (second : ∀ z ∈ O, ∀ d, IntegerVelocityWordsAt kb P 2 e z d)
    (third : ∀ z ∈ O, ∀ d, IntegerVelocityWordsAt kc P 3 e z d)
    (fee : Row → ℝ) {h scale overlapPrice rawPrice count loss : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (hv : 0 < scale) (ho : 0 ≤ overlapPrice) (hb : 0 ≤ rawPrice) (hc : 0 ≤ count)
    (overlap : (P.card:ℝ) ≤ overlapPrice*h^(-count)) (r : ℕ) :
    let degree := i.val+2
    let table := fun z ↦ integerQuarticForcingTable ka kb kc e u v z i
    let labels := integerPatchActive P degree O table
    (∀ x ∈ labels, fee x ≤ rawPrice*h^(-loss)*scale^(-3*(r:ℝ)/2)) →
    (∀ z ∈ O, ∀ x : Row, x ≠ 0 →
      (table z).1 x+(table z).1 (-x) ≠ 0 ∨ (table z).2 x-(table z).2 (-x) ≠ 0 →
      ∃! y, y ∈ labels ∧ (x = y ∨ x = -y)) ∧
    (∀ x ∈ labels, x.support ⊆ P ∧ (∑ j ∈ x.support, |(x j : ℝ)|) ≤ 4) ∧
    (∑ x ∈ labels, fee x) ≤ ((1+2*overlapPrice)^degree*rawPrice)*
      h^(-((degree:ℝ)*count+loss))*scale^(-3*(r:ℝ)/2) := by
  intro degree table labels raw
  have support (z : X) (hz : z ∈ O) : IntegerTableOn P degree (table z) := by
    have hrow := quartic_physical_integer_word_tables ka kb kc P e z u v (primary z hz) (second z hz) (third z hz)
    fin_cases i
    · exact hrow.1
    · exact hrow.2.1
    · exact hrow.2.2
  have book := integerReturn_forcing_of_primary_overlap P degree O table fee hh h₁ hv ho hb hc overlap r raw
  refine ⟨fun z hz x hzero hvalue ↦ integerPatchActive_complete support hz hzero hvalue,?_,book.2⟩
  intro x hx
  have hdeg : degree ≤ 4 := by dsimp [degree]; omega
  exact ⟨(book.1 x hx).1,(book.1 x hx).2.trans (by exact_mod_cast hdeg)⟩

/-- Elect an open patch and count only the primary bodies meeting its
center. The later lower-weight returns use their own true forcing
characters. Every surviving character of the selected quartic source
then has a unique paid representative, including its full spatial germ. -/
theorem exists_quartic_active_patch_price {A : QuarticWeight n M} {pa : WeightCarrierTable A}
    (ka : LiftedWeightCarriers pa Row) {«ι» : Type*} (chart : «ι» → OpenPartialHomeomorph M X)
    (source : Fin A.count → «ι») (body : Fin A.count → Set X) (primary : Fin A.count → κ)
    (b : «ι») (z : X) (hz : z ∈ (chart b).target) (closed : ∀ j, IsClosed ((chart (source j)).symm '' body j))
    (realBody : ∀ j, tsupport (A.realField j) ⊆ (chart (source j)).symm '' body j)
    (imagBody : ∀ j, tsupport (A.imagField j) ⊆ (chart (source j)).symm '' body j)
    (label : ∀ j, ka.label j = Finsupp.single (primary j) 1 ∨ ka.label j = Finsupp.single (primary j) (-1))
    {h scale «D» overlap loss : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hv : 0 < scale) (hD : 0 ≤ «D») (ho : 0 ≤ overlap)
    (many : ((activeIntegerPacketModes chart source body b z).card:ℝ) ≤ «D»*h^(-overlap)) :
    let P := integerObservedPrimaries chart source body primary b z
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ∀ (B C : QuarticWeight n M) (pb : WeightCarrierTable B) (pc : WeightCarrierTable C)
        (kb : LiftedWeightCarriers pb Row) (kc : LiftedWeightCarriers pc Row),
      PhysicalReturnUsesSource kb (chart b) O (fun u v w ↦ -physicalGramCoefficients ka ka (chart b) w u v) →
      PhysicalReturnUsesSource kc (chart b) O (fun u v w ↦
        -(physicalGramCoefficients ka kb (chart b) w u v+physicalGramCoefficients kb ka (chart b) w u v)) →
      ∀ (i : Fin 3) (u v : X) (r : ℕ) (B₀ : ℝ), 0 ≤ B₀ →
      let degree := i.val+2
      let table := fun w ↦ integerQuarticForcingTable ka kb kc (chart b) u v w i
      let labels := integerPatchActive P degree O table
      (∀ w ∈ O, ∀ x : Row, x ≠ 0 →
        (table w).1 x+(table w).1 (-x) ≠ 0 ∨ (table w).2 x-(table w).2 (-x) ≠ 0 →
        ∃! y, y ∈ labels ∧ (x = y ∨ x = -y)) ∧
      (∀ x ∈ labels, x.support ⊆ P ∧ (∑ j ∈ x.support, |(x j : ℝ)|) ≤ 4) ∧
      ∀ fee : Row → ℝ, (∀ x ∈ labels, fee x ≤ B₀*h^(-loss)*scale^(-3*(r:ℝ)/2)) →
        (∑ x ∈ labels, fee x) ≤ ((1+2*«D»)^degree*B₀)*h^(-((degree:ℝ)*overlap+loss))*scale^(-3*(r:ℝ)/2) := by
  intro P
  obtain ⟨O,openO,center,patch⟩ := exists_primary_patch_at_observation chart source body closed b z hz
  refine ⟨O,openO,center,?_⟩
  intro B C pb pc kb kc Bsrc Csrc i u v r B₀ hB degree table labels
  obtain ⟨w₁,w₂,w₃⟩ := quartic_velocity_words_of_physical_returns ka kb kc chart source body primary b z O
    patch realBody imagBody label Bsrc Csrc
  have count : (P.card:ℝ) ≤ «D»*h^(-overlap) :=
    (show (P.card:ℝ) ≤ ((activeIntegerPacketModes chart source body b z).card:ℝ) by
      exact_mod_cast integerObservedPrimaries_card chart source body primary b z).trans many
  have book (fee : Row → ℝ) := quartic_integerReturn_active_forcing ka kb kc P O (chart b) u v i w₁ w₂ w₃
    fee (loss := loss) hh h₁ hv hD hB ho count r
  have zero := book (fun _ ↦ 0) (fun _ _ ↦ by positivity)
  exact ⟨zero.1,zero.2.1,fun fee raw ↦ (book fee raw).2.2⟩

end QuarticBudget

#print axioms integerPrimaryWords_support_mass
#print axioms integerPrimaryVelocity_of_placements
#print axioms quartic_physical_integer_word_tables
#print axioms integerPatchActive_complete
#print axioms integerPatchActive_missing_jet
#print axioms integerReturn_forcing_of_primary_overlap
#print axioms exists_primary_patch_at_observation
#print axioms quartic_velocity_words_of_physical_returns
#print axioms quartic_integerReturn_active_forcing
#print axioms exists_quartic_active_patch_price

end CriticalEmbedding.Convergence
end
