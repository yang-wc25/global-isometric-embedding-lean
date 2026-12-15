import CriticalEmbedding.Feedback.TerminalCubicSupport
import CriticalEmbedding.Feedback.FourthLattice

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

section RadialFreshSupport
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "FRow" => (Key →₀ ℤ)

private theorem radial_absent_old (A : Weight) (j : ℕ)
    (old : ∀ a, A.label a (.inr j) = 0) (B : Set M) :
    (.inr j : Key) ∉ A.occupiedLetters B := by
  intro h
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
  exact Finsupp.mem_support_iff.mp ha (old a)

/-- The two old return windows may enlarge support, but cannot borrow a
coordinate of the fresh register, even when other coordinates cancel. -/
theorem radial_old_letters {I : Type*} (U V Z : Weight)
    (primary : U.label = sampledPrimaryLabel) (room w₂ w₃ : I → Set M)
    (second : V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (j : ℕ) :
    (∀ a, U.label a (.inr j) = 0) ∧ (∀ a, V.label a (.inr j) = 0) ∧
      (∀ a, Z.label a (.inr j) = 0) := by
  have hu (a) : U.label a (.inr j) = 0 := by simp [primary,sampledPrimaryLabel,Finsupp.single_apply]
  have hv (a) : V.label a (.inr j) = 0 := by
    obtain ⟨c,sub,_⟩ := second a
    by_contra ne
    exact radial_absent_old U j hu (room c) (sub (Finsupp.mem_support_iff.mpr ne))
  refine ⟨hu,hv,?_⟩
  intro a
  obtain ⟨c,sub,_⟩ := third a
  by_contra ne
  exact (Finset.mem_union.mp (sub (Finsupp.mem_support_iff.mpr ne))).elim
    (radial_absent_old U j hu (room c)) (radial_absent_old V j hv (room c))

private theorem radial_coordinate_gram (live : Site) (A «D» : Weight) (j : ℕ)
    {a d : ℤ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (left : ∀ i, |A.label i (.inr j)| ≤ a) (right : ∀ i, |«D».label i (.inr j)| ≤ d)
    (b : L) (z u v : X) (l : FRow) (miss : a + d < |l (.inr j)|) :
    let k := fun T : Weight ↦ T.carriers (live.phase b) (live.wavelength b)
    let g := physicalGramCoefficients (k A) (k «D») (live.chart b) z u v
    g.1 l = 0 ∧ g.2 l = 0 := by
  intro k g
  have bound (T : Weight) (p : ℤ) (hp : 0 ≤ p) (ht : ∀ i, |T.label i (.inr j)| ≤ p)
      (i : Option (Fin T.weight.count)) : |(k T).slotLabel i (.inr j)| ≤ p := by
    cases i with
    | none => change |(0:ℤ)| ≤ p; rwa [abs_zero]
    | some i => exact ht i
  refine physicalGram_zero_of_no_resonance (k A) (k «D») (live.chart b) z u v l ?_
  intro i t _ _
  have cap := add_le_add (bound A a ha left i) (bound «D» d hd right t)
  constructor
  · intro he
    rw [he,Finsupp.sub_apply] at miss
    rw [sub_eq_add_neg] at miss
    have rightNeg : |(k A).slotLabel i (.inr j)| + |-((k «D»).slotLabel t (.inr j))| ≤ a + d := by
      rw [abs_neg]; exact cap
    exact miss.not_ge ((abs_add_le _ _).trans rightNeg)
  · intro he
    rw [he,Finsupp.add_apply] at miss
    exact miss.not_ge ((abs_add_le _ _).trans cap)

private theorem radial_mixed_letter (live : Site) (U W : Weight) (j : ℕ)
    (old : ∀ i, |U.label i (.inr j)| ≤ 0) (newer : ∀ i, |W.label i (.inr j)| ≤ 1)
    (b : L) (p : Finset Key) (O : Set X) (l : FRow)
    (hit : l ∈ selectedReturnWordSet p 3 O (live.forcing U W U 1 b)) :
    |l (.inr j)| ≤ 1 := by
  by_contra! bad
  obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec hit
  let k := fun A : Weight ↦ A.carriers (live.phase b) (live.wavelength b)
  let g := fun A «D» ↦ physicalGramCoefficients (k A) (k «D») (live.chart b) z u v
  have gone (m : FRow) (hm : 1 < |m (.inr j)|) :
      (g U W).1 m = 0 ∧ (g U W).2 m = 0 ∧ (g W U).1 m = 0 ∧ (g W U).2 m = 0 := by
    have a := radial_coordinate_gram live U W j le_rfl zero_le_one old newer b z u v m
      (by simpa only [zero_add] using hm)
    exact ⟨a.1,a.2,radial_coordinate_gram live W U j zero_le_one le_rfl newer old b z u v m
      (by simpa only [add_zero] using hm)⟩
  obtain ⟨r,s,t,w⟩ := gone l bad
  obtain ⟨r',s',t',w'⟩ := gone (-l) (by simpa only [Finsupp.neg_apply,abs_neg] using bad)
  change foldedIntegerSource (-(g U W + g W U)) l ≠ 0 at active
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [r,s,t,w,r',s',t',w'] at present

private theorem radial_appended_coord (A «D» : Weight) (j : ℕ)
    (left : ∀ i, A.label i (.inr j) = 0) (right : ∀ i, |«D».label i (.inr j)| ≤ 1) :
    ∀ i, |(A.appendModes «D»).label i (.inr j)| ≤ 1 := by
  intro i
  let J := Fin A.weight.count ⊕ Fin «D».weight.count
  change |Sum.elim A.label «D».label ((Fintype.equivFin J).symm i) (.inr j)| ≤ 1
  cases (Fintype.equivFin J).symm i with
  | inl a => change |A.label a (.inr j)| ≤ 1; rw [left,abs_zero]; exact zero_le_one
  | inr a => exact right a

private theorem radial_quadratic_slot (V W : Weight) (j : ℕ)
    (old : ∀ i, V.label i (.inr j) = 0) (fresh : W.label = secondaryRegisterLabel) :
    ∀ i, (V.appendModes W).label i (.inr j) = 0 ∨
      (V.appendModes W).label i = Finsupp.single (.inr j) 1 := by
  intro i
  let J := Fin V.weight.count ⊕ Fin W.weight.count
  let row := Sum.elim V.label W.label
  change row ((Fintype.equivFin J).symm i) (.inr j) = 0 ∨
    row ((Fintype.equivFin J).symm i) = Finsupp.single (.inr j) 1
  cases (Fintype.equivFin J).symm i with
  | inl a => exact Or.inl (old a)
  | inr a =>
    change W.label a (.inr j) = 0 ∨ W.label a = Finsupp.single (.inr j) 1
    rw [fresh]
    by_cases h : a.val = j
    · exact Or.inr (by simp [secondaryRegisterLabel,h])
    · exact Or.inl (by simp [secondaryRegisterLabel,Finsupp.single_apply,h,Ne.symm h])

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
private theorem radial_fourth_coord (live : Site) (U T R : Weight) (j : ℕ)
    (old : ∀ i, U.label i (.inr j) = 0)
    (second : ∀ i, T.label i (.inr j) = 0 ∨ T.label i = Finsupp.single (.inr j) 1)
    (third : ∀ i, |R.label i (.inr j)| ≤ 1)
    (b : L) (z u v : X) (l : FRow)
    (active : foldedIntegerSource (live.forcing U T R 2 b u v z) l ≠ 0) :
    |l (.inr j)| ≤ 1 ∨ l = Finsupp.single (.inr j) 2 ∨ l = -Finsupp.single (.inr j) 2 := by
  by_cases small : |l (.inr j)| ≤ 1
  · exact Or.inl small
  right
  by_contra absent
  have bad : 1 < |l (.inr j)| := lt_of_not_ge small
  let k := fun A : Weight ↦ A.carriers (live.phase b) (live.wavelength b)
  let g := fun A «D» ↦ physicalGramCoefficients (k A) (k «D») (live.chart b) z u v
  have one (i) : |U.label i (.inr j)| ≤ 0 := by simp [old]
  have perSlot (i : Option (Fin T.weight.count)) :
      (k T).slotLabel i (.inr j) = 0 ∨ (k T).slotLabel i = Finsupp.single (.inr j) 1 := by
    cases i with
    | none => exact Or.inl rfl
    | some a => exact second a
  have gone (m : FRow) (hm : 1 < |m (.inr j)|) (other : m ≠ Finsupp.single (.inr j) 2) :
      (g U R).1 m = 0 ∧ (g U R).2 m = 0 ∧ (g R U).1 m = 0 ∧
        (g R U).2 m = 0 ∧ (g T T).1 m = 0 ∧ (g T T).2 m = 0 := by
    have a := radial_coordinate_gram live U R j le_rfl zero_le_one one third b z u v m
      (by simpa only [zero_add] using hm)
    have d := radial_coordinate_gram live R U j zero_le_one le_rfl third one b z u v m
      (by simpa only [add_zero] using hm)
    refine ⟨a.1,a.2,d.1,d.2,physicalGram_zero_of_no_resonance (k T) (k T) (live.chart b) z u v m ?_⟩
    intro i s _ _
    exact radial_fresh_pair _ _ m j (perSlot i) (perSlot s) hm other
  obtain ⟨a,c,d,f,p,q⟩ := gone l bad (fun eq ↦ absent (Or.inl eq))
  obtain ⟨a',c',d',f',p',q'⟩ := gone (-l)
    (by simpa only [Finsupp.neg_apply,abs_neg] using bad)
    (fun eq ↦ absent (Or.inr (by simpa only [neg_neg] using congrArg Neg.neg eq)))
  change foldedIntegerSource (-(g U R + g R U + g T T)) l ≠ 0 at active
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [a,c,d,f,p,q,a',c',d',f',p',q'] at present

variable {I : Type*} (live : Site) (U V Z W C : Weight)
    (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (quadratic : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b))
    (cubic : Z.hasLetterOrder 3)
    (mixed : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      C.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b))
    (room w₂ w₃ : I → Set M)
    (second : V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (uses : live.uses C (live.forcing U W U 1))

include primary fresh quadratic cubic mixed second third uses in
/-- At the very point where the folded coefficient is read, every fresh
coordinate comes from a live W field. Hence absence there forces exact
vanishing, not just vanishing total charge after summation. -/
theorem radial_fourth_fresh_reading (b : L) (z u v : X) (l : FRow)
    (active : foldedIntegerSource
      (live.forcing U (V.appendModes W) (Z.appendModes C) 2 b u v z) l ≠ 0) :
    ∀ j : ℕ, l (.inr j) ≠ 0 →
      (l (.inr j) = -1 ∨ l (.inr j) = 1 ∨ l = Finsupp.single (.inr j) 2 ∨ l = -Finsupp.single (.inr j) 2) ∧
      ∃ a : Fin W.weight.count, a.val = j ∧
        (live.chart b).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) := by
  let B := {(live.chart b).symm z}
  let p := occupiedFeedbackPalette U (V.appendModes W) (Z.appendModes C) 2 B
  have first : U.hasLetterOrder 1 := by
    intro i
    rw [primary]
    let a : Key := .inl i.val
    exact ⟨{a},integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
      (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))⟩
  have ordV : V.hasLetterOrder 2 := by
    intro i
    obtain ⟨_,P,_,hit⟩ := quadratic i
    exact ⟨P,(Finset.mem_filter.mp (orientIntegerRows_subset _ hit)).1⟩
  have ordW : W.hasLetterOrder 2 := by
    intro i
    rw [fresh]
    let a : Key := .inr i.val
    have one : secondaryRegisterLabel i ∈ integerPrimaryWords {a} 1 :=
      integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
        (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))
    refine ⟨{a},?_⟩
    simpa only [add_zero] using integerPrimaryWords_add one (integerPrimaryWords_zero_mem {a} 1)
  have ordC : C.hasLetterOrder 3 := by
    intro i
    obtain ⟨_,P,_,hit⟩ := mixed i
    exact ⟨P,(Finset.mem_filter.mp (orientIntegerRows_subset _ hit)).1⟩
  have appendOrder (A B : Weight) (k : ℕ)
      (ha : A.hasLetterOrder k) (hb : B.hasLetterOrder k) :
      (A.appendModes B).hasLetterOrder k := by
    intro i
    let J := Fin A.weight.count ⊕ Fin B.weight.count
    change ∃ P : Finset Key,
      Sum.elim A.label B.label ((Fintype.equivFin J).symm i) ∈ integerPrimaryWords P k
    cases (Fintype.equivFin J).symm i with
    | inl l => exact ha l
    | inr l => exact hb l
  have table := occupied_integer_feedback live U (V.appendModes W) (Z.appendModes C) 2 first
    (fun _ ↦ appendOrder V W 2 ordV ordW)
    (fun _ ↦ appendOrder Z C 3 cubic ordC) B b z u v (Set.mem_singleton _)
  have word : l ∈ integerPrimaryWords p 4 := by
    by_contra absent
    have opp : -l ∉ integerPrimaryWords p 4 :=
      fun yes ↦ absent (by simpa only [neg_neg] using integerPrimaryWords_neg yes)
    obtain ⟨p₁,q₁⟩ := table l absent
    obtain ⟨p₂,q₂⟩ := table (-l) opp
    have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
    simp [p₁,p₂,q₁,q₂] at present
  intro j nonzero
  obtain ⟨hu,hv,hz⟩ := radial_old_letters U V Z primary room w₂ w₃ second third j
  have hw (a) : |W.label a (.inr j)| ≤ 1 := by
    rw [fresh]
    by_cases eq : a.val = j
    · simp [secondaryRegisterLabel,Finsupp.single_apply,eq]
    · simp [secondaryRegisterLabel,Finsupp.single_apply,eq,Ne.symm eq]
  have hc (a) : |C.label a (.inr j)| ≤ 1 := by
    obtain ⟨o,pal,O,h⟩ := mixed a
    exact radial_mixed_letter live U W j (fun i ↦ by simp [hu]) hw o pal O _ h
  have cap := radial_fourth_coord live U (V.appendModes W) (Z.appendModes C) j hu
    (radial_quadratic_slot V W j hv fresh) (radial_appended_coord Z C j hz hc) b z u v l active
  constructor
  · rcases cap with low | pureRow
    · obtain ⟨lower,upper⟩ := abs_le.mp low
      have cases₁ : l (.inr j) = -1 ∨ l (.inr j) = 1 := by omega
      exact cases₁.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    · exact Or.inr (Or.inr pureRow)
  have mem : (.inr j : Key) ∈ p :=
    (integerPrimaryWords_support_mass word).1 (Finsupp.mem_support_iff.mpr nonzero)
  have right := (Finset.mem_union.mp (radial_fourth_palette_pullback live U V Z W C
    primary fresh room w₂ w₃ second third uses B mem)).resolve_left (radial_absent_old U j hu _)
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp right
  obtain ⟨_,x,hx,hit⟩ := Finset.mem_filter.mp ha
  have hxa : x = (live.chart b).symm z := Set.mem_singleton_iff.mp hx
  subst x
  refine ⟨a,?_,hit⟩
  rw [fresh] at letter
  by_contra ne
  exact Finsupp.mem_support_iff.mp letter (by simp [secondaryRegisterLabel,Finsupp.single_apply,ne,Ne.symm ne])

#print axioms radial_fourth_fresh_reading

/-- Use the coordinate box 3d/h^β of the masked source, not the smaller
ball in the unmasked estimate. The period parameter 4 gives 2√4 ≥ 3.
The ambient dimension n and all physical labels are unchanged. -/
private theorem radial_box_separates {h₀ β : ℝ} (hp : 0 < h₀) (small : h₀ ≤ 1)
    (hn : 0 ≤ β) (d : Pos) (step : Pos) (spacing : (step:ℝ) = d.val*h₀^β)
    {a b : Fin n → ℤ} (z : X)
    (left : ∀ j, |(z - physicalLatticeSite (step:ℝ) a) j| ≤ d.val*(3/h₀^β))
    (right : ∀ j, |(z - physicalLatticeSite (step:ℝ) b) j| ≤ d.val*(3/h₀^β))
    (same : fourthLatticeResidue (fourthLatticePeriod_spec 4 hp small hn).1 (-a) =
      fourthLatticeResidue (fourthLatticePeriod_spec 4 hp small hn).1 (-b)) : a = b := by
  let R := d.val*(3/h₀^β)
  have close (i : Fin n → ℤ) (hit : ∀ j, |(z - physicalLatticeSite (step:ℝ) i) j| ≤ R) :=
    primaryGrid_coordinate_bound (0:X) z step (-i) (R:=R/(step:ℝ)) (by
      intro k
      rw [←physicalLatticeSite_original step i]
      calc
        _ ≤ R := hit k
        _ = (step:ℝ)*(R/(step:ℝ)) := by field_simp [step.property.ne'])
  have gap : 2*(R/(step:ℝ)) < (fourthLatticePeriod 4 h₀ β : ℝ) := by
    have larger := (fourthLatticePeriod_spec 4 hp small hn).2.1 d.val d.property
    have sq : Real.sqrt ((4:ℕ):ℝ) = 2 := by
      rw [show ((4:ℕ):ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [sq,←spacing] at larger
    refine lt_of_le_of_lt ?_ larger
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ step.property.le) (by norm_num)
    have pos : 0 < h₀^β := Real.rpow_pos_of_pos hp _
    calc
      R ≤ d.val*(4/h₀^β) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by norm_num) pos.le) d.property.le
      _ = 2*(d.val*(2/h₀^β)) := by ring
  exact neg_injective (fourth_residue_separates _ same _ (close a left) (close b right) gap)

include primary fresh quadratic cubic mixed second third uses in
/-- Each installed fourth row has a common point for all its fresh
letters. At that point, the compressed key used for local representative
counting is injective on the fresh support. In particular this conclusion
does not require an injective key on the full (much larger) lattice. -/
theorem radialFourthGrid_fresh_injective {Room : Type*}
    (owner : Fin W.weight.count → Room) (chartAt : Room → M → X)
    (sheet angle : Fin W.weight.count → ℕ) (idx : Fin W.weight.count → Fin n → ℤ)
    (address : Function.Injective (fun a ↦ (owner a,sheet a,angle a,-(idx a))))
    (β : ℝ) (hn : 0 ≤ β) (d step : Pos) (spacing : (step:ℝ) = d.val*live.amplitude^β)
    (located : ∀ a x, x ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) →
      ∀ j, |(chartAt (owner a) x - physicalLatticeSite (step:ℝ) (idx a)) j| ≤
        d.val*(3/live.amplitude^β)) (w : ℝ) :
    let G := radialFourthGrid live U V Z W C primary fresh quadratic cubic mixed
    let pos := (fourthLatticePeriod_spec 4 live.positive live.small hn).1
    let key := fun a ↦ (owner a,sheet a,angle a,fourthSpatialKey pos w
      (physicalLatticeSite (step:ℝ) (idx a)) (-(idx a)))
    ∀ t : Fin G.count,
      let c := mixedGridCell G.labels t
      let l := mixedGridLabel G.labels t
      (∃ z ∈ G.body c, ∀ j : ℕ, l (.inr j) ≠ 0 →
        (l (.inr j) = -1 ∨ l (.inr j) = 1 ∨ l = Finsupp.single (.inr j) 2 ∨ l = -Finsupp.single (.inr j) 2) ∧
        ∃ a : Fin W.weight.count, a.val = j ∧
          (live.chart (G.origin c)).symm z ∈
            tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)) ∧
      Set.InjOn key {a : Fin W.weight.count | l (.inr a.val) ≠ 0} := by
  intro G pos key t c l
  have selected : l ∈ selectedReturnWordSet (G.palette c) 4 (G.body c)
      (live.forcing U (V.appendModes W) (Z.appendModes C) 2 (G.origin c)) :=
    (mixedGridIndex G.labels t).2.property
  obtain ⟨_,_,_,z,hz,u,v,active⟩ := selectedReturnWordSet_spec selected
  have read := radial_fourth_fresh_reading live U V Z W C primary fresh quadratic cubic mixed
    room w₂ w₃ second third uses (G.origin c) z u v l active
  refine ⟨⟨z,hz,read⟩,?_⟩
  let x := (live.chart (G.origin c)).symm z
  have atPoint (a : Fin W.weight.count) (ha : l (.inr a.val) ≠ 0) :
      x ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) := by
    obtain ⟨b,eq,hit⟩ := (read a.val ha).2
    have e : b = a := Fin.ext eq
    subst b
    exact hit
  intro a ha b hb eq
  dsimp only [key] at eq
  obtain ⟨same,rest⟩ := Prod.mk.inj eq
  obtain ⟨sheets,tail⟩ := Prod.mk.inj rest
  obtain ⟨angles,spatial⟩ := Prod.mk.inj tail
  have right := located b x (atPoint b hb)
  rw [←same] at right
  have eqIdx := radial_box_separates live.positive live.small hn d step spacing
    (a:=idx a) (b:=idx b) (chartAt (owner a) x) (located a x (atPoint a ha)) right
    (congrArg Prod.fst spatial)
  exact address (Prod.ext same (Prod.ext sheets (Prod.ext angles (congrArg Neg.neg eqIdx))))

#print axioms radialFourthGrid_fresh_injective
end RadialFreshSupport

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
