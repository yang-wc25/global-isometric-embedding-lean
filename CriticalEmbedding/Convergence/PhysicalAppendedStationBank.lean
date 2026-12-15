import CriticalEmbedding.Convergence.PhysicalAppendedPreflight

/-! Original raw cells on the periodic image. The output site count is
not a cardinality cast of a different register.  The station and point
are read through the same finite address that was actually charged. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
namespace MeasuredCluster
local notation "Pos" => {t : ℝ // 0 < t}
open CriticalEmbedding.Correction.IntegerCarriers


variable {n B : ℕ} {I : Type*} [Fintype I] {count : I → ℕ}
    (window : I → Set (CriticalEmbedding.E n)) (cw : ∀ i, IsCompact (window i))
    (step : {s : ℝ // 0 < s})
    (sheets : I → ℕ) (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) ×
      ↥(physicalLatticeSites (window i) (cw i) step)) (pos : 0 < B) (w : ℝ)

def stationName (x : Σ i, Fin (count i)) :=
  let i := x.1
  let address := idx i x.2
  (i,address.1.val,fourthSpatialKey pos w
      (physicalLatticeSite (step:ℝ) address.2.val) (-address.2.val))

/-- There is a station exactly when at least one fine point names it.
The count is independent of any proposed quadrature rule. -/
abbrev liveStations := ↥(Set.range (stationName window cw step sheets idx pos w))

def stationAt (i : I) (t : Fin (count i)) : liveStations window cw step sheets idx pos w :=
  ⟨stationName window cw step sheets idx pos w ⟨i,t⟩,⟨⟨i,t⟩,rfl⟩⟩

theorem station_nomination :
    Finite (liveStations window cw step sheets idx pos w) ∧
    (∀ q : liveStations window cw step sheets idx pos w,
      ∃ i, ∃ t, stationAt window cw step sheets idx pos w i t = q) ∧
    ∀ i t j u, stationAt window cw step sheets idx pos w i t =
      stationAt window cw step sheets idx pos w j u ↔
      stationName window cw step sheets idx pos w ⟨i,t⟩ =
        stationName window cw step sheets idx pos w ⟨j,u⟩ := by
  refine ⟨inferInstance,?_,?_⟩
  · rintro ⟨_,⟨⟨i,t⟩,rfl⟩⟩
    exact ⟨i,t,rfl⟩
  · intro i t j u
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
#print axioms station_nomination


section Incident
variable [DecidableEq I]

/-- Here a letter is a position of the actual moment rule, not a
site.  The same station may occur at several fine positions. -/
def stationLetter (rank : I → ℕ) (x : Σ i, Fin (count i) × Fin (rank i)) :
    Σ q : liveStations window cw step sheets idx pos w, Fin (rank q.val.1) :=
  ⟨stationAt window cw step sheets idx pos w x.1 x.2.1, x.2.2⟩

/-- Count the *actual* station/node pairs in the incident halo before
the values of any of those nodes are drawn.  Different rooms are added,
not multiplied; repetition of fine sites carries no extra mark. -/
theorem station_halo_count (rank : I → ℕ)
    (S : Finset (Σ i, Fin (count i) × Fin (rank i)))
    (kept : Finset I) (rooms copies angles : ℕ) (size : kept.card ≤ rooms)
    (origin : I → CriticalEmbedding.E n) {halo : ℝ} (wp : 0 < w) (hn : 0 ≤ halo)
    (active : ∀ a ∈ S, a.1 ∈ kept)
    (count₀ : ∀ i ∈ kept, sheets i ≤ copies) (rank₀ : ∀ i ∈ kept, rank i ≤ angles)
    (hit : ∀ a ∈ S, dist (physicalLatticeSite (step:ℝ) (idx a.1 a.2.1).2.val)
      (origin a.1) ≤ halo) :
    ((S.image (stationLetter window cw step sheets idx pos w rank)).card:ℝ) ≤
      ((rooms*copies*angles:ℕ):ℝ)*((B:ℝ)*(2*(halo/w+1)+5))^n := by
  let key := fun x : Σ q : liveStations window cw step sheets idx pos w, Fin (rank q.val.1) =>
    (x.1.val.1,x.1.val.2.1,x.2.val,x.1.val.2.2)
  have exactKey : Injective key := by
    rintro ⟨q,l⟩ ⟨p,j⟩ h
    have same : q = p := by
      have room := congrArg Prod.fst h
      have sheet := congrArg Prod.fst (congrArg Prod.snd h)
      have spatial := congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd h))
      exact Subtype.ext (Prod.ext room (Prod.ext sheet spatial))
    subst p
    have node : l = j := by
      have eq := congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd h))
      exact Fin.ext eq
    subst j
    rfl
  rw [← Finset.card_image_of_injective _ exactKey,Finset.image_image]
  have paid := fourth_local_representative_count S kept (fun a => a.1)
    (fun a => (idx a.1 a.2.1).1.val) (fun a => a.2.2.val)
    (fun a => -(idx a.1 a.2.1).2.val)
    (fun a => physicalLatticeSite (step:ℝ) (idx a.1 a.2.1).2.val)
    origin pos wp hn rooms copies angles size active
    (fun a ha => lt_of_lt_of_le (idx a.1 a.2.1).1.isLt (count₀ a.1 (active a ha)))
    (fun a ha => lt_of_lt_of_le a.2.2.isLt (rank₀ a.1 (active a ha))) hit
  refine le_trans ?_ paid
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact @Finset.mem_image_of_mem _ _ (fun x y => Classical.propDecidable (x = y)) S
    (key ∘ stationLetter window cw step sheets idx pos w rank) a ha
#print axioms station_halo_count
end Incident

/-- One early threshold for the full incidence test. The old two-schedule
count is supplied at its actual halo price. The short part counts the
image of the pre-booked station/node pairs, including repetitions of the
same station at different fine centers only once. No injectivity of the
global lattice-to-station map is assumed. -/
theorem station_joint_entry (n : ℕ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (rooms copies angles : ℕ) (span prior fee : ℝ) (reserve : ℝ≥0)
    (sp : 0 ≤ span) (pp : 0 ≤ prior) (fp : 0 ≤ fee) (rp : 0 < reserve) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (entry:ℝ) →
    let coarse := Real.sqrt (h^(blockExponent stage))
    let halo := span * h^(blockExponent stage / 2 - par.β)
    let period := fourthLatticePeriod n h par.β
    ∃ valid : 0 < period, ∃ mW : ℕ,
      (∀ {R : Type*} [Fintype R] [DecidableEq R] {num : R → ℕ}
        (region : R → Set (CriticalEmbedding.E n)) (compact : ∀ i, IsCompact (region i))
        (fine : Pos) (sheet : R → ℕ) (address : ∀ i, Fin (num i) ≃ Fin (sheet i) ×
          ↥(physicalLatticeSites (region i) (compact i) fine)) (rank : R → ℕ)
        (sites : Finset (Σ i, Fin (num i) × Fin (rank i))) (kept : Finset R)
        (origin : R → CriticalEmbedding.E n),
        kept.card ≤ rooms → (∀ a ∈ sites, a.1 ∈ kept) →
        (∀ i ∈ kept, sheet i ≤ copies) → (∀ i ∈ kept, rank i ≤ angles) →
        (∀ a ∈ sites, dist (physicalLatticeSite (fine:ℝ) (address a.1 a.2.1).2.val)
          (origin a.1) ≤ halo) →
        (sites.image (stationLetter region compact fine sheet address valid coarse rank)).card ≤ mW) ∧
      ∀ old m : ℕ, (old:ℝ) ≤ prior * (h^(-(3*par.β)))^n → m ≤ old + mW →
        ∃ pair : ℝ≥0, (pair:ℝ) = fee*h^((12*(n:ℝ)+1)*par.β) ∧
          Real.exp 1 * ((pair:ℝ) / (reserve:ℝ)^2) *
            ((4*(82*m^4):ℕ)+1:ℝ) < 1 := by
  let tags := ((rooms*copies*angles : ℕ):ℝ)
  let factor := (4*Real.sqrt (n:ℝ)+2)*(2*span+7)
  let C := prior + (tags*factor^n + 1)
  let score := Real.exp 1 * (fee / (reserve:ℝ)^2) * (4*82*C^4+1)
  have pr : 0 < (reserve:ℝ) := by exact_mod_cast rp
  have tn : 0 ≤ tags := Nat.cast_nonneg _
  have fnn : 0 ≤ factor := by unfold factor; positivity
  have cn : 0 ≤ C := by unfold C; positivity
  have sn : 0 ≤ score := by unfold score; positivity
  have den : 0 < score+1 := by positivity
  refine ⟨⟨((score+1)⁻¹)^(par.β⁻¹),Real.rpow_pos_of_pos (inv_pos.mpr den) _⟩,?_⟩
  intro h hp small under coarse halo period
  have cp : 0 < coarse := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have dn : 0 ≤ halo := mul_nonneg sp (Real.rpow_nonneg hp.le _)
  have same : halo = span*coarse*h^(-par.β) := by
    unfold coarse halo
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,mul_assoc,← Real.rpow_add hp]
    congr 2; ring
  obtain ⟨valid,_,price⟩ := fourthLatticePeriod_spec n hp small par.beta_pos.le
  let A := h^(-(3*par.β))
  have one : 1 ≤ A := by
    simpa only [A,Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small
      (show -(3*par.β) ≤ 0 by linarith only [par.beta_pos])
  have unit : 1 ≤ A^n := one_le_pow₀ one
  let mW := ⌈tags*(factor*A)^n⌉₊
  refine ⟨valid,mW,?_,?_⟩
  · intro R _ _ num region compact fine sheet address rank sites kept origin size active
      sheetCap rankCap hit
    have due := station_halo_count region compact fine sheet address valid coarse rank sites
      kept rooms copies angles size origin cp dn active sheetCap rankCap hit
    have rate : (period:ℝ)*(2*(halo/coarse+1)+5) ≤ factor*A := by
      rw [same]
      exact price coarse span cp sp
    apply (Nat.cast_le (α:=ℝ)).mp
    exact due.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) rate n) tn).trans (Nat.le_ceil _))
  · intro old m legacy size
    have positive : 0 ≤ tags*(factor*A)^n := mul_nonneg tn
      (pow_nonneg (mul_nonneg fnn (zero_le_one.trans one)) _)
    have round : (mW:ℝ) ≤ (tags*factor^n + 1)*A^n := by
      refine le_trans (Nat.ceil_lt_add_one positive).le ?_
      rw [mul_pow,← mul_assoc,add_mul,one_mul]
      exact add_le_add le_rfl unit
    have total : (m:ℝ) ≤ C*A^n := by
      have size₀ : (m:ℝ) ≤ (old:ℝ)+mW := by exact_mod_cast size
      have given : (old:ℝ) ≤ prior*A^n := legacy
      unfold C
      rw [add_mul]
      exact size₀.trans (add_le_add given round)
    have lift := pow_le_pow_left₀ (Nat.cast_nonneg m) total 4
    rw [mul_pow] at lift
    have pricing : ((4 * (82 * m^4) : ℕ)+1:ℝ) ≤ (4*82*C^4+1)*(A^n)^4 := by
      have last : 1 ≤ (A^n)^4 := one_le_pow₀ unit
      push_cast
      linarith only [lift,last]
    let p := fee*h^((12*(n:ℝ)+1)*par.β)
    have pn : 0 ≤ p := mul_nonneg fp (Real.rpow_nonneg hp.le _)
    refine ⟨⟨p,pn⟩,rfl,?_⟩
    have cancel : h^((12*(n:ℝ)+1)*par.β)*(A^n)^4 = h^par.β := by
      unfold A
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
      congr 1; push_cast; ring
    have close : h^par.β ≤ (score+1)⁻¹ := by
      have bound : h ≤ ((score+1)⁻¹)^(par.β⁻¹) := under
      have pw := Real.rpow_le_rpow hp.le bound par.beta_pos.le
      rwa [← Real.rpow_mul (inv_pos.mpr den).le,inv_mul_cancel₀ par.beta_pos.ne',Real.rpow_one] at pw
    calc
      _ ≤ Real.exp 1*(p/(reserve:ℝ)^2)*((4*82*C^4+1)*(A^n)^4) :=
        mul_le_mul_of_nonneg_left pricing (mul_nonneg (Real.exp_pos _).le (div_nonneg pn (sq_nonneg _)))
      _ = score*h^par.β := by rw [← cancel]; unfold p score; ring
      _ ≤ score*(score+1)⁻¹ := mul_le_mul_of_nonneg_left close sn
      _ < 1 := by rw [← div_eq_mul_inv]; exact (div_lt_one den).mpr (by linarith)
#print axioms station_joint_entry

section Allocation
variable {A : Type*}
  {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
  {law : ∀ i, Measure (angle i)}
  (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))

local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Word₀" => ((ℕ ⊕ ℕ) →₀ ℤ)

/-- The old enumeration enters directly through its actual packet key.
An arbitrary default, if needed for keys outside the finite register,
is never used on the support, even at a time-dependent zero amplitude. -/
theorem station_allocate (oldSlots : A → ℕ) (rank : I → ℕ)
    (actual : ∀ i t, (atoms i t).count = rank i)
    {N : ℕ} (old : Fin N → Σ i, Fin (oldSlots i)) (oldPin : Injective old) :
    let raw := liveStations window cw step sheets idx pos w
    let slots : A ⊕ raw → ℕ := Sum.elim oldSlots (fun q => rank q.val.1)
    let name := stationAt window cw step sheets idx pos w
    let previous := fun a => (⟨Sum.inl (old a).1,(old a).2⟩ : Σ q, Fin (slots q))
    let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
    let new := fun a =>
      let i := (node a).1.1
      let t := (node a).1.2
      (⟨Sum.inr (name i t), Fin.cast (actual i t) (node a).2.2⟩ : Σ q, Fin (slots q))
    let code := codedWordKey (selectedPeriodicKey atoms window cw step sheets idx pos w)
    Nonempty (Fin N ⊕ Fin (Fintype.card (selectedSiteLayout atoms))) →
    ∃ addr : Key₀ → Σ q, Fin (slots q),
      (∀ i : Fin N, addr (.inl i.val) = previous i) ∧
      (∀ i : Fin (Fintype.card (selectedSiteLayout atoms)), addr (.inr i.val) = new i) ∧
      ∀ m : Word₀, Set.InjOn code m.support →
        (∀ i, m (.inl i) ≠ 0 → i < N) →
        (∀ i, m (.inr i) ≠ 0 → i < Fintype.card (selectedSiteLayout atoms)) →
        Set.InjOn addr m.support := by
  intro raw slots name previous node new code active
  let defaultKey := Sum.elim previous new (Classical.choice active)
  let addr : Key₀ → Σ q, Fin (slots q) :=
    Sum.elim (fun i => if hi : i < N then previous ⟨i,hi⟩ else defaultKey)
      (fun i => if hi : i < Fintype.card (selectedSiteLayout atoms)
        then new ⟨i,hi⟩ else defaultKey)
  have oldAt (i : Fin N) : addr (.inl i.val) = previous i := by
    simp only [addr,Sum.elim_inl,dif_pos i.isLt]
  have newAt (i : Fin (Fintype.card (selectedSiteLayout atoms))) :
      addr (.inr i.val) = new i := by
    simp only [addr,Sum.elim_inr,dif_pos i.isLt]
  refine ⟨addr,oldAt,newAt,?_⟩
  intro m pin covered paid
  refine measured_bank_pin atoms window cw step sheets idx slots
    (fun i t => Sum.inr (name i t)) addr pos w m pin paid ?_ ?_ ?_ ?_
  · intro i hi j hj eq
    rw [oldAt ⟨i,covered i hi⟩,oldAt ⟨j,covered j hj⟩] at eq
    let read : (Σ q, Fin (slots q)) → Option (Σ q, Fin (oldSlots q)) :=
      fun a => match a with
      | ⟨.inl q,b⟩ => some ⟨q,b⟩
      | ⟨.inr _,_⟩ => none
    exact congrArg Fin.val (oldPin
      (show old ⟨i,covered i hi⟩ = old ⟨j,covered j hj⟩ from
        Option.some.inj (congrArg read eq)))
  · intro i hi j t
    rw [oldAt ⟨i,covered i hi⟩]
    intro bad
    change (Sum.inl (old ⟨i,covered i hi⟩).1 : A ⊕ raw) = Sum.inr (name j t) at bad
    cases bad
  · intro i p j q eq
    exact congrArg Subtype.val (Sum.inr.inj eq)
  · intro a
    rw [newAt a]
    exact ⟨rfl,rfl⟩
#print axioms station_allocate
end Allocation

section Measured
/-- The common rule still lives on the full probability law. A single
sheet reads its actual push-forward with the other factors removed. The
mass identity uses multiplication only, not division by a possibly zero
unused mass. For the radial layout apply mixed_cluster_marginal. -/
theorem station_projected_readback
    (Θ Ξ : I → Type*) [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (Ξ i)]
    (ν : ∀ i, Measure (Ξ i)) (positive : ∀ i, 0 < (ν i).real univ)
    (mark : ∀ i, Θ i → Ξ i) (source : ∀ i, Measure (Θ i))
    (rest : I → ℝ≥0∞) (regular : ∀ i, Measurable (mark i))
    (same : ∀ i, (source i).map (mark i) = rest i • ν i) (rank : I → ℕ) :
    let P := liveStations window cw step sheets idx pos w
    let site := stationAt window cw step sheets idx pos w
    ∀ (T : P → Type*) [∀ q, NormedAddCommGroup (T q)] [∀ q, InnerProductSpace ℝ (T q)]
      [∀ q, FiniteDimensional ℝ (T q)] (moments : ∀ q : P, Θ q.val.1 → T q)
      (Q : ∀ q : P, PositiveMomentRule (samplingProbability (source q.val.1))
        (moments q) (rank q.val.1)),
    ∃ atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (ν i),
    ∃ exactCount : ∀ i t, (atoms i t).count = rank i,
    ∀ i t, let packet := Q (site i t)
      (∀ j, (atoms i t).point j =
        mark i (packet.node (Fin.cast (exactCount i t) j))) ∧
      (∀ j, (atoms i t).weight j =
        (ν i).real univ * packet.weight (Fin.cast (exactCount i t) j)) ∧
      (∀ j, (rest i).toReal * (atoms i t).weight j =
        (source i).real univ * packet.weight (Fin.cast (exactCount i t) j)) ∧
      ∀ F : Ξ i → ℝ, (∑ j, (atoms i t).weight j * F ((atoms i t).point j)) =
        (ν i).real univ * ∑ j, packet.weight j * F (mark i (packet.node j)) := by
  intro P site T _ _ _ moments Q
  let atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (ν i) := fun i t => {
    count := rank i
    point := mark i ∘ (Q (site i t)).node
    weight := fun j ↦ (ν i).real univ * (Q (site i t)).weight j
    positive := fun j ↦ mul_pos (positive i) ((Q (site i t)).positive j)
    mass := by
      rw [←Finset.mul_sum]
      exact (congrArg (fun c : ℝ => (ν i).real univ * c) (Q (site i t)).total).trans (mul_one _) }
  refine ⟨atoms,fun _ _ => rfl,?_⟩
  intro i t packet
  have whole : (source i) univ = rest i * (ν i) univ := by
    have h := congrArg (fun q : Measure (Ξ i) => q univ) (same i)
    simpa only [Measure.map_apply (regular i) MeasurableSet.univ,Set.preimage_univ,
      Measure.smul_apply,smul_eq_mul] using h
  have mass : (source i).real univ = (rest i).toReal * (ν i).real univ := by
    rw [measureReal_def,measureReal_def,whole,ENNReal.toReal_mul]
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro j
    change (rest i).toReal * ((ν i).real univ * packet.weight j) =
      (source i).real univ * packet.weight j
    rw [mass,mul_assoc]
  · intro F
    rw [Finset.mul_sum]
    change (∑ j : Fin (rank i), ((ν i).real univ * packet.weight j)*F (mark i (packet.node j))) = _
    exact Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _)
#print axioms station_projected_readback

/-- Read each actual station through the *same* packet and raw mass.
The moments may depend on the packet; the transporting law and
codomain at its owner are kept unchanged. -/
theorem station_readback
    (Θ Ξ : I → Type*) [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (Ξ i)]
    (ν : ∀ i, Measure (Ξ i)) (positive : ∀ i, 0 < (ν i).real univ)
    (mark : ∀ i, Θ i ≃ Ξ i) (source : ∀ i, Measure (Θ i))
    (same : ∀ i, MeasurePreserving (mark i) (source i) (ν i)) (rank : I → ℕ) :
    let P := liveStations window cw step sheets idx pos w
    let site := stationAt window cw step sheets idx pos w
    ∀ (T : P → Type*) [∀ q, NormedAddCommGroup (T q)] [∀ q, InnerProductSpace ℝ (T q)]
      [∀ q, FiniteDimensional ℝ (T q)] (moments : ∀ q : P, Θ q.val.1 → T q)
      (Q : ∀ q : P, PositiveMomentRule (samplingProbability (source q.val.1))
        (moments q) (rank q.val.1)),
    ∃ atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (ν i),
    ∃ exactCount : ∀ i t, (atoms i t).count = rank i,
    ∀ i t, let packet := Q (site i t)
      (∀ j, (atoms i t).point j =
        mark i (packet.node (Fin.cast (exactCount i t) j))) ∧
      (∀ j, (atoms i t).weight j =
        (source i).real univ * packet.weight (Fin.cast (exactCount i t) j)) ∧
      ∀ F : Ξ i → ℝ, (∑ j, (atoms i t).weight j * F ((atoms i t).point j)) =
        (source i).real univ * ∑ j, packet.weight j * F (mark i (packet.node j)) := by
  intro P site T its ins dim moments Q
  obtain ⟨atoms,hcount,pay⟩ := station_projected_readback window cw step sheets idx pos w
    Θ Ξ ν positive (fun i => (mark i : Θ i → Ξ i)) source (fun _ => 1)
    (fun i => (same i).measurable) (fun i => by rw [(same i).map_eq,one_smul]) rank T moments Q
  refine ⟨atoms,hcount,?_⟩
  intro i t packet
  have mass : (ν i).real univ = (source i).real univ := by
    rw [measureReal_def,measureReal_def,←(same i).map_eq,
      Measure.map_apply (same i).measurable MeasurableSet.univ,Set.preimage_univ]
  obtain ⟨named,weighted,_,sum⟩ := pay i t
  refine ⟨named,fun j => ?_,fun F => ?_⟩
  · rw [←mass]
    exact weighted j
  · rw [←mass]
    exact sum F
#print axioms station_readback
end Measured

end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
