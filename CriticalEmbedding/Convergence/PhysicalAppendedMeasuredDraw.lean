import CriticalEmbedding.Convergence.PhysicalAppendedClusterDraw
import CriticalEmbedding.Convergence.PhysicalAppendedCompressedTube

/-! Draw precision before the fine positions are visited.  Do not
multiply the Gaussian positions or redraw a node when a whole class
shares its reference packet. -/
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

/-- The precise early threshold for the fourth-power incidence law.
Window reserve is fixed before taking h.  An angular debit at or below
the critical exponent is not absorbed by this estimate. -/
theorem mixed_bank_threshold (n stage : ℕ) (np : 0 < n)
    (K : ℝ) (hk : 0 ≤ K) (cover : (n:ℝ) ≤ K)
    (reserve : ℝ≥0) (rp : 0 < reserve) (zones angleCost radiusCost : ℝ)
    (z₀ : 0 ≤ zones) (a₀ : 0 ≤ angleCost) (r₀ : 0 ≤ radiusCost) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (entry:ℝ) →
    let par := physicalSamplingParameters n stage K hk
    let β := par.β
    let power := ((12*(n:ℝ)+1)*β)
    ∀ (cap : ℕ) (price : ℝ≥0),
      (cap:ℝ) ≤ zones*h^(-((n:ℝ)*(3*β))) →
      (price:ℝ) ≤ angleCost*h^power + radiusCost*h^(par.η/(4*(n:ℝ))-2*β) →
      Real.exp 1*((price:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Fin 4 → Fin 3)*cap^4):ℕ)+1:ℝ) < 1 := by
  let P := physicalSamplingParameters n stage K hk
  let β₀ := P.β
  let R := (reserve:ℝ)
  let A := (Fintype.card (Fin 4 → Fin 3):ℝ)
  let fee := Real.exp 1*((angleCost+radiusCost)/R^2)*(4*(A*zones^4)+1)
  have charge : 0 ≤ fee := by unfold fee R A; positivity
  have sp : 0 < fee+1 := by positivity
  have bp : 0 < β₀ := P.beta_pos
  refine ⟨⟨((fee+1)⁻¹)^β₀⁻¹,Real.rpow_pos_of_pos (inv_pos.mpr sp) _⟩,?_⟩
  intro h hp small gate par β power cap price count paid
  have eb : 0 < β := par.beta_pos
  have ep := Real.rpow_pos_of_pos hp β
  have under : h^β ≤ (fee+1)⁻¹ := by
    refine (Real.rpow_le_rpow hp.le gate eb.le).trans_eq ?_
    change (((fee+1)⁻¹)^β⁻¹)^β = _
    rw [←Real.rpow_mul (inv_pos.mpr sp).le,inv_mul_cancel₀ eb.ne',Real.rpow_one]
  have finish : fee*h^β < 1 := by
    calc
      fee*h^β < (fee+1)*h^β := mul_lt_mul_of_pos_right (by linarith) ep
      _ ≤ (fee+1)*(fee+1)⁻¹ := mul_le_mul_of_nonneg_left under sp.le
      _ = 1 := mul_inv_cancel₀ sp.ne'
  have slack : power ≤ par.η/(4*(n:ℝ))-2*β := by
    refine le_trans ?_ (mixed_radial_reserve n stage np K hk)
    exact mul_le_mul_of_nonneg_right (by linarith only [cover,hk]) eb.le
  have pair : (price:ℝ) ≤ (angleCost+radiusCost)*h^power := by
    rw [add_mul]
    exact paid.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small slack) r₀))
  let index := (n:ℝ)*(3*β)
  let penalty := h^(-index)
  have expn : 0 ≤ index := by unfold index; positivity
  have p1 : 1 ≤ penalty := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hp small (neg_nonpos.mpr expn)
  have one : 1 ≤ penalty^4 := one_le_pow₀ p1
  have degree : ((4*(Fintype.card (Fin 4 → Fin 3)*cap^4):ℕ)+1:ℝ) ≤
      (4*(A*zones^4)+1)*penalty^4 := by
    have dc : (cap:ℝ)^4 ≤ (zones*penalty)^4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) count 4
    rw [mul_pow] at dc
    push_cast
    change 4*(A*(cap:ℝ)^4)+1 ≤ _
    have nn : 0 ≤ A := Nat.cast_nonneg _
    calc
      _ ≤ 4*(A*(zones^4*penalty^4))+penalty^4 := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dc nn) (by norm_num)) one
      _ = _ := by ring
  have cost : h^power*penalty^4 = h^β := by
    unfold penalty
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le,←Real.rpow_add hp]
    congr 1
    unfold power index
    push_cast
    ring
  apply lt_of_le_of_lt _ finish
  calc
    _ ≤ Real.exp 1*(((angleCost+radiusCost)*h^power)/R^2)*
        ((4*(A*zones^4)+1)*penalty^4) := mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right pair (sq_nonneg R))
        (Real.exp_pos _).le) degree (by positivity) (by positivity)
    _ = fee*h^β := by rw [←cost]; unfold fee; ring
#print axioms mixed_bank_threshold


/-- Evaluate a single draw on any number of fine sites.  A shared
packet receives its one node table with its original positive real
weights; the per-center table carries the mass of the same law.  There
is no assertion that two equal addresses are independent. -/
theorem measured_packet_readback {P A : Type*} (station : P → A)
    (Θ Ξ T : A → Type*) [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (Ξ i)]
    [∀ i, NormedAddCommGroup (T i)] [∀ i, InnerProductSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)]
    (ν : ∀ i, Measure (Ξ i)) (pos : ∀ i, 0 < (ν i).real univ)
    (mark : ∀ i, Θ i ≃ Ξ i) (source : ∀ i, Measure (Θ i))
    (same : ∀ i, MeasurePreserving (mark i) (source i) (ν i))
    (slots : A → ℕ) (moments : ∀ i, Θ i → T i)
    (Q : ∀ i, PositiveMomentRule (samplingProbability (source i)) (moments i) (slots i))
    (window forbidden : ∀ i, Fin (slots i) → Set (Θ i))
    (good : ∀ i j, (Q i).node j ∈ window i j ∧ (Q i).node j ∉ forbidden i j) :
    ∃ readout : ∀ i, OriginalAngularAtoms (ν i),
    ∃ counts : ∀ i, (readout i).count = slots i,
    ∀ p : P, let i := station p
    (ν i).real univ = (source i).real univ ∧
    (∀ f : Ξ i → ℝ,
      (∑ j, (readout i).weight j * f ((readout i).point j)) =
        (source i).real univ * ∑ j, (Q i).weight j * f (mark i ((Q i).node j))) ∧
    ∀ j, (mark i).symm ((readout i).point j) ∈
      window i (Fin.cast (counts i) j) ∧
      (mark i).symm ((readout i).point j) ∉ forbidden i (Fin.cast (counts i) j) := by
  let data : ∀ i, OriginalAngularAtoms (ν i) := fun i => {
    count := slots i
    point := mark i ∘ (Q i).node
    weight := fun j ↦ (ν i).real univ * (Q i).weight j
    positive := fun j ↦ mul_pos (pos i) ((Q i).positive j)
    mass := by rw [←Finset.mul_sum,(Q i).total,mul_one] }
  refine ⟨data,fun _ => rfl,?_⟩
  intro p i
  have mass : (ν i).real univ = (source i).real univ := by
    rw [measureReal_def, measureReal_def, ←(same i).map_eq, Measure.map_apply (same i).measurable MeasurableSet.univ,Set.preimage_univ]
  refine ⟨mass,?_,?_⟩
  · intro f
    rw [Finset.mul_sum]
    change (∑ j : Fin (slots i), ((ν i).real univ*(Q i).weight j)*
      f (mark i ((Q i).node j))) = _
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [mass,mul_assoc])
  · intro j
    simpa only [data,Function.comp_apply,Equiv.symm_apply_apply,Fin.cast_refl,id_eq] using good i j

#print axioms measured_packet_readback


section PeriodicBank
variable {n B : ℕ}
variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (window : I → Set (CriticalEmbedding.E n)) (cw : ∀ i, IsCompact (window i))
    (step : {s : ℝ // 0 < s})
    (sheets : I → ℕ) (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))

/-- Decode a finite raw address into the original owner, sheet,
periodic residue, bucket and angular index. An old letter is separately
allocated by its genuine old table, and may never collide with a new one. -/
theorem measured_bank_pin {A : Type*} (slots : A → ℕ)
    (station : ∀ i, Fin (count i) → A)
    (addr : (ℕ ⊕ ℕ) → Σ a, Fin (slots a)) (pos : 0 < B) (w : ℝ)
    (m : (ℕ ⊕ ℕ) →₀ ℤ) :
    let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
    let packet := fun i t => (i,(idx i t).1.val,fourthSpatialKey pos w
      (physicalLatticeSite (step:ℝ) (idx i t).2.val) (-(idx i t).2.val))
    let code := codedWordKey (selectedPeriodicKey atoms window cw step sheets idx pos w)
    Set.InjOn code m.support →
    (∀ l, m (.inr l) ≠ 0 → l < Fintype.card (selectedSiteLayout atoms)) →
    (∀ i, m (.inl i) ≠ 0 → ∀ j, m (.inl j) ≠ 0 →
      addr (.inl i) = addr (.inl j) → i = j) →
    (∀ i, m (.inl i) ≠ 0 → ∀ j t, (addr (.inl i)).1 ≠ station j t) →
    (∀ i p j q, station i p = station j q → packet i p = packet j q) →
    (∀ a : Fin (Fintype.card (selectedSiteLayout atoms)), (addr (.inr a.val)).1 = station (node a).1.1 (node a).1.2 ∧
      (addr (.inr a.val)).2.val = (node a).2.2.val) →
    Set.InjOn addr m.support := by
  intro node packet code pin complete old disjoint account linked
  have cross (i j) (hi : m (.inl i) ≠ 0) (hj : m (.inr j) ≠ 0)
      (eq : addr (.inl i) = addr (.inr j)) : False := by
    let a := (⟨j,complete j hj⟩ : Fin (Fintype.card (selectedSiteLayout atoms)))
    exact disjoint i hi (node a).1.1 (node a).1.2 ((congrArg Sigma.fst eq).trans (linked a).1)
  rintro (i|i) hi (j|j) hj eq
  · exact congrArg Sum.inl (old i (Finsupp.mem_support_iff.mp hi) j
      (Finsupp.mem_support_iff.mp hj) eq)
  · exact (cross i j (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj) eq).elim
  · exact (cross j i (Finsupp.mem_support_iff.mp hj) (Finsupp.mem_support_iff.mp hi) eq.symm).elim
  · have li := complete i (Finsupp.mem_support_iff.mp hi)
    have lj := complete j (Finsupp.mem_support_iff.mp hj)
    let a := (⟨i,li⟩ : Fin (Fintype.card (selectedSiteLayout atoms)))
    let b := (⟨j,lj⟩ : Fin (Fintype.card (selectedSiteLayout atoms)))
    have common : packet (node a).1.1 (node a).1.2 = packet (node b).1.1 (node b).1.2 :=
      account _ _ _ _ ((linked a).1.symm.trans ((congrArg Sigma.fst eq).trans (linked b).1))
    have angular : (node a).2.2.val = (node b).2.2.val :=
      (linked a).2.symm.trans ((congrArg (fun x => x.2.val) eq).trans (linked b).2)
    apply @pin (.inr i) hi (.inr j) hj
    simp only [code,codedWordKey,dif_pos li,dif_pos lj,Sum.inr.injEq,Option.some.injEq]
    have room := congrArg Prod.fst common
    have other := congrArg Prod.snd common
    have sheet := congrArg Prod.fst other
    have residue := congrArg Prod.snd other
    exact Prod.ext room (Prod.ext sheet (Prod.ext angular residue))
#print axioms measured_bank_pin

end PeriodicBank


private theorem original_clock_image {J : Type*} [DecidableEq J] (addr : (ℕ ⊕ ℕ) → J)
    (zone : J → Finset J) (wave : J → ℝ) (trueWave : (ℕ ⊕ ℕ) → ℝ)
    (m : (ℕ ⊕ ℕ) →₀ ℤ) (lo hi : ℝ)
    (pin : Set.InjOn addr m.support) (card : 1 < m.support.card)
    (size : (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4)
    (together : ∀ a ∈ m.support, ∀ b ∈ m.support, addr b ∈ zone (addr a))
    (same : ∀ a ∈ m.support, wave (addr a) = trueWave a)
    (span : ∀ a ∈ m.support, lo ≤ trueWave a ∧ trueWave a ≤ hi) :
    let r := m.mapDomain addr
    1 < r.support.card ∧ (∑ a ∈ r.support, |(r a:ℝ)|) ≤ 4 ∧
    (∀ a ∈ r.support, ∀ b ∈ r.support, b ∈ zone a) ∧
    ∀ a ∈ r.support, lo ≤ wave a ∧ wave a ≤ hi := by
  intro r
  have domain := Finsupp.mapDomain_support_of_injOn m pin
  refine ⟨?_,?_,?_,?_⟩
  · rw [domain,Finset.card_image_of_injOn pin]
    exact card
  · rw [domain,Finset.sum_image pin]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) size
    intro a ha
    rw [Finsupp.mapDomain_apply' (m.support : Set (ℕ ⊕ ℕ)) m (Subset.refl _) pin ha]
  · intro a ha b hb
    rw [domain] at ha hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact together u hu v hv
  · intro a ha
    rw [domain] at ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rw [same u hu]
    exact span u hu

/-- The old and fresh counts are added on the same halo, not multiplied.
The fresh count uses distinct periodic packets only. -/
theorem mixed_local_degree {P : Type*} [DecidableEq P]
    (n : ℕ) (old fresh : Finset P) (U W : ℝ)
    {h β : ℝ} (hp : 0<h) (hs : h≤1) (bp : 0≤β) (un : 0≤U)
    (prior : (old.card:ℝ) ≤ U*h^(-((n:ℝ)*(2*β))))
    (later : (fresh.card:ℝ) ≤ W*h^(-((n:ℝ)*(3*β)))) :
    ((old ∪ fresh).card:ℝ) ≤ (U+W)*h^(-((n:ℝ)*(3*β))) := by
  have widths : -((n:ℝ)*(3*β)) ≤ -((n:ℝ)*(2*β)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have count : ((old ∪ fresh).card:ℝ) ≤ (old.card:ℝ) + fresh.card := by
    exact_mod_cast Finset.card_union_le old fresh
  rw [add_mul]
  exact count.trans (add_le_add (prior.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hs widths) un)) later)
#print axioms mixed_local_degree

/-- All physical rows to be tested are fixed before the random draw.
Rows at distinct fine positions may share a single reference event.
The reference is not the true derivative until its variation is paid. -/
theorem mixed_bank_flights {I J S : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (n stage : ℕ) (np : 0 < n) (K : ℝ) (hk : 0 ≤ K) (cover : (n:ℝ) ≤ K)
    (reserve : ℝ≥0) (rp : 0 < reserve) (zones angleCost radiusCost : ℝ)
    (z₀ : 0 ≤ zones) (a₀ : 0 ≤ angleCost) (r₀ : 0 ≤ radiusCost) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (entry:ℝ) →
    let par := physicalSamplingParameters n stage K hk
    let β := par.β
    let power := (12*(n:ℝ)+1)*β
    ∀ (cap : ℕ) (price : ℝ≥0),
    (cap:ℝ) ≤ zones*h^(-((n:ℝ)*(3*β))) →
    (price:ℝ) ≤ angleCost*h^power + radiusCost*h^(par.η/(4*(n:ℝ))-2*β) →
    ∀ (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)
      (sheets slots : I → ℕ) (arity : ∀ i, Fin (sheets i) → ℕ)
      (T : I → Type*) [∀ i, NormedAddCommGroup (T i)] [∀ i, InnerProductSpace ℝ (T i)]
      [∀ i, FiniteDimensional ℝ (T i)] (moments : ∀ i, mixedClusterBody drawing (arity i) → T i)
      (tol : ℝ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)),
    let Key := Σ i, Fin (slots i)
    let Θ := fun a : Key => ↥(mixedClusterBody drawing (arity a.1))
    let μ := fun a : Key => mixedClusterHaar drawing (arity a.1)
    let Rule := fun i => PositiveMomentRule (samplingProbability (mixedClusterHaar drawing (arity i)))
      (moments i) (slots i)
    ∀ (window forbidden : ∀ a, Set (Θ a)) (accepted : ∀ i, Rule i → Prop)
      (source : Finset ((ℕ ⊕ ℕ) →₀ ℤ)) (addr : (ℕ ⊕ ℕ) → Key) (zone : Key → Finset Key)
      (basis : (Key →₀ ℤ) → J → StrongDual ℝ (CriticalEmbedding.E n)) (rows : (Key →₀ ℤ) → J → S)
      (freq : (Key →₀ ℤ) → ∀ a, Θ a → StrongDual ℝ (CriticalEmbedding.E n))
      (wave : Key → ℝ) (fast : (Key →₀ ℤ) → ℝ) (trueWave : (ℕ ⊕ ℕ) → ℝ),
    let tests := source.image (Finsupp.mapDomain addr)
    (∀ a, MeasurableSet (window a)) →
    (∀ a, (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ a (window a)) →
    (∀ a, μ a (forbidden a) ≤ (reserve:ℝ≥0∞)) →
    (∀ i, ∀ node : Fin (slots i) → mixedClusterBody drawing (arity i),
      (∀ j, node j ∈ window ⟨i,j⟩) → ∃ Q : Rule i, Q.node = node ∧ accepted i Q) →
    (∀ m ∈ source, Set.InjOn addr m.support) →
    (∀ m ∈ source, 1 < m.support.card) →
    (∀ m ∈ source, (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4) →
    (∀ m ∈ source, ∀ a ∈ m.support, ∀ b ∈ m.support, addr b ∈ zone (addr a)) →
    (∀ a, (zone a).card ≤ cap) →
    (∀ m ∈ tests, ∀ a, Measurable (freq m a)) →
    (∀ m ∈ source, ∀ a ∈ m.support, wave (addr a) = trueWave a) →
    (∀ m ∈ source, ∀ a ∈ m.support, h^(blockExponent stage+2*fourthExitSlope stage) ≤ trueWave a ∧
      trueWave a ≤ h^(blockExponent stage)) →
    (∀ m ∈ tests, ∀ a ∈ m.support, (∀ b ∈ m.support, wave a ≤ wave b) → fast m = wave a) →
    (∀ m ∈ tests, ∀ a ∈ m.support, ∀ b ∈ m.support, a ≠ b →
      (∀ i ∈ m.support, wave a ≤ wave i) →
      let c := fun i => (m i:ℝ)*(wave a/wave i)
      1 ≤ |c a| → h^(2*fourthExitSlope stage) ≤ |c b| → ∀ shift : StrongDual ℝ (CriticalEmbedding.E n),
      ((μ a).prod (μ b)).real {z | |(nativeRegisteredPencilMatrix tensor (basis m) (rows m)
        (shift + c a • freq m a z.1 + c b • freq m b z.2)).det| ≤ tol} ≤ (price:ℝ)) →
    ∃ Q : ∀ i, Rule i,
      let read := fun a : Key => (Q a.1).node a.2
      (∀ i, accepted i (Q i)) ∧
      (∀ a, read a ∈ window a ∧ read a ∉ forbidden a) ∧
      ∀ m ∈ source, let r := m.mapDomain addr
      let ref := fun a => freq r a (read a)
      let sum := ∑ a ∈ r.support, ((r a:ℝ)*(fast r/wave a)) • ref a
      tol < |(nativeRegisteredPencilMatrix tensor (basis r) (rows r) sum).det| ∧
      sum = ∑ a ∈ m.support, ((m a:ℝ)*(fast r/trueWave a)) • ref (addr a) ∧
      ∀ (actual : (ℕ ⊕ ℕ) → StrongDual ℝ (CriticalEmbedding.E n))
        (err : ℝ), 0 ≤ err →
        (∀ a ∈ m.support, dist (actual a) (ref (addr a)) ≤ err) →
        dist (∑ a ∈ m.support, ((m a:ℝ)*(fast r/trueWave a)) • actual a) sum ≤ 4*err := by
  obtain ⟨entry,entry_ok⟩ := mixed_bank_threshold n stage np K hk cover reserve rp
    zones angleCost radiusCost z₀ a₀ r₀
  refine ⟨entry,?_⟩
  intro h hp hs hl par β power cap price hcap hprice drawing sheets slots arity T
    nT iT dT moments tol tensor Key Θ μ Rule window forbidden accepted source addr zone
    basis rows freq wave fast trueWave tests opened floor ordinary realize pin several
    size visible localCount mf same band earliest pair
  have packed (r) (hr : r ∈ tests) :
      1 < r.support.card ∧ (∑ a ∈ r.support, |(r a:ℝ)|) ≤ 4 ∧
      (∀ a ∈ r.support, ∀ b ∈ r.support, b ∈ zone a) ∧
      ∀ a ∈ r.support, h^(blockExponent stage+2*fourthExitSlope stage) ≤ wave a ∧
        wave a ≤ h^(blockExponent stage) := by
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hr
    exact original_clock_image addr zone wave trueWave m _ _ (pin m hm) (several m hm)
      (size m hm) (visible m hm) (same m hm) (band m hm)
  obtain ⟨Q,hQ⟩ := mixed_measured_draw drawing sheets slots arity T moments reserve rp cap price
    hp stage tol tensor window forbidden accepted tests zone basis rows freq wave fast opened
    floor ordinary realize (fun r hr => (packed r hr).1) (fun r hr => (packed r hr).2.1)
    (fun r hr => (packed r hr).2.2.1) localCount mf (fun r hr => (packed r hr).2.2.2)
    earliest pair (entry_ok h hp hs hl cap price hcap hprice)
  refine ⟨Q,?_⟩
  intro read
  refine ⟨hQ.1,hQ.2.1,?_⟩
  intro m hm r ref sum
  have hr : r ∈ tests := Finset.mem_image_of_mem _ hm
  refine ⟨hQ.2.2 r hr,?_,?_⟩
  · exact (compressed_sum (n:=n) m addr (pin m hm) trueWave wave (same m hm)
      (band m hm)).2.2.2.2.2 (fast r) ref
  · intro actual err nonneg nearby
    obtain ⟨a,ha,b,hb,_⟩ := Finset.one_lt_card.mp (packed r hr).1
    obtain ⟨l,hl,fst⟩ := Finset.exists_min_image r.support wave ⟨a,ha⟩
    have rate := earliest r hr l hl fst
    have fp : 0 < fast r := by
      rw [rate]
      exact (Real.rpow_pos_of_pos hp _).trans_le ((packed r hr).2.2.2 l hl).1
    have realClock : ∀ a ∈ m.support, fast r ≤ trueWave a := by
      intro i hi
      rw [rate,←same m hm i hi]
      refine fst (addr i) ?_
      change addr i ∈ (m.mapDomain addr).support
      rw [Finsupp.mapDomain_support_of_injOn m (pin m hm)]
      exact Finset.mem_image_of_mem _ hi
    exact (compressed_frequency_drift slots m trueWave addr (pin m hm) wave
      (same m hm) fp realClock (size m hm) actual ref err nonneg nearby).2
#print axioms mixed_bank_flights
end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
