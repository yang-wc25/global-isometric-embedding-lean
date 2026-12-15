import CriticalEmbedding.Convergence.PhysicalAppendedMeasuredDraw

/-! Nominate before the draw.  A genuine selected word depends on the
picked nodes, the concrete fields and the subsequent finite enumeration.
Only one precomputed, mutually visible raw table is sampled. -/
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

/-- The measured bank is fixed independently of the angular read-out.
Zero and single-letter rows are excluded, including a doubled letter. -/
def preflightRows {J : Type*} [Fintype J] [DecidableEq J] (zone : J → Finset J) :
    Finset (J →₀ ℤ) :=
  (integerPrimaryWords Finset.univ 4).filter fun r =>
    1 < r.support.card ∧ ∀ i ∈ r.support, ∀ j ∈ r.support, j ∈ zone i

theorem preflight_entry {J : Type*} [Fintype J] [DecidableEq J] {zone : J → Finset J}
    {r : J →₀ ℤ} (hit : r ∈ preflightRows zone) :
    1 < r.support.card ∧ (∑ j ∈ r.support, |(r j:ℝ)|) ≤ 4 ∧
    ∀ i ∈ r.support, ∀ j ∈ r.support, j ∈ zone i := by
  obtain ⟨inside,several,withinSet⟩ := Finset.mem_filter.mp hit
  exact ⟨several, by simpa only [Nat.cast_ofNat] using
    (integerPrimaryWords_support_mass inside).2, withinSet⟩
#print axioms preflight_entry

private theorem deposit_word {J : Type*} [Fintype J] [DecidableEq J]
    (addr : (ℕ ⊕ ℕ) → J) {P : Finset (ℕ ⊕ ℕ)} {k : ℕ} {m : (ℕ ⊕ ℕ) →₀ ℤ}
    (listed : m ∈ integerPrimaryWords P k) :
    m.mapDomain addr ∈ integerPrimaryWords Finset.univ k := by
  induction k generalizing m with
  | zero =>
    have zero : m = 0 := by simpa only [integerPrimaryWords,Finset.mem_singleton] using listed
    rw [zero,Finsupp.mapDomain_zero]
    exact integerPrimaryWords_zero_mem _ _
  | succ k previous =>
    obtain ⟨v,hv,b,hb,rfl⟩ := (mem_integerPrimaryWords_succ P k _).1 listed
    refine (mem_integerPrimaryWords_succ Finset.univ k _).2
      ⟨_,previous hv,b.mapDomain addr,?_,Finsupp.mapDomain_add⟩
    rcases (mem_integerPrimaryLetters P _).1 hb with rfl | ⟨j,_,rfl | rfl⟩
    · exact (mem_integerPrimaryLetters _ _).2 (Or.inl Finsupp.mapDomain_zero)
    · exact (mem_integerPrimaryLetters _ _).2
        (Or.inr ⟨addr j, Finset.mem_univ _,Or.inl Finsupp.mapDomain_single⟩)
    · exact (mem_integerPrimaryLetters _ _).2
        (Or.inr ⟨addr j, Finset.mem_univ _,Or.inr Finsupp.mapDomain_single⟩)

local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Word₀" => ((ℕ ⊕ ℕ) →₀ ℤ)

/-- The true support can be discovered *after* the draw. Only the keys
that occur together in this row need be distinct and mutually visible. -/
theorem preflight_selected {J : Type*} [Fintype J] [DecidableEq J] (zone : J → Finset J)
    (addr : Key₀ → J) {n k : ℕ} {P : Finset Key₀} {O : Set (CriticalEmbedding.E n)}
    {source : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n →
       (Word₀ →₀ ℝ) × (Word₀ →₀ ℝ)} {m : Word₀}
    (selected : m ∈ selectedReturnWordSet P k O source) (order : k ≤ 4)
    (several : 1 < m.support.card) (pin : Set.InjOn addr m.support)
    (visible : ∀ i ∈ m.support, ∀ j ∈ m.support, addr j ∈ zone (addr i)) :
    m.mapDomain addr ∈ preflightRows zone := by
  have original := orientIntegerRows_subset _ selected
  have listed : m ∈ integerPrimaryWords P k := (Finset.mem_filter.mp original).1
  have full := integerPrimaryWords_add (deposit_word addr listed)
    (integerPrimaryWords_zero_mem Finset.univ (4-k))
  rw [add_zero,Nat.add_sub_of_le order] at full
  refine Finset.mem_filter.mpr ⟨full,?_,?_⟩
  · rw [Finsupp.mapDomain_support_of_injOn m pin,Finset.card_image_of_injOn pin]
    exact several
  · intro a ha b hb
    rw [Finsupp.mapDomain_support_of_injOn m pin] at ha hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact visible _ hi _ hj
#print axioms preflight_selected

/-- The threshold may precede the bank type. All tests and the
measured packet constraints are fixed before the simultaneous draw;
the original finite registers, mask, signs, probes and residue map may
be supplied afterwards. The price of every visible nominated pair is
an input, not the conclusion of mere address compression. -/
theorem preflight_registered_draw {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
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
    ∀ (I J : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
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
      (zone : Key → Finset Key)
      (basis : (Key →₀ ℤ) → J → StrongDual ℝ (CriticalEmbedding.E n)) (rows : (Key →₀ ℤ) → J → S)
      (freq : (Key →₀ ℤ) → ∀ a, Θ a → StrongDual ℝ (CriticalEmbedding.E n))
      (wave : Key → ℝ) (fast : (Key →₀ ℤ) → ℝ),
    let tests := preflightRows zone
    (∀ a, MeasurableSet (window a)) →
    (∀ a, (reserve:ℝ≥0∞)+(reserve:ℝ≥0∞) ≤ μ a (window a)) →
    (∀ a, μ a (forbidden a) ≤ (reserve:ℝ≥0∞)) →
    (∀ i, ∀ node : Fin (slots i) → mixedClusterBody drawing (arity i),
      (∀ j, node j ∈ window ⟨i,j⟩) → ∃ Q : Rule i, Q.node = node ∧ accepted i Q) →
    (∀ a, (zone a).card ≤ cap) →
    (∀ m ∈ tests, ∀ a, Measurable (freq m a)) →
    (∀ m ∈ tests, ∀ a ∈ m.support, h^(blockExponent stage+2*fourthExitSlope stage) ≤ wave a ∧
      wave a ≤ h^(blockExponent stage)) →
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
      ∀ (addr : Key₀ → Key) (trueWave : Key₀ → ℝ)
        (P : Finset Key₀) (k : ℕ) (O : Set (CriticalEmbedding.E n))
        (source : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n →
          (Word₀ →₀ ℝ) × (Word₀ →₀ ℝ)) (m : Word₀),
      m ∈ selectedReturnWordSet P k O source → k ≤ 4 → 1 < m.support.card →
      Set.InjOn addr m.support →
      (∀ a ∈ m.support, ∀ b ∈ m.support, addr b ∈ zone (addr a)) →
      (∀ a ∈ m.support, wave (addr a) = trueWave a) →
      let r := m.mapDomain addr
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
  intro h hp hs hl par β power cap price hcap hprice I J fi di fj dj drawing sheets slots arity T
    nT iT dT moments tol tensor Key Θ μ Rule window forbidden accepted zone basis rows freq wave fast
    tests opened floor ordinary realize localCount mf band earliest pair
  obtain ⟨Q,hQ⟩ := mixed_measured_draw drawing sheets slots arity T moments reserve rp cap price
    hp stage tol tensor window forbidden accepted tests zone basis rows freq wave fast opened
    floor ordinary realize (fun r hr => (preflight_entry hr).1)
    (fun r hr => (preflight_entry hr).2.1) (fun r hr => (preflight_entry hr).2.2)
    localCount mf band earliest pair (entry_ok h hp hs hl cap price hcap hprice)
  refine ⟨Q,?_⟩
  intro read
  refine ⟨hQ.1,hQ.2.1,?_⟩
  intro addr trueWave P k O source m selected order several pin visible same r ref sum
  have hr : r ∈ tests := preflight_selected zone addr selected order several pin visible
  have visible₁ (i) (hi : i ∈ m.support) : addr i ∈ r.support := by
    change addr i ∈ (m.mapDomain addr).support
    rw [Finsupp.mapDomain_support_of_injOn m pin]
    exact Finset.mem_image_of_mem _ hi
  obtain ⟨a,ha,b,hb,_⟩ := Finset.one_lt_card.mp (preflight_entry hr).1
  obtain ⟨l,hl,fst⟩ := Finset.exists_min_image r.support wave ⟨a,ha⟩
  have rate := earliest r hr l hl fst
  have fp : 0 < fast r := by
    rw [rate]
    exact (Real.rpow_pos_of_pos hp _).trans_le (band r hr l hl).1
  have realClock : ∀ a ∈ m.support, fast r ≤ trueWave a := by
    intro i hi
    rw [rate,←same i hi]
    exact fst _ (visible₁ i hi)
  have size : (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 :=
    (selectedReturnWordSet_spec selected).2.2.1.trans (by exact_mod_cast order)
  have drift := compressed_frequency_drift (n := n) slots m trueWave addr pin wave same fp realClock size
  refine ⟨hQ.2.2 r hr,?_,?_⟩
  · exact (drift (ref ∘ addr) ref 0 le_rfl (fun a _ => by simp)).1
  · intro actual err nonneg nearby
    exact (drift actual ref err nonneg nearby).2
#print axioms preflight_registered_draw
end MeasuredCluster
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
