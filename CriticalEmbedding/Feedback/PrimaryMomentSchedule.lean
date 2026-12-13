import CriticalEmbedding.Feedback.HarmonicSourceJets
import CriticalEmbedding.Feedback.OriginalRegisterReading

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

local notation "Pos" => {s : ℝ // 0 < s}

variable [DecidableEq L]

/-- Pay for all spatial moments before choosing the degrees. Later
node counts, coefficient prices and measured inverse rates give the
same parameter, including after the first movement is repriced. -/
theorem registered_primary_prepaid_schedule
    (m N J ℓ : ℕ → ℕ) (ids : ℕ → ℕ → ℕ → Finset (ℕ × ℕ))
    (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → Pos)
    (d : ℕ) (power : Pos) (required : ℕ → ℝ) :
    let rect := fun k => registeredPrimaryRectangles (ids k) (N k) (J k) (ℓ k)
    let K := fun k => registeredPrimaryReserve (ids k) (N k) (J k) (ℓ k)
    let need := fun k => registeredPrimaryOrder (ids k) (registeredPrimarySectionSlots (ids k))
      (N k) (J k) (ℓ k+1)
    let base := fun k => registeredReservedSeed (det k) (K k)
    let P := fun k => registeredCalibratedStart (q:=q) tensor dual basis geometry k (m k)
      (early k) (base k) d power
    ∃ degree : ℕ → ℕ, ∀ k, 0 < degree k ∧
      required k < ((degree k+1:ℕ):ℝ)*(P k).β ∧
      (9/8:ℝ) < ((degree k+1:ℕ):ℝ)*(P k).β ∧ need k ≤ degree k ∧
      (∀ i, ∀ z ∈ rect k i, z.1 + N k ≤ degree k ∧ z.2 ≤ degree k) ∧
      (K k:ℝ)*(P k).β < (P k).η ∧
      (∀ h R H : ℝ, 0 < h → h ≤ 1 → 0 ≤ H →
        (∀ i : ℕ, R^i ≤ H^i*h^(-((i:ℝ)*(P k).β))) →
        ∀ s : ℕ, (∏ j, R^((rect k j).sup Prod.fst))*(h^(-(P k).η))^s ≤
          H^(K k)*h^(-(((s+1:ℕ):ℝ)*(P k).η))) ∧
      ∀ count slots pre mass intensity shape frequency rates,
        let raw := registeredPhysicalAtomsFrom geometry k (m k) count slots (base k) d power pre
          mass intensity shape frequency
        let select := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k (m k) rates
        select raw = P k ∧ select (registeredFirstMovement raw) = P k ∧
          spatialPrimaryLoss n (P k).β (P k).β ≤ 1/160 := by
  intro rect K need base P
  obtain ⟨degree,large⟩ := registered_degree_schedule P
    (fun k => max (required k) ((need k:ℝ)*(P k).β))
  refine ⟨degree,?_⟩
  intro k
  have fit : need k ≤ degree k := by
    have hi : (need k:ℝ)*(P k).β < ((degree k+1:ℕ):ℝ)*(P k).β :=
      (le_max_right _ _).trans_lt (large k).2.1
    have hi' : (need k:ℝ) < ((degree k+1:ℕ):ℝ) :=
      lt_of_mul_lt_mul_right hi (P k).beta_pos.le
    have lt : need k < degree k + 1 := by exact_mod_cast hi'
    exact Nat.le_of_lt_succ lt
  have paid := registered_reserved_spatial_loss (q:=q) tensor dual basis geometry
    k (m k) (early k) (det k) d power (K k)
  refine ⟨(large k).1,(le_max_left _ _).trans_lt (large k).2.1,(large k).2.2,
    fit,?_,paid.1,paid.2 (ℓ k) (rect k) le_rfl,?_⟩
  · intro i z hz
    have each := ((registered_primary_rectangles_fit (ids k) (N k) (J k) (ℓ k)).2 i).2.2.2.2 z hz
    exact ⟨each.1.trans fit,each.2.trans fit⟩
  · intro count slots pre mass intensity shape frequency rates
    exact registered_physical_election_from (q:=q) tensor dual basis geometry k (m k) count slots
      (base k) d power pre mass intensity shape frequency (early k) rates

#print axioms registered_primary_prepaid_schedule

/-- Price the actual collared chart contact with the same parameter
chosen before the angular nodes. The second estimate spends only the
count growth of the selected order, thus avoiding a second charge for
a gain that has already been used. -/
theorem registered_elected_slot_moments
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (k m N J ℓ : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (early rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (count slots : ℕ) (pre : ℝ) (mass intensity shape frequency : ℝ≥0)
    (e : OpenPartialHomeomorph M (CriticalEmbedding.E n)) (mask : M → ℝ)
    {B : Set (CriticalEmbedding.E n)} (inside : B ⊆ e.target)
    (contact : (tsupport mask ∩ (e.symm '' B)).Nonempty) (c z : CriticalEmbedding.E n) :
    let rect := registeredPrimaryRectangles ids N J ℓ
    let K := registeredPrimaryReserve ids N J ℓ
    let base := registeredReservedSeed det K
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := registeredCalibratedStart (q:=q) tensor dual basis geo k m early base d power
    let raw := registeredPhysicalAtomsFrom geo k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let costs := actual.physicalAtlasPrices site.atlas site.window site.closed site.inside k m
    let growth := fun i : Fin 2 => ((i.val+1:ℕ):ℝ≥0)*costs.primaryCount.loss
    let h₀ := site.amplitude
    let A := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let radius := 2*(A*((2*((n:ℝ)+1))*Real.sqrt (h₀^(blockExponent k))))
    let H := 1+8*A*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    ∀ x : ℝ, x = blockExponent k ∨ x = blockExponent k+2*P.β →
      let width := Real.sqrt (h₀^x)
      let R := max 1 ((radius+dist z c)/width)
      B ⊆ Metric.closedBall c (Real.sqrt (n:ℝ)*(width*(2/h₀^P.β))) →
      tsupport (e.target.indicator (mask ∘ (e.symm : CriticalEmbedding.E n → M))) ⊆
        Metric.ball z radius →
      ∀ s : ℕ, (∏ j, R^((rect j).sup Prod.fst))*(h₀^(-P.η))^s ≤
        H^K*h₀^(-(((s+1:ℕ):ℝ)*P.η)) ∧
      ∀ i, ((s+1:ℕ):ℝ) ≤ (growth i:ℝ) →
        (∏ j, R^((rect j).sup Prod.fst))*(h₀^(-P.η))^s ≤ H^K*h₀^(-(growth i:ℝ)*(P.β+P.η)) := by
  intro rect K base geo P raw actual costs growth h₀ A radius H x band width R reach held
  have bound := (registered_slot_moment_price site P band e mask inside contact c z reach held).2.2
  have elected : nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n) = P :=
    (registered_physical_election_from (q:=q) tensor dual basis geo k m count slots
      base d power pre mass intensity shape frequency early rates).2.1
  have amount : ((costs.mean 1).loss:ℝ) = (K:ℝ) := by
    exact (congrArg (fun x : ℝ≥0 => (x:ℝ)) (registered_reserved_seed_loss det K)).trans
      (NNReal.coe_natCast K)
  have pay := original_prepaid_second_mean_loss (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q)
    (Manifold₁:=M) tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n)
  simp only [elected] at pay
  have one : 1 ≤ A := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose_spec.1
  have nonneg : 0 ≤ H := by
    have : 0 ≤ A := zero_le_one.trans one
    unfold H
    positivity
  exact pay.2 ℓ rect amount.ge h₀ R H site.positive site.small nonneg bound

#print axioms registered_elected_slot_moments

/-- Count growth in the actual purchased atlas dominates two
spatial powers per dimension for every order of the mean. -/
theorem registered_reserved_count_growth
    (k m count slots : ℕ) (det : Fin 3 → Pos) (reserve d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let base := registeredReservedSeed det reserve
    let raw := registeredPhysicalAtomsFrom geometry k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let costs := actual.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside k m
    ∀ i : Fin 2, ∀ s : ℕ, s+1 ≤ (i.val+1)*(2*n) →
      ((s+1:ℕ):ℝ) ≤ (((i.val+1:ℕ):ℝ≥0)*costs.primaryCount.loss:ℝ≥0) := by
  intro base raw actual costs i s small
  have paid : 2*(n:ℝ) ≤ (costs.primaryCount.loss:ℝ) :=
    (registered_reserved_atoms_paid geometry k m count slots reserve det d power pre
      mass intensity shape frequency).2.2.2.2.2.1
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  apply le_trans _ (mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg _))
  exact_mod_cast small

#print axioms registered_reserved_count_growth

/-- The rotating window asks for grade+4, including the cutoff. The
section sum at grade+3 has exactly these derivatives. The earlier
velocity also covers all later source orders, including the exit. -/
theorem registered_primary_rotation_orders
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (base depth N ℓ : ℕ) :
    let grade := quarticFeedbackBase base depth
    let J := grade 0+3
    let extra := registeredPrimarySectionSlots ids
    let profile := fun p => registeredPrimaryOrder ids extra N J (ℓ-p)
    let need := registeredPrimaryOrder ids extra N J (ℓ+1)
    (∀ i : Fin 3, ∀ p, grade i+4 ≤ profile p+1 ∧ profile p+1 ≤ need) ∧
      (∀ i k : Fin 3, i < k →
        quarticFeedbackSourceOrder base depth k ≤ grade i+2) ∧
      (∀ i : Fin 2,
        quarticFeedbackSourceOrder base depth i.succ = grade i.castSucc+2) := by
  intro grade J extra profile need
  refine ⟨?_,quarticFeedback_earlier_order base depth,
    fun i => (quarticFeedback_successive_orders base depth i).symm⟩
  intro i p
  have below : grade i ≤ grade 0 := by
    fin_cases i <;> simp [grade,quarticFeedbackBase] <;> omega
  obtain ⟨lo,hi⟩ := (registered_primary_profile_orders ids N J ℓ).2.1 p
  have order : grade i+3 ≤ profile p := (Nat.add_le_add_right below 3).trans lo
  exact ⟨Nat.succ_le_succ order,hi⟩

/-- The direct section alone costs one derivative at every step.
Consequently the high order of the Hermite source cannot be inferred
from the ordinary quartic source receipt at the same depth. -/
theorem registered_primary_source_order_gap
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (base depth N : ℕ) :
    let J := quarticFeedbackBase base depth 0+3
    let extra := registeredPrimarySectionSlots ids
    let need := registeredPrimaryOrder ids extra N J (depth+1)
    quarticFeedbackSourceOrder base depth 0 < need := by
  intro J extra need
  have lower (k : ℕ) : J+k ≤ registeredPrimaryOrder ids extra N J k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      let m := registeredPrimaryOrder ids extra N J k
      have mem : (m,m+1) ∈ registeredPrimaryRequest ids extra m :=
        Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
      rw [registeredPrimaryOrder]
      exact (Nat.succ_le_succ ih).trans
        ((Finset.le_sup (f:=Prod.snd) mem).trans (le_max_right _ _))
  exact lower (depth+1)

#print axioms registered_primary_rotation_orders
#print axioms registered_primary_source_order_gap

/-- A numerical choice before the Gaussian election. Seven spare
moments at exponent e/5120 leave the same exponent as the movement
on a ball enlarged by e/5120 inside the e/640 window. After one
spectral loss, twice the native number of steps still gives power 3. -/
theorem registered_primary_annular_exponents
    (n stage : ℕ) (inventory : ℝ) (nn : 0 ≤ inventory) :
    let par := physicalSamplingParameters n stage inventory nn
    let depth := nativeGridFeedbackDepth n stage
    let δ₀ := blockExponent stage/5120
    let gain := 7*δ₀-par.η
    let ℓ := 2*depth+1
    7*δ₀ = blockExponent stage/640-δ₀ ∧
      0 < gain ∧ 3 ≤ gain*((ℓ+1:ℕ):ℝ) := by
  intro par depth δ₀ gain ℓ
  have eta : par.η ≤ blockExponent stage/8192 :=
    (feedbackSamplingEta_spec n stage nn).2.1
  have enough : physicalFeedbackGain stage ≤ 2*gain := by
    unfold physicalFeedbackGain physicalFeedbackMargin gain δ₀
    linarith only [eta,blockExponent_pos stage]
  have pos : 0 < gain := by linarith only [enough,physicalFeedbackGain_pos stage]
  refine ⟨by unfold δ₀; ring,pos,?_⟩
  have step : 3 ≤ physicalFeedbackGain stage*((depth+1:ℕ):ℝ) :=
    (nativeGridFeedbackDepth_spec n stage).2
  apply (step.trans (mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg _))).trans_eq
  unfold ℓ
  push_cast
  ring

#print axioms registered_primary_annular_exponents

/-- The unweighted table in registered_harmonic_leading_table at
grade+4 is a subtable of the first Hermite box. The direct section
uses the indicated range, with the very same input rectangle. -/
theorem registered_primary_rotating_table
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (base depth N ℓ : ℕ) :
    let grade := quarticFeedbackBase base depth
    let J := grade 0+3
    let extra := registeredPrimarySectionSlots ids
    let prior := fun i => registeredPrimaryOrder ids extra N J (ℓ+1-i)
    let rect := registeredPrimaryRectangles ids N J ℓ
    ∀ (i : Fin (ℓ+1)) (t : Fin 3),
      let out := Finset.Iic (0,grade t+4)
      let req := out.biUnion fun p => ids p.1 p.2
      req ⊆ rect i ∧ req.sup Prod.snd ≤ prior i.val ∧
      ∀ l ∈ Finset.range (grade t+3+2),
        (0,l) ∈ rect i ∧ l ≤ prior i.val := by
  intro grade J extra prior rect i t out req
  have below : grade t+3 ≤ prior (i.val+1) := by
    have h := ((registered_primary_rotation_orders ids base depth N ℓ).1 t i.val).1
    unfold prior
    rw [show ℓ+1-(i.val+1) = ℓ-i.val by omega]
    exact Nat.le_of_succ_le_succ h
  obtain ⟨_,parts,direct⟩ :=
    registered_primary_hermite_inputs ids N J ℓ i (grade t+3) below
  have inc : req ⊆ rect i := by
    intro z hz
    obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
    have small : p ≤ (0,grade t+4) := Finset.mem_Iic.mp hp
    have first : p ∈ Finset.Iic (grade t+3+2,grade t+3+1) :=
      Finset.mem_Iic.mpr (small.trans ⟨Nat.zero_le _,le_rfl⟩)
    exact (parts p (Finset.mem_union_left _ first)).1 hz
  have der : (rect i).sup Prod.snd ≤ prior i.val :=
    ((registered_primary_rectangles_fit ids N J ℓ).2 i).2.2.2.1
  have sub : req.sup Prod.snd ≤ (rect i).sup Prod.snd := Finset.sup_mono inc
  refine ⟨inc,sub.trans der,?_⟩
  intro l hl
  have read := direct 0 (Nat.zero_le _) l hl
  exact ⟨read.1,read.2.2⟩

#print axioms registered_primary_rotating_table

/-- The largest observed ratio is itself an observed ratio. The choice
works simultaneously for all smaller input moments, including zero. -/
theorem registered_slot_product_le_peak {ℓ : ℕ}
    (rect : Fin (ℓ+1) → Finset (ℕ × ℕ)) (R : Fin (ℓ+1) → ℝ)
    (one : ∀ j, 1 ≤ R j) :
    ∃ r : Fin (ℓ+1), ∀ p : Fin (ℓ+1) → ℕ,
      (∀ j, p j ≤ (rect j).sup Prod.fst) →
      (∏ j, (R j)^(p j)) ≤ ∏ j, (R r)^((rect j).sup Prod.fst) := by
  obtain ⟨r,_,top⟩ := Finset.exists_max_image Finset.univ R ⟨0,Finset.mem_univ _⟩
  refine ⟨r,?_⟩
  intro p hp
  apply Finset.prod_le_prod₀
  · exact fun j _ => pow_nonneg (zero_le_one.trans (one j)) _
  · intro j _
    exact (pow_le_pow_left₀ (zero_le_one.trans (one j)) (top j (Finset.mem_univ _)) (p j)).trans
      (pow_le_pow_right₀ (one r) (hp j))

#print axioms registered_slot_product_le_peak

/-- Each contact uses its own band, chart, center and radius ratio.
The elected parameter uses the full reserve, whereas the chart constant
is raised only to the sum of the moments of the rectangles in use. -/
theorem registered_varying_slot_moments
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (k m N J ℓ : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (reserve : ℕ) (covered : registeredPrimaryReserve ids N J ℓ ≤ reserve)
    (early rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (count slots : ℕ) (pre : ℝ) (mass intensity shape frequency : ℝ≥0)
    (e : Fin (ℓ+1) → OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (mask : Fin (ℓ+1) → M → ℝ)
    {B : Fin (ℓ+1) → Set (CriticalEmbedding.E n)}
    (inside : ∀ j, B j ⊆ (e j).target)
    (contact : ∀ j, (tsupport (mask j) ∩ ((e j).symm '' B j)).Nonempty)
    (c z : Fin (ℓ+1) → CriticalEmbedding.E n) :
    let rect := registeredPrimaryRectangles ids N J ℓ
    let K := registeredPrimaryReserve ids N J ℓ
    let base := registeredReservedSeed det reserve
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let P := registeredCalibratedStart (q:=q) tensor dual basis geo k m early base d power
    let raw := registeredPhysicalAtomsFrom geo k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let costs := actual.physicalAtlasPrices site.atlas site.window site.closed site.inside k m
    let growth := fun i : Fin 2 => ((i.val+1:ℕ):ℝ≥0)*costs.primaryCount.loss
    let h₀ := site.amplitude
    let A := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let radius := 2*(A*((2*((n:ℝ)+1))*Real.sqrt (h₀^(blockExponent k))))
    let H := 1+8*A*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    ∀ x : Fin (ℓ+1) → ℝ, (∀ j, x j = blockExponent k ∨ x j = blockExponent k+2*P.β) →
      let width := fun j => Real.sqrt (h₀^(x j))
      let R := fun j => max 1 ((radius+dist (z j) (c j))/width j)
      (∀ j, B j ⊆ Metric.closedBall (c j) (Real.sqrt (n:ℝ)*(width j*(2/h₀^P.β)))) →
      (∀ j, tsupport ((e j).target.indicator (mask j ∘ ((e j).symm : CriticalEmbedding.E n → M))) ⊆
        Metric.ball (z j) radius) →
      (∀ j, ∀ a : ℕ, (R j)^a ≤ H^a*h₀^(-((a:ℝ)*P.β))) ∧
      ∀ p : Fin (ℓ+1) → ℕ, (∀ j, p j ≤ (rect j).sup Prod.fst) →
      ∀ s : ℕ, (∏ j, (R j)^(p j))*(h₀^(-P.η))^s ≤
        H^K*h₀^(-(((s+1:ℕ):ℝ)*P.η)) ∧
      ∀ i, ((s+1:ℕ):ℝ) ≤ (growth i:ℝ) →
        (∏ j, (R j)^(p j))*(h₀^(-P.η))^s ≤ H^K*h₀^(-(growth i:ℝ)*(P.β+P.η)) := by
  intro rect K base geo P raw actual costs growth h₀ A radius H x band width R reach held
  have step (j : Fin (ℓ+1)) : ∀ a : ℕ, (R j)^a ≤ H^a*h₀^(-((a:ℝ)*P.β)) :=
    (registered_slot_moment_price site P (band j) (e j) (mask j) (inside j)
      (contact j) (c j) (z j) (reach j) (held j)).2.2
  refine ⟨step,?_⟩
  obtain ⟨r,peak⟩ := registered_slot_product_le_peak rect R (fun _ => le_max_left _ _)
  have elected : nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n) = P :=
    (registered_physical_election_from (q:=q) tensor dual basis geo k m count slots
      base d power pre mass intensity shape frequency early rates).2.1
  have amount : ((costs.mean 1).loss:ℝ) = (reserve:ℝ) := by
    exact (congrArg (fun x : ℝ≥0 => (x:ℝ)) (registered_reserved_seed_loss det reserve)).trans
      (NNReal.coe_natCast reserve)
  have fit : (K:ℝ) ≤ ((costs.mean 1).loss:ℝ) := by
    rw [amount]
    exact Nat.cast_le.mpr covered
  have pay := original_prepaid_second_mean_loss (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q)
    (Manifold₁:=M) tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n)
  simp only [elected] at pay
  have one : 1 ≤ A := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose_spec.1
  have nonneg : 0 ≤ H := by
    have : 0 ≤ A := zero_le_one.trans one
    unfold H
    positivity
  intro p hp s
  have paid := pay.2 ℓ rect fit h₀ (R r) H site.positive site.small nonneg (step r) s
  have reduced := mul_le_mul_of_nonneg_right (peak p hp)
    (pow_nonneg (Real.rpow_nonneg site.positive.le (-P.η)) s)
  exact ⟨reduced.trans paid.1,fun i hi => reduced.trans (paid.2 i hi)⟩

#print axioms registered_varying_slot_moments

/-- One more rectangle at the input end pays for the derivative order of
the whole chain. Dropping its head leaves exactly the original moments. -/
theorem registered_primary_guard (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let K := registeredPrimaryReserve ids N J ℓ
    let reserve := registeredPrimaryReserve ids N J (ℓ+1)
    J + (ℓ+1) ≤ need ∧ need + K ≤ reserve := by
  intro need K reserve
  let order := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J
  have step (j : ℕ) : order j + 1 ≤ order (j+1) := by
    have nextOrder := ((registered_primary_orders ids (registeredPrimarySectionSlots ids)
      N J (j+1)).2.2 0 (Nat.succ_pos j)).2.2.2
    simpa only [Nat.sub_zero,Nat.add_sub_cancel,order] using nextOrder
  have depth (j : ℕ) : J + j ≤ order j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (Nat.succ_le_succ ih).trans (step j)
  refine ⟨depth (ℓ+1),?_⟩
  let rect := registeredPrimaryRectangles ids N J (ℓ+1)
  have mem : (need,need+1) ∈ rect 0 :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have head : need ≤ (rect 0).sup Prod.fst := Finset.le_sup (f:=Prod.fst) mem
  have tail (i : Fin (ℓ+1)) : rect i.succ = registeredPrimaryRectangles ids N J ℓ i := by
    dsimp only [rect,registeredPrimaryRectangles,Fin.val_succ]
    rw [show ℓ+1-(i.val+1) = ℓ-i.val by omega]
  change need + K ≤ ∑ i, (rect i).sup Prod.fst
  rw [Fin.sum_univ_succ]
  simp only [tail]
  exact Nat.add_le_add_right head K

#print axioms registered_primary_guard

/-- The fourth inventory entry contains the second mean in the third
velocity and then in the first Gram term. Keep all four primary counts. -/
theorem registered_second_mean_four_counts
    (k m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) :
    let P := nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis k m rates costs (nativeGridCountRate L n)
    (4*(costs.primaryCount.loss:ℝ) + ((costs.mean 1).loss:ℝ)) * (P.β+P.η) ≤ 1/160 := by
  intro P
  let depth := nativeGridFeedbackDepth n k
  let count := nativeGridCountRate L n
  let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis m depth rates costs count
  let fees := nativeGridParameterLoss (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis k m rates costs count
  have folded (N : ℕ) (mask U V W : ForcingSeedRate) :
      W.loss ≤ (foldedPhysicalSeedRate tensor N 1 mask U V W 2).loss := by
    let Q := quarticGramSeedRate N U V W 2
    have gram : W.loss ≤ (seedGramRate N U W).loss :=
      le_add_of_nonneg_left (show 0 ≤ (0:ℝ≥0)+U.loss from bot_le)
    have inGram : W.loss ≤ Q.loss := by
      change W.loss ≤ max (max (seedGramRate N U W).loss (seedGramRate N W U).loss)
        (seedGramRate N V V).loss
      exact gram.trans ((le_max_left _ _).trans (le_max_left _ _))
    change W.loss ≤ (0 + mask.loss) + max Q.loss Q.loss
    rw [zero_add,max_self]
    exact inGram.trans (le_add_of_nonneg_left bot_le)
  let word₁ := (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis (rates 1) (quarticFeedbackBase m depth 1) depth (costs.det 1)).2
  let rest₁ := mixedActiveSeedRate 3 costs.primaryCount (ForcingSeedRate.fixed count)
    ((ForcingSeedRate.fixed (costs.chart 1)).times ((book.1 1).positiveRate.times word₁))
  have third : book.2 2 = (costs.mean 1).plus rest₁ := rfl
  have carried : (costs.mean 1).loss ≤ (book.2 2).loss := by
    rw [third]
    change (costs.mean 1).loss ≤ max (costs.mean 1).loss rest₁.loss
    exact le_max_left _ _
  have source : (costs.mean 1).loss ≤ (book.1 2).loss := by
    have stage : book.1 2 = foldedPhysicalSeedRate tensor
        (quarticFeedbackSourceOrder m depth 2) 1 (costs.mask 2)
        (book.2 0) (book.2 1) (book.2 2) 2 :=
      prepaidGridBook_stage (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
        tensor dual basis m depth rates costs count 2
    rw [stage]
    exact carried.trans (folded (quarticFeedbackSourceOrder m depth 2) (costs.mask 2)
      (book.2 0) (book.2 1) (book.2 2))
  have paid := physicalSamplingParameters_fee n k Finset.univ fees (Finset.mem_univ (2 : Fin 3))
  change (4*(costs.primaryCount.loss:ℝ) + ((book.1 2).loss:ℝ)) * (P.β+P.η) ≤ 1/160 at paid
  exact (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (NNReal.coe_le_coe.mpr source))
    (add_nonneg P.beta_pos.le P.eta_pos.le)).trans paid

#print axioms registered_second_mean_four_counts

/-- Spend the guarded purchase on the actual table, with arbitrary late
prices. The auxiliary quadrature order already dominates the Hermite
input. This also pays one spectral loss per step without an assumption
on the number of occupied letters. -/
theorem registered_guarded_table_loss
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ k m : ℕ)
    (early rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (count slots : ℕ) (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let K := registeredPrimaryReserve ids N J ℓ
    let reserve := registeredPrimaryReserve ids N J (ℓ+1)
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let base := registeredReservedSeed det reserve
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early base d power
    let raw := registeredPhysicalAtomsFrom geometry k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let costs := actual.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside k m
    let C := (costs.primaryCount.loss:ℝ)
    (K:ℝ)*P.β < P.η ∧
    (∀ a : ℕ, (9/8:ℝ) < P.β*((a:ℝ)+1) → need ≤ a) ∧
    ∀ s : ℕ, s ≤ ℓ+1 →
      (K:ℝ)*P.β + (s:ℝ)*P.η + 4*C*(P.β+P.η) ≤ 1/160 := by
  intro K reserve need base P raw actual costs C
  obtain ⟨depth,pad⟩ := registered_primary_guard ids N J ℓ
  change J + (ℓ+1) ≤ need at depth
  change need + K ≤ reserve at pad
  have elected : nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n) = P :=
    (registered_physical_election_from (q:=q) tensor dual basis geometry k m count slots
      base d power pre mass intensity shape frequency early rates).2.1
  have amount : ((costs.mean 1).loss:ℝ) = (reserve:ℝ) :=
    (congrArg (fun x : ℝ≥0 => (x:ℝ)) (registered_reserved_seed_loss det reserve)).trans
      (NNReal.coe_natCast reserve)
  have paid := registered_second_mean_four_counts (q:=q) (L:=L) (M:=M)
    tensor dual basis k m (fun i => (rates i).buffered) costs
  simp only [elected,amount] at paid
  change (4*C+(reserve:ℝ))*(P.β+P.η) ≤ 1/160 at paid
  have kfit : (K:ℝ) ≤ (reserve:ℝ) := Nat.cast_le.mpr ((Nat.le_add_left _ _).trans pad)
  have nfit : (need:ℝ) ≤ (reserve:ℝ) := Nat.cast_le.mpr ((Nat.le_add_right _ _).trans pad)
  have strict := (registered_reserved_spatial_loss (q:=q) tensor dual basis geometry k m
    early det d power reserve).1
  have pos : 0 ≤ C := costs.primaryCount.loss.property
  refine ⟨(mul_le_mul_of_nonneg_right kfit P.beta_pos.le).trans_lt strict,?_,?_⟩
  · intro a large
    have small : (need:ℝ)*P.β ≤ 1/160 := by
      apply le_trans _ paid
      exact mul_le_mul (nfit.trans (le_add_of_nonneg_left (by positivity)))
        (le_add_of_nonneg_right P.eta_pos.le) P.beta_pos.le (by positivity)
    have lt : (need:ℝ)*P.β < ((a+1:ℕ):ℝ)*P.β := by
      rw [Nat.cast_add,Nat.cast_one,mul_comm ((a:ℝ)+1)]
      exact (small.trans_lt (by norm_num : (1/160:ℝ) < 9/8)).trans large
    have lt' := lt_of_mul_lt_mul_right lt P.beta_pos.le
    exact Nat.le_of_lt_succ (show need < a+1 by exact_mod_cast lt')
  · intro s hs
    have sfit : (s:ℝ) ≤ (reserve:ℝ) :=
      (Nat.cast_le.mpr (hs.trans ((Nat.le_add_left _ _).trans depth))).trans nfit
    linarith only [paid,mul_le_mul_of_nonneg_right kfit P.beta_pos.le,
      mul_le_mul_of_nonneg_right sfit P.eta_pos.le]

#print axioms registered_guarded_table_loss

/-- The scheduled terminal order includes three additional derivatives.
They also fit at the other band, before changing any parameters. -/
theorem registered_primary_transit_guard (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N g ℓ : ℕ) :
    let J := g+3
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let reserve := registeredPrimaryReserve ids N J (ℓ+1)
    need+3 ≤ reserve ∧ ℓ+1+6 ≤ reserve := by
  intro J need reserve
  have first (L : ℕ) : J ≤ registeredPrimaryReserve ids N J L := by
    cases L with
    | zero =>
      let rect := registeredPrimaryRectangles ids N J 0
      have mem : (J,J+1) ∈ rect 0 := Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
      change J ≤ ∑ i, (rect i).sup Prod.fst
      rw [Fin.sum_univ_one]
      exact Finset.le_sup (f:=Prod.fst) mem
    | succ L =>
      obtain ⟨lo,hi⟩ := registered_primary_guard ids N J L
      exact (Nat.le_add_right J (L+1)).trans (lo.trans ((Nat.le_add_right _ _).trans hi))
  obtain ⟨depth,pad⟩ := registered_primary_guard ids N J ℓ
  change J + (ℓ+1) ≤ need at depth
  change need + registeredPrimaryReserve ids N J ℓ ≤ reserve at pad
  have base : 3 ≤ J := Nat.le_add_left 3 g
  have top := (Nat.add_le_add_left (base.trans (first ℓ)) need).trans pad
  exact ⟨top,by omega⟩

#print axioms registered_primary_transit_guard

/-- The actual second mean has enough room even if all four count
factors have already been priced at beta plus eta. Charge four further
crossings up to the full reserve without a second purchase. -/
theorem registered_guarded_table_transit
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N g ℓ k m : ℕ)
    (early rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (count slots : ℕ) (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let J := g+3
    let K := registeredPrimaryReserve ids N J ℓ
    let reserve := registeredPrimaryReserve ids N J (ℓ+1)
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let base := registeredReservedSeed det reserve
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early base d power
    let raw := registeredPhysicalAtomsFrom geometry k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let costs := actual.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside k m
    let C := (costs.primaryCount.loss:ℝ)
    need+3 ≤ reserve ∧
    ∀ r s : ℕ, r ≤ reserve → s ≤ ℓ+1 →
      (K:ℝ)*P.β + (s:ℝ)*P.η + 4*(C*(P.β+P.η)+(r:ℝ)*P.β) ≤ 1/160 := by
  intro J K reserve need base P raw actual costs C
  have pad := (registered_primary_guard ids N J ℓ).2
  change need + K ≤ reserve at pad
  have elected : nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis k m (fun i => (rates i).buffered) costs (nativeGridCountRate L n) = P :=
    (registered_physical_election_from (q:=q) tensor dual basis geometry k m count slots
      base d power pre mass intensity shape frequency early rates).2.1
  have amount : ((costs.mean 1).loss:ℝ) = (reserve:ℝ) :=
    (congrArg (fun x : ℝ≥0 => (x:ℝ)) (registered_reserved_seed_loss det reserve)).trans
      (NNReal.coe_natCast reserve)
  have paid := registered_second_mean_four_counts (q:=q) (L:=L) (M:=M)
    tensor dual basis k m (fun i => (rates i).buffered) costs
  simp only [elected,amount] at paid
  change (4*C+(reserve:ℝ))*(P.β+P.η) ≤ 1/160 at paid
  have strict := (registered_reserved_spatial_loss (q:=q) tensor dual basis geometry k m
    early det d power reserve).1
  change (reserve:ℝ)*P.β < P.η at strict
  have kfit : (K:ℝ) ≤ (reserve:ℝ) := Nat.cast_le.mpr ((Nat.le_add_left _ _).trans pad)
  obtain ⟨room,depth⟩ := registered_primary_transit_guard ids N g ℓ
  change need+3 ≤ reserve at room
  change ℓ+1+6 ≤ reserve at depth
  refine ⟨room,?_⟩
  intro r s hr hs
  have rfit : (r:ℝ) ≤ (reserve:ℝ) := Nat.cast_le.mpr hr
  have sfit : (s:ℝ)+4 ≤ (reserve:ℝ) := by
    exact_mod_cast (show s+4 ≤ reserve by omega)
  linarith only [paid,strict,mul_le_mul_of_nonneg_right kfit P.beta_pos.le,
    mul_le_mul_of_nonneg_right rfit P.beta_pos.le,mul_le_mul_of_nonneg_right sfit P.eta_pos.le]

#print axioms registered_guarded_table_transit

/-- Combine the observed moments, the successive spectral losses and
the count loss in a single exponent, without bounding the length of
the chain by the count. -/
theorem registered_slot_product_joint {ℓ : ℕ}
    (rect : Fin (ℓ+1) → Finset (ℕ × ℕ)) (R : Fin (ℓ+1) → ℝ)
    (p : Fin (ℓ+1) → ℕ) (h H β η C : ℝ) (s : ℕ)
    (hp : 0 < h) (small : h ≤ 1) (hn : 0 ≤ H) (one : ∀ j, 1 ≤ R j)
    (orders : ∀ j, p j ≤ (rect j).sup Prod.fst)
    (step : ∀ j, ∀ a : ℕ, (R j)^a ≤ H^a*h^(-((a:ℝ)*β))) :
    let K := ∑ j, (rect j).sup Prod.fst
    (K:ℝ)*β + (s:ℝ)*η + 4*C*(β+η) ≤ 1/160 →
      (∏ j, (R j)^(p j))*(h^(-η))^s*h^(-(4*C*(β+η))) ≤ H^K*h^(-(1:ℝ)/160) := by
  intro K joint
  obtain ⟨r,peak⟩ := registered_slot_product_le_peak rect R one
  have chain : (∏ j, (R r)^((rect j).sup Prod.fst)) = (R r)^K :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun j => (rect j).sup Prod.fst) (R r)
  have moments := (peak p orders).trans (chain.le.trans (step r K))
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right moments (pow_nonneg (Real.rpow_nonneg hp.le (-η)) s))
    (Real.rpow_nonneg hp.le (-(4*C*(β+η))))).trans
  rw [← Real.rpow_mul_natCast hp.le]
  simp only [mul_assoc,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [joint])) (pow_nonneg hn K)

#print axioms registered_slot_product_joint

/-- Spend the joint estimate on the measured final jet. Only the sum
of the chosen rectangle degrees occurs in the entrance threshold.
The radii, bands and test vectors do not enter that threshold. -/
theorem registered_joint_gain_paid_slots {ℓ : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (u v : CriticalEmbedding.E n)
    (J : ℕ) (old err : Pos)
    (rect : Fin (ℓ+1) → Finset (ℕ × ℕ)) (ρ : Fin (ℓ+1) → ℝ)
    (p : Fin (ℓ+1) → ℕ) (a H₀ β η C₀ : ℝ) (s : ℕ)
    (hp : 0 < a) (small : a ≤ 1) (hn : 0 ≤ H₀) (one : ∀ i, 1 ≤ ρ i)
    (orders : ∀ i, p i ≤ (rect i).sup Prod.fst)
    (step : ∀ i, ∀ b : ℕ, (ρ i)^b ≤ H₀^b*a^(-((b:ℝ)*β)))
    (P B R H C κ D₀ K : ℝ)
    (np : 0 ≤ P) (nr : 0 ≤ R) (hh : 0 ≤ H) (nc : 0 ≤ C)
    (nk : 0 ≤ κ) (nd : 0 ≤ D₀) (nn : 0 ≤ K)
    (base : doubleReturnResidualFee J P B R H C * (κ*(4*D₀))^(ℓ+1) ≤
      K*(a^(-η))^s*a^(-(4*C₀*(β+η)))) :
    let m := ∑ i, (rect i).sup Prod.fst
    let fixed := ‖Complex.reCLM‖*H₀^m*K*‖normalMeanStressReader j‖
    let scale := ∏ i, (ρ i)^(p i)
    let bill := doubleReturnResidualFee J P (scale*B) R H C
    let q₀ := j.symm (symmetricSquareProduct (CriticalEmbedding.E n) u v)
    (m:ℝ)*β + (s:ℝ)*η + 4*C₀*(β+η) ≤ 1/160 →
    a ≤ (registeredGainCut old err fixed : ℝ) →
    ∀ {U Z : Set (CriticalEmbedding.E n)} {d : Pos} {f : CriticalEmbedding.E n → ℝ},
      ForcingJet J d U Z f (‖Complex.reCLM‖*(bill*(κ*(4*D₀))^(ℓ+1)*a^(3:ℝ)*‖q₀‖)) →
      ForcingJet J d U Z f (a^(2:ℝ)*((err:ℝ)*‖u‖*‖v‖)) := by
  intro m fixed scale bill q₀ joint entered U Z d f jet
  have combined := registered_slot_product_joint rect ρ p a H₀ β η C₀ s
    hp small hn one orders step joint
  have wide : 1 ≤ scale := by
    unfold scale
    exact Finset.one_le_prod₀ fun i _ => one_le_pow₀ (one i)
  let boost := (κ*(4*D₀))^(ℓ+1)
  have positive : 0 ≤ boost := by unfold boost; positivity
  have cap : bill*boost ≤ K*(H₀^m*a^(-(1:ℝ)/160)) := by
    apply (mul_le_mul_of_nonneg_right (registered_gain_bill (B:=B) J np nr hh nc wide) positive).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left base (zero_le_one.trans wide)).trans
    calc
      _ = K*(scale*(a^(-η))^s*a^(-(4*C₀*(β+η)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left combined nn
  have cut := registered_gain_absorb (C:=fixed) (loss:=1/160) old err hp small (by norm_num) entered
  have slot : ‖q₀‖ ≤ ‖normalMeanStressReader j‖*‖u‖*‖v‖ :=
    Endpoint.charged_pivot_slot_bound j u v
  apply jet.increase
  calc
    _ ≤ ‖Complex.reCLM‖*(K*(H₀^m*a^(-(1:ℝ)/160))*a^(3:ℝ)*
        (‖normalMeanStressReader j‖*‖u‖*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg hp.le _)) slot
        (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = (fixed*a^(-((1:ℝ)/160))*a^(3:ℝ))*‖u‖*‖v‖ := by
      rw [neg_div]
      unfold fixed
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cut (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

#print axioms registered_joint_gain_paid_slots

/-- The first solve and the combined radius loss cost two spectral
powers. A subsequent solve following a physical gain costs no further
growth. Use the first estimate of registered_varying_slot_moments at
s+1 and registered_reserved_count_growth at 1. -/
theorem registered_home_slot_moments {k : ℕ}
    (P : PhysicalFeedbackParameters n k) {a H prod growth : ℝ} (s : ℕ)
    (hp : 0 < a) (small : a ≤ 1) (hn : 0 ≤ H) (two : 2 ≤ growth)
    (paid : prod*(a^(-P.η))^(s+1) ≤ H*a^(-(((s+1+1:ℕ):ℝ)*P.η))) :
    prod*(a^(-P.η))^(s+1)*(a^(physicalFeedbackGain k))^s ≤
      H*a^(-growth*(P.β+P.η)) := by
  have extra : 0 ≤ 2*(n:ℝ)*P.β :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) P.beta_pos.le
  have gain : P.η ≤ physicalFeedbackGain k := by
    unfold physicalFeedbackGain
    linarith only [extra,P.determinant_loss,P.eta_pos]
  have used := mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg s : 0 ≤ (s:ℝ))
  have room := mul_le_mul_of_nonneg_right two (add_nonneg P.beta_pos.le P.eta_pos.le)
  apply (mul_le_mul_of_nonneg_right paid
    (pow_nonneg (Real.rpow_nonneg hp.le (physicalFeedbackGain k)) s)).trans
  rw [mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ hn
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  push_cast
  linarith only [P.beta_pos,used,room]

#print axioms registered_home_slot_moments

/-- The demodulated velocity and the native reading have the same
affine profile price. Enlarging a profile by a factor at least one
therefore enlarges the unit by at most that factor. -/
theorem registered_home_unit_growth
    (g : ℕ) (A D₀ μ H axis p profile source cap seed factor fixed : ℝ)
    (ha : 0 ≤ A) (hd : 0 ≤ D₀) (hh : 0 ≤ H) (hx : 0 ≤ axis) (hp : 0 ≤ p)
    (nn : 0 ≤ source) (hs : 0 ≤ seed) (wide : 1 ≤ factor)
    (priced : profile ≤ factor*cap)
    (quote : registeredGaussianUnit g A D₀ μ H axis p cap source ≤ fixed) :
    seed*registeredGaussianUnit g A D₀ μ H axis p profile source ≤ seed*factor*fixed := by
  let slope := (1+(2:ℝ)^g*2*p)*(A*|μ|+D₀*(H+2*axis))
  let offset := (1+(2:ℝ)^g*2*p)*(D₀*(|(1/2:ℝ)|*source))
  have ns : 0 ≤ slope := by unfold slope; positivity
  have noff : 0 ≤ offset := by unfold offset; positivity
  have eq (u : ℝ) : registeredGaussianUnit g A D₀ μ H axis p u source =
      slope*u+offset := by
    unfold slope offset registeredGaussianUnit
    ring
  rw [eq] at quote
  rw [eq,mul_assoc seed]
  apply mul_le_mul_of_nonneg_left _ hs
  calc
    _ ≤ slope*(factor*cap)+factor*offset :=
      add_le_add (mul_le_mul_of_nonneg_left priced ns) (le_mul_of_one_le_left noff wide)
    _ = factor*(slope*cap+offset) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left quote (zero_le_one.trans wide)

#print axioms registered_home_unit_growth

/-- Combine the count growth and the unused spectral part of the
band conversion. The step bound is the first conclusion for the
product in registered_varying_slot_moments. -/
theorem registered_home_spectral_charge
    {a H prod β η growth : ℝ} {s grade : ℕ}
    (hp : 0 < a) (small : a ≤ 1) (hn : 0 ≤ H)
    (bp : 0 ≤ β) (ep : 0 ≤ η) (ng : 0 ≤ growth)
    (within : ((s+1:ℕ):ℝ) ≤ growth+((grade+2:ℕ):ℝ))
    (paid : prod*(a^(-η))^s ≤ H*a^(-(((s+1:ℕ):ℝ)*η))) :
    prod*(a^(-η))^s ≤ H*(a^(-growth*(β+η))*a^(-((grade+2:ℕ):ℝ)*η)) := by
  apply paid.trans
  rw [← Real.rpow_add hp]
  apply mul_le_mul_of_nonneg_left _ hn
  exact Real.rpow_le_rpow_of_exponent_ge hp small
    (by linarith only [mul_le_mul_of_nonneg_right within ep,mul_nonneg ng bp])

/-- The original count and the entire set of input moments are kept.
The band estimate uses beta alone, so the spectral factor of the same
Gaussian slot remains available to the demodulated home jet. -/
theorem registered_gaussian_across_bands_spectral
    {h δ e x y β η f seed d : ℝ} {g grade i : ℕ}
    (hp : 0 < h) (small : h ≤ 1) (dp : 0 < δ) (bp : 0 ≤ β) (ep : 0 ≤ η)
    (old : x = e ∨ x = e+2*β) (next : y = e ∨ y = e+2*β)
    (inside : δ ≤ h^x) (pos : 0 < d) (width : h^x ≤ 2*d^2)
    (incoming : ForcingSeedRate) (fixed : ℝ≥0) (le : g ≤ grade+2)
    (paid : incoming.Pays h δ (β+η) i seed) (nn : 0 ≤ f)
    (bound : d^3*f ≤ seed*h^(-((grade+2:ℕ):ℝ)*η)*(fixed:ℝ)) :
    (incoming.times (registeredGaussianSlot grade fixed)).Pays h δ (β+η) (i+1)
      ((max 1 (Real.sqrt (h^y)/d))^g*f) := by
  let weight := seed*h^(-((grade+2:ℕ):ℝ)*η)
  have nw : 0 ≤ weight := mul_nonneg paid.nonneg (Real.rpow_nonneg hp.le _)
  let unit := ForcingSeedRate.fixed (⟨weight,nw⟩ : ℝ≥0)
  have eq : unit.value h δ (β+0) 0 = weight := by
    simp [unit,ForcingSeedRate.fixed,ForcingSeedRate.value]
  have localPaid : unit.Pays h δ (β+0) 0 weight := ⟨nw,eq.ge⟩
  have narrow := registered_gaussian_across_bands hp small dp bp (le_refl (0:ℝ))
    old next inside pos width unit fixed le localPaid nn bound
  apply paid.mul_slot hp dp narrow.nonneg
  apply narrow.bound.trans_eq
  rw [ForcingSeedRate.value_times unit (registeredGaussianSlot grade fixed) hp dp (β+0) 0 1,eq]
  have loss : ((registeredGaussianSlot grade fixed).loss:ℝ) = ((grade+2:ℕ):ℝ) :=
    NNReal.coe_natCast _
  unfold weight
  simp only [ForcingSeedRate.value,loss,add_zero]
  rw [show -((grade+2:ℕ):ℝ)*(β+η) = -((grade+2:ℕ):ℝ)*β + -((grade+2:ℕ):ℝ)*η by ring,
    Real.rpow_add hp]
  ring

#print axioms registered_home_spectral_charge
#print axioms registered_gaussian_across_bands_spectral

/-- Each charged rectangle contains the direct section at order at
least J. In the double-depth schedule this pays at least eight J. -/
theorem registered_home_double_reserve (n r m N : ℕ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) :
    let depth := nativeGridFeedbackDepth n r
    let J := quarticFeedbackBase m depth 0+3
    let ℓ := 2*depth+1
    8*J ≤ registeredPrimaryReserve ids N J (ℓ+1) := by
  intro depth J ℓ
  have large : 3 ≤ depth := by
    by_contra h
    have bound : ((nativeGridFeedbackDepth n r+1:ℕ):ℝ) ≤ 3 := by
      change ((depth+1:ℕ):ℝ) ≤ 3
      exact_mod_cast (show depth + 1 ≤ 3 by omega)
    have tiny : physicalFeedbackMargin r ≤ (32/10000)*(1/32768:ℝ) :=
      mul_le_mul_of_nonneg_left (blockExponent_le r) (by norm_num)
    have upper := mul_le_mul bound tiny (physicalFeedbackMargin_pos r).le (by norm_num)
    linarith only [upper,(nativeGridFeedbackDepth_spec n r).1]
  let rect := registeredPrimaryRectangles ids N J (ℓ+1)
  have each (i : Fin (ℓ+1+1)) : J ≤ (rect i).sup Prod.fst := by
    let rem := ℓ+1-i.val
    let t := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J rem
    have lo : J ≤ t := by
      have data := registered_primary_orders ids (registeredPrimarySectionSlots ids) N J rem
      simpa only [Nat.sub_zero,t] using data.1.ge.trans (data.2.1 rem)
    have mem : (t,t+1) ∈ rect i :=
      Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
    exact lo.trans (Finset.le_sup (f:=Prod.fst) mem)
  calc
    _ ≤ (ℓ+1+1)*J := Nat.mul_le_mul_right J (by unfold ℓ; omega)
    _ = ∑ _i : Fin (ℓ+1+1), J := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => each i

/-- If the unused second mean can carry the singleton charge, spend
one depth there. Otherwise keep exactly the original count growth. -/
def registeredHomeGrowth (i : Fin 2) (depth grade : ℕ) (count source mean : ℝ≥0) : ℝ≥0 :=
  if count + (source+(depth:ℝ≥0)+((grade+2:ℕ):ℝ≥0)) ≤ mean then
    (depth:ℝ≥0)
  else ((i.val+1:ℕ):ℝ≥0)*count

/-- Either the spare two counts suffice or the second mean does.
The source formula comes from the two ordered Gram products. -/
theorem registered_home_double_grade (m depth : ℕ) (i : Fin 2) (C src mean : ℝ≥0)
    (bill : i = 1 →
      src = C+((m+5+3*depth:ℕ):ℝ≥0) +
        (2*C+((C+((m+5+3*depth:ℕ):ℝ≥0)+(C+((m+5+3*depth:ℕ):ℝ≥0))) +
          ((quarticFeedbackBase m depth 0+2:ℕ):ℝ≥0))))
    (reserve : i = 1 → ((8*(quarticFeedbackBase m depth 0+3):ℕ):ℝ≥0) ≤ mean)
    {s : ℕ} (steps : s ≤ 2*depth+2) :
    let g := quarticFeedbackBase m depth i.castSucc
    let growth := registeredHomeGrowth i depth g C src mean
    ((s+1:ℕ):ℝ) ≤ (growth:ℝ)+((g+2:ℕ):ℝ) := by
  intro g growth
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with hi | hi
  · have enough : s+1 ≤ g+2 := by
      simp only [g,hi]
      change s+1 ≤ quarticFeedbackBase m depth 0 + 2
      rw [(quarticFeedbackBase_values m depth).1]
      omega
    exact (Nat.cast_le.mpr enough).trans (le_add_of_nonneg_left growth.property)
  have gEq : g = m+(depth+1) := by
    unfold g
    rw [hi]
    exact (quarticFeedbackBase_values m depth).2.1
  have amount := reserve hi
  have receipt := bill hi
  have full : (depth:ℝ≥0) ≤ growth := by
    unfold growth registeredHomeGrowth
    split
    · exact le_rfl
    · rename_i no
      have short : mean < C+(src+(depth:ℝ≥0)+((g+2:ℕ):ℝ≥0)) := lt_of_not_ge no
      rw [hi]
      change (depth:ℝ≥0) ≤ ((2:ℕ):ℝ≥0)*C
      rw [receipt,gEq,(quarticFeedbackBase_values m depth).1] at short
      rw [(quarticFeedbackBase_values m depth).1] at amount
      have high : ((8*(m+2*(depth+1)+3):ℕ):ℝ) ≤ (mean:ℝ) := by exact_mod_cast amount
      have low := NNReal.coe_le_coe.mpr short.le
      apply NNReal.coe_le_coe.mp
      push_cast at low high ⊢
      linarith only [low,high,Nat.cast_nonneg (α:=ℝ) m]
  have enough : s+1 ≤ depth+(g+2) := by omega
  have order : ((s+1:ℕ):ℝ) ≤ (depth:ℝ)+((g+2:ℕ):ℝ) := by exact_mod_cast enough
  have lifted : (depth:ℝ) ≤ (growth:ℝ) := by exact_mod_cast full
  exact order.trans (add_le_add lifted le_rfl)

#print axioms registered_home_double_reserve
#print axioms registered_home_double_grade

theorem registered_home_double_allowance
    {k : ℕ} (par : PhysicalFeedbackParameters n k) (grade : ℕ)
    (growth : ℝ≥0) (s : ℕ)
    (room : ((s+1:ℕ):ℝ) ≤ (growth:ℝ)+((grade+2:ℕ):ℝ))
    (a H₀ prod C : ℝ) (hp : 0 < a) (small : a ≤ 1) (hn : 0 ≤ H₀) (hc : 0 ≤ C)
    (paid : prod*(a^(-par.η))^s ≤ H₀*a^(-(((s+1:ℕ):ℝ)*par.η)))
    (A D₀ μ H axis p profile source seed fixed : ℝ)
    (ha : 0 ≤ A) (hd : 0 ≤ D₀) (hh : 0 ≤ H) (hx : 0 ≤ axis) (hf : 0 ≤ p)
    (nn : 0 ≤ source) (hs : 0 ≤ seed)
    (cost : profile ≤ C*(prod*(a^(-par.η))^s)) :
    registeredGaussianUnit (grade+2) A D₀ μ H axis p (C*H₀) source ≤ fixed →
    seed*registeredGaussianUnit (grade+2) A D₀ μ H axis p profile source ≤
      seed*a^(-(growth:ℝ)*(par.β+par.η))*a^(-((grade+2:ℕ):ℝ)*par.η)*fixed := by
  intro quote
  let factor := a^(-(growth:ℝ)*(par.β+par.η))*a^(-((grade+2:ℕ):ℝ)*par.η)
  have wide : 1 ≤ factor := by
    unfold factor
    rw [← Real.rpow_add hp,← Real.rpow_zero a]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr growth.property)
      (add_nonneg par.beta_pos.le par.eta_pos.le))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) par.eta_pos.le)
  have charged := registered_home_spectral_charge (grade:=grade) (s:=s) hp small hn par.beta_pos.le par.eta_pos.le
    growth.property room paid
  have priced : profile ≤ factor*(C*H₀) :=
    (cost.trans (mul_le_mul_of_nonneg_left charged hc)).trans_eq (by unfold factor; ring)
  exact (registered_home_unit_growth (grade+2) A D₀ μ H axis p profile source (C*H₀)
    seed factor fixed ha hd hh hx hf nn hs wide priced quote).trans_eq (by unfold factor; ring)

#print axioms registered_home_double_allowance

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
