import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder
import CriticalEmbedding.Feedback.HarmonicSourceJets

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}

local notation "Word" => MixedIntegerWord κ «ι» S F n q

open Correction.IntegerCarriers
open scoped Classical
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 13000

variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "R" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "book" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n)
local notation "order" => quarticFeedbackSourceOrder m d
local notation "grade" => quarticFeedbackBase m d
local notation "coarse" => (blockExponent r)
local notation "fine" => (blockExponent r+2*(P).β)
local notation "coarseRadius" => Real.sqrt (site.amplitude^coarse)

variable {U V Z : MixedPhysicalWeight κ n M} {i : Fin 2}
  (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U V Z i.castSucc Cut)

local notation "Out" => A.output
local notation "G" => A.spectrum
local notation "Index" => Fin (G).count
local notation "cell" => mixedGridCell (G).labels
local notation "label" => mixedGridLabel (G).labels
local notation "many" => (fun a : Index => 2 ≤ (label a).support.card)
local notation "single" => (fun a : Index => (label a).support.card ≤ 1)
local notation "tab" => (fun o => WeightCarrierTable.integer (Out).weight (Out).label ((L).phase o) ((L).wavelength o))

/-- One slow complex envelope gives both full demodulated jets of the actual
slot in the selected output. In particular an unmodulated packet norm alone
is not used as a bound for derivatives of the demodulated velocity. -/
theorem RegisteredSplitStage.native_envelope_rows
    (a : Index) (o : «ι») (N : ℕ) (v : Pos) (Ω B : Set X)
    (opened : IsOpen Ω) (inside : B ⊆ Ω) (target : Ω ⊆ (site.chart o).target)
    (w : ℝ) (positive : 0 < w) (fast : ∀ l ∈ (label a).support, w ≤ wave l)
    (re im : X → Y) (cost : ℝ) (p : κ → ℝ)
    (first : ForcingJet (N+1) v Ω B re cost) (second : ForcingJet (N+1) v Ω B im cost)
    (regular : ∀ l ∈ (label a).support, ContDiffOn ℝ ∞ ((L).phase o l) Ω)
    (phasePaid : ∀ l ∈ (label a).support, ForcingJet N v Ω B (fderiv ℝ ((L).phase o l)) (p l))
    (placed : ∀ y ∈ Ω, ∀ c : Fin (criticalDim n),
      (fun z => ((A.modes a).realField ((site.chart o).symm z) c:ℂ) +
        Complex.I*((A.modes a).imagField ((site.chart o).symm z) c:ℂ)) =ᶠ[𝓝 y]
      fun z => materialIntegerPhase (label a) ((L).phase o) wave z * integerComplexEnvelope re im c z) :
    let fee := (v:ℝ)⁻¹*cost + (2:ℝ)^N*
      (∑ l ∈ (label a).support, |((label a) l:ℝ)*(w/wave l)| * p l)*(w⁻¹*cost)
    ForcingJet N v Ω B (fun z => (fullIntegerVelocityOperators (tab o) (site.chart o) z (some a)).1) fee ∧
    ForcingJet N v Ω B (fun z => (fullIntegerVelocityOperators (tab o) (site.chart o) z (some a)).2) fee := by
  exact fullIntegerVelocityOperators_of_envelope_germ (tab o) (site.chart o)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
    a (label a) ((L).phase o) wave w positive rfl fast N v Ω B opened inside target re im p _ _
    (ForcingEnvelopePrices.of_slow_jets opened inside positive first second) regular phasePaid placed

#print axioms RegisteredSplitStage.native_envelope_rows

local notation "cuts" => ForcingSeedRate.fixed (nativeGridCountRate «ι» n)
local notation "indexDepth" => (if i = 0 then d-520 else d)
local notation "slot" => (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis (R i.castSucc) (grade i.castSucc) indexDepth ((Q).det i.castSucc)).2
local notation "sourceFee" => ((book).1 i.castSucc).positiveRate
local notation "modeFee" => (sourceFee).times slot
local notation "mixedFee" => mixedActiveSeedRate (i.val+2) (Q).primaryCount cuts modeFee

/-- Only active mixed entries are counted on the original mask. The two
tests here are the selected word and its cell, hence their pair is injective. -/
theorem RegisteredSplitStage.mixed_return_price (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, ((G).partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (p : M) (active : Finset Index) (fee : Index → ℝ) (rate : ForcingSeedRate)
    (hit : ∀ a ∈ active, p ∈ tsupport ((G).partition (cell a)))
    (paid : ∀ a ∈ active, rate.Pays site.amplitude site.δ τ (i.val+1) (fee a)) :
    (mixedActiveSeedRate (i.val+2) (Q).primaryCount cuts rate).Pays site.amplitude site.δ τ
      (i.val+1) (∑ a ∈ active,fee a) := by
  obtain ⟨pool,cap,sub⟩ := rooms p
  have count : (Q).primaryCount.Pays site.amplitude site.δ τ 0 (pool.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,cap.trans ?_⟩
    simpa [ForcingSeedRate.value] using mul_le_mul (by exact_mod_cast charged :
      (cover.countRate:ℝ) ≤ (Q).primaryCount.coefficient)
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (by linarith only [loss] : -((Q).primaryCount.loss:ℝ)*τ ≤ -(cover.loss:ℝ)))
      (Real.rpow_nonneg site.positive.le _) (Q).primaryCount.coefficient.2
  have held : (cuts).Pays site.amplitude site.δ τ 0 (((G).partition.fintsupport p).card:ℝ) := by
    apply ForcingSeedRate.fixed_pays (Nat.cast_nonneg _)
    have price : (((G).partition.fintsupport p).card:ℝ) ≤ (Fintype.card «ι»:ℝ)*2^n := by
      exact_mod_cast overlap p
    simpa only [nativeGridCountRate,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat] using price
  refine forcingSeed_mixed_slot_mass active ((G).partition.fintsupport p) cell label pool
    (i.val+2) (i.val+1) fee site.positive site.small (Real.rpow_pos_of_pos site.positive _)
    (add_nonneg (P).beta_pos.le (P).eta_pos.le) (Q).primaryCount cuts rate count held
    (fun a ha => ((G).partition.mem_fintsupport_iff _ _).mpr (hit a ha)) ?_
    (mixedGridCell_label_injective (G).labels).injOn paid
  intro a ha
  have word : label a ∈ integerPrimaryWords ((G).palette (cell a)) (i.val+2) :=
    (Finset.mem_filter.mp (orientIntegerRows_subset _ (mixedGridIndex (G).labels a).2.property)).1
  exact integerPrimaryWords_mono_palette (sub _ (hit a ha)) _ word

#print axioms RegisteredSplitStage.mixed_return_price

/-- Price the enlarged harmonic windows on their own cells. The number
of harmonics per active cell is at most eight times its alphabet size. -/
theorem RegisteredSplitStage.single_return_price
    (active : Finset Index) (cells : Finset Cut) (fee : Index → ℝ) (count rate : ForcingSeedRate)
    (pureRows : ∀ a ∈ active, single a)
    (placed : ∀ a ∈ active, cell a ∈ cells)
    (cellPrice : count.Pays site.amplitude site.δ τ 0 ((∑ c ∈ cells, 8*((G).palette c).card:ℕ):ℝ))
    (paid : ∀ a ∈ active, rate.Pays site.amplitude site.δ τ (i.val+1) (fee a)) :
    (count.times rate).Pays site.amplitude site.δ τ (i.val+1) (∑ a ∈ active, fee a) := by
  have cnt := (G).harmonic_count active cells pureRows placed
  have bill : count.Pays site.amplitude site.δ τ 0 (active.card:ℝ) :=
    cellPrice.down (Nat.cast_nonneg _) (by exact_mod_cast cnt)
  have unit : rate.Pays site.amplitude site.δ τ (i.val+1) (rate.value site.amplitude site.δ τ (i.val+1)) :=
    ⟨rate.value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) _ _,le_rfl⟩
  have total := bill.mul site.positive (Real.rpow_pos_of_pos site.positive _) unit
  rw [zero_add] at total
  apply total.down (Finset.sum_nonneg (fun a ha => (paid a ha).nonneg))
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=active) (fun a ha => (paid a ha).bound))

#print axioms RegisteredSplitStage.single_return_price


/-- Grid cells whose enlarged harmonic ball contains the observation.
The price has the original primary exponent. Closed balls need not have
the overlap of the unexpanded partition. -/
theorem RegisteredSplitStage.harmonic_return_cells
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => ((G).origin c,idx c)))
    (p : M) (cells : Finset Cut)
    (hits : ∀ c ∈ cells, (tsupport ((G).partition c)).Nonempty ∧
      site.chart ((G).origin c) p ∈ Metric.closedBall
        (nativeGridCenter (origin ((G).origin c)) mesh (idx c)) (materialGridRadius n mesh)) :
    let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
    ((ForcingSeedRate.fixed factor).times (Q).primaryCount).Pays site.amplitude site.δ τ 0
      ((∑ c ∈ cells, 8*((G).palette c).card:ℕ):ℝ) := by
  intro factor
  have cnt := primary_grid_card_of_real_coordinate_bounds cells (G).origin idx unique
    (fun o t => nativeChart (site.chart o) (origin o) mesh p t)
    (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity) (by
      intro c hc t
      let o := (G).origin c
      let z := nativeGridCenter (origin o) mesh (idx c)
      have close : dist (site.chart o p) z ≤ (Real.sqrt (n:ℝ)+1)*(mesh:ℝ) :=
        Metric.mem_closedBall.mp (hits c hc).2
      rw [dist_eq_norm] at close
      have coord : |(site.chart o p - z) t| ≤ (Real.sqrt (n:ℝ)+1)*(mesh:ℝ) := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (site.chart o p - z) t).trans close
      rw [← nativeGridChart_coord]
      change |(((mesh:ℝ)⁻¹ • (site.chart o p - z)) : X) t| ≤ _
      rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr mesh.property)]
      exact (inv_mul_le_iff₀ mesh.property).mpr (by rw [mul_comm]; exact coord))
  have cardinal : (ForcingSeedRate.fixed factor).Pays site.amplitude site.δ τ 0 (8*(cells.card:ℝ)) :=
    ForcingSeedRate.fixed_pays (by positivity) (mul_le_mul_of_nonneg_left cnt (by norm_num))
  let B := (Q).primaryCount.value site.amplitude site.δ τ 0
  have one : (Q).primaryCount.Pays site.amplitude site.δ τ 0 B :=
    ⟨(Q).primaryCount.value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) _ _,le_rfl⟩
  have each (c : Cut) (hc : c ∈ cells) : (((G).palette c).card:ℝ) ≤ B := by
    obtain ⟨x,hx⟩ := (hits c hc).1
    obtain ⟨pool,hpool,sub⟩ := rooms x
    have bound : (((G).palette c).card:ℝ) ≤ pool.card := by exact_mod_cast Finset.card_le_card (sub c hx)
    refine bound.trans (hpool.trans ?_)
    simpa [B,ForcingSeedRate.value] using mul_le_mul (by exact_mod_cast charged :
      (cover.countRate:ℝ) ≤ (Q).primaryCount.coefficient)
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (by linarith only [loss] : -((Q).primaryCount.loss:ℝ)*τ ≤ -(cover.loss:ℝ)))
      (Real.rpow_nonneg site.positive.le _) (Q).primaryCount.coefficient.2
  apply (cardinal.mul site.positive (Real.rpow_pos_of_pos site.positive _) one).down (Nat.cast_nonneg _)
  push_cast
  calc
    _ ≤ ∑ _c ∈ cells, (8:ℝ)*B := Finset.sum_le_sum
      (fun c hc => mul_le_mul_of_nonneg_left (each c hc) (by norm_num))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

#print axioms RegisteredSplitStage.harmonic_return_cells

/-- Add the true mean of this split stage and use the same signed real
and imaginary fields in the observer and source charts. The slot budget
is charged on the two disjoint parts of the active spectrum. -/
theorem RegisteredSplitStage.observed_split_return
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, ((G).partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (k : Fin 3) (later : i.castSucc < k) (y : ℝ) (kind : y = coarse ∨ y = fine)
    (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (source : Index → «ι») (domain samples body : Index → Set X)
    (geometry : ∀ a, IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ (site.chart (source a)).target ∧ (site.chart (source a)).symm '' body a ⊆ site.window (source a))
    (support : ∀ a, tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆
      (site.chart (source a)).symm '' body a)
    (mask : ∀ a, many a → (site.chart (source a)).symm '' body a ⊆ tsupport ((G).partition (cell a)))
    (count rate : ForcingSeedRate) (cells : Finset Cut)
    (placed : ∀ a, single a → (site.chart b).symm z ∈ (site.chart (source a)).symm '' body a → cell a ∈ cells)
    (cellPrice : count.Pays site.amplitude site.δ τ 0 ((∑ c ∈ cells, 8*((G).palette c).card:ℕ):ℝ)) :
    let N := order k
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jets := fun (a : Index) (amount : ℝ) =>
      let e := site.chart (source a)
      ForcingJet N v (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).1) amount ∧
      ForcingJet N v (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).2) amount
    (∀ a, single a → ∃ f, jets a f ∧ rate.Pays site.amplitude site.δ τ (i.val+1) f) →
    (∀ a, many a → ∃ x f, (x = coarse ∨ x = fine) ∧ 0 ≤ f ∧
      f ≤ (sourceFee).value site.amplitude site.δ τ i.val*(slot).value site.amplitude site.δ 0 1 ∧
      jets a ((max 1 ((v:ℝ)/Real.sqrt (site.amplitude^x)))^N*f)) →
    let combined := (count.times rate).plus mixedFee
    (L).observedVelocityWindow Out b N v
      ((rawCost.mean i).plus ((ForcingSeedRate.fixed ((Q).chart i)).times combined)) τ (i.val+1) z := by
  intro N v jets singleRows mixedRows combined
  have below : N ≤ grade i.castSucc+2 := quarticFeedback_earlier_order m d i.castSucc k later
  have vp : (v:ℝ) ≤ coarseRadius := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases kind with h | h
    · exact h.ge
    · rw [h]; linarith only [(P).beta_pos]
  have v1 : (v:ℝ) ≤ 1 :=
    vp.trans ((Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos r).le)).trans_eq Real.sqrt_one)
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have tau : 0 ≤ τ := add_nonneg (P).beta_pos.le (P).eta_pos.le
  have seedPaid : (sourceFee).Pays site.amplitude site.δ τ i.val
      ((sourceFee).value site.amplitude site.δ τ i.val) :=
    ⟨(sourceFee).value_nonneg site.positive.le dp.le _ _,le_rfl⟩
  have costRows (a : Index) :
      ∃ f, jets a f ∧ (single a → rate.Pays site.amplitude site.δ τ (i.val+1) f) ∧
        (many a → (modeFee).Pays site.amplitude site.δ τ (i.val+1) f) := by
    by_cases manyHere : many a
    · obtain ⟨x,f,band,nn,upper,rows⟩ := mixedRows a manyHere
      have slotLoss := (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis (R i.castSucc) (grade i.castSucc) indexDepth ((Q).det i.castSucc)).2
      refine ⟨_,rows,fun one => False.elim (Nat.not_succ_le_self 1 (manyHere.trans one)),fun _ => ?_⟩
      exact registered_slot_across_bands site.positive site.small dp (P).beta_pos.le (P).eta_pos.le
        band kind sourceFee slot slotLoss below seedPaid nn upper
    · obtain ⟨f,rows,price⟩ := singleRows a (Nat.le_of_not_gt manyHere)
      exact ⟨f,rows,fun _ => price,fun h => False.elim (manyHere h)⟩
  choose fee rows cheap expensive using costRows
  let active := activeIntegerPacketModes site.chart source body b z
  let left := active.filter single
  let right := active.filter (fun a => ¬single a)
  have lp (a : Index) (ha : a ∈ left) := (Finset.mem_filter.mp ha).2
  have rp (a : Index) (ha : a ∈ right) : many a := Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
  have occupied (a : Index) (ha : a ∈ active) :
      (site.chart b).symm z ∈ (site.chart (source a)).symm '' body a := (Finset.mem_filter.mp ha).2
  have paidL := RegisteredSplitStage.single_return_price j β basis site phase wave r m rawRates rawCost
    A left cells fee count rate lp
    (fun a ha => placed a (lp a ha) (occupied a (Finset.mem_filter.mp ha).1))
    cellPrice (fun a ha => cheap a (lp a ha))
  have paidR := RegisteredSplitStage.mixed_return_price j β basis site phase wave r m rawRates rawCost
    A cover rooms overlap charged loss ((site.chart b).symm z) right fee modeFee
    (fun a ha => mask a (rp a ha) (occupied a (Finset.mem_filter.mp ha).1))
    (fun a ha => expensive a (rp a ha))
  have spent : combined.Pays site.amplitude site.δ τ (i.val+1) (∑ a ∈ active, fee a) := by
    have cost := paidL.add site.positive site.small dp tau paidR
    rw [← Finset.sum_filter_add_sum_filter_not active single fee]
    exact cost
  have transition := (rawCost.physicalAtlasPrices_spec L r m).2.2 i k
  obtain ⟨O,f,op,hit,target,observed,total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window Out site phase wave N v v1 source domain samples body
      geometry support fee rows ((Q).chart i) transition combined τ (i.val+1) b z hz spent
  obtain ⟨meanFee,paidMean,derivatives⟩ := A.mean.jets i rfl b z hz
  obtain ⟨fees,table,price⟩ := MixedPhysicalWeight.returned_velocity_window_of_modes Out site phase wave
    N v (rawCost.mean i) ((ForcingSeedRate.fixed ((Q).chart i)).times combined)
    tau (i.val+1) b z (∑ u,meanFee u) paidMean
    (fun t ht => finiteNormalMean_observed_jet L A.mean.summands b z hz t _ _ (Real.sqrt_nonneg _) vp meanFee
      (fun u => derivatives u t (ht.trans below))) O f op hit target observed total
  exact ⟨O,fees,op,hit,target,table,price⟩

#print axioms RegisteredSplitStage.observed_split_return

section MixedSlotWindows

local notation:max "baseAt" sh:arg => ((mixedGridWord L (G).labels (G).origin sh) : Index → Word)
local notation "maskAt" => (fun a : Index => fun y : X =>
  (G).partition (cell a) ((site.chart ((G).origin (cell a))).symm y))
local notation:max "entryAt" sh:arg => (fun a : Index =>
  (baseAt sh a).prepaidMaterialCell j L U V Z i.castSucc (maskAt a) (order i.castSucc)
    ((Q).mask i.castSucc) ((book).2 0) ((book).2 1) ((book).2 2) τ)
local notation "entryOrder" => (grade i.castSucc+3+indexDepth)

set_option maxHeartbeats 32000000 in
/-- Read a mixed mode on its own actual folded body. The mask supplies
both exterior vanishing and the physical return to its partition support.
The whole velocity pair is purchased with the preselected slot rate. -/
theorem RegisteredSplitStage.mixed_window_rows
    (shape : Cut → Row → Word)
    (blank : ∀ a, many a → (R i.castSucc).words j β basis
      ({(baseAt shape a).blank with seed := 1} : Word) (site.chart ((G).origin (cell a)))
      site.G site.slope site.amplitude entryOrder)
    (outer : ∀ a, many a → (baseAt shape a).domain ∩ tsupport (maskAt a) ⊆ (baseAt shape a).outerBody)
    (inside : ∀ a, many a → (site.chart ((G).origin (cell a))).symm '' (baseAt shape a).outerBody ⊆
      site.window ((G).origin (cell a)))
    (bands : ∀ a, many a → (baseAt shape a).exponent = coarse ∨ (baseAt shape a).exponent = fine)
    (rows : ∀ a, many a →
      let D₀ := entryAt shape a
      let e := site.chart D₀.source
      let T := tab D₀.source
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' D₀.body ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(slot).value site.amplitude site.δ 0 1 ∧
        ∀ N ≤ grade i.castSucc+2, ∀ v : Pos,
          let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee) :
    ∀ a, many a →
      let D₀ := entryAt shape a
      let e := site.chart D₀.source
      let T := tab D₀.source
      (IsOpen D₀.domain ∧ D₀.body ⊆ D₀.samples ∧ D₀.samples ⊆ D₀.domain ∧
       D₀.domain ⊆ e.target ∧ e.symm '' D₀.body ⊆ site.window D₀.source) ∧
      (tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' D₀.body) ∧
      (e.symm '' D₀.body ⊆ tsupport ((G).partition (cell a))) ∧
      ∃ x f, (x = coarse ∨ x = fine) ∧ 0 ≤ f ∧
       f ≤ (sourceFee).value site.amplitude site.δ τ i.val*(slot).value site.amplitude site.δ 0 1 ∧
       ∀ N ≤ grade i.castSucc+2, ∀ v : Pos,
          let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^x)))^N*f
          ForcingJet N v D₀.domain D₀.samples (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).2) fee := by
  intro a ha D₀ e T
  have geom := blank a ha
  have killed (y : X) (dead : maskAt a y = 0) :
      D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
    simp only [D₀,MixedIntegerWord.prepaidMaterialCell,MixedIntegerWord.withFoldedSource,
      quarticFoldedSourceRows,dead,zero_smul,and_self]
  have placed : D₀.body ⊆ D₀.outerBody := by
    apply mixedWordBody_subset D₀.forcing geom.compact.isClosed
    intro y hy outside
    exact killed y
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (outer a ha ⟨hy,h⟩))).eq_of_nhds
  have target : D₀.body ⊆ e.target :=
    placed.trans (geom.sampledBody.trans (geom.sample.trans geom.inChart))
  obtain ⟨carried,f,nn,bound,read⟩ := rows a ha
  refine ⟨⟨geom.openDomain,placed.trans geom.sampledBody,geom.sample,geom.inChart,
    (Set.image_mono placed).trans (inside a ha)⟩,carried,?_,D₀.exponent,f,bands a ha,nn,?_,read⟩
  · exact mixedWordBody_subset_material_support e D₀ ((G).partition (cell a)) target
      (fun y _ zero => killed y zero)
  · rw [prepaidGridBook_stage (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis m d R Q (nativeGridCountRate «ι» n) i.castSucc]
    exact bound

#print axioms RegisteredSplitStage.mixed_window_rows


set_option maxHeartbeats 54000000 in
/-- Join local singleton readings to the purchased mixed modes. Only
the singleton slots require an additional choice of observing windows. -/
theorem RegisteredSplitStage.observed_from_mixed_slots
    (shape : Cut → Row → Word)
    (blank : ∀ a, many a → (R i.castSucc).words j β basis
      ({(baseAt shape a).blank with seed := 1} : Word) (site.chart ((G).origin (cell a)))
      site.G site.slope site.amplitude entryOrder)
    (outer : ∀ a, many a → (baseAt shape a).domain ∩ tsupport (maskAt a) ⊆ (baseAt shape a).outerBody)
    (inside : ∀ a, many a → (site.chart ((G).origin (cell a))).symm '' (baseAt shape a).outerBody ⊆
      site.window ((G).origin (cell a)))
    (bands : ∀ a, many a → (baseAt shape a).exponent = coarse ∨ (baseAt shape a).exponent = fine)
    (rows : ∀ a, many a →
      let D₀ := entryAt shape a
      let e := site.chart D₀.source
      let T := tab D₀.source
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' D₀.body ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(slot).value site.amplitude site.δ 0 1 ∧
        ∀ N ≤ grade i.castSucc+2, ∀ v : Pos,
          let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
          ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee)
    (cover : MixedPrimaryCover L U)
    (rooms : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, ((G).partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (Q).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((Q).primaryCount.loss:ℝ)*τ)
    (k : Fin 3) (later : i.castSucc < k) (y : ℝ) (kind : y = coarse ∨ y = fine)
    (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (source : Index → «ι») (domain samples body : Index → Set X)
    (geometry : ∀ a, single a → IsOpen (domain a) ∧ body a ⊆ samples a ∧ samples a ⊆ domain a ∧
      domain a ⊆ (site.chart (source a)).target ∧ (site.chart (source a)).symm '' body a ⊆ site.window (source a))
    (support : ∀ a, single a → tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆
      (site.chart (source a)).symm '' body a)
    (count rate : ForcingSeedRate) (cells : Finset Cut)
    (placed : ∀ a, single a → (site.chart b).symm z ∈ (site.chart (source a)).symm '' body a → cell a ∈ cells)
    (cellPrice : count.Pays site.amplitude site.δ τ 0 ((∑ c ∈ cells, 8*((G).palette c).card:ℕ):ℝ)) :
    let N := order k
    let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jets := fun (a : Index) (amount : ℝ) =>
      let e := site.chart (source a)
      ForcingJet N v (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).1) amount ∧
      ForcingJet N v (domain a) (samples a)
        (fun x => (fullIntegerVelocityOperators (tab (source a)) e x (some a)).2) amount
    (∀ a, single a → ∃ f, jets a f ∧ rate.Pays site.amplitude site.δ τ (i.val+1) f) →
    let cellsAt := entryAt shape
    let combined := (count.times rate).plus mixedFee
    (L).observedVelocityWindow Out b N v
      ((rawCost.mean i).plus ((ForcingSeedRate.fixed ((Q).chart i)).times combined)) τ (i.val+1) z := by

  intro N v jets singleRows cellsAt
  have purchased := RegisteredSplitStage.mixed_window_rows j β basis site phase wave r m rawRates rawCost
    A shape blank outer inside bands rows
  let origin := fun a : Index => if single a then source a else (cellsAt a).source
  let region := fun a : Index => if single a then domain a else (cellsAt a).domain
  let seen := fun a : Index => if single a then samples a else (cellsAt a).samples
  let body₀ := fun a : Index => if single a then body a else (cellsAt a).body
  have split (a : Index) : ¬ single a ↔ many a := by
    change ¬ (label a).support.card ≤ 1 ↔ 2 ≤ (label a).support.card
    omega
  refine RegisteredSplitStage.observed_split_return j β basis site phase wave r m rawRates rawCost
    A cover rooms overlap charged loss k later y kind b z hz origin region seen body₀
    ?_ ?_ ?_ count rate cells ?_ cellPrice ?_ ?_
  · intro a
    by_cases h : single a
    · simpa only [origin,region,seen,body₀,if_pos h] using geometry a h
    · simpa only [origin,region,seen,body₀,if_neg h] using (purchased a ((split a).mp h)).1
  · intro a
    by_cases h : single a
    · simpa only [origin,body₀,if_pos h] using support a h
    · simpa only [origin,body₀,if_neg h] using (purchased a ((split a).mp h)).2.1
  · intro a h
    simpa only [origin,body₀,if_neg ((split a).mpr h)] using (purchased a h).2.2.1
  · intro a h
    simpa only [origin,body₀,if_pos h] using placed a h
  · intro a h
    simpa only [jets,origin,region,seen,if_pos h] using singleRows a h
  · intro a h
    obtain ⟨x,f,band,nn,paid,read⟩ := (purchased a h).2.2.2
    refine ⟨x,f,band,nn,paid,?_⟩
    simpa only [origin,region,seen,if_neg ((split a).mpr h)] using
      read N (quarticFeedback_earlier_order m d i.castSucc k later) v

#print axioms RegisteredSplitStage.observed_from_mixed_slots
end MixedSlotWindows



/-- The harmonic count has just one primary loss. If a slow harmonic row
costs at most the incoming word loss plus the outgoing order, its entire
price fits the already elected loss of the next book entry. -/
theorem registered_split_return_loss (count rate : ForcingSeedRate)
    (countLoss : count.loss ≤ (Q).primaryCount.loss)
    (singleLoss : rate.loss ≤ (sourceFee).loss + ((grade i.castSucc+2:ℕ):ℝ≥0)) :
    let combined := (count.times rate).plus mixedFee
    ((rawCost.mean i).plus ((ForcingSeedRate.fixed ((Q).chart i)).times combined)).loss ≤
      ((book).2 i.succ).loss := by
  intro combined
  let full := (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R i.castSucc) (grade i.castSucc) d ((Q).det i.castSucc)).2
  let chart := ForcingSeedRate.fixed ((Q).chart i)
  let before := mixedActiveSeedRate (i.val+2) (Q).primaryCount cuts (chart.times ((sourceFee).times full))
  have old : (book).2 i.succ = (rawCost.mean i).plus before := by fin_cases i <;> rfl
  have s : (slot).loss = ((grade i.castSucc+2:ℕ):ℝ≥0) := (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (R i.castSucc) (grade i.castSucc) indexDepth ((Q).det i.castSucc)).2
  have eq : (slot).loss = full.loss := s.trans (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι»)
    (q:=q) (M:=M) j β basis (R i.castSucc) (grade i.castSucc) d ((Q).det i.castSucc)).2.symm
  let head := (cuts).loss+((i.val+2:ℕ):ℝ≥0)*(Q).primaryCount.loss
  have prior : chart.loss + (mixedFee).loss = before.loss := by
    change chart.loss + (head + ((sourceFee).loss + (slot).loss)) =
      head + (chart.loss + ((sourceFee).loss + full.loss))
    rw [eq]
    exact (add_left_comm _ _ _)
  have room : (Q).primaryCount.loss ≤ head := by
    have two : (1:ℝ≥0) ≤ ((i.val+2:ℕ):ℝ≥0) := by exact_mod_cast (show 1 ≤ i.val+2 by omega)
    exact (le_mul_of_one_le_left (show 0 ≤ (Q).primaryCount.loss from bot_le) two).trans
      (le_add_of_nonneg_left (show 0 ≤ (cuts).loss from bot_le))
  have within : (count.times rate).loss ≤ (mixedFee).loss := by
    change count.loss + rate.loss ≤ head + ((sourceFee).loss + (slot).loss)
    rw [s]
    exact add_le_add (countLoss.trans room) singleLoss
  rw [old]
  change max (rawCost.mean i).loss (chart.loss+max (count.times rate).loss (mixedFee).loss) ≤
    max (rawCost.mean i).loss before.loss
  rw [max_eq_right within,prior]

#print axioms registered_split_return_loss

/-- Raise one mean coefficient by the positive part of the difference
between the new output tariff and the original receipt. All loss powers
and the preceding observation entries are preserved. -/
def NativeGridSeedCosts.registeredSplitReserve (K : NativeGridSeedCosts)
    (t : Fin 2) (extra : ℝ≥0) : NativeGridSeedCosts :=
  {K with mean := fun a => if a=t then
    ⟨(K.mean a).coefficient+extra,(K.mean a).loss⟩ else K.mean a}

theorem registered_split_observer_reserve (t : Fin 2) (fee : ForcingSeedRate) :
    let old := (book).2 t.succ
    let extra := ((fee.coefficient:ℝ) - (old.coefficient:ℝ)).toNNReal
    let K := rawCost.registeredSplitReserve t extra
    let bought := K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let later := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d R bought
      (nativeGridCountRate «ι» n)
    nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m R bought (nativeGridCountRate «ι» n) = P ∧
    (∀ a : Fin 3, a < t.succ → later.2 a = (book).2 a) ∧
    (later.2 t.succ).coefficient = old.coefficient+extra ∧
    (later.2 t.succ).loss = old.loss ∧
    (fee.loss ≤ old.loss → ∀ (W : Weight) o N v prior z,
      (L).observedVelocityWindow W o N v fee τ prior z →
      (L).observedVelocityWindow W o N v (later.2 t.succ) τ prior z) := by
  intro old extra K bought later
  have coeff : (later.2 t.succ).coefficient = old.coefficient+extra := by
    have algebra (a b c : ℝ≥0) : a+c+b = a+b+c := by ring
    fin_cases t <;> exact algebra _ _ _
  have power : (later.2 t.succ).loss = old.loss := by fin_cases t <;> rfl
  refine ⟨?_,?_,coeff,power,?_⟩
  · apply Coefficients.FlagStarRows.SmallPaths.original_native_grid_parameters_of_losses
      (Key₁:=κ) (Atlas₁:=«ι») (codim₁:=q) (Manifold₁:=M) j β basis r m
    · intro a
      rfl
    · rfl
    · rfl
    · intro a
      fin_cases a <;> fin_cases t <;> rfl
  · intro a ha
    fin_cases t <;> fin_cases a <;> first | rfl | (exfalso; revert ha; decide)
  · intro enough W o N v prior z available
    obtain ⟨O,prices,op,hit,target,rows,charge⟩ := available
    refine ⟨O,prices,op,hit,target,rows,charge.nonneg,charge.bound.trans ?_⟩
    have larger : (fee.coefficient:ℝ) ≤ ((later.2 t.succ).coefficient:ℝ) := by
      rw [coeff,NNReal.coe_add]
      have diff : (fee.coefficient:ℝ) - (old.coefficient:ℝ) ≤ (extra:ℝ) := Real.le_coe_toNNReal _
      linarith only [diff]
    have lossLe : (fee.loss:ℝ) ≤ ((later.2 t.succ).loss:ℝ) := by rw [power]; exact_mod_cast enough
    have hτ : 0 ≤ τ := add_nonneg (P).beta_pos.le (P).eta_pos.le
    unfold ForcingSeedRate.value
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul larger (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (mul_le_mul_of_nonneg_right (neg_le_neg lossLe) hτ)) (Real.rpow_nonneg site.positive.le _)
        (later.2 t.succ).coefficient.property) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)

#print axioms registered_split_observer_reserve

end CriticalEmbedding.Convergence
end
