import CriticalEmbedding.Feedback.HistoryFineReturnSlots
import CriticalEmbedding.Feedback.HistoryFineReturnActive

/-! # Observe the entire installed return from the full-depth purchase

For each active harmonic the input consists of its actual local pair.
All mixed jets come from the installed split. The sum and the window
belong to the same output, including its unmodified normal mean.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq Cut] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Word" => MixedIntegerWord (ℕ⊕ℕ) «ι» S (E n) n q
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
  {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {t : Fin 2} (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M)
  (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
local notation "live" => site.withMaterialPhases phase wave
local notation "ii" => t.castSucc
variable (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "grade₀" => (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) ii)
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m₀ depthₛ ii)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "parsₛ" => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost)
local notation "tauₛ" => ((parsₛ).β+(parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ)
local notation "offerₛ" => (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ ii) grade₀ depthₛ ((pricesₛ).det ii))

local notation "fineₛ" => (blockExponent r+2*(parsₛ).β)
local notation "sourceₛ" => ((bookₛ).1 ii).positiveRate

variable (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
local notation "pairsₛ" => ((sourceₛ).times (offerₛ).2)
local notation "cutsₛ" => ForcingSeedRate.fixed countₛ
local notation "manyₛ" => mixedActiveSeedRate (t.val+2) (pricesₛ).primaryCount cutsₛ pairsₛ
local notation "lab" => mixedGridLabel A.spectrum.labels
local notation "cut" => mixedGridCell A.spectrum.labels
local notation "Index" => Fin A.spectrum.count
local notation "tabₛ" => (fun o => WeightCarrierTable.integer A.output.weight A.output.label ((live).phase o) ((live).wavelength o))

theorem history_fine_return_window
    (actual : HistoryFineReceipts j β basis site phase wave r m₀ rawRates cost A)
    (cover : MixedPrimaryCover (live) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (pricesₛ).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((pricesₛ).primaryCount.loss:ℝ)*tauₛ)
    (k : Fin 3) (later : ii < k)
    (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (count rate : ForcingSeedRate) (cells : Finset Cut)
    (cellPrice : count.Pays site.amplitude site.δ tauₛ 0 ((∑ c ∈ cells, 8*(A.spectrum.palette c).card:ℕ):ℝ)) :
    let N := quarticFeedbackSourceOrder m₀ depthₛ k
    let v : Pos := ⟨Real.sqrt (site.amplitude^fineₛ),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let point := (site.chart b).symm z
    let jets := fun (a : Index) (o : «ι») (domain sample : Set X) (f : ℝ) =>
      let e := site.chart o
      let T := tabₛ o
      ForcingJet N v domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet N v domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f
    let valid := fun (a : Index) (o : «ι») (domain sample body : Set X) =>
      let e := site.chart o
      (IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body
    (∀ a : Index, (lab a).support.card ≤ 1 →
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        valid a o domain sample body ∧ jets a o domain sample f ∧
        (point ∈ (site.chart o).symm '' body → cut a ∈ cells) ∧
        rate.Pays site.amplitude site.δ tauₛ (t.val+1) f) →
    let combined := (count.times rate).plus manyₛ
    (live).observedVelocityWindow A.output b N v
      ((cost.mean t).plus ((ForcingSeedRate.fixed ((pricesₛ).chart t)).times combined))
      tauₛ (t.val+1) z := by
  intro N v point jets valid harmonic combined
  have mixed := history_fine_return_slots j β basis site phase wave r m₀ rawRates cost A actual k later
  have per (a : Index) : ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
      valid a o domain sample body ∧ jets a o domain sample f ∧
      ((lab a).support.card ≤ 1 → point ∈ (site.chart o).symm '' body →
        cut a ∈ cells ∧ rate.Pays site.amplitude site.δ tauₛ (t.val+1) f) ∧
      (2 ≤ (lab a).support.card → point ∈ (site.chart o).symm '' body →
        point ∈ tsupport (A.spectrum.partition (cut a)) ∧
        (pairsₛ).Pays site.amplitude site.δ tauₛ (t.val+1) f) := by
    by_cases hs : (lab a).support.card ≤ 1
    · obtain ⟨o,D₀,S₀,B₀,f,good,rows,placed,bill⟩ := harmonic a hs
      exact ⟨o,D₀,S₀,B₀,f,good,rows,fun _ h => ⟨placed h,bill⟩,
        fun h => False.elim (Nat.not_succ_le_self 1 (h.trans hs))⟩
    · obtain ⟨o,D₀,S₀,B₀,f,geo,support,mask,paid,rows⟩ := mixed a (Nat.lt_of_not_ge hs)
      exact ⟨o,D₀,S₀,B₀,f,⟨geo,support⟩,rows,
        fun h => False.elim (hs h),fun _ h => ⟨mask h,paid⟩⟩
  choose owner domain samples body fee rows using per
  let active := activeIntegerPacketModes site.chart owner body b z
  have occupied (a) (ha : a ∈ active) :
      point ∈ (site.chart (owner a)).symm '' body a := (Finset.mem_filter.mp ha).2
  have tau := add_nonneg (parsₛ).beta_pos.le (parsₛ).eta_pos.le
  have spent : combined.Pays site.amplitude site.δ tauₛ (t.val+1) (∑ a ∈ active, fee a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ tau (pricesₛ).primaryCount count rate pairsₛ charged loss point active fee cells
      cellPrice (fun a ha h => (rows a).2.2.1 h (occupied a ha))
        (fun a ha h => (rows a).2.2.2 h (occupied a ha))
  have below : N ≤ grade₀+2 := quarticFeedback_earlier_order m₀ depthₛ ii k later
  have smaller : (v:ℝ) ≤ Real.sqrt (site.amplitude^(blockExponent r)) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (parsₛ).beta_pos.le)))
  have unit : (v:ℝ) ≤ 1 :=
    smaller.trans ((Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos r).le)).trans_eq Real.sqrt_one)
  have transition := (cost.physicalAtlasPrices_spec (live) r m₀).2.2 t k
  obtain ⟨O,f,op,hit,target,observed,total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A.output site phase wave N v unit
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      fee (fun a => (rows a).2.1) ((pricesₛ).chart t) transition combined tauₛ (t.val+1) b z hz spent
  obtain ⟨meanFee,paidMean,derivatives⟩ := A.mean.jets t rfl b z hz
  obtain ⟨fees,table,price⟩ := MixedPhysicalWeight.returned_velocity_window_of_modes
    A.output site phase wave N v (cost.mean t) ((ForcingSeedRate.fixed ((pricesₛ).chart t)).times combined)
    tau (t.val+1) b z (∑ u,meanFee u) paidMean
    (fun l hl => finiteNormalMean_observed_jet (live) A.mean.summands b z hz l _ _
      v.property.le smaller meanFee (fun u => derivatives u l (hl.trans below)))
    O f op hit target observed total
  exact ⟨O,fees,op,hit,target,table,price⟩

#print axioms history_fine_return_window

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
