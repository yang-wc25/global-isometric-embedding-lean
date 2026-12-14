import CriticalEmbedding.Feedback.HistoryFineReturnWindow
import CriticalEmbedding.Feedback.HistoryFineReturnCells
import CriticalEmbedding.Feedback.HistoryFineReturnHome

/-! # Read the signed home slots and the mixed fields in one chart

A retained wavelength can be strictly between the coarse and fine
endpoints. This reader needs only the inequality between the fine
receiver and its actual harmonic width. Each harmonic is solved in its
own chart. Count the two actual supports in the original grid chart,
leaving the derivative estimates in the affine chart of the letter.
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

local notation "singleCount" => historyFineCellRate «ι» n (pricesₛ).primaryCount
local notation "finePower" => (site.amplitude^fineₛ)
local notation "meshFine" => (⟨Real.sqrt finePower,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)

def HistoryHarmonicReceipts (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (fixed growth : ℝ≥0) : Prop :=
  ∀ a : Index, (lab a).support.card ≤ 1 →
    let c := cut a
    let o := A.spectrum.origin c
    ∃ (owner : «ι») (domain sample : Set X) (u : Pos) (f : ℝ),
      let e := site.chart owner
      let T := tabₛ owner
      IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
      e.symm '' sample ⊆ site.window owner ∧
      (∀ y ∈ tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField,
        site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (idx c))
          (materialGridRadius n mesh)) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' sample ∧
      site.δ ≤ 2*(u:ℝ)^2 ∧
      ForcingJet (grade₀+2) u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet (grade₀+2) u domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f ∧
      (u:ℝ)^3*f ≤ (sourceₛ).value site.amplitude site.δ tauₛ t.val *
        site.amplitude^(-(growth:ℝ)*tauₛ) * (fixed:ℝ)

theorem history_fine_return_read
    (actual : HistoryFineReceipts j β basis site phase wave r m₀ rawRates cost A)
    (cover : MixedPrimaryCover (live) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (pricesₛ).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((pricesₛ).primaryCount.loss:ℝ)*tauₛ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (A.spectrum.origin c,idx c)))
    (sourceBody : ∀ c, A.spectrum.body c =
      site.chart (A.spectrum.origin c) '' tsupport (A.spectrum.partition c))
    (width : site.exponent = fineₛ)
    (fixed growth : ℝ≥0)
    (one : HistoryHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A origin mesh idx fixed growth) :
    let rate := historyFineSingleRate sourceₛ grade₀ fixed growth
    let combined := ((singleCount).times rate).plus manyₛ
    let fee := (cost.mean t).plus ((ForcingSeedRate.fixed ((pricesₛ).chart t)).times combined)
    ∀ k : Fin 3, ii < k → ∀ b z, z ∈ site.obs b →
      (live).observedVelocityWindow A.output b (quarticFeedbackSourceOrder m₀ depthₛ k)
        meshFine fee tauₛ (t.val+1) z := by
  intro rate combined fee k later b z hz
  let p := (site.chart b).symm z
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) p ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (idx c)) (materialGridRadius n mesh))
  have bill := history_fine_return_cells site phase wave A.spectrum cover rooms tauₛ
    (pricesₛ).primaryCount charged loss origin mesh idx unique p
  have below := quarticFeedback_earlier_order m₀ depthₛ ii k later
  refine history_fine_return_window j β basis site phase wave r m₀ rawRates cost A
    actual cover rooms overlap charged loss k later b z hz singleCount rate cells bill ?_
  intro a ha
  let c := cut a
  have active : (tsupport (A.spectrum.partition c)).Nonempty := by
    have selected : lab a ∈ A.spectrum.labels c := (mixedGridIndex A.spectrum.labels a).2.property
    unfold RegisteredGridSpectrum.labels at selected
    obtain ⟨_,_,_,w,hw,_⟩ := selectedReturnWordSet_spec selected
    rw [sourceBody] at hw
    obtain ⟨x,hx,_⟩ := hw
    exact ⟨x,hx⟩
  obtain ⟨owner,D₀,B₀,u,f,op,inside,target,window,ball,carried,span,re,im,amount⟩ := one a ha
  let e := site.chart owner
  let held := tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField
  let body := B₀ ∩ e.symm ⁻¹' held
  have supported : held ⊆ e.symm '' body := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := carried hy
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have delta : site.δ = finePower := by unfold MixedPhysicalSite.δ; rw [width]
  have clock : finePower ≤ 2*(u:ℝ)^2 := by
    rw [←delta]
    exact span
  have price : (u:ℝ)^3*f ≤ (sourceₛ).value site.amplitude finePower tauₛ t.val *
      site.amplitude^(-(growth:ℝ)*tauₛ) * (fixed:ℝ) := by
    rw [←delta]
    exact amount
  obtain ⟨pay,first,second,spent⟩ := history_fine_return_home site.positive
    (Real.rpow_pos_of_pos site.positive fineₛ) clock sourceₛ fixed growth below re im price
  refine ⟨owner,D₀,B₀,body,pay,⟨⟨op,inter_subset_left,inside,target,
      (Set.image_mono inter_subset_left).trans window⟩,supported⟩,⟨first,second⟩,?_,?_⟩
  · intro touched
    obtain ⟨x,hx,eq⟩ := touched
    have targetEq : e.symm x = p := eq
    have present : p ∈ held := by rw [← targetEq]; exact hx.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,active,ball p present⟩
  · rw [delta]
    exact spent

#print axioms HistoryHarmonicReceipts
#print axioms history_fine_return_read

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
