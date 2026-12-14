import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Return the installed mixed slots at the fixed fine width

All rates here are taken from the full-depth purchase. The velocity
jets are read at the same width as the words. The factor for a change
of scale therefore equals one, even in the quadratic stage.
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
  {U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M} {i : Fin 3} (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M)
  (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "grade₀" => (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i)
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m₀ depthₛ i)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "parsₛ" => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost)
local notation "tauₛ" => ((parsₛ).β+(parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ)
local notation "offerₛ" => (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ i) grade₀ depthₛ ((pricesₛ).det i))

local notation "fineₛ" => (blockExponent r+2*(parsₛ).β)
local notation "sourceₛ" => ((bookₛ).1 i).positiveRate
variable (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut)

def HistoryFineReceipts : Prop :=
      ((∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → ((ℕ⊕ℕ) →₀ ℤ) → Word,
      ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
        let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
        let mask := fun y : X ↦ A.spectrum.partition (mixedGridCell A.spectrum.labels a)
          ((site.chart base.source).symm y)
        ((ratesₛ i).words j β basis ({base.blank with seed := 1} : Word)
            (site.chart base.source) site.G site.slope site.amplitude orderₛ ∧
          base.domain ∩ tsupport mask ⊆ base.outerBody ∧
          (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
          base.exponent = fineₛ) ∧
        let D₀ := base.prepaidMaterialCell j (live) U V Z i mask orderₛ
          ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ
        let T := WeightCarrierTable.integer A.output.weight A.output.label ((live).phase D₀.source) ((live).wavelength D₀.source)
        tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
        ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(offerₛ).2.value site.amplitude site.δ 0 1 ∧
          ∀ N ≤ grade₀+2, ∀ v : {t : ℝ // 0 < t},
            let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
            let e := site.chart D₀.source
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee)

theorem history_fine_return_slots
    (actual : HistoryFineReceipts j β basis site phase wave r m₀ rawRates cost A)
    (k : Fin 3) (later : i < k) :
    let N := quarticFeedbackSourceOrder m₀ depthₛ k
    let v : Pos := ⟨Real.sqrt (site.amplitude^fineₛ),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
    ∃ (src : «ι») (domain samples body : Set X) (f : ℝ),
      let e := site.chart src
      let T := WeightCarrierTable.integer A.output.weight A.output.label ((live).phase src) ((live).wavelength src)
      (IsOpen domain ∧ body ⊆ samples ∧ samples ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window src) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body ∧
      e.symm '' body ⊆ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
      ((sourceₛ).times (offerₛ).2).Pays site.amplitude site.δ tauₛ (i.val+1) f ∧
      ForcingJet N v domain samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet N v domain samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f := by
  intro N v a ha
  rcases actual with pure | ⟨geometry,rows⟩
  · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
  let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
  let cut := mixedGridCell A.spectrum.labels a
  let e := site.chart base.source
  let mask := fun y : X ↦ A.spectrum.partition cut (e.symm y)
  let D₀ := base.prepaidMaterialCell j (live) U V Z i mask orderₛ
    ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ
  obtain ⟨⟨geom,outer,inside,width⟩,carried,f,nn,bound,read⟩ := rows a ha
  have killed (y : X) (dead : mask y = 0) :
      D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
    simp only [D₀,MixedIntegerWord.prepaidMaterialCell,MixedIntegerWord.withFoldedSource,
      quarticFoldedSourceRows,dead,zero_smul,and_self]
  have placed : D₀.body ⊆ D₀.outerBody := by
    apply mixedWordBody_subset D₀.forcing geom.compact.isClosed
    intro y hy outside
    exact killed y
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (outer ⟨hy,h⟩))).eq_of_nhds
  have target : D₀.body ⊆ e.target :=
    placed.trans (geom.sampledBody.trans (geom.sample.trans geom.inChart))
  refine ⟨D₀.source,D₀.domain,D₀.samples,D₀.body,f,
    ⟨geom.openDomain,placed.trans geom.sampledBody,geom.sample,geom.inChart,
      (Set.image_mono placed).trans inside⟩,carried,?_,?_,?_⟩
  · exact mixedWordBody_subset_material_support e D₀ (A.spectrum.partition cut) target
      (fun y _ zero => killed y zero)
  · have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have paid : (sourceₛ).Pays site.amplitude site.δ tauₛ i.val
        ((sourceₛ).value site.amplitude site.δ tauₛ i.val) :=
      ⟨(sourceₛ).value_nonneg site.positive.le dp.le _ _,le_rfl⟩
    have proportional : f ≤ (sourceₛ).value site.amplitude site.δ tauₛ i.val *
        (offerₛ).2.value site.amplitude site.δ 0 1 := by
      rw [prepaidGridBook_stage (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis m₀ depthₛ ratesₛ pricesₛ countₛ i]
      exact bound
    apply paid.mul_slot site.positive dp nn
    refine proportional.trans (mul_le_mul_of_nonneg_left ?_ paid.nonneg)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dp.le _)
    apply mul_le_mul_of_nonneg_left _ (offerₛ).2.coefficient.2
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (mul_le_mul_of_nonpos_left (add_nonneg (parsₛ).beta_pos.le (parsₛ).eta_pos.le)
        (neg_nonpos.mpr (offerₛ).2.loss.2))
  · have below : N ≤ grade₀+2 := quarticFeedback_earlier_order m₀ depthₛ i k later
    have ratio : max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)) = 1 := by
      have same : D₀.exponent = fineₛ := width
      rw [same]
      change max 1 ((v:ℝ)/(v:ℝ)) = 1
      rw [div_self v.property.ne',max_self]
    have jets := read N below v
    dsimp only at jets
    rw [ratio,one_pow,one_mul] at jets
    exact jets

#print axioms HistoryFineReceipts
#print axioms history_fine_return_slots

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
