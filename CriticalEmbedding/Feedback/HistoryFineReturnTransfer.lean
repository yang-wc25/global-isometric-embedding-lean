import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryFineReturnMode

/-! # Return both measured signed jets to the installed harmonic table

Only the actual spectrum identity and the retained-slot equalities
are used. The domain, samples, scale and coefficient are exactly the
ones on the selected harmonic. The mixed data never enters this read.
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

theorem history_fine_return_transfer
    (G : RegisteredGridSpectrum (live) U V Z ii Cut)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Index, (lab a).support.card ≤ 1 →
      ∃ b : Fin G.count, cut a = mixedGridCell G.labels b ∧
        lab a = mixedGridLabel G.labels b ∧ A.modes a = p b ∧
        A.data.wavelength a = harm.wavelength b)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (fixed growth : ℝ≥0)
    (single : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      let c := mixedGridCell G.labels b
      let o := G.origin c
      let e := site.chart o
      let pair := historyModeVelocity site phase wave o (mixedGridLabel G.labels b) (p b)
      ∃ (domain sample : Set X) (u : Pos) (f : ℝ),
        IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
        e.symm '' sample ⊆ site.window o ∧
        sample ⊆ closedBall (nativeGridCenter (origin o) mesh (idx c)) (materialGridRadius n mesh) ∧
        tsupport (p b).realField ∪ tsupport (p b).imagField ⊆ e.symm '' sample ∧
        site.δ ≤ 2*(u:ℝ)^2 ∧
        ForcingJet (grade₀+2) u domain sample (fun x ↦ (pair x).1) f ∧
        ForcingJet (grade₀+2) u domain sample (fun x ↦ (pair x).2) f ∧
        (u:ℝ)^3*f ≤ (sourceₛ).value site.amplitude site.δ tauₛ t.val *
          site.amplitude^(-(growth:ℝ)*tauₛ) * (fixed:ℝ)) :
    HistoryHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A origin mesh idx fixed growth := by
  intro a one c o
  obtain ⟨b,hb,location,owner,_,mode,_,pair⟩ :=
    history_fine_return_mode j β basis site phase wave r m₀ rawRates cost A G harm p same retained a one
  obtain ⟨domain,sample,u,f,op,inside,chart,window,hit,sub,span,left,right,paid⟩ := single b hb
  let e := site.chart o
  let T := tabₛ o
  refine ⟨o,domain,sample,u,f,op,inside,?_,?_,?_,?_,span,?_,?_,paid⟩
  · change domain ⊆ (site.chart (A.spectrum.origin (cut a))).target
    rw [owner]
    exact chart
  · change (site.chart (A.spectrum.origin (cut a))).symm '' sample ⊆
      site.window (A.spectrum.origin (cut a))
    rw [owner]
    exact window
  · intro x hx
    rw [mode] at hx
    obtain ⟨y,hy,rfl⟩ := sub hx
    change (site.chart (A.spectrum.origin (cut a))) _ ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin (cut a))) mesh (idx (cut a))) _
    rw [owner,location,(site.chart _).right_inv (chart (inside hy))]
    exact hit hy
  · change _ ⊆ (site.chart (A.spectrum.origin (cut a))).symm '' sample
    rw [owner,mode]
    exact sub
  · have eq : (fun x => (fullIntegerVelocityOperators T e x (some a)).1) =
        (fun x => (historyModeVelocity site phase wave (G.origin (mixedGridCell G.labels b))
          (mixedGridLabel G.labels b) (p b) x).1) :=
      funext fun x => congrArg Prod.fst (congrFun pair x)
    rw [eq]
    exact left
  · have eq : (fun x => (fullIntegerVelocityOperators T e x (some a)).2) =
        (fun x => (historyModeVelocity site phase wave (G.origin (mixedGridCell G.labels b))
          (mixedGridLabel G.labels b) (p b) x).2) :=
      funext fun x => congrArg Prod.snd (congrFun pair x)
    rw [eq]
    exact right

#print axioms history_fine_return_transfer

/-- An affine chart of a letter can differ from the chart indexing the
physical source cut. The signed jets stay with the letter. Only the
actual support is tested against the original enlarged cut. -/
theorem history_fine_return_owner
    (G : RegisteredGridSpectrum (live) U V Z ii Cut)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Index, (lab a).support.card ≤ 1 →
      ∃ b : Fin G.count, cut a = mixedGridCell G.labels b ∧
        lab a = mixedGridLabel G.labels b ∧ A.modes a = p b ∧
        A.data.wavelength a = harm.wavelength b)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (fixed growth : ℝ≥0)
    (single : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      let c := mixedGridCell G.labels b
      let o := G.origin c
      ∃ (home : «ι») (domain sample : Set X) (low high extra : ℝ),
        let e := site.chart home
        let pair := historyModeVelocity site phase wave home (mixedGridLabel G.labels b) (p b)
        IsOpen domain ∧ sample ⊆ domain ∧ domain ⊆ e.target ∧
        e.symm '' sample ⊆ site.window home ∧
        (∀ y ∈ tsupport (p b).realField ∪ tsupport (p b).imagField,
          site.chart o y ∈ closedBall (nativeGridCenter (origin o) mesh (idx c))
            (materialGridRadius n mesh)) ∧
        tsupport (p b).realField ∪ tsupport (p b).imagField ⊆ e.symm '' sample ∧
        site.δ ≤ site.amplitude^low ∧ site.δ ≤ site.amplitude^high ∧ extra ≤ (growth:ℝ)*tauₛ ∧
        ∃ (y : ℝ) (u : Pos) (f : ℝ), (y = low ∨ y = high) ∧
          site.amplitude^y ≤ 2*(u:ℝ)^2 ∧
          ForcingJet (grade₀+2) u domain sample (fun z ↦ (pair z).1) f ∧
          ForcingJet (grade₀+2) u domain sample (fun z ↦ (pair z).2) f ∧
          (u:ℝ)^3*f ≤ (sourceₛ).value site.amplitude site.δ tauₛ t.val *
            site.amplitude^(-extra) * (fixed:ℝ)) :
    HistoryHarmonicReceipts j β basis site phase wave r m₀ rawRates cost A origin mesh idx fixed growth := by
  intro a one c o
  obtain ⟨b,hb,location,owner,letter,mode,_,_⟩ :=
    history_fine_return_mode j β basis site phase wave r m₀ rawRates cost A G harm p same retained a one
  obtain ⟨home,domain,sample,low,high,extra,op,inside,chart,window,hit,sub,lo,hi,small,
    y,u,f,atWidth,span,left,right,paid⟩ := single b hb
  have width : site.δ ≤ site.amplitude^y := by
    rcases atWidth with rfl|rfl
    · exact lo
    · exact hi
  refine ⟨home,domain,sample,u,f,op,inside,chart,window,?_,?_,width.trans span,?_,?_,?_⟩
  · intro z hz
    rw [mode] at hz
    change site.chart (A.spectrum.origin (cut a)) z ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin (cut a))) mesh (idx (cut a))) _
    rw [owner,location]
    exact hit z hz
  · rw [mode]
    exact sub
  · change ForcingJet (grade₀+2) u domain sample
      (fun z => (historyModeVelocity site phase wave home (lab a) (A.modes a) z).1) f
    rw [letter,mode]
    exact left
  · change ForcingJet (grade₀+2) u domain sample
      (fun z => (historyModeVelocity site phase wave home (lab a) (A.modes a) z).2) f
    rw [letter,mode]
    exact right
  · have step : -(growth:ℝ)*tauₛ ≤ -extra := by rw [neg_mul]; exact neg_le_neg small
    have discount := Real.rpow_le_rpow_of_exponent_ge site.positive site.small step
    exact paid.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left discount
      ((sourceₛ).value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) _ _)) fixed.property)

#print axioms history_fine_return_owner

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
