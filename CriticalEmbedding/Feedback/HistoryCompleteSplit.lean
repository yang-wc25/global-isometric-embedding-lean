import CriticalEmbedding.Feedback.HistoryFineSplit
import CriticalEmbedding.Feedback.HistoryPureSplit

/-! # Consume the actual alternative on the selected spectrum

The all-harmonic branch needs no geometric chart. In the other branch
the same selected shape drives all mixed slots of the registered stage.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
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
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "grade₀" => (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i)
local notation "cell" => mixedGridCell G.labels
local notation "maskAt" => (fun (a : Fin G.count) (y : X) ↦ G.partition (cell a) (((live).chart (G.origin (cell a))).symm y))
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "orderₛ" => (quarticFeedbackSourceOrder m₀ depthₛ i)
local notation "ratesₛ" => (fun t : Fin 3 ↦ (rawRates t).buffered)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "parsₛ" => (pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ r m₀ rawRates cost)
local notation "tauₛ" => ((parsₛ).β+(parsₛ).η)
local notation "bookₛ" => (prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis m₀ depthₛ ratesₛ pricesₛ countₛ)
local notation "ratesAtₛ" => (prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m₀ depthₛ ratesₛ pricesₛ countₛ parsₛ)
local notation "earlyₛ" => (earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ m₀ depthₛ ratesₛ ratesAtₛ cost.primaryCount.coefficient)
local notation "offerₛ" => (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M) j β basis (ratesₛ i) grade₀ depthₛ ((pricesₛ).det i))

local notation "fineₛ" => (blockExponent r+2*(parsₛ).β)

theorem history_complete_split
    (mean : MaterialGridMeanData (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i)
    (move : (cost.meanMovement i:ℝ) ≤ 3) (last : (cost.meanError i:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a))
    (one : quarticModeBill (live) i.succ grade₀ harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (live) U)
    (ancestry : ((1 ≤ i.val → (live).uses V ((live).forcing U U U 0)) ∧
      (2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))) ∨ roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tauₛ)
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*site.amplitude^gain ≤ u)
    (fits : (∑ a, ((earlyₛ a).1^2 + (earlyₛ a).2^2)) ≤ cap)
    (width : site.exponent = blockExponent r+2*(parsₛ).β)
    (fraction : {t : ℝ // 0 < t})
    (small : site.amplitude ≤ pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ
      r m₀ rawRates cost fraction)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (o : «ι» → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (size : (mesh:ℝ) ≤ 1) (fitsFine : Real.sqrt (site.amplitude^fineₛ) ≤ mesh) :
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → ((ℕ⊕ℕ) →₀ ℤ) → Word, ∀ a, keep a →
      let W := mixedGridWord (live) G.labels G.origin geometry a
      (ratesₛ i).words j β basis ({W.blank with seed := 1} : Word)
        (site.chart W.source) site.G site.slope site.amplitude orderₛ ∧
      W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = fineₛ ∧ site.amplitude^(parsₛ).detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧
      W.samples = G.body (cell a)) →
    let v : Pos := ⟨Real.sqrt (site.amplitude^fineₛ),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let velocity := fun (Y : Weight) (l : Fin 3) => ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow Y a orderₛ v ((bookₛ).2 l) tauₛ l.val z
    velocity U 0 → (1 ≤ i.val → velocity V 1) → (2 ≤ i.val → velocity Z 2) →
    ∃ A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut,
      A.spectrum = G ∧ A.mean = mean ∧ A.output.hasLetterOrder (i.val+2) ∧
      (∀ windows : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
        (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) →
        A.output.carriedByRooms windows G.palette) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ closure (localSourceSet site phase wave G a)) →
        (live).uses A.output ((live).forcing U V Z i)) ∧
      ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀+2) site.δ (p a).imagField (harm.packetValue b z a)) →
        Nonempty (A.output.Native site.chart site.obs (grade₀+2) site.δ)) ∧
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
        ∃ t : Fin G.count, mixedGridCell A.spectrum.labels a = cell t ∧
          mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels t ∧
          A.modes a = p t ∧ A.data.wavelength a = harm.wavelength t) ∧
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
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee) := by
  intro keep evidence v velocity pa pb pc
  rcases evidence with pure | ⟨geometry,mixed⟩
  · obtain ⟨A,eqA,eqM,order,carrier,uses,native,harmonics,allPure⟩ :=
      history_pure_split (q:=q) j β basis site phase wave G r m₀ rawRates cost
        mean move last harm p single one pure
    exact ⟨A,eqA,eqM,order,carrier,uses,native,fun a _ => harmonics a,Or.inl allPure⟩
  · obtain ⟨A,eqA,eqM,order,carrier,uses,native,harmonics,slots⟩ :=
      history_fine_split (q:=q) j β basis site phase wave G geometry r m₀ rawRates cost
        mean move last harm p single one cover ancestry many loss hu paid fits width fraction
        small overlap o mesh index body mask size fitsFine mixed pa pb pc
    have same : ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
        let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
        let mask := fun y : X ↦ A.spectrum.partition (mixedGridCell A.spectrum.labels a)
          ((site.chart base.source).symm y)
        (ratesₛ i).words j β basis ({base.blank with seed := 1} : Word)
            (site.chart base.source) site.G site.slope site.amplitude orderₛ ∧
          base.domain ∩ tsupport mask ⊆ base.outerBody ∧
          (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
          base.exponent = fineₛ := by
      rw [eqA]
      intro a ha
      exact ⟨(mixed a ha).1,(mixed a ha).2.1,(mixed a ha).2.2.2.1,(mixed a ha).2.2.2.2.1⟩
    exact ⟨A,eqA,eqM,order,carrier,uses,native,harmonics,
      Or.inr ⟨geometry,fun a ha => ⟨same a ha,slots a ha⟩⟩⟩

#print axioms history_complete_split

/-- Pay only the nonzero spectrum on the old mesh.  The constant mode
will be cancelled on the independent terminal mesh. -/
theorem history_nonzero_split
    (move : (cost.meanMovement i:ℝ) ≤ 3) (last : (cost.meanError i:ℝ) ≤ 3)
    (harm : QuarticComponentData n «ι» G.count) (p : Fin G.count → QuarticModeField n M)
    (single : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a))
    (one : quarticModeBill (live) i.succ grade₀ harm (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (cover : MixedPrimaryCover (live) U)
    (ancestry : ((1 ≤ i.val → (live).uses V ((live).forcing U U U 0)) ∧
      (2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))) ∨ roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*tauₛ)
    {cap u : ℝ} (hu : u ≤ 1)
    (paid : ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*site.amplitude^gain ≤ u)
    (fits : (∑ a, ((earlyₛ a).1^2 + (earlyₛ a).2^2)) ≤ cap)
    (width : site.exponent = blockExponent r+2*(parsₛ).β)
    (fraction : {t : ℝ // 0 < t})
    (small : site.amplitude ≤ pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) j β basis site.atlas windowsₛ
      r m₀ rawRates cost fraction)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (o : «ι» → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (size : (mesh:ℝ) ≤ 1) (fitsFine : Real.sqrt (site.amplitude^fineₛ) ≤ mesh) :
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → ((ℕ⊕ℕ) →₀ ℤ) → Word, ∀ a, keep a →
      let W := mixedGridWord (live) G.labels G.origin geometry a
      (ratesₛ i).words j β basis ({W.blank with seed := 1} : Word)
        (site.chart W.source) site.G site.slope site.amplitude orderₛ ∧
      W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = fineₛ ∧ site.amplitude^(parsₛ).detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧
      W.samples = G.body (cell a)) →
    let v : Pos := ⟨Real.sqrt (site.amplitude^fineₛ),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let velocity := fun (Y : Weight) (l : Fin 3) => ∀ a z, z ∈ site.obs a →
      (live).observedVelocityWindow Y a orderₛ v ((bookₛ).2 l) tauₛ l.val z
    velocity U 0 → (1 ≤ i.val → velocity V 1) → (2 ≤ i.val → velocity Z 2) →
    ∃ (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M),
      (∀ a, G.reads data a) ∧
      (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (modes a)) ∧
      quarticModeBill (live) i.succ grade₀ data (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) ∧
      quarticModeBill (live) i.succ grade₀ data (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) := by
  classical
  intro keep cases₀ v velocity pa pb pc
  rcases cases₀ with pure | ⟨geometry,mixed⟩
  · have empty : Finset.univ.filter keep = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact Nat.not_le.mpr (Nat.lt_succ_of_le (pure a)) (Finset.mem_filter.mp ha).2
    have mixed : quarticModeBill (live) i.succ grade₀ harm keep := by
      intro b z hz
      constructor
      · rw [empty,Finset.sum_empty,mul_zero]
        exact mul_nonneg (Real.rpow_nonneg site.positive.le _)
          (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
      · intro d hd
        rw [empty,Finset.sum_empty,mul_zero]
        exact Real.rpow_nonneg site.positive.le _
    exact ⟨harm,p,(fun a ↦ (single a (pure a)).1),(fun a ↦ (single a (pure a)).2),one,mixed⟩
  have points := history_fine_tables j β basis (live) U V Z i G o mesh index body mask
    fineₛ size fitsFine geometry (ratesₛ i) orderₛ (fun a ha => (mixed a ha).1)
    (fun a ha => (mixed a ha).2.2.2.2.1) (fun a ha => (mixed a ha).2.2.2.2.2.2)
    orderₛ ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ pa pb pc
  exact exists_prepaid_nonzero (q:=q) j β basis site phase wave G geometry r m₀ rawRates cost
    move last harm p single one cover ancestry many loss hu paid fits width fraction small overlap
    (fun a ha => (mixed a ha).1) (fun a ha => (mixed a ha).2.1) points
    (fun a ha => (mixed a ha).2.2.1) (fun a ha => (mixed a ha).2.2.2.1)
    (fun a ha => Or.inr (mixed a ha).2.2.2.2.1) (fun a ha => (mixed a ha).2.2.2.2.2.1)

#print axioms history_nonzero_split

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
