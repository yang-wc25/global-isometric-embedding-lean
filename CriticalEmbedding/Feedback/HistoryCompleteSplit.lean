import CriticalEmbedding.Feedback.HistoryFineReturnActive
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

section PairedMixed
variable (geometry : Cut → ((ℕ⊕ℕ) →₀ ℤ) → MixedIntegerWord (ℕ⊕ℕ) «ι» S (E n) n q)
local notation "baseWord₁" => mixedGridWord live G.labels G.origin geometry

theorem history_fine_split_paired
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
    (∀ a, keep a →
      let W := baseWord₁ a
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
      ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
        let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
        let mask := fun y : X ↦ A.spectrum.partition (mixedGridCell A.spectrum.labels a)
          ((site.chart base.source).symm y)
        let D₀ := base.prepaidMaterialCell j (live) U V Z i mask orderₛ
          ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ
        let T := WeightCarrierTable.integer A.output.weight A.output.label ((live).phase D₀.source) ((live).wavelength D₀.source)
        tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
        promotedMixedRows (q:=q) j β basis site (ratesₛ i) (ratesAtₛ i) depthₛ D₀ (A.modes a) ∧
        ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed*(offerₛ).2.value site.amplitude site.δ 0 1 ∧
          ∀ N ≤ grade₀+2, ∀ v : {t : ℝ // 0 < t},
            let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^D₀.exponent)))^N*f
            let e := site.chart D₀.source
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee := by
  intro keep mixed v velocity pa pb pc
  have points := history_fine_tables j β basis (live) U V Z i G o mesh index body mask
    fineₛ size fitsFine geometry (ratesₛ i) orderₛ (fun a ha => (mixed a ha).1)
    (fun a ha => (mixed a ha).2.2.2.2.1) (fun a ha => (mixed a ha).2.2.2.2.2.2)
    orderₛ ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ pa pb pc
  exact exists_prepaid_split_paired (q:=q) j β basis site phase wave G geometry r m₀ rawRates cost
    mean move last harm p single one cover ancestry many loss hu paid fits width fraction small overlap
    (fun a ha => (mixed a ha).1) (fun a ha => (mixed a ha).2.1) points
    (fun a ha => (mixed a ha).2.2.1) (fun a ha => (mixed a ha).2.2.2.1)
    (fun a ha => Or.inr (mixed a ha).2.2.2.2.1) (fun a ha => (mixed a ha).2.2.2.2.2.1)

end PairedMixed

def HistoryPromotableRows
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut)
    (H : ℕ) : Prop :=
  (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → ((ℕ⊕ℕ) →₀ ℤ) → Word,
      ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
        let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
        let mask := fun y : X ↦ A.spectrum.partition (mixedGridCell A.spectrum.labels a)
          ((site.chart base.source).symm y)
        (∀ g ≤ H, (ratesₛ i).words j β basis ({base.blank with seed := 1} : Word)
          (site.chart base.source) site.G site.slope site.amplitude (g+3+depthₛ)) ∧
        base.domain ∩ tsupport mask ⊆ base.outerBody ∧
        (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
        base.exponent = fineₛ ∧ base.samples = A.spectrum.body (mixedGridCell A.spectrum.labels a) ∧
        let D₀ := base.prepaidMaterialCell j (live) U V Z i mask orderₛ
          ((pricesₛ).mask i) ((bookₛ).2 0) ((bookₛ).2 1) ((bookₛ).2 2) tauₛ
        tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
        promotedMixedRows (q:=q) j β basis site (ratesₛ i) (ratesAtₛ i) depthₛ D₀ (A.modes a)

theorem history_complete_split_paired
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
    (size : (mesh:ℝ) ≤ 1) (fitsFine : Real.sqrt (site.amplitude^fineₛ) ≤ mesh) (H : ℕ) :
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    ((∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → ((ℕ⊕ℕ) →₀ ℤ) → Word, ∀ a, keep a →
      let W := mixedGridWord (live) G.labels G.origin geometry a
      (ratesₛ i).words j β basis ({W.blank with seed := 1} : Word)
        (site.chart W.source) site.G site.slope site.amplitude orderₛ ∧
      W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧ G.body (cell a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = fineₛ ∧ site.amplitude^(parsₛ).detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧
      W.samples = G.body (cell a) ∧
      ∀ g ≤ H, (ratesₛ i).words j β basis ({W.blank with seed := 1} : Word)
        (site.chart W.source) site.G site.slope site.amplitude (g+3+depthₛ)) →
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
            ForcingJet N v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee) ∧
      HistoryPromotableRows j β basis site phase wave r m₀ rawRates cost A H := by
  intro keep evidence v velocity pa pb pc
  rcases evidence with pure | ⟨geometry,mixed⟩
  · obtain ⟨A,eqA,eqM,order,carrier,uses,native,harmonics,allPure⟩ :=
      history_pure_split (q:=q) j β basis site phase wave G r m₀ rawRates cost
        mean move last harm p single one pure
    exact ⟨A,eqA,eqM,order,carrier,uses,native,fun a _ => harmonics a,Or.inl allPure,Or.inl allPure⟩
  · obtain ⟨A,eqA,eqM,order,carrier,uses,native,harmonics,slots⟩ :=
      history_fine_split_paired (q:=q) j β basis site phase wave G r m₀ rawRates cost geometry
        mean move last harm p single one cover ancestry many loss hu paid fits width fraction
        small overlap o mesh index body mask size fitsFine
        (fun a ha => by
          obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,_⟩ := mixed a ha
          exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩) pa pb pc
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
    have more : ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
        let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
        base.samples = A.spectrum.body (mixedGridCell A.spectrum.labels a) ∧
          ∀ g ≤ H, (ratesₛ i).words j β basis ({base.blank with seed := 1} : Word)
            (site.chart base.source) site.G site.slope site.amplitude (g+3+depthₛ) := by
      rw [eqA]
      intro a ha
      exact (mixed a ha).2.2.2.2.2.2
    refine ⟨A,eqA,eqM,order,carrier,uses,native,harmonics,
      Or.inr ⟨geometry,fun a ha => ⟨same a ha,(slots a ha).1,(slots a ha).2.2⟩⟩,
      Or.inr ⟨geometry,?_⟩⟩
    intro a ha
    exact ⟨(more a ha).2,(same a ha).2.1,(same a ha).2.2.1,(same a ha).2.2.2,
      (more a ha).1,(slots a ha).1,(slots a ha).2.1⟩

variable (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut)
variable (g : ℕ) (uRate yRate zRate : ForcingSeedRate)
local notation "hiRows" => (g+3+depthₛ)
local notation "hiMask" => (ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas hiRows))
local notation "hiOffer" => (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
  j β basis (ratesₛ i) g depthₛ ((pricesₛ).det i))
local notation "hiSeed" => (foldedPhysicalSeedRate j hiRows 1 hiMask uRate yRate zRate i).positiveRate
local notation "hiSlot" => ((hiSeed).times (ForcingSeedRate.fixed (hiOffer).2.coefficient))

theorem history_promoted_slots {H : ℕ}
    (actual : HistoryPromotableRows j β basis site phase wave r m₀ rawRates cost A H)
    (hg : g ≤ H)
    (gate : (hiOffer).1*(((pricesₛ).det i:ℝ)*site.amplitude^physicalFeedbackGain r) ≤ 1)
    (o : «ι» → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, A.spectrum.body t = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (A.spectrum.origin t) (index t))
    (maskEq : ∀ t, (A.spectrum.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (A.spectrum.origin t) (index t))
    (size : (mesh:ℝ) ≤ 1) (fitsFine : Real.sqrt (site.amplitude^fineₛ) ≤ mesh) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^fineₛ),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let velocity := fun (Y : Weight) (fee : ForcingSeedRate) (l : ℕ) => ∀ b z,z∈site.obs b →
      (live).observedVelocityWindow Y b hiRows v fee tauₛ l z
    velocity U uRate 0 → (1 ≤ i.val → velocity V yRate 1) → (2 ≤ i.val → velocity Z zRate 2) →
    ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
    ∃ (src : «ι») (domain samples body : Set X) (f : ℝ),
      let e := site.chart src
      let T := WeightCarrierTable.integer A.output.weight A.output.label ((live).phase src) ((live).wavelength src)
      (IsOpen domain ∧ body ⊆ samples ∧ samples ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window src) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body ∧
      e.symm '' body ⊆ tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a)) ∧
      (hiSlot).Pays site.amplitude site.δ tauₛ (i.val+1) f ∧
      ForcingJet g v domain samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet g v domain samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f := by
  intro v velocity pa pb pc a ha
  rcases actual with pure | ⟨geometry,rows⟩
  · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (pure a)))
  let base := mixedGridWord (live) A.spectrum.labels A.spectrum.origin geometry a
  let cut := mixedGridCell A.spectrum.labels a
  let e := site.chart base.source
  let mask := fun y : X ↦ A.spectrum.partition cut (e.symm y)
  let D₀ := base.prepaidMaterialCell j (live) U V Z i mask hiRows
    hiMask uRate yRate zRate tauₛ
  obtain ⟨orders,outer,inside,width,samples,carried,promote⟩ := rows a ha
  have geom := orders g hg
  have off (y : X) (hy : y ∈ base.domain) (miss : y ∉ base.outerBody) : mask y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ miss (outer ⟨hy,h⟩))).eq_of_nhds
  have unit : site.amplitude^base.exponent ≤ 1 := by
    rw [show base.exponent = fineₛ from width]
    exact Real.rpow_le_one site.positive.le site.small (by
      have := blockExponent_pos r
      have := (parsₛ).beta_pos
      positivity)
  have points := history_fine_tables j β basis (live) U V Z i A.spectrum o mesh index body maskEq
    fineₛ size fitsFine geometry (ratesₛ i) hiRows
    (fun b hb => (rows b hb).1 g hg)
    (fun b hb => (rows b hb).2.2.2.1) (fun b hb => (rows b hb).2.2.2.2.1)
    hiRows uRate yRate zRate tauₛ pa pb pc
  have high := base.prepaid_geometry_of_mask_samples j β basis (live) (ratesₛ i) U V Z i hiRows mask
    hiMask uRate yRate zRate tauₛ (add_nonneg (parsₛ).beta_pos.le (parsₛ).eta_pos.le)
    geom off unit (fun z hz => (points a ha z hz).some)
  let T := WeightCarrierTable.integer A.output.weight A.output.label
    ((live).phase D₀.source) ((live).wavelength D₀.source)
  obtain ⟨f,nn,bound,read⟩ :=
    promote g D₀.seed high gate A.output.weight T a rfl rfl rfl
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
    have paid : (hiSeed).Pays site.amplitude site.δ tauₛ i.val
        ((hiSeed).value site.amplitude site.δ tauₛ i.val) :=
      ⟨(hiSeed).value_nonneg site.positive.le dp.le _ _,le_rfl⟩
    apply paid.mul_slot site.positive dp nn
    have h : (ForcingSeedRate.fixed (hiOffer).2.coefficient).value site.amplitude site.δ tauₛ 1 =
        (hiOffer).2.value site.amplitude site.δ 0 1 := by
      simp [ForcingSeedRate.fixed,ForcingSeedRate.value]
    rw [h]
    exact bound
  · have below : g ≤ g+2 := by omega
    -- The promoted seed changed the price field, not the word or its
    -- exponent. Read that exponent from the common word before repricing.
    let pair := fun p : ℝ =>
      ForcingJet g v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) p ∧
      ForcingJet g v D₀.domain D₀.samples (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) p
    let w : ℝ := Real.sqrt (site.amplitude ^ base.exponent)
    have same : w = (v:ℝ) := by
      dsimp only [w]
      exact congrArg (fun t : ℝ => Real.sqrt (site.amplitude ^ t))
        (show base.exponent = fineₛ from width)
    have fee : (max (1:ℝ) ((v:ℝ) / w)) ^ g * f = f := by
      rw [same,div_self v.property.ne',max_self,one_pow,one_mul]
    have jets : pair ((max (1:ℝ) ((v:ℝ) / w)) ^ g * f) := read g below v
    exact (congrArg pair fee).mp jets

local notation "hiChart" => (returnedVelocityChartPrice
  (site.atlas.returnedVelocityTransition site.window site.closed site.inside g) g)
local notation "hiMany" => (mixedActiveSeedRate (i.val+2) (pricesₛ).primaryCount
  (ForcingSeedRate.fixed countₛ) hiSlot)
local notation "lab" => mixedGridLabel A.spectrum.labels
local notation "cut" => mixedGridCell A.spectrum.labels
local notation "Index" => Fin A.spectrum.count
local notation "tabₛ" => (fun o => WeightCarrierTable.integer A.output.weight A.output.label ((live).phase o) ((live).wavelength o))

def historyPromotedRate (stage : Fin 3) (meanRate count rate : ForcingSeedRate) : ForcingSeedRate :=
  let det := (pricesₛ).det stage
  let unit := prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis (ratesₛ stage) g depthₛ det
  let bill := (foldedPhysicalSeedRate j hiRows 1 hiMask uRate yRate zRate stage).positiveRate
  let pairs := bill.times (ForcingSeedRate.fixed unit.2.coefficient)
  let many := mixedActiveSeedRate (stage.val+2) (pricesₛ).primaryCount (ForcingSeedRate.fixed countₛ) pairs
  meanRate.plus ((ForcingSeedRate.fixed hiChart).times ((count.times rate).plus many))

theorem history_promoted_loss (stage : Fin 2) (meanRate count rate : ForcingSeedRate) :
    (historyPromotedRate (q:=q) j β basis site r m₀ rawRates cost g uRate yRate zRate
      stage.castSucc meanRate count rate).loss =
       max meanRate.loss (max (count.loss + rate.loss)
        (((stage.val+2:ℕ):ℝ≥0) * cost.primaryCount.loss +
          (uRate.loss + if stage.val = 0 then uRate.loss else yRate.loss))) := by
  have primary : (pricesₛ).primaryCount = cost.primaryCount := rfl
  fin_cases stage <;>
    simp [historyPromotedRate,ForcingSeedRate.times,ForcingSeedRate.fixed,ForcingSeedRate.plus,
      ForcingSeedRate.positiveRate,foldedPhysicalSeedRate,quarticGramSeedRate,seedGramRate,
      mixedActiveSeedRate,add_comm,primary]

theorem history_promoted_window {H : ℕ}
    (actual : HistoryPromotableRows j β basis site phase wave r m₀ rawRates cost A H)
    (hg : g ≤ H)
    (gate : (hiOffer).1*(((pricesₛ).det i:ℝ)*site.amplitude^physicalFeedbackGain r) ≤ 1)
    (o : «ι» → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, A.spectrum.body t = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (A.spectrum.origin t) (index t))
    (maskEq : ∀ t, (A.spectrum.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (A.spectrum.origin t) (index t))
    (size : (mesh:ℝ) ≤ 1) (fitsFine : Real.sqrt (site.amplitude^fineₛ) ≤ mesh)
    (cover : MixedPrimaryCover (live) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x, (A.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (charged : cover.countRate ≤ (pricesₛ).primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ ((pricesₛ).primaryCount.loss:ℝ)*tauₛ)
    (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (count rate : ForcingSeedRate) (cells : Finset Cut)
    (meanRate : ForcingSeedRate)
    (cellPrice : count.Pays site.amplitude site.δ tauₛ 0 ((∑ c ∈ cells, 8*(A.spectrum.palette c).card:ℕ):ℝ)) :
    let v : Pos := ⟨Real.sqrt (site.amplitude^fineₛ),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let velocity := fun (Y : Weight) (fee : ForcingSeedRate) (l : ℕ) => ∀ b z,z∈site.obs b →
      (live).observedVelocityWindow Y b hiRows v fee tauₛ l z
    velocity U uRate 0 → (1 ≤ i.val → velocity V yRate 1) → (2 ≤ i.val → velocity Z zRate 2) →
    (∃ meanFee : ℝ, meanRate.Pays site.amplitude site.δ tauₛ (i.val+1) meanFee ∧
      ∀ l ≤ g, (v:ℝ)^l*‖iteratedFDeriv ℝ (l+1) (A.output.weight.mean ∘
        ((site.chart b).symm : X → M)) z‖ ≤ meanFee) →
    let point := (site.chart b).symm z
    let jets := fun (a : Index) (o : «ι») (domain sample : Set X) (f : ℝ) =>
      let e := site.chart o
      let T := tabₛ o
      ForcingJet g v domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) f ∧
      ForcingJet g v domain sample (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) f
    let valid := fun (a : Index) (o : «ι») (domain sample body : Set X) =>
      let e := site.chart o
      (IsOpen domain ∧ body ⊆ sample ∧ sample ⊆ domain ∧
        domain ⊆ e.target ∧ e.symm '' body ⊆ site.window o) ∧
      tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ e.symm '' body
    (∀ a : Index, (lab a).support.card ≤ 1 →
      ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
        valid a o domain sample body ∧ jets a o domain sample f ∧
        (point ∈ (site.chart o).symm '' body → cut a ∈ cells) ∧
        rate.Pays site.amplitude site.δ tauₛ (i.val+1) f) →
    (live).observedVelocityWindow A.output b g v
      (historyPromotedRate (q:=q) j β basis site r m₀ rawRates cost g uRate yRate zRate
        i meanRate count rate)
      tauₛ (i.val+1) z := by
  intro v velocity pa pb pc mean point jets valid harmonic
  let combined := (count.times rate).plus hiMany
  have mixed := history_promoted_slots j β basis site phase wave r m₀ rawRates cost A
    g uRate yRate zRate actual hg gate o mesh index body maskEq size fitsFine pa pb pc
  have per (a : Index) : ∃ (o : «ι») (domain sample body : Set X) (f : ℝ),
      valid a o domain sample body ∧ jets a o domain sample f ∧
      ((lab a).support.card ≤ 1 → point ∈ (site.chart o).symm '' body →
        cut a ∈ cells ∧ rate.Pays site.amplitude site.δ tauₛ (i.val+1) f) ∧
      (2 ≤ (lab a).support.card → point ∈ (site.chart o).symm '' body →
        point ∈ tsupport (A.spectrum.partition (cut a)) ∧
        (hiSlot).Pays site.amplitude site.δ tauₛ (i.val+1) f) := by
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
  have spent : combined.Pays site.amplitude site.δ tauₛ (i.val+1) (∑ a ∈ active, fee a) :=
    history_fine_return_active site phase wave A.spectrum cover rooms overlap
      tauₛ tau (pricesₛ).primaryCount count rate hiSlot charged loss point active fee cells
      cellPrice (fun a ha h => (rows a).2.2.1 h (occupied a ha))
        (fun a ha h => (rows a).2.2.2 h (occupied a ha))
  have smaller : (v:ℝ) ≤ Real.sqrt (site.amplitude^(blockExponent r)) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (parsₛ).beta_pos.le)))
  have unit : (v:ℝ) ≤ 1 :=
    smaller.trans ((Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos r).le)).trans_eq Real.sqrt_one)
  obtain ⟨O,f,op,hit,target,observed,total⟩ :=
    MixedPhysicalWeight.returned_velocity_mode_window A.output site phase wave g v unit
      owner domain samples body (fun a => (rows a).1.1) (fun a => (rows a).1.2)
      fee (fun a => (rows a).2.1) hiChart le_rfl combined tauₛ (i.val+1) b z hz spent
  obtain ⟨meanFee,paidMean,derivatives⟩ := mean
  obtain ⟨fees,table,price⟩ := MixedPhysicalWeight.returned_velocity_window_of_modes
    A.output site phase wave g v meanRate ((ForcingSeedRate.fixed hiChart).times combined)
    tau (i.val+1) b z meanFee paidMean derivatives
    O f op hit target observed total
  exact ⟨O,fees,op,hit,target,table,price⟩

/-- One pre-state cap for the high observer read of any purchased word.
This is formed before the spectrum, partition, mode, seed, and amplitude. -/
theorem history_promoted_cap (steps H : ℕ) (rows : MixedInverseRates) {d : ℝ≥0} (dp : 0 < d) :
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) → ∀ k ≤ H,
      (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
        j β basis rows k steps d).1 * ((d:ℝ)*h^physicalFeedbackGain r) ≤ 1 := by
  let value := fun k : ℕ => (prepaidGridReturn (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis rows k steps d).1
  let face := fun t : Fin (H+1) => physicalFeedbackEntryCap r d (max 1 (value t.val))
  have hdp : (0:ℝ)<(d:ℝ) := dp
  have spec (t : Fin (H+1)) := physicalFeedbackEntryCap_spec (r:=r) hdp
    (le_max_left (1:ℝ) (value t.val))
  have nonempty : (Finset.univ : Finset (Fin (H+1))).Nonempty := ⟨0,Finset.mem_univ _⟩
  obtain ⟨t₀,_,low⟩ := Finset.exists_min_image Finset.univ face nonempty
  refine ⟨⟨face t₀,(spec t₀).1⟩,?_⟩
  intro h hp hc k hk
  let t : Fin (H+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have lim : h ≤ face t := hc.trans (low t (Finset.mem_univ t))
  exact (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (value k))
    (mul_nonneg d.2 (Real.rpow_nonneg hp.le _))).trans (((spec t).2.2 h hp lim).1)

/-- The installed first mean's differentiated normal is paid directly
in the fine chart, with the costed coefficient and no degree loss. -/
theorem history_promoted_mean (W : Weight) (v : Pos) (exactWidth : site.δ = (v:ℝ)^2)
    (c : ℝ≥0) (τ : ℝ) {H : ℕ} (gh : g ≤ H) (b : «ι») (z : X) (hz : z ∈ site.obs b)
    (jet : ForcingJet H v (site.chart b).target (site.obs b)
      (fderiv ℝ (W.weight.mean ∘ ((site.chart b).symm : X → M)))
      ((c:ℝ)*site.δ^(-1:ℝ)/(v:ℝ))) :
    ∃ f : ℝ, (ForcingSeedRate.fixed c).Pays site.amplitude site.δ τ 1 f ∧
      ∀ l ≤ g, (v:ℝ)^l*‖iteratedFDeriv ℝ (l+1)
        (W.weight.mean ∘ ((site.chart b).symm : X → M)) z‖ ≤ f := by
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨_,⟨jet.budget.2.1,?_⟩,?_⟩
  · have v₀ : (v:ℝ) = site.δ^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow,exactWidth,Real.sqrt_sq v.property.le]
    simp only [ForcingSeedRate.fixed,ForcingSeedRate.value,NNReal.coe_zero,neg_zero,zero_mul,
      Real.rpow_zero,mul_one,Nat.cast_one]
    rw [v₀,div_eq_mul_inv,← Real.rpow_neg dp.le,mul_assoc,← Real.rpow_add dp]
    exact le_of_eq (by ring_nf)
  · intro l hl
    have row := jet.budget.2.2 l (hl.trans gh) z hz
    rw [norm_iteratedFDeriv_fderiv] at row
    exact row

theorem history_promoted_zero (W : Weight) (v : Pos) (τ : ℝ) (b : «ι») (z : X)
    (dead : W.weight.mean = 0) :
    ∃ f : ℝ, (ForcingSeedRate.fixed 0).Pays site.amplitude site.δ τ 2 f ∧
      ∀ l ≤ g, (v:ℝ)^l*‖iteratedFDeriv ℝ (l+1)
        (W.weight.mean ∘ ((site.chart b).symm : X → M)) z‖ ≤ f := by
  refine ⟨0,⟨le_rfl,(ForcingSeedRate.fixed 0).value_nonneg site.positive.le
    (Real.rpow_nonneg site.positive.le _) τ _⟩,?_⟩
  intro l _
  rw [dead]
  change (v:ℝ)^l*‖iteratedFDeriv ℝ (l+1) (fun _ : X ↦ (0:E (criticalDim n))) z‖ ≤ 0
  rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:E (criticalDim n)),Pi.zero_apply,norm_zero,mul_zero]

#print axioms history_promoted_cap
#print axioms history_promoted_mean
#print axioms history_promoted_zero
#print axioms history_complete_split_paired
#print axioms history_promoted_loss
#print axioms history_promoted_window

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
