import CriticalEmbedding.Feedback.GridSecondMixedCell
import CriticalEmbedding.Feedback.HistoryFineWords
import CriticalEmbedding.Feedback.HistoryFineTables
import CriticalEmbedding.Feedback.HistoryMixedSpectrum
import CriticalEmbedding.Feedback.SpatialModeTariff

/-!
# The real second mixed strain on the funded history grid

The plan fixes the rate book, mesh allowance and inverse constants before
the site. Only the selected nonsingleton labels request carrier sources.
The primary velocity is read on the original fine windows. The second
mode then has the paid native rows and a sharp transport estimate, with
the observation and the test exponent still free.
-/

noncomputable section
open Set Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M L : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Reg" => (ℕ ⊕ ℕ)
local notation "Word" => MixedIntegerWord Reg L S (CriticalEmbedding.E n) n q
local notation "Pos" => {t : ℝ // 0 < t}

/-- A complete mixed purchase at the installed second stage. In the
all-singleton case there need not be any geometric word. Otherwise the
geometric receipt, the mode, both native velocity jets and the strain
all refer to the identical slot in the original finite enumeration. -/
theorem history_second_mixed_cells
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) (fraction : Pos) :
    let raw := fun i ↦ MaterialGridKernelCosts.rates basis (inverse i)
    let rates := fun i ↦ (raw i).buffered
    let prices := cost.physicalAtlasPrices atlas windows.window windows.closed windows.inside r m
    let par := pricedGridParameters (κ:=Reg) (q:=q) j dual basis atlas windows r m raw cost
    let cap := pricedGridAmplitudeCap (κ:=Reg) (q:=q) j dual basis atlas windows r m raw cost fraction
    let depth := nativeGridFeedbackDepth n r
    let grade := quarticFeedbackBase m depth 0
    let order := quarticFeedbackSourceOrder m depth 0
    let count := nativeGridCountRate L n
    let book := prepaidGridBook (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis m depth rates prices count
    let offer := prepaidGridReturn (κ:=Reg) («ι»:=L) (q:=q) (M:=M)
      j dual basis (rates 0) grade depth (prices.det 0)
    let fees := mixedUnitFees (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis (rates 0) grade depth
    let τ := par.β+par.η
    let fine := blockExponent r+2*par.β
    PaidModes (q:=q) j dual basis atlas windows r m inverse cost cap →
    ∀ base : MixedPhysicalSite Reg L n M,
      base.atlas = atlas → base.window = windows.window → base.amplitude ≤ cap →
      base.exponent = fine → (∀ i, tsupport (base.atlas.part i) ⊆ base.window i) →
    ∀ (phase : Reg → M → ℝ) (wave : Reg → ℝ),
    let site := base.withMaterialPhases phase wave
    ∀ (origin : L → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
      (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
        gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box),
      (mesh:ℝ) ≤ 1 → Real.sqrt (site.amplitude^fine) ≤ mesh →
      2*materialGridRadius n mesh ≤ site.atlas.radius →
      (∀ Δ : ℝ, site.amplitude^par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*Δ →
        materialGridRadius n mesh ≤ (commonMaterialSpectralFraction
          (fun i ↦ (kernel i).spectralFraction j dual basis (inverse i)):ℝ)*Δ) →
    ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U),
      cover.countRate ≤ cost.primaryCount.coefficient →
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*τ →
    let G := historyMixedSpectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
    let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let cell := mixedGridCell G.labels
    let key := mixedGridLabel G.labels
    let keep := fun a : Fin G.count ↦ 2 ≤ (key a).support.card
    let owner := fun a ↦ G.origin (cell a)
    let center := fun a ↦ nativeGridCenter (origin (owner a)) mesh (cell a).val.2
    let mask := fun a (z : X) ↦ G.partition (cell a) ((site.chart (owner a)).symm z)
    let v₀ : Pos := ⟨Real.sqrt (site.amplitude^fine),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ a, keep a → closedBall (center a) (materialGridRadius n mesh) ⊆ site.obs (owner a) →
      ∃ Δ : ℝ, Δ ≤ 1 ∧ site.amplitude^par.detLoss ≤ (cost.det 0:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=q) site j dual basis (inverse 0) (kernel 0)
          order (owner a) (key a) (center a) (materialGridRadius n mesh) fine Δ)) →
    (∀ b z, z ∈ site.obs b → site.observedVelocityWindow U b order v₀ (book.2 0) τ 0 z) →
    (∀ a, (key a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → Word,
      let geom := mixedGridWord site G.labels G.origin geometry
      let W := fun a ↦ (geom a).prepaidMaterialCell j site U U U 0 (mask a) order
        (prices.mask 0) (book.2 0) (book.2 1) (book.2 2) τ
      (∀ a, keep a →
        (rates 0).words j dual basis ({(geom a).blank with seed := 1} : Word)
          (site.chart (owner a)) site.G site.slope site.amplitude order ∧
        (geom a).domain ∩ tsupport (mask a) ⊆ (geom a).outerBody ∧
        G.body (cell a) ⊆ (geom a).domain ∧
        (site.chart (owner a)).symm '' (geom a).outerBody ⊆ site.window (owner a) ∧
        (geom a).exponent = fine ∧ site.amplitude^par.detLoss ≤ (cost.buffered.det 0:ℝ)*(geom a).determinant ∧
        (geom a).samples = G.body (cell a)) ∧
      ∀ (value : L → X → ℝ) (error : L → X → ℕ → ℝ),
      let data := mixedComponentData W j site.chart depth grade site.slope site.amplitude
        fees.1 fees.2 (site.transition grade) site.δ value error
      quarticModeBill site 1 grade data keep ∧
      ∀ a, keep a →
        G.reads data a ∧
        ∃ paid : (W a).sourcePlaced j (site.chart (owner a)) site.G grade depth
            site.slope site.amplitude fees.1 fees.2,
          let P := paid.some.mode
          data.ModeReady site.chart site.obs site.reference site.σ site.δ grade a P ∧
          (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (grade+2) site.δ
            P.imagField (data.packetValue b z a)) ∧
          tsupport P.realField ∪ tsupport P.imagField ⊆ tsupport (G.partition (cell a)) ∧
          tsupport P.realField ∪ tsupport P.imagField ⊆
            closure (RegisteredGridSpectrum.localSourceSet base phase wave G a) ∧
          tsupport P.realField ∪ tsupport P.imagField ⊆ (site.chart (owner a)).symm '' (W a).body ∧
          (∀ (Y₀ : QuarticWeight n M) (T : WeightCarrierTable Y₀) (t : Fin Y₀.count),
            Y₀.realField t = P.realField → Y₀.imagField t = P.imagField →
            T.phase t = materialIntegerPhase (key a) (site.phase (owner a)) (site.wavelength (owner a)) →
            ∃ f : ℝ, 0 ≤ f ∧ f ≤ (W a).seed*offer.2.value site.amplitude site.δ 0 1 ∧
              ∀ N ≤ grade+2, ∀ v : Pos,
                let fee := (max 1 ((v:ℝ)/Real.sqrt (site.amplitude^(W a).exponent)))^N*f
                let e := site.chart (owner a)
                ForcingJet N v (W a).domain (W a).samples
                    (fun x ↦ (fullIntegerVelocityOperators T e x (some t)).1) fee ∧
                  ForcingJet N v (W a).domain (W a).samples
                    (fun x ↦ (fullIntegerVelocityOperators T e x (some t)).2) fee) ∧
          (∀ b z k, k ≤ grade → data.packetError b z k a ≤ site.amplitude^(119/40:ℝ)) ∧
          ∀ (stage : ℕ) (βrun : ℝ), 0 ≤ βrun → ∀ (b : L) (z v : X), z ∈ site.obs b →
            2*‖v‖^2*site.amplitude^(9/8-βrun+blockExponent stage/640) < |G.entry a b z v v| →
            let e := site.chart b
            let strain := quarticPacketComponent e v v
              (linearStrain (I:=IM) site.σ site.reference P.realField) z
            ‖v‖^2*site.amplitude^(9/8-βrun+blockExponent stage/640) < |strain| ∧
              e.symm z ∈ tsupport P.realField ∧
              |strain - G.entry a b z v v| ≤ site.amplitude^(119/40:ℝ)*‖v‖^2 := by
  intro raw rates prices par cap depth grade order count book offer fees τ fine
    paidModes base sameAtlas sameWindow small width carry phase wave site origin mesh box
    enough meshSmall meshFine radius size U cover many loss G Cut cell key keep owner
    center mask v₀ supply velocity
  have grid := history_mixed_spectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
  let index := fun t : Cut ↦ t.val.2
  have body (t) := (grid.2.2 t).2.1
  have part (t) := (grid.2.2 t).2.2.1
  rcases history_fine_words (q:=q) G j dual basis inverse kernel cost par origin mesh index
      body part carry radius size (N:=order) (high:=order) le_rfl supply with pure | ⟨geometry,mixed⟩
  · exact Or.inl pure
  refine Or.inr ⟨geometry,?_⟩
  intro geom W
  refine ⟨mixed,?_⟩
  have points := history_fine_tables j dual basis site U U U 0 G origin mesh index
    body part fine meshSmall meshFine geometry (rates 0) order (fun a ha ↦ (mixed a ha).1)
    (fun a ha ↦ (mixed a ha).2.2.2.2.1) (fun a ha ↦ (mixed a ha).2.2.2.2.2.2)
    order (book.2 0) (book.2 1) (book.2 2) τ velocity (by simp) (by simp)
  have cutoff : prices.mask 0 = ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas order) := by
    change _ = ForcingSeedRate.fixed (carrierObservationCutoffPrice base.atlas order)
    rw [sameAtlas] <;> rfl
  rw [← cutoff] at points
  let tariff := prepaidGridBase r prices count 0
  let rate := foldedPhysicalSeedRate j order 1 (prices.mask 0) (book.2 0) (book.2 1) (book.2 2) 0
  let c := rate.stageRates tariff τ
  have paid := paidModes base sameAtlas sameWindow small 0 cover.countRate cover.loss many loss
  have mode : mixedModeFitsFour (q:=q) j dual basis base (rates 0) c grade depth 0
      cover.countRate cover.loss := by
    have aligned : mixedModeFitsFour (q:=q) j dual basis base (rates 0)
        ((book.1 0).stageRates tariff τ) grade depth 0 cover.countRate cover.loss := paid.1
    have row : book.1 0 = rate := prepaidGridBook_stage (κ:=Reg) («ι»:=L) (q:=q) (M:=M)
      j dual basis m depth rates prices count 0
    rw [row] at aligned
    exact aligned
  have gains := (prepaidGridCap_spec (κ:=Reg) («ι»:=L) (q:=q) (M:=M)
      j dual basis r m depth rates prices).2.2 0 base.amplitude base.positive
    (small.trans (pricedGridAmplitudeCap_spec (κ:=Reg) (q:=q)
      j dual basis atlas windows r m raw cost fraction).2.2.2)
  have cuts (x) : ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*site.amplitude^(-c.cutLoss) := by
    change _ ≤ (count:ℝ)*site.amplitude^(-(0:ℝ))
    rw [neg_zero,Real.rpow_zero,mul_one]
    have h : ((G.partition.fintsupport x).card:ℝ) ≤ (Fintype.card L:ℝ)*2^n := by
      exact_mod_cast grid.2.1 x
    simpa only [count,nativeGridCountRate,NNReal.coe_mul,NNReal.coe_natCast,
      NNReal.coe_pow,NNReal.coe_ofNat] using h
  have delta : site.δ = site.amplitude^fine := congrArg (fun t : ℝ ↦ site.amplitude^t) width
  have band (a) (ha : keep a) := prepaid_nativeGrid_band par site.positive site.small
    (prices.determinant 0).property (mixed a ha).2.2.2.2.2.1 (Or.inr (mixed a ha).2.2.2.2.1)
  intro value error data
  obtain ⟨bill,entries⟩ := RegisteredGridSpectrum.prepaid_second_mixed_cells
    (q:=q) j dual basis base phase wave G geometry (rates 0) tariff grade depth
    (prices.mask 0) (book.2 0) (book.2 1) (book.2 2) τ (add_nonneg par.beta_pos.le par.eta_pos.le)
    cover value error mode (nativeGridFeedbackDepth_spec n r).2 paid.2 cuts
    (fun a ha ↦ (mixed a ha).1) (fun a ha ↦ (mixed a ha).2.1) points
    (fun a ha ↦ (mixed a ha).2.2.1) (fun a ha ↦ (mixed a ha).2.2.2.1)
    (fun a ha ↦ ⟨delta.trans_le (band a ha).1,(band a ha).2.1,(band a ha).2.2.1,
      by change site.δ^(1/2:ℝ) ≤ _; rw [delta]; exact (band a ha).2.2.2.1,(band a ha).2.2.2.2⟩)
  refine ⟨bill,?_⟩
  intro a ha
  obtain ⟨read,placed,ready,imag,hit,source,inside,rows,charge,strain⟩ := entries a ha
  exact ⟨read,placed,ready,imag,hit,source,inside,rows gains.2,charge,strain⟩

#print axioms history_second_mixed_cells

end CriticalEmbedding.Convergence
end
