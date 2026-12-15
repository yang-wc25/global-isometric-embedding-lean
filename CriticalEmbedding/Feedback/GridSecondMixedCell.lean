import CriticalEmbedding.Feedback.GridSecondMixedStrain
import CriticalEmbedding.Convergence.PhysicalSpatialLocalReturns

/-!
# The second mixed strain from the actual masked point tables

Read the old primary only on the samples in the closed mask support.
Each selected word receives its own folded source and the prepaid seed.
The same placement supplies both fields, their derivative tables, the
sharp transport estimate and the lower bound on the real strain.
-/

noncomputable section
open Set Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M L J S F Cut : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype L] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)
local notation "X" => CriticalEmbedding.E n
local notation "Reg" => (ℕ ⊕ ℕ)
local notation "Word" => MixedIntegerWord Reg L S F n q
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

/-- Use a single witness of placement for both the physical mode and
the velocity rows. The velocity statement applies to every receiving
weight containing these exact two fields and this material symbol. -/
theorem MixedPhysicalSite.second_native_mode
    (site : MixedPhysicalSite Reg L n M) (R : MixedInverseRates)
    (c : MixedStageRates) (m depth : ℕ) {N : ℕ} (W : Fin N → Word)
    (value : L → X → ℝ) (error : L → X → ℕ → ℝ) (a : Fin N)
    (geom : R.words j dual basis (W a) (site.chart (W a).source)
      site.G site.slope site.amplitude (m+3+depth))
    (inWindow : (site.chart (W a).source).symm '' (W a).outerBody ⊆ site.window (W a).source)
    (band : let w := site.amplitude^(W a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(W a).determinant ∧
      w/(Real.sqrt w*(W a).determinant) ≤ c.determinant*site.amplitude^c.gap) :
    let fees := mixedUnitFees (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude fees.1 fees.2
      (site.transition m) site.δ value error
    ∃ paid : (W a).sourcePlaced j (site.chart (W a).source) site.G m depth
        site.slope site.amplitude fees.1 fees.2,
      let P := paid.some.mode
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
        P.imagField (data.packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ (site.chart (W a).source).symm '' (W a).body ∧
      RegisteredGridSpectrum.nativeMixedRows (q:=q) j dual basis site R c m depth (W a) P := by
  intro fees data
  let slot := W a
  have outer : slot.body ⊆ slot.outerBody :=
    mixedWordBody_subset slot.forcing geom.compact.isClosed geom.input.2.2.1
  have unit := mixedUnitFees_spec (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans unit.1
  have kk : 0 ≤ fees.2 := unit.2.1
  have width : 0 < site.amplitude^slot.exponent := Real.rpow_pos_of_pos site.positive _
  have det : 0 < slot.determinant := band.2.2.1
  have seed : 0 ≤ slot.seed := geom.seed_pos.le
  have movement : 0 ≤ slot.velocity depth site.slope site.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.velocity,integerReturnRawVelocity]
    positivity
  have residual : 0 ≤ slot.error depth site.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.error,integerReturnRawError]
    positivity
  have atlas := nativeChart_mem_maximalAtlas (site.atlas.smoothChart slot.source)
    (site.center slot.source) site.scale
  have smooth := contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹
  have paid := unit.2.2 slot (site.chart slot.source) atlas site.G smooth
    site.slope site.amplitude site.slope_ne site.positive det band.2.1 geom
  have ready := mixedPurchasedPiece_ready W j site.atlas site.window site.closed site.inside
    site.center site.scale site.smallScale site.reference site.smooth m depth site.slope
    site.amplitude fees.1 fees.2 site.δ (Real.rpow_pos_of_pos site.positive _)
    (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg) value error a
    geom.openDomain geom.inChart (geom.compact.of_isClosed_subset isClosed_closure outer)
    (outer.trans geom.sampledBody) geom.sample ((Set.image_mono outer).trans inWindow)
    movement residual paid
  refine ⟨paid,ready.1,fun b z hz ↦ (ready.2 b z hz).2,
    union_subset paid.some.realSupport paid.some.imagSupport,?_⟩
  intro small Y₀ T t hr hi symbol
  let offer := prepaidGridReturn (κ:=Reg) («ι»:=L) (M:=M) (q:=q) j dual basis R m depth c.determinant
  let buy := exists_purchasedWord_velocity_proportional (κ:=Reg) («ι»:=L) (q:=q) (M:=M)
    j dual basis R m depth c.determinant
  have gain : offer.1*((site.amplitude^slot.exponent)/
      (Real.sqrt (site.amplitude^slot.exponent)*slot.determinant)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left band.2.2.2.2
      (zero_le_one.trans buy.choose_spec.choose_spec.1)).trans small
  obtain ⟨f,fr,fi,le⟩ := buy.choose_spec.choose_spec.2.2 slot (site.chart slot.source)
    atlas site.G smooth site.slope site.amplitude site.δ slot.exponent 0 0 slot.exponent
    site.slope_le site.positive site.small (Real.rpow_pos_of_pos site.positive _)
    le_rfl le_rfl (Or.inl rfl) (Or.inl rfl) band.1 band.2.1 det band.2.2.2.1
    gain geom fees.1 fees.2 paid Y₀ T t hr hi symbol
  rw [add_zero] at le
  refine ⟨f,fr.budget.2.1,le,?_⟩
  intro N hN v
  exact ⟨fr.change_width hN Subset.rfl Subset.rfl,fi.change_width hN Subset.rfl Subset.rfl⟩

namespace RegisteredGridSpectrum
variable [Fintype Cut] [DecidableEq Cut]
  {U : MixedPhysicalWeight Reg n M} (base : MixedPhysicalSite Reg L n M)
  (phase : Reg → M → ℝ) (wave : Reg → ℝ)
  (G : RegisteredGridSpectrum (base.withMaterialPhases phase wave) U U U 0 Cut)
  (geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg L S F n q)

private theorem second_body_source
    (a : Fin G.count) :
    let site := base.withMaterialPhases phase wave
    let slot := localReturnWord j base phase wave G geometry a
    slot.domain ⊆ (site.chart slot.source).target →
    slot.body ⊆ (site.chart slot.source).target →
    (site.chart slot.source).symm '' slot.body ⊆ closure (localSourceSet base phase wave G a) := by
  intro site slot domTarget bodyTarget
  let raw := mixedGridWord site G.labels G.origin geometry a
  let e := site.chart slot.source
  let mask := fun z ↦ G.partition (mixedGridCell G.labels a) (e.symm z)
  rintro x ⟨y,hy,rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro T hT
  have pulled : (e.symm : X → M) ⁻¹' T ∈ 𝓝 y := (e.continuousAt_symm (bodyTarget hy)) hT
  change y ∈ closure {t | t ∈ slot.domain ∧ (slot.forcing.1 t ≠ 0 ∨ slot.forcing.2 t ≠ 0)} at hy
  obtain ⟨t,ht,dom,nz⟩ := (mem_closure_iff_nhds.mp hy) ((e.symm : X → M) ⁻¹' T) pulled
  have owner : e.symm t ∈ e.source := e.map_target (domTarget dom)
  refine ⟨e.symm t,ht,owner,?_⟩
  change ∃ u v, foldedIntegerSource (site.forcing U U U 0 slot.source u v (e (e.symm t))) slot.label ≠ 0
  by_contra! vanish
  have read : slot.reads j e e mask (site.forcing U U U 0 slot.source) :=
    raw.withFoldedSource_reads j base phase wave U U U 0 mask domTarget slot.source
  have zero : ∀ u v, integerReturnPrincipal j slot.forcing u v t = 0 := by
    intro u v
    rw [read t dom owner u v]
    simp only [Function.comp_apply,vanish,add_zero,mul_zero,zero_div]
  have erased := integerReturnPrincipal_zero_at j slot.forcing t zero
  exact nz.elim (fun bad ↦ bad erased.1) (fun bad ↦ bad erased.2)

/-- The masked singleton input of the actual split, on row zero. The
price retains both mean coefficients inside the original discounts.
It does not require a separate bound of three on either coefficient.
All observations and run exponents come after the chosen placement. -/
theorem prepaid_second_mixed_cells
    (R : MixedInverseRates) (tariff : MixedStageRates) (m depth : ℕ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ) (nonneg : 0 ≤ τ)
    (cover : MixedPrimaryCover (base.withMaterialPhases phase wave) U)
    (value : L → X → ℝ) (error : L → X → ℕ → ℝ) :
    let site := base.withMaterialPhases phase wave
    let N := m+3+depth
    let rate := foldedPhysicalSeedRate j N 1 cut primary second third 0
    let c := rate.stageRates tariff τ
    let fees := mixedUnitFees (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth
    let cell := mixedGridCell G.labels
    let raw := mixedGridWord site G.labels G.origin geometry
    let mask := fun (a : Fin G.count) (z : X) ↦ G.partition (cell a)
      ((site.chart (raw a).source).symm z)
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    mixedModeFitsFour (q:=q) j dual basis base R c m depth 0 cover.countRate cover.loss →
    3 ≤ c.gap*((depth+1:ℕ):ℝ) →
    fees.1*((c.determinant:ℝ)*site.amplitude^c.gap) ≤ 1 →
    (∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*site.amplitude^(-c.cutLoss)) →
    (∀ a, keep a → R.words j dual basis ({(raw a).blank with seed := 1} : Word)
      (site.chart (raw a).source) site.G site.slope site.amplitude N) →
    (∀ a, keep a → (raw a).domain ∩ tsupport (mask a) ⊆ (raw a).outerBody) →
    (∀ a, keep a → ∀ z ∈ (raw a).samples ∩ tsupport (mask a),
      Nonempty (MixedCellPointTables (raw a) site U U U 0 N (mask a)
        cut primary second third τ z)) →
    (∀ a, keep a → G.body (cell a) ⊆ (raw a).domain) →
    (∀ a, keep a → (site.chart (raw a).source).symm '' (raw a).outerBody ⊆
      site.window (raw a).source) →
    (∀ a, keep a → let w := site.amplitude^(raw a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (raw a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(raw a).determinant ∧
      w/(Real.sqrt w*(raw a).determinant) ≤ c.determinant*site.amplitude^c.gap) →
    let W := fun a ↦ (raw a).prepaidMaterialCell j site U U U 0 (mask a) N
      cut primary second third τ
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude
      fees.1 fees.2 (site.transition m) site.δ value error
    quarticModeBill site 1 m data keep ∧
    ∀ a, keep a →
      G.reads data a ∧
      ∃ paid : (W a).sourcePlaced j (site.chart (W a).source) site.G m depth
          site.slope site.amplitude fees.1 fees.2,
        let P := paid.some.mode
        data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
        (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ
          P.imagField (data.packetValue b z a)) ∧
        tsupport P.realField ∪ tsupport P.imagField ⊆ tsupport (G.partition (cell a)) ∧
        tsupport P.realField ∪ tsupport P.imagField ⊆ closure (localSourceSet base phase wave G a) ∧
        tsupport P.realField ∪ tsupport P.imagField ⊆ (site.chart (W a).source).symm '' (W a).body ∧
        nativeMixedRows (q:=q) j dual basis site R c m depth (W a) P ∧
        (∀ b z k, k ≤ m → data.packetError b z k a ≤ site.amplitude^(119/40:ℝ)) ∧
        ∀ (r : ℕ) (β : ℝ), 0 ≤ β → ∀ (b : L) (z v : X), z ∈ site.obs b →
          2*‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640) < |G.entry a b z v v| →
          let e := site.chart b
          let strain := quarticPacketComponent e v v
            (linearStrain (I:=IM) site.σ site.reference P.realField) z
          ‖v‖^2*site.amplitude^(9/8-β+blockExponent r/640) < |strain| ∧
            e.symm z ∈ tsupport P.realField ∧
            |strain - G.entry a b z v v| ≤ site.amplitude^(119/40:ℝ)*‖v‖^2 := by
  intro site N rate c fees cell raw mask keep price depthGain small cuts shape support points
    inside inWindow band W data
  let amount := rate.positiveRate.value site.amplitude site.δ τ (0:Fin 3).val
  let priced := fun t l ↦ {geometry t l with seed := amount}
  have geom (a) (ha : keep a) :
      R.words j dual basis (W a) (site.chart (W a).source) site.G site.slope site.amplitude N := by
    have off (y : X) (hy : y ∈ (raw a).domain) (miss : y ∉ (raw a).outerBody) : mask a y = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ miss (support a ha ⟨hy,h⟩))).eq_of_nhds
    exact (raw a).prepaid_geometry_of_mask_samples j dual basis site R U U U 0 N (mask a)
      cut primary second third τ nonneg (shape a ha) off (band a ha).2.1
      (fun z hz ↦ (points a ha z hz).some)
  have seed (a : Fin G.count) :
      (W a).seed ≤ (c.seed:ℝ)*site.amplitude^(-c.seedLoss)*site.δ^(-3*((0:Fin 3).val:ℝ)/2) :=
    ((raw a).prepaidMaterialCell_seed_value j site U U U 0 N (mask a)
      cut primary second third τ tariff).le
  constructor
  · have letters (b : L) (z : X) (hz : z ∈ base.obs b) :
        ((occupiedFeedbackPalette U U U 0 {(base.chart b).symm z}).card:ℝ) ≤
          (cover.countRate:ℝ)*base.amplitude^(-(cover.loss:ℝ)) := by
      simp only [occupiedFeedbackPalette,Fin.val_zero,show ¬ 1 ≤ (0:ℕ) by decide,
        show ¬ 2 ≤ (0:ℕ) by decide,if_false,Finset.union_empty]
      exact cover.occupied_letter_price b z hz
    exact bill_of_local_mode_price j dual basis base phase wave G priced
      cover.hasLetterOrder (by simp) (by simp) R c m depth cover.countRate cover.loss
      keep price depthGain small letters cuts value error geom band (fun a _ ↦ seed a)
  intro a ha
  have read : G.reads data a := by
    intro b z hz u v
    refine mixedGrid_observed_principal site j U U U 0 G.partition G.labels G.origin
      geometry a ?_ b z u v hz
    intro x hx
    obtain ⟨inChart,inBody⟩ := G.carries (cell a) x hx
    exact ⟨inChart,inside a ha inBody⟩
  have geo := geom a ha
  obtain ⟨paid,ready,imag,body,rows⟩ := MixedPhysicalSite.second_native_mode j dual basis
    site R c m depth W value error a geo (inWindow a ha) (band a ha)
  have outer : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing geo.compact.isClosed geo.input.2.2.1
  have target : (W a).body ⊆ (site.chart (W a).source).target :=
    outer.trans (geo.sampledBody.trans (geo.sample.trans geo.inChart))
  have carried := mixedFoldedBody_subset_partition (raw a) j site U U U 0 G.partition
    (cell a) (mask a) (fun _ _ h ↦ h) target
  have localBody := second_body_source j base phase wave G priced a geo.inChart target
  have plain := seed a
  rw [show (-3*((0:Fin 3).val:ℝ)/2) = 0 by norm_num,Real.rpow_zero,mul_one] at plain
  have charge (b : L) (z : X) (k : ℕ) (hk : k ≤ m) :
      data.packetError b z k a ≤ site.amplitude^(119/40:ℝ) :=
    G.second_mixed_packet_charge j dual basis R c m depth cover price depthGain small
      cuts W a geo.seed_pos.le (band a ha) plain value error b z k hk
  refine ⟨read,paid,ready,imag,body.trans carried,body.trans localBody,body,rows,charge,?_⟩
  intro r β bn b z v obs large e strain
  obtain ⟨g,same,measured,bound,heavy,hit⟩ := G.second_charged_strain data m a
    paid.some.mode read ready r β bn b z v obs (charge b z 0 (Nat.zero_le m)) large
  refine ⟨heavy,hit,?_⟩
  have eq : strain = G.entry a b z v v +
      data.wavelength a * (data.carrier b a z * g.transport z).re := same
  rw [eq,add_sub_cancel_left]
  exact measured.trans bound

end RegisteredGridSpectrum

#print axioms MixedPhysicalSite.second_native_mode
#print axioms RegisteredGridSpectrum.prepaid_second_mixed_cells

end CriticalEmbedding.Convergence
end
