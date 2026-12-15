import CriticalEmbedding.Convergence.PhysicalSpatialReturnPurchase
import CriticalEmbedding.Feedback.RadialPaymentInputs

/-!
# Registered mixed entries with native velocities

Use the folded source actually constructed from the local sample tables.
Every selected mode carries its own pair of demodulated jets. Both
summation bounds are proved on the mixed subfamily, without restrictions
on the original mean prices or demands on the harmonics.
-/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace RegisteredGridSpectrum

section Filtered
open scoped Classical
variable {κ «ι» J S F M : Type*} {n q N : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Restrict the original velocity and error estimates to the selected
indices by reindexing. The closed supports and the active sum are
transported by the same equivalence, also for an empty selection. -/
theorem registered_subfamily_charges (I : Finset (Fin N)) (W : Fin N → Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (chart : «ι» → OpenPartialHomeomorph M X) (L m : ℕ) {μ h C K T v c g : ℝ}
    (hh : 0 < h) (hμ : |μ| ≤ 1) (hv : 0 < v) (hC : 1 ≤ C) (hK : 0 ≤ K) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (small : C*(c*h^g) ≤ 1) (seed : ∀ a ∈ I, 0 ≤ (W a).seed)
    (band : ∀ a ∈ I, let w := h^(W a).exponent
      v ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧ v^(1/2:ℝ) ≤ c*(W a).determinant ∧
        w/(Real.sqrt w*(W a).determinant) ≤ c*h^g)
    (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) (b : «ι») (z : X) :
    let «D» := mixedComponentData W j chart L m μ h C K T v meanValue meanError
    let active := I.filter (fun a ↦ (chart b).symm z ∈ (chart (W a).source).symm '' (W a).body)
    (∑ a ∈ I, «D».packetValue b z a) ≤ mixedMovementPrice T c K m L*v^(-3/2:ℝ)*(∑ a ∈ active, (W a).seed) ∧
    ∀ k ≤ m, (∑ a ∈ I, «D».packetError b z k a) ≤ mixedLastPrice T C c K m L*h^(g*((L+1:ℕ):ℝ))*(∑ a ∈ active, (W a).seed) := by
  classical
  intro «D» active
  let e := (Fintype.equivFin ↥I).symm
  let pick := fun a ↦ (e a).1
  have total (f : Fin N → ℝ) : (∑ a ∈ I, f a) = ∑ s, f (pick s) :=
    (Finset.sum_attach I f).symm.trans (e.sum_comp (fun a : ↥I ↦ f a.val)).symm
  let list := fun s ↦ W (pick s)
  have sameActive : (∑ a ∈ active, (W a).seed) =
      ∑ s ∈ activeIntegerPacketModes chart (fun t ↦ (list t).source) (fun t ↦ (list t).body) b z,
        (list s).seed := by
    dsimp only [active,activeIntegerPacketModes]
    rw [Finset.sum_filter,Finset.sum_filter]
    exact total (fun a ↦ if (chart b).symm z ∈ (chart (W a).source).symm '' (W a).body
      then (W a).seed else 0)
  have sum := mixedComponentData_charges list j chart L m hh hμ hv hC hK hc hT small
    (fun s ↦ seed (pick s) (e s).2) (fun s ↦ band (pick s) (e s).2)
    meanValue meanError b z
  rw [sameActive]
  constructor
  · rw [total («D».packetValue b z)]
    exact sum.1
  · intro k hk
    rw [total («D».packetError b z k)]
    exact sum.2 k hk
end Filtered

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
local notation "X" => E n
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M
variable [Fintype Cut]

private theorem registered_incoming_words {U : Weight} {p : WeightCarrierTable U.weight}
    (lift : LiftedWeightCarriers p Row) (P : Finset κ) (degree : ℕ) (e : OpenPartialHomeomorph M X) (O : Set X)
    (f : X → X → X → (Row →₀ ℝ) × (Row →₀ ℝ)) (uses : PhysicalReturnUsesSource lift e O f)
    (supported : ∀ z ∈ O, ∀ u v, IntegerTableOn P degree (f u v z)) :
    ∀ z ∈ O, ∀ u, IntegerVelocityWordsAt lift P degree e z u := by
  intro z hz u
  apply integerVelocityWords_of_closed_carriers lift P degree e z u
    (fun a ↦ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a))
    (fun _ ↦ Set.subset_union_left) (fun _ ↦ Set.subset_union_right)
  intro a active
  rcases uses z hz a active with zero | ⟨w,hw,d,v,nonzero⟩
  · rw [zero]; exact integerPrimaryWords_zero_mem P degree
  · by_contra absent
    have opposite : -lift.label a ∉ integerPrimaryWords P degree := fun yes ↦ absent (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p₁,q₁⟩ := supported w hw d v _ absent
    obtain ⟨p₂,q₂⟩ := supported w hw d v _ opposite
    simp [p₁,p₂,q₁,q₂] at nonzero

variable {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
local notation "live" => site.withMaterialPhases phase wave
variable (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (geometry : Cut → (κ →₀ ℤ) → MixedIntegerWord κ «ι» S F n q)
  (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
local notation "cell" => mixedGridCell G.labels
local notation "baseWord" => mixedGridWord live G.labels G.origin geometry
local notation "maskAt" => (fun (a : Fin G.count) (y : X) ↦ G.partition (cell a) (((live).chart (G.origin (cell a))).symm y))
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth

/-- Choose the mode and certify its two jets in the same application
of the integer inverse. This part precedes all summation estimates. -/
theorem registered_folded_pieces
    (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ) :
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j β basis ((baseWord a).withFoldedSource j (live) U V Z i (maskAt a))
      ((live).chart (baseWord a).source) (live).G (live).slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → G.body (cell a) ⊆ (baseWord a).domain) →
    (∀ a, keep a → ((live).chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆
      (live).window (baseWord a).source) →
    (∀ a, keep a → let w := site.amplitude^(baseWord a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (baseWord a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(baseWord a).determinant ∧
      w/(Real.sqrt w*(baseWord a).determinant) ≤ c.determinant*site.amplitude^c.gap) →
    let W := fun a ↦ (baseWord a).withFoldedSource j (live) U V Z i (maskAt a)
    let data := mixedComponentData W j (live).chart depth m site.slope site.amplitude (fees).1 (fees).2
      (site.transition m) site.δ value error
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ P.imagField (data.packetValue b z a)) ∧
      tsupport P.realField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.imagField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ closure (localSourceSet site phase wave G a) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ (site.chart (W a).source).symm '' (W a).body ∧
      nativeMixedRows (q:=q) j β basis site R c m depth (W a) P) := by
  classical
  intro keep geom inside inWindow band W data
  let L := live
  have outer (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing (geom a ha).compact.isClosed (geom a ha).input.2.2.1
  have target (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (L.chart (W a).source).target :=
    (outer a ha).trans ((geom a ha).sampledBody.trans ((geom a ha).sample.trans (geom a ha).inChart))
  have carried (a : Fin G.count) (ha : keep a) :
      (L.chart (W a).source).symm '' (W a).body ⊆ tsupport (G.partition (cell a)) :=
    mixedFoldedBody_subset_partition (baseWord a) j L U V Z i G.partition (cell a) (maskAt a)
      (fun _ _ h ↦ h) (target a ha)
  intro a ha
  constructor
  · intro b z hz u v
    refine mixedGrid_observed_principal L j U V Z i G.partition G.labels G.origin geometry a ?_ b z u v hz
    intro x hx
    obtain ⟨inChart,inBody⟩ := G.carries (cell a) x hx
    exact ⟨inChart,inside a ha inBody⟩
  let «D» := W a
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have cc : 0 ≤ (fees).1 := zero_le_one.trans E.1
  have kk : 0 ≤ (fees).2 := E.2.1
  have hw : 0 < L.amplitude^«D».exponent := Real.rpow_pos_of_pos L.positive _
  have hd : 0 < «D».determinant := (band a ha).2.2.1
  have hs : 0 ≤ «D».seed := (geom a ha).seed_pos.le
  have hvel : 0 ≤ «D».velocity depth L.slope L.amplitude (fees).1 (fees).2 := by
    dsimp [MixedIntegerWord.velocity,integerReturnRawVelocity]; positivity
  have herr : 0 ≤ «D».error depth L.amplitude (fees).1 (fees).2 := by
    dsimp [MixedIntegerWord.error,integerReturnRawError]; positivity
  have paid := E.2.2 «D» (L.chart «D».source) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale:ℝ)⁻¹) L.slope L.amplitude L.slope_ne L.positive hd
    (band a ha).2.1 (geom a ha)
  have ready := mixedPurchasedPiece_ready W j L.atlas L.window L.closed L.inside L.center L.scale L.smallScale
    L.reference L.smooth m depth L.slope L.amplitude (fees).1 (fees).2 L.δ (Real.rpow_pos_of_pos L.positive _)
    (Real.rpow_le_one L.positive.le L.small L.exponent_nonneg) value error a
    (geom a ha).openDomain (geom a ha).inChart
    ((geom a ha).compact.of_isClosed_subset isClosed_closure (outer a ha))
    ((outer a ha).trans (geom a ha).sampledBody) (geom a ha).sample
    ((Set.image_mono (outer a ha)).trans (inWindow a ha)) hvel herr paid

  have localBody : (L.chart «D».source).symm '' «D».body ⊆ closure (localSourceSet site phase wave G a) := by
    let e := L.chart «D».source
    rintro x ⟨y,hy,rfl⟩
    apply mem_closure_iff_nhds.mpr
    intro T hT
    have pulled : (e.symm : X → M) ⁻¹' T ∈ 𝓝 y := (e.continuousAt_symm (target a ha hy)) hT
    change y ∈ closure {t | t ∈ «D».domain ∧ («D».forcing.1 t ≠ 0 ∨ «D».forcing.2 t ≠ 0)} at hy
    obtain ⟨t,ht,dom,nz⟩ := (mem_closure_iff_nhds.mp hy) ((e.symm : X → M) ⁻¹' T) pulled
    have owner : e.symm t ∈ e.source := e.map_target ((geom a ha).inChart dom)
    refine ⟨e.symm t,ht,owner,?_⟩
    change ∃ u v, foldedIntegerSource (L.forcing U V Z i «D».source u v (e (e.symm t))) «D».label ≠ 0
    by_contra! vanish
    have read : «D».reads j e e (maskAt a) (L.forcing U V Z i «D».source) :=
      (baseWord a).withFoldedSource_reads j site phase wave U V Z i (maskAt a) (geom a ha).inChart «D».source
    have zero : ∀ u v, integerReturnPrincipal j «D».forcing u v t = 0 := by
      intro u v
      rw [read t dom owner u v]
      simp only [Function.comp_apply,vanish,add_zero,mul_zero,zero_div]
    have erased := integerReturnPrincipal_zero_at j «D».forcing t zero
    exact nz.elim (fun bad ↦ bad erased.1) (fun bad ↦ bad erased.2)
  refine ⟨paid.some.mode,ready.1,fun b z hz ↦ (ready.2 b z hz).2,
    paid.some.realSupport.trans (carried a ha),paid.some.imagSupport.trans (carried a ha),
    (union_subset paid.some.realSupport paid.some.imagSupport).trans localBody,
    union_subset paid.some.realSupport paid.some.imagSupport,?_⟩
  intro small Y₀ T t hr hi symbol
  let offer := prepaidGridReturn (κ:=κ) («ι»:=«ι») (M:=M) (q:=q) j β basis R m depth c.determinant
  let buy := exists_purchasedWord_velocity_proportional (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j β basis R m depth c.determinant
  have gain : offer.1*((L.amplitude^«D».exponent)/(Real.sqrt (L.amplitude^«D».exponent)*«D».determinant)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (band a ha).2.2.2.2 (zero_le_one.trans buy.choose_spec.choose_spec.1)).trans small
  obtain ⟨f,fr,fi,le⟩ := buy.choose_spec.choose_spec.2.2 «D» (L.chart «D».source)
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart _) _ _) L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale:ℝ)⁻¹) L.slope L.amplitude L.δ
    «D».exponent 0 0 «D».exponent L.slope_le L.positive L.small (Real.rpow_pos_of_pos L.positive _)
    le_rfl le_rfl (Or.inl rfl) (Or.inl rfl) (band a ha).1 (band a ha).2.1 hd (band a ha).2.2.2.1
    gain (geom a ha) (fees).1 (fees).2 paid Y₀ T t hr hi symbol
  rw [add_zero] at le
  refine ⟨f,fr.budget.2.1,le,?_⟩
  intro N hN v
  exact ⟨fr.change_width hN Subset.rfl Subset.rfl,fi.change_width hN Subset.rfl Subset.rfl⟩

section Active
open scoped Classical

/-- The active cuts and signed letters may be counted through source
ancestry or through the palette of all rooms meeting the observation. -/
theorem registered_folded_budget
    (cover : MixedPrimaryCover (live) U)
    (ancestry : ((1 ≤ i.val → (live).uses V ((live).forcing U U U 0)) ∧
      (2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))) ∨ roomPaletteBound site phase wave G cover)
    (cuts : ∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*site.amplitude^(-c.cutLoss)) :
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j β basis ((baseWord a).withFoldedSource j (live) U V Z i (maskAt a))
      ((live).chart (baseWord a).source) (live).G (live).slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → (baseWord a).seed ≤ (c.seed:ℝ)*site.amplitude^(-c.seedLoss)*site.δ^(-3*(i.val:ℝ)/2)) →
    let W := fun a ↦ (baseWord a).withFoldedSource j (live) U V Z i (maskAt a)
    let L := live
    ∀ b z, z ∈ L.obs b →
    let I := Finset.univ.filter keep
    let active := I.filter fun a ↦ (L.chart b).symm z ∈ (L.chart (W a).source).symm '' (W a).body
    (∑ a ∈ active, (W a).seed) ≤ ((c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed)*
      L.amplitude^(-(c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss))*L.δ^(-3*(i.val:ℝ)/2) := by
  intro keep geom seed W L b z hz I active
  have outer (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (W a).outerBody :=
    mixedWordBody_subset (W a).forcing (geom a ha).compact.isClosed (geom a ha).input.2.2.1
  have target (a : Fin G.count) (ha : keep a) : (W a).body ⊆ (L.chart (W a).source).target :=
    (outer a ha).trans ((geom a ha).sampledBody.trans ((geom a ha).sample.trans (geom a ha).inChart))
  have carried (a : Fin G.count) (ha : keep a) :
      (L.chart (W a).source).symm '' (W a).body ⊆ tsupport (G.partition (cell a)) :=
    mixedFoldedBody_subset_partition (baseWord a) j L U V Z i G.partition (cell a) (maskAt a)
      (fun _ _ h ↦ h) (target a ha)
  have kept {a} (ha : a ∈ I) : keep a := (Finset.mem_filter.mp ha).2
  rcases ancestry with ⟨priorB,priorC⟩ | rooms
  · have ht : z ∈ (L.chart b).target := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    obtain ⟨U₀,openU,center,hnear⟩ := exists_primary_patch_at_observation L.chart cover.source cover.body cover.closed b z ht
    let O := U₀ ∩ (L.chart b).target
    have oo : IsOpen O := openU.inter (L.chart b).open_target
    have zo : z ∈ O := ⟨center,ht⟩
    let P := integerObservedPrimaries L.chart cover.source cover.body cover.primary b z
    let ka := U.carriers (L.phase b) (L.wavelength b)
    let kb := V.carriers (L.phase b) (L.wavelength b)
    let kc := Z.carriers (L.phase b) (L.wavelength b)
    have w₁ (y : X) (hy : y ∈ O) (u : X) : IntegerVelocityWordsAt ka P 1 (L.chart b) y u := by
      apply integerVelocityWords_of_closed_carriers ka P 1 _ y u _ cover.realBody cover.imagBody
      intro a hit
      have mem : a ∈ activeIntegerPacketModes L.chart cover.source cover.body b y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
      exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P _).2 (Or.inr
        ⟨cover.primary a,Finset.mem_image.mpr ⟨a,hnear y hy.1 mem,rfl⟩,cover.label a⟩))
    have w₂ (need : 1 ≤ i.val) : ∀ y ∈ O, ∀ u, IntegerVelocityWordsAt kb P 2 (L.chart b) y u := by
      apply registered_incoming_words (U := V) kb P 2 (L.chart b) O (L.forcing U U U 0 b)
        (priorB need b O oo Set.inter_subset_right)
      intro y hy a d
      exact (physicalGram_integerTableOn ka ka P 1 1 _ y a d (w₁ y hy a) (w₁ y hy d)).neg
    have w₃ (need : 2 ≤ i.val) : ∀ y ∈ O, ∀ u, IntegerVelocityWordsAt kc P 3 (L.chart b) y u := by
      apply registered_incoming_words (U := Z) kc P 3 (L.chart b) O (L.forcing U V U 1 b)
        (priorC need b O oo Set.inter_subset_right)
      intro y hy a d
      exact ((physicalGram_integerTableOn ka kb P 1 2 _ y a d (w₁ y hy a) (w₂ (by omega) y hy d)).add
        (physicalGram_integerTableOn kb ka P 2 1 _ y a d (w₂ (by omega) y hy a) (w₁ y hy d))).neg
    have count : (P.card:ℝ) ≤ cover.countRate*L.amplitude^(-(cover.loss:ℝ)) :=
      (show (P.card:ℝ) ≤ ((activeIntegerPacketModes L.chart cover.source cover.body b z).card:ℝ) by
        exact_mod_cast integerObservedPrimaries_card L.chart cover.source cover.body cover.primary b z).trans (cover.count b z hz)

    refine mixedWord_active_source_price active (G.partition.fintsupport ((L.chart b).symm z)) cell
      (fun a ↦ (W a).label) P (i.val+2) i.val (fun a ↦ (W a).seed)
      L.positive L.small (Real.rpow_pos_of_pos L.positive _) cover.countRate.2 c.seed.2 c.cut.2 cover.loss.2
      count (cuts _) ?_ ?_ (mixedGridCell_label_injective G.labels).injOn
      (fun a ha ↦ seed a (kept (Finset.mem_filter.mp ha).1))
    · intro a ha
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp ha
      exact (G.partition.mem_fintsupport_iff _ _).mpr (carried a (kept mem) hit)
    · intro a ha
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp ha
      have h := kept mem
      have read := (baseWord a).withFoldedSource_reads j site phase wave U V Z i (maskAt a) (geom a h).inChart b
      exact (W a).body_character j (L.chart (W a).source) (L.chart b) (geom a h).inChart
        (target a h) ka kb kc i P oo zo ht hit w₁ w₂ w₃ (maskAt a) (fun y hy hit _ ↦ read y hy hit)

  · obtain ⟨P,count,subset⟩ := rooms ((L.chart b).symm z)
    refine mixedWord_active_source_price active (G.partition.fintsupport ((L.chart b).symm z)) cell
      (fun a ↦ (W a).label) P (i.val+2) i.val (fun a ↦ (W a).seed)
      L.positive L.small (Real.rpow_pos_of_pos L.positive _) cover.countRate.2 c.seed.2 c.cut.2 cover.loss.2
      count (cuts _) ?_ ?_ (mixedGridCell_label_injective G.labels).injOn
      (fun a ha ↦ seed a (kept (Finset.mem_filter.mp ha).1))
    · intro a ha
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp ha
      exact (G.partition.mem_fintsupport_iff _ _).mpr (carried a (kept mem) hit)
    · intro a ha
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp ha
      have h := kept mem
      have owner : G.palette (cell a) ⊆ P := subset _ (carried a h hit)
      have sub : G.labels (cell a) ⊆ integerPrimaryWords (G.palette (cell a)) (i.val+2) := by
        unfold labels selectedReturnWordSet
        exact integerPatchActive_subset _ _ _ _
      exact integerPrimaryWords_mono_palette owner _ (sub (mixedGridIndex G.labels a).2.property)

end Active

/-- Price the mixed coefficients without changing any entry of the
scheduled rate. The active count, the velocity and the error use the
same filtered set. The fields still carry the direct velocity estimate. -/
theorem registered_folded_entries
    (cover : MixedPrimaryCover (live) U)
    (ancestry : ((1 ≤ i.val → (live).uses V ((live).forcing U U U 0)) ∧
      (2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))) ∨ roomPaletteBound site phase wave G cover)
    (value : «ι» → X → ℝ) (error : «ι» → X → ℕ → ℝ)
    (price : mixedModeFitsFour (q:=q) j β basis (live) R c m depth i cover.countRate cover.loss)
    (depthGain : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (smallGain : (fees).1*((c.determinant:ℝ)*site.amplitude^c.gap) ≤ 1)
    (cuts : ∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*site.amplitude^(-c.cutLoss)) :
    let keep := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, keep a → R.words j β basis ((baseWord a).withFoldedSource j (live) U V Z i (maskAt a))
      ((live).chart (baseWord a).source) (live).G (live).slope site.amplitude (m+3+depth)) →
    (∀ a, keep a → G.body (cell a) ⊆ (baseWord a).domain) →
    (∀ a, keep a → ((live).chart (baseWord a).source).symm '' (baseWord a).outerBody ⊆
      (live).window (baseWord a).source) →
    (∀ a, keep a → let w := site.amplitude^(baseWord a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (baseWord a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(baseWord a).determinant ∧
      w/(Real.sqrt w*(baseWord a).determinant) ≤ c.determinant*site.amplitude^c.gap) →
    (∀ a, keep a → (baseWord a).seed ≤ (c.seed:ℝ)*site.amplitude^(-c.seedLoss)*site.δ^(-3*(i.val:ℝ)/2)) →
    let W := fun a ↦ (baseWord a).withFoldedSource j (live) U V Z i (maskAt a)
    let data := mixedComponentData W j (live).chart depth m site.slope site.amplitude (fees).1 (fees).2
      (site.transition m) site.δ value error
    (∀ a, keep a → G.reads data a ∧ ∃ P : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a P ∧
      (∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z (m+2) site.δ P.imagField (data.packetValue b z a)) ∧
      tsupport P.realField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.imagField ⊆ tsupport (G.partition (cell a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ closure (localSourceSet site phase wave G a) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ (site.chart (W a).source).symm '' (W a).body ∧
      nativeMixedRows (q:=q) j β basis site R c m depth (W a) P) ∧
    quarticModeBill (live) i.succ m data keep := by
  classical
  intro keep geom inside inWindow band seed W data
  let L := live
  refine ⟨registered_folded_pieces (q:=q) j β basis site phase wave G geometry R c m depth
    value error geom inside inWindow band,?_⟩
  intro b z hz
  let I := Finset.univ.filter fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
  let active := I.filter fun a ↦ (L.chart b).symm z ∈ (L.chart (W a).source).symm '' (W a).body
  have kept {a} (ha : a ∈ I) : keep a := (Finset.mem_filter.mp ha).2
  have seeds := registered_folded_budget (q:=q) j β basis site phase wave G geometry R c m depth
    cover ancestry cuts geom seed b z hz
  obtain ⟨tight,discount⟩ := price
  have sums (k : ℕ) (hk : k ≤ m) := by
    have spec := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    have C₀ : 0 ≤ (fees).1 := zero_le_one.trans spec.1
    have K₀ : 0 ≤ (fees).2 := spec.2.1
    have hT : 0 ≤ L.transition m := zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
    have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant (fees).2 m depth := by
      dsimp only [mixedMovementPrice,packetTransitionPrice]; positivity
    have nonnegE : 0 ≤ mixedLastPrice (L.transition m) (fees).1 c.determinant (fees).2 m depth := by
      dsimp only [mixedLastPrice,packetTransportPrice]; positivity
    have bound := registered_subfamily_charges I W j L.chart depth m L.positive L.slope_le hv spec.1 K₀
      c.determinant.2 hT smallGain (fun a ha ↦ (geom a (kept ha)).seed_pos.le)
      (fun a ha ↦ band a (kept ha)) value error b z
    let B := (c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed
    have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a+x)*L.amplitude^(3/160:ℝ) ≤ 1) :
        x*L.amplitude^(3/160:ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
        (Real.rpow_nonneg L.positive.le _)).trans hf
    exact registered_mode_sums (r := i.val) (L := depth) L.positive L.small
      L.exponent_nonneg L.exponent_small (by omega)
      (show 0 ≤ B by dsimp only [B]; positivity)
      nonnegM nonnegE tight depthGain
      (discounted _ _ c.meanMovement.property discount.1)
      (discounted _ _ c.meanError.property discount.2)
      seeds bound.1 (bound.2 k hk)

  exact ⟨(sums 0 (Nat.zero_le m)).1.trans_eq (one_mul _),
    fun k hk ↦ (sums k hk).2.trans_eq (one_mul _)⟩

#print axioms registered_subfamily_charges
#print axioms registered_folded_pieces
#print axioms registered_folded_budget
#print axioms registered_folded_entries

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
