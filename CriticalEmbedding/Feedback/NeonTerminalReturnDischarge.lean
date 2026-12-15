import CriticalEmbedding.Feedback.NeonPrimaryStrainAndTariff
import CriticalEmbedding.Feedback.HistoryOwnerEnvelope
import CriticalEmbedding.Feedback.ActualTerminalTable
import CriticalEmbedding.Feedback.ActualTerminalInjection

/-!
# Discharging per-slot terminal return, projection, and PlacedReturn obligations

Directly discharges the remaining per-slot terminal-return, moving kernel projection,
prefix-charge, and `SlowPair` hypotheses of
`exists_same_site_primary_package_of_capacity_menu_at_terminal_depth` and
`owner_homogeneous_strain_of_charged_delayed_return` from the canonical upstream constructors:

1. **`RegisteredSlotRepresentatives ... 0 0` & `PlacedReturn` strain readout**:
   - `registeredSlotRepresentatives_zero_strain`: proves directly from
     `PrimaryGaussianTransport.material_forcing_covector_metric` that any compactly placed
     pair `(U, V)` satisfying `RegisteredSlotRepresentatives ... 0 0 U V` has exact
     complexified homogeneous linear strain `2 * (hom_re + i * hom_im)` on `Ω`.
   - `placedReturn_homogeneous_telescoping`: sums the homogeneous edges of a `PlacedReturn`
     (as constructed by `PhysicalPlacedHermite.registered_room_placements`) into the exact
     telescoping terminal readout `-(2 * (carrier x * src (Fin.last (ℓ + 1)) ... q))`.
2. **Moving kernel projection bounds from `PurchasedNormalRowBounds`**:
   - `purchasedNormalRow_slot_projection_bounds`: discharges all five moving-projection
     hypotheses (`ker` membership, idempotence, `ForcingJet m ⟨d^2, _⟩`, `‖B‖ ≤ C`, and
     `‖A w - B‖ ≤ 1/2`) on each slot's own ball `ball z (3 * d / h^par.β) ⊆ O` using
     `Endpoint.exists_physical_projection_positive_jet_price`, `spatial_reader_drift`, and
     `registered_terminal_radius` — with a pre-state threshold `cut` and constant `C`.
3. **Terminal remainder `ForcingJet` and gate preservation**:
   - `terminal_remainder_rescale_from_primaryWidth`: rescales `registeredPrimaryWidth d` to `d`
     with zero constant loss.
   - `homogeneous_contraction_terminal_jet`: contracts a pure homogeneous `RegisteredFineReading`
     balance chain of length `L` into `ForcingJet m w₀ univ univ` with exponent
     `registeredTerminalLateExponent par L`.
   - `terminal_unentered_tail_forcingJet_of_prefix_charge` and
     `terminal_delayed_remainder_jet_of_paid_table_and_prefix_charge`: wire
     `ActualTerminalTable.registered_terminal_paid_table`,
     `ActualTerminalClock.registered_terminal_prefix_charge`, and
     `ActualTerminalInjection.registered_terminal_injection` into the exact `ForcingJet`
     and gate-preservation bounds for `registeredDelayedRemainder`.
4. **End-to-end wiring**:
   - `owner_homogeneous_strain_of_delayed_placement_and_table`: wires
     `MaterialHaarRoom.registered_actual_delayed_terminal_placement` (`R = 0, I = 0`) +
     `registered_terminal_paid_table` + `registered_terminal_prefix_charge` +
     `registered_terminal_injection` + `doubleVisitPhase_forcingJet` directly into
     `owner_homogeneous_strain_of_charged_delayed_return`.
   - `owner_slot_slowPair_and_strain_of_placedReturn` and
     `exists_same_site_primary_package_of_placedReturn_and_capacity_menu`: wire
     `HistoryOwnerEnvelope.history_owner_envelope` + `PlacedReturn` +
     `PurchasedNormalRowBounds` + `PhysicalIterationStandard` directly into
     `SameSitePrimaryPackage` with `SlowPair`, `O ⊆ ob.target`, `‖ξ‖ ≤ freq`, moving
     kernel projection, carrier `ForcingJet`, `roomCapFit`, `strainMargin`, and raw
     owner-chart `linearStrain` bounds all discharged.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint Correction.Phase1
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths SignedPencils.P04
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint.PrimaryGaussianTransport Endpoint.GaussianPrimary Endpoint.SpatialGaussianFamily

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

universe uRoom uTag uTest

private theorem pos33_tr : (0 : ℝ) < 33 := by norm_num
private theorem pos128_tr : (0 : ℝ) < 128 := by norm_num

/-! ### Section 1: Exact homogeneous `linearStrain` readout from `RegisteredSlotRepresentatives` & `PlacedReturn` -/

section HomogeneousSlotReadout

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {s : ℝ // 0 < s}

private theorem slot_single_zero_strain
    {S : Type} {k : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (F : M → Y) (smoothF : ContMDiff IM IY ∞ F)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) {σ : ℝ} (hσ : σ ≠ 0)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {Ω Z : Set X} (opΩ : IsOpen Ω) (inside : Ω ⊆ e.target)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ}
    (geo : PhysicalSourceRowGeometry stress σ (F ∘ (e.symm : X → M)) frame strength Ω Z ℓ Δ p
      cG G₀ R₀ R_B F₀ E₀)
    (C : X → X) (hC : ContDiffOn ℝ ∞ C Ω)
    (U : M → Y) (sU : ContMDiff IM IY ∞ U)
    (hrep : EqOn (U ∘ (e.symm : X → M))
      (registeredSlotVector stress met σ (F ∘ (e.symm : X → M)) frame strength C 0) Ω)
    {x : X} (hx : x ∈ Ω) (a d' : X) :
    let G := F ∘ (e.symm : X → M)
    let B₀ := physicalMaterialShapeRow stress σ G frame strength
    let t := stress.symm (symmetricSquareProduct X a d')
    let kv := metricKernelProjection met (B₀ x) t
    quarticPacketComponent e a d' (linearStrain (I := IM) σ F U) x =
      2 * homogeneousStress stress G C x kv := by
  intro G B₀ t kv
  let T0 : X → StrongDual ℝ S := 0
  obtain ⟨hV, hmeas⟩ := material_forcing_covector_metric stress met positive hσ G C T0
    frame strength opΩ geo hC contDiffOn_const
  let V := registeredSlotVector stress met σ G frame strength C T0
  have hlocal : U ∘ (e.symm : X → M) =ᶠ[𝓝 x] V :=
    Filter.eventuallyEq_of_mem (opΩ.mem_nhds hx) hrep
  have hspeed := increments_inducedMetric_hasDerivAt G V x a d'
    ((geo.smooth.contDiffAt (opΩ.mem_nhds hx)).differentiableAt (by simp))
    ((hV.contDiffAt (opΩ.mem_nhds hx)).differentiableAt (by simp))
  have hread := hspeed.unique (hmeas x hx a d')
  have hcross := metricCrossTerm_chart_eqOn e he F U smoothF sU a d' (inside hx)
  change _ = inner ℝ (fderiv ℝ G x a) (fderiv ℝ (U ∘ (e.symm : X → M)) x d') +
    inner ℝ (fderiv ℝ (U ∘ (e.symm : X → M)) x a) (fderiv ℝ G x d') at hcross
  rw [hlocal.fderiv_eq (𝕜 := ℝ)] at hcross
  change σ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := IM) F U) a d' x = _
  rw [hcross, hread]
  have hT0 : T0 x t = 0 ∧ T0 x kv = 0 := ⟨rfl, rfl⟩
  rw [hT0.1, hT0.2, sub_self, zero_add, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]

/-- Any smooth pair `(U, V)` satisfying `RegisteredSlotRepresentatives ... 0 0 U V` on an open
chart set `Ω ⊆ e.target` has exact complexified homogeneous linear strain equal to twice the
projected `homogeneousStress` on `Ω`. -/
theorem registeredSlotRepresentatives_zero_strain
    {S : Type} {k : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (F : M → Y) (smoothF : ContMDiff IM IY ∞ F)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) {σ : ℝ} (hσ : σ ≠ 0)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {Ω Z : Set X} (opΩ : IsOpen Ω) (inside : Ω ⊆ e.target)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ}
    (geo : PhysicalSourceRowGeometry stress σ (F ∘ (e.symm : X → M)) frame strength Ω Z ℓ Δ p
      cG G₀ R₀ R_B F₀ E₀)
    (χ : X → ℝ) (hχ : ContDiffOn ℝ ∞ χ Ω)
    (cov : X → X × X)
    (hcov1 : ContDiffOn ℝ ∞ (fun y => (cov y).1) Ω)
    (hcov2 : ContDiffOn ℝ ∞ (fun y => (cov y).2) Ω)
    (carrier : X → ℂ) (U V : M → Y)
    (sU : ContMDiff IM IY ∞ U) (sV : ContMDiff IM IY ∞ V)
    (hrep : RegisteredSlotRepresentatives stress met σ (F ∘ (e.symm : X → M)) frame strength
      e Ω χ cov carrier 0 0 U V) :
    ∀ x ∈ Ω, ∀ a d' : X,
      let G := F ∘ (e.symm : X → M)
      let B₀ := physicalMaterialShapeRow stress σ G frame strength
      let t := stress.symm (symmetricSquareProduct X a d')
      let kv := metricKernelProjection met (B₀ x) t
      (quarticPacketComponent e a d' (linearStrain (I := IM) σ F U) x : ℂ) +
        Complex.I * (quarticPacketComponent e a d' (linearStrain (I := IM) σ F V) x : ℂ) =
        2 * ((homogeneousStress stress G (fun y => χ y • (cov y).1) x kv : ℂ) +
          Complex.I * (homogeneousStress stress G (fun y => χ y • (cov y).2) x kv : ℂ)) := by
  intro x hx a d' G B₀ t kv
  have hrep1 : EqOn (U ∘ (e.symm : X → M))
      (registeredSlotVector stress met σ G frame strength (fun y => χ y • (cov y).1) 0) Ω := by
    intro y hy
    have h := hrep.1 hy
    simp only [Pi.zero_apply, smul_zero, sub_self] at h
    exact h
  have hrep2 : EqOn (V ∘ (e.symm : X → M))
      (registeredSlotVector stress met σ G frame strength (fun y => χ y • (cov y).2) 0) Ω := by
    intro y hy
    have h := hrep.2 hy
    simp only [Pi.zero_apply, smul_zero, add_zero] at h
    exact h
  have h1 := slot_single_zero_strain F smoothF e he stress met positive hσ frame strength
    opΩ inside geo (fun y => χ y • (cov y).1) (hχ.smul hcov1) U sU hrep1 hx a d'
  have h2 := slot_single_zero_strain F smoothF e he stress met positive hσ frame strength
    opΩ inside geo (fun y => χ y • (cov y).2) (hχ.smul hcov2) V sV hrep2 hx a d'
  rw [h1, h2]
  push_cast
  ring

private theorem ordinaryReturnCovectors_smooth_pair (c : X) (d : ℝ)
    (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) {Ω : Set X}
    (hphase : ContDiffOn ℝ ∞ carrier Ω) :
    ContDiffOn ℝ ∞ (fun x => (ordinaryReturnCovectors c d β carrier A B a b x).1) Ω ∧
    ContDiffOn ℝ ∞ (fun x => (ordinaryReturnCovectors c d β carrier A B a b x).2) Ω := by
  let y := fun x : X => d⁻¹ • (x - c)
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sA := (A.smooth'.comp sy).contDiffOn (s := Ω)
  have sB := (B.smooth'.comp sy).contDiffOn (s := Ω)
  have sa := (a.smooth'.comp sy).contDiffOn (s := Ω)
  have sb := (b.smooth'.comp sy).contDiffOn (s := Ω)
  have re := Complex.reCLM.contDiff.comp_contDiffOn hphase
  have im := Complex.imCLM.contDiff.comp_contDiffOn hphase
  have plus := hphase.mul (sA.add sB)
  have minus := (hphase.mul (contDiffOn_const (c := Complex.I))).mul (sA.sub sB)
  let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  constructor
  · exact ((((Complex.reCLM.contDiff.comp_contDiffOn plus).smul contDiffOn_const).add
      ((Complex.reCLM.contDiff.comp_contDiffOn minus).smul contDiffOn_const)).const_smul d).add
      ((sharp.contDiff.comp_contDiffOn ((re.smul sa).sub (im.smul sb))).const_smul (d ^ 2))
  · exact ((((Complex.imCLM.contDiff.comp_contDiffOn plus).smul contDiffOn_const).add
      ((Complex.imCLM.contDiff.comp_contDiffOn minus).smul contDiffOn_const)).const_smul d).add
      ((sharp.contDiff.comp_contDiffOn ((re.smul sb).add (im.smul sa))).const_smul (d ^ 2))

private theorem homogeneous_telescoping_sum {ℓ : ℕ} (p : ℂ) (f : Fin (ℓ + 1 + 1) → ℂ)
    (g : Fin (ℓ + 1) → ℂ) (h0 : f 0 = 0)
    (hstep : ∀ i : Fin (ℓ + 1), g i = 2 * (p * (f i.castSucc - f i.succ))) :
    (∑ i : Fin (ℓ + 1), g i) = -(2 * (p * f (Fin.last (ℓ + 1)))) := by
  have htele : (∑ i : Fin (ℓ + 1), (f i.castSucc - f i.succ)) =
      f 0 - f (Fin.last (ℓ + 1)) := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_sub_iff_add_eq_add.mpr
      ((Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f))
  rw [funext hstep, ← Finset.mul_sum, ← Finset.mul_sum, htele, h0]
  ring

/-- Given the witness pieces `(U, V)` of a `PlacedReturn` (with `RegisteredSlotRepresentatives ... 0 0`
on every visit `p : Fin (ℓ + 1)`) and a homogeneous telescoping balance sequence
`src : Fin (ℓ + 1 + 1) → SchwartzMap X ((N.row z).ker →L[ℝ] ℂ)` with `src 0 = 0`,
the assembled fields `u = ∑ p, U () p`, `v = ∑ p, V () p` satisfy the exact complexified
terminal readout `-(2 * (carrier x * src (Fin.last (ℓ + 1)) ((w₀ : ℝ)⁻¹ • (x - z)) q))` on `O`. -/
theorem placedReturn_pieces_homogeneous_telescoping
    {idx : Type*} [Fintype idx]
    {S : Type} {k ℓ order : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (ρ : ℝ) (O : Set X) (opO : IsOpen O) (z : X) (hz : z ∈ N.domain)
    (hdom : O ⊆ N.domain) (hmet : ∀ y ∈ O, N.metric y = N.metric z)
    (w : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (A₁ D₁ : ℕ → SchwartzMap X ℂ) (a₁ b₁ : ℕ → SchwartzMap X (StrongDual ℝ X))
    (U V : Unit → ℕ → M → Y)
    {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let ob := site.chart i
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (E k)
    let w₀ := registeredPrimaryWidth w
    let χ := historyFineMask ℓ z w ρ
    let carrier := doubleVisitPhase w₀ z ξ
    let proj := fun y => metricKernelProjection (N.metric y) (N.row y)
    let cov := fun p : Fin (ℓ + 1) =>
      ordinaryReturnCovectors z w₀ β carrier (A₁ p.val) (D₁ p.val) (a₁ p.val) (b₁ p.val)
    let u := ∑ p ∈ Finset.range (ℓ + 1), (1 : ℝ) • ∑ j, U j p
    let v := ∑ p ∈ Finset.range (ℓ + 1), (1 : ℝ) • ∑ j, V j p
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O w₀ 1 order
      cG G₀ R₀ R_B F₀ E₀ →
    (∀ p : Fin (ℓ + 1),
      ContMDiff IM IY ∞ (U () p.val) ∧ ContMDiff IM IY ∞ (V () p.val) ∧
      RegisteredSlotRepresentatives N.stress (N.metric z) site.σ G N.frame str ob O (χ p.val)
        (cov p) carrier 0 0 (U () p.val) (V () p.val)) →
    ∀ src : Fin (ℓ + 1 + 1) → SchwartzMap X ((N.row z).ker →L[ℝ] ℂ),
    src 0 = 0 →
    (∀ p : Fin (ℓ + 1), ∀ y : X, ∀ q : (N.row z).ker,
      let xy := z + (w₀ : ℝ) • y
      (homogeneousStress N.stress G (fun t => χ p.val t • (cov p t).1) xy (proj xy q.val) : ℂ) +
        Complex.I * (homogeneousStress N.stress G (fun t => χ p.val t • (cov p t).2) xy (proj xy q.val) : ℂ) =
        carrier xy * (src p.castSucc y q - src p.succ y q)) →
    ∀ x ∈ O, ∀ a d' : X, ∀ q : (N.row z).ker,
      proj x q.val = proj x (N.stress.symm (symmetricSquareProduct X a d')) →
      (quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference u) x : ℂ) +
        Complex.I * (quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference v) x : ℂ) =
        -(2 * (carrier x * src (Fin.last (ℓ + 1)) ((w₀ : ℝ)⁻¹ • (x - z)) q)) := by
  intro ob G str w₀ χ carrier proj cov u v geo hpieces src hsrc0 hlink x hx a d' q hq
  have he : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have hσ : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hinside : O ⊆ ob.target := hdom.trans N.inside
  have hphase : ContDiffOn ℝ ∞ carrier O := (history_carrier_smooth w z ξ).contDiffOn
  have huEq : u = ∑ p : Fin (ℓ + 1), U () p.val := by
    dsimp only [u]
    rw [Fin.sum_univ_eq_sum_range (fun p => U () p)]
    refine Finset.sum_congr rfl ?_
    intro p _
    simp only [Fintype.sum_unique, one_smul]
  have hvEq : v = ∑ p : Fin (ℓ + 1), V () p.val := by
    dsimp only [v]
    rw [Fin.sum_univ_eq_sum_range (fun p => V () p)]
    refine Finset.sum_congr rfl ?_
    intro p _
    simp only [Fintype.sum_unique, one_smul]
  have hur := finite_normal_mean_strain Finset.univ
    (fun p : Fin (ℓ + 1) => (⟨U () p.val, (hpieces p).1⟩ : QuarticMeanField n M))
    site.reference site.σ
  have hvr := finite_normal_mean_strain Finset.univ
    (fun p : Fin (ℓ + 1) => (⟨V () p.val, (hpieces p).2.1⟩ : QuarticMeanField n M))
    site.reference site.σ
  have hsumU : quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference u) x =
      ∑ p : Fin (ℓ + 1), quarticPacketComponent ob a d'
        (linearStrain (I := IM) site.σ site.reference (U () p.val)) x := by
    rw [huEq]
    exact hur.2 (ob.symm x) (inverseChartTangent ob x a) (inverseChartTangent ob x d')
  have hsumV : quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference v) x =
      ∑ p : Fin (ℓ + 1), quarticPacketComponent ob a d'
        (linearStrain (I := IM) site.σ site.reference (V () p.val)) x := by
    rw [hvEq]
    exact hvr.2 (ob.symm x) (inverseChartTangent ob x a) (inverseChartTangent ob x d')
  rw [hsumU, hsumV, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  let y := (w₀ : ℝ)⁻¹ • (x - z)
  have hback : z + (w₀ : ℝ) • y = x := by
    dsimp only [y]
    rw [smul_inv_smul₀ w₀.property.ne', add_comm, sub_add_cancel]
  have hrow : N.row x = physicalMaterialShapeRow N.stress site.σ G N.frame str x :=
    normalChart_physical_shape N x (hdom hx) (geo.smooth.contDiffAt (opO.mem_nhds hx))
  refine homogeneous_telescoping_sum (carrier x) (fun s => src s y q)
    (fun p => (quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference (U () p.val)) x : ℂ) +
      Complex.I * (quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference (V () p.val)) x : ℂ))
    (by rw [hsrc0]; rfl) ?_
  intro p
  have hχp : ContDiffOn ℝ ∞ (χ p.val) O :=
    (history_visit_smooth z w ρ (min p.val ℓ)).contDiffOn
  have hcovp := ordinaryReturnCovectors_smooth_pair z w₀ β carrier (A₁ p.val) (D₁ p.val)
    (a₁ p.val) (b₁ p.val) hphase
  have hst := registeredSlotRepresentatives_zero_strain site.reference site.smooth ob he
    N.stress (N.metric z) (N.positive z hz) hσ N.frame str opO hinside geo (χ p.val) hχp
    (cov p) hcovp.1 hcovp.2 carrier (U () p.val) (V () p.val) (hpieces p).1 (hpieces p).2.1
    (hpieces p).2.2 x hx a d'
  have hlinkp := hlink p y q
  dsimp only at hlinkp
  rw [hback, hq] at hlinkp
  have hprojEq : metricKernelProjection (N.metric z)
      (physicalMaterialShapeRow N.stress site.σ G N.frame str x)
      (N.stress.symm (symmetricSquareProduct X a d')) =
      proj x (N.stress.symm (symmetricSquareProduct X a d')) := by
    dsimp only [proj]
    rw [hmet x hx, hrow]
  dsimp only at hst
  rw [hprojEq, hlinkp] at hst
  exact hst

end HomogeneousSlotReadout

/-! ### Section 2: Moving kernel projection discharge from `PurchasedNormalRowBounds` -/

section MovingProjectionDischarge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Pre-state projection jet constant on any finite-dimensional inner product space `S`
with its canonical Riesz metric `(InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv`.
For `S = StressCoordinateModel n`, `k = criticalDim n - n`, this equals
`registeredActualProjectionPrice n m B I` definitionally. -/
def rieszProjectionPrice (n k m : ℕ) (S : Type)
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (B I : ℝ) : ℝ :=
  (Endpoint.exists_physical_projection_positive_jet_price (n := n) (q := k)
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (fun _ hv => real_inner_self_pos.mpr hv) B I m).choose

theorem rieszProjectionPrice_nonneg (n k m : ℕ) (S : Type)
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (B I : ℝ) : 0 ≤ rieszProjectionPrice n k m S B I :=
  (Endpoint.exists_physical_projection_positive_jet_price (n := n) (q := k)
    (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (fun _ hv => real_inner_self_pos.mpr hv) B I m).choose_spec.1

/-- On any slot whose support lies within `(d : ℝ) * (2 / h^par.β)` of `z`, the chart image
of `body` fits inside the open slot ball `ball z (3 * (d : ℝ) / h^par.β)`. -/
theorem slot_body_subset_slot_ball
    (ob : OpenPartialHomeomorph M X) (body : Set M) (z : X)
    {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ)
    (hnear : ∀ x ∈ body, ‖ob x - z‖ ≤ d * (2 / ρ)) :
    ob '' body ⊆ ball z (3 * d / ρ) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_ball, dist_eq_norm]
  have hlt : d * (2 / ρ) < 3 * d / ρ := by
    have hpos : 0 < d / ρ := div_pos hd hρ
    calc
      d * (2 / ρ) = 2 * (d / ρ) := by ring
      _ < 3 * (d / ρ) := by linarith only [hpos]
      _ = 3 * d / ρ := by ring
  exact (hnear x hx).trans_lt hlt

private theorem slot_width_sq_le_room_u {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (hentered : h ≤ fixedSourceThreshold (1 * 1 * (128 / 33)) (blockExponent stage / 640 - par.β) (1 / 2))
    (d u : Pos) (hband : (d : ℝ) ≤ Real.sqrt (h ^ blockExponent stage))
    (hu : (u : ℝ) = 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128) :
    (d : ℝ) ≤ 1 ∧ (d : ℝ) ^ 2 ≤ (u : ℝ) := by
  have hpaid := registered_terminal_radius par (H := 1) (C := 1) le_rfl zero_le_one
  have hd1 : (d : ℝ) ≤ 1 := hband.trans (Real.sqrt_le_one.mpr
    (Real.rpow_le_one hp.le small (blockExponent_pos stage).le))
  have hcap := hpaid.2 h hp hentered d u hband hu
  rw [one_mul, one_mul] at hcap
  have hprice : 1 ≤ h ^ (-par.β) := by
    rw [Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).mpr
      (Real.rpow_le_one hp.le small par.beta_pos.le)
  refine ⟨hd1, ?_⟩
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left (hd1.trans hprice) d.property.le).trans
    ((div_le_one u.property).mp (hcap.trans (by norm_num)))

/-- Unconditional pre-state discharge of ALL moving kernel projection bounds on each slot's
open ball `O_slot := ball z (3 * (d : ℝ) / h ^ par.β) ⊆ ball center (8 * u)` directly from
`PurchasedNormalRowBounds` and `Endpoint.exists_physical_projection_positive_jet_price`. -/
theorem purchasedNormalRow_slot_projection_bounds
    {S : Type} {k stage m : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (par : PhysicalFeedbackParameters n stage) (rowB rowI : ℝ) :
    let C := rieszProjectionPrice n k (m + 1) S rowB rowI
    let met := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    ∃ cut : Pos, 0 ≤ C ∧
      ∀ {L : Type*} [Fintype L] (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (o : L)
        (N : NormalMeanChart S k site.reference (site.chart o) site.σ)
        {ord : ℕ} {Z : Set X} (center z : X) (d : Pos),
      let h := site.amplitude
      let τ := 33 * h ^ (blockExponent stage / 2 - blockExponent stage / 640)
      let u : Pos := ⟨τ / 128,
        div_pos (mul_pos pos33_tr (Real.rpow_pos_of_pos site.positive _)) pos128_tr⟩
      let O := ball center (8 * (u : ℝ))
      let O_slot := ball z (3 * (d : ℝ) / h ^ par.β)
      let proj := fun y => metricKernelProjection (N.metric y) (N.row y)
      m + 1 ≤ ord → h ≤ (cut : ℝ) → (d : ℝ) ≤ Real.sqrt (h ^ blockExponent stage) →
      z ∈ closedBall center (4 * (u : ℝ)) →
      O ⊆ Z → Z ⊆ N.domain →
      (∀ y ∈ Z, N.metric y = met) →
      PurchasedNormalRowBounds N met ord Z τ rowB rowI →
      O_slot ⊆ O ∧
      (d : ℝ) ≤ 1 ∧ (d : ℝ) ^ 2 ≤ (u : ℝ) ∧
      (∀ v : S, proj z v ∈ (N.row z).ker) ∧
      (∀ y ∈ O_slot, ∀ v : S, proj y (proj y v) = proj y v) ∧
      ForcingJet m ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩ O_slot O_slot proj C ∧
      ‖proj z‖ ≤ C ∧
      (∀ y ∈ O_slot, ‖proj y - proj z‖ ≤ 1 / 2) := by
  intro C met
  have hC0 : 0 ≤ C := rieszProjectionPrice_nonneg n k (m + 1) S rowB rowI
  have hrad3 := registered_terminal_radius par (H := 3) (C := C) (by norm_num) hC0
  have hrad1 := registered_terminal_radius par (H := 1) (C := 1) le_rfl zero_le_one
  obtain ⟨entry, hready⟩ := history_cluster_collar par (δ := 1) one_pos 1 le_rfl
  let cut1 := fixedSourceThreshold (C * 3 * (128 / 33)) (blockExponent stage / 640 - par.β) (1 / 2)
  let cut2 := fixedSourceThreshold (1 * 1 * (128 / 33)) (blockExponent stage / 640 - par.β) (1 / 2)
  let cut : Pos := ⟨min (min cut1 cut2) (entry : ℝ),
    lt_min (lt_min hrad3.1 hrad1.1) entry.property⟩
  refine ⟨cut, hC0, ?_⟩
  intro L _ site o N ord Z center z d h τ u O O_slot proj hord hle hband hz hOZ hZdom hmet hpaid
  have hle1 : h ≤ cut1 := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle2 : h ≤ cut2 := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle3 : h ≤ (entry : ℝ) := hle.trans (min_le_right _ _)
  have hsq := slot_width_sq_le_room_u par site.positive site.small hle2 d u hband rfl
  obtain ⟨_, hhalo, _, hreach⟩ := hready h site.positive hle3
  have hflight : (d : ℝ) * (2 / h ^ par.β) ≤ (u : ℝ) :=
    (hreach d hband).trans ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ (1 + 1) * 2)
      (Real.rpow_nonneg site.positive.le _)).trans hhalo)
  have hslotSub : O_slot ⊆ O := by
    intro y hy
    have h1 : dist y z < 3 * (d : ℝ) / h ^ par.β := mem_ball.mp hy
    have h1' : 3 * (d : ℝ) / h ^ par.β ≤ (3 / 2 : ℝ) * (u : ℝ) := by
      calc
        3 * (d : ℝ) / h ^ par.β = (3 / 2 : ℝ) * ((d : ℝ) * (2 / h ^ par.β)) := by ring
        _ ≤ (3 / 2 : ℝ) * (u : ℝ) := mul_le_mul_of_nonneg_left hflight (by norm_num)
    have h2 : dist z center ≤ 4 * (u : ℝ) := mem_closedBall.mp hz
    have hup : 0 < (u : ℝ) := u.property
    exact mem_ball.mpr ((dist_triangle y z center).trans_lt (by linarith only [h1, h1', h2, hup]))
  have hzO : z ∈ O := by
    have h2 : dist z center ≤ 4 * (u : ℝ) := mem_closedBall.mp hz
    have hup : 0 < (u : ℝ) := u.property
    exact mem_ball.mpr (by linarith only [h2, hup])
  have huLe2τ : (u : ℝ) ≤ 2 * τ := by
    have hτp : 0 < τ := mul_pos pos33_tr (Real.rpow_pos_of_pos site.positive _)
    change τ / 128 ≤ 2 * τ
    linarith only [hτp]
  have hrows := (hpaid.2 u huLe2τ O hOZ).1
  have hrowSmooth : ContDiffOn ℝ ∞ N.row O := N.rowSmooth.mono (fun y hy => hZdom (hOZ hy))
  have hjetMet : ForcingJet (m + 1) u O O (fun y => metricKernelProjection met (N.row y)) C :=
    (Endpoint.exists_physical_projection_positive_jet_price (n := n) (q := k)
      met (fun _ hv => real_inner_self_pos.mpr hv) rowB rowI (m + 1)).choose_spec.2
      u O O N.row isOpen_ball Subset.rfl
      (fun y hy => (hpaid.1 y (hOZ hy)).1) hrowSmooth
      (fun q' _ hq' => hrows.2 q' (hq'.trans hord))
      (fun y hy => (hpaid.1 y (hOZ hy)).2.2.1)
  have hjet : ForcingJet (m + 1) u O O proj C := by
    refine ForcingJet.congr isOpen_ball Subset.rfl hjetMet ?_
    intro y hy
    dsimp only [proj]
    rw [hmet y (hOZ hy)]
  have hmoving : ForcingJet m ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩ O_slot O_slot proj C := by
    have hchg := hjet.change_width (v := ⟨(d : ℝ) ^ 2, pow_pos d.property 2⟩)
      (Nat.le_succ m) hslotSub hslotSub
    have hrat : (d : ℝ) ^ 2 / (u : ℝ) ≤ 1 := (div_le_one u.property).mpr hsq.2
    simpa only [max_eq_left hrat, one_pow, one_mul] using hchg
  have hfixed : ‖proj z‖ ≤ C := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      hjet.budget.2.2 0 (Nat.zero_le _) z hzO
  have hmem (y : X) (hy : y ∈ O) (v : S) : proj y v ∈ (N.row y).ker :=
    metricKernelProjection_mem (N.metric y) (N.positive y (hZdom (hOZ hy))) (N.row y)
      (N.onto y (hZdom (hOZ hy))) v
  have hidem (y : X) (hy : y ∈ O_slot) (v : S) : proj y (proj y v) = proj y v :=
    metricKernelProjection_of_mem (N.metric y) (N.row y) (proj y v) (hmem y (hslotSub hy) v)
  have hsmall (y : X) (hy : y ∈ O_slot) : ‖proj y - proj z‖ ≤ 1 / 2 := by
    have hdrift : ‖proj y - proj z‖ ≤ C * (‖y - z‖ / (u : ℝ)) := by
      apply spatial_reader_drift (convex_ball z (3 * (d : ℝ) / h ^ par.β)) _ _
        (mem_ball_self (div_pos (mul_pos (by norm_num) d.property)
          (Real.rpow_pos_of_pos site.positive _))) hy
      · intro w hw
        exact (hjet.smooth.contDiffAt (isOpen_ball.mem_nhds (hslotSub hw))).differentiableAt (by simp)
      · intro w hw
        simpa only [pow_one, norm_iteratedFDeriv_one] using
          hjet.budget.2.2 1 (Nat.succ_pos m) w (hslotSub hw)
    have hdist : ‖y - z‖ ≤ 3 * (d : ℝ) * h ^ (-par.β) := by
      have hlt : dist y z < 3 * (d : ℝ) / h ^ par.β := mem_ball.mp hy
      rw [dist_eq_norm, div_eq_mul_inv, ← Real.rpow_neg site.positive.le] at hlt
      exact hlt.le
    calc
      ‖proj y - proj z‖ ≤ C * (‖y - z‖ / (u : ℝ)) := hdrift
      _ ≤ C * (3 * (d : ℝ) * h ^ (-par.β) / (u : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdist u.property.le) hC0
      _ ≤ 1 / 2 := hrad3.2 h site.positive hle1 d u hband rfl
  exact ⟨hslotSub, hsq.1, hsq.2, hmem z hzO, hidem, hmoving, hfixed, hsmall⟩

end MovingProjectionDischarge

/-! ### Section 3: Terminal remainder `ForcingJet` and gate preservation from table, prefix charge, and contraction -/

section TerminalRemainderDischarge

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Rescale a gate-supported terminal remainder from `w₀ := registeredPrimaryWidth d` to `d`
with zero constant loss (using `d ≤ w₀`). -/
theorem terminal_remainder_rescale_from_primaryWidth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : X) (d : Pos) (m : ℕ) (gate : X → ℝ) (dst₀ : X → V) {E₀ : ℝ}
    (hkept : ∀ y, gate (c + (registeredPrimaryWidth d : ℝ) • y) • dst₀ y = dst₀ y)
    (hjet : ForcingJet m (registeredPrimaryWidth d) univ univ
      (fun x => dst₀ ((registeredPrimaryWidth d : ℝ)⁻¹ • (x - c))) E₀) :
    let w₀ := registeredPrimaryWidth d
    let dst := fun y : X => dst₀ (((d : ℝ) / (w₀ : ℝ)) • y)
    (∀ y, gate (c + (d : ℝ) • y) • dst y = dst y) ∧
    (∀ x, dst ((d : ℝ)⁻¹ • (x - c)) = dst₀ ((w₀ : ℝ)⁻¹ • (x - c))) ∧
    ForcingJet m d univ univ (fun x => dst ((d : ℝ)⁻¹ • (x - c))) E₀ := by
  intro w₀ dst
  have hdLe : (d : ℝ) ≤ (w₀ : ℝ) := by
    have hsq : (w₀ : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 := registeredPrimaryWidth_sq d
    nlinarith only [hsq, d.property, w₀.property]
  have hkept' : ∀ y, gate (c + (d : ℝ) • y) • dst y = dst y := by
    intro y
    have h1 := hkept (((d : ℝ) / (w₀ : ℝ)) • y)
    rw [smul_smul, mul_div_cancel₀ _ w₀.property.ne'] at h1
    exact h1
  have hpoint : ∀ x, dst ((d : ℝ)⁻¹ • (x - c)) = dst₀ ((w₀ : ℝ)⁻¹ • (x - c)) := by
    intro x
    dsimp only [dst]
    rw [smul_smul]
    congr 1
    have hrat : ((d : ℝ) / (w₀ : ℝ)) * (d : ℝ)⁻¹ = (w₀ : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ d.property.ne', one_mul]
    rw [hrat]
  have hjet' : ForcingJet m d univ univ (fun x => dst ((d : ℝ)⁻¹ • (x - c))) E₀ := by
    rw [show (fun x => dst ((d : ℝ)⁻¹ • (x - c))) = fun x => dst₀ ((w₀ : ℝ)⁻¹ • (x - c))
      from funext hpoint]
    have hchg := hjet.change_width (v := d) le_rfl Subset.rfl Subset.rfl
    have hrat : (d : ℝ) / (w₀ : ℝ) ≤ 1 := (div_le_one w₀.property).mpr hdLe
    dsimp only [w₀] at hrat ⊢
    simpa only [max_eq_left hrat, one_pow, one_mul] using hchg
  exact ⟨hkept', hpoint, hjet'⟩

/-- Pure homogeneous contraction chain of length `L`: starting from `balance 1` bounded by
`initCap * h ^ (-par.η)` and contracting each visit `p : Fin L` by `cost p * h ^ (-par.η) * h ^ gain`,
produces `ForcingJet m d univ univ` on `balance (Fin.last (L + 1))` with exponent
`registeredTerminalLateExponent par L`. -/
theorem homogeneous_contraction_terminal_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {stage L N G m : ℕ} (par : PhysicalFeedbackParameters n stage)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (hgrade : m ≤ G)
    (initCap : ℝ) (hinit0 : 0 ≤ initCap)
    (stepCost : Fin L → ℝ) (hcost0 : ∀ p, 0 ≤ stepCost p)
    {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1)
    (tests : Fin 2 → V)
    (balance : Fin (L + 1 + 1) → SchwartzMap X (V →L[ℝ] ℂ)) :
    let gain := 7 * (blockExponent stage / 5120)
    let rect := registeredPrimaryRectangles grid N G (L + 1)
    let totalCoeff := 2 * (initCap * ∏ p : Fin L, stepCost p)
    RegisteredFineReading (rect ⟨1, Nat.succ_lt_succ (Nat.succ_pos L)⟩) tests
      (balance ⟨1, Nat.succ_lt_succ (Nat.succ_pos L)⟩) (initCap * h ^ (-par.η)) →
    (∀ p : Fin L, ∀ val : ℝ,
      RegisteredFineReading (rect p.succ.castSucc) tests (balance p.succ.castSucc) val →
      RegisteredFineReading (rect p.succ.succ) tests (balance p.succ.succ)
        (stepCost p * h ^ (-par.η) * h ^ gain * val)) →
    ∀ (c : X) (d : Pos),
      0 ≤ totalCoeff ∧
      ForcingJet m d univ univ
        (fun x => balance (Fin.last (L + 1)) ((d : ℝ)⁻¹ • (x - c)))
        (totalCoeff * h ^ (registeredTerminalLateExponent par L)) := by
  intro gain rect totalCoeff hbase hstep c d
  have hprod0 : 0 ≤ ∏ p : Fin L, stepCost p := Finset.prod_nonneg (fun p _ => hcost0 p)
  have htot0 : 0 ≤ totalCoeff := mul_nonneg (by norm_num) (mul_nonneg hinit0 hprod0)
  have hchain : ∀ k : ℕ, (hk : k ≤ L) →
      let idxK : Fin (L + 1 + 1) := ⟨k + 1, by omega⟩
      let coeffK := initCap * ∏ p : Fin L with p.val < k, stepCost p
      RegisteredFineReading (rect idxK) tests (balance idxK)
        (coeffK * h ^ ((k : ℝ) * gain - ((k + 1 : ℕ) : ℝ) * par.η)) := by
    intro k
    induction k with
    | zero =>
      intro hk idxK coeffK
      have hempty : (Finset.univ.filter fun p : Fin L => p.val < 0) = ∅ := by
        ext p
        simp
      have hcoeff : coeffK = initCap := by
        dsimp only [coeffK]
        rw [hempty, Finset.prod_empty, mul_one]
      have hexp : ((0 : ℕ) : ℝ) * gain - ((0 + 1 : ℕ) : ℝ) * par.η = -par.η := by
        push_cast; ring
      rw [hcoeff, hexp]
      exact hbase
    | succ k ih =>
      intro hk idxK coeffK
      let p : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      have hprev := ih (Nat.le_of_succ_le hk)
      have hnext := hstep p _ hprev
      have hfilt : (Finset.univ.filter fun q : Fin L => q.val < k + 1) =
          insert p (Finset.univ.filter fun q : Fin L => q.val < k) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, p]
        omega
      have hpNotMem : p ∉ Finset.univ.filter (fun q : Fin L => q.val < k) := by
        simp [p]
      have hcoeffEq : coeffK = stepCost p * (initCap * ∏ q : Fin L with q.val < k, stepCost q) := by
        dsimp only [coeffK]
        rw [hfilt, Finset.prod_insert hpNotMem]
        ring
      have hvalEq : stepCost p * h ^ (-par.η) * h ^ gain *
          ((initCap * ∏ q : Fin L with q.val < k, stepCost q) *
            h ^ ((k : ℝ) * gain - ((k + 1 : ℕ) : ℝ) * par.η)) =
          coeffK * h ^ (((k + 1 : ℕ) : ℝ) * gain - ((k + 1 + 1 : ℕ) : ℝ) * par.η) := by
        rw [hcoeffEq]
        have hrpow : h ^ (-par.η) * h ^ gain * h ^ ((k : ℝ) * gain - ((k + 1 : ℕ) : ℝ) * par.η) =
            h ^ (((k + 1 : ℕ) : ℝ) * gain - ((k + 1 + 1 : ℕ) : ℝ) * par.η) := by
          rw [← Real.rpow_add hh, ← Real.rpow_add hh]
          congr 1
          push_cast
          ring
        calc
          stepCost p * h ^ (-par.η) * h ^ gain *
              ((initCap * ∏ q : Fin L with q.val < k, stepCost q) *
                h ^ ((k : ℝ) * gain - ((k + 1 : ℕ) : ℝ) * par.η))
              = (stepCost p * (initCap * ∏ q : Fin L with q.val < k, stepCost q)) *
                (h ^ (-par.η) * h ^ gain * h ^ ((k : ℝ) * gain - ((k + 1 : ℕ) : ℝ) * par.η)) := by
                  ring
          _ = _ := by rw [hrpow]
      rw [hvalEq] at hnext
      exact hnext
  have hlastRaw := hchain L le_rfl
  have hfiltAll : (Finset.univ.filter fun p : Fin L => p.val < L) = Finset.univ := by
    ext p
    simp
  have hidxLast : (⟨L + 1, by omega⟩ : Fin (L + 1 + 1)) = Fin.last (L + 1) := rfl
  have hexpGe : registeredTerminalLateExponent par L ≤
      (L : ℝ) * gain - ((L + 1 : ℕ) : ℝ) * par.η := by
    unfold registeredTerminalLateExponent
    have hgain0 : 0 ≤ gain := by
      have he := blockExponent_pos stage
      dsimp only [gain]; positivity
    have hsub : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
    have hmul := mul_le_mul_of_nonneg_right hsub hgain0
    dsimp only [gain] at hmul ⊢
    linarith only [hmul]
  have hrpowLe : h ^ ((L : ℝ) * gain - ((L + 1 : ℕ) : ℝ) * par.η) ≤
      h ^ (registeredTerminalLateExponent par L) :=
    Real.rpow_le_rpow_of_exponent_ge hh hsmall hexpGe
  have hlast : RegisteredFineReading (rect (Fin.last (L + 1))) tests (balance (Fin.last (L + 1)))
      ((initCap * ∏ p : Fin L, stepCost p) * h ^ (registeredTerminalLateExponent par L)) := by
    rw [hfiltAll, hidxLast] at hlastRaw
    exact hlastRaw.increase (mul_le_mul_of_nonneg_left hrpowLe (mul_nonneg hinit0 hprod0))
  have hjet := RegisteredFineReading.terminal_balance (grid := grid) (N := N) (L := L)
    hgrade hlast c d
  refine ⟨htot0, hjet.increase (le_of_eq ?_)⟩
  dsimp only [totalCoeff]
  ring

/-- Discharges the `ForcingJet` of the two unentered delayed source increments
`inc (L - 1) + inc L` directly from `ActualTerminalClock.registered_terminal_prefix_charge`
and `ActualTerminalBalance.RegisteredFineReading.terminal_balance`. -/
theorem terminal_unentered_tail_forcingJet_of_prefix_charge
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {stage L N G m : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hL : 1 ≤ L) (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (hgrade : m ≤ G)
    (fee solution : Fin (L + 1) → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (hinit : 0 ≤ initial)
    (mass intensity : ℝ≥0) (overlapCap : ℝ) {velocity : ℝ} (hvel : 0 ≤ velocity)
    {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1)
    {mag : ℝ} (hmag0 : 0 ≤ mag) (hmagLe : mag ≤ ((mass * intensity : ℝ≥0) : ℝ))
    {overlapVal : ℝ} (hov0 : 0 ≤ overlapVal) (hovLe : overlapVal ≤ overlapCap)
    (d₂ : Pos) (tests : Fin 2 → V)
    (inc : ℕ → SchwartzMap X (V →L[ℝ] ℂ)) :
    let gain := 7 * (blockExponent stage / 5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i, solution i * unit i.val
    let cap := (((mass * intensity : ℝ≥0) : ℝ) * overlapCap * velocity) ^ 2 * base ^ 2
    let vals := registeredFineValues fee h par.η gain initial
    let bill := fun i : Fin (L + 1) => solution i * h ^ (-par.η) * ((d₂ : ℝ) ^ 3 * vals i.val)
    let charge := fun i : Fin (L + 1) => |mag| * (overlapVal * (velocity * (bill i / (d₂ : ℝ) ^ 3)))
    let rect := registeredPrimaryRectangles grid N G (L + 1) (Fin.last (L + 1))
    (∀ i : Fin (L + 1), L - 1 ≤ i.val →
      RegisteredFineReading rect tests (inc i.val) ((∑ j, charge j) * charge i)) →
    ∀ (c : X) (d : Pos),
      0 ≤ 4 * cap ∧
      ForcingJet m d univ univ
        (fun x => ((inc (L - 1) + inc L : SchwartzMap X (V →L[ℝ] ℂ)) ((d : ℝ)⁻¹ • (x - c))))
        ((4 * cap) * h ^ (registeredTerminalLateExponent par L)) := by
  intro gain unit base cap vals bill charge rect hinc c d
  have hpc := registered_terminal_prefix_charge par L hL fee solution nf ns initial hinit
    mass intensity overlapCap hvel
  have hcap0 : 0 ≤ cap := hpc.1
  have hrun := (hpc.2 h hh hsmall mag hmag0 hmagLe overlapVal hov0 hovLe d₂).2
  let i1 : Fin (L + 1) := ⟨L - 1, by omega⟩
  let i2 : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have hr1 : RegisteredFineReading rect tests (inc (L - 1))
      (cap * h ^ (registeredTerminalLateExponent par L)) :=
    (hinc i1 le_rfl).increase (hrun i1 le_rfl)
  have hr2 : RegisteredFineReading rect tests (inc L)
      (cap * h ^ (registeredTerminalLateExponent par L)) :=
    (hinc i2 (Nat.sub_le L 1)).increase (hrun i2 (Nat.sub_le L 1))
  have hsum : RegisteredFineReading rect tests (inc (L - 1) + inc L)
      (cap * h ^ (registeredTerminalLateExponent par L) +
        cap * h ^ (registeredTerminalLateExponent par L)) :=
    hr1.terminal_add hr2
  have hjet := RegisteredFineReading.terminal_balance (grid := grid) (N := N) (L := L)
    hgrade hsum c d
  refine ⟨mul_nonneg (by norm_num) hcap0, hjet.increase ?_⟩
  linarith

/-- Combines `ActualTerminalTable.registered_terminal_paid_table`,
`terminal_unentered_tail_forcingJet_of_prefix_charge`, and
`ActualTerminalInjection.registered_terminal_injection` to discharge BOTH the `ForcingJet`
and the gate-preservation of `registeredDelayedRemainder seed balance pref (Fin.last (L + 1))`. -/
theorem terminal_delayed_remainder_jet_of_paid_table_and_prefix_charge
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {stage L N G m : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hL : 1 ≤ L) (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (hgrade : m ≤ G)
    (cost feed : Fin (L + 1) → ℝ) (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i)
    (fee solution : Fin (L + 1) → ℝ) (nfe : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (hinit : 0 ≤ initial)
    (mass intensity : ℝ≥0) (overlapCap : ℝ) {velocity : ℝ} (hvel : 0 ≤ velocity)
    {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1)
    {mag : ℝ} (hmag0 : 0 ≤ mag) (hmagLe : mag ≤ ((mass * intensity : ℝ≥0) : ℝ))
    {overlapVal : ℝ} (hov0 : 0 ≤ overlapVal) (hovLe : overlapVal ≤ overlapCap)
    (d₂ : Pos) (tests : Fin 2 → V)
    (c : X) (d : Pos) (source : X → ℝ) (gate : ℕ → X → ℝ)
    (hflat : ∀ i, ∀ z ∈ tsupport source, gate i z = 1)
    (hnext : ∀ i < L + 1, ∀ z ∈ tsupport (gate i), gate (i + 1) z = 1)
    (inc : ℕ → SchwartzMap X (V →L[ℝ] ℂ))
    (balance : Fin (L + 1 + 1) → SchwartzMap X (V →L[ℝ] ℂ)) :
    let gain := 7 * (blockExponent stage / 5120)
    let rate := registeredTerminalDriveExponent par
    let B₁ := 2 * registeredTerminalDrive cost feed (L + 1)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i, solution i * unit i.val
    let cap := (((mass * intensity : ℝ≥0) : ℝ) * overlapCap * velocity) ^ 2 * base ^ 2
    let B₂ := 4 * cap
    let γ := registeredTerminalLateExponent par L
    let rect := registeredPrimaryRectangles grid N G (L + 1)
    let seed := ∑ k ∈ Finset.range (L + 1), inc k
    let pref := fun i : Fin (L + 1 + 1) => registeredDelayedPrefix inc i.val
    let delta := fun i : Fin (L + 1) => pref i.succ - pref i.castSucc
    let src := fun i : Fin (L + 1) => balance i.castSucc + delta i
    let vals := registeredFineValues fee h par.η gain initial
    let bill := fun i : Fin (L + 1) => solution i * h ^ (-par.η) * ((d₂ : ℝ) ^ 3 * vals i.val)
    let charge := fun i : Fin (L + 1) => |mag| * (overlapVal * (velocity * (bill i / (d₂ : ℝ) ^ 3)))
    let last := registeredDelayedRemainder seed balance pref (Fin.last (L + 1))
    balance 0 = 0 →
    (∀ y, source (c + (d : ℝ) • y) = 0 → seed y = 0 ∧ ∀ i, pref i y = 0) →
    (∀ i : Fin (L + 1), tsupport (balance i.succ : X → V →L[ℝ] ℂ) ⊆
      (fun y : X => c + (d : ℝ) • y) ⁻¹' tsupport (gate i.val)) →
    (∀ i : Fin (L + 1), RegisteredFineReading (rect i.castSucc) tests (delta i) (feed i * h ^ (rate i.val))) →
    (∀ i : Fin (L + 1), ∀ val : ℝ, RegisteredFineReading (rect i.castSucc) tests (src i) val →
      RegisteredFineReading (rect i.succ) tests (balance i.succ)
        (cost i * h ^ (-par.η) * h ^ gain * val)) →
    (∀ i : Fin (L + 1), L - 1 ≤ i.val →
      RegisteredFineReading (rect (Fin.last (L + 1))) tests (inc i.val) ((∑ j, charge j) * charge i)) →
    (∀ y, gate (L + 1) (c + (d : ℝ) • y) • last y = last y) ∧
    ForcingJet m d univ univ (fun x => last ((d : ℝ)⁻¹ • (x - c))) (B₁ * h ^ γ + B₂ * h ^ γ) := by
  intro gain rate B₁ unit base cap B₂ γ rect seed pref delta src vals bill charge last
    hbal0 hfoot hout hdelta hvis htail
  have hpref0 : pref 0 = 0 := registered_delayed_prefix_zero inc
  have hstart : balance 0 = pref 0 := hbal0.trans hpref0.symm
  have hinj := registered_terminal_injection (N := L + 1) (fun y => c + (d : ℝ) • y)
    source gate hflat hnext seed balance pref hstart hfoot hout
  have htab := (registered_terminal_paid_table par cost feed nc nf grid N G m hgrade).2
    h hh hsmall tests balance delta hbal0 hdelta hvis
  have hbalJet : ForcingJet m d univ univ
      (fun x => balance (Fin.last (L + 1)) ((d : ℝ)⁻¹ • (x - c))) (B₁ * h ^ γ) :=
    htab.2 c d
  have htailJet := (terminal_unentered_tail_forcingJet_of_prefix_charge par hL grid hgrade
    fee solution nfe ns initial hinit mass intensity overlapCap hvel hh hsmall hmag0 hmagLe
    hov0 hovLe d₂ tests inc htail c d).2
  have hsumJet := ForcingJet.add isOpen_univ Subset.rfl hbalJet htailJet
  refine ⟨hinj.2, ForcingJet.congr isOpen_univ Subset.rfl hsumJet ?_⟩
  intro x _
  have hlastEq := registered_delayed_last_remainder seed inc balance hL rfl
  change last ((d : ℝ)⁻¹ • (x - c)) =
    balance (Fin.last (L + 1)) ((d : ℝ)⁻¹ • (x - c)) +
      (inc (L - 1) + inc L) ((d : ℝ)⁻¹ • (x - c))
  dsimp only [last]
  rw [hlastEq]
  simp only [add_apply, add_assoc]

end TerminalRemainderDischarge

/-! ### Section 4: Direct bridge into `owner_homogeneous_strain_of_charged_delayed_return` -/

section DelayedPlacementBridge

open GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {s : ℝ // 0 < s}

/-- End-to-end discharge of `owner_homogeneous_strain_of_charged_delayed_return`:
constructs the smooth global delayed return fields `(U, V)` via
`MaterialHaarRoom.registered_actual_delayed_terminal_placement` (with `R = 0, I = 0`),
discharges the gate-preservation and `ForcingJet` of `registeredDelayedRemainder` via
`registered_terminal_injection` + `registered_terminal_paid_table` +
`registered_terminal_prefix_charge`, discharges the carrier `ForcingJet` via
`doubleVisitPhase_forcingJet`, and yields the exact owner-chart homogeneous `linearStrain`
bound at `δObs ≤ (d : ℝ) ^ 2` with exponent `registeredTerminalLateExponent par depth`. -/
theorem owner_homogeneous_strain_of_delayed_placement_and_table
    {L Host : Type*} [Fintype L]
    {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {bodyH : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    {stage depth N_rect G_rect : ℕ} (hdepth : 1 ≤ depth)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law bodyH N₁ yc)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n)
    {ord : ℕ} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (m : ℕ) (order : m + 1 ≤ ord) (hgrade : m ≤ G_rect) (w : Pos) (fit : (w : ℝ) ≤ 2 * t)
    (scale : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    {A x : ℝ} {c z : X} (moment : RegisteredActualSlotMomentBound site par A x c z)
    (band : Real.sqrt (site.amplitude ^ x) ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    {ownerPt : X} {space : ℝ} (center : c ∈ closedBall ownerPt space)
    (buffer : closedBall ownerPt space ⊆ P.window)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ i, 0 ≤ cost i) (nf : ∀ i, 0 ≤ feed i)
    (fee solution : Fin (depth + 1) → ℝ) (nfe : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (hinit : 0 ≤ initial)
    (mass intensity : ℝ≥0) (overlapCap : ℝ) {velocity : ℝ} (hvel : 0 ≤ velocity)
    {mag : ℝ} (hmag0 : 0 ≤ mag) (hmagLe : mag ≤ ((mass * intensity : ℝ≥0) : ℝ))
    {overlapVal : ℝ} (hov0 : 0 ≤ overlapVal) (hovLe : overlapVal ≤ overlapCap)
    (d₂ : Pos) (freq : ℝ) (ξ : StrongDual ℝ X) (hξ : ‖ξ‖ ≤ freq)
    (β : Fin 2 → StrongDual ℝ X) (body : Set M) :
    let h := site.amplitude
    let d : Pos := ⟨Real.sqrt (h ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let mesh := Real.sqrt (h ^ blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window, site.closed, site.inside⟩).choose_spec.2.choose
    let factor := 4 * ((n : ℝ) + 1) * (1 + A * (A * 2 + 2))
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let H := 1 + (4 * A₀ + 2 * A * factor) * ((n : ℝ) + 1) + 2 * Real.sqrt (n : ℝ)
    let C := registeredActualProjectionPrice n (m + 1) B I
    let T := registeredTerminalTestPrice n (StressCoordinateModel n) m C
    let cut := min (fixedSourceThreshold (C * H * (128 / 33)) (blockExponent stage / 640 - par.β) (1 / 2))
      (fixedSourceThreshold (1 * 1 * (128 / 33)) (blockExponent stage / 640 - par.β) (1 / 2))
    let D₀ := 2 * (max 1 freq) ^ m
    let price := registeredTerminalStrainPrice m D₀ T
    let gain := 7 * (blockExponent stage / 5120)
    let rate := registeredTerminalDriveExponent par
    let B₁ := 2 * registeredTerminalDrive cost feed (depth + 1)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ i, solution i * unit i.val
    let cap := (((mass * intensity : ℝ≥0) : ℝ) * overlapCap * velocity) ^ 2 * base ^ 2
    let B₂ := 4 * cap
    let γ := registeredTerminalLateExponent par depth
    let Ω := P.window ∩ (site.chart o).target
    let G := site.reference ∘ ((site.chart o).symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (E (criticalDim n - n))
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let K := (N₁.row c).ker
    let rect := registeredPrimaryRectangles grid N_rect G_rect (depth + 1)
    let vals := registeredFineValues fee h par.η gain initial
    let bill := fun i : Fin (depth + 1) => solution i * h ^ (-par.η) * ((d₂ : ℝ) ^ 3 * vals i.val)
    let charge := fun i : Fin (depth + 1) => |mag| * (overlapVal * (velocity * (bill i / (d₂ : ℝ) ^ 3)))
    let actual := doubleVisitPhase (registeredPrimaryWidth d) c ξ
    site.chart o '' body ⊆ O →
    O ⊆ closedBall ownerPt space → h ≤ cut →
    ∀ {δObs : ℝ}, 0 ≤ δObs → δObs ≤ (d : ℝ) ^ 2 →
    ∀ (source : X → ℝ) (gate : ℕ → X → ℝ),
    (∀ i, ContDiff ℝ ∞ (gate i)) →
    (∀ i, HasCompactSupport (gate i)) →
    (∀ i, tsupport (gate i) ⊆ Ω) →
    (∀ i, ∀ y ∈ tsupport source, gate i y = 1) →
    (∀ i < depth + 1, ∀ y ∈ tsupport (gate i), gate (i + 1) y = 1) →
    ∀ {Z_geo : Set X} {ℓ_geo Δ_geo cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord_geo : ℕ},
    PhysicalSourceRowGeometry N₁.stress site.σ G N₁.frame str Ω Z_geo ℓ_geo Δ_geo ord_geo
      cG G₀ R₀ R_B F₀ E₀ →
    ∀ (tests : Fin 2 → K)
      (inc : ℕ → SchwartzMap X (K →L[ℝ] ℂ))
      (balance : Fin (depth + 1 + 1) → SchwartzMap X (K →L[ℝ] ℂ))
      (A_p B_p : Fin (depth + 1) → SchwartzMap X ℂ)
      (a_p b_p : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X)),
    let seed := ∑ k ∈ Finset.range (depth + 1), inc k
    let pref := fun i : Fin (depth + 1 + 1) => registeredDelayedPrefix inc i.val
    let delta := fun i : Fin (depth + 1) => pref i.succ - pref i.castSucc
    let src := fun i : Fin (depth + 1) => balance i.castSucc + delta i
    let cov := fun i => ordinaryReturnCovectors c d β actual (A_p i) (B_p i) (a_p i) (b_p i)
    let hom := fun (i : Fin (depth + 1)) y kv =>
      (homogeneousStress N₁.stress G (fun r' => gate i.val r' • (cov i r').1) y kv : ℂ) +
        Complex.I * (homogeneousStress N₁.stress G (fun r' => gate i.val r' • (cov i r').2) y kv : ℂ)
    balance 0 = 0 →
    (∀ y (q : K), seed y q = 0) →
    (∀ y, source (c + (d : ℝ) • y) = 0 → seed y = 0 ∧ ∀ i, pref i y = 0) →
    (∀ i : Fin (depth + 1), tsupport (balance i.succ : X → K →L[ℝ] ℂ) ⊆
      (fun y : X => c + (d : ℝ) • y) ⁻¹' tsupport (gate i.val)) →
    (∀ i : Fin (depth + 1), RegisteredFineReading (rect i.castSucc) tests (delta i) (feed i * h ^ (rate i.val))) →
    (∀ i : Fin (depth + 1), ∀ val : ℝ, RegisteredFineReading (rect i.castSucc) tests (src i) val →
      RegisteredFineReading (rect i.succ) tests (balance i.succ)
        (cost i * h ^ (-par.η) * h ^ gain * val)) →
    (∀ i : Fin (depth + 1), depth - 1 ≤ i.val →
      RegisteredFineReading (rect (Fin.last (depth + 1))) tests (inc i.val) ((∑ j, charge j) * charge i)) →
    (∀ i y (q : K), hom i (c + (d : ℝ) • y) (proj (c + (d : ℝ) • y) q.val) =
      actual (c + (d : ℝ) • y) * (balance i.castSucc y q +
        (pref i.succ y q - pref i.castSucc y q) - balance i.succ y q)) →
    ∃ U V : Fin (depth + 1) → M → Y,
      ContMDiff IM IY ∞ (∑ i, U i) ∧ ContMDiff IM IY ∞ (∑ i, V i) ∧
      tsupport (∑ i, U i) ⊆ (site.chart o).symm '' tsupport (gate depth) ∧
      tsupport (∑ i, V i) ⊆ (site.chart o).symm '' tsupport (gate depth) ∧
      ∀ pt ∈ site.chart o '' body, ∀ q' ≤ m, ∀ a d' : X,
        δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w' => quarticPacketComponent (site.chart o) a d'
          (linearStrain (I := IM) site.σ site.reference (∑ i, U i)) w') pt‖ ≤
          ((registeredTerminalReaderPrice N₁.stress price * (B₁ + B₂)) * h ^ γ) * ‖a‖ * ‖d'‖ := by
  intro h d mesh A₀ factor O H C T cut D₀ price gain rate B₁ unit base cap B₂ γ Ω G str proj K
    rect vals bill charge actual hbody hO hcut δObs hδ0 hδLe source gate hregG hcompG hheldG
    hflatG hnextG Z_geo ℓ_geo Δ_geo cG G₀ R₀ R_B F₀ E₀ ord_geo geo tests inc balance A_p B_p a_p b_p
    seed pref delta src cov hom hbal0 hseed0 hfoot hout hdelta hvis htail hlink
  have he : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hσ : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hphaseΩ : ContDiffOn ℝ ∞ actual Ω := (history_carrier_smooth d c ξ).contDiffOn
  have hpref0 : pref 0 = 0 := registered_delayed_prefix_zero inc
  have hstart : balance 0 = pref 0 := hbal0.trans hpref0.symm
  have hcWin : c ∈ P.window := buffer center
  have hmetΩ : ∀ y ∈ Ω, N₁.metric y = N₁.metric c := by
    intro y _
    simp [metricEq]
  obtain ⟨U, V, _, _, _, _, _, hsuppU, hsuppV, hsU, hsV, hplaced⟩ :=
    P.registered_actual_delayed_terminal_placement c hcWin d β he site.smooth hσ
      gate hregG hcompG hheldG hnextG seed balance pref hstart A_p B_p a_p b_p actual 0 0
      hmetΩ geo hphaseΩ contDiffOn_const contDiffOn_const (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun y q => by rw [hseed0 y q]; simp) hlink
  have hrem := terminal_delayed_remainder_jet_of_paid_table_and_prefix_charge
    par hdepth grid hgrade cost feed nc nf fee solution nfe ns initial hinit
    mass intensity overlapCap hvel site.positive site.small hmag0 hmagLe hov0 hovLe
    d₂ tests c d source gate hflatG hnextG inc balance hbal0 hfoot hout hdelta hvis htail
  have hD0 : 0 ≤ D₀ := by
    have : 0 ≤ max 1 freq := le_max_of_le_left zero_le_one
    dsimp only [D₀]; positivity
  have hosc := doubleVisitPhase_forcingJet d c ξ m (O := O) isOpen_ball hξ
  have hOΩ : O ⊆ Ω := fun y hy => ⟨buffer (hO hy), N₁.inside (P.inDomain (buffer (hO hy)))⟩
  have hread : ∀ y ∈ O, ∀ a d' : X,
      let s := N₁.stress.symm (symmetricSquareProduct X a d')
      ∀ q : K, proj y q.val = proj y s →
        let aPt := (d : ℝ)⁻¹ • (y - c)
        (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, U i)) y : ℂ) +
        Complex.I * (quarticPacketComponent (site.chart o) a d' (linearStrain (I := IM) site.σ site.reference (∑ i, V i)) y : ℂ) =
          -(2 * (actual y * (balance (Fin.last (depth + 1)) aPt q +
            (seed aPt q - pref (Fin.last (depth + 1)) aPt q)))) := by
    intro y hy a d' s q hq aPt
    simpa using hplaced y (hOΩ hy) a d' q hq
  refine ⟨U, V, hsU, hsV, hsuppU, hsuppV, ?_⟩
  exact owner_homogeneous_strain_of_charged_delayed_return (depth := depth)
    site par o P metricEq paid m order w fit scale moment band center buffer D₀ hD0 B₁ B₂ body
    hbody hO hcut hδ0 hδLe seed inc balance actual actual (gate (depth + 1))
    hrem (eqOn_refl actual _) hosc U V hread

end DelayedPlacementBridge

/-! ### Section 5: Discharging `PlacedReturn` + `PurchasedNormalRowBounds` + `PhysicalIterationStandard` directly into `SameSitePrimaryPackage` -/

section PlacedReturnPrimaryPackage

variable {n q : ℕ} {M idx F J : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-- Single-slot atomic discharge: from a reached standard physical state (`PhysicalCorrectionOrderAt`
+ `PhysicalIterationStandard`), a `NormalMeanChart` with Riesz metric and `PurchasedNormalRowBounds`,
a `PlacedReturn` with `RegisteredProfileCosts` (produced by
`PhysicalPlacedHermite.registered_room_placements`), and a pure homogeneous contraction balance
chain of length `termDepth`, simultaneously discharges:
1. `0 ≤ base`, `‖ξ‖ ≤ freq`, `O ⊆ ob.target`, and
   `SlowPair J₀ (registeredPrimaryWidth d) z ξ O (f ∘ ob.symm) (g ∘ ob.symm) (base * h^(-par.η))`
   (via `HistoryOwnerEnvelope.history_owner_envelope`), AND
2. the exact owner-chart homogeneous `linearStrain` derivative bound at `δObs ≤ d^2` with
   exponent `γ = registeredTerminalLateExponent par termDepth` and pre-state coefficient! -/
theorem owner_slot_slowPair_and_strain_of_placedReturn
    {r k_norm termDepth N_rect G_rect : ℕ}
    (par : PhysicalFeedbackParameters n r) (hangle : par.η < blockExponent r / 400000)
    (m J₀ order need : ℕ) (hord : J₀ + 1 + 1 ≤ order) (hmJ : m + 1 ≤ order) (hgrade : m ≤ G_rect)
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (L_geo α row inverse freq right : ℝ) (hfloor : 0 < α)
    (fee solution : Fin (termDepth + 1) → ℝ) (initial : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (hstart : 0 ≤ initial)
    (grade : ℕ → ℕ) (hhi : ∀ a, J₀ + 1 ≤ grade a) (hlow : ∀ a, grade a ≤ need)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ))
    (initCap : ℝ) (hinitCap : 0 ≤ initCap)
    (stepCost : Fin termDepth → ℝ) (hstepCost : ∀ p, 0 ≤ stepCost p) :
    let base := historyOwnerPrice par J₀ need k_norm stress L_geo α row inverse freq right fee solution initial
    let projC := rieszProjectionPrice n k_norm (m + 1) S row inverse
    let D₀ := 2 * (max 1 freq) ^ m
    let T_test := registeredTerminalTestPrice n S m projC
    let strainP := registeredTerminalStrainPrice m D₀ T_test
    let tailC := 2 * (initCap * ∏ p : Fin termDepth, stepCost p)
    let strainCoeff := registeredTerminalReaderPrice stress strainP * tailC
    let met := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    let gain := 7 * (blockExponent r / 5120)
    let γ := registeredTerminalLateExponent par termDepth
    let rect := registeredPrimaryRectangles grid N_rect G_rect (termDepth + 1)
    0 ≤ strainCoeff ∧ ∃ limit : Pos,
      ∀ (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
        (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
        (blocks : ℕ → TransferBlock) (g_met : Reference.Draft.Metric n M)
        (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
        (μ ρ_geo : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : idx → Reg → X → ℝ) (tune : idx → Reg → ℝ),
      ∀ Q : ℕ, PhysicalCorrectionOrderAt atlas centers scale blocks g_met F₀ μ L_geo α ρ_geo r Q p →
      order ≤ Q → PhysicalIterationStandard atlas centers scale hs blocks g_met F₀ ((scale : ℝ) * μ) r p →
      (blocks r).ε = blockExponent r / 2048 → p.amplitude ≤ (limit : ℝ) →
      let site := physicalMixedSite atlas win centers scale hs (blocks r) g_met F₀ sm μ mp unit r
        par.β par.beta_pos.le par.fine_width p phase tune
      let h := site.amplitude
      let τ := 33 * h ^ (blockExponent r / 2 - blockExponent r / 640)
      ∀ (i : idx) (N : NormalMeanChart S k_norm site.reference (site.chart i) site.σ)
        (Z : Set X) (c z : X) (w : Pos) (body : Set M),
      let O := ball c (8 * (τ / 128))
      let ob := site.chart i
      let G := site.reference ∘ (ob.symm : X → M)
      let d := registeredPrimaryWidth w
      let χ := historyFineMask termDepth z w (h ^ par.β)
      let vals := registeredFineValues fee h par.η gain initial
      let proj := fun y => metricKernelProjection (N.metric y) (N.row y)
      N.stress = stress → (∀ y ∈ Z, N.metric y = met) → z ∈ closedBall c (4 * (τ / 128)) →
      O ⊆ Z → Z ⊆ N.domain → O ⊆ site.obs i → (w : ℝ) ≤ Real.sqrt (h ^ blockExponent r) →
      (∀ x ∈ body, ‖ob x - z‖ ≤ (w : ℝ) * (2 / h ^ par.β)) →
      PurchasedNormalRowBounds N met order Z τ row inverse →
      ∀ (mark : PolynomialMark (Fin 1) n (criticalDim n))
        (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
          (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop)
        (u v : M → Y),
      let ξ := mark.frequency
      let carrier := doubleVisitPhase d z ξ
      ‖broadEntries 0 mark‖ ≤ freq →
      PlacedReturn (site := site) (i := i) N termDepth (h ^ par.β) O z w mark trace u v →
      (∀ β A D₁ a b, trace β A D₁ a b → ‖β‖ ≤ right ∧
        ∀ l : Fin (termDepth + 1), ∀ j' ≤ grade l.val, RegisteredProfileCosts (grade l.val) j'
          (A l.val) (D₁ l.val) (a l.val) (b l.val)
          (solution l * h ^ (-par.η) * ((d : ℝ) ^ 3 * vals l.val))) →
      (∀ β A D₁ a b, trace β A D₁ a b →
        ∃ (tests : Fin 2 → (N.row z).ker)
          (balance : Fin (termDepth + 1 + 1) → SchwartzMap X ((N.row z).ker →L[ℝ] ℂ)),
          balance 0 = 0 ∧
          RegisteredFineReading (rect ⟨1, Nat.succ_lt_succ (Nat.succ_pos termDepth)⟩) tests
            (balance ⟨1, Nat.succ_lt_succ (Nat.succ_pos termDepth)⟩) (initCap * h ^ (-par.η)) ∧
          (∀ s : Fin termDepth, ∀ val : ℝ,
            RegisteredFineReading (rect s.succ.castSucc) tests (balance s.succ.castSucc) val →
            RegisteredFineReading (rect s.succ.succ) tests (balance s.succ.succ)
              (stepCost s * h ^ (-par.η) * h ^ gain * val)) ∧
          ∀ s : Fin (termDepth + 1), ∀ y : X, ∀ qv : (N.row z).ker,
            let cov := ordinaryReturnCovectors z d β carrier (A s.val) (D₁ s.val) (a s.val) (b s.val)
            let xy := z + (d : ℝ) • y
            (homogeneousStress N.stress G (fun t => χ s.val t • (cov t).1) xy (proj xy qv.val) : ℂ) +
              Complex.I * (homogeneousStress N.stress G (fun t => χ s.val t • (cov t).2) xy (proj xy qv.val) : ℂ) =
              carrier xy * (balance s.castSucc y qv - balance s.succ y qv)) →
      ∀ {δObs : ℝ}, 0 ≤ δObs → δObs ≤ (w : ℝ) ^ 2 →
      0 ≤ base ∧ ‖ξ‖ ≤ freq ∧ O ⊆ ob.target ∧
      SlowPair J₀ d z ξ O (u ∘ (ob.symm : X → M)) (v ∘ (ob.symm : X → M)) (base * h ^ (-par.η)) ∧
      ∀ x ∈ ob '' body, ∀ q' ≤ m, ∀ a d' : X,
        δObs ^ q' * ‖iteratedFDeriv ℝ q' (fun w' => quarticPacketComponent ob a d'
          (linearStrain (I := IM) site.σ site.reference u) w') x‖ ≤
          (strainCoeff * h ^ γ) * ‖a‖ * ‖d'‖ := by
  intro base projC D₀ T_test strainP tailC strainCoeff met gain γ rect
  have hproj0 : 0 ≤ projC := rieszProjectionPrice_nonneg n k_norm (m + 1) S row inverse
  have hD0 : 0 ≤ D₀ := by
    have : 0 ≤ max 1 freq := le_max_of_le_left zero_le_one
    dsimp only [D₀]; positivity
  have hT0 : 0 ≤ T_test := registered_terminal_test_price_nonneg m hproj0
  have hstrainP0 : 0 ≤ strainP := by
    dsimp only [strainP, registeredTerminalStrainPrice]; positivity
  have htailC0 : 0 ≤ tailC :=
    mul_nonneg (by norm_num) (mul_nonneg hinitCap (Finset.prod_nonneg (fun p _ => hstepCost p)))
  have hcoeff0 : 0 ≤ strainCoeff := mul_nonneg (registered_terminal_reader_nonneg stress hstrainP0) htailC0
  obtain ⟨limEnv, henv⟩ := history_owner_envelope (M := M) (ι₀ := idx) (k := k_norm) (ℓ := termDepth)
    par hangle J₀ order need hord stress L_geo α row inverse freq right hfloor
    fee solution initial nf ns hstart grade hhi hlow
  obtain ⟨limProj, _, hprojAll⟩ := purchasedNormalRow_slot_projection_bounds (M := M)
    (S := S) (k := k_norm) (m := m) par row inverse
  obtain ⟨limWin, hwinAll⟩ := installed_draw_width (M := M) par
  let lim : Pos := ⟨min (min (limEnv : ℝ) (limProj : ℝ)) (limWin : ℝ),
    lt_min (lt_min limEnv.property limProj.property) limWin.property⟩
  refine ⟨hcoeff0, lim, ?_⟩
  intro atlas win centers scale hs blocks g_met F₀ sm μ ρ_geo mp unit p phase tune
    Q hcorr hleQ hstd hblk hamp site h τ i N Z c z w body O ob G d χ vals proj
    htensor hmetZ hzc hOZ hZdom hOobs hw hnear hpaid mark trace u v ξ carrier hmark hplaced hprof hbal
    δObs hδ0 hδLe
  have hleEnv : p.amplitude ≤ (limEnv : ℝ) := (hamp.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hleProj : p.amplitude ≤ (limProj : ℝ) := (hamp.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hleWin : p.amplitude ≤ (limWin : ℝ) := hamp.trans (min_le_right _ _)
  have hzc_O : z ∈ O := by
    have hup : 0 < τ / 128 :=
      div_pos (mul_pos pos33_tr (Real.rpow_pos_of_pos site.positive _)) pos128_tr
    exact mem_ball.mpr ((mem_closedBall.mp hzc).trans_lt (by linarith only [hup]))
  have hmetz : N.metric z = met := hmetZ z (hOZ hzc_O)
  obtain ⟨hbase0, hξ, hOtar, hslow, _⟩ :=
    henv atlas win centers scale hs blocks g_met F₀ sm μ ρ_geo mp unit p phase tune Q
      hcorr hleQ hstd hblk hleEnv i N met Z c z w htensor hmetz hzc hOZ hZdom hOobs hw hpaid
      mark trace u v hmark hplaced hprof
  refine ⟨hbase0, hξ, hOtar, hslow, ?_⟩
  obtain ⟨hOslotSub, hw1, _, hmem, hidem, hmoving, hfixed, hsmall⟩ :=
    hprojAll site i N c z w hmJ hleProj hw hzc hOZ hZdom hmetZ hpaid
  have hbodySub : ob '' body ⊆ ball z (3 * (w : ℝ) / h ^ par.β) :=
    slot_body_subset_slot_ball ob body z w.property (Real.rpow_pos_of_pos site.positive _) hnear
  have hosc := doubleVisitPhase_forcingJet w z ξ m
    (O := ball z (3 * (w : ℝ) / h ^ par.β)) isOpen_ball hξ
  obtain ⟨hwithin, hfit⟩ := hwinAll p _ hstd.2 hblk hleWin w hw
  have hgeo := reached_owner_geometry_at (S := S) (k := k_norm) atlas win centers scale hs blocks
    g_met F₀ sm μ L_geo α ρ_geo mp unit hfloor r p par phase tune Q hcorr order hleQ i N met Z O
    isOpen_ball hOZ hZdom hOobs τ row inverse hpaid d hwithin hfit
  have hgeoRef := reference_hermite_geometry site i N met Z O isOpen_ball hOZ hZdom hpaid d hwithin hgeo
  rcases hplaced with ⟨β, A₁, D₁, a₁, b₁, htrace, _, _, _, _, U, V, huEq, hvEq, hpieces⟩
  obtain ⟨tests, balance, hbal0, hbal1, hbalStep, hlink⟩ := hbal β A₁ D₁ a₁ b₁ htrace
  have htele := placedReturn_pieces_homogeneous_telescoping site i N (h ^ par.β) O isOpen_ball z
    (hZdom (hOZ hzc_O)) (hOZ.trans hZdom) (fun y hy => (hmetZ y (hOZ hy)).trans hmetz.symm)
    w ξ β A₁ D₁ a₁ b₁ U V hgeoRef
    (fun s => ⟨(hpieces () s).1, (hpieces () s).2.1, (hpieces () s).2.2.2.2⟩)
    balance hbal0 hlink
  have hbalJet := (homogeneous_contraction_terminal_jet (n := n) par grid hgrade
    initCap hinitCap stepCost hstepCost site.positive site.small tests balance hbal1 hbalStep z d).2
  have hrescaled := terminal_remainder_rescale_from_primaryWidth z w m (fun _ => (1 : ℝ))
    (fun y => (balance (Fin.last (termDepth + 1)) y : (N.row z).ker →L[ℝ] ℂ))
    (fun _ => one_smul _ _) hbalJet
  have hE0 : 0 ≤ tailC * h ^ γ := mul_nonneg htailC0 (Real.rpow_nonneg site.positive.le γ)
  have hread : ∀ y ∈ ball z (3 * (w : ℝ) / h ^ par.β), ∀ a d' : X, ∀ qv : (N.row z).ker,
      proj y qv.val = proj y (N.stress.symm (symmetricSquareProduct X a d')) →
      (quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference u) y : ℂ) +
        Complex.I * (quarticPacketComponent ob a d' (linearStrain (I := IM) site.σ site.reference v) y : ℂ) =
        -(2 * (carrier y * ((balance (Fin.last (termDepth + 1))
          (((w : ℝ) / (d : ℝ)) • ((w : ℝ)⁻¹ • (y - z)))) qv))) := by
    intro y hy a d' qv hqv
    rw [huEq, hvEq]
    have hpt := htele y (hOslotSub hy) a d' qv hqv
    have heq := congrArg (fun L : (N.row z).ker →L[ℝ] ℂ => L qv) (hrescaled.2.1 y)
    exact hpt.trans (by rw [← heq])
  have hstrain := owner_homogeneous_strain_of_terminal_projection N.stress ob site.σ site.reference
    u v isOpen_ball body hbodySub m z w hw1 hδ0 hδLe hD0 hE0
    proj (proj z) (N.row z).ker hmem hidem hmoving hfixed hsmall
    (fun y => (balance (Fin.last (termDepth + 1)) (((w : ℝ) / (d : ℝ)) • y) : (N.row z).ker →L[ℝ] ℂ))
    carrier carrier (fun _ => (1 : ℝ))
    hrescaled.1 (eqOn_refl carrier _) hrescaled.2.2 hosc hread
  intro x hx q' hq' a d'
  have hbound := hstrain x hx q' hq' a d'
  rw [htensor] at hbound
  refine hbound.trans_eq ?_
  dsimp only [strainCoeff, strainP, T_test, D₀, projC, tailC]
  ring

/-- Same-site primary installation conclusion directly from `PlacedReturn` + `RegisteredProfileCosts`
+ `PurchasedNormalRowBounds` + `PhysicalIterationStandard`:
eliminates `SlowPair`, `O ⊆ ob.target`, `‖ξ‖ ≤ freq`, moving kernel projection `ForcingJet`/`‖A - B‖ ≤ 1/2`,
carrier `ForcingJet`, `roomCapFit`, `strainMargin`, and raw owner-chart `linearStrain` derivative bounds. -/
def SameSitePlacedReturnInstallable
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r levels : ℕ} (m k_norm termDepth order N_rect G_rect : ℕ)
    (par : PhysicalFeedbackParameters n r)
    (maxSheet maxSlot overlap : ℕ)
    (L_geo α row inverse freq right : ℝ)
    (fee solution : Fin (termDepth + 1) → ℝ) (initial : ℝ)
    (grade : ℕ → ℕ) (grid : ℕ → ℕ → Finset (ℕ × ℕ))
    (initCap atom : Fin levels → ℝ)
    (stepCost : Fin levels → Fin termDepth → ℝ)
    (count price : ForcingSeedRate) : Prop :=
  let depth := nativeGridFeedbackDepth n r
  let τ_exp := par.β + par.η
  let e := blockExponent r
  let gain := 7 * (e / 5120)
  let met := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let rect := registeredPrimaryRectangles grid N_rect G_rect (termDepth + 1)
  ∃ limit : Pos, (limit : ℝ) < 1 ∧
    ∀ (centers : idx → X) (scale : Pos) (hs : (scale : ℝ) ≤ 1)
      (blocks : ℕ → TransferBlock) (g_met : Reference.Draft.Metric n M)
      (F₀ : M → Y) (sm : ContMDiff IM IY ∞ F₀)
      (μ ρ_geo : ℝ) (mp : 0 < μ) (unit : μ ≤ 1)
      (pState : PhysicalIterationState (n := n) (M := M))
      (phase : idx → Reg → X → ℝ) (tune : idx → Reg → ℝ),
    ∀ Q : ℕ, PhysicalCorrectionOrderAt ag centers scale blocks g_met F₀ μ L_geo α ρ_geo r Q pState →
    order ≤ Q → PhysicalIterationStandard ag centers scale hs blocks g_met F₀ ((scale : ℝ) * μ) r pState →
    (blocks r).ε = e / 2048 → pState.amplitude ≤ (limit : ℝ) →
    let site := physicalMixedSite ag geometry centers scale hs (blocks r) g_met F₀ sm μ mp unit r
      par.β par.beta_pos.le par.fine_width pState phase tune
    let baseSite := site.withBlockExponent r par.β par.beta_pos.le par.fine_width
    let h := site.amplitude
    let τ_room := 33 * h ^ (e / 2 - e / 640)
    let u : Pos := ⟨τ_room / 128,
      div_pos (mul_pos pos33_tr (Real.rpow_pos_of_pos site.positive _)) pos128_tr⟩
    let s := fun t : Fin levels => (h ^ (e / 4096)) ^ t.val
    let d := fun t : Fin levels => (⟨bandWidth par levels h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let step := fun t => (⟨(d t : ℝ) * h ^ par.β,
      mul_pos (d t).property (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    let vals := registeredFineValues fee h par.η gain initial
    ∀ {cnt : ℕ} {Room : Type uRoom} [Fintype Room], (Fin cnt ≃ Room) →
      ∀ (owner : Room → idx) (center : Room → X),
    (∀ i, closedBall (center i) (4 * (u : ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) u))).card ≤ overlap) →
    ∀ (chartN : ∀ i : Room, NormalMeanChart S k_norm site.reference (site.chart (owner i)) site.σ)
      (Z : Room → Set X),
    (∀ i, (chartN i).stress = stress ∧ (∀ y ∈ Z i, (chartN i).metric y = met) ∧
      ball (center i) (8 * (u : ℝ)) ⊆ Z i ∧ Z i ⊆ (chartN i).domain ∧
      ball (center i) (8 * (u : ℝ)) ⊆ site.obs (owner i) ∧
      PurchasedNormalRowBounds (chartN i) met order (Z i) τ_room row inverse) →
    ∀ (K : Room → Set X) (compact : ∀ i, IsCompact (K i)) (sheets slots : Room → ℕ),
    (∀ i, sheets i ≤ maxSheet) → (∀ i, slots i ≤ maxSlot) →
    ∀ (family : Fin levels → PhysicalBand n M),
    let label := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let U := total family s
    (∀ t, ∃ (locate : Fin (family t).count ↪ label t)
        (body : Fin (family t).count → Set M), ∀ p,
      let y := locate p
      let z := physicalLatticeSite (step t : ℝ) y.2.2.1.val
      let ob := site.chart (owner y.1)
      let O := ball (center y.1) (8 * (u : ℝ))
      let d₀ := registeredPrimaryWidth (d t)
      let χ := historyFineMask termDepth z (d t) (h ^ par.β)
      let G := site.reference ∘ (ob.symm : X → M)
      let proj := fun w => metricKernelProjection ((chartN y.1).metric w) ((chartN y.1).row w)
      (IsClosed (body p) ∧ body p ⊆ site.window (owner y.1) ∧
        tsupport ((family t).primary.realPosition p) ⊆ body p ∧
        tsupport ((family t).primary.imagPosition p) ⊆ body p ∧
        z ∈ closedBall (center y.1) (4 * (u : ℝ)) ∧
        ∀ x ∈ body p, ‖ob x - z‖ ≤ (d t : ℝ) * (2 / h ^ par.β)) ∧
      (family t).wavelength p = (d t : ℝ) ^ 2 ∧
      ∃ (wt : ℝ) (f g : M → Y)
        (mark : PolynomialMark (Fin 1) n (criticalDim n))
        (trace : (Fin 2 → StrongDual ℝ X) → (ℕ → SchwartzMap X ℂ) → (ℕ → SchwartzMap X ℂ) →
          (ℕ → SchwartzMap X (StrongDual ℝ X)) → (ℕ → SchwartzMap X (StrongDual ℝ X)) → Prop),
        wt ∈ Ioc (0 : ℝ) (((step t : ℝ) / d t) ^ n * atom t) ∧
        (family t).primary.realPosition p = Real.sqrt wt • f ∧
        (family t).primary.imagPosition p = Real.sqrt wt • g ∧
        tsupport f ⊆ body p ∧ tsupport g ⊆ body p ∧
        ‖broadEntries 0 mark‖ ≤ freq ∧
        PlacedReturn (site := site) (i := owner y.1) (chartN y.1) termDepth (h ^ par.β) O z (d t)
          mark trace f g ∧
        (∀ β A D₁ a b, trace β A D₁ a b → ‖β‖ ≤ right ∧
          ∀ l : Fin (termDepth + 1), ∀ j' ≤ grade l.val, RegisteredProfileCosts (grade l.val) j'
            (A l.val) (D₁ l.val) (a l.val) (b l.val)
            (solution l * h ^ (-par.η) * ((d₀ : ℝ) ^ 3 * vals l.val))) ∧
        (∀ β A D₁ a b, trace β A D₁ a b →
          ∃ (tests : Fin 2 → ((chartN y.1).row z).ker)
            (balance : Fin (termDepth + 1 + 1) → SchwartzMap X (((chartN y.1).row z).ker →L[ℝ] ℂ)),
            balance 0 = 0 ∧
            RegisteredFineReading (rect ⟨1, Nat.succ_lt_succ (Nat.succ_pos termDepth)⟩) tests
              (balance ⟨1, Nat.succ_lt_succ (Nat.succ_pos termDepth)⟩) (initCap t * h ^ (-par.η)) ∧
            (∀ s' : Fin termDepth, ∀ val : ℝ,
              RegisteredFineReading (rect s'.succ.castSucc) tests (balance s'.succ.castSucc) val →
              RegisteredFineReading (rect s'.succ.succ) tests (balance s'.succ.succ)
                (stepCost t s' * h ^ (-par.η) * h ^ gain * val)) ∧
            ∀ s' : Fin (termDepth + 1), ∀ y' : X, ∀ qv : ((chartN y.1).row z).ker,
              let carrier := doubleVisitPhase d₀ z mark.frequency
              let cov := ordinaryReturnCovectors z d₀ β carrier (A s'.val) (D₁ s'.val) (a s'.val) (b s'.val)
              let xy := z + (d₀ : ℝ) • y'
              (homogeneousStress (chartN y.1).stress G (fun r' => χ s'.val r' • (cov r').1) xy (proj xy qv.val) : ℂ) +
                Complex.I * (homogeneousStress (chartN y.1).stress G (fun r' => χ s'.val r' • (cov r').2) xy (proj xy qv.val) : ℂ) =
                carrier xy * (balance s'.castSucc y' qv - balance s'.succ y' qv))) →
    let v : Pos := ⟨Real.sqrt (h ^ (e + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ (φ : Reg → M → ℝ) (tune : Reg → ℝ),
      let live := baseSite.withMaterialPhases φ tune
      ∃ pkg : SameSitePrimaryPackage live m depth count price v τ_exp,
        pkg.primary.selected = U ∧
        live.demand = site.demand ∧ live.reference = site.reference ∧
        live.chart = site.chart ∧ live.obs = site.obs ∧
        (∀ j', pkg.cover.primary j' = Sum.inl j'.val)

private theorem placedReturn_installable_of_block_draw
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r levels : ℕ} (pos : 0 < levels)
    (m k_norm termDepth order need N_rect G_rect : ℕ)
    (par : PhysicalFeedbackParameters n r) (hangle : par.η < blockExponent r / 400000)
    (hord : quarticFeedbackOrder m (nativeGridFeedbackDepth n r) + 1 + 1 ≤ order)
    (hgrade : m ≤ G_rect)
    (maxSheet maxSlot overlap : ℕ)
    (L_geo α row inverse freq right : ℝ) (hfloor : 0 < α)
    (fee solution : Fin (termDepth + 1) → ℝ) (initial : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (hstart : 0 ≤ initial)
    (grade : ℕ → ℕ)
    (hhi : ∀ a, quarticFeedbackOrder m (nativeGridFeedbackDepth n r) + 1 ≤ grade a)
    (hlow : ∀ a, grade a ≤ need)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ))
    (initCap atom : Fin levels → ℝ) (hinitCap : ∀ t, 0 ≤ initCap t)
    (stepCost : Fin levels → Fin termDepth → ℝ) (hstepCost : ∀ t p, 0 ≤ stepCost t p)
    (count price : ForcingSeedRate) :
    let J₀ := quarticFeedbackOrder m (nativeGridFeedbackDepth n r)
    let baseVal := historyOwnerPrice par J₀ need k_norm stress L_geo α row inverse freq right fee solution initial
    let projC := rieszProjectionPrice n k_norm (m + 1) S row inverse
    let D₀ := 2 * (max 1 freq) ^ m
    let T_test := registeredTerminalTestPrice n S m projC
    let strainP := registeredTerminalStrainPrice m D₀ T_test
    let strainCoeff := fun t : Fin levels =>
      registeredTerminalReaderPrice stress strainP * (2 * (initCap t * ∏ p : Fin termDepth, stepCost t p))
    SameSiteBlockDrawInstallable.{uRoom, _, _} ag geometry m par maxSheet maxSlot overlap
      freq (fun _ => baseVal) atom strainCoeff count price (registeredTerminalLateExponent par termDepth) →
    SameSitePlacedReturnInstallable.{uRoom, _, _} stress ag geometry m k_norm termDepth order N_rect G_rect
      par maxSheet maxSlot overlap L_geo α row inverse freq right fee solution initial grade grid
      initCap atom stepCost count price := by
  intro J₀ baseVal projC D₀ T_test strainP strainCoeff hblock
  have hmJ : m + 1 ≤ order := by
    have h1 : m + 2 ≤ J₀ := by unfold J₀ quarticFeedbackOrder; omega
    omega
  obtain ⟨limBlock, hlim1, hrun⟩ := hblock
  have hslot (t : Fin levels) := owner_slot_slowPair_and_strain_of_placedReturn (M := M) (idx := idx)
    (S := S) (k_norm := k_norm) (termDepth := termDepth) (N_rect := N_rect) (G_rect := G_rect)
    par hangle m J₀ order need hord hmJ hgrade stress L_geo α row inverse freq right hfloor
    fee solution initial nf ns hstart grade hhi hlow grid (initCap t) (hinitCap t) (stepCost t) (hstepCost t)
  choose _ limT hrunT using hslot
  let limSlots : ℝ := (Finset.univ.image (fun t : Fin levels => (limT t : ℝ))).min'
    (Finset.image_nonempty.mpr ⟨⟨0, pos⟩, Finset.mem_univ _⟩)
  have hlimSlotsPos : 0 < limSlots := by
    have hmem := Finset.min'_mem (Finset.univ.image (fun t : Fin levels => (limT t : ℝ)))
      (Finset.image_nonempty.mpr ⟨⟨0, pos⟩, Finset.mem_univ _⟩)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
    dsimp only [limSlots]
    rw [← ht]
    exact (limT t).property
  have hlimSlotsLe (t : Fin levels) : limSlots ≤ (limT t : ℝ) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  let cap : Pos := ⟨min (limBlock : ℝ) limSlots, lt_min limBlock.property hlimSlotsPos⟩
  refine ⟨cap, (min_le_left _ _).trans_lt hlim1, ?_⟩
  intro centers scale hs blocks g_met F₀ sm μ ρ_geo mp unit pState phase tune
    Q hcorr hleQ hstd hblk hamp site baseSite h τ_room u s d step vals
    cnt Room _ index owner center hball hover chartN Z hcharts K compact sheets slots
    hsheets hslots family label U hplacedAll
  have hleBlock : site.amplitude ≤ (limBlock : ℝ) := hamp.trans (min_le_left _ _)
  have hleSlot (t : Fin levels) : pState.amplitude ≤ (limT t : ℝ) :=
    (hamp.trans (min_le_right _ _)).trans (hlimSlotsLe t)
  apply hrun site rfl rfl hleBlock index owner center hball hover K compact sheets slots
    hsheets hslots family
  intro t
  obtain ⟨locate, body, hp⟩ := hplacedAll t
  refine ⟨locate, body, ?_⟩
  intro p
  obtain ⟨hgeo, hwave, wt, f, g, mark, trace, hwt, hrf, hig, htf, htg, hmark, hplaced, hprof, hbal⟩ :=
    hp p
  have hch := hcharts (locate p).1
  have hbw := bandWidth_sq_ge_blockDelta par pos site.positive site.small t
  have hdt_le : (d t : ℝ) ≤ Real.sqrt (h ^ blockExponent r) :=
    (band_range par pos site.positive site.small t.succ.val (Nat.le_of_lt_succ t.succ.isLt)).2.2.1
  have hδ0 : 0 ≤ baseSite.δ := Real.rpow_nonneg site.positive.le _
  have hδLe : baseSite.δ ≤ (d t : ℝ) ^ 2 := hbw.1
  obtain ⟨hbase0, hξ, hOtar, hslow, hstrain⟩ := hrunT t ag geometry centers scale hs blocks
    g_met F₀ sm μ ρ_geo mp unit pState phase tune Q hcorr hleQ hstd hblk (hleSlot t)
    (owner (locate p).1) (chartN (locate p).1) (Z (locate p).1) (center (locate p).1)
    (physicalLatticeSite (step t : ℝ) (locate p).2.2.1.val) (d t) (body p)
    hch.1 hch.2.1 hgeo.2.2.2.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2.1 hdt_le hgeo.2.2.2.2.2
    hch.2.2.2.2.2 mark trace f g hmark hplaced hprof hbal hδ0 hδLe
  exact ⟨hgeo, hwave, wt, f, g, hwt, hrf, hig, htf, htg, hOtar, hbase0, mark.frequency, hξ, hslow, hstrain⟩

/-- End-to-end same-site primary package from a capacity-wrapped `MenuReceipt`,
`PlacedReturn` slots (with `RegisteredProfileCosts` and homogeneous contraction balance chain),
`PurchasedNormalRowBounds`, and `PhysicalIterationStandard`, at any `termDepth` whose
`registeredTerminalLateExponent par termDepth ≥ 33 / 20`. -/
theorem exists_same_site_primary_package_of_placedReturn_and_capacity_menu
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test}
    {mult nodes : ℕ → ℕ} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) stress dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)) required r k plan)
    {levels : ℕ} (pos : 0 < levels)
    (k_norm termDepth order need N_rect G_rect : ℕ)
    (hord : quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r) + 1 + 1 ≤ order)
    (hgrade : samplingGrade r ≤ G_rect)
    (maxSheet maxSlot overlap : ℕ)
    (hsched : (levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
      mult r * nodes r)
    (L_geo α row inverse freq right : ℝ) (hfloor : 0 < α)
    (fee solution : Fin (termDepth + 1) → ℝ) (initial : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (hstart : 0 ≤ initial)
    (grade : ℕ → ℕ)
    (hhi : ∀ a, quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r) + 1 ≤ grade a)
    (hlow : ∀ a, grade a ≤ need)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ))
    (initCap atom : Fin levels → ℝ) (hinitCap : ∀ t, 0 ≤ initCap t) (an : ∀ t, 0 ≤ atom t)
    (stepCost : Fin levels → Fin termDepth → ℝ) (hstepCost : ∀ t p, 0 ≤ stepCost t p) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) stress dual basis ag geometry r m rawRates (plan.seed r)
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      stress dual basis m depth R cost (nativeGridCountRate idx n)
    (33 / 20 : ℝ) ≤ registeredTerminalLateExponent par termDepth →
    SameSitePlacedReturnInstallable.{uRoom, _, _} stress ag geometry m k_norm termDepth order N_rect G_rect
      par maxSheet maxSlot overlap L_geo α row inverse freq right fee solution initial grade grid
      initCap atom stepCost (plan.seed r).primaryCount (book.2 0) := by
  intro m depth rawRates par R cost book h33
  have hcap := roomCapFit_of_capacity_menu menu mult nodes r k (plan.quoteHistory r)
    n (Fintype.card idx) levels maxSheet maxSlot overlap hsched
  have hangle : par.η < blockExponent r / 400000 :=
    (history_priced_reserve (κ := Reg) (q := q) stress dual basis ag geometry r m rawRates (plan.seed r)).1
  have hmargin := pricedGridParameters_primary_strain_margin (q := q)
    stress dual basis ag geometry r m rawRates (plan.seed r) h33
  let J₀ := quarticFeedbackOrder m depth
  let baseVal := historyOwnerPrice par J₀ need k_norm stress L_geo α row inverse freq right fee solution initial
  let projC := rieszProjectionPrice n k_norm (m + 1) S row inverse
  let D₀ := 2 * (max 1 freq) ^ m
  let T_test := registeredTerminalTestPrice n S m projC
  let strainP := registeredTerminalStrainPrice m D₀ T_test
  let strainCoeff := fun t : Fin levels =>
    registeredTerminalReaderPrice stress strainP * (2 * (initCap t * ∏ p : Fin termDepth, stepCost t p))
  have hsnn : ∀ t, 0 ≤ strainCoeff t := by
    intro t
    have hD0 : 0 ≤ D₀ := by
      have : 0 ≤ max 1 freq := le_max_of_le_left zero_le_one
      dsimp only [D₀]; positivity
    have hT0 : 0 ≤ T_test :=
      registered_terminal_test_price_nonneg m (rieszProjectionPrice_nonneg n k_norm (m + 1) S row inverse)
    have hP0 : 0 ≤ strainP := by
      dsimp only [strainP, registeredTerminalStrainPrice]; positivity
    have htail0 : 0 ≤ 2 * (initCap t * ∏ p : Fin termDepth, stepCost t p) :=
      mul_nonneg (by norm_num) (mul_nonneg (hinitCap t) (Finset.prod_nonneg (fun p _ => hstepCost t p)))
    exact mul_nonneg (registered_terminal_reader_nonneg stress hP0) htail0
  exact placedReturn_installable_of_block_draw stress ag geometry pos m k_norm termDepth order need
    N_rect G_rect par hangle hord hgrade maxSheet maxSlot overlap L_geo α row inverse freq right hfloor
    fee solution initial nf ns hstart grade hhi hlow grid initCap atom hinitCap stepCost hstepCost
    (plan.seed r).primaryCount (book.2 0)
    (exists_same_site_primary_package_at_menu_and_failure (q := q)
      stress dual basis ag geometry collar receipt pos maxSheet maxSlot overlap hcap
      freq (fun _ => baseVal) atom strainCoeff an hsnn
      (registeredTerminalLateExponent par termDepth) hmargin)

/-- Auto-depth variant: automatically selects a pre-state terminal depth `termDepth ≥ 1`
via `pricedGridParameters_exists_terminal_depth`, eliminating the `33/20 ≤ γ` side condition
as well as `roomCapFit`, `strainMargin`, `SlowPair`, moving projection, carrier `ForcingJet`,
and raw owner-chart `linearStrain` bounds. -/
theorem exists_same_site_primary_package_of_placedReturn_at_terminal_depth
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type uTag} {Test : Type uTest} [Fintype Tag] [Fintype Test]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test}
    {mult nodes : ℕ → ℕ} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) stress dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit (HistoryMenu.withPrimaryCapacity menu mult nodes)) required r k plan)
    {levels : ℕ} (pos : 0 < levels)
    (k_norm order need N_rect G_rect : ℕ)
    (hord : quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r) + 1 + 1 ≤ order)
    (hgrade : samplingGrade r ≤ G_rect)
    (maxSheet maxSlot overlap : ℕ)
    (hsched : (levels * normalRegionCount n (Fintype.card idx) overlap) * maxSheet * maxSlot ≤
      mult r * nodes r)
    (L_geo α row inverse freq right : ℝ) (hfloor : 0 < α)
    (fee solution : ℕ → ℝ) (initial : ℝ)
    (nf : ∀ a, 0 ≤ fee a) (ns : ∀ a, 0 ≤ solution a) (hstart : 0 ≤ initial)
    (grade : ℕ → ℕ)
    (hhi : ∀ a, quarticFeedbackOrder (samplingGrade r) (nativeGridFeedbackDepth n r) + 1 ≤ grade a)
    (hlow : ∀ a, grade a ≤ need)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ))
    (initCap atom : Fin levels → ℝ) (hinitCap : ∀ t, 0 ≤ initCap t) (an : ∀ t, 0 ≤ atom t)
    (stepCost : Fin levels → ℕ → ℝ) (hstepCost : ∀ t p, 0 ≤ stepCost t p) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i => MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let par := pricedGridParameters (κ := Reg) (q := q) stress dual basis ag geometry r m rawRates (plan.seed r)
    let R := fun i => (rawRates i).buffered
    let cost := (plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Reg) («ι» := idx) (q := q) (M := M)
      stress dual basis m depth R cost (nativeGridCountRate idx n)
    ∃ termDepth : ℕ, 1 ≤ termDepth ∧
      SameSitePlacedReturnInstallable.{uRoom, _, _} stress ag geometry m k_norm termDepth order N_rect G_rect
        par maxSheet maxSlot overlap L_geo α row inverse freq right
        (fun i => fee i.val) (fun i => solution i.val) initial grade grid
        initCap atom (fun t p => stepCost t p.val) (plan.seed r).primaryCount (book.2 0) := by
  intro m depth rawRates par R cost book
  obtain ⟨termDepth, hge, h33, _⟩ := pricedGridParameters_exists_terminal_depth (q := q)
    stress dual basis ag geometry r m rawRates (plan.seed r)
  exact ⟨termDepth, hge,
    exists_same_site_primary_package_of_placedReturn_and_capacity_menu (q := q)
      stress dual basis ag geometry collar receipt pos k_norm termDepth order need N_rect G_rect
      hord hgrade maxSheet maxSlot overlap hsched L_geo α row inverse freq right hfloor
      (fun i => fee i.val) (fun i => solution i.val) initial (fun i => nf i.val) (fun i => ns i.val) hstart
      grade hhi hlow grid initCap atom hinitCap an (fun t p => stepCost t p.val) (fun t p => hstepCost t p.val)
      h33⟩

end PlacedReturnPrimaryPackage

end CriticalEmbedding.Feedback.PhysicalBand

