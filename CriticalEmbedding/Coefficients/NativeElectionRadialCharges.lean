import CriticalEmbedding.Coefficients.NativeChargedLatticeLetters

/-!
# Radial Moment Event Prices & Registered Radial Charges

Extracted cleanly from `NativeSmoothedShapeElection.lean`, with zero dependence on
`NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, `NativeOriginalMaterialSpectralRoom`,
or `OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.NewBatch09 _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance nativeMark_haar (k : ℕ) :
    (volume : Measure (NativeMarkSource 96 k)).IsAddHaarMeasure :=
  nativeMark_volume_haar k

private local instance nativeRadialLaw_volume_haar (k : ℕ) :
    (nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))).IsAddHaarMeasure :=
  nativeRadialLaw_haar _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n

/-- Projection of the actual cubature point to a named radial sheet. The
complementary coordinates contribute exactly their original product mass. -/
theorem material_radial_moment_event_price {m : ℕ} {H : Type*} (sheet : Fin m → H)
    (actual arity : Fin m → ℕ) (shape : actual = fun j => arity j + 1) (j : Fin m) :
    let body := nativeRadialBodies (fun (_ : H) k => nativeSamplingUnitBall k)
    let law := nativeRadialLaws (fun (_ : H) k => (volume : Measure (NativeMarkSource 96 k)))
    let key := materialSheetKey actual (fun l => body (sheet l) (actual l)) j ∘
      radialMomentCommonRead sheet actual arity shape
    ∀ event : Set (body (sheet j) (actual j)),
      (radialMomentHaar arity).real (key ⁻¹' event) ≤
        (radialOtherSheetMass arity j).toReal *
          (compactMaterialHaar (body (sheet j) (actual j)) (law (sheet j) (actual j))).real event := by
  subst actual
  intro body law key event
  let K := nativeRadialBody (nativeSamplingUnitBall (arity j))
  let μ := compactMaterialHaar K (nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j))))
  letI : (nativeRadialLaw (volume : Measure (NativeMarkSource 96 (arity j)))).IsAddHaarMeasure :=
    nativeRadialLaw_haar volume
  letI : IsFiniteMeasure μ := (compactMaterialHaar_spec _ _
    (nativeRadialBody_compact (nativeSamplingUnitBall_compact _))).1
  exact radialMomentSheet_event_price arity j μ id (MeasurePreserving.id μ) event

/-- The probability estimate on two realized sheets transfers to the product
of their full moment laws before the two cubature nodes are drawn. -/
theorem material_radial_moment_pair_price {m n₁ : ℕ} {H H₁ : Type*}
    (sheet : Fin m → H) (other : Fin n₁ → H₁) (actual arity : Fin m → ℕ) (actual₁ arity₁ : Fin n₁ → ℕ)
    (shape : actual = fun j => arity j + 1) (shape₁ : actual₁ = fun j => arity₁ j + 1) (j : Fin m) (k : Fin n₁) :
    let body := nativeRadialBodies (fun (_ : H) a => nativeSamplingUnitBall a)
    let body₁ := nativeRadialBodies (fun (_ : H₁) a => nativeSamplingUnitBall a)
    let law := nativeRadialLaws (fun (_ : H) a => (volume : Measure (NativeMarkSource 96 a)))
    let law₁ := nativeRadialLaws (fun (_ : H₁) a => (volume : Measure (NativeMarkSource 96 a)))
    let μ := compactMaterialHaar (body (sheet j) (actual j)) (law (sheet j) (actual j))
    let ν := compactMaterialHaar (body₁ (other k) (actual₁ k)) (law₁ (other k) (actual₁ k))
    let key := materialSheetKey actual (fun l => body (sheet l) (actual l)) j ∘
      radialMomentCommonRead sheet actual arity shape
    let key₁ := materialSheetKey actual₁ (fun l => body₁ (other l) (actual₁ l)) k ∘
      radialMomentCommonRead other actual₁ arity₁ shape₁
    ∀ event : Set (body (sheet j) (actual j) × body₁ (other k) (actual₁ k)),
      ((radialMomentHaar arity).prod (radialMomentHaar arity₁)).real ((Prod.map key key₁) ⁻¹' event) ≤
        ((radialOtherSheetMass arity j).toReal * (radialOtherSheetMass arity₁ k).toReal) * (μ.prod ν).real event := by
  subst actual
  subst actual₁
  intro body body₁ law law₁ μ ν key key₁ event
  exact radialMomentSheet_pair_price arity arity₁ j k event

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}

/-- The sublevel inventory buys the feedback parameters at the same stage as the
physical word. Both spatial meshes then satisfy the rounded dependency bound,
with the two actual stratum-mass denominators. -/
theorem calibrated_quartic_cluster_entry {codim₁ : ℕ} {JIdx F₁ : Type*}
    [Fintype JIdx] [DecidableEq JIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Basis JIdx ℝ (StrongDual ℝ Model)) (normal : Basis JIdx ℝ F₁)
    (geo : MixedPriceGeometry atlas) (stage grade : ℕ) (rates : Fin 3 → MixedInverseRates)
    (costs : NativeGridSeedCosts) (dᵥ : ℕ) (exponent : {v : ℝ // 0 < v}) (ε₀ : ℝ) (thin : 0 < ε₀)
    (roomCap sheets slots : ℕ) (span ordinary mixed reserve : ℝ≥0) (positive : 0 < reserve) :
    let dim := fun _ : Unit => dᵥ
    let power := fun _ : Unit => exponent
    let start := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade 1 1 dim power 1 1 1 1
    let par := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates start
    (∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
      let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade N nodes dim power
        mass intensity shape frequency
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo stage grade rates actual = par) ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w := 33 * h ^ (e / 2 - e / 640) / 128
      let x := fun t : Fin 2 => if t = 0 then e else e + 2 * par.β
      let step := fun t => Real.sqrt (h ^ (x t)) * h ^ par.β
      let cap := ⌈∑ t : Fin 2, ((roomCap * sheets * slots : ℕ) : ℝ) * (2 * (halo / step t) + 5) ^ n⌉₊
      let one := (ordinary : ℝ) * h ^ (par.η - par.β)
      let two := (mixed : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β)
      h ^ (par.η / 2) < ε₀ ∧ 0 ≤ halo ∧ halo ≤ w ∧ (∀ t, 0 < step t) ∧
        Real.exp 1 * (one / (reserve : ℝ) + two / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro dim power start par
  have calibrated := original_calibrated_spatial_moment_window (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
    j₀ dual normal atlas geo stage grade rates costs 1 1 dim power 1 1 1 1
  have gap := calibrated.2.2.2.2 ()
  obtain ⟨cluster, pos, unit, buy⟩ := exists_quartic_cluster_sampling_entry par exponent dᵥ roomCap sheets slots
    span (ordinary / reserve) (mixed / reserve ^ 2) gap
  obtain ⟨tube, good, _, atTube⟩ := exists_registered_cluster_transfer_entry par 0 0 1 ε₀
    le_rfl le_rfl zero_lt_one thin
  refine ⟨?_, min cluster tube, lt_min pos good, (min_le_left _ _).trans unit, ?_⟩
  · intro N nodes mass intensity shape frequency actual
    exact original_calibrated_spatial_moment_grid_parameters (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
      j₀ dual normal atlas geo stage grade rates costs costs dim power (fun _ => rfl)
      N nodes 1 1 mass intensity shape frequency 1 1 1 1
  · intro h hp bounded e halo w x step cap one two
    obtain ⟨nonneg, width, stepPos, ok⟩ := buy h hp (bounded.trans (min_le_left _ _))
    refine ⟨(atTube h hp (bounded.trans (min_le_right _ _))).1, nonneg, width, stepPos, ?_⟩
    convert ok using 2 <;> dsimp only [one, two] <;> push_cast <;> ring

/-- The receiver consumes the original determinant allowance at this stage. -/
def OriginalChargedRowReturnAt {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (C : {s : ℝ // 0 < s}) (h : ℝ) : Prop :=
  h ≤ originalChargedGridRowCap par C ∧
  let e := blockExponent stage
  let w := 33 * h ^ (e / 2 - e / 640) / 128
  ∀ Δ x : ℝ, h ^ par.detLoss ≤ (C : ℝ) * Δ → (x = e ∨ x = e + 2 * par.β) →
    0 < w ∧ w ≤ 1 ∧ Real.sqrt (h ^ x) ≤ w ∧ Real.sqrt (h ^ x) / w ≤ Δ / 2

theorem originalChargedRowReturnAt_of_cap {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (C : {s : ℝ // 0 < s}) {h : ℝ} (hp : 0 < h) (cap : h ≤ originalChargedGridRowCap par C) :
    OriginalChargedRowReturnAt par C h :=
  ⟨cap, (originalChargedGridRowCap_spec par C).2.2 h hp cap⟩

/-- The two numerical entries used by one stage. The first quoted source costs are
available before the first amplitude. At a positive stage the same functions read
the source costs supplied to the original successor-budget callback. -/
structure RegisteredRadialCharges where
  transferFee : ℕ → ℝ → ℝ → ℝ → ℝ≥0
  tolerance : ℕ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}
  clusterEntry : ℕ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}

def trivialRadialCharges : RegisteredRadialCharges :=
  ⟨fun _ _ _ _ => 0, fun _ _ _ _ => ⟨1, one_pos⟩, fun _ _ _ _ => ⟨1, one_pos⟩⟩

noncomputable def RegisteredRadialCharges.cap (charge : RegisteredRadialCharges) {L₁ : Type*} [Fintype L₁]
    (atlas : BufferedScalarAtlas L₁ n M) (geometry : MixedPriceGeometry atlas)
    {k : ℕ} (par : PhysicalFeedbackParameters n k) (slow joint eps : ℝ) : {v : ℝ // 0 < v} :=
  let chart := original_charged_chart_displacement_near atlas geometry
  let fee := charge.transferFee k slow joint eps
  let tol := charge.tolerance k slow joint eps
  let cluster := charge.clusterEntry k slow joint eps
  let paid := exists_charged_lattice_reference_entry_with_span par chart.choose_spec.2.choose
    chart.choose fee tol chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property tol.property
  ⟨min (cluster : ℝ) paid.choose, lt_min cluster.property paid.choose_spec.1⟩

theorem RegisteredRadialCharges.cap_iff (charge : RegisteredRadialCharges) {L₁ : Type*} [Fintype L₁]
    (atlas : BufferedScalarAtlas L₁ n M) (geometry : MixedPriceGeometry atlas)
    {k : ℕ} (par : PhysicalFeedbackParameters n k) (slow joint eps h : ℝ) :
    let chart := original_charged_chart_displacement_near atlas geometry
    let fee := charge.transferFee k slow joint eps
    let tol := charge.tolerance k slow joint eps
    h ≤ (charge.cap atlas geometry par slow joint eps : ℝ) ↔
      h ≤ (charge.clusterEntry k slow joint eps : ℝ) ∧
      h ≤ (exists_charged_lattice_reference_entry_with_span par chart.choose_spec.2.choose
        chart.choose fee tol chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property tol.property).choose :=
  le_min_iff

/-- The collision, displacement and two-band count estimates are priced on the
same material atlas. The degree and the positive masses come from the fixed
book. All later grid counts leave the calibrated exponents unchanged. -/
theorem exists_calibrated_radial_charges {codim₁ : ℕ} {Idx F₁ : Type*}
    [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ Model)) (normal : Module.Basis Idx ℝ F₁)
    (geometry : MixedPriceGeometry atlas) (grade : ℕ → ℕ) (rates : ℕ → Fin 3 → MixedInverseRates)
    (costs : ℕ → NativeGridSeedCosts) (dᵥ : ℕ) (exponent : {v : ℝ // 0 < v}) (ε₀ : ℝ) (thin : 0 < ε₀)
    (sheets : ℕ) (slots : ℕ → ℕ) (reserve : ℕ → {v : ℝ≥0 // 0 < v})
    (ordinary mixed transfer : ℕ → ℝ → ℝ → ℝ → ℝ≥0) (tolerance : ℕ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}) :
    let chart := original_charged_chart_displacement_near atlas geometry
    let A := chart.choose_spec.2.choose
    let span := (A + 1) * (A * (2 * (n + 1 : ℝ)) + 2 * Real.sqrt (n : ℝ))
    let dim := fun _ : Unit => dᵥ
    let power := fun _ : Unit => exponent
    let par := fun k => pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geometry k (grade k) (rates k)
      (calibratedSpatialMomentGaussianSeedCosts (costs k) atlas geometry k (grade k) 1 1 dim power 1 1 1 1)
    ∃ charge : RegisteredRadialCharges, charge.transferFee = transfer ∧ charge.tolerance = tolerance ∧
      ∀ k, (∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
         pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geometry k (grade k) (rates k)
           (calibratedSpatialMomentGaussianSeedCosts (costs k) atlas geometry k (grade k) N nodes dim power
             mass intensity shape frequency) = par k) ∧
        ∀ slow joint eps h : ℝ, 0 < h → h ≤ (charge.cap atlas geometry (par k) slow joint eps : ℝ) →
          let e := blockExponent k
          let δ := chart.choose
          let μ := tolerance k slow joint eps
          let fee := transfer k slow joint eps
          let halo := span * h ^ (e / 2 - (par k).β)
          let w := 33 * h ^ (e / 2 - e / 640) / 128
          let x := fun t : Fin 2 => if t = 0 then e else e + 2 * (par k).β
          let step := fun t => Real.sqrt (h ^ (x t)) * h ^ (par k).β
          let c := ⌈∑ t : Fin 2, ((materialClusterRoomPrice (n := n) M «ι» * sheets * slots k : ℕ) : ℝ) *
            (2 * (halo / step t) + 5) ^ n⌉₊
          let one := (ordinary k slow joint eps : ℝ) * h ^ ((par k).η - (par k).β)
          let two := (mixed k slow joint eps : ℝ) * h ^ ((exponent : ℝ) * (par k).η - 2 * (dᵥ : ℝ) * (par k).β)
          h ≤ (exists_charged_lattice_reference_entry_with_span (par k) A δ fee μ
            chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property μ.property).choose ∧
          h ^ ((par k).η / 2) < ε₀ ∧ 0 ≤ halo ∧ halo ≤ w ∧ (∀ t, 0 < step t) ∧
            Real.exp 1 * (one / ((reserve k).val : ℝ) + two / ((reserve k).val : ℝ) ^ 2) *
              ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * c ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  classical
  intro chart A span dim power par
  have hA : 0 ≤ A := zero_le_one.trans chart.choose_spec.2.choose_spec.1
  have nonneg : 0 ≤ span := by dsimp only [span]; positivity
  let radius : ℝ≥0 := ⟨span, nonneg⟩
  let quoted (k : ℕ) (slow joint eps : ℝ) := calibrated_quartic_cluster_entry (j₀ := j₀) (codim₁ := codim₁)
    dual normal geometry k (grade k) (rates k) (costs k) dᵥ exponent ε₀ thin
    (materialClusterRoomPrice (n := n) M «ι») sheets (slots k) radius (ordinary k slow joint eps)
    (mixed k slow joint eps) (reserve k).val (reserve k).property
  let charge : RegisteredRadialCharges := ⟨transfer, tolerance, fun k slow joint eps =>
    ⟨(quoted k slow joint eps).2.choose, (quoted k slow joint eps).2.choose_spec.1⟩⟩
  refine ⟨charge, rfl, rfl, ?_⟩
  intro k
  refine ⟨(quoted k 0 0 1).1, ?_⟩
  intro slow joint eps h pos paid e δ μ fee halo w x step c one two
  have jointBound := (charge.cap_iff atlas geometry (par k) slow joint eps h).mp paid
  exact ⟨jointBound.2, (quoted k slow joint eps).2.choose_spec.2.2 h pos jointBound.1⟩

def radialChargeRequest (registered : Bool) (P : RegisteredRadialCharges → Prop) : Prop :=
  if registered then ∀ c, P c else P trivialRadialCharges

theorem radialChargeRequest_of_all (registered : Bool) {P : RegisteredRadialCharges → Prop}
    (proved : ∀ c, P c) : radialChargeRequest registered P := by
  cases registered
  · exact proved trivialRadialCharges
  · exact proved

def registeredReturnAt (registered : Bool) (entry h : ℝ) (P : Prop) : Prop :=
  if registered then h ≤ entry ∧ P else P

theorem registeredReturnAt_of_le (registered : Bool) {entry h : ℝ} {P : Prop}
    (small : h ≤ entry) (paid : P) : registeredReturnAt registered entry h P := by
  cases registered
  · exact paid
  · exact ⟨small, paid⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
