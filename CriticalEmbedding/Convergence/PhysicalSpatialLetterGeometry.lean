import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge
import CriticalEmbedding.Convergence.PhysicalSelectedLetterWindows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-!
# Collared phases for spatial Gaussian quadrature

A primary slot retains its lattice center, angular node, two positions and
atom mass. The common scalar extension agrees with the original Gaussian
phase near its source body. On a selected receiver cell the active letters
can have different source charts. Each letter uses the transition from its
own chart, including in the determinant reading at the receiver center.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1 Correction.IntegerCarriers Smoothing NewBatch09
variable {n : ℕ}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
@[reducible] private local instance spatialLetterChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance spatialLetterChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance spatialLetterFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

section Rephase
variable {M : Type*} {N : ℕ} [TopologicalSpace M]

/-- Shrink only the chart neighborhood on which the raw description
is used. The original compact marks and both measured positions and
their normalized profile bounds are retained. -/
def SampledGaussianMaterial.withPhaseGerms {e : OpenPartialHomeomorph M (E n)} {K : Set (E n)}
    {G₁ G₂ : M → (E (criticalDim n))} {φ : (E n) → ℝ} {w : ℝ} (raw : SampledGaussianMaterial e K G₁ G₂ φ w N)
    (ψ : (E n) → ℝ) (same : ∀ z ∈ K, φ =ᶠ[𝓝 z] ψ) : SampledGaussianMaterial e K G₁ G₂ ψ w N := by
  let O := raw.native ∩ interior {z | φ z = ψ z}
  refine ⟨raw.center,raw.frequency,raw.spatial,raw.width,raw.realShape,raw.imagShape,O,raw.normalized,
    raw.openNative.inter isOpen_interior,raw.openNormalized,?_,?_,?_,?_,?_,?_,raw.profile,raw.realJets,raw.imagJets⟩
  · intro z hz
    exact ⟨raw.marked hz,mem_interior_iff_mem_nhds.mpr (same z hz)⟩
  · exact fun _ hz ↦ raw.target hz.1
  · exact fun _ hz ↦ raw.maps hz.1
  · intro z hz
    have eq : φ z = ψ z := (show z ∈ {y | φ y = ψ y} from interior_subset hz.2)
    exact eq.symm.trans (raw.phase hz.1)
  · exact fun _ hz ↦ raw.realPosition hz.1
  · exact fun _ hz ↦ raw.imagPosition hz.1

end Rephase

namespace GrowingPrimaryMenu
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (A : GrowingPrimaryMenu J P n)
section FiniteLaw
variable {M «ι» Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,(E n)) ∞ M]
    [T2Space M] [Fintype «ι»] [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
variable (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν : ℝ) (hν : 0 ≤ ν)
local notation "ρₛ" => (⟨site.amplitude^ν,Real.rpow_pos_of_pos site.positive _⟩ : {t : ℝ // 0 < t})
local notation "χₛ" => (fun y : (E n) ↦ A.cutoff (site.amplitude^ν • y))
variable (source : Θ → «ι») (center : Θ → (E n)) (spatial : Θ → {t : ℝ // 0 < t}) (parameter : Θ → P)
  (target : ∀ θ, primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center θ) (spatial θ) ⊆ (site.chart (source θ)).target)
  (window : ∀ θ, (site.chart (source θ)).symm '' primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center θ) (spatial θ) ⊆ site.window (source θ))
local notation "Dₛ" => (fun θ ↦ A.material site (source θ) (parameter θ) (center θ) (spatial θ) ρₛ (target θ) (window θ))
variable {radius : ℝ} (cells : MeanSamplingCells Θ radius) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (intensity : Θ → ℝ) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
local notation "Lₛ" => site.withMaterialPhases phase wave
local notation "wₛ" => (fun i : Fin cells.count ↦ ((spatial (pick i)):ℝ)^2)
local notation "Gₛ" => FixedGaussianMaterial.family Dₛ
local notation "Wₛ" => (Gₛ).reweight intensity
variable {m depth : ℕ} {K fee : ℝ}
variable (cost : SampledPrimaryCosts cells law pick ((FixedGaussianMaterial.family (fun θ ↦ A.material site (source θ) (parameter θ) (center θ) (spatial θ) ⟨site.amplitude^ν,Real.rpow_pos_of_pos site.positive _⟩ (target θ) (window θ))).reweight intensity) (fun i : Fin cells.count ↦ ((spatial (pick i)):ℝ)^2) (site.withMaterialPhases phase wave) m depth K fee)

include hν in
/-- Use one receiving register for the growing primary fields when
its phase is specified near the actual source marks. The spatial law,
sample representatives, chart, homogeneous estimates and count are
the ones that also enter the return stages. -/
theorem window_of_cover_germs
    (cover : MixedPrimaryCover Lₛ (cost.components cells law pick Wₛ wₛ).selected)
    (src : ∀ i, cover.source i = source (pick i))
    (body : ∀ i, cover.body i = (Dₛ (pick i)).body)
    (letters : ∀ i z, z ∈ (Dₛ (pick i)).body →
      (Dₛ (pick i)).extension.phase ∘ ((site.chart (source (pick i))).symm : (E n) → M) =ᶠ[𝓝 z]
        phase (.inl i.val) ∘ ((site.chart (source (pick i))).symm : (E n) → M))
    (waves : ∀ i, wave (.inl i.val) = wₛ i)
    (order k : ℕ) (grade : k ≤ order)
    (a β η : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (x : Fin cells.count → ℝ) (radii : ∀ i, ((spatial (pick i)):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (kinds : ∀ i, x i = a ∨ x i = a+2*β) (y : ℝ) (kind : y = a ∨ y = a+2*β)
    (membership : ∀ i, parameter (pick i) ∈ A.parameters)
    (count : ForcingSeedRate) (atom freq chart : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (loss : (cover.loss:ℝ) ≤ (count.loss:ℝ)*(β+η))
    (mass : ∀ i, cells.weight law i * intensity (pick i) ≤ (atom:ℝ)^2)
    (frequency : ∀ i, ‖(A.mark (parameter (pick i))).frequency‖ ≤ freq)
    (charts : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart)
    (b : «ι») (z : (E n)) (hz : z ∈ (Lₛ).obs b) :
    let U := (cost.components cells law pick Wₛ wₛ).selected
    let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := sampledPrimarySeedRate count atom (A.positionPrice (order+1)) freq chart order
    (Lₛ).observedVelocityWindow U b k v rate (β+η) 0 z := by
  intro U v rate
  have small : site.amplitude^ν ≤ 1 := Real.rpow_le_one site.positive.le site.small hν
  have produce (i : Fin cells.count) :
      ∃ raw : SampledGaussianMaterial ((Lₛ).chart (cover.source i)) (cover.body i)
          ((Gₛ).realPosition (pick i)) ((Gₛ).imagPosition (pick i)) ((Lₛ).phase (cover.source i) (.inl i.val)) (wave (.inl i.val)) order,
        raw.spatial = spatial (pick i) ∧ raw.profile = A.positionPrice (order+1) ∧
          raw.frequency = (A.mark (parameter (pick i))).frequency := by
    rw [src i,body i,waves i]
    change ∃ raw : SampledGaussianMaterial (site.chart (source (pick i))) (Dₛ (pick i)).body _ _
        (phase (.inl i.val) ∘ ((site.chart (source (pick i))).symm : (E n) → M)) _ order, _
    let raw := A.sampled site (source (pick i)) (parameter (pick i)) (center (pick i)) (spatial (pick i))
      ρₛ (target (pick i)) (window (pick i)) (membership i) small order
    exact ⟨raw.withPhaseGerms _ (letters i),rfl,rfl,rfl⟩
  choose raw widths capped directions using produce
  have coeff (i : Fin cells.count) : Real.sqrt (cells.weight law i)*Real.sqrt (intensity (pick i)) ≤ atom := by
    rw [← Real.sqrt_mul (cells.weight_nonneg law i)]
    exact (Real.sqrt_le_sqrt (mass i)).trans_eq (Real.sqrt_sq atom.2)
  exact sampledPrimary_observed_velocity_window cells law pick Gₛ intensity wₛ site phase wave cost cover order k grade raw
    (fun i ↦ by rw [src i,body i]; exact window (pick i)) a β η ha hβ hη x
    (fun i ↦ by rw [widths i]; exact radii i) kinds y kind count atom (A.positionPrice (order+1)) freq chart
    countBound loss coeff (fun i ↦ (capped i).le) (fun i ↦ by rw [directions i]; exact frequency i) charts b z hz

end FiniteLaw
end GrowingPrimaryMenu

section Spatial
variable {C Θ V «ι» M : Type*} {N : ℕ} [Fintype C] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,(E n)) ∞ M] [T2Space M] [CompactSpace M] [Fintype «ι»]
  {μ : C → Measure Θ} {φ : C → Θ → V}
local notation "Base" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Fields" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "countₛ" => Fintype.card (C × Fin N)
variable (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) («D» : C → Θ → FixedGaussianMaterial base) (Rₛ : ∀ c, PositiveMomentRule (μ c) (φ c) N)
  (P : MaterialPhaseCollar base.atlas base.window) (other : (ℕ ⊕ ℕ) → M → ℝ) (wOther : (ℕ ⊕ ℕ) → ℝ)

/-- The inverse enumeration recovers both the lattice center and the
angular sample at that very center, with its original radius and chart. -/
abbrev spatialMaterialSlot (a : Fin countₛ) : FixedGaussianMaterial base :=
  let p := spatialPrimaryIndex C N a
  «D» p.1 ((Rₛ p.1).node p.2)

local notation "node" => spatialMaterialSlot base «D» Rₛ
local notation "wave" => (fun a : Fin countₛ ↦ ((node a).width:ℝ)^2)
local notation "waves" => spatialPrimaryRegister wave wOther
local notation "letters" => spatialPrimaryRegister (fun a ↦ (node a).collaredPhase P) other
local notation "site" => base.withMaterialPhases letters waves
local notation "oldLetters" => spatialPrimaryRegister (fun a ↦ (node a).extension.phase) other
local notation "oldSite" => base.withMaterialPhases oldLetters waves
local notation "cells" => fixedLabelCells countₛ

/-- The affine register is a valid replacement in the finite-law
Gaussian window at every retained center/angle mark. -/
theorem spatialMaterialSlot_phase_germ (i : Fin countₛ) (z : (E n)) (hz : z ∈ (node i).body) :
    (node i).extension.phase ∘ ((node i).chart.symm : (E n) → M) =ᶠ[𝓝 z]
      letters (.inl i.val) ∘ ((node i).chart.symm : (E n) → M) := by
  rw [spatialPrimaryRegister_hit]
  exact (node i).collared_phase_germ P z hz

variable (space : C → ℝ) (intensity : C → Θ → ℝ) {m depth : ℕ} {K fee : ℝ}
local notation "law" => spatialPrimaryLaw Rₛ space
local notation "original" => (fun c ↦ (FixedGaussianMaterial.family («D» c)).reweight (intensity c))
local notation "raw" => spatialPrimaryRaw Rₛ original
variable (cost : SampledPrimaryCosts (fixedLabelCells (Fintype.card (C × Fin N))) (spatialPrimaryLaw Rₛ space) id (spatialPrimaryRaw Rₛ (fun c ↦ (FixedGaussianMaterial.family («D» c)).reweight (intensity c))) (fun a : Fin (Fintype.card (C × Fin N)) ↦ ((spatialMaterialSlot base «D» Rₛ a).width:ℝ)^2) (base.withMaterialPhases (spatialPrimaryRegister (fun a ↦ (spatialMaterialSlot base «D» Rₛ a).extension.phase) other) (spatialPrimaryRegister (fun a : Fin (Fintype.card (C × Fin N)) ↦ ((spatialMaterialSlot base «D» Rₛ a).width:ℝ)^2) wOther)) m depth K fee)

/-- All samples and the full unnormalized spatial law stay fixed
when the receiving scalar phase is changed on the complement of the
physical Gaussian supports. -/
def spatialCollaredGaussianCosts : SampledPrimaryCosts cells law id raw wave site m depth K fee :=
  ⟨cost.value,cost.error,cost.wave_ne,cost.native,cost.homogeneous,cost.movement,cost.comparison⟩

local notation "paid" => spatialCollaredGaussianCosts base «D» Rₛ P other wOther space intensity cost
local notation "U" => ((paid).components cells law id raw wave).selected
local notation "oldU" => (cost.components cells law id raw wave).selected

variable (oldCover : MixedPrimaryCover (base.withMaterialPhases (spatialPrimaryRegister (fun a ↦ (spatialMaterialSlot base «D» Rₛ a).extension.phase) other) (spatialPrimaryRegister (fun a : Fin (Fintype.card (C × Fin N)) ↦ ((spatialMaterialSlot base «D» Rₛ a).width:ℝ)^2) wOther)) ((cost.components (fixedLabelCells (Fintype.card (C × Fin N))) (spatialPrimaryLaw Rₛ space) id (spatialPrimaryRaw Rₛ (fun c ↦ (FixedGaussianMaterial.family («D» c)).reweight (intensity c))) (fun a : Fin (Fintype.card (C × Fin N)) ↦ ((spatialMaterialSlot base «D» Rₛ a).width:ℝ)^2)).selected))

/-- Copy the original cover, including its lattice count and its
measured overlap loss. The rephasing preserves both global fields,
the returned primary labels and every physical support body. -/
def spatialCollaredGaussianCover : MixedPrimaryCover site U :=
  ⟨oldCover.source,oldCover.body,oldCover.primary,oldCover.closed,oldCover.realBody,oldCover.imagBody,
    oldCover.label,oldCover.countRate,oldCover.loss,oldCover.count⟩

local notation "cover" => spatialCollaredGaussianCover base «D» Rₛ P other wOther space intensity cost oldCover
variable (owners : ∀ a : Fin (Fintype.card (C × Fin N)), oldCover.source a = (spatialMaterialSlot base «D» Rₛ a).source)
  (bodies : ∀ a : Fin (Fintype.card (C × Fin N)), oldCover.body a = (spatialMaterialSlot base «D» Rₛ a).body)
  (names : ∀ a : Fin (Fintype.card (C × Fin N)), oldCover.primary a = Sum.inl a.val)

/-- The mass identity is unchanged, including when there are no spatial
centers. Squaring one coefficient uses its own center's spatial mass. -/
theorem spatialCollaredGaussian_field (nonneg : ∀ c, 0 ≤ space c) :
    (U).weight.field = ∑ c, Real.sqrt (space c) •
      ((Rₛ c).weightField (original c) (fun i ↦ ((«D» c ((Rₛ c).node i)).width:ℝ)^2)).field :=
  spatialPrimaryWeight_field Rₛ space nonneg original _

include owners bodies names in
/-- Identify every contributing label with its original spatial center and angular sample.
The spatial frequency, square wavelength and body in this statement all
belong to that one sample. This event can be empty at every cell. -/
theorem spatialGaussian_grid_nodes (U₂ U₃ : Fields) (stage : Fin 3) (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) :
    let mask := physicalGridSourceBody base.atlas base.center base.scale o b i m₀
    let O := nativeGridPaletteWindow site o b i m₀
    let Z := closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i O) (stage.val+2) mask ((site).forcing U U₂ U₃ stage i),
      Z ⊆ base.obs i ∧ ∀ k ∈ l.support, ∃ a : Fin countₛ, k = Sum.inl a.val ∧
        waves k = ((node a).width:ℝ)^2 ∧ letters k = (node a).collaredPhase P ∧
        ∃ y ∈ Z, y ∈ base.obs i ∧ (base.chart i).symm y ∈ base.window (node a).source := by
  intro mask O Z l selected
  obtain ⟨obs,witness⟩ := selected_grid_phase_witnesses site U U₂ U₃ stage cover o b i m₀ atlas l selected
  refine ⟨obs,?_⟩
  intro k hk
  obtain ⟨a,eq,y,hZ,hy,mem⟩ := witness k hk
  have id : Sum.inl a.val = k := (names a).symm.trans eq
  have originalBody : (base.chart i).symm y ∈ (base.chart (node a).source).symm '' (node a).body := by
    change (base.chart i).symm y ∈ (base.chart (oldCover.source a)).symm '' oldCover.body a at mem
    simpa only [owners a,bodies a] using mem
  refine ⟨a,id.symm,?_,?_,y,hZ,hy,(node a).window originalBody⟩
  · rw [← id]
    exact spatialPrimaryRegister_hit _ _ a
  · rw [← id]
    exact spatialPrimaryRegister_hit _ _ a

include owners bodies names in
/-- The Gaussian support point gives the affine germ and its first
covector on the whole purchased ball in the receiver, including points
where all original primary amplitudes vanish. -/
theorem spatialGaussian_grid_germs_and_wavelength (U₂ U₃ : Fields) (stage : Fin 3)
    (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    {r : ℕ} (params : PhysicalFeedbackParameters n r)
    (radii : ∀ a : Fin countₛ, ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r) ∨
      ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r+2*params.β)) :
    let mask := physicalGridSourceBody base.atlas base.center base.scale o b i m₀
    let O := nativeGridPaletteWindow site o b i m₀
    let Z := closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i O) (stage.val+2) mask ((site).forcing U U₂ U₃ stage i),
      let x := materialFastestExponent l waves base.amplitude (blockExponent r) params.β
      (x = blockExponent r ∨ x = blockExponent r+2*params.β) ∧
      (∀ k ∈ l.support, base.amplitude^x ≤ waves k) ∧ (∃ k ∈ l.support, waves k = base.amplitude^x) ∧
      ∀ k ∈ l.support, ∃ a : Fin countₛ, k = Sum.inl a.val ∧
        ∀ z ∈ Z, (base.chart i).symm z ∈ P.body (node a).source ∧
          (site).phase i k =ᶠ[𝓝 z] materialAffinePhase base.atlas base.center base.scale (node a).source
            (node a).frequency (-(node a).frequency (node a).center) ∘ ((base.chart i).symm : (E n) → M) ∧
          fderiv ℝ ((site).phase i k) z = (node a).frequency.comp (fderiv ℝ
            ((base.chart (node a).source : M → (E n)) ∘ ((base.chart i).symm : (E n) → M)) z) := by
  intro mask O Z l selected x
  obtain ⟨seen,nodes⟩ := spatialGaussian_grid_nodes base «D» Rₛ P other wOther space intensity cost oldCover owners bodies names U₂ U₃ stage o b i m₀ atlas l selected
  have live := (selectedReturnWordSet_spec selected).1
  have both (k : (ℕ ⊕ ℕ)) (hk : k ∈ l.support) :
      waves k = base.amplitude^(blockExponent r) ∨ waves k = base.amplitude^(blockExponent r+2*params.β) := by
    obtain ⟨a,_,w,_,_⟩ := nodes k hk
    rw [w]
    exact radii a
  have fastest := materialFastestExponent_spec l waves base.positive base.small params.beta_pos.le live both
  refine ⟨fastest.1,fastest.2.1,fastest.2.2,?_⟩
  intro k hk
  obtain ⟨a,id,_,ph,y,hy,obs,old⟩ := nodes k hk
  refine ⟨a,id,?_⟩
  intro z hz
  have distZY : dist z y ≤ P.radius := calc
    _ ≤ dist z (nativeGridCenter (o i) b m₀)+dist (nativeGridCenter (o i) b m₀) y := dist_triangle ..
    _ = dist z (nativeGridCenter (o i) b m₀)+dist y (nativeGridCenter (o i) b m₀) := by rw [dist_comm _ y]
    _ ≤ materialGridRadius n b+materialGridRadius n b := add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hy)
    _ ≤ _ := by linarith only [diam]
  have geo := P.reach base.center base.scale base.smallScale (node a).source i y obs old z distZY
  have body := interior_subset geo.2
  have germ : (site).phase i k =ᶠ[𝓝 z] materialAffinePhase base.atlas base.center base.scale (node a).source
      (node a).frequency (-(node a).frequency (node a).center) ∘ ((base.chart i).symm : (E n) → M) := by
    change letters k ∘ ((base.chart i).symm : (E n) → M) =ᶠ[𝓝 z] _
    rw [ph]
    exact P.affine_germ base.center base.scale (node a).source i (node a).frequency
      (-(node a).frequency (node a).center) z geo.1 body
  exact ⟨body,germ,germ.fderiv_eq.trans (materialAffinePhase_center_reading base.atlas base.center base.scale
    i (node a).source (node a).frequency _ z geo.1 (P.inChart _ body))⟩


/-- The deterministic slot lookup used in the signed determinant. An
unregistered index need not be supplied a dummy angle or source chart. -/
def spatialGaussianReceiverReading (i : «ι») (z : (E n)) : (ℕ ⊕ ℕ) → StrongDual ℝ (E n)
  | .inl k => if h : k < countₛ then
      let B := node ⟨k,h⟩
      B.frequency.comp (fderiv ℝ ((base.chart B.source : M → (E n)) ∘ ((base.chart i).symm : (E n) → M)) z)
    else 0
  | .inr _ => 0

theorem spatialGaussianReceiverReading_node (i : «ι») (z : (E n)) (a : Fin countₛ) :
    spatialGaussianReceiverReading base «D» Rₛ i z (.inl a.val) = (node a).frequency.comp
      (fderiv ℝ ((base.chart (node a).source : M → (E n)) ∘ ((base.chart i).symm : (E n) → M)) z) := by
  simp only [spatialGaussianReceiverReading,dif_pos a.isLt]

include owners bodies names in
/-- Read the actual selected-node phases, including all finite derivative
orders. This same register produces both the scalar determinant at the
lattice center and the price on the whole closed receiving ball. -/
theorem spatialGaussian_grid_phase_tables (U₂ U₃ : Fields) (stage : Fin 3)
    (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    {r : ℕ} (params : PhysicalFeedbackParameters n r) (grade : ℕ) (price : ℝ≥0)
    (freq : ∀ a : Fin countₛ, ‖(node a).frequency‖ ≤ price)
    (radii : ∀ a : Fin countₛ, ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r) ∨
      ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r+2*params.β)) :
    let mask := physicalGridSourceBody base.atlas base.center base.scale o b i m₀
    let O := nativeGridPaletteWindow site o b i m₀
    let center := nativeGridCenter (o i) b m₀
    let Z := closedBall center (materialGridRadius n b)
    let T := P.phaseOrderPrice grade
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i O) (stage.val+2) mask ((site).forcing U U₂ U₃ stage i),
      let x := materialFastestExponent l waves base.amplitude (blockExponent r) params.β
      (x = blockExponent r ∨ x = blockExponent r+2*params.β) ∧
      (∀ k ∈ l.support, base.amplitude^x ≤ waves k) ∧ (∃ k ∈ l.support, waves k = base.amplitude^x) ∧
      (∀ k ∈ l.support, ∀ O' ⊆ (base.chart i).target, ContDiffOn ℝ ∞ ((site).phase i k) O') ∧
      ∀ k ∈ l.support, ∀ z ∈ Z,
        fderiv ℝ ((site).phase i k) z = spatialGaussianReceiverReading base «D» Rₛ i z k ∧
        ∀ v, 1 ≤ v → v ≤ grade+1 → ‖iteratedFDeriv ℝ v ((site).phase i k) z‖ ≤ (price:ℝ)*T^v := by
  intro mask O center Z T l selected x
  obtain ⟨kind,fast,attained,source⟩ := spatialGaussian_grid_germs_and_wavelength base «D» Rₛ P other wOther space intensity cost oldCover owners bodies names
    U₂ U₃ stage o b i m₀ atlas diam params radii l selected
  have spec := (P.affine_phase_tables grade).choose_spec
  have seen := (spatialGaussian_grid_nodes base «D» Rₛ P other wOther space intensity cost oldCover owners bodies names U₂ U₃ stage o b i m₀ atlas l selected).1
  refine ⟨kind,fast,attained,?_,?_⟩
  · intro k hk O' inChart
    obtain ⟨a,rfl,_⟩ := source k hk
    change ContDiffOn ℝ ∞ ((letters (.inl a.val)) ∘ ((base.chart i).symm : (E n) → M)) O'
    rw [spatialPrimaryRegister_hit]
    exact (((P.affine base.center base.scale (node a).source (node a).frequency (-(node a).frequency (node a).center)).smooth
      ).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (base.atlas.smoothChart i) _ _))).contDiffOn.mono inChart
  · intro k hk z hz
    obtain ⟨a,rfl,data⟩ := source k hk
    obtain ⟨inBody,_,deriv⟩ := data z hz
    refine ⟨deriv.trans (spatialGaussianReceiverReading_node base «D» Rₛ i z a).symm,?_⟩
    intro v hv vN
    have book := spec.2 base.center base.scale base.smallScale (node a).source i z (seen hz) inBody
      (node a).frequency (-(node a).frequency (node a).center)
    change ‖iteratedFDeriv ℝ v ((letters (.inl a.val)) ∘ ((base.chart i).symm : (E n) → M)) z‖ ≤ _
    rw [spatialPrimaryRegister_hit]
    exact ((book.2 v hv vN).2).trans
      (mul_le_mul_of_nonneg_right (freq a) (pow_nonneg (zero_le_one.trans spec.1) _))

section Geometry
open Coefficients Coefficients.Continuation Incidence CriticalEmbedding.Phase1
variable [DecidableEq «ι»] {S F T : Type*} {q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup T] [Module ℝ T]
  {H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)} {P₀ : PencilStressCoordinates n →ₗ[ℝ] T}

include owners bodies names in
/-- At an actual selected Gaussian slot, build the geometry for the original
word directly from the coarse-frequency event at its true center. Its matrix
contains the selected-node directions in the fixed register; its rows use
the actual shape reading. No phase, fastest-band, norm or support table is
supplied by the caller. -/
theorem spatialGaussian_grid_center_source (U₂ U₃ : Fields) (stage : Fin 3)
    (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ base.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    {r : ℕ} (params : PhysicalFeedbackParameters n r) (grade : ℕ) (grade₁ : 1 ≤ grade) (price : ℝ≥0)
    (freq : ∀ a : Fin countₛ, ‖(node a).frequency‖ ≤ price)
    (radii : ∀ a : Fin countₛ, ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r) ∨
      ((node a).width:ℝ)^2 = base.amplitude^(blockExponent r+2*params.β))
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (basis : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (u : Module.Basis (Fin n) ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (cDet : ℝ) (detPos : 1 ≤ cDet) :
    (price:ℝ)*(P.phaseOrderPrice grade) ≤ R.phase → (price:ℝ)*(P.phaseOrderPrice grade)^2 ≤ C.hessian → (price:ℝ)*(P.phaseOrderPrice grade)^(grade+1) ≤ R.phaseJet →
    4*(R.phase:ℝ)+1 ≤ C.angles →
    (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*params.β → Real.sqrt (base.amplitude^x) ≤ (materialCenterReserve base.amplitude params.detLoss cDet)) →
    ∀ (O : Set (E n)), IsOpen O → (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)) ⊆ O → O ⊆ (base.chart i).target →
    ∀ (frame : (E n) → E q →L[ℝ] E (criticalDim n)) (strength : (E n) → E q →L[ℝ] E q),
    ∀ (e : (physicalMaterialShapeRow j base.slope (base.G ∘ ((base.chart i).symm : (E n) → M)) frame strength (nativeGridCenter (o i) b m₀)).ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j (physicalMaterialShapeRow j base.slope (base.G ∘ ((base.chart i).symm : (E n) → M)) frame strength (nativeGridCenter (o i) b m₀)) basis H P₀),
    (∀ y ∈ (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)), (∑ k : Fin q, ‖iteratedFDeriv ℝ 1 (normalizedNormalShapeRow base.slope (base.G ∘ ((base.chart i).symm : (E n) → M))
      (physicalShapeColumns frame strength k)) y‖) ≤ C.rowSlope) →
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover i (nativeGridPaletteWindow site o b i m₀)) (stage.val+2) (physicalGridSourceBody base.atlas base.center base.scale o b i m₀) ((site).forcing U U₂ U₃ stage i),
      base.amplitude^params.η ≤ cDet*|(materialCenterCoefficientMatrix j basis u (physicalMaterialShapeRow j base.slope (base.G ∘ ((base.chart i).symm : (E n) → M)) frame strength (nativeGridCenter (o i) b m₀)) e rows
        (materialSignedReading l (base.amplitude^(blockExponent r)) waves (spatialGaussianReceiverReading base «D» Rₛ i (nativeGridCenter (o i) b m₀)))).det| →
      PhysicalSourceRowGeometry j base.slope (base.G ∘ ((base.chart i).symm : (E n) → M)) frame strength O (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)) (Real.sqrt (base.amplitude^(materialFastestExponent l waves base.amplitude (blockExponent r) params.β))) ((materialCenterReserve base.amplitude params.detLoss cDet)/2) grade R.immersion R.position
        (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
      Nonempty (MaterialGridCarrierSource (q := q) site j basis u R C grade i l (nativeGridCenter (o i) b m₀) (materialGridRadius n b) (materialFastestExponent l waves base.amplitude (blockExponent r) params.β) (materialCenterReserve base.amplitude params.detLoss cDet)) := by
  intro first second high angles bandFit O op inner inChart frame strength e rows slope l selected sample geo
  let T₀ := P.phaseOrderPrice grade
  let center := nativeGridCenter (o i) b m₀
  let Z := closedBall center (materialGridRadius n b)
  let Δ := materialCenterReserve base.amplitude params.detLoss cDet
  let g := base.G ∘ ((base.chart i).symm : (E n) → M)
  let B := physicalMaterialShapeRow j base.slope g frame strength center
  let d := spatialGaussianReceiverReading base «D» Rₛ i center
  let x := materialFastestExponent l waves base.amplitude (blockExponent r) params.β
  let ell := Real.sqrt (base.amplitude^x)
  have tables := spatialGaussian_grid_phase_tables base «D» Rₛ P other wOther space intensity cost oldCover owners bodies names
    U₂ U₃ stage o b i m₀ atlas diam params grade price freq radii l selected
  have kind := tables.1
  have fast := tables.2.1
  have smooth := tables.2.2.2.1
  have prices := tables.2.2.2.2
  have step : stage.val+2 ≤ 4 := Nat.add_le_add_right (Nat.le_of_lt_succ stage.isLt) 2
  have mass : (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4 :=
    (selectedReturnWordSet_spec selected).2.2.1.trans (by exact_mod_cast step)
  have centerIn : center ∈ Z := mem_closedBall_self (materialGridRadius_pos n b).le
  have f₁ (k : (ℕ ⊕ ℕ)) (hk : k ∈ l.support) (z : (E n)) (hz : z ∈ Z) :
      ‖fderiv ℝ ((site).phase i k) z‖ ≤ R.phase := by
    have up := (prices k hk z hz).2 1 le_rfl (Nat.le_add_left 1 grade)
    exact (by simpa only [pow_one,norm_iteratedFDeriv_one] using up : ‖fderiv ℝ ((site).phase i k) z‖ ≤ (price:ℝ)*T₀).trans first
  have atCenter (k : (ℕ ⊕ ℕ)) (hk : k ∈ l.support) : fderiv ℝ ((site).phase i k) center = d k :=
    (prices k hk center centerIn).1
  have actual := material_selected_center_from_measured_rows site i l center params x kind mass fast j basis u B e rows d
    R.phase 0 cDet R.phase.2 le_rfl detPos
    (fun k hk ↦ by rw [← atCenter k hk]; exact f₁ k hk center centerIn)
    (fun k hk ↦ by rw [atCenter k hk,dist_self]) sample
  have bounds := materialCenterReserve_spec base.positive base.small
    (add_nonneg params.eta_pos.le (mul_nonneg (by positivity) params.beta_pos.le) : 0 ≤ params.detLoss) detPos
  have fit := bandFit x kind
  have small : ell ≤ 1 := fit.trans bounds.2.1
  let ξ := materialSignedReading l (base.amplitude^x) waves d
  have eq := materialGridCenterCarrier_eq site i l x center fast
    (fun k hk ↦ ((smooth k hk O inChart).contDiffAt (op.mem_nhds (inner centerIn))).of_le (by simp))
  have cov : materialSignedReading l ((site).amplitude^x) waves (fun k ↦ fderiv ℝ ((site).phase i k) center) = ξ :=
    materialSignedReading_congr l _ waves _ _ fun k hk ↦ (prices k hk center centerIn).1
  have two : 2 ≤ grade + 1 := Nat.add_le_add_right grade₁ 1
  have hessian (z : (E n)) (hz : z ∈ Z) (k : (ℕ ⊕ ℕ)) (hk : k ∈ l.support) :
      ‖iteratedFDeriv ℝ 2 ((site).phase i k) z‖ ≤ (C.hessian:ℝ) :=
    ((prices k hk z hz).2 2 (by decide) two).trans second
  refine ⟨⟨O,op,inner,frame,strength,e,ξ,(add_le_add actual.2.2.2.1 (le_refl 1)).trans angles,?_,?_,fast,
    fun k hk ↦ smooth k hk O inChart,fun z hz k hk ↦ f₁ k hk z hz,hessian,?_,slope,geo⟩⟩
  · rw [eq]
    change dist (Complex.ofRealCLM.comp (materialSignedReading l _ waves _)) (Complex.ofRealCLM.comp ξ) ≤ _
    rw [cov,dist_self]
    exact mul_nonneg (C.spectralFraction j basis u R).2.le actual.1.le
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact actual.2.2.2.2.2
  · intro v hv vN z hz k hk
    have wt : ell^v ≤ Δ :=
      (by simpa only [pow_one] using pow_le_pow_of_le_one (Real.sqrt_nonneg _) small hv : ell^v ≤ ell).trans fit
    have hT : 1 ≤ T₀ := (P.affine_phase_tables grade).choose_spec.1
    have derivatives := ((prices k hk z hz).2 (v+1) (Nat.le_add_left 1 v) (Nat.add_le_add_right vN 1)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (Nat.add_le_add_right vN 1)) price.2).trans high)
    exact (mul_le_mul wt derivatives (norm_nonneg _) actual.1.le).trans_eq (mul_comm _ _)

end Geometry
end Spatial
section GrowingLattice
variable {«ι» S F M : Type*} {q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,(E n)) ∞ M] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Fields" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
variable {C Tag Θ V₁ I₁ Param : Type*} {N : ℕ} [Fintype C] [Fintype Tag] [Fintype I₁]
  [MeasurableSpace Θ] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
  {μ : C → Measure Θ} {φ : C → Θ → V₁}
variable (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
local notation "index₁" => spatialPrimaryIndex C N
local notation "K₁" => Fintype.card (C × Fin N)

variable (A : GrowingPrimaryMenu I₁ Param n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν δ : ℝ)
local notation "ρ₁" => (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : {t : ℝ // 0 < t})
local notation "space₁" => (fun _ : C ↦ site.amplitude^((n:ℝ)*δ))
local notation "χ₁" => (fun y : (E n) ↦ A.cutoff (site.amplitude^ν • y))
variable (source : C → «ι») (center : C → (E n)) (radius : C → {t : ℝ // 0 < t}) (param : C → Θ → Param)
local notation "body₁" => (fun c : C ↦ primaryCutoffBody χ₁ (center c) (radius c))
variable (target : ∀ c, (fun c : C ↦ primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center c) (radius c)) c ⊆ (site.chart (source c)).target)
  (window : ∀ c, (site.chart (source c)).symm '' (fun c : C ↦ primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center c) (radius c)) c ⊆ site.window (source c))
local notation "D₁" => (fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) ρ₁ (target c) (window c))
variable (intensity : C → Θ → ℝ) (other : (ℕ ⊕ ℕ) → M → ℝ) (oldWave : (ℕ ⊕ ℕ) → ℝ)
local notation "G₁" => (fun c : C ↦ (FixedGaussianMaterial.family (D₁ c)).reweight (intensity c))
local notation "cells₁" => fixedLabelCells K₁
local notation "law₁" => spatialPrimaryLaw R space₁
local notation "rawField₁" => spatialPrimaryRaw R G₁
local notation "width₁" => (fun (c : C) (_ : Fin N) ↦ (radius c:ℝ)^2)
local notation "chosenWave₁" => (fun i : Fin K₁ ↦ width₁ (index₁ i).1 (index₁ i).2)
local notation "node₁" => (fun i : Fin K₁ ↦ (R (index₁ i).1).node (index₁ i).2)
local notation "letters₁" => spatialPrimaryRegister (fun i : Fin K₁ ↦ (D₁ (index₁ i).1 (node₁ i)).extension.phase) other
local notation "waves₁" => spatialPrimaryRegister chosenWave₁ oldWave
local notation "L₁" => site.withMaterialPhases letters₁ waves₁
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (u : Module.Basis (Fin n) ℝ F)
  (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (haloPrice overlapLoss atom freq : ℝ≥0)
local notation "d₁" => nativeGridFeedbackDepth n r
local notation "count₁" => primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss
local notation "win₁" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₁" => cost.withSpatialGaussian site.atlas win₁ r m count₁ atom (A.positionPrice (quarticFeedbackOrder m d₁+1)) freq
local notation "rates₁" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "P₁" => pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas win₁ r m rates₁ raw₁
local notation "τ₁" => (⟨(P₁).β+(P₁).η,add_nonneg (P₁).beta_pos.le (P₁).eta_pos.le⟩ : ℝ≥0)
variable {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts (fixedLabelCells (Fintype.card (C × Fin N))) (spatialPrimaryLaw R (fun _ : C ↦ site.amplitude^((n:ℝ)*δ))) id (spatialPrimaryRaw R (fun c : C ↦ (FixedGaussianMaterial.family ((fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : {t : ℝ // 0 < t}) (target c) (window c)) c)).reweight (intensity c))) (fun i : Fin (Fintype.card (C × Fin N)) ↦ (radius (spatialPrimaryIndex C N i).1 : ℝ)^2) (site.withMaterialPhases (spatialPrimaryRegister (fun i : Fin (Fintype.card (C × Fin N)) ↦ ((fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : {t : ℝ // 0 < t}) (target c) (window c)) (spatialPrimaryIndex C N i).1 ((fun i : Fin (Fintype.card (C × Fin N)) ↦ (R (spatialPrimaryIndex C N i).1).node (spatialPrimaryIndex C N i).2) i)).extension.phase) other) (spatialPrimaryRegister (fun i : Fin (Fintype.card (C × Fin N)) ↦ (radius (spatialPrimaryIndex C N i).1 : ℝ)^2) oldWave)) m (nativeGridFeedbackDepth n r) K₀ E₀)
variable (tag : C → Tag) (owner : Tag → «ι») (owners : ∀ c, source c = owner (tag c))
  (gridOrigin : Tag → (E n)) (mesh : Tag → {t : ℝ // 0 < t}) (latticeIndex : C → Fin n → ℤ)
  (unique : Injective fun c ↦ (tag c,latticeIndex c))
  (halo : ∀ c, ∀ y ∈ (fun c : C ↦ primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center c) (radius c)) c, ∀ i, |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) i| ≤
    (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(overlapLoss:ℝ)*((⟨((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).β+((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).η,add_nonneg ((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).beta_pos.le ((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).eta_pos.le⟩ : ℝ≥0):ℝ))))

local notation "cover₁" => spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
  intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo

variable (P : MaterialPhaseCollar site.atlas site.window)
local notation "nodes₁" => spatialMaterialSlot site D₁ R
local notation "phases₁" => spatialPrimaryRegister (fun a ↦ (nodes₁ a).collaredPhase P) other
local notation "Lᴾ" => site.withMaterialPhases phases₁ waves₁
local notation "paid₁" => spatialCollaredGaussianCosts site D₁ R P other oldWave space₁ intensity primary
local notation "Uᴾ" => ((paid₁).components cells₁ law₁ id rawField₁ chosenWave₁).selected
local notation "coverᴾ" => spatialCollaredGaussianCover site D₁ R P other oldWave space₁ intensity primary cover₁

/-- The original growing Gaussian lattice cover implements the same
slot enumeration, chart ownership and support after scalar rephasing. -/
theorem spatialGrowingCollared_slots (a : Fin K₁) :
    (coverᴾ).primary a = Sum.inl a.val ∧ (coverᴾ).source a = (nodes₁ a).source ∧
      (coverᴾ).body a = (nodes₁ a).body ∧
      (coverᴾ).countRate = (count₁).coefficient ∧ (coverᴾ).loss = @HMul.hMul ℝ≥0 ℝ≥0 ℝ≥0 inferInstance (count₁).loss τ₁ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

include owners unique halo in
/-- The actual center law and its angular nodes furnish the original
weight-one velocity on every observed point, now in the same collared
register that is differentiated in the carrier determinants. -/
theorem spatialGrowingCollared_window (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (k : ℕ)
    (grade : k ≤ quarticFeedbackOrder m d₁)
    (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (y : ℝ) (band : y = blockExponent r ∨ y = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (chart : ℝ≥0) (chartPrice :
      returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k ≤ chart)
    (i : «ι») (z : (E n)) (hz : z ∈ site.obs i) :
    let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let rate := sampledPrimarySeedRate count₁ atom (A.positionPrice (quarticFeedbackOrder m d₁+1))
      freq chart (quarticFeedbackOrder m d₁)
    (Lᴾ).observedVelocityWindow Uᴾ i k v rate ((P₁).β+(P₁).η) 0 z := by
  let src := fun a : Fin K₁ ↦ source (index₁ a).1
  let ctr := fun a : Fin K₁ ↦ center (index₁ a).1
  let rad := fun a : Fin K₁ ↦ radius (index₁ a).1
  let par := fun a : Fin K₁ ↦ param (index₁ a).1 (node₁ a)
  let coeff := fun a : Fin K₁ ↦ intensity (index₁ a).1 (node₁ a)
  exact A.window_of_cover_germs site ν hν src ctr rad par (fun a ↦ target (index₁ a).1) (fun a ↦ window (index₁ a).1)
    cells₁ law₁ id coeff phases₁ waves₁ paid₁ coverᴾ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun a z hz ↦ spatialMaterialSlot_phase_germ site D₁ R P other a z hz) (fun a ↦ spatialPrimaryRegister_hit _ _ a)
    (quarticFeedbackOrder m d₁) k grade (blockExponent r) (P₁).β (P₁).η (blockExponent_pos r).le (P₁).beta_pos.le
    (P₁).eta_pos.le (fun a ↦ x (index₁ a).1) (fun a ↦ radii _) (fun a ↦ bands _) y band (fun a ↦ members _ _)
    count₁ atom freq chart le_rfl le_rfl
    (spatialPrimary_atom_intensity R site.positive site.small hδ intensity atom intensities)
    (fun a ↦ directions _ _) chartPrice i z hz

open Coefficients Coefficients.Continuation Incidence CriticalEmbedding.Phase1
variable {T : Type*} [AddCommGroup T] [Module ℝ T]
  {H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)} {Q : PencilStressCoordinates n →ₗ[ℝ] T}

/-- Use the original spatial lattice cover and square radii, its actual
angular frequency inventory, the measured shape rows and the coarse
spectral event to build the selected carrier geometry. The two installed
bases and the source-indexed reading in the center matrix are retained. -/
theorem spatialGrowingCollared_grid_source (U₂ U₃ : Fields) (stage : Fin 3)
    (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (i : «ι») (m₀ : Fin n → ℤ)
    (atlas : 2*materialGridRadius n b ≤ site.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    (grade : ℕ) (grade₁ : 1 ≤ grade)
    (x₀ : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x₀ c)))
    (bands : ∀ c, x₀ c = blockExponent r ∨ x₀ c = blockExponent r+2*(P₁).β)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (tariff : MixedInverseRates) (kernel : MaterialGridKernelCosts) (cDet : ℝ) (detPos : 1 ≤ cDet) :
    (freq:ℝ)*(P.phaseOrderPrice grade) ≤ tariff.phase → (freq:ℝ)*(P.phaseOrderPrice grade)^2 ≤ kernel.hessian → (freq:ℝ)*(P.phaseOrderPrice grade)^(grade+1) ≤ tariff.phaseJet →
    4*(tariff.phase:ℝ)+1 ≤ kernel.angles →
    (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*(P₁).β → Real.sqrt (site.amplitude^x) ≤ (materialCenterReserve site.amplitude (P₁).detLoss cDet)) →
    ∀ (O : Set (E n)), IsOpen O → (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)) ⊆ O → O ⊆ (site.chart i).target →
    ∀ (frame : (E n) → E q →L[ℝ] E (criticalDim n)) (strength : (E n) → E q →L[ℝ] E q),
    ∀ (e : (physicalMaterialShapeRow j site.slope (site.G ∘ ((site.chart i).symm : (E n) → M)) frame strength (nativeGridCenter (o i) b m₀)).ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j (physicalMaterialShapeRow j site.slope (site.G ∘ ((site.chart i).symm : (E n) → M)) frame strength (nativeGridCenter (o i) b m₀)) β H Q),
    (∀ y ∈ (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)), (∑ k : Fin q, ‖iteratedFDeriv ℝ 1 (normalizedNormalShapeRow site.slope (site.G ∘ ((site.chart i).symm : (E n) → M))
      (physicalShapeColumns frame strength k)) y‖) ≤ kernel.rowSlope) →
    ∀ l ∈ selectedReturnWordSet (fourierCellPrimaryPalette Lᴾ Uᴾ coverᴾ i (nativeGridPaletteWindow Lᴾ o b i m₀)) (stage.val+2) (physicalGridSourceBody site.atlas site.center site.scale o b i m₀) ((Lᴾ).forcing Uᴾ U₂ U₃ stage i),
      site.amplitude^((P₁).η) ≤ cDet*|(materialCenterCoefficientMatrix j β u (physicalMaterialShapeRow j site.slope (site.G ∘ ((site.chart i).symm : (E n) → M)) frame strength (nativeGridCenter (o i) b m₀)) e rows
        (materialSignedReading l (site.amplitude^(blockExponent r)) waves₁ (spatialGaussianReceiverReading site D₁ R i (nativeGridCenter (o i) b m₀)))).det| →
      PhysicalSourceRowGeometry j site.slope (site.G ∘ ((site.chart i).symm : (E n) → M)) frame strength O (closedBall (nativeGridCenter (o i) b m₀) (materialGridRadius n b)) (Real.sqrt (site.amplitude^(materialFastestExponent l waves₁ site.amplitude (blockExponent r) (P₁).β))) ((materialCenterReserve site.amplitude (P₁).detLoss cDet)/2) grade tariff.immersion tariff.position
        (2*(tariff.shapeJet:ℝ)) tariff.rightInverse tariff.frame tariff.strength →
      Nonempty (MaterialGridCarrierSource (q := q) Lᴾ j β u tariff kernel grade i l (nativeGridCenter (o i) b m₀) (materialGridRadius n b) (materialFastestExponent l waves₁ site.amplitude (blockExponent r) (P₁).β) (materialCenterReserve site.amplitude (P₁).detLoss cDet)) := by
  have square (c : C) : (radius c:ℝ)^2 = site.amplitude^(x₀ c) := by
    rw [radii c,Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
  have two (a : Fin K₁) : ((nodes₁ a).width:ℝ)^2 = site.amplitude^(blockExponent r) ∨
      ((nodes₁ a).width:ℝ)^2 = site.amplitude^(blockExponent r+2*(P₁).β) := by
    change (radius (index₁ a).1:ℝ)^2 = _ ∨ (radius (index₁ a).1:ℝ)^2 = _
    rw [square]
    rcases bands (index₁ a).1 with h | h
    · exact Or.inl (congrArg (fun t : ℝ ↦ site.amplitude^t) h)
    · exact Or.inr (congrArg (fun t : ℝ ↦ site.amplitude^t) h)
  exact spatialGaussian_grid_center_source (H := H) (P₀ := Q) site D₁ R P other oldWave space₁ intensity primary
    cover₁ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) U₂ U₃ stage o b i m₀ atlas diam (P₁) grade grade₁
    freq (fun a ↦ directions (index₁ a).1 (index₁ a).2) two j β u tariff kernel cDet detPos

end GrowingLattice
section MaskedProjection

open CriticalEmbedding.Phase1
variable {«ι» M : Type*} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {v : ℝ // 0 < v}
variable {L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}

/-- Metric variation of the real packet after multiplication by a spatial
amplitude. The two derivatives of the amplitude are kept in this sum. -/
def FixedGaussianMaterial.maskedVariation (packet : FixedGaussianMaterial L)
    (θ : X → ℝ) (u v x : X) : ℝ :=
  let S := packet.spatialSite
  let base := L.reference ∘ (S.chart.symm : X → M)
  θ x * incrementsCoordinateMetricVariation base S.localReal x u v +
    (fderiv ℝ θ x v * inner ℝ (fderiv ℝ base x u) (S.localReal x) +
      fderiv ℝ θ x u * inner ℝ (S.localReal x) (fderiv ℝ base x v))

theorem FixedGaussianMaterial.masked_variation_eq (packet : FixedGaussianMaterial L)
    (θ : X → ℝ) (hθ : ContDiff ℝ ∞ θ) (x u v : X) (hx : x ∈ packet.chart.target) :
    incrementsCoordinateMetricVariation (L.reference ∘ (packet.chart.symm : X → M))
      (packet.masked θ hθ).spatialSite.localReal x u v =
      packet.maskedVariation θ u v x := by
  let S := packet.spatialSite
  let base := L.reference ∘ (S.chart.symm : X → M)
  let maskedField := fun y ↦ θ y • S.localReal y
  have place : (packet.masked θ hθ).spatialSite.localReal = maskedField :=
    funext fun y ↦ (packet.masked_positions θ hθ y).1
  have g : DifferentiableAt ℝ base x :=
    (((L.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn x hx).contDiffAt
      (S.chart.open_target.mem_nhds hx)).differentiableAt (by simp)
  have a := hθ.differentiable (by simp) x
  have b := S.local_smooth.1.differentiable (by simp) x
  have h := (increments_inducedMetric_hasDerivAt base S.localReal x u v g b).deriv
  have hm := (increments_inducedMetric_hasDerivAt base maskedField x u v g (a.smul b)).deriv
  change incrementsCoordinateMetricVariation base S.localReal x u v = _ at h
  change incrementsCoordinateMetricVariation base maskedField x u v = _ at hm
  have dx := (a.hasFDerivAt.smul b.hasFDerivAt).fderiv
  change fderiv ℝ maskedField x = _ at dx
  rw [place]
  change incrementsCoordinateMetricVariation base maskedField x u v =
    θ x * incrementsCoordinateMetricVariation base S.localReal x u v +
      (fderiv ℝ θ x v * inner ℝ (fderiv ℝ base x u) (S.localReal x) +
        fderiv ℝ θ x u * inner ℝ (S.localReal x) (fderiv ℝ base x v))
  rw [hm,h,dx]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem FixedGaussianMaterial.masked_sourceProjection (packet : FixedGaussianMaterial L)
    (θ : X → ℝ) (hθ : ContDiff ℝ ∞ θ) (x u v : X) (hx : x ∈ packet.chart.target) :
    (packet.masked θ hθ).spatialSite.sourceProjection L.reference L.σ u v x =
      L.σ⁻¹ * packet.maskedVariation θ u v x := by
  exact (primaryGaussianProjection_metric (packet.masked θ hθ).spatialSite L.reference
    L.smooth L.σ x u v hx).trans (congrArg (fun c : ℝ ↦ L.σ⁻¹ * c)
      (packet.masked_variation_eq θ hθ x u v hx))

/-- Local jets of the combined metric variation on the masked support
give one global row per atom, for both counting versions of the primary
cost estimate. No derivatives on an enlarged support are required. -/
theorem exists_masked_primary_rows {N : ℕ} (packet : Fin N → FixedGaussianMaterial L)
    (θ : Fin N → X → ℝ) (hθ : ∀ a, ContDiff ℝ ∞ (θ a))
    (m steps : ℕ) (buffer : Pos) (E₀ : ℝ≥0) :
    let B := fun a ↦ (packet a).masked (θ a) (hθ a)
    let scale : Pos := ⟨L.δ, Real.rpow_pos_of_pos L.positive _⟩
    let gain := fun a ↦ ((B a).width:ℝ)^2 * (((B a).width:ℝ)/buffer)^steps
    (∀ a, ∀ z ∈ (B a).body, ∀ v w : X, ∃ O : Set X, ∃ fee : ℝ,
      IsOpen O ∧ z ∈ O ∧ O ⊆ (packet a).chart.target ∧
      ForcingJet m scale O {z} ((packet a).maskedVariation (θ a) v w) fee ∧
      fee ≤ |L.σ| * gain a * ((E₀:ℝ)*‖v‖*‖w‖)) →
    ∃ row : Fin N → X → X → X → ℝ,
      (∀ a, ∀ z ∈ (B a).body, ∀ v w, (B a).spatialSite.sourceProjection L.reference L.σ v w
        =ᶠ[𝓝 z] gain a • row a v w) ∧
      (∀ a, ∀ z ∈ (B a).body, ∀ v w, ContDiffAt ℝ m (row a v w) z) ∧
      ∀ a, ∀ z ∈ (B a).body, ∀ k ≤ m, ∀ v w,
        L.δ^k * ‖iteratedFDeriv ℝ k (row a v w) z‖ ≤ (E₀:ℝ)*‖v‖*‖w‖ := by
  intro B scale gain paid
  let row (a : Fin N) (v w : X) := (gain a)⁻¹ • (B a).spatialSite.sourceProjection L.reference L.σ v w
  have nz : L.σ ≠ 0 := mul_ne_zero L.scale.property.ne' L.slope_ne
  have rows (a : Fin N) (v w : X) := normalized_primary_projection_of_local_variations
    (B a).spatialSite L.reference L.smooth L.σ nz v w steps buffer scale m (B a).body
    ((E₀:ℝ)*‖v‖*‖w‖) (mul_nonneg (mul_nonneg E₀.property (norm_nonneg _)) (norm_nonneg _)) (by
      intro z hz
      obtain ⟨O,c,op,mem,inside,jets,price⟩ := paid a z hz v w
      refine ⟨O,(B a).spatialSite.localReal,c,op,mem,inside,(fun _ _ ↦ rfl),?_,price⟩
      apply ForcingJet.congr op (singleton_subset_iff.mpr mem) jets
      intro y hy
      exact (packet a).masked_variation_eq (θ a) (hθ a) y v w (inside hy))
  choose Ω opened seen _chart identity jets using rows
  refine ⟨row,?_,?_,?_⟩
  · intro a z hz v w
    exact Filter.Eventually.of_forall fun y ↦ congrFun (identity a v w) y
  · intro a z hz v w
    exact ((jets a v w).smooth.contDiffAt ((opened a v w).mem_nhds (seen a v w hz))).of_le (by simp)
  · intro a z hz k hk v w
    exact (jets a v w).budget.2.2 k hk z hz

#print axioms FixedGaussianMaterial.masked_sourceProjection
#print axioms exists_masked_primary_rows
end MaskedProjection

end CriticalEmbedding.Convergence
end
