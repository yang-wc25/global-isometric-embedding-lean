import CriticalEmbedding.Coefficients.NativeFullOffsetRemainder
import CriticalEmbedding.Convergence.Smoothing.MixedDerivativeTransport

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section PhysicalBandGaussianPlans

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I)

/-- The original tube pays exactly the observation width and the
ratio of that width to the power cutoff. This numerical cap records
both tests, so admission of a fixed amplitude is checkable directly. -/
def powerPlanCap (tube ν:ℝ) : ℝ:=min tube (tube^((1-ν)⁻¹))

theorem powerPlanCap_iff {tube ν d:ℝ} (ht:0<tube) (hd:0<d) (hν:ν<1) :
    d≤powerPlanCap tube ν ↔ d≤tube ∧ d/d^ν≤tube := by
  let t:=1-ν
  have hp:0<t:=sub_pos.mpr hν
  have drel:d^t=d/d^ν:=by rw [show t=1-ν from rfl,Real.rpow_sub hd,Real.rpow_one]
  constructor
  · intro bound
    obtain ⟨one,two⟩:=le_min_iff.mp bound
    have ratio:=Real.rpow_le_rpow hd.le two hp.le
    rw [Real.rpow_inv_rpow ht.le hp.ne',drel] at ratio
    exact ⟨one,ratio⟩
  · rintro ⟨one,ratio⟩
    apply le_min one
    have gain:=Real.rpow_le_rpow (Real.rpow_nonneg hd.le t) (drel.trans_le ratio) (inv_nonneg.mpr hp.le)
    rwa [Real.rpow_rpow_inv hd.le hp.ne'] at gain

/-- Choose the radius of the positive-width positions on a material
tube already purchased for the original family. The mark, angles,
center domain, Jacobian, and tensor transport stay literal data of
that same family. The new cap is bought before using any positions. -/
def powerGaussianPlan (a:I) (ν:ℝ) (small:ν<1) :
    GaussianSourcePlan (G.menu a) site index (G.centers a) (G.offsets a) (fun d:ℝ=>d^ν) := by
  let T:=(G.plan a).tube
  refine {
    tube := T, cap := powerPlanCap T.cap ν, positive := lt_min T.positive
      (Real.rpow_pos_of_pos T.positive _), observeScale := min_le_left _ _, cutoffScale := ?_
  }
  intro d hd
  have positive:=Real.rpow_pos_of_pos hd.1 ν
  refine ⟨positive.ne',?_⟩
  rw [abs_of_nonneg (div_nonneg hd.1.le positive.le)]
  exact ((powerPlanCap_iff T.positive hd.1 small).mp hd.2).2

def powerGaussianFamily (ν : ℝ) (pos : 0 < ν) (small : ν < 1) :
    SpatialGaussianFamily (site := site) (i := index) A I :=
  { G with
    radius := fun _ d => d ^ ν
    plan := fun a => powerGaussianPlan G a ν small
    shrink := fun _ => gaussian_inverseRadius_tendsto
      (show Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds) pos }

variable (ν:ℝ) (pos:0<ν) (small:ν<1)
variable (pol:∀a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The original polarization identities are on the center tube and
zero-width mark. They apply directly to the chosen power schedule. -/
def powerGaussianEnergy (a:I) :
    GaussianSourcePlan.EnergyAgreement ((powerGaussianFamily G ν pos small).plan a)
      ((powerGaussianFamily G ν pos small).measureData a) :=
  ⟨(pol a).active,(pol a).leading⟩

/-- Transport the actual chosen primitive extension. This keeps its
buffer, signed density, operator, and every raw coefficient, including
values outside the physical center window used for differentiation. -/
def powerGaussianCoefficients {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) :
    (powerGaussianFamily G ν pos small).Coefficients a t where
  buffer:=E₁.buffer
  openBuffer:=E₁.openBuffer
  centers:=E₁.centers
  inside:=E₁.inside
  placed:=E₁.placed
  raw:=E₁.raw
  smooth:=E₁.smooth
  marks:=E₁.marks
  density:=E₁.density
  smoothDensity:=E₁.smoothDensity
  certified:=E₁.certified
  compactCenters:=E₁.compactCenters
  compact:=E₁.compact
  contains:=E₁.contains
  definite:=E₁.definite

theorem powerGaussian_resolved (a:I) :
    ((powerGaussianFamily G ν pos small).mother (powerGaussianEnergy G ν pos small pol) a).resolved =
      (G.mother pol a).resolved := rfl

/-- Both tables have the same Taylor *operator* in every grade even
though their true positive-width positions use different cutoffs. -/
theorem powerGaussian_table_operator :
    ((powerGaussianFamily G ν pos small).table (powerGaussianEnergy G ν pos small pol)).operator=(G.table pol).operator := by
  funext k t z
  unfold MaterialPrimaryTable.operator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have same :
      (((powerGaussianFamily G ν pos small).table (powerGaussianEnergy G ν pos small pol)).source z i j).toTaylor =
        ((G.table pol).source z i j).toTaylor := rfl
  rw [same]

theorem powerGaussian_position_row {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t)
    (slot:(Model×Model)⊕Option Model) (θ:Kθ) (s:ℝ) (x y:Model) :
    translatedPacketSlot (originalPositionMenu (powerGaussianFamily G ν pos small) a (powerGaussianCoefficients G ν pos small E₁))
      slot ((θ.val,(s,x)),y) =
    translatedPacketSlot (originalPositionMenu G a E₁) slot ((θ.val,(s,x)),y) := by
  cases slot <;> rfl

theorem physical_band_radius {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    0<2*P.β/x ∧ 2*P.β/x<1 ∧ ∀ h₀:ℝ,0<h₀ →
      (Real.sqrt (h₀^x))^(2*P.β/x)=h₀^P.β ∧
      Real.sqrt (h₀^x)/(Real.sqrt (h₀^x))^(2*P.β/x)=h₀^(x/2-P.β) := by
  have gap:=P.growing_radius_exponent band
  have hx:0<x:=by linarith only [gap,P.beta_pos]
  refine ⟨div_pos (mul_pos (by norm_num) P.beta_pos) hx,(div_lt_iff₀ hx).mpr (by linarith),?_⟩
  intro h₀ hh
  have radius : (Real.sqrt (h₀^x))^(2*P.β/x)=h₀^P.β := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    field_simp [hx.ne']
    <;> ring
  exact ⟨radius,by rw [radius]; exact P.growing_radius_identity hh⟩

/-- The support of the true power cutoff is contained in the elected
source chart and its physical window at every admitted band width. -/
theorem physical_band_cutoff_fits {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (a:I) {h₀:ℝ} (hh:0<h₀) :
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d₀:{s:ℝ // 0<s}:=⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    ∀z∈(Q.plan a).tube.centerWindow, (d₀:ℝ)∈Ioc (0:ℝ) (Q.plan a).cap →
      let K:=primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((h₀^P.β)•y)) z d₀
      K⊆(site.chart index).target ∧ (site.chart index).symm '' K⊆site.window index := by
  intro Q d₀ z hz hd K
  have hmatches : (Q.radius a d₀)=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have s:=(Q.plan a).cutoffScale _ hd
  rw [hmatches] at s
  have full : K⊆CenteredGaussianMenu.sourceInterior site index :=
    (Q.plan a).tube.cutoff_body (G.menu a).cutoff subset_union_left z hz d₀ s.1 s.2
  exact ⟨fun v hv=>(interior_subset (full hv)).1,by rintro _ ⟨v,hv,rfl⟩; exact (interior_subset (full hv)).2⟩

/-- The quantity handed to the native growing-material constructor is
exactly the preselected h^β for the given band. The reference family
provides the stationary input, while this plan supplies both actual
positive-width fields, with its own cap and center window. -/
theorem physical_band_growing_material {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) {h₀:ℝ} (hh:0<h₀) :
    let exponent:=2*P.β/x
    let Q:=powerGaussianFamily G exponent (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d₀:{s:ℝ // 0<s}:=⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    let r₀:{s:ℝ // 0<s}:=⟨h₀^P.β,Real.rpow_pos_of_pos hh _⟩
    ∀(z:Model) (hd:(d₀:ℝ)∈Ioc (0:ℝ) (Q.plan a).cap) (hz:z∈(Q.plan a).tube.centerWindow)
      (hbuf:((d₀:ℝ),z)∈E₁.buffer) (θ:Kθ)
      (fit:primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((r₀:ℝ)•y)) z d₀⊆(site.chart index).target)
      (win:(site.chart index).symm '' primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((r₀:ℝ)•y)) z d₀⊆site.window index),
      growingPrimary_material (E₁.raw (θ.val,((d₀:ℝ),z))) (G.menu a).cutoff (G.menu a).compactCutoff
        (G.menu a).regularCutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi site index
        z d₀ r₀ fit win = (Q.plan a).selected d₀ hd z hz θ := by
  intro exponent Q d₀ r₀ z hd hz hbuf θ fit win
  let E' := powerGaussianCoefficients G exponent (physical_band_radius P band).1
    (physical_band_radius P band).2.1 E₁
  exact Q.growingMaterial_eq_selected E' hd hz hbuf θ r₀
    ((physical_band_radius P band).2.2 h₀ hh).1.symm fit win

/-- Quantitative all-offset remainder at the actual spatial band width.
The cutoff argument is literally h^β in the new family. Its zeroth
material data, hence the Taylor coefficients on the right, are the
original full resolved readings. -/
theorem physical_band_integrated_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r)
    (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
      ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀z∈closedBall c (r/2),
        let d₀:=Real.sqrt (h₀^x)
        Integrable (movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) z) ∧
        ‖(∫y:Model,movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) z y)-
          ∑j∈Finset.range (q+1),d₀^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖
            ≤ B*h₀^(x*(q+1:ℕ)/2) := by
  intro ν Q E'
  have posν:0<ν:=(physical_band_radius P band).1
  have hiν:ν<1:=(physical_band_radius P band).2.1
  obtain ⟨u,hu,_,buffer,priced⟩:=power_integrated_spatial_remainder Q ν posν hiν a E' c hr inside
  let η:=min u (Q.plan a).cap
  refine ⟨η,lt_min hu (Q.plan a).positive,min_le_right _ _,
    fun d hd z hz=>buffer d (hd.trans (min_le_left _ _)) z hz,?_⟩
  intro test slot q
  obtain ⟨B,hB,fee⟩:=priced test slot q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below z hz d₀
  have hd: d₀∈Ioc (0:ℝ) u:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),below.trans (min_le_left _ _)⟩
  obtain ⟨ic,_,bound⟩:=fee d₀ hd z hz
  have hmatches : d₀^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  rw [hmatches] at ic bound
  have same (y:Model) : movingAngularSlot Q a E' slot z y=movingAngularSlot G a E₁ slot z y := by
    funext d
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν hiν E₁ slot θ d (z-d•y) y
  simp_rw [same] at bound
  have power : d₀^(q+1)=h₀^(x*(q+1:ℕ)/2) := by
    dsimp [d₀]
    rw [←Real.rpow_natCast _ (q+1),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  rw [power] at bound
  exact ⟨ic,bound⟩

end PhysicalBandGaussianPlans

section ReachedBandPositions

open _root_.CriticalEmbedding.Endpoint GaussianPrimary MeasureTheory Metric IsManifold CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- A physical band uses its prescribed cutoff h^β and the single
global target history with the previously fixed scalar C. The two
global positions and their Hermitian tensor are those of this band's
actual plan. Its cap and the positivity cap are intersected before
testing the already given physical scale. -/
theorem ReachedGaussianPartition.sharedTargets_band_positions
    (order p:ℕ) (C:ℝ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {s:ℝ}
    (band:s=blockExponent stage ∨ s=blockExponent stage+2*P.β) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    let ν:=2*P.β/s
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) ν (physical_band_radius P band).1
      (physical_band_radius P band).2.1
    (∀i a (z:(N i).domain),z.val∈K i →
      0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i,((Q i).table (powerGaussianEnergy (G i) ν (physical_band_radius P band).1
      (physical_band_radius P band).2.1 (E₀.energy R order i))).operator=(E₀.table R order i).operator) ∧
    ∃η>0,η≤1 ∧ (∀ i a, η≤((Q i).plan a).cap) ∧
      ∀ h₀:ℝ,0<h₀→Real.sqrt (h₀^s)≤η →
      ∀ (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (x:(N i).domain),x.val∈K i →
      let d₀:=Real.sqrt (h₀^s)
      let μ₀:=∑k:Fin (p+1),d₀^k.val*(stages k.val).intensities R E₀ k.val C i x
        ((G i).labels x a).1 ((G i).labels x a).2
      let e:=site.chart (owner i.val)
      let plan:=(Q i).plan a
      let V:=plan.family d₀ x.val
      let α:=E₀.amplitude R i
      let pair:=(materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight (fun _=>μ₀)
      0<μ₀ ∧ (Q i).radius a d₀=h₀^P.β ∧ d₀/(Q i).radius a d₀=h₀^(s/2-P.β) ∧
      ∀θ y u v,let z:=x.val+d₀•y
        let m:=((G i).menu a).mark θ (d₀,x.val)
        let c:=m.chartAmplitude ((G i).menu a).cutoff ((G i).menu a).coordinate
          ((G i).menu a).grade ((G i).menu a).multi true
        z∈e.target →
        pair.realPosition θ (e.symm z)=Real.sqrt μ₀ • (α (e.symm z) • V.realPosition θ (e.symm z)) ∧
        pair.imagPosition θ (e.symm z)=Real.sqrt μ₀ • (α (e.symm z) • V.imagPosition θ (e.symm z)) ∧
        pair.chartMean e θ z u v=μ₀*spatialAmplitudeKernel m.frequency
          (c false (h₀^P.β)) (c true (h₀^P.β)) d₀ y (α (e.symm z)) (fderiv ℝ (α∘(e.symm:Model→M)) z) u v := by
  classical
  intro N G stages K ν Q leading
  refine ⟨fun i=>powerGaussian_table_operator (G i) ν (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (E₀.energy R order i),?_⟩
  obtain ⟨u,hu,one,_,density⟩:=E₀.sharedTargets_positive_of_initial R order C leading p
  have small : ∀ᶠ d in 𝓝[>] (0:ℝ),∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,d<((Q i).plan a).cap :=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>
      (eventually_lt_nhds ((Q i).plan a).positive).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ),0<d := self_mem_nhdsWithin
  obtain ⟨u',hu',prices⟩:=(pos.and small).exists
  let η:=min u u'
  have cap (i:↥E₀.labels) (a:Fin (R i.val).packet.count) : η≤((Q i).plan a).cap :=
    (min_le_right _ _).trans (prices i a).le
  refine ⟨η,lt_min hu hu',(min_le_left _ _).trans one,cap,?_⟩
  intro h₀ hh below i a x hx d₀ μ₀ e plan V α pair
  have dd : 0<d₀:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have paid : d₀∈Ioc (0:ℝ) plan.cap:=⟨dd,below.trans (cap i a)⟩
  have occupied : x.val∈plan.tube.centerWindow:=plan.tube.centers (subset_closure x.property)
  have positive : 0<μ₀:=density d₀ ⟨dd.le,below.trans (min_le_left _ _)⟩ i a x hx
  have hmatches:=(physical_band_radius P band).2.2 h₀ hh
  refine ⟨positive,hmatches.1,hmatches.2,?_⟩
  intro θ y u v z m c hit
  refine ⟨rfl,rfl,?_⟩
  letI : CompactSpace (R i.val).packet.commonBody :=
    isCompact_iff_compactSpace.mp (materialProductBody_compact (R i.val).packet.arity _ (R i.val).compact)
  let masked:=materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1
  have law₀:=masked.chartMean_reweight (fun _=>μ₀) (fun _=>positive.le) e θ z
  change pair.chartMean e θ z u v=μ₀*_
  rw [law₀]
  apply congrArg (μ₀*·)
  have native:=materialAmplitudePrimary_gaussian plan α ((E₀.amplitude_data R).1 i).1 paid occupied θ y u v hit
  change masked.chartMean e θ z u v=spatialAmplitudeKernel m.frequency
    (c false ((Q i).radius a d₀)) (c true ((Q i).radius a d₀)) d₀ y (α (e.symm z)) _ u v at native
  rw [show (Q i).radius a d₀=h₀^P.β from hmatches.1] at native
  exact native

end ReachedBandPositions

section MixedCutoffDerivativeBounds

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The whole ambient derivative is restricted to constant inverse
radius by one affine inclusion of norm at most one. -/
private theorem power_cut_gram_mixed (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1 → menu.cutoff y=1) (u v:Model) (order q:ℕ) :
    ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (packetCutGram menu u v (d^ν)-menu.fullSlot u v) (p,y)‖
        ≤ d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  let H:=fun w:(ℝ×P)×Model=>(menu.mark w.1.2).windowDifference menu.cutoff menu.coordinate
    menu.grade menu.powers u v w.1.1 w.2
  let L:P×Model→L[ℝ](ℝ×P)×Model:=
    ((0:P×Model→L[ℝ]ℝ).prod (ContinuousLinearMap.fst ℝ P Model)).prod (ContinuousLinearMap.snd ℝ P Model)
  have nL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((0:ℝ),x.1),x.2)‖≤1*‖x‖
    simp [Prod.norm_def]
  have eq (ρ:ℝ) (x:P×Model) : (((ρ,(0:P)),(0:Model))+L x)=((ρ,x.1),x.2) := by simp [L]
  have diff (ρ:ℝ) :
      (fun x:P×Model=>H (((ρ,(0:P)),(0:Model))+L x))=packetCutGram menu u v ρ-menu.fullSlot u v := by
    funext x
    rw [eq]
    have hρ (b : Bool) : (menu.mark x.1).chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true b ρ =
        fun t => relativeFactor (fun t => ((menu.mark x.1).damping t) t) t •
          menu.cutoff (ρ • t) • (menu.mark x.1).chirped menu.coordinate menu.grade menu.powers b t := by
      funext t; rfl
    have h0 (b : Bool) : (menu.mark x.1).chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true b 0 =
        fun t => relativeFactor (fun t => ((menu.mark x.1).damping t) t) t •
          (menu.mark x.1).chirped menu.coordinate menu.grade menu.powers b t := by
      funext t
      simp [PolynomialMark.chartAmplitude, flat 0 (by simp)]
    simp only [H, PolynomialMark.windowDifference, GrowingPrimaryMenu.fullSlot, packetCutGram,
      PolynomialMark.cutSlot, Pi.sub_apply, hρ, h0, mul_sub]
  obtain ⟨B,hB,_,⟨f,sf,equal⟩,_,bound⟩ := finite_polynomial_growing_tail menu.mark menu.smoothMark menu.cutoff
    menu.compactCutoff menu.smoothCutoff flat menu.coordinate menu.grade menu.powers u v
    menu.parameters menu.compactParameters menu.positive menu.coercive order (gaussianEscapeOrder ν q)
  refine ⟨B,hB,?_⟩
  intro d hd p hp y j hj
  let ρ:=d^ν
  let base:=( (ρ,(0:P)),(0:Model))
  let hit:=((ρ,p),y)
  have loc : H=ᶠ[𝓝 hit] f:=equal ρ p hp y
  have atPoint : base+L (p,y)=hit:=eq _ _
  have «near» : (fun x:P×Model=>H (base+L x))=ᶠ[𝓝 (p,y)] (fun x=>f (base+L x)) := by
    have h: Tendsto (fun x:P×Model=>base+L x) (𝓝 (p,y)) (𝓝 hit):=
      atPoint ▸ (continuous_const.add L.continuous).continuousAt.tendsto
    exact loc.comp_tendsto h
  rw [←diff ρ,(«near».iteratedFDeriv ℝ j).eq_of_nhds]
  apply (material_affine_slice_bound f sf base L nL _ j).trans
  rw [atPoint,←(loc.iteratedFDeriv ℝ j).eq_of_nhds]
  have b:=bound (h:=d) (ν:=ν) hd hν.le p hp y j hj
  exact b.trans (mul_le_mul_of_nonneg_right (radius_power_gain hν hd q) (by positivity))

/-- Full joint angle/width/center/offset derivatives of the cutoff
error have arbitrary gain. For the mixed position slot the proof
takes one more joint derivative of the actual synthetic mass row. -/
theorem power_cut_packet_mixed (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1 → menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) :
    ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) (p,y)‖
        ≤ d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  cases slot with
  | inl uv => exact power_cut_gram_mixed ν hν menu flat uv.1 uv.2 order q
  | inr dir =>
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    let M₀:=positionMassMenu menu ξ
    have one:ξ w=1:=by simp [w,ξ,Module.Basis.coord_apply]
    have full : M₀.fullSlot w w=positionMassDensity menu:=mass_slot menu ξ w one
    have cut (s:ℝ):packetCutGram M₀ w w s=packetCutMass menu s:=gram_cut_mass menu test s
    cases dir with
    | none =>
      change ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j (packetCutMass menu (d^ν)-positionMassDensity menu) (p,y)‖≤_
      simp_rw [←cut,←full]
      exact power_cut_gram_mixed ν hν M₀ flat w w order q
    | some u =>
      obtain ⟨B,hB,bd⟩:=power_cut_gram_mixed ν hν M₀ flat w w (order+1) q
      let V:P×Model:=(0,u)
      refine ⟨(1+‖V‖)*B,mul_pos (by positivity) hB,?_⟩
      intro d hd p hp y j hj
      let A₀:=packetCutGram M₀ w w (d^ν)
      let B₀:=M₀.fullSlot w w
      let H₀:=A₀-B₀
      have sa:ContDiff ℝ ∞ A₀:=packetCutGram_regular _ _ _ _
      have sb:ContDiff ℝ ∞ B₀:=M₀.fullSlot_smooth w w
      have sf:ContDiff ℝ ∞ H₀:=sa.sub sb
      have eq : cutTranslatedPacketSlot menu (.inr (some u)) (d^ν)-translatedPacketSlot menu (.inr (some u))=
          fun x=>(fderiv ℝ H₀ x) V := by
        funext x
        change (fderiv ℝ (packetCutMass menu (d^ν)) x) V-(fderiv ℝ (positionMassDensity menu) x) V=_
        rw [←cut,←full,show fderiv ℝ H₀ x=fderiv ℝ A₀ x-fderiv ℝ B₀ x from
          fderiv_sub (sa.differentiable (by simp) x) (sb.differentiable (by simp) x)]
        rfl
      have atp:ContDiffAt ℝ j (fderiv ℝ H₀) (p,y):=
        ((sf.fderiv_right (m:=∞) (by simp)).contDiffAt).of_le (by simp)
      rw [eq]
      apply (norm_iteratedFDeriv_clm_apply_const (c:=V) atp le_rfl).trans
      rw [norm_iteratedFDeriv_fderiv]
      have m:=mul_le_mul_of_nonneg_left (bd d hd p hp y (j+1) (by omega)) (norm_nonneg V)
      have hf : M₀.dampingFloor = menu.dampingFloor := rfl
      rw [hf] at m
      apply m.trans
      have hd0 : 0 < d := hd.1
      have pos : 0≤d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)):=by positivity
      change ‖V‖*(d^q*(B*_))≤d^q*((1+‖V‖)*B*_)
      nlinarith only [pos]

end MixedCutoffDerivativeBounds

section FixedGaussianPrice

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence Metric
open scoped NativeRadialOperators

/-- All marks in the compact physical parameter set share one
prefactor for the uncut spatial reader and the full growing-cut error.
The offset and the positive width are quantified after that prefactor. -/
theorem ground_parameter_slot_prices (rate cap:ℝ) (positive:0<rate)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) :
    let menu:=groundParameterMenu n rate cap positive
    ∃B>0,∀ p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,
        ‖iteratedFDeriv ℝ j (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) (p,y)‖≤
          d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro menu
  have flat:=groundParameterMenu_plateau (n:=n) rate cap positive
  have unc:∃A>0,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖≤A*Real.exp (-(rate/2)*‖y‖^2):=by
    cases slot with
    | inl uv => exact menu.fullSlot_mixed_price flat uv.1 uv.2 order
    | inr dir => exact (positionMassRead_price menu flat test dir order).2
  obtain ⟨A,hA,full⟩:=unc
  obtain ⟨B,hB,cut⟩:=power_cut_packet_mixed ν posν menu flat test slot order q
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro p hp y j hj
  refine ⟨(full p hp y j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),?_⟩
  intro d hd
  exact (cut d hd p hp y j hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (pow_nonneg hd.1.le _))

/-- The constant depends only on the ambient dimensions, the common
quadratic floor and value bound, the band, and the requested orders. -/
def groundParameterPrice (rate cap:ℝ) (positive:0<rate) (ν:ℝ) (posν:0<ν)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) : ℝ :=
  (ground_parameter_slot_prices rate cap positive ν posν test slot order q).choose

end FixedGaussianPrice






section ScalarSheetPrices
open _root_.CriticalEmbedding.Endpoint Metric CriticalEmbedding.Convergence Convergence.Smoothing Correction.Phase1
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m₀:ℕ}

/-- Columns, coordinate read, partition mask, and guard of each elected label. -/
abbrev MaterialSelectorHost (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n m:ℕ) :=
  Fin m→(Fin m→V)×((V→L[ℝ]CriticalEmbedding.E n)×(ℝ×ℝ))

def sheetVector (a:Fin m₀) (p:MaterialSelectorHost V n m₀) (j:Fin m₀) : Model :=
  (p a).2.1 ((p a).1 j)

private theorem sheetVector_smooth (a j:Fin m₀) :
    ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>sheetVector a p j) := by
  have read:ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>(p a).2.1):=by fun_prop
  have col:ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>(p a).1 j):=by fun_prop
  exact read.clm_apply col

private def sheetSigned (a:Fin m₀) : Set (MaterialSelectorHost V n m₀) :=
  {p | ∀u:Model,u≠0→∃j,0< inner ℝ (sheetVector a p j) u}

private theorem isOpen_of_nhds_subset {H : Type*} [NormedAddCommGroup H] {s : Set H}
    (h : ∀ p ∈ s, ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ s) : IsOpen s :=
  isOpen_iff_mem_nhds.mpr fun p hp => by
    obtain ⟨W, op, here, sub⟩ := h p hp
    exact Filter.mem_of_superset (op.mem_nhds here) sub

private theorem sheetSigned_open (a:Fin m₀) :
    @IsOpen (MaterialSelectorHost V n m₀) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (sheetSigned (n:=n) (V:=V) a) := by
  letI : Nonempty (Fin m₀):=⟨a⟩
  refine isOpen_of_nhds_subset fun p hp => ?_
  obtain ⟨W,op,here,_,_,_,_,_,signed⟩:=exists_nativeMean_signed_window univ isOpen_univ
    (sheetVector (n:=n) (V:=V) a) (fun j=>(sheetVector_smooth a j).contDiffOn)
    p (mem_univ p) hp
  exact ⟨W,op,here,fun z hz=>signed z hz⟩

def materialSelectorBody (a:Fin m₀) (M₀ γ:ℝ) : Set (MaterialSelectorHost V n m₀) :=
  {p | ‖p‖≤M₀ ∧ ∀u:Model,‖u‖=1→∃j,γ≤ inner ℝ (sheetVector a p j) u}

private theorem materialSelectorBody_compact (a:Fin m₀) (M₀ γ:ℝ) :
    IsCompact (materialSelectorBody (n:=n) (V:=V) a M₀ γ) := by
  classical
  let margins:Set (MaterialSelectorHost V n m₀):=
    ⋂u:{w:Model//‖w‖=1},⋃j:Fin m₀,{p | γ≤ inner ℝ (sheetVector a p j) u.val}
  have closed:IsClosed margins:=isClosed_iInter fun u=>isClosed_iUnion_of_finite fun j=>
    isClosed_le continuous_const ((sheetVector_smooth a j).continuous.inner continuous_const)
  have same:materialSelectorBody a M₀ γ=closedBall (0:MaterialSelectorHost V n m₀) M₀∩margins:=by
    ext p
    simp only [materialSelectorBody,margins,mem_setOf_eq,mem_inter_iff,mem_closedBall,
      dist_zero_right,mem_iInter,mem_iUnion,Subtype.forall]
  rw [same]
  exact (isCompact_closedBall _ _).inter_right closed

private theorem materialSelectorBody_signed (a:Fin m₀) (M₀ γ:ℝ) (pos:0<γ) :
    materialSelectorBody (n:=n) (V:=V) a M₀ γ⊆sheetSigned a := by
  intro p hp u hu
  have h:0<‖u‖:=norm_pos_iff.mpr hu
  have unit:‖‖u‖⁻¹ • u‖=1:=by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),h.ne']
  obtain ⟨j,hj⟩:=hp.2 _ unit
  have hit:0<‖u‖⁻¹*inner ℝ (sheetVector a p j) u:=by
    simpa only [real_inner_smul_right] using pos.trans_le hj
  by_contra! no
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h).le (no j))) hit

/-- Linear evaluation on the leading scalar and the target covector
gives precisely the weight of this individual source in the mean equation. -/
def materialSheetReader (a:Fin m₀) (p:MaterialSelectorHost V n m₀) : ℝ×V→L[ℝ]ℝ :=
  (nativeMeanOffset (sheetVector a) (fun w=>(w a).2.2.2) a p) • ContinuousLinearMap.fst ℝ ℝ V +
  (nativeMeanResponse (sheetVector a) (fun w=>(w a).2.2.1) (fun w=>(w a).2.1) a p).comp
    (ContinuousLinearMap.snd ℝ ℝ V)

private theorem materialSheetReader_smooth (a:Fin m₀) :
    ContDiffOn ℝ ∞ (materialSheetReader (V:=V) (n:=n) a) (sheetSigned a) := by
  letI : Nonempty (Fin m₀):=⟨a⟩
  have op:=sheetSigned_open (V:=V) (n:=n) a
  have sign:∀ z∈sheetSigned (V:=V) (n:=n) a,∀u:Model,u≠0→∃j,0< inner ℝ (sheetVector a z j) u:=
    fun _ hz=>hz
  have reg:=fun j=>((sheetVector_smooth (V:=V) (n:=n) a j).contDiffOn : ContDiffOn ℝ ∞ _ (sheetSigned a))
  have off:=nativeMeanOffset_smoothOn _ op _ (fun w=>(w a).2.2.2) reg (by fun_prop) sign a
  have res:=nativeMeanResponse_smoothOn _ op _ (fun w=>(w a).2.2.1) (fun w=>(w a).2.1)
    reg (by fun_prop) (by fun_prop) sign a
  exact (off.smul contDiffOn_const).add (res.clm_comp contDiffOn_const)

theorem exists_material_sheet_jet_fee (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n m:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) :
    ∃A>0,∀a:Fin m,∀k≤J,∀p∈materialSelectorBody (V:=V) (n:=n) a M₀ γ,
       ‖iteratedFDeriv ℝ k (materialSheetReader a) p‖≤A := by
  obtain ⟨A,non,price⟩:=exists_compact_coefficient_jet_price
    (fun a:Fin m=>materialSelectorBody (V:=V) (n:=n) a M₀ γ)
    (fun a=>materialSelectorBody_compact a M₀ γ) (fun a=>materialSheetReader a)
    (fun a p hp=>(materialSheetReader_smooth a).contDiffAt
      ((sheetSigned_open a).mem_nhds (materialSelectorBody_signed a M₀ γ positive hp))) 0 J
  refine ⟨A+1,by linarith,?_⟩
  intro a k hk p hp
  have bound:‖iteratedFDeriv ℝ k (materialSheetReader a) p‖≤A:=by
    simpa only [Nat.add_zero] using price a k hk p hp
  exact bound.trans (by linarith)

def materialSheetJetFee (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n m:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) : ℝ :=
  (exists_material_sheet_jet_fee V n m M₀ γ positive J).choose

private theorem weighted_jet_comp_apply_aux
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set H} {U Z : Set Model} (openO : IsOpen O) (openU : IsOpen U) (inside : Z ⊆ U)
    (reader : H → (ℝ × W →L[ℝ] ℝ)) (sReader : ContDiffOn ℝ ∞ reader O)
    (raw : Model → H) (sRaw : ContDiffOn ℝ ∞ raw U) (into : MapsTo raw U O)
    (v : {s : ℝ // 0 < s}) (J : ℕ) (A slow targetFee base : ℝ)
    (hA : 0 ≤ A) (one : 1 ≤ slow)
    (outer : ∀ j ≤ J, ∀ x ∈ Z, ‖iteratedFDeriv ℝ j reader (raw x)‖ ≤ A)
    (rawFee : WeightedJetBound J v Z raw slow)
    (target : Model → W) (smooth : ContDiffOn ℝ ∞ target U)
    (paid : WeightedJetBound J v Z target targetFee) :
    WeightedJetBound J v Z (fun z => reader (raw z) (base, target z))
      (2^J * ((J.factorial : ℝ) * A * slow^J) * max ‖base‖ targetFee) := by
  have slowNN : 0 ≤ slow := zero_le_one.trans one
  have rd : WeightedJetBound J v Z (reader ∘ raw) ((J.factorial : ℝ) * A * slow^J) := by
    refine ⟨by positivity, ?_⟩
    intro k hk x hx
    exact ground_composite_jet_on reader raw x J k hk openO openU (inside hx) into
      sReader sRaw v.property one
      (fun j hj => outer j (hj.trans hk) x hx)
      (fun j _ hj => rawFee.2 j (hj.trans hk) x hx)
  exact weighted_jet_apply (reader ∘ raw) (fun z => (base, target z)) openU
    (sReader.comp sRaw into) (contDiffOn_const.prodMk smooth) inside v J rd
    (weighted_jet_pair (fun _ : Model => base) target openU contDiffOn_const smooth inside v J
      (weighted_jet_constant base Z v J) paid)

/-- A single early compact configuration price pays each scalar source.
The later target enters linearly, including at positive grades where the
leading scalar is zero. -/
theorem material_sheet_weight_jets (a:Fin m₀) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ)
    {U Z:Set Model} (op:IsOpen U) (inside:Z⊆U) (raw:Model→MaterialSelectorHost V n m₀)
    (regular:ContDiffOn ℝ ∞ raw U) (body:MapsTo raw U (materialSelectorBody a M₀ γ))
    (v:{s:ℝ//0<s}) (slow targetFee base:ℝ) (one:1≤slow)
    (rawFee:WeightedJetBound J v Z raw slow)
    (target:Model→V) (smooth:ContDiffOn ℝ ∞ target U)
    (paid:WeightedJetBound J v Z target targetFee) :
    WeightedJetBound J v Z (fun z=>materialSheetReader a (raw z) (base,target z))
      (2^J*((J.factorial:ℝ)*materialSheetJetFee V n m₀ M₀ γ positive J*slow^J)*
       max ‖base‖ targetFee) := by
  have price := (exists_material_sheet_jet_fee V n m₀ M₀ γ positive J).choose_spec
  have into : MapsTo raw U (sheetSigned a) := fun z hz => materialSelectorBody_signed a M₀ γ positive (body hz)
  exact weighted_jet_comp_apply_aux (sheetSigned_open a) op inside (materialSheetReader a)
    (materialSheetReader_smooth a) raw regular into v J
    (materialSheetJetFee V n m₀ M₀ γ positive J) slow targetFee base price.1.le one
    (fun j hj x hx => price.2 a j hj _ (body (inside hx))) rawFee target smooth paid


/-- The finite early label bound pays every active subset, even though
the chosen subset and its enumeration first appear in the reached room. -/
def materialSheetPrice (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n maxCount:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) : ℝ :=
  ∑m∈Finset.range (maxCount+1),materialSheetJetFee V n m M₀ γ positive J

theorem materialSheetJetFee_le (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n maxCount m:ℕ) (hm:m≤maxCount) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) :
    materialSheetJetFee V n m M₀ γ positive J≤materialSheetPrice V n maxCount M₀ γ positive J := by
  exact Finset.single_le_sum
    (f:=fun k=>materialSheetJetFee V n k M₀ γ positive J)
    (fun k _=>(exists_material_sheet_jet_fee V n k M₀ γ positive J).choose_spec.1.le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- Apply a common kernel-coordinate change to the reader of each
original sheet. The covectors, mask, guard and enumeration stay fixed. -/
def materialReaderCoordinates (A:Model≃L[ℝ]Model) (p:MaterialSelectorHost V n m₀) :
    MaterialSelectorHost V n m₀ :=
  fun a=>((p a).1,A.toContinuousLinearMap.comp (p a).2.1,(p a).2.2)

end ScalarSheetPrices

section FixedGaussianPriceTail

open _root_.CriticalEmbedding.Endpoint GaussianPrimary CriticalEmbedding.Convergence Metric
open scoped NativeRadialOperators

/-- Pull both the uncut tensor and its growing-cut remainder through
one joint parameter map at the original offset. Only positive-order
derivatives of the map enter the prefactor. Its output norm and
quadratic damping decide membership in the preselected compact set. -/
theorem ground_parameter_price_comp {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rate cap:ℝ) (positive:0<rate) (ν:ℝ) (posν:0<ν)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (pull:X→GroundParameterSpace n×Model) (smooth:ContDiff ℝ ∞ pull)
    (x:X) (v L:ℝ) (hv:0<v) (one:1≤L)
    (member:(pull x).1∈(groundParameterMenu n rate cap positive).parameters)
    (jets:∀j,1≤j → j≤N → v^j*‖iteratedFDeriv ℝ j pull x‖≤L) :
    let menu:=groundParameterMenu n rate cap positive
    let B:=(N.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N q*L^N
    ∀k≤N,v^k*‖iteratedFDeriv ℝ k ((translatedPacketSlot menu slot) ∘ pull) x‖≤
        B*Real.exp (-(rate/2)*‖(pull x).2‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,v^k*‖iteratedFDeriv ℝ k
        ((cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) ∘ pull) x‖≤
        d^q*(B*Real.exp (-(rate/2)*‖(pull x).2‖^2)) := by
  intro menu B k hk
  have w:=(ground_parameter_slot_prices rate cap positive ν posν test slot N q).choose_spec.2
    (pull x).1 member (pull x).2
  have flat:=groundParameterMenu_plateau (n:=n) rate cap positive
  have full:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    cases slot with
    | inl uv=>exact menu.fullSlot_smooth uv.1 uv.2
    | inr dir=>exact (positionMassRead_price menu flat test dir N).1
  have innerB:=fun j h hj=>jets j h (le_trans hj hk)
  constructor
  · have est:=ground_composite_jet _ pull x N k hk full smooth hv one
      (fun j hj=>(w j (hj.trans hk)).1) innerB
    exact est.trans_eq (by dsimp [B,groundParameterPrice];ring)
  · intro d hd
    have cut:ContDiff ℝ ∞ (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot):=
      (cutTranslatedPacketSlot_regular menu test slot (d^ν)).sub full
    have est:=ground_composite_jet _ pull x N k hk cut smooth hv one
      (fun j hj=>(w j (hj.trans hk)).2 d hd) innerB
    exact est.trans_eq (by dsimp [B,groundParameterPrice];ring)

/-- Coordinates of an actual signed mark in the fixed parameter set.
The normalizing factor acts only on the scalar weight. -/
def normalizedGroundParameter (gain:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n)) : GroundParameterSpace n :=
  ((mark.width,mark.weight/gain),mark.frequency,mark.damping,mark.chirp,mark.realCoeff 0,mark.imagCoeff 0)

theorem normalizedGroundParameter_mark (gain:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n)) :
    parameterMark (normalizedGroundParameter gain mark)={mark with weight:=mark.weight/gain} := by
  have re:(fun _:Fin 1=>mark.realCoeff 0)=mark.realCoeff:=by
    funext j
    rw [Subsingleton.elim j 0]
  have im:(fun _:Fin 1=>mark.imagCoeff 0)=mark.imagCoeff:=by
    funext j
    rw [Subsingleton.elim j 0]
  cases mark
  dsimp only [normalizedGroundParameter,parameterMark] at re im ⊢
  rw [re,im]

theorem normalizedGroundParameter_mem (gain rate cap:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n))
    (positive:0<gain) (w:|mark.width|≤1) (density:|mark.weight|≤gain)
    (value:‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤cap)
    (floor:∀y:Model,rate*‖y‖^2≤mark.damping y y) :
    normalizedGroundParameter gain mark∈groundParameterBody n rate cap := by
  refine ⟨?_,Set.mem_iInter.mpr floor⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have h:|mark.weight/gain|≤1:=by
    rw [abs_div,abs_of_pos positive,div_le_one positive]
    exact density
  change max (max ‖mark.width‖ ‖mark.weight/gain‖) _≤max 1 cap
  exact max_le (le_trans (max_le (by simpa only [Real.norm_eq_abs] using w)
    (by simpa only [Real.norm_eq_abs] using h)) (le_max_left _ _)) (value.trans (le_max_right _ _))

theorem normalized_parameter_smooth {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m:X→PolynomialMark (Fin 1) n (criticalDim n)) (sm:PolynomialMarkSmooth m) (gain:ℝ) :
    ContDiff ℝ ∞ (fun p=>normalizedGroundParameter gain (m p)) :=
  (sm.width.prodMk (sm.weight.div_const gain)).prodMk
    (sm.frequency.prodMk (sm.damping.prodMk (sm.chirp.prodMk ((sm.realCoeff 0).prodMk (sm.imagCoeff 0)))))

/-- A true original slot, either uncut or growing, is linear in the
signed density. The mixed slot differentiates the offset at fixed
parameters, so the normalization contributes no extra offset derivative. -/
theorem ground_parameter_cut_slot {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate cap:ℝ) (pos:0<rate) (gain:ℝ) (hp:0<gain)
    (cut:A.cutoff=(groundParameterMenu n rate cap pos).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate cap pos).coordinate)
    (levels:A.grade=(groundParameterMenu n rate cap pos).grade)
    (powers:A.powers=(groundParameterMenu n rate cap pos).powers)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (b:ℝ) (x:X) (y:Model) :
    let menu:=groundParameterMenu n rate cap pos
    let h:=normalizedGroundParameter gain (A.mark x)
    cutTranslatedPacketSlot A slot b (x,y)=gain*cutTranslatedPacketSlot menu slot b (h,y) := by
  intro menu h
  have mark:menu.mark h={A.mark x with weight:=(A.mark x).weight/gain}:=
    normalizedGroundParameter_mark gain (A.mark x)
  have scalar (z:ℝ): (A.mark x).weight*z=gain*((A.mark x).weight/gain*z):=by
    field_simp [hp.ne'] <;> ring
  cases slot with
  | inl uv =>
    change (A.mark x).cutSlot A.cutoff A.coordinate A.grade A.powers b y uv.1 uv.2=
      gain*(menu.mark h).cutSlot menu.cutoff menu.coordinate menu.grade menu.powers b y uv.1 uv.2
    rw [cut,coords,levels,powers,mark]
    exact scalar _
  | inr dir =>
    cases dir with
    | none =>
      change packetCutMass A b (x,y)=gain*packetCutMass menu b (h,y)
      dsimp only [packetCutMass]
      rw [cut,coords,levels,powers,mark]
      simp only [mul_assoc]
      exact scalar _
    | some w =>
      rw [packetCutMass_mixed A test b x y w,packetCutMass_mixed menu test b h y w,
        cut,coords,levels,powers,mark]
      dsimp only
      simp only [mul_assoc]
      exact scalar _

theorem cut_slot_at_zero {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (test:Fin n) (slot:(Model×Model)⊕Option Model) :
    cutTranslatedPacketSlot A slot 0=translatedPacketSlot A slot := by
  cases slot with
  | inl uv=>rfl
  | inr dir=>cases dir <;> rfl

/-- The offset projection is unbounded at order zero; its first
derivative has norm at most one and all higher derivatives vanish.
Thus appending the offset costs no power of its norm in the chain rule. -/
private theorem ground_augmented_derivatives {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f:X→Y) (regular:ContDiff ℝ ∞ f) (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1)
    (N:ℕ) {Z:Set X} {L:ℝ} (paid:WeightedJetBound N v Z f L) (x:X) (hx:x∈Z) (y:Model) :
    ∀j,1≤j → j≤N→(v:ℝ)^j*‖iteratedFDeriv ℝ j (fun p:X×Model=>(f p.1,p.2)) (x,y)‖≤max L 1 := by
  let fst:=ContinuousLinearMap.fst ℝ X Model
  let snd:=ContinuousLinearMap.snd ℝ X Model
  have fstNorm:‖fst‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change ‖p.1‖≤1*‖p‖; rw [one_mul]; exact le_max_left ‖p.1‖ ‖p.2‖)
  have sndNorm:‖snd‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change ‖p.2‖≤1*‖p‖; rw [one_mul]; exact le_max_right ‖p.1‖ ‖p.2‖)
  have left:=weighted_jet_precompose_contraction fst fstNorm f (B:=Z) (K:=fst ⁻¹' Z)
    isOpen_univ regular.contDiffOn (subset_univ _) (fun _ h=>h) v N paid
  intro j hj jN
  have right:(v:ℝ)^j*‖iteratedFDeriv ℝ j (snd:X×Model→Model) (x,y)‖≤1:=by
    cases j with
    | zero=>omega
    | succ k=>cases k with
      | zero=>
        rw [norm_iteratedFDeriv_one,snd.fderiv,pow_one]
        exact (mul_le_of_le_one_left (norm_nonneg snd) small).trans sndNorm
      | succ k=>
        have eqn:fderiv ℝ (snd:X×Model→Model)=(fun _=>snd):=funext fun z=>snd.fderiv
        rw [←norm_iteratedFDeriv_fderiv,eqn,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,mul_zero]
        exact zero_le_one
  change (v:ℝ)^j*‖iteratedFDeriv ℝ j (fun p=>((f ∘ fst) p,snd p)) (x,y)‖≤_
  rw [iteratedFDeriv_prodMk (regular.comp fst.contDiff).contDiffAt snd.contDiff.contDiffAt
    (by simp : (j:ℕ∞ω)≤(∞:ℕ∞ω)),ContinuousMultilinearMap.opNorm_prod,
    mul_max_of_nonneg _ _ (pow_nonneg v.property.le _)]
  exact max_le_max (left.2 j jN (x,y) hx) right

/-- The prefactor for a late signed material menu uses the earlier
compact Gaussian price. Its only additional factors are the explicitly
normalized intensity and the paid jets of the normalized parameters. -/
theorem physical_ground_slot_price {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate cap:ℝ) (positive:0<rate)
    (cut:A.cutoff=(groundParameterMenu n rate cap positive).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate cap positive).coordinate)
    (levels:A.grade=(groundParameterMenu n rate cap positive).grade)
    (powers:A.powers=(groundParameterMenu n rate cap positive).powers)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (gain L:ℝ) (gainPos:0<gain) {Z:Set X}
    (hostCost:WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) L)
    (point:∀p∈Z,|(A.mark p).width|≤1 ∧ |(A.mark p).weight|≤gain ∧
      ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
        ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤cap ∧
      ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y) :
    let B:=gain*((N.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N q*(max L 1)^N)
    ∀p∈Z,∀y:Model,∀k≤N,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot A slot) (p,y)‖≤
        B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^k*‖iteratedFDeriv ℝ k
        (cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot) (p,y)‖≤
        d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro B p hp y k hk
  let menu:=groundParameterMenu n rate cap positive
  let param:=fun z:X=>normalizedGroundParameter gain (A.mark z)
  let pull:=fun z:X×Model=>(param z.1,z.2)
  have sm:=normalized_parameter_smooth A.mark A.smoothMark gain
  have sp:ContDiff ℝ ∞ pull:=(sm.comp contDiff_fst).prodMk contDiff_snd
  have member:=point p hp
  have bound:=ground_parameter_price_comp rate cap positive ν posν test slot N q pull sp (p,y) v
    (max L 1) v.property (le_max_right _ _) (normalizedGroundParameter_mem gain rate cap (A.mark p)
      gainPos member.1 member.2.1 member.2.2.1 member.2.2.2)
    (ground_augmented_derivatives param sm v small N hostCost p hp y) k hk
  have read (b:ℝ):cutTranslatedPacketSlot A slot b=
      gain • ((cutTranslatedPacketSlot menu slot b) ∘ pull):=by
    funext z
    exact ground_parameter_cut_slot A rate cap positive gain gainPos cut coords levels powers
      test slot b z.1 z.2
  have full:translatedPacketSlot A slot=gain • ((translatedPacketSlot menu slot) ∘ pull):=by
    simpa only [cut_slot_at_zero A test slot,cut_slot_at_zero menu test slot] using read 0
  have sf:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    rw [←cut_slot_at_zero menu test slot]
    exact cutTranslatedPacketSlot_regular menu test slot 0
  have normalize (f g:X×Model→ℝ) (reg:ContDiff ℝ ∞ g) (h:f=gain • g) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f (p,y)‖=gain*((v:ℝ)^k*‖iteratedFDeriv ℝ k g (p,y)‖):=by
    rw [h]
    change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>gain • g z) (p,y)‖=_
    rw [iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos gainPos]
    ring
  constructor
  · rw [normalize _ _ (sf.comp sp) full]
    exact (mul_le_mul_of_nonneg_left bound.1 gainPos.le).trans_eq (by dsimp [B,pull];ring)
  · intro d hd
    have co:cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot=
        gain • ((cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) ∘ pull):=by
      rw [read,full]
      funext z
      exact (mul_sub gain _ _).symm
    rw [normalize _ _ (((cutTranslatedPacketSlot_regular menu test slot (d^ν)).sub sf).comp sp) co]
    exact (mul_le_mul_of_nonneg_left (bound.2 d hd) gainPos.le).trans_eq (by dsimp [B,pull];ring)

theorem normalized_density_jets {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X→ℝ) (reg:ContDiff ℝ ∞ f) (Z:Set X) (v:{s:ℝ//0<s}) (N:ℕ) (fee:ℝ)
    (paid:WeightedJetBound N v Z f fee) :
    WeightedJetBound N v Z (fun x=>f x/max 1 fee) 1 := by
  let gain:=max 1 fee
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have eqn:(fun x=>f x/gain)=fun x=>gain⁻¹ • f x:=by
    funext x
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  refine ⟨zero_le_one,?_⟩
  intro k hk x hx
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>f z/gain) x‖≤1
  rw [eqn,iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp)]
  calc
    _ = ((v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖)/gain:=by ring
    _ ≤ 1:=(div_le_one gp).mpr ((paid.2 k hk x hx).trans (le_max_right _ _))

end FixedGaussianPriceTail
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
