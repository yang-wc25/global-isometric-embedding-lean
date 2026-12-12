import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Endpoint.NativeOrdinaryRecursionFamily

import CriticalEmbedding.Convergence.PhysicalSpatialParameterElection

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

local notation "Pos" => {s : ℝ // 0 < s}

section DirectCountedAtoms
open scoped Classical
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance directCountedChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance directCountedChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance directCountedFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

private theorem direct_counted_root_sum {I : Type*} (active : Finset I) (tags : ℕ)
    (h δ ν : ℝ) (hh : 0 < h) (small : h ≤ 1) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (halo radius : ℝ≥0) (t : I → ℝ) (v : ℝ) (vn : 0 ≤ v)
    (intensity : ∀ a, t a ≤ (radius:ℝ)^2)
    (count : (active.card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*h^(-(δ+ν))+5)^n) :
    (∑ a ∈ active, Real.sqrt (h^((n:ℝ)*δ))*Real.sqrt (t a)*v) ≤
      spatialPrimaryTotalPrice n tags 1 halo radius*v*h^(-spatialPrimaryLoss n δ ν) := by
  have bound (a : I) : Real.sqrt (t a) ≤ (radius:ℝ) :=
    (Real.sqrt_le_sqrt (intensity a)).trans_eq (Real.sqrt_sq radius.property)
  have big : 1 ≤ h^(-(δ+ν)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh small (show -(δ+ν) ≤ 0 by linarith)
  have factor : 2*(halo:ℝ)*h^(-(δ+ν))+5 ≤ (2*(halo:ℝ)+5)*h^(-(δ+ν)) := by nlinarith only [big]
  have hp : (h^(-(δ+ν)))^n = h^(-((n:ℝ)*(δ+ν))) := by
    rw [← Real.rpow_mul_natCast hh.le]
    congr 1
    ring
  have count' : (active.card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)+5)^n*h^(-((n:ℝ)*(δ+ν))) := by
    have bounded := pow_le_pow_left₀ (show 0 ≤ 2*(halo:ℝ)*h^(-(δ+ν))+5 by positivity) factor n
    exact count.trans ((mul_le_mul_of_nonneg_left bounded (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow,hp]; ring))
  have root : Real.sqrt (h^((n:ℝ)*δ)) = h^((n:ℝ)*δ/2) := by
    simpa only [mul_one, Real.sqrt_one] using
      (spatialPrimary_root_factor (δ:=δ) (t:=1) («ω»:=1) hh n)
  calc
    _ ≤ ∑ _a ∈ active, Real.sqrt (h^((n:ℝ)*δ))*(radius:ℝ)*v := by
      exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (bound a) (Real.sqrt_nonneg _)) vn
    _ = (active.card:ℝ)*(h^((n:ℝ)*δ/2)*(radius:ℝ)*v) := by
      rw [Finset.sum_const,nsmul_eq_mul,root]
    _ ≤ ((tags:ℝ)*(2*(halo:ℝ)+5)^n*h^(-((n:ℝ)*(δ+ν))))*(h^((n:ℝ)*δ/2)*(radius:ℝ)*v) :=
      mul_le_mul_of_nonneg_right count' (mul_nonneg (mul_nonneg (Real.rpow_nonneg hh.le _) radius.2) vn)
    _ = _ := by
      rw [← spatialPrimary_mass_exponents hh n]
      simp only [spatialPrimaryTotalPrice,Nat.cast_one,Real.sqrt_one,mul_one]
      ring

variable {«ι» M : Type*} [Fintype «ι»] {N : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (B : Fin N → FixedGaussianMaterial L)
  (t : Fin N → ℝ) (law : Measure (Fin N)) [IsFiniteMeasure law]
  (G : GlobalSamplingPrimary (Fin N) n M)
local notation "waveAt" => (fun a : Fin N ↦ ((B a).width:ℝ)^2)
local notation "activeAt" => (fun b z ↦ activeIntegerPacketModes L.chart
  (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b z)
local notation "readings" => (fixedLabelCells N).positions law id G

/-- Charge the counted atoms using the actual gain of each reconstructed
source. Both position fields retain their labels and wavelengths. -/
def spatialPrimaryCosts_of_counted_atoms_direct (m depth S : ℕ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ L.obs b →
      ((activeAt b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*L.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (waveAt a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveAt a)
    (buffer : Pos)
    (sourceGain : ∀ a : Fin N, (waveAt a)*(((B a).width:ℝ)/buffer)^S ≤ L.amplitude^(2:ℝ))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveAt a)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (realEq : ∀ a, (readings).realPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, (readings).imagPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)) :
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    SampledPrimaryCosts (fixedLabelCells N) law id G waveAt L m depth (A*P) (A*Q) := by
  intro A g P Q
  let coef (a : Fin N) := Real.sqrt (L.amplitude^((n:ℝ)*δ))*Real.sqrt (t a)
  let h := L.amplitude
  let charge (b : «ι») (z : X) (C₀ : ℝ) (a : Fin N) := coef a * (if a ∈ activeAt b z then C₀ else 0)
  have c0 (a : Fin N) : 0 ≤ coef a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpos := L.positive
  have TR := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside g
  have tr0 : 0 ≤ packetTransitionPrice (L.transition g) g := by
    have hT : 0 ≤ L.transition g := zero_le_one.trans TR.1
    unfold packetTransitionPrice
    positivity
  have ep0 := (gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m).2.1
  have Q0 : 0 ≤ Q := mul_nonneg ep0 E.2
  have P0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  have A0 : 0 ≤ A := by dsimp [A,spatialPrimaryTotalPrice]; positivity
  have decomp (a : Fin N) :
      (readings).realPosition a = coef a • (B a).onManifold (B a).nativeReal ∧
      (readings).imagPosition a = coef a • (B a).onManifold (B a).nativeImag :=
    ⟨(realEq a).trans (mul_smul _ _ _).symm,(imagEq a).trans (mul_smul _ _ _).symm⟩
  have paid (b : «ι») (z : X) (hz : z ∈ L.obs b) (v : ℝ) (vn : 0 ≤ v) :
      ∑ a, charge b z v a ≤ A*v*h^(-spatialPrimaryLoss n δ ν) := by
    have grid := direct_counted_root_sum (n := n) (activeAt b z) tags h δ ν hpos L.small hδ hν
      halo radius t v vn intensity (count b z hz)
    have equal : (∑ a, charge b z v a) = ∑ a ∈ activeAt b z, coef a*v := by
      simp only [charge,mul_ite,mul_zero,activeIntegerPacketModes,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    exact equal.trans_le grid
  have realFee0 : 0 ≤ Q*h^(2:ℝ) := mul_nonneg Q0 (Real.rpow_nonneg hpos.le _)
  have totals (b : «ι») (z : X) (hz : z ∈ L.obs b) := spatialPrimary_two_charges hpos L.small A0 P0 Q0 reserve
    (paid b z hz P P0) (paid b z hz (Q*h^(2:ℝ)) realFee0)
  refine { value := fun b z a ↦ charge b z P a
           error := fun b z _ a ↦ charge b z (Q*h^(2:ℝ)) a
           wave_ne := fun a ↦ pow_ne_zero 2 (B a).width.property.ne'
           native := ?_, homogeneous := ?_, movement := ?_, comparison := ?_ }
  · intro b z hz a
    have square : ((raw a).spatial:ℝ)^2 = ((B a).width:ℝ)^2 := (raw a).width.symm
    have sr : ((raw a).spatial:ℝ) ≤ 1 := by
      have eq := (sq_eq_sq₀ (raw a).spatial.property.le (B a).width.property.le).1 square
      exact eq.le.trans (small a)
    have obs := spatialPrimary_observed_native L (B a) (raw a) sr (band a) b z hz
    have cap : spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile ≤ spatialPrimaryNativePrice g freq shape := by
      have f := pow_le_pow_left₀ (show 0 ≤ max 1 ‖(raw a).frequency‖ by positivity)
        (max_le_max_left 1 (frequency a)) (g+1)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left f (by positivity)) (by exact_mod_cast profile a)
        (raw a).profile.2 (by positivity)
    have cost :
        (if (L.chart b).symm z ∈ (B a).chart.symm '' (B a).body then
          packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile else 0) ≤
        (if a ∈ activeAt b z then P else 0) := by
      simp only [activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs <;> first | exact mul_le_mul_of_nonneg_left cap tr0 | exact le_rfl
    have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
    have ht := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
    have widen {f : M → Y} {v w : ℝ} (h : NativePacketBound (L.chart b) z g L.δ f v) (hw : v ≤ w) :
        NativePacketBound (L.chart b) z g L.δ f w := ⟨h.1.trans hw,fun q hq ↦ (h.2 q hq).trans hw⟩
    rw [(decomp a).1,(decomp a).2]
    exact ⟨nativePacketBound_nonnegative_smul (B a).real_spec.1 he ht (c0 a) (widen obs.1 cost),
      nativePacketBound_nonnegative_smul (B a).imag_spec.1 he ht (c0 a) (widen obs.2 cost)⟩
  · intro b z hz a k hk u v
    obtain ⟨p⟩ := spatialPrimary_projection_row (B a) m S buffer E (row a) (reconstructed a)
      (regular a) (jet a) (sourceGain a) b z hz k hk u v
    let f := fun y ↦ quarticPacketComponent (L.chart b) u v
      (linearStrain (I:=IM) L.σ L.reference ((B a).onManifold (B a).nativeReal)) y
    have actual : (fun y ↦ quarticPacketComponent (L.chart b) u v (linearStrain (I:=IM) L.σ L.reference
        ((readings).realPosition a)) y) = coef a • f := by
      rw [(decomp a).1]
      exact funext fun y ↦ primary_strain_smul L.reference _ (B a).real_spec.1 L.σ (coef a) _ _ _ y
    rw [actual]
    have weight := primary_jet_nonnegative_smul (c0 a) p
    simp only [charge,activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and,Q,h,mul_assoc] at weight ⊢
    exact weight
  · intro b z hz
    simp only [pow_one,zero_add,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact (totals b z hz).1
  · intro b z hz k hk
    simp only [pow_one]
    exact (totals b z hz).2

#print axioms spatialPrimaryCosts_of_counted_atoms_direct

end DirectCountedAtoms
end CriticalEmbedding.Convergence
end

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)

/-- Price the three returned weights on the installed atlas's actual observation
windows. The two primary rates and the physical seed and inverse rates are
received before the blocks and before a reached state selects a history. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_component_prices
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (sampling : (r : ℕ) → PhysicalFeedbackParameters n r) (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates) (seed : ℕ → NativeGridSeedCosts),
        let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) r
          (Convergence.Checks.outputGrade (blockExponent (r+1))) (inverse r) (seed r)
        let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
        let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
        Endpoint.NativePricedComponentRun ag g h7 (fun x ↦ scale • height x) chord gap L α guard hg Key K fee sampling := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L,α,guard,hg,hL,hα,within,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_prices (κ:=Key) (g:=g) (sampling:=sampling)
      (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,
    ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro primaryK primaryFee inverse seed book K fee
  exact buy K fee

/-- Read the prescribed metric of the sum represented by an executed
four-weight series on its original terminal map. -/
theorem _root_.CriticalEmbedding.Endpoint.UniformFeedbackPhysicalSeries.exists_prescribed_metric
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {orders : ℕ → ℕ} {g : Reference.Draft.Metric n M} {Fstar : M → Y} {μ : ℝ} {c : idx → X}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {K fee : ℕ → Fin 4 → ℝ≥0}
    {analytic β : ℕ → ℝ} {guard : ℝ} {hg : 0 < guard} {h : ℝ} {hp : 0 < h} {h₁ : h < 1}
    {L α rowPrice : ℝ}
    (series : UniformFeedbackPhysicalSeries ag blocks orders g Fstar μ c s hs K fee analytic β guard hg h hp h₁ L α rowPrice) :
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  obtain ⟨H,fields,_,_,witness⟩ := series
  exact ⟨_,witness⟩

/-- The receiving geometry and both extra derivatives of the first Taylor
mark fit the order requested of this same grouped terminal history. -/
theorem _root_.CriticalEmbedding.Endpoint.spatialGrid_first_nativeTaylor_orders
    {idx : Type*} [Fintype idx] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (book : ObservedQuarticBlockPrices blocks comparison velocity)
    (requestedJ : ℕ) :
    let d := nativeGridFeedbackDepth n 0
    let m := (blocks.block 1).grade
    let Q := spatialCollaredNativeTaylorOrder n 0 m
    let N := quarticFeedbackOrder m d
    Q+2 ≤ N ∧ N+1 ≤ max 1 (max requestedJ (physicalQuarticFeedbackOrder 0 d+1)) := by
  intro d m Q N
  constructor
  · change m+2*d+2+2 ≤ m+5+3*d
    omega
  · change quarticFeedbackOrder (blocks.block 1).grade d+1 ≤ _
    rw [(book.prices 1).1]
    exact (le_max_right requestedJ (physicalQuarticFeedbackOrder 0 d+1)).trans (le_max_right 1 _)

#print axioms CriticalEmbedding.Endpoint.spatialGrid_first_nativeTaylor_orders

/-- The component continuation of a grid installed with the width and caps
computed from its own atlas, material collar and three inverse prices. -/
def _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallation
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)
  ∃ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
    ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K ∧ ∀ c : idx → X, ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) ∧
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s hs
          g Fstar μ L α h budget guard hg ∧
        (ReachedFeedbackComponents (κ:=Key) ag blocks (nativeGridFeedbackDepth n) g Fstar smooth μ hμ hμ₁ c s hs
          K fee budget sampling guard hg h hp hsmall L α rowPrice → ∃ F : M → Y, PrescribedMetricWitness g F)

set_option maxHeartbeats 2400000 in
/-- Use the installation's own budget and the next block's recorded grade at
every reached prefix. The primary and three returns are taken from one
history on this site, after the amplitude bound has been transported to
the priced grid. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallation.exists_of_spatial_histories
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (installed : Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
      heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed)
    (c : idx → X) :
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩
  (∀ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) →
    ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K → ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) →
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
          g Fstar μ L α h budget guard hg →
        let β := fun r ↦ (sampling r).β
        let σ := (s:ℝ)*μ
        let limitAt := finiteExitCap ag blocks budget guard hg
        let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
        let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
        ∀ r p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p →
          sys.standard r p → p.amplitude ≤ limitAt r → p.amplitude ≤ cap r → ‖p.low ag c s‖ < guard →
          PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p →
          QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p →
          IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
          FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p →
          let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
          let m := (blocks.block (r+1)).grade
          ∃ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
            (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (primaryK r) (primaryFee r))
            (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
              cover.countRate ≤ (seed r).primaryCount.coefficient ∧
              Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m (inverse r) (seed r)
                box primary.selected cover)) →
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  intro grade rates sampling book K fee fraction cap depth windows histories
  obtain ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,atCenter⟩ := installed
  obtain ⟨hs,budget,rowPrice,bounded,reader,run⟩ := atCenter c
  apply run
  intro β σ limitAt sys record r p reached std small low correction pass incoming hess
  obtain ⟨phase,wave,box,primary,cover,many,⟨hist⟩⟩ :=
    histories blocks ticket h hp hsmall Fstar smooth s μ hμ hμ₁ I length hs budget rowPrice bounded reader
      r p reached std small (small.trans (bounded r).2) low correction pass incoming hess
  obtain ⟨actual,_,parts,_⟩ := reached_feedback_components_of_spatial_history (q:=q) j dual basis ag
    blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) windows (inverse r) (seed r)
    (primaryK r) (primaryFee r) p phase wave box primary cover many hist
  let price := fun m ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r m (inverse r) (seed r)
  let kAt := fun m ↦ Fin.cases (primaryK r) (fun i ↦ (price m i).1.toNNReal)
  let feeAt := fun m ↦ Fin.cases (primaryFee r) (fun i ↦ (price m i).2.toNNReal)
  have gradeEq : (blocks.block (r+1)).grade = grade r := (ticket.prices (r+1)).1
  have hk : K r = kAt (blocks.block (r+1)).grade := congrArg kAt gradeEq.symm
  have hf : fee r = feeAt (blocks.block (r+1)).grade := congrArg feeAt gradeEq.symm
  refine ⟨actual,?_⟩
  rw [hk,hf]
  exact ⟨parts⟩

#print axioms CriticalEmbedding.Endpoint.NativeSpatialGridInstallation.exists_of_spatial_histories

/-- Install the grouped chain with its own priced-grid sampling parameters and the
amplitude cap of the elected material collar. The finite exit bounds apply after
tightening the analytic budget at every reached prefix of this installation. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (seed : ℕ → NativeGridSeedCosts),
        Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg primaryK primaryFee inverse kernel seed := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,Tg,ag,cut,L,α,guard,hg,hL,hα,within,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,?_⟩
  intro primaryK primaryFee inverse kernel seed grade rates sampling book K fee fraction cap
  have positive (r : ℕ) : 0 < cap r :=
    (pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r) (fraction r)).1
  obtain ⟨blocks,ticket,mc,mcPos,_,install⟩ := buy K fee sampling
  obtain ⟨Fstar,smooth,s,μ,hμ,hμ₁,I,length,atCenter⟩ := install cap positive
  let initial := weightInitialAllowance cap mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  refine ⟨blocks,ticket.1,h,spec.1,spec.2.1,Fstar,smooth,s,μ,hμ,hμ₁,I,length,?_⟩
  intro c
  obtain ⟨hs,budget,rowPrice,bounded,_,_,_,_,_,reader,_,run⟩ := atCenter c
  refine ⟨hs,budget,rowPrice,fun r ↦ ⟨(bounded r).1,?_⟩,reader,fun parts ↦ (run parts).exists_prescribed_metric⟩
  exact (finiteExitCap_le_weight_allowance ag blocks budget guard hg r).trans ((bounded r).2.trans (min_le_left _ _))

section FundedGrid
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

/-- The same terminal map, scale and slope support both the updated room
rows and the component continuation. The row bound is fixed before the
choice of any of the four prices. -/
def _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (inverse r) (seed r)
  let K := fun r ↦ Fin.cases (primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (kernel r i).spectralFraction j dual basis (inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (seed r) (fraction r)
  ∃ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
    ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K ∧ Endpoint.FundedUpdatedRoomRows ag j q Fstar s μ guard rowBound ∧
      ∀ c : idx → X, ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) ∧
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks (nativeGridFeedbackDepth n)) c s hs
          g Fstar μ L α h budget guard hg ∧
        (ReachedFeedbackComponents (κ:=Key) ag blocks (nativeGridFeedbackDepth n) g Fstar smooth μ hμ hμ₁ c s hs
          K fee budget sampling guard hg h hp hsmall L α rowPrice → ∃ F : M → Y, PrescribedMetricWitness g F)

/-- Project the funded installation onto its original grid continuation. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.toGrid
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (primaryK primaryFee : ℕ → ℝ≥0)
    (inverse : ℕ → Fin 3 → MixedInverseRates) (kernel : ℕ → Fin 3 → MaterialGridKernelCosts)
    (seed : ℕ → NativeGridSeedCosts)
    (installed : Endpoint.NativeSpatialGridInstallationWithRows (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound primaryK primaryFee inverse kernel seed) :
    Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg primaryK primaryFee inverse kernel seed := by
  obtain ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,_,atCenter⟩ := installed
  exact ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,atCenter⟩

#print axioms CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.toGrid

/-- Use the stress basis and the number of frame columns selected by the
original grouped atlas in the grid prices. Keep its uniform row estimate
on the very map installed at the resulting amplitude cap. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation_with_row_price
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∃ (b : Module.Basis (Fin n) ℝ X) (beforePulse : ℕ) (rowBound : ℝ), 0 ≤ rowBound ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
      qFrame+n = criticalDim n ∧
      ∀ (primaryK primaryFee : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (seed : ℕ → NativeGridSeedCosts),
        Endpoint.NativeSpatialGridInstallationWithRows (q:=qFrame) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg rowBound primaryK primaryFee inverse kernel seed := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,Tg,ag,cut,L,α,guard,hg,hL,hα,
    within,rowBound,nonneg,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_row_price
      (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,b,inventory.beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  constructor
  · have slots : qFrame = inventory.beforePulse+(1+((2*n-1)-n)) := by simp [qFrame]
    have held := inventory.heldCount
    have total := CriticalEmbedding.Coefficients.stressHeldCount hpos
    have count := CriticalEmbedding.Coefficients.stressCoordinateCount n
    omega
  intro primaryK primaryFee inverse kernel seed grade rates sampling book K fee fraction cap
  have positive (r : ℕ) : 0 < cap r :=
    (pricedGridAmplitudeCap_spec (κ:=Key) (q:=qFrame) j dual basis ag geometry r (grade r) (rates r) (seed r) (fraction r)).1
  obtain ⟨blocks,ticket,mc,mcPos,_,install⟩ := buy K fee sampling
  obtain ⟨Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,atCenter⟩ := install cap positive
  let initial := weightInitialAllowance cap mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  refine ⟨blocks,ticket.1,h,spec.1,spec.2.1,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,?_⟩
  intro c
  obtain ⟨hs,budget,rowPrice,bounded,_,_,_,_,_,reader,_,run⟩ := atCenter c
  refine ⟨hs,budget,rowPrice,fun r ↦ ⟨(bounded r).1,?_⟩,reader,fun parts ↦ (run parts).exists_prescribed_metric⟩
  exact (finiteExitCap_le_weight_allowance ag blocks budget guard hg r).trans ((bounded r).2.trans (min_le_left _ _))

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation_with_row_price


/-- The four weights of the iteration are charged before the transfer
blocks and the terminal amplitude are chosen. -/
structure SpatialGridPriceBook where
  primaryK : ℕ → ℝ≥0
  primaryFee : ℕ → ℝ≥0
  inverse : ℕ → Fin 3 → MixedInverseRates
  kernel : ℕ → Fin 3 → MaterialGridKernelCosts
  seed : ℕ → NativeGridSeedCosts

/-- The finite installation fixes its map, slope and the priced rows first.
Only then are the chart origins selected. The observer must work at every
state actually reached by the recorded four weights. -/
def _root_.CriticalEmbedding.Endpoint.FundedSpatialGridHistories
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (plan : SpatialGridPriceBook) : Prop :=
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (plan.seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (plan.inverse r) (plan.seed r)
  let K := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (plan.seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (plan.seed r) (fraction r)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩
  ∀ blocks : PhysicalTransferBlocks ag,
    ObservedQuarticBlockPrices blocks (fun r ↦ quarticBlockComparisonPrice (grade r) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)) →
    ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
      (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
      2 ≤ I.K → Endpoint.FundedUpdatedRoomRows ag j q Fstar s μ guard rowBound →
      ∃ c : idx → X, ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (rowPrice : ℝ),
        (∀ r, 0 < budget r ∧ finiteExitCap ag blocks budget guard hg r ≤ cap r) →
        EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
          g Fstar μ L α h budget guard hg →
        let β := fun r ↦ (sampling r).β
        let σ := (s:ℝ)*μ
        let limitAt := finiteExitCap ag blocks budget guard hg
        let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
        let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
        ∀ r p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p →
          sys.standard r p → p.amplitude ≤ limitAt r → p.amplitude ≤ cap r → ‖p.low ag c s‖ < guard →
          PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p →
          QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p →
          IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ rowPrice) (fun _ _ ↦ rowPrice) r p →
          FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p →
          let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
          let m := (blocks.block (r+1)).grade
          ∃ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
            (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (plan.primaryK r) (plan.primaryFee r))
            (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
              cover.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
              Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m (plan.inverse r) (plan.seed r)
                box primary.selected cover)

/-- Keep the room estimate on the same installed map through the
selection of centers and every reached state. -/
theorem _root_.CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.exists_of_funded_histories
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n) (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
    (plan : SpatialGridPriceBook)
    (installed : Endpoint.NativeSpatialGridInstallationWithRows (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed)
    (priced : Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound plan) :
    ∃ F : M → Y, PrescribedMetricWitness g F := by
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry r (grade r) (rates r) (plan.seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r (grade r) (plan.inverse r) (plan.seed r)
  let K := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let fraction := fun r : ℕ ↦
    let common := commonMaterialSpectralFraction (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
    let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
    let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
    materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared (commonMaterialDeterminantPrice (plan.seed r).determinant)
  let cap := fun r ↦ pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r (grade r)
    (rates r) (plan.seed r) (fraction r)
  obtain ⟨blocks,ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,atCenter⟩ := installed
  obtain ⟨c,histories⟩ := priced blocks ticket h hp hsmall Fstar smooth s μ hμ hμ₁ I length rows
  obtain ⟨hs,budget,rowPrice,bounded,reader,run⟩ := atCenter c
  apply run
  intro β σ limitAt sys record r p reached std small low correction pass incoming hess
  obtain ⟨phase,wave,box,primary,cover,many,⟨hist⟩⟩ :=
    histories hs budget rowPrice bounded reader
      r p reached std small (small.trans (bounded r).2) low correction pass incoming hess
  obtain ⟨actual,_,parts,_⟩ := reached_feedback_components_of_spatial_history (q:=q) j dual basis ag
    blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) windows (plan.inverse r) (plan.seed r)
    (plan.primaryK r) (plan.primaryFee r) p phase wave box primary cover many hist
  let price := fun m ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
  let kAt := fun m ↦ Fin.cases (plan.primaryK r) (fun i ↦ (price m i).1.toNNReal)
  let feeAt := fun m ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (price m i).2.toNNReal)
  have gradeEq : (blocks.block (r+1)).grade = grade r := (ticket.prices (r+1)).1
  have hk : K r = kAt (blocks.block (r+1)).grade := congrArg kAt gradeEq.symm
  have hf : fee r = feeAt (blocks.block (r+1)).grade := congrArg feeAt gradeEq.symm
  refine ⟨actual,?_⟩
  rw [hk,hf]
  exact ⟨parts⟩

#print axioms CriticalEmbedding.Endpoint.NativeSpatialGridInstallationWithRows.exists_of_funded_histories

/-- Required uniform purchase at the particular atlas that admits the
funded schedule. This asks for local histories on reached states, with
the price book selected before the terminal map. -/
def _root_.CriticalEmbedding.Endpoint.FundedSpatialPriceSelection
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (g : Reference.Draft.Metric n M) : Prop :=
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  ∀ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (chord gap : ℝ)
    (bounds : Reference.Draft.heightMargins height distance chord gap)
    (idx : Type u) [Fintype idx] [DecidableEq idx]
    (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
    (L α guard : ℝ) (hg : 0 < guard), 0 < L → 0 < α →
    guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
      (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose →
    let geometry := spatialObservedPriceGeometry ag
    ∀ (collar : MaterialPhaseCollar ag geometry.window)
      (b : Module.Basis (Fin n) ℝ X) (qFrame : ℕ) (rowBound : ℝ),
    0 ≤ rowBound → qFrame+n = criticalDim n →
    let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
    (∀ plan : SpatialGridPriceBook,
      Endpoint.NativeSpatialGridInstallationWithRows (q:=qFrame) j dual basis ag geometry collar g
        h7 height chord gap L α guard hg rowBound plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed) →
    ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=qFrame) j dual basis ag geometry collar g
        h7 height chord gap L α guard hg rowBound plan

/-- Buy the four weights on the installed atlas and run the corresponding
iteration using that exact terminal map and the selected chart origins. -/
theorem _root_.CriticalEmbedding.Endpoint.FundedSpatialPriceSelection.exists_prescribed_metric
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (buy : Endpoint.FundedSpatialPriceSelection dual basis g) :
    ∃ f : M → Y, PrescribedMetricWitness g f := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,_,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,install⟩ :=
      Endpoint.absoluteEndpoint_spatial_grid_installation_with_row_price dual basis dimension g 0
  letI := finite
  letI := decideIdx
  let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
  obtain ⟨plan,prices⟩ := buy h7 (fun x ↦ scale • height x) chord gap bounds idx ag cut
    L α guard hg hL hα within collar b qFrame rowBound nonneg dim
    (fun plan ↦ install plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed)
  exact Endpoint.NativeSpatialGridInstallationWithRows.exists_of_funded_histories
    (q:=qFrame) j dual basis ag (spatialObservedPriceGeometry ag) collar g h7 (fun x ↦ scale • height x)
    chord gap L α guard hg rowBound plan
    (install plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed) prices

#print axioms CriticalEmbedding.Endpoint.FundedSpatialPriceSelection.exists_prescribed_metric

/-- Reduction of the public target, including disconnected and empty
sources, to a uniform selection of funded histories on connected sources. -/
theorem _root_.CriticalEmbedding.Endpoint.prescribedMetricTarget_of_funded_spatial_selection
    (selection : ∀ d : ℕ, max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ d →
      ∀ (A : Type u) [TopologicalSpace A] [T2Space A] [CompactSpace A]
        [ChartedSpace (CriticalEmbedding.E d) A] [IsManifold 𝓘(ℝ,CriticalEmbedding.E d) ∞ A]
        [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E d) A] [ConnectedSpace A],
      ∀ g : Reference.Draft.Metric d A,
        ∃ (dual : Module.Basis (Fin d) ℝ (StrongDual ℝ (CriticalEmbedding.E d)))
          (basis : Module.Basis (Fin d) ℝ (CriticalEmbedding.E d)),
          Endpoint.FundedSpatialPriceSelection dual basis g) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := by
  apply Endpoint.prescribedMetricTarget_iff_connected_tail.mpr
  refine ⟨max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold),?_⟩
  intro d hd A top haus compact charts smooth closed connected g
  obtain ⟨dual,basis,buy⟩ := selection d hd A g
  exact Endpoint.FundedSpatialPriceSelection.exists_prescribed_metric dual basis g hd buy

#print axioms CriticalEmbedding.Endpoint.prescribedMetricTarget_of_funded_spatial_selection

end FundedGrid

/-- Buy the primary velocity and comparison slots from the fixed growing
menu, its physical overlap count and the single-node reconstruction price.
The other three slots, their schedule and their caps use the same seed table. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∀ (menu : ℕ → GrowingPrimaryMenu Index Param n) (tags nodes : ℕ → ℕ)
        (halo overlap atom freq nodeError : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (initial : ℕ → NativeGridSeedCosts),
        let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
        let order := fun r ↦ quarticFeedbackOrder (grade r) (nativeGridFeedbackDepth n r)
        let gains := fun r ↦ spatialPrimaryTotalPrice n (tags r) (nodes r) (halo r) (atom r)
        let count := fun r ↦ primaryGridCountRate n (tags r * nodes r) (halo r) (overlap r)
        let raw := fun r ↦ (initial r).withSpatialGaussian ag geometry r (grade r) (count r) (atom r)
          ((menu r).positionPrice (order r+1)) (freq r)
        let movement := fun r ↦ (gains r * (packetTransitionPrice
          (ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside (order r)) (order r) *
          spatialPrimaryNativePrice (order r) (freq r) ((menu r).positionPrice (order r+1)))).toNNReal
        let errorFee := fun r ↦ (gains r * (gaussianProjectionFactor ag geometry.window geometry.closed
          geometry.inside (grade r) * nodeError r)).toNNReal
        Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg movement errorFee inverse kernel raw := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,collar,buy⟩ :=
    Endpoint.absoluteEndpoint_spatial_grid_installation (q:=q) j dual basis dimension g requestedJ
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  refine ⟨collar,?_⟩
  intro menu tags nodes halo overlap atom freq nodeError inverse kernel initial grade order gains count raw movement errorFee
  exact buy movement errorFee inverse kernel raw

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation


#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_component_prices
#print axioms CriticalEmbedding.Endpoint.UniformFeedbackPhysicalSeries.exists_prescribed_metric

section SampledPureReturn

open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

section MaskedPrimary
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- Masking a physical position adds precisely the two contractions of the
mask derivative with the lowered position at the receiving point. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_mask_metric_variation
    (G V : X → Y) (a : X → ℝ) (x u v : X)
    (dG : DifferentiableAt ℝ G x) (dV : DifferentiableAt ℝ V x)
    (da : DifferentiableAt ℝ a x) :
    incrementsCoordinateMetricVariation G (fun y ↦ a y • V y) x u v =
      a x * incrementsCoordinateMetricVariation G V x u v +
      fderiv ℝ a x u * inner ℝ (primaryLowered G V x) v +
      fderiv ℝ a x v * inner ℝ (primaryLowered G V x) u := by
  have pair (w : X) :
      inner ℝ (primaryLowered G V x) w = inner ℝ (V x) (fderiv ℝ G x w) :=
    (fderiv ℝ G x).adjoint_inner_left w (V x)
  rw [show incrementsCoordinateMetricVariation G (fun y ↦ a y • V y) x u v = _ from
        (increments_inducedMetric_hasDerivAt G (fun y ↦ a y • V y) x u v dG (da.smul dV)).deriv,
      show incrementsCoordinateMetricVariation G V x u v = _ from
        (increments_inducedMetric_hasDerivAt G V x u v dG dV).deriv,
      fderiv_fun_smul da dV, pair u, pair v]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [show inner ℝ (fderiv ℝ G x u) (V x) = inner ℝ (V x) (fderiv ℝ G x u) from real_inner_comm _ _]
  ring

end MaskedPrimary

section MaskedTaylor
set_option backward.isDefEq.respectTransparency false

/-- Return to the physical chart at the actual wavelength. Evaluating
the paid offset jet at zero gives the full scaled source derivative. -/
theorem ReachedGaussianPartition.charged_source_mask_jet
    {L : Type*} [Fintype L] {h : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Key L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {H : L → Type*} {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x))
      site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) (N : ℕ)
    (w ell : {s : ℝ // 0 < s}) (within : (ell:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w) (small : (site.scale:ℝ) ≤ 1) (O Z : Set X) :
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    ForcingJet N ell O Z mask
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N) := by
  intro mask
  have smooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have paid (z : X) := E₀.charged_offset_mask_price R i N w ell within bumps small z {0}
  refine ⟨smooth.contDiffOn, smooth.contDiffOn.of_le (by simp), (paid 0).budget.2.1, ?_⟩
  intro k hk z _
  have price := (paid z).budget.2.2 k hk 0 (mem_singleton _)
  rw [Correction.Phase1.affine_material_source_jet isOpen_univ k
    (smooth.contDiffOn.of_le (by simp)) z (ell:ℝ) 0 (mem_univ _)] at price
  simpa only [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos ell.property, one_pow,
    one_mul, smul_zero, add_zero] using price

/-- The mask acts on the actual Taylor remainder and on its lowering.
Both estimates retain the original power of the width ratio. The extra
factor depends only on the requested order and the mask tariff. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_masked_taylor_jets
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M}
    (B : FixedGaussianMaterial site) (a : X → ℝ) (sa : ContDiff ℝ ∞ a)
    (G outer : X → Y) (m Q : ℕ) (ell : {w : ℝ // 0 < w})
    (O Z : Set X) (op : IsOpen O) (sub : Z ⊆ O) (A μ H fee ratio : ℝ)
    (mask : ForcingJet (m+1) ell O Z a A) :
    let W := (B.width:ℝ)^2*ratio^(Q+1)
    let Δ := B.spatialSite.localReal - outer
    let Δ' := (B.masked a sa).spatialSite.localReal - (fun y ↦ a y • outer y)
    let fee' := (2:ℝ)^(m+1)*A*fee
    ForcingJet (m+1) ell O Z Δ (fee*W) →
    ForcingJet (m+1) ell O Z (primaryLowered G Δ) (μ*((2^(Q+1)+2^Q)*H*(fee*W))) →
    ForcingJet (m+1) ell O Z Δ' (fee'*W) ∧
    ForcingJet (m+1) ell O Z (primaryLowered G Δ') (μ*((2^(Q+1)+2^Q)*H*(fee'*W))) := by
  intro W Δ Δ' fee' pos low
  have same (y : X) : Δ' y = a y • Δ y := by
    change (B.masked a sa).nativeReal y - a y • outer y = a y • (B.nativeReal y - outer y)
    rw [(B.masked_positions a sa y).1, smul_sub]
  have above := ForcingJet.product op sub mask pos
  have below := ForcingJet.product op sub mask low
  have eq₁ : (2:ℝ)^(m+1)*A*(fee*W) = fee'*W := by dsimp only [fee']; ring
  have eq₂ : (2:ℝ)^(m+1)*A*(μ*((2^(Q+1)+2^Q)*H*(fee*W))) =
      μ*((2^(Q+1)+2^Q)*H*(fee'*W)) := by dsimp only [fee']; ring
  constructor
  · apply ForcingJet.congr op sub (above.increase eq₁.le)
    exact fun y _ ↦ same y
  · apply ForcingJet.congr op sub (below.increase eq₂.le)
    intro y _
    change (fderiv ℝ G y).adjoint (Δ' y) = a y • (fderiv ℝ G y).adjoint (Δ y)
    rw [same, map_smul]

end MaskedTaylor

section MaskedProjection
set_option backward.isDefEq.respectTransparency false

/-- Pass the actual combined outer strain, including both derivatives
of the partition mask, to the masked physical source. The Taylor costs
are paid once on the original unmasked remainder. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_masked_projection_of_taylor
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M}
    (B : FixedGaussianMaterial site) (a : X → ℝ) (sa : ContDiff ℝ ∞ a)
    (s : {w : ℝ // 0 < w}) (μ : ℝ) (hm : 0 < μ) (slope : site.σ = (s:ℝ)*μ)
    (outer : X → Y) (x u v : X) (m Q steps : ℕ) (b δ : {w : ℝ // 0 < w})
    (db : (B.width:ℝ) ≤ b) (b1 : (b:ℝ) ≤ 1) (fast : (δ:ℝ) ≤ (B.width:ℝ)^2)
    (O : Set X) (op : IsOpen O) (mem : x ∈ O) (target : O ⊆ B.chart.target)
    (fee A H price : ℝ) (hf : 0 ≤ fee) (hH : 0 ≤ H) :
    let S := (B.masked a sa).spatialSite
    let d := (B.width:ℝ)
    let θ := d/b
    let ell : {w : ℝ // 0 < w} := ⟨d^2,pow_pos B.width.property _⟩
    let gain := d^2*θ^steps
    let E := fee*(d^2*θ^(Q+1))
    let G := (s:ℝ)⁻¹ • (site.reference ∘ (B.chart.symm : X → M))
    let Δ := B.spatialSite.localReal-outer
    let fee' := (2:ℝ)^(m+1)*A*fee
    θ^(Q+1) ≤ θ^steps*d^2 →
    ForcingJet (m+1) ell O {x} a A →
    ForcingJet (m+1) ell O {x} Δ E →
    ForcingJet (m+1) ell O {x} (primaryLowered G Δ) (μ*((2^(Q+1)+2^Q)*H*E)) →
    ForcingJet m δ O {x} (μ⁻¹ • ShapeResponse.rawHessian G) H →
    ForcingJet m δ O {x} (fun y ↦ μ⁻¹ * (a y * incrementsCoordinateMetricVariation G outer y u v +
      fderiv ℝ a y u * inner ℝ (primaryLowered G outer y) v +
      fderiv ℝ a y v * inner ℝ (primaryLowered G outer y) u)) (gain*(price*‖u‖*‖v‖)) →
    ForcingJet m δ O {x} (S.sourceProjection site.reference site.σ u v)
      (gain*((price+(2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H*fee')*‖u‖*‖v‖)) := by
  intro S d θ ell gain E G Δ fee' reserve mask pos lower hess outerPrice
  have seen : ({x}:Set X) ⊆ O := singleton_subset_iff.mpr mem
  have paid := Endpoint.charged_masked_taylor_jets B a sa G outer m Q ell O {x} op seen
    A μ H fee θ mask pos lower
  have hA : 0 ≤ A := mask.budget.2.1
  have hf' : 0 ≤ fee' := by dsimp only [fee']; positivity
  let W := fun y ↦ a y • outer y
  rw [slope]
  refine fixedGaussian_sourceProjection_at_joint_square_reserve S S rfl site.reference site.smooth
    s μ hm W x u v m Q steps b δ db b1 fast O op mem target fee' H price hf' hH
    reserve paid.1 paid.2 hess ?_
  apply ForcingJet.congr op seen outerPrice
  intro y hy
  let raw := site.reference ∘ (S.chart.symm : X → M)
  have reg : ContDiffAt ℝ ∞ raw y :=
    ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas S.maximal)).contDiffOn y
      (target hy)).contDiffAt (S.chart.open_target.mem_nhds (target hy))
  have dr := reg.differentiableAt (by simp)
  have dg : DifferentiableAt ℝ G y := dr.const_smul ((s:ℝ)⁻¹)
  have ds := S.local_smooth.1.differentiable (by simp) y
  have dout : DifferentiableAt ℝ outer y := by
    have err := (pos.smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have eq : outer = B.spatialSite.localReal - Δ := by dsimp only [Δ]; abel
    rw [eq]
    exact (B.spatialSite.local_smooth.1.differentiable (by simp) y).sub err
  have da := sa.differentiable (by simp) y
  have dw : DifferentiableAt ℝ W y := da.smul dout
  have scaleD : fderiv ℝ raw y = (s:ℝ) • fderiv ℝ G y := by
    rw [show fderiv ℝ G y = (s:ℝ)⁻¹ • fderiv ℝ raw y from (dr.hasFDerivAt.const_smul _).fderiv,
      smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
  have projection : S.sourceProjection site.reference ((s:ℝ)*μ) u v y =
      μ⁻¹ * incrementsCoordinateMetricVariation G S.localReal y u v := by
    rw [primaryGaussianProjection_metric S site.reference site.smooth ((s:ℝ)*μ) y u v (target hy),
      show incrementsCoordinateMetricVariation raw S.localReal y u v = _ from
        (increments_inducedMetric_hasDerivAt raw S.localReal y u v dr ds).deriv,
      show incrementsCoordinateMetricVariation G S.localReal y u v = _ from
        (increments_inducedMetric_hasDerivAt G S.localReal y u v dg ds).deriv,scaleD]
    simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
    field_simp [s.property.ne',hm.ne'] <;> ring
  have variation (V : X → Y) (dv : DifferentiableAt ℝ V y) :
      incrementsCoordinateMetricVariation G V y u v =
        inner ℝ (fderiv ℝ G y u) (fderiv ℝ V y v) +
        inner ℝ (fderiv ℝ V y u) (fderiv ℝ G y v) :=
    (increments_inducedMetric_hasDerivAt G V y u v dg dv).deriv
  rw [projection, ← Endpoint.charged_mask_metric_variation G outer a y u v dg dout da,
    variation W dw, variation S.localReal ds, variation (W-S.localReal) (dw.sub ds), fderiv_sub dw ds]
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  ring

end MaskedProjection

/-- Restriction keeps both coordinate functions. On the original cutoff
body the restricted chart is still defined, and the cutoff support is
contained in the target of the preferred chart. -/
theorem original_cutoff_of_restricted_chart
    {idx : Type*} [Fintype idx] (ag : BufferedScalarAtlas idx n M)
    (center : idx → M) (domain : idx → Set M)
    (desc : ∀ i, ag.chart i = (chartAt (CriticalEmbedding.E n) (center i)).restr (domain i))
    (i : idx) :
    (ag.chart i : M → CriticalEmbedding.E n) = (extChartAt IM (center i) : M → CriticalEmbedding.E n) ∧
    ((ag.chart i).symm : CriticalEmbedding.E n → M) =
      ((extChartAt IM (center i)).symm : CriticalEmbedding.E n → M) ∧
    (ag.chart i).source ⊆ (extChartAt IM (center i)).source ∧
    (ag.chart i).target ⊆ (extChartAt IM (center i)).target ∧
    tsupport (ag.cutoff i) ⊆ (extChartAt IM (center i)).target ∧
    originalCutoffBody ag center i = ag.observationBody i ∧
    originalCutoffBody ag center i ⊆ (ag.chart i).source := by
  have fw : (ag.chart i : M → CriticalEmbedding.E n) =
      (extChartAt IM (center i) : M → CriticalEmbedding.E n) := by
    rw [desc i] <;> rfl
  have invEq : ((ag.chart i).symm : CriticalEmbedding.E n → M) =
      ((extChartAt IM (center i)).symm : CriticalEmbedding.E n → M) := by
    rw [desc i] <;> rfl
  have src : (ag.chart i).source ⊆ (extChartAt IM (center i)).source := by
    rw [desc i, extChartAt_source]
    intro x hx
    exact hx.1
  have tgt : (ag.chart i).target ⊆ (extChartAt IM (center i)).target := by
    intro y hy
    have h := (extChartAt IM (center i)).map_source (src ((ag.chart i).map_target hy))
    rw [←fw, (ag.chart i).right_inv hy] at h
    exact h
  have body : originalCutoffBody ag center i = ag.observationBody i := by
    exact congrArg (fun f : CriticalEmbedding.E n → M => f '' tsupport (ag.cutoff i)) invEq.symm
  refine ⟨fw,invEq,src,tgt,(ag.supportCutoff i).trans tgt,body,?_⟩
  rw [body]
  exact ag.observationBody_subset_source i

#print axioms original_cutoff_of_restricted_chart

/-- Carry an attained spatial primary to the enumeration used by its charged
site cover. The equalities compare positions after applying the cell masses.
Both sums are transported by the same bijection. Changing the phase register
leaves the observation charts and the reference strain unchanged. -/
def _root_.CriticalEmbedding.Endpoint.SampledPrimaryCosts.charged_reindex
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M} {m d N N' : ℕ} {K fee : ℝ}
    (law : Measure (Fin N)) [IsFiniteMeasure law] (G : GlobalSamplingPrimary (Fin N) n M)
    (wave : Fin N → ℝ)
    (cost : SampledPrimaryCosts (fixedLabelCells N) law id G wave site m d K fee)
    (flat : GlobalSamplingPrimary (Fin N') n M) (wave' : Fin N' → ℝ)
    (e : Fin N' ≃ Fin N) (hw : ∀ a, wave' a = wave (e a))
    (hrs : ∀ a, flat.realPosition a = ((fixedLabelCells N).positions law id G).realPosition (e a))
    (his : ∀ a, flat.imagPosition a = ((fixedLabelCells N).positions law id G).imagPosition (e a))
    (letters : Key → M → ℝ) (freq : Key → ℝ) :
    SampledPrimaryCosts (fixedLabelCells N') (primaryAtomicLaw (fun _ : Fin N' ↦ (1:ℝ))) id
      flat wave' (site.withMaterialPhases letters freq) m d K fee := by
  let cells := fixedLabelCells N'
  let μ := primaryAtomicLaw (fun _ : Fin N' ↦ (1:ℝ))
  have unitMass : cells.weight μ = (fun _ ↦ 1) :=
    funext fun j ↦ primaryAtomicLaw_cell_weight (fun _ : Fin N' ↦ (1:ℝ)) (fun _ ↦ zero_le_one) j
  have same : cells.positions μ id flat = flat := by
    cases flat with
    | mk re im sre sim =>
      simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,
        GlobalSamplingPrimary.reweight,unitMass,id_eq,Real.sqrt_one,one_smul]
  refine ⟨fun b z a ↦ cost.value b z (e a),fun b z k a ↦ cost.error b z k (e a),?_,?_,?_,?_,?_⟩
  · intro a
    rw [hw]
    exact cost.wave_ne (e a)
  · intro b z hz a
    rw [same,hrs a,his a]
    exact cost.native b z hz (e a)
  · intro b z hz a k hk u v
    rw [same,hrs a]
    exact cost.homogeneous b z hz (e a) k hk u v
  · intro b z hz
    exact (congrArg (fun f : ℝ ↦ |Real.sqrt site.amplitude| ^ (1:ℕ)*f)
      (e.sum_comp (cost.value b z))).le.trans (cost.movement b z hz)
  · intro b z hz k hk
    exact (congrArg (fun f : ℝ ↦ |Real.sqrt site.amplitude| ^ (1:ℕ)*f)
      (e.sum_comp (cost.error b z k))).le.trans (cost.comparison b z hz k hk)

#print axioms CriticalEmbedding.Endpoint.SampledPrimaryCosts.charged_reindex

/-- Convert the singleton register of each occupied site to the spatial
primary's product order without choosing a new order of angular slots. -/
def _root_.CriticalEmbedding.Endpoint.chargedSiteSpatialIndex
    (C : Type*) [Fintype C] (slots : ℕ) :
    Fin (Fintype.card (Σ _ : C, Fin 1 × Fin slots)) ≃ Fin (Fintype.card (C × Fin slots)) :=
  let erase : (Σ _ : C, Fin 1 × Fin slots) ≃ C × Fin slots :=
    { toFun := fun j ↦ (j.1,j.2.2)
      invFun := fun j ↦ ⟨j.1,0,j.2⟩
      left_inv := by
        rintro ⟨c,i,j⟩
        have zero : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun _ ↦ rfl }
  (Fintype.equivFin (Σ _ : C, Fin 1 × Fin slots)).symm.trans
    (erase.trans (spatialPrimaryIndex C slots).symm)

theorem _root_.CriticalEmbedding.Endpoint.chargedSiteSpatialIndex_read
    (C : Type*) [Fintype C] (slots : ℕ) (a : Fin (Fintype.card (Σ _ : C, Fin 1 × Fin slots))) :
    let j := (Fintype.equivFin (Σ _ : C, Fin 1 × Fin slots)).symm a
    spatialPrimaryIndex C slots (Endpoint.chargedSiteSpatialIndex C slots a) = (j.1,j.2.2) := by
  intro j
  exact (spatialPrimaryIndex C slots).apply_symm_apply (j.1,j.2.2)

#print axioms CriticalEmbedding.Endpoint.chargedSiteSpatialIndex_read

/-- In product order the spatial quadrature reads a product mass.
In site order the same spatial factor already belongs to the primary.
The singleton register therefore changes neither observed displacement
nor the homogeneous debit, including when a spatial factor is zero. -/
def _root_.CriticalEmbedding.Endpoint.SampledPrimaryCosts.charged_spatial_moments
    {ι C Θ V : Type*} [Fintype ι] [Fintype C] [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {site : MixedPhysicalSite Key ι n M} {m d N : ℕ} {K fee : ℝ}
    {μ : C → Measure Θ} {φ : C → Θ → V}
    (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
    (space : C → ℝ) (nn : ∀ c, 0 ≤ space c)
    (G : C → GlobalSamplingPrimary Θ n M) (wave : C → Fin N → ℝ)
    (cost : SampledPrimaryCosts (fixedLabelCells (Fintype.card (C × Fin N)))
      (spatialPrimaryLaw R space) id (spatialPrimaryRaw R G)
      (fun i ↦ wave (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2) site m d K fee)
    (letters : Key → M → ℝ) (freq : Key → ℝ) :
    let layout := Σ _ : C, Fin 1 × Fin N
    let num := Fintype.card layout
    let enum := (Fintype.equivFin layout).symm
    let chosen := fun c ↦ (R c).positions ((G c).reweight (fun _ ↦ space c))
    let flat : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (chosen (enum j).1).realPosition (enum j).2.2,
       fun j ↦ (chosen (enum j).1).imagPosition (enum j).2.2,
       fun j ↦ (chosen (enum j).1).realSmooth (enum j).2.2,
       fun j ↦ (chosen (enum j).1).imagSmooth (enum j).2.2⟩
    let wave' := fun j ↦ wave (enum j).1 (enum j).2.2
    SampledPrimaryCosts (fixedLabelCells num) (primaryAtomicLaw (fun _ : Fin num ↦ (1:ℝ)))
      id flat wave' (site.withMaterialPhases letters freq) m d K fee := by
  intro layout num enum chosen flat wave'
  refine Endpoint.SampledPrimaryCosts.charged_reindex (spatialPrimaryLaw R space) (spatialPrimaryRaw R G)
    (fun i ↦ wave (spatialPrimaryIndex C N i).1 (spatialPrimaryIndex C N i).2)
    cost flat wave' (Endpoint.chargedSiteSpatialIndex C N) ?_ ?_ ?_ letters freq
  · intro a
    rw [Endpoint.chargedSiteSpatialIndex_read]
    rfl
  · intro a
    rw [spatialPrimary_indexed_positions R space nn G,spatialPrimary_real_position R space nn G,
      Endpoint.chargedSiteSpatialIndex_read]
    let c := (enum a).1
    let j := (enum a).2.2
    change Real.sqrt ((R c).weight j) • (Real.sqrt (space c) • (G c).realPosition ((R c).node j)) =
      Real.sqrt (space c) • (Real.sqrt ((R c).weight j) • (G c).realPosition ((R c).node j))
    exact smul_comm _ _ _
  · intro a
    rw [spatialPrimary_indexed_positions R space nn G,spatialPrimary_imag_position R space nn G,
      Endpoint.chargedSiteSpatialIndex_read]
    let c := (enum a).1
    let j := (enum a).2.2
    change Real.sqrt ((R c).weight j) • (Real.sqrt (space c) • (G c).imagPosition ((R c).node j)) =
      Real.sqrt (space c) • (Real.sqrt ((R c).weight j) • (G c).imagPosition ((R c).node j))
    exact smul_comm _ _ _

#print axioms CriticalEmbedding.Endpoint.SampledPrimaryCosts.charged_spatial_moments

private theorem split_primary_mass {Θ : Type*} (G : GlobalSamplingPrimary Θ n M)
    (space density strength : ℝ) (hs : 0 ≤ space) :
    G.reweight (fun _ ↦ space*density*strength) =
      (G.reweight (fun _ ↦ 1*density*strength)).reweight (fun _ ↦ space) := by
  cases G with
  | mk re im sre sim =>
    simp only [GlobalSamplingPrimary.reweight,one_mul,mul_assoc,Real.sqrt_mul hs,mul_smul]

/-- Separate the lattice mass from a charged Gaussian at its original
center. Keeping the unit-space primary leaves the sheet density, material
amplitude and solved intensity in the sampled field. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_grid_spatial_mass
    {ι : Type*} [Fintype ι] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (i : ↥E₀.labels) (d : ℝ) (hd : 0 < d) (step : {s : ℝ // 0 < s})
    (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
    let a := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let c := physicalLatticeSite (step:ℝ) a.2.val
    E₀.chargedGridPrimary R order p C par band i d step l =
      (E₀.chargedBandPrimary R order p C par band i a.1 d 1 c).reweight
        (fun _ ↦ ((step:ℝ)/d)^n) := by
  intro a c
  exact split_primary_mass _ (((step:ℝ)/d)^n) ((R i.val).packet.density a.1 : ℝ)
    (max 0 (E₀.actualStrength R order p C i a.1 d c))
    (pow_nonneg (div_nonneg step.property.le hd.le) n)

#print axioms CriticalEmbedding.Endpoint.charged_grid_spatial_mass

/-- With the elected mesh the separated factor is precisely the
spatial mass used in the primary moment law with exponent β. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_grid_measured_positions
    {ι : Type*} [Fintype ι] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (i : ↥E₀.labels) (d : ℝ) (hd : 0 < d) (step : {s : ℝ // 0 < s})
    (spacing : (step:ℝ) = d * site.amplitude^par.β)
    (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
    let a := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let c := physicalLatticeSite (step:ℝ) a.2.val
    E₀.chargedGridPrimary R order p C par band i d step l =
      (E₀.chargedBandPrimary R order p C par band i a.1 d 1 c).reweight
        (fun _ ↦ site.amplitude^((n:ℝ)*par.β)) := by
  intro a c
  have ratio : (step:ℝ) / d = site.amplitude^par.β :=
    (div_eq_iff hd.ne').mpr (spacing.trans (mul_comm _ _))
  have mass : ((step:ℝ) / d)^n = site.amplitude^((n:ℝ)*par.β) := by
    rw [ratio,← Real.rpow_mul_natCast site.positive.le,mul_comm par.β]
  have eq := Endpoint.charged_grid_spatial_mass R E₀ order p C par band i d hd step l
  dsimp only at eq
  rw [mass] at eq
  exact eq

#print axioms CriticalEmbedding.Endpoint.charged_grid_measured_positions

private theorem primary_positions_ext {Θ : Type*} {P Q : GlobalSamplingPrimary Θ n M}
    (re : P.realPosition = Q.realPosition) (im : P.imagPosition = Q.imagPosition) : P = Q := by
  cases P with
  | mk a b sa sb =>
    cases Q with
    | mk c d sc sd =>
      change a = c at re
      change b = d at im
      subst c
      subst d
      rfl

/-- Read the original angular labels with their actual site-dependent
types. Moving the spatial mass into the atomic law preserves the two
position fields, including all cutoffs and the order of repeated nodes. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_site_product_positions
    {I₁ : Type*} [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (G : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (space : ∀ i, Fin (points i) → ℝ) (nn : ∀ i l, 0 ≤ space i l) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let num := Fintype.card layout
    let enum : Fin num ≃ layout := (Fintype.equivFin layout).symm
    let rawAt := fun a : layout ↦ (G a.1.1 a.1.2).select (atoms a.1.1 a.1.2).point
    let mass := fun j : Fin num ↦
      space (enum j).1.1 (enum j).1.2 * (atoms (enum j).1.1 (enum j).1.2).weight (enum j).2.2
    let chosen := fun a : layout ↦ (atoms a.1.1 a.1.2).positions
      ((G a.1.1 a.1.2).reweight (fun _ ↦ space a.1.1 a.1.2))
    let raw : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (rawAt (enum j)).realPosition (enum j).2.2,
       fun j ↦ (rawAt (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (rawAt (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (rawAt (enum j)).imagSmooth (enum j).2.2⟩
    let flat : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (chosen (enum j)).realPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagSmooth (enum j).2.2⟩
    (fixedLabelCells num).positions (primaryAtomicLaw mass) id raw = flat := by
  intro layout num enum rawAt mass chosen raw flat
  have nonneg : ∀ a, 0 ≤ mass a := fun j ↦
    mul_nonneg (nn _ _) ((atoms (enum j).1.1 (enum j).1.2).positive (enum j).2.2).le
  have weights : (fixedLabelCells num).weight (primaryAtomicLaw mass) = mass :=
    funext (primaryAtomicLaw_cell_weight mass nonneg)
  unfold MeanSamplingCells.positions
  rw [weights]
  apply primary_positions_ext
  · funext j
    let a := enum j
    let w := (atoms a.1.1 a.1.2).weight a.2.2
    let v := (rawAt a).realPosition a.2.2
    change Real.sqrt (space a.1.1 a.1.2*w) • v = Real.sqrt w • (Real.sqrt (space a.1.1 a.1.2) • v)
    rw [Real.sqrt_mul (nn _ _),mul_smul,smul_comm]
  · funext j
    let a := enum j
    let w := (atoms a.1.1 a.1.2).weight a.2.2
    let v := (rawAt a).imagPosition a.2.2
    change Real.sqrt (space a.1.1 a.1.2*w) • v = Real.sqrt w • (Real.sqrt (space a.1.1 a.1.2) • v)
    rw [Real.sqrt_mul (nn _ _),mul_smul,smul_comm]

#print axioms CriticalEmbedding.Endpoint.charged_site_product_positions

/-- Transport the same cover, including both charged constants, across an
identification of full labelled weights. -/
private theorem transport_primary_cover
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M}
    {U V : MixedPhysicalWeight Key n M} (eq : U = V) (C : MixedPrimaryCover site U) :
    ∃ C' : MixedPrimaryCover site V, HEq C' C ∧ C'.countRate = C.countRate ∧ C'.loss = C.loss := by
  cases eq
  exact ⟨C,HEq.rfl,rfl,rfl⟩

/-- Index the charged sites in their original order. The site singleton in
the register is retained. Reading the already weighted atoms against unit
masses gives exactly the selected labelled weight, so the original covering
and its two prices are still available for the primary return. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_site_primary_selected
    {ι I₁ : Type*} [Fintype ι] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key ι n M) (m d : ℕ) (K fee : ℝ) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let num := Fintype.card layout
    let enum : Fin num ≃ layout := (Fintype.equivFin layout).symm
    let chosen := fun a : layout ↦ (atoms a.1.1 a.1.2).positions (prim a.1.1 a.1.2)
    let flat : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (chosen (enum j)).realPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagSmooth (enum j).2.2⟩
    let wave := fun j : Fin num ↦ waves ⟨(enum j).1,(enum j).2.2⟩
    let cells := fixedLabelCells num
    let law := primaryAtomicLaw (fun _ : Fin num ↦ (1:ℝ))
    let U : MixedPhysicalWeight Key n M :=
      ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    ∀ cost : SampledPrimaryCosts cells law id flat wave site m d K fee,
      let V := (cost.components cells law id flat wave).selected
      U = V ∧ ∀ C : MixedPrimaryCover site U, ∃ C' : MixedPrimaryCover site V,
        HEq C' C ∧ C'.countRate = C.countRate ∧ C'.loss = C.loss := by
  intro layout num enum chosen flat wave cells law U cost V
  have unitMass : cells.weight law = (fun _ ↦ 1) :=
    funext fun j ↦ primaryAtomicLaw_cell_weight (fun _ : Fin num ↦ (1:ℝ)) (fun _ ↦ zero_le_one) j
  have identity (P : GlobalSamplingPrimary (Fin num) n M) : cells.positions law id P = P := by
    cases P with
    | mk re im sre sim =>
      simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,
        GlobalSamplingPrimary.reweight,unitMass,id_eq,Real.sqrt_one,one_smul]
  let pack (P : GlobalSamplingPrimary (Fin num) n M) : MixedPhysicalWeight Key n M :=
    ⟨⟨num,0,P.realPosition,P.imagPosition,contMDiff_const,P.realSmooth,wave⟩,sampledPrimaryLabel⟩
  have eq : U = V := by
    change pack flat = pack (cells.positions law id flat)
    exact congrArg pack (identity flat).symm
  exact ⟨eq,fun C ↦ transport_primary_cover eq C⟩

#print axioms CriticalEmbedding.Endpoint.charged_site_primary_selected


/-- On a fixed source chart, a different Gaussian presentation of the
same real field has the same strain germ, including at cutoff boundaries. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_projection_germ_of_same_position
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M}
    (B C : FixedGaussianMaterial site) (source : B.source = C.source)
    (same : B.onManifold B.nativeReal = C.onManifold C.nativeReal)
    (x : X) (hx : x ∈ B.chart.target) (u v : X) :
    B.spatialSite.sourceProjection site.reference site.σ u v =ᶠ[𝓝 x]
      C.spatialSite.sourceProjection site.reference site.σ u v := by
  have charts : B.spatialSite.chart = C.spatialSite.chart := congrArg site.chart source
  have fields : B.spatialSite.realPosition = C.spatialSite.realPosition := same
  filter_upwards [B.spatialSite.chart.open_target.mem_nhds hx] with y hy
  have hy' : y ∈ C.spatialSite.chart.target := by rw [← charts]; exact hy
  rw [← B.spatialSite.sourceProjection_eqOn site.reference site.σ u v hy,
    ← C.spatialSite.sourceProjection_eqOn site.reference site.σ u v hy', charts, fields]

#print axioms CriticalEmbedding.Endpoint.charged_projection_germ_of_same_position

/-- Normalize the local projection bounds on the very materials being
counted. The original price, widths, body and label enumeration are retained. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_rows_of_local_projection_jets
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M} {num : ℕ}
    (B : Fin num → FixedGaussianMaterial site) (m S : ℕ) (buffer : {w : ℝ // 0 < w}) (E : ℝ≥0)
    (localPrice : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v : X,
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          ((B a).spatialSite.sourceProjection site.reference site.σ u v)
          ((((B a).width:ℝ)^2*(((B a).width:ℝ)/buffer)^S)*((E:ℝ)*‖u‖*‖v‖))) :
    ∃ row : Fin num → X → X → X → ℝ,
      (∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
        site.reference site.σ u v =ᶠ[𝓝 x] ((((B a).width:ℝ)^2)*(((B a).width:ℝ)/buffer)^S) • row a u v) ∧
      (∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x) ∧
      (∀ a : Fin num, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
        site.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖) := by
  let gain := fun a : Fin num ↦ ((B a).width:ℝ)^2*(((B a).width:ℝ)/buffer)^S
  let row := fun (a : Fin num) (u v : X) ↦
    (gain a)⁻¹ • (B a).spatialSite.sourceProjection site.reference site.σ u v
  have hg (a : Fin num) : 0 < gain a :=
    mul_pos (pow_pos (B a).width.property _) (pow_pos (div_pos (B a).width.property buffer.property) _)
  have paid (a : Fin num) (x : X) (hx : x ∈ (B a).body) (u v : X) :
      ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x} (row a u v) ((E:ℝ)*‖u‖*‖v‖) := by
    obtain ⟨O,op,mem,native⟩ := localPrice a x hx u v
    change ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
      ((B a).spatialSite.sourceProjection site.reference site.σ u v) (gain a * ((E:ℝ)*‖u‖*‖v‖)) at native
    have normalized := ForcingJet.scale op (singleton_subset_iff.mpr mem) (gain a)⁻¹ native
    exact ⟨O,op,mem,by
      simpa only [row,abs_of_pos (inv_pos.mpr (hg a)),← mul_assoc,inv_mul_cancel₀ (hg a).ne',one_mul]
        using normalized⟩
  refine ⟨row,?_,?_,?_⟩
  · intro a x _ u v
    have identity : (B a).spatialSite.sourceProjection site.reference site.σ u v = gain a • row a u v := by
      simp [row,smul_smul,(hg a).ne']
    exact Filter.Eventually.of_forall (congrFun identity)
  · intro a x hx u v
    obtain ⟨O,op,mem,jet⟩ := paid a x hx u v
    exact (jet.smooth.contDiffAt (op.mem_nhds mem)).of_le (by simp)
  · intro a x hx k hk u v
    obtain ⟨_,_,_,jet⟩ := paid a x hx u v
    exact jet.budget.2.2 k hk x (mem_singleton x)

#print axioms CriticalEmbedding.Endpoint.charged_rows_of_local_projection_jets

/-- Local counts, source projections and the two actual position fields pay
for the primary on the original site enumeration. The selected weight
retains its labels, so a cover and its return stages can use that weight. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_site_primary_of_observed_gain
    {ι I₁ : Type*} [Fintype ι] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key ι n M) (m d S : ℕ) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let num := Fintype.card layout
    let enum : Fin num ≃ layout := (Fintype.equivFin layout).symm
    let chosen := fun a : layout ↦ (atoms a.1.1 a.1.2).positions (prim a.1.1 a.1.2)
    let flat : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (chosen (enum j)).realPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagSmooth (enum j).2.2⟩
    let wave := fun j : Fin num ↦ waves ⟨(enum j).1,(enum j).2.2⟩
    let cells := fixedLabelCells num
    let law := primaryAtomicLaw (fun _ : Fin num ↦ (1:ℝ))
    let U : MixedPhysicalWeight Key n M :=
      ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    ∀ (B : Fin num → FixedGaussianMaterial site) (t : Fin num → ℝ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin num, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a : Fin num ↦ (B a).source) (fun a ↦ (B a).body) b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*site.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin num, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (((B a).width:ℝ)^2) (quarticFeedbackOrder m d))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin num, ((B a).width:ℝ) ≤ 1) (band : ∀ a, site.δ ≤ ((B a).width:ℝ)^2)
    (buffer : {v : ℝ // 0 < v}) (sourceGain : ∀ a : Fin num,
      ((B a).width:ℝ)^2*(((B a).width:ℝ)/buffer)^S ≤ site.amplitude^(2:ℝ))
    (row : Fin num → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      site.reference site.σ u v =ᶠ[𝓝 x] ((((B a).width:ℝ)^2)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      site.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (hw : ∀ a, wave a = ((B a).width:ℝ)^2)
    (re : ∀ a, flat.realPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (im : ∀ a, flat.imagPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)),
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m d
    let K := A*(packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape)
    let fee := A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E)
    ∃ P : PrimaryFeedbackComponents site m K.toNNReal fee.toNNReal, P.selected = U := by
  intro layout num enum chosen flat wave cells law U B t δ ν hδ hν reserve tags halo radius freq shape E
    intensity count raw profile frequency small band buffer sourceGain row reconstructed regular jet hw re im A g K fee
  have unitMass : cells.weight law = (fun _ ↦ 1) :=
    funext fun j ↦ primaryAtomicLaw_cell_weight (fun _ : Fin num ↦ (1:ℝ)) (fun _ ↦ zero_le_one) j
  have identity (P : GlobalSamplingPrimary (Fin num) n M) : cells.positions law id P = P := by
    cases P with
    | mk r₀ i₀ sr si =>
      simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,
        GlobalSamplingPrimary.reweight,unitMass,id_eq,Real.sqrt_one,one_smul]
  let paid : SampledPrimaryCosts cells law id flat wave site m d K fee := by
    rw [show wave = (fun a ↦ ((B a).width:ℝ)^2) from funext hw]
    exact spatialPrimaryCosts_of_counted_atoms_direct site B t law flat m d S δ ν hδ hν reserve
      tags halo radius freq shape E intensity count raw profile frequency small band buffer sourceGain row
      reconstructed regular jet (fun a ↦ (congrArg (fun P : GlobalSamplingPrimary (Fin num) n M ↦ P.realPosition a) (identity flat)).trans (re a))
      (fun a ↦ (congrArg (fun P : GlobalSamplingPrimary (Fin num) n M ↦ P.imagPosition a) (identity flat)).trans (im a))
  let sampled := paid.components cells law id flat wave
  let P : PrimaryFeedbackComponents site m K.toNNReal fee.toNNReal :=
    { sampled with
      movement := fun a z hz ↦ (sampled.movement a z hz).trans (mul_le_mul_of_nonneg_right
        (Real.le_coe_toNNReal _) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
          (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)))
      comparison := fun a z hz k hk ↦ (sampled.comparison a z hz k hk).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (Real.rpow_nonneg site.positive.le _)) }
  exact ⟨P,(Endpoint.charged_site_primary_selected atoms prim waves site m d K fee paid).1.symm⟩

#print axioms CriticalEmbedding.Endpoint.charged_site_primary_of_observed_gain

/-- The standard-state buffer is one sufficient way to pay the observed gain. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_site_primary_of_counted_atoms
    {ι I₁ : Type*} [Fintype ι] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key ι n M) (m d r S : ℕ) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let num := Fintype.card layout
    let enum : Fin num ≃ layout := (Fintype.equivFin layout).symm
    let chosen := fun a : layout ↦ (atoms a.1.1 a.1.2).positions (prim a.1.1 a.1.2)
    let flat : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (chosen (enum j)).realPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagSmooth (enum j).2.2⟩
    let wave := fun j : Fin num ↦ waves ⟨(enum j).1,(enum j).2.2⟩
    let cells := fixedLabelCells num
    let law := primaryAtomicLaw (fun _ : Fin num ↦ (1:ℝ))
    let U : MixedPhysicalWeight Key n M :=
      ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    ∀ (B : Fin num → FixedGaussianMaterial site) (t : Fin num → ℝ)
    (depthPaid : nativeGridFeedbackDepth n r+1 ≤ S)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin num, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a : Fin num ↦ (B a).source) (fun a ↦ (B a).body) b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*site.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin num, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (((B a).width:ℝ)^2) (quarticFeedbackOrder m d))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin num, ((B a).width:ℝ) ≤ 1) (band : ∀ a, site.δ ≤ ((B a).width:ℝ)^2)
    (buffer : {v : ℝ // 0 < v}) (bufferRatio : ∀ a : Fin num, ((B a).width:ℝ)/buffer ≤ site.amplitude^(physicalFeedbackMargin r))
    (row : Fin num → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      site.reference site.σ u v =ᶠ[𝓝 x] ((((B a).width:ℝ)^2)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      site.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (hw : ∀ a, wave a = ((B a).width:ℝ)^2)
    (re : ∀ a, flat.realPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (im : ∀ a, flat.imagPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)),
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m d
    let K := A*(packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape)
    let fee := A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E)
    ∃ P : PrimaryFeedbackComponents site m K.toNNReal fee.toNNReal, P.selected = U := by
  intro layout num enum chosen flat wave cells law U B t depthPaid δ ν hδ hν reserve tags halo radius freq shape E
    intensity count raw profile frequency small band buffer bufferRatio row reconstructed regular jet hw re im A g K fee
  have sourceGain (a : Fin num) :
      ((B a).width:ℝ)^2*(((B a).width:ℝ)/buffer)^S ≤ site.amplitude^(2:ℝ) := by
    have bought : 2 ≤ physicalFeedbackMargin r*(S:ℝ) := by
      have low := (nativeGridFeedbackDepth_spec n r).1
      have high := mul_le_mul_of_nonneg_left (show ((nativeGridFeedbackDepth n r+1:ℕ):ℝ) ≤ S by exact_mod_cast depthPaid)
        (physicalFeedbackMargin_pos r).le
      linarith only [low,high]
    exact (spatialPrimary_depth_ratio site.positive site.small (sq_nonneg _) (pow_le_one₀ (B a).width.property.le (small a))
      (B a).width.property.le buffer.property (bufferRatio a) S bought).2
  exact Endpoint.charged_site_primary_of_observed_gain atoms prim waves site m d S
    B t δ ν hδ hν reserve tags halo radius freq shape E intensity count raw profile frequency
    small band buffer sourceGain row reconstructed regular jet hw re im

#print axioms CriticalEmbedding.Endpoint.charged_site_primary_of_counted_atoms

/-- The actual product-law prices supply the primary of the material
continuation, with no change of phase, spatial site, label, or price.
In particular a previously constructed cover can be used verbatim. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_site_primary_of_product_cost
    {ι I₁ : Type*} [Fintype ι] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (G : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (space : ∀ i, Fin (points i) → ℝ) (nn : ∀ i l, 0 ≤ space i l)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key ι n M) (m d : ℕ) (K fee : ℝ) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let num := Fintype.card layout
    let enum : Fin num ≃ layout := (Fintype.equivFin layout).symm
    let rawAt := fun a : layout ↦ (G a.1.1 a.1.2).select (atoms a.1.1 a.1.2).point
    let mass := fun j : Fin num ↦
      space (enum j).1.1 (enum j).1.2 * (atoms (enum j).1.1 (enum j).1.2).weight (enum j).2.2
    let raw : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (rawAt (enum j)).realPosition (enum j).2.2,
       fun j ↦ (rawAt (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (rawAt (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (rawAt (enum j)).imagSmooth (enum j).2.2⟩
    let wave := fun j : Fin num ↦ waves ⟨(enum j).1,(enum j).2.2⟩
    let prim := fun i l ↦ (G i l).reweight (fun _ ↦ space i l)
    let U : MixedPhysicalWeight Key n M :=
      ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    ∀ cost : SampledPrimaryCosts (fixedLabelCells num) (primaryAtomicLaw mass) id raw wave site m d K fee,
      let V := (cost.components (fixedLabelCells num) (primaryAtomicLaw mass) id raw wave).selected
      U = V ∧ ∀ C : MixedPrimaryCover site U, ∃ C' : MixedPrimaryCover site V,
        HEq C' C ∧ C'.countRate = C.countRate ∧ C'.loss = C.loss := by
  intro layout num enum rawAt mass raw wave prim U cost V
  let pack (P : GlobalSamplingPrimary (Fin num) n M) : MixedPhysicalWeight Key n M :=
    ⟨⟨num,0,P.realPosition,P.imagPosition,contMDiff_const,P.realSmooth,wave⟩,sampledPrimaryLabel⟩
  have same := Endpoint.charged_site_product_positions atoms G space nn
  dsimp only at same
  have eq : U = V := congrArg pack same.symm
  exact ⟨eq,fun C ↦ transport_primary_cover eq C⟩

#print axioms CriticalEmbedding.Endpoint.charged_site_primary_of_product_cost

/-- Decode the physical address of a registered lattice letter, down to the
original Haar sample. The normal row and its stress metric belong to the
owner chart recorded in the register. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_grid_ordinary_address
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M} {owner : M → ι}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order : ℕ) (step : {s : ℝ // 0 < s}) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let layout := Σ p : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ a : Fin (Fintype.card layout),
      let node := (Fintype.equivFin layout).symm a
      let i := node.1.1
      let key := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
      let c := physicalLatticeSite (step : ℝ) key.2.val
      let P := (R i.val).packet
      let θ := (atoms i node.1.2).point node.2.2
      let t := P.key key.1 θ
      let field := P.original key.1
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • t.val)
      E₀.chargedGridPhaseData R order step d atoms a = (owner i.val,c,ξ) ∧
        c ∈ P.window ∧ (R i.val).normal.metric c = met := by
  classical
  intro layout a node i key c P θ t field ξ
  have hc : c ∈ (R i.val).active := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property
  refine ⟨?_,(R i.val).subset hc,congrFun (R i.val).metric_eq c⟩
  change (owner i.val,c,(R i.val).ground.gate c • ξ) = (owner i.val,c,ξ)
  rw [((R i.val).ground.plateau c (subset_closure hc)).eq_of_nhds,one_smul]

#print axioms CriticalEmbedding.Endpoint.charged_grid_ordinary_address


section ChargedOrdinaryTransport

open Matrix MvPolynomial
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
set_option backward.isDefEq.respectTransparency false

/-- At the purchased angle, keep the original graph coordinates and continue
the kernel basis by the moving material projection. A single image pivot
works at every transport order. The denominator bound retains the actual
spectral margin of this sample. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_ordinary_transport_coefficients
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    {N : NormalMeanChart S q F e σ} {y : X}
    (P : MaterialHaarRoom law body N y) (j : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j) (P.arity j))
    (standard : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    {ε : ℝ} (positive : 0 < ε) (selected : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε) :
    let field := P.original j
    let pt := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let right := field.angular.right pt
    let left := field.angular.left pt
    let H := field.angular.hessian pt
    let physical := field.angular.physical pt (field.inside c hc t)
    let basis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (P.menu c hc).coordinates.symm.toLinearEquiv
    let pair := nativePhysicalPair N.stress (N.metric c) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (N.row c) (fderiv ℝ N.row c) ξ right left
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
    let rows := materialKernelRows N c basis
    let L : Matrix (Fin 2) (Fin n) ℂ := fun i a ↦
      (actualLeftCoordinates (N.row c) basis left (fun i ↦ (physical.2.1 i).1) i a : ℂ)
    let B := nativeRightColumn right
    let T := physicalStressArrays N.stress (F ∘ (e.symm : X → M)) rows ξ
    let A := Complex.I • T.carrier c
    let W := physicalCoframe H physical.2.2.1 physical.2.2.2.2.1
    let op := (T.inCoframe W (nativeRoot H)).operators 1 (whitenedHessian H) (W c)
    let rank := finrank ℂ A.mulVecLin.range
    finrank ℝ (mixedStressPencil N.stress (N.row c) ξ).ker = 2 →
      ∃ (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ),
        probe*A*cols = 1 ∧ rank+2 = n ∧
        (spectralMinus (gramCross Z) (gramDet Z) < 0 ∧ ∀ a b : ℕ,
          |spectralMinus (gramCross Z) (gramDet Z)| * ε/((a:ℝ)+1)^2 ≤
            |((a:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
              ((b:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)|) ∧
        ∀ order : ℕ,
          let vs := transportCoefficients op A L B 1 (realMatrixC (nativeRoot H)*pair.1) order
            (pivotComplement probe cols A)
          vs.length = order+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish op vs ∧
            ∀ u : Fin vs.length, ∀ i, (vs.get u i).totalDegree ≤ 3*order := by
  intro field pt ξ right left H physical basis pair Z rows L B T A W op rank ordinary
  have sample : NativePhysicalSampleAt N.stress (N.metric c) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (N.row c) (fderiv ℝ N.row c) ξ right left H := by
    rw [← standard]
    exact physical
  have dim : finrank ℝ (N.row c).ker = n := by
    simpa only [finrank_euclideanSpace_fin] using (P.menu c hc).coordinates.toLinearEquiv.finrank_eq
  have rk : rank+2 = n := ordinary_physical_symbol_rank N c (P.inDomain hc) ξ right left H sample basis dim ordinary
  obtain ⟨probe,cols,pivotId⟩ := exists_fixed_image_pivot A
  have gap : spectralMinus (gramCross Z) (gramDet Z) < 0 ∧ ∀ a b : ℕ,
      |spectralMinus (gramCross Z) (gramDet Z)| * ε/((a:ℝ)+1)^2 ≤
        |((a:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
          ((b:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)| := by
    dsimp only [Z,pair]
    rw [← standard]
    have h := P.pure_draw_transport j c hc t positive selected
    exact ⟨h.1,h.2.1⟩
  refine ⟨probe,cols,pivotId,rk,gap,?_⟩
  intro order vs
  have invertible : (probe*A*cols).det ≠ 0 := by rw [pivotId,Matrix.det_one]; exact one_ne_zero
  have card : n ≤ Fintype.card (Fin rank)+2 := by rw [Fintype.card_fin]; exact rk.ge
  have reserve (u : ℕ) (_ : u ≤ 3*order+n) (v : ℕ) (_ : v ≤ 3*order+n) :
      ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
        ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z) ≠ 0 := by
    apply abs_pos.mp
    have hden : 0 < ((u:ℝ)+1)^2 := by positivity
    exact lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr gap.1.ne) positive) hden) (gap.2 u v)
  obtain ⟨count,graded,vanish⟩ := ordinary_pivot_transport_cancellations N order c (P.inDomain hc)
    ξ right left H sample basis dim ordinary probe cols invertible card reserve
  exact ⟨count,graded,vanish,receiver_transport_cap vs graded order count.le⟩

#print axioms CriticalEmbedding.Endpoint.charged_ordinary_transport_coefficients

end ChargedOrdinaryTransport

section TaylorPivotPrice

open scoped InnerProductSpace ComplexOrder Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local notation "Wpos" => {r : ℝ // 0 < r}

/-- The two physical directions are read with the already defined stress
reader of this material. No separate bound for the basis is needed. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_pivot_slot_bound
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (u w : X) :
    ‖j.symm (symmetricSquareProduct X u w)‖ ≤ ‖normalMeanStressReader j‖ * ‖u‖ * ‖w‖ := by
  let t := j.symm (symmetricSquareProduct X u w)
  let f := InnerProductSpace.toDual ℝ S t
  let R := normalMeanStressReader j
  change ‖t‖ ≤ ‖R‖ * ‖u‖ * ‖w‖
  by_cases hz : t = 0
  · rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have nf : ‖f‖ = ‖t‖ := (InnerProductSpace.toDual ℝ S).norm_map t
  calc
    ‖t‖ * ‖t‖ = ‖inner ℝ t t‖ := by
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    _ = ‖R f u w‖ := rfl
    _ ≤ ‖R f u‖*‖w‖ := (R f u).le_opNorm w
    _ ≤ ‖R f‖*‖u‖*‖w‖ := mul_le_mul_of_nonneg_right ((R f).le_opNorm u) (norm_nonneg _)
    _ ≤ ‖R‖*‖f‖*‖u‖*‖w‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (R.le_opNorm f) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [nf]; ring

/-- Normalize the joint outer price of the ordinary pivot. The material
bounds fix the price before the matrix, center, width, direction pair
and observer are chosen. Whitening supplies the same damping floor for
every matrix. This also applies directly to the joint projection on the
transported physical chart. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_charged_pivot_outer_price
    {S κ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype κ] (j : S ≃ₗ[ℝ] SymmetricSquare X) (J order N : ℕ)
    (V Wmax : ℝ) (hV : 1 ≤ V) (Cmax C₀max Pmax amax cutmax tailmax : ℝ≥0) :
    ∃ E₀ : ℝ≥0, ∀ (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H)
      (hp : (CriticalEmbedding.NewBatch06.phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X),
    let W := physicalCoframe H hs hp
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    1 + ‖ξ'‖ + 2*‖primaryHessian H'‖ ≤ V → ‖W.toContinuousLinearMap‖ ≤ Wmax →
    ∀ C ∈ Icc (0:ℝ) Cmax, ∀ C₀ ∈ Icc (0:ℝ) C₀max, ∀ P ∈ Icc (0:ℝ) Pmax,
    ∀ amp ∈ Icc (0:ℝ) amax, ∀ cut ∈ Icc (0:ℝ) cutmax, ∀ tail ∈ Icc (0:ℝ) tailmax,
    ∀ z x : X, ∀ v d b : Wpos, (d:ℝ) ≤ 1 → (v:ℝ) ≤ (d:ℝ)^2 →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ^(N+1) ≤ ((d:ℝ)/(b:ℝ))^order → ∀ u w : X,
    let t := j.symm (symmetricSquareProduct X u w)
    let y₀ := primaryNormalized 1 (W z) d (W x)
    let cost := (max 1 ‖W.toContinuousLinearMap‖)^J*
      physicalPrimaryStressPrice J order 1 H' ξ' (W z) (W x) d v b C C₀ (amp*(1+‖y₀‖)^(3*order+1))
    (2:ℝ)^J*cut*(2*∑ _a : κ,(2:ℝ)^J*(‖t‖*P)*cost)+2*(‖t‖*(tail*((d:ℝ)^2*ρ^(N+1)))) ≤
      ((d:ℝ)^2*((d:ℝ)/(b:ℝ))^order)*((E₀:ℝ)*‖u‖*‖w‖) := by
  obtain ⟨U,hU,price⟩ := exists_physical_stress_gaussian_price (n:=n) J order 1 V (1/2)
    Cmax C₀max amax hV (by norm_num) Cmax.property C₀max.property amax.property
  let R := ‖normalMeanStressReader j‖
  let M₀ := (max 1 Wmax)^J*U
  let E₀ := (2:ℝ)^J*(cutmax:ℝ)*(2*(Fintype.card κ:ℝ)*((2:ℝ)^J*(R*(Pmax:ℝ))*M₀))+2*(R*(tailmax:ℝ))
  have wm : 0 ≤ max 1 Wmax := zero_le_one.trans (le_max_left _ _)
  have m0 : 0 ≤ M₀ := mul_nonneg (pow_nonneg wm _) hU.le
  have r0 : 0 ≤ R := norm_nonneg _
  refine ⟨⟨E₀,by dsimp only [E₀]; positivity⟩,?_⟩
  intro H hs hp ξ W H' ξ' freq coframe C hC C₀ h₀ P hP amp ha cut hc tail ht
    z x v d b d1 fast ρ hr small u w t y₀ cost
  let gain := (d:ℝ)^2*((d:ℝ)/(b:ℝ))^order
  have hd := d.property
  have hb := b.property
  have g0 : 0 ≤ gain := by dsimp only [gain]; positivity
  have unit (y : X) : (1/2:ℝ)*‖y‖^2 ≤ primaryDamping H' y := by
    rw [whitened_primary_damping H hs hp y]
    linarith
  have raw := price H' ξ' freq unit (W z) (W x) d v b d1 fast
  have decay : Real.exp (-((1/2:ℝ)/2)*‖siteOffset d (W x) (W z)‖^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  have shrink : ((d:ℝ)^2*((d:ℝ)/(b:ℝ))^order*(d:ℝ))*U*
      Real.exp (-((1/2:ℝ)/2)*‖siteOffset d (W x) (W z)‖^2) ≤ gain*U :=
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg g0 hd.le) hU.le) decay).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right g0 d1) hU.le)
  have fixed : physicalPrimaryStressPrice J order 1 H' ξ' (W z) (W x) d v b C C₀
      (amp*(1+‖y₀‖)^(3*order+1)) ≤ gain*U := by
    apply le_trans _ (raw.trans shrink)
    have ac := ha.1
    have cc := hC.1
    have zero := h₀.1
    unfold physicalPrimaryStressPrice observerGrowth carrierJetRadius
    dsimp only [y₀]
    gcongr <;> first | exact hC.2 | exact h₀.2 | exact ha.2 | positivity
  have upper : cost ≤ M₀*gain := by
    have wj := pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max_left 1 coframe) J
    calc
      _ ≤ (max 1 ‖W.toContinuousLinearMap‖)^J*(gain*U) :=
        mul_le_mul_of_nonneg_left fixed (pow_nonneg (le_max_of_le_left zero_le_one) _)
      _ ≤ (max 1 Wmax)^J*(gain*U) := mul_le_mul_of_nonneg_right wj (mul_nonneg g0 hU.le)
      _ = _ := by dsimp only [M₀]; ring
  have slot : ‖t‖ ≤ R*‖u‖*‖w‖ := Endpoint.charged_pivot_slot_bound j u w
  have pp := hP.1
  have cc := hc.1
  have tt := ht.1
  have cost0 : 0 ≤ cost := by
    have ac := ha.1
    have cc' := hC.1
    have zc := h₀.1
    dsimp only [cost,physicalPrimaryStressPrice,observerGrowth,carrierJetRadius]
    positivity
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ (2:ℝ)^J*(cutmax:ℝ)*(2*((Fintype.card κ:ℝ)*((2:ℝ)^J*((R*‖u‖*‖w‖)*(Pmax:ℝ))*(M₀*gain))))+
        2*((R*‖u‖*‖w‖)*((tailmax:ℝ)*((d:ℝ)^2*((d:ℝ)/(b:ℝ))^order))) := by
      gcongr <;> first | exact hc.2 | exact ht.2 | exact hP.2 | exact upper | exact slot | exact small | positivity
    _ = _ := by change _ = gain*(E₀*‖u‖*‖w‖); dsimp only [E₀,gain]; ring

end TaylorPivotPrice

/-- The positive doubled letter of the selected first weight is sent through the
ordinary inverse on its own room. The projected inhomogeneous source and both
remainder operators use the same four Schwartz fields at the sampled wavelength. -/
theorem _root_.CriticalEmbedding.Endpoint.sampled_primary_double_ordinary_return
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p : ℕ) (C : ℝ) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (step : {s : ℝ // 0 < s})
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (other : Key → M → ℝ) (later : Key → ℝ) («D» : MixedIntegerWord Key ι S F n q)
    (mask : X → ℝ) (reg : ContDiff ℝ ∞ mask) (compact : HasCompactSupport mask) :
    let d := Real.sqrt (site.amplitude^x)
    let prim := fun i ↦ E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight Key n M := ⟨originalSiteLatticeWeight atoms prim (fun _ ↦ d^2),sampledPrimaryLabel⟩
    let layout := Σ p : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms p.1 p.2).count
    ∀ (src : Fin U.weight.count → FixedGaussianMaterial site),
      let L := site.withMaterialPhases (chargedPhaseRegister src other) (chargedWaveRegister U.weight.count d later)
      ∀ (cover : MixedPrimaryCover L U),
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms)
          (E₀.chargedGridRoom R order step atoms) →
    ∀ (slot : Fin U.weight.count), «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      «D».source = cover.source slot →
    let node := (Fintype.equivFin layout).symm slot
    let i := node.1.1
    let key := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
    let j := key.1
    let c := physicalLatticeSite (step : ℝ) key.2.val
    let N := (R i.val).normal
    let P := (R i.val).packet
    let t := P.key j ((atoms i node.1.2).point node.2.2)
    let e := site.chart (owner i.val)
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let ξ := (src slot).frequency
    let symbol := mixedStressPencil tensor (N.row c) ξ
    P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis →
    ∀ {ε floor cap : ℝ}, 0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j c t) ε →
    0 < floor → 0 ≤ cap → P.PolynomialGaussianBounds P.samplingRadius floor cap →
    tsupport mask ⊆ P.window ∩ e.target →
    finrank ℝ (mixedStressPencil N.stress (N.row c) ((P.original j).frequency
       (c,(P.original j).offset c+P.samplingRadius • t.val))).ker = 2 →
    fderiv ℝ (L.phase «D».source (.inl slot.val)) c = ξ ∧
    L.wavelength «D».source (.inl slot.val) = d^2 ∧
    ∃ A B : SchwartzMap X ℂ, ∃ a b : SchwartzMap X (StrongDual ℝ X), ∀ v : (N.row c).ker,
      let pos := P.ordinaryOffsetSymbols j c t v 1
      let neg := P.ordinaryOffsetSymbols j c t v (-1)
      let remP := ordinaryOffsetRemainder d 2 c pos.1 pos.2.1 pos.2.2 A
      let remN := ordinaryOffsetRemainder d 2 c neg.1 neg.2.1 neg.2.2 B
      let complement := fun y ↦ Complex.I*(2:ℂ)*((symbol (a y) v:ℂ)+Complex.I*(symbol (b y) v:ℂ))
      let rhs := fun y ↦
        let x := c+d • y
        let pulled := metricKernelProjection met (N.row x) v.val
        ((W.forcing.1 x pulled : ℂ)+Complex.I*(W.forcing.2 x pulled : ℂ))/2
      (∀ y, P.ordinaryKernelAction j c t 2 A B y v+complement y = rhs y ∧
        ordinaryOffsetOperator d 2 c pos.1 pos.2.1 pos.2.2 A y+
          ordinaryOffsetOperator d 2 c neg.1 neg.2.1 neg.2.2 B y+complement y = rhs y+(remP y+remN y)) ∧
      ∀ (J : ℕ) (buf K₀ : ℝ), d ≤ buf → buf ≤ 1 → 0 ≤ K₀ →
        ContDiff ℝ ∞ pos.1 → (∀ i, ContDiff ℝ ∞ (pos.2.1 i)) → ContDiff ℝ ∞ pos.2.2 →
        ContDiff ℝ ∞ neg.1 → (∀ i, ContDiff ℝ ∞ (neg.2.1 i)) → ContDiff ℝ ∞ neg.2.2 →
        OrdinaryOffsetCoefficientPrice buf J K₀ pos.1 pos.2.1 pos.2.2 →
        OrdinaryOffsetCoefficientPrice buf J K₀ neg.1 neg.2.1 neg.2.2 →
        ∀ k ≤ J, ∀ l ≤ J, ∀ y : X,
          (1+‖y‖)^k*(‖iteratedFDeriv ℝ l remP y‖+‖iteratedFDeriv ℝ l remN y‖) ≤
            (d/buf)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^l*K₀*
              (ordinarySchwartzRectangle n J A+ordinarySchwartzRectangle n J B) := by
  classical
  intro d prim U layout src L cover receipt slot label actual node i key j c N P t e W ξ symbol
  intro basis ε floor cap εpos separated lower upper paid supported dim
  let lifts := U.carriers (L.phase (owner i.val)) (L.wavelength (owner i.val))
  let tab := WeightCarrierTable.integer U.weight U.label (L.phase (owner i.val)) (L.wavelength (owner i.val))
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center _) site.scale
  have regular (a : Fin U.weight.count) : ContDiffOn ℝ ∞ (tab.phase a) (P.window ∩ e.target) := by
    let angle := L.phase (owner i.val) (.inl a.val)
    let wave := L.wavelength (owner i.val) (.inl a.val)
    have smooth : ContDiffOn ℝ ∞ angle (P.window ∩ e.target) := by
      intro z hz
      change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl a.val) ∘ (e.symm : X → M)) _ z
      simp only [chargedPhaseRegister,dif_pos a.isLt]
      exact ((((src a).extension.smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz.2)).contDiffAt).contDiffWithinAt
    have one : tab.phase a = fun z ↦ Complex.exp (Complex.I*((angle z/wave:ℝ):ℂ)) := by
      funext z
      change materialIntegerPhase (Finsupp.single (.inl a.val : Key) 1) _ _ z = _
      simp [materialIntegerPhase,angle,wave]
    rw [one]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (smooth.div_const wave))).cexp
  have imag (l : Fin U.weight.count) : ContMDiff IM 𝓘(ℝ,Y) ∞ (U.weight.imagField l) := by
    let k := (Fintype.equivFin layout).symm l
    exact ((atoms k.1.1 k.1.2).positions (prim k.1.1 k.1.2)).imagSmooth k.2.2
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  have address := Endpoint.charged_grid_ordinary_address R E₀ order step d atoms slot
  have member : c ∈ P.window := address.2.1
  have ownerEq : «D».source = owner i.val :=
    actual.trans (((receipt.1 slot).1).trans (congrArg Prod.fst address.1))
  have sameFreq : ξ = (P.original j).frequency (c,(P.original j).offset c+P.samplingRadius • t.val) :=
    ((receipt.1 slot).2.2.2.1).trans (congrArg (fun p ↦ p.2.2) address.1)
  have stressEq : N.stress = tensor := (R i.val).tensor_eq
  have metEq : N.metric = fun _ ↦ met := (R i.val).metric_eq
  have live : c ∈ (src slot).body := by
    rw [(receipt.2 slot).2.1]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property
  let mat := src slot
  have hc : c ∈ mat.chart.target := mat.target live
  have inside : mat.chart (mat.chart.symm c) ∈ mat.body := by
    rw [mat.chart.right_inv hc]
    exact live
  have angular := (mat.extension.observed_germ mat.chart hc (mat.chart.map_target hc) inside).symm
  change mat.extension.phase ∘ (mat.chart.symm : X → M) =ᶠ[𝓝 c]
      fun z ↦ ξ (mat.chart (mat.chart.symm z)-mat.center) at angular
  have affine : (fun z ↦ ξ (mat.chart (mat.chart.symm z)-mat.center)) =ᶠ[𝓝 c]
      fun z : X ↦ ξ z - ξ mat.center := by
    filter_upwards [mat.chart.open_target.mem_nhds hc] with z hz
    rw [mat.chart.right_inv hz,map_sub]
  have source : «D».source = mat.source := actual.trans (receipt.1 slot).2.1.symm
  have grad : fderiv ℝ (L.phase «D».source (.inl slot.val)) c = ξ := by
    rw [source]
    change fderiv ℝ (chargedPhaseRegister src other (.inl slot.val) ∘ (mat.chart.symm : X → M)) c = ξ
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
    exact (angular.trans affine).fderiv_eq.trans ((ξ.hasFDerivAt.sub_const (ξ mat.center)).fderiv)
  refine ⟨grad,by simp [L,MixedPhysicalSite.withMaterialPhases,chargedWaveRegister,slot.isLt],?_⟩
  have sameRows : W.forcing = quarticFoldedSourceRows N.stress lifts lifts lifts e e
      (Finsupp.single (.inl slot.val : Key) 2) 0 mask := by
    dsimp only [W,MixedIntegerWord.withFoldedSource]
    rw [ownerEq,label,stressEq] <;> rfl
  obtain ⟨A,B,a,b,solve⟩ := P.pure_quartic_complete_rows j c member t εpos separated lower upper paid
    atlas lifts lifts lifts imag imag imag
    regular regular regular mask reg compact supported (.inl slot.val : Key) 2 (by decide) 0 d hd dim
  refine ⟨A,B,a,b,?_⟩
  intro v pos neg remP remN complement rhs
  constructor
  · intro y
    have center := P.ordinaryKernelAction_first basis j c member t 2 A B y v
    have result : P.ordinaryKernelAction j c t 2 A B y v+complement y = rhs y := by
      dsimp only [complement,rhs,symbol]
      rw [sameRows,sameFreq,← stressEq]
      simpa [metEq] using solve y v
    refine ⟨result,?_⟩
    rw [ordinaryOffsetOperator_eq d 2 hd.ne' c pos.1 pos.2.1 pos.2.2 A y,
      ordinaryOffsetOperator_eq d 2 hd.ne' c neg.1 neg.2.1 neg.2.2 B y]
    have zp : pos.1 c = 0 := center.2.1
    have zn : neg.1 c = 0 := center.2.2
    simp only [zp,zn,mul_zero,zero_mul,zero_add]
    rw [center.1] at result
    dsimp only [remP,remN]
    linear_combination result
  · intro J buf K₀ fit small nonneg p₀ pi p₂ n₀ ni n₂ bookP bookN k hk l hl y
    have plus := ordinaryOffsetRemainder_rectangle c d buf 2 hd fit small J K₀ nonneg
      pos.1 pos.2.1 pos.2.2 p₀ pi p₂ bookP A hk hl y
    have minus := ordinaryOffsetRemainder_rectangle c d buf 2 hd fit small J K₀ nonneg
      neg.1 neg.2.1 neg.2.2 n₀ ni n₂ bookN B hk hl y
    simpa only [mul_add] using add_le_add plus minus

#print axioms CriticalEmbedding.Endpoint.sampled_primary_double_ordinary_return

/-- At a common material point the transported projected test belongs to the
owner's stressed kernel. Its difference from the owner projection is the raw
right inverse applied to the variation of the frozen-center row. -/
private theorem projection_difference_of_kernel_transport
    {S Q : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
    (h h₁ : S ≃L[ℝ] StrongDual ℝ S) (B B₀ B₁ : S →L[ℝ] Q) (T : S →L[ℝ] S)
    (positive : ∀ v : S, v ≠ 0 → 0 < h v v) (onto : Function.Surjective B)
    (transport : ∀ v ∈ B.ker, T v ∈ B₁.ker) (q : B₀.ker) :
    let P := metricKernelProjection h B
    let P₁ := metricKernelProjection h₁ B₁
    let inv := metricRowRightInverse h B
    T (P q.val) - P₁ (T q.val) = -P₁ (T (inv ((B-B₀) q.val))) ∧
      ‖T (P q.val) - P₁ (T q.val)‖ ≤
        ‖P₁‖*‖T‖*‖inv‖*‖B-B₀‖*‖q.val‖ := by
  intro P P₁ inv
  have belongs := transport (P q.val) (metricKernelProjection_mem h positive B onto q.val)
  have fixed : P₁ (T (P q.val)) = T (P q.val) := metricKernelProjection_of_mem h₁ B₁ _ belongs
  have delta : (B-B₀) q.val = B q.val := by
    rw [ContinuousLinearMap.sub_apply,show B₀ q.val = 0 from q.property,sub_zero]
  have back : P q.val = q.val-inv (B q.val) := rfl
  have exactError : T (P q.val)-P₁ (T q.val) = -P₁ (T (inv ((B-B₀) q.val))) := by
    calc
      _ = P₁ (T (P q.val))-P₁ (T q.val) := by rw [fixed]
      _ = _ := by rw [back,map_sub,map_sub,delta]; abel
  refine ⟨exactError,?_⟩
  rw [exactError,norm_neg]
  calc
    _ ≤ ‖P₁‖*‖T (inv ((B-B₀) q.val))‖ := P₁.le_opNorm _
    _ ≤ ‖P₁‖*(‖T‖*(‖inv‖*(‖B-B₀‖*‖q.val‖))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B-B₀).le_opNorm _) (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

private theorem normal_room_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {map₀ : M → Y} (reg : ContMDiff IM 𝓘(ℝ,Y) ∞ map₀) {σ : ℝ}
    {ob own : OpenPartialHomeomorph M X} (hob : ob ∈ maximalAtlas IM ∞ M) (hown : own ∈ maximalAtlas IM ∞ M)
    (B : NormalMeanChart S q map₀ ob σ) (C : NormalMeanChart S q map₀ own σ)
    (h : X → S ≃L[ℝ] StrongDual ℝ S) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ z ∈ B.domain, ∀ a : S, a ≠ 0 → 0 < h z a a)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q))
    (imm : ∀ x ∈ B.domain, Function.Injective (fderiv ℝ (map₀ ∘ (ob.symm : X → M)) x)) :
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let T := fun x ↦ meanObserverStressMap B.stress C.stress (fderiv ℝ back x)
    let P := fun x ↦ metricKernelProjection (h x) (B.row x)
    let P₁ := fun x ↦ metricKernelProjection met (C.row (back x))
    let inv := fun x ↦ metricRowRightInverse (h x) (B.row x)
    ∀ z ∈ B.domain, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ c (v : (B.row c).ker),
      let error := fun x ↦ T x (P x v.val)-P₁ x (T x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -P₁ x (T x (inv x ((B.row x-B.row c) v.val)))) ∧
        ‖error z‖ ≤ ‖P₁ z‖*‖T z‖*‖inv z‖*‖B.row z-B.row c‖*‖v.val‖ := by
  intro back T P P₁ inv z hz overlap reached c v error
  have localError (y : X) (hy : y ∈ B.domain) (ho : ob.symm y ∈ own.source) (hc : back y ∈ C.domain) :=
    projection_difference_of_kernel_transport (h y) met (B.row y) (B.row c) (C.row (back y)) (T y)
      (positive y hy) (B.onto y hy)
      (fun u hu ↦ ((material_normal_row_kernel_at_common_point map₀ reg σ ob own hob hown
        B C y hy ho hc dim (imm y hy)).2.2 u).mp hu) v
  have window : ob.target ∩ (ob.symm : X → M) ⁻¹' own.source ∈ 𝓝 z :=
    (ob.isOpen_inter_preimage_symm own.open_source).mem_nhds ⟨B.inside hz,overlap⟩
  have smoothBack := maximalTransition_contDiffOn hown hob
  have inRoom : back ⁻¹' C.domain ∈ 𝓝 z :=
    (smoothBack.continuousOn.continuousAt window).preimage_mem_nhds (C.openDomain.mem_nhds reached)
  refine ⟨?_,(localError z hz overlap reached).2⟩
  filter_upwards [B.openDomain.mem_nhds hz,window,inRoom] with y hy ho hc
  exact (localError y hy ho.2 hc).1

/-- The ordinary test at a charged room and the selected raw word may use
different charts, frames and stress metrics. Their exact discrepancy on a
common observation neighborhood only sees the raw row's spatial variation.
All geometry on the observing side comes from the same raw word. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_room_raw_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype J] [DecidableEq J]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    («D» : MixedIntegerWord Key ι S F n q) (N : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ : ℝ)
    (raw : «D».Raw tensor β basis (site.chart «D».source) site.G site.slope site.amplitude P₀ P₁ R₀ V₀ R_B F₀ E₀' cG G₀ N)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart «D».source
    let own := site.chart (owner i.val)
    let C := E₀.collarEquation R i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let transport := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let rawProj := fun x ↦ metricKernelProjection («D».H x) («D».B x)
    let ownProj := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse («D».H x) («D».B x)
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ v : («D».B «D».center).ker,
      let error := fun x ↦ transport x (rawProj x v.val)-ownProj x (transport x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -ownProj x (transport x (inv x ((«D».B x-«D».B «D».center) v.val)))) ∧
        ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖«D».B z-«D».B «D».center‖*‖v.val‖ := by
  intro ob own C back transport rawProj ownProj inv z hz overlap reached v error
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have hown : own ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun v : Y ↦ (site.scale:ℝ)⁻¹ • v) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  have physical := (reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn
  have rows : ContDiffOn ℝ ∞ «D».B «D».domain := by
    apply (physicalMaterialShapeRow_smooth tensor site.slope (site.G ∘ (ob.symm : X → M))
      «D».frame «D».strength raw.rowSmooth).congr
    intro y hy
    exact PhysicalRowReading.eq_material (j:=tensor) (μ:=site.slope) (G:=site.G ∘ (ob.symm : X → M))
      (frame:=«D».frame) (strength:=«D».strength) (B:=«D».B) (raw.shape y hy)
      (physical.contDiffAt (ob.open_target.mem_nhds (raw.inChart hy)))
  let actual : NormalMeanChart S q site.G ob site.slope :=
    { domain := «D».domain, openDomain := raw.openDomain, inside := raw.inChart,
      support := ∅, compact := isCompact_empty, buffered := empty_subset _,
      stress := tensor, metric := fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv,
      row := «D».B, frame := fun x ↦ («D».frame x).comp («D».strength x), forcing := 0,
      metricSmooth := contDiffOn_const, rowSmooth := rows, frameSmooth := raw.frameSmooth.clm_comp raw.strengthSmooth,
      forcingSmooth := contDiffOn_const, positive := fun _ _ _ hn ↦ real_inner_self_pos.mpr hn,
      onto := raw.surj, vanishes := fun _ _ _ ↦ rfl, normal := raw.normal, shape := raw.shape }
  have sameStress : C.stress = tensor := (R i.val).tensor_eq
  have localError := normal_room_projection_germ reg hob hown actual C «D».H met raw.positive dim
    raw.immersion z hz overlap reached «D».center v
  simpa only [actual,sameStress] using localError

#print axioms CriticalEmbedding.Endpoint.charged_room_raw_projection_germ

/-- The physical column budget counts every row derivative on the same
segment. Converting the coordinate readings to the material operator uses
only the stress identification and the Euclidean coordinate equivalence. -/
private theorem physical_row_variation_from_columns
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y) (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    {Ω Z : Set X} (op : IsOpen Ω) {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (positive : 0 < ell) (first : 1 ≤ N) {K : Set X} (convex : Convex ℝ K)
    (interior : K ⊆ Ω) (priced : K ⊆ Z) {c z : X} (hc : c ∈ K) (hz : z ∈ K) :
    let row := physicalMaterialShapeRow tensor μ G frame strength
    let coord := (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap
    ‖row z-row c‖ ≤ ‖coord‖*‖integerFeedbackStressRead tensor‖*(R₀*Δ/ell)*‖z-c‖ := by
  intro row coord
  let read := integerFeedbackStressRead tensor
  let col := fun k : Fin q ↦ normalizedNormalShapeRow μ G (physicalShapeColumns frame strength k)
  have total (y : X) (hy : y ∈ K) :
      (∑ k : Fin q, ell*‖fderiv ℝ (col k) y‖) ≤ R₀*Δ := by
    simpa only [col,pow_one,norm_iteratedFDeriv_one] using geo.rows 1 le_rfl first y (priced hy)
  have nn : 0 ≤ R₀*Δ :=
    (Finset.sum_nonneg (fun k _ ↦ mul_nonneg positive.le (norm_nonneg (fderiv ℝ (col k) z)))).trans (total z hz)
  have rateNN : 0 ≤ R₀*Δ/ell := div_nonneg nn positive.le
  have varies (k : Fin q) : ‖col k z-col k c‖ ≤ (R₀*Δ/ell)*‖z-c‖ := by
    apply convex.norm_image_sub_le_of_norm_fderiv_le _ _ hc hz
    · intro y hy
      exact ((geo.components k).contDiffAt (op.mem_nhds (interior hy))).differentiableAt (by simp)
    · intro y hy
      apply (le_div_iff₀ positive).2
      rw [mul_comm]
      exact (Finset.single_le_sum (fun k _ ↦ mul_nonneg positive.le (norm_nonneg (fderiv ℝ (col k) y)))
        (Finset.mem_univ k)).trans (total y hy)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let tab := fun x : X ↦ fun k : Fin q ↦ read (col k x) v
  have coords : ‖tab z-tab c‖ ≤ ‖read‖*((R₀*Δ/ell)*‖z-c‖)*‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro k
    change ‖read (col k z) v-read (col k c) v‖ ≤ _
    rw [←ContinuousLinearMap.sub_apply,←map_sub]
    exact ((read (col k z-col k c)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((read.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (varies k) (norm_nonneg _))) (norm_nonneg _))
  change ‖coord (tab z)-coord (tab c)‖ ≤ _
  rw [←map_sub]
  calc
    _ ≤ ‖coord‖*‖tab z-tab c‖ := coord.le_opNorm _
    _ ≤ ‖coord‖*(‖read‖*((R₀*Δ/ell)*‖z-c‖)*‖v‖) := mul_le_mul_of_nonneg_left coords (norm_nonneg _)
    _ = _ := by dsimp only [read]; ring

/-- Before selecting any determinant or solving a word, the actual divided
normal geometry of the observing cell already transports the same tests to a
charged owner. The price of the discrepancy keeps the row difference explicit. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_room_carrier_projection_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M} {owner : M → ι}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) (o : ι)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y) (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    {Ω Z : Set X} (openΩ : IsOpen Ω) (inside : Ω ⊆ (site.chart o).target)
    {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart o).symm : X → M)) frame strength
      Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart o
    let own := site.chart (owner i.val)
    let C := E₀.collarEquation R i
    let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (ob.symm : X → M)) frame strength
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let transport := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let proj := fun x ↦ metricKernelProjection met (row x)
    let ownProj := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse met (row x)
    ∀ z ∈ Ω, ob.symm z ∈ own.source → back z ∈ C.domain → ∀ c (v : (row c).ker),
      let error := fun x ↦ transport x (proj x v.val)-ownProj x (transport x v.val)
      (error =ᶠ[𝓝 z] fun x ↦ -ownProj x (transport x (inv x ((row x-row c) v.val)))) ∧
        ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖row z-row c‖*‖v.val‖ ∧
        ∀ (hell : 0 < ell) (first : 1 ≤ N) (K : Set X), Convex ℝ K → K ⊆ Ω → K ⊆ Z → c ∈ K → z ∈ K →
          ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*
            (‖(EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap‖*
              ‖integerFeedbackStressRead tensor‖*(R₀*Δ/ell)*‖z-c‖)*‖v.val‖ := by
  intro ob own C row back transport proj ownProj inv z hz overlap reached c v error
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have hown : own ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun a : Y ↦ (site.scale:ℝ)⁻¹ • a) from
      contDiff_id.const_smul _).contMDiff.comp site.smooth
  let actual : NormalMeanChart S q site.G ob site.slope :=
    { domain := Ω, openDomain := openΩ, inside := inside, support := ∅, compact := isCompact_empty,
      buffered := empty_subset _, stress := tensor, metric := fun _ ↦ met, row := row,
      frame := fun x ↦ (frame x).comp (strength x), forcing := 0, metricSmooth := contDiffOn_const,
      rowSmooth := geo.rowSmooth, frameSmooth := geo.frameSmooth.clm_comp geo.strengthSmooth, forcingSmooth := contDiffOn_const,
      positive := fun _ _ a ha ↦ by simpa only [(R i.val).metric_eq] using (R i.val).normal.positive _ (R i.val).inside a ha,
      onto := geo.onto, vanishes := fun _ _ _ ↦ rfl, normal := geo.normal, shape := geo.reading }
  have sameStress : C.stress = tensor := (R i.val).tensor_eq
  have result := normal_room_projection_germ reg hob hown actual C (fun _ ↦ met) met actual.positive dim
    geo.immersion z hz overlap reached c v
  refine ⟨by simpa only [actual,sameStress] using result.1,?_,?_⟩
  · simpa only [actual,sameStress] using result.2
  · intro hell first K convex interior priced hc hzK
    have drift := physical_row_variation_from_columns tensor site.slope (site.G ∘ (ob.symm : X → M))
      frame strength openΩ geo hell first convex interior priced hc hzK
    have original : ‖error z‖ ≤ ‖ownProj z‖*‖transport z‖*‖inv z‖*‖row z-row c‖*‖v.val‖ := by
      simpa only [actual,sameStress] using result.2
    exact original.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left drift (by positivity)) (norm_nonneg _))

#print axioms CriticalEmbedding.Endpoint.charged_room_carrier_projection_germ

/-- Pull both stress duals of the complete selected source to the solving
chart. The mask is the same function of the material point in both charts. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_rows_in_owner_chart
    {S F ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key ι n M)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (k : Fin 3) (mask : M → ℝ) («D» : MixedIntegerWord Key ι S F n q)
    (inside : «D».domain ⊆ (site.chart «D».source).target) (owner : ι) :
    let L := site.withMaterialPhases phase wave
    let ob := site.chart «D».source
    let own := site.chart owner
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let W := «D».withFoldedSource tensor L U V Z k (mask ∘ (ob.symm : X → M))
    let DW := ({«D» with source := owner} : MixedIntegerWord Key ι S F n q)
    let O := DW.withFoldedSource tensor L U V Z k (mask ∘ (own.symm : X → M))
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source →
      let T := meanObserverStressMap tensor tensor (fderiv ℝ back z)
      W.forcing.1 z = (O.forcing.1 (back z)).comp T ∧
        W.forcing.2 z = (O.forcing.2 (back z)).comp T := by
  intro L ob own back W DW O z hz hit T
  have target : back z ∈ own.target := own.map_source hit
  have samePoint : own.symm (back z) = ob.symm z := own.left_inv hit
  let KU := U.carriers (L.phase owner) (L.wavelength owner)
  let KV := V.carriers (L.phase owner) (L.wavelength owner)
  let KZ := Z.carriers (L.phase owner) (L.wavelength owner)
  have self : ((own : M → X) ∘ (own.symm : X → M)) =ᶠ[𝓝 (back z)] id :=
    (show EqOn ((own : M → X) ∘ (own.symm : X → M)) id own.target from
      fun _ h ↦ own.right_inv h).eventuallyEq_of_mem (own.open_target.mem_nhds target)
  have jac (u : X) : fderiv ℝ ((own : M → X) ∘ (own.symm : X → M)) (back z) u = u := by
    rw [self.fderiv_eq,fderiv_id] <;> rfl
  have principal (u v : X) :
      integerReturnPrincipal tensor W.forcing u v z =
        integerReturnPrincipal tensor O.forcing (fderiv ℝ back z u) (fderiv ℝ back z v) (back z) := by
    have raw := «D».withFoldedSource_reads tensor site phase wave U V Z k (mask ∘ (ob.symm : X → M))
      inside owner z hz hit u v
    have material := quarticFoldedSourceRows_principal tensor KU KV KZ own own «D».label k
      (mask ∘ (own.symm : X → M)) (back z) (fderiv ℝ back z u) (fderiv ℝ back z v)
    change integerReturnPrincipal tensor W.forcing u v z =
      (mask (ob.symm z) : ℂ)*(foldedIntegerSource (L.forcing U V Z k owner (fderiv ℝ back z u)
        (fderiv ℝ back z v) (back z)) «D».label + foldedIntegerSource (L.forcing U V Z k owner
        (fderiv ℝ back z v) (fderiv ℝ back z u) (back z)) «D».label)/2 at raw
    apply raw.trans
    symm
    simpa only [jac,Function.comp_apply,own.right_inv target,samePoint] using material
  constructor
  · apply mean_stress_read_ext tensor
    intro u v
    rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product]
    simpa [integerReturnPrincipal,Complex.mul_re] using congrArg Complex.re (principal u v)
  · apply mean_stress_read_ext tensor
    intro u v
    rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product]
    simpa [integerReturnPrincipal,Complex.mul_im] using congrArg Complex.im (principal u v)

#print axioms CriticalEmbedding.Endpoint.folded_rows_in_owner_chart

/-- On a common observation neighborhood the actual folded half-source on
the raw word splits into the owner's ordinary tested source and the priced
projection error. The register, mask, and both lower-field quadratures are
the same even when the owner and solving chart identifiers differ. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_folded_half_source_germ
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) («D» : MixedIntegerWord Key ι S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : M → ℝ) (op : IsOpen «D».domain) (inside : «D».domain ⊆ (site.chart «D».source).target)
    {samples : Set X} {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ} {N : ℕ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart «D».source).symm : X → M))
      «D».frame «D».strength «D».domain samples ell Δ N cG G₀ R₀ R_B F₀ E₁)
    (dim : finrank ℝ Y = finrank ℝ X + finrank ℝ (CriticalEmbedding.E q)) :
    let ob := site.chart «D».source
    let own := site.chart (owner i.val)
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let T := fun x ↦ meanObserverStressMap tensor tensor (fderiv ℝ back x)
    let row := physicalMaterialShapeRow tensor site.slope (site.G ∘ (ob.symm : X → M)) «D».frame «D».strength
    let P := fun x ↦ metricKernelProjection met (row x)
    let P₁ := fun x ↦ metricKernelProjection met ((R i.val).normal.row (back x))
    let inv := fun x ↦ metricRowRightInverse met (row x)
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U V Z grade (mask ∘ (ob.symm : X → M))
    let O := ({«D» with source := owner i.val} : MixedIntegerWord Key ι S F n q).withFoldedSource tensor L U V Z grade
      (mask ∘ (own.symm : X → M))
    let half := fun x ↦ (2:ℂ)⁻¹ • ((Complex.ofRealCLM.comp (O.forcing.1 (back x))) +
      Complex.I • (Complex.ofRealCLM.comp (O.forcing.2 (back x))))
    ∀ z ∈ «D».domain, ob.symm z ∈ own.source → back z ∈ (E₀.collarEquation R i).domain →
      ∀ c (v : (row c).ker),
        let raw := fun x ↦ (((W.forcing.1 x (P x v.val):ℝ):ℂ)+Complex.I*((W.forcing.2 x (P x v.val):ℝ):ℂ))/2
        let principal := fun x ↦ half x (P₁ x (T x v.val))
        (raw =ᶠ[𝓝 z] fun x ↦ principal x-half x (P₁ x (T x (inv x ((row x-row c) v.val))))) ∧
        ∀ (hell : 0 < ell) (first : 1 ≤ N) (K : Set X), Convex ℝ K → K ⊆ «D».domain → K ⊆ samples → c ∈ K → z ∈ K →
          ‖raw z-principal z‖ ≤ ‖half z‖*(‖P₁ z‖*‖T z‖*‖inv z‖*
            (‖(EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap‖*‖integerFeedbackStressRead tensor‖*
              (R₀*Δ/ell)*‖z-c‖)*‖v.val‖) := by
  intro ob own back T row P P₁ inv L W O half z hz hit live c v raw principal
  have pulled (x : X) (hx : x ∈ «D».domain) (ho : ob.symm x ∈ own.source) :
      raw x = half x (T x (P x v.val)) := by
    obtain ⟨re,im⟩ := Endpoint.folded_rows_in_owner_chart tensor site phase wave U V Z grade mask «D» inside
      (owner i.val) x hx ho
    change W.forcing.1 x = (O.forcing.1 (back x)).comp (T x) at re
    change W.forcing.2 x = (O.forcing.2 (back x)).comp (T x) at im
    dsimp only [raw]
    rw [re,im]
    simp only [half,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      Complex.ofRealCLM_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  obtain ⟨germ,_,price⟩ := Endpoint.charged_room_carrier_projection_germ R E₀ i «D».source «D».frame «D».strength
    op inside geo dim z hz hit live c v
  have visible := (ob.isOpen_inter_preimage_symm own.open_source).mem_nhds ⟨inside hz,hit⟩
  constructor
  · filter_upwards [op.mem_nhds hz,visible,germ] with x hx ho compare
    rw [pulled x hx ho.2]
    change T x (P x v.val)-P₁ x (T x v.val) = -P₁ x (T x (inv x ((row x-row c) v.val))) at compare
    rw [sub_eq_iff_eq_add.mp compare,map_add,map_neg]
    dsimp only [principal]
    abel
  · intro hell first K convex interior priced hc hzK
    rw [pulled z hz hit]
    change ‖half z (T z (P z v.val))-half z (P₁ z (T z v.val))‖ ≤ _
    rw [←map_sub]
    exact ((half z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (price hell first K convex interior priced hc hzK) (norm_nonneg _))

#print axioms CriticalEmbedding.Endpoint.charged_folded_half_source_germ

/-- The selected lower fields pay the actual folded word in its source chart,
before a determinant or an inverse on that word is considered. -/
theorem _root_.CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {L : MixedPhysicalSite Key ι n M}
    {«D» : MixedIntegerWord Key ι S F n q} {U V Z : MixedPhysicalWeight Key n M}
    {grade : Fin 3} {N : ℕ} {mask : X → ℝ}
    (native : MixedWordNativeSource tensor «D» L U V Z grade N mask)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (L.chart «D».source).target)
    (sample : «D».samples ⊆ «D».domain) (small : L.amplitude^«D».exponent ≤ 1) :
    let W := «D».withFoldedSource tensor L U V Z grade mask
    IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (L.amplitude^«D».exponent)) N «D».seed W.forcing := by
  intro W
  let e := L.chart «D».source
  let ell : {a : ℝ // 0 < a} := ⟨Real.sqrt (L.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
  let T := (e : M → X) ∘ (e.symm : X → M)
  have same : EqOn T id «D».domain := fun x hx ↦ e.right_inv (inside hx)
  have maps : MapsTo T «D».domain «D».domain := fun x hx ↦ by rw [same hx]; exact hx
  have image : T '' «D».samples = «D».samples := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [same (sample hy)] using hy
    · intro hx
      exact ⟨x,hx,same (sample hx)⟩
  have tr (x : X) (hx : x ∈ «D».samples) (k : ℕ) (h₁ : 1 ≤ k) (_ : k ≤ N+1) :
      ‖iteratedFDeriv ℝ k T x‖ ≤ (1:ℝ)^k := by
    have germ := same.eventuallyEq_of_mem (op.mem_nhds (sample hx))
    rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,one_pow]
    rcases eq_or_lt_of_le h₁ with h | h
    · subst k
      rw [norm_iteratedFDeriv_one,fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    · have one : fderiv ℝ (id : X → X) = fun _ ↦ ContinuousLinearMap.id ℝ X := funext fun _ ↦ fderiv_id
      rw [←show k-1+1 = k by omega,←norm_iteratedFDeriv_fderiv,one,
        iteratedFDeriv_const_of_ne (by omega : k-1 ≠ 0) _,Pi.zero_apply,norm_zero]
      exact zero_le_one
  obtain ⟨cut,off,first,second,third,seed⟩ := native.bounds
  let ku := U.carriers (L.phase «D».source) (L.wavelength «D».source)
  let kv := V.carriers (L.phase «D».source) (L.wavelength «D».source)
  let kz := Z.carriers (L.phase «D».source) (L.wavelength «D».source)
  have one : (ell:ℝ) ≤ 1 := by simpa only [ell,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have raw := quarticFoldedSourceRows_input tensor ku kv kz e e «D».label grade mask N ell one
    «D».domain «D».domain «D».samples «D».outerBody op op sample native.first native.second native.third 1 native.cutoffPrice
    zero_le_one cut off (contDiffOn_id.congr same) maps tr
  have rows := raw (by change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) _; rwa [image])
    (fun h ↦ by change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) _; rw [image]; exact second h)
    (fun h ↦ by change FullVelocityJetTable _ e N ell «D».domain (T '' «D».samples) _; rw [image]; exact third h)
  exact ⟨rows.1,rows.2.1,rows.2.2.1,fun k hk x hx ↦
    ⟨(rows.2.2.2 k hk x hx).1.trans seed,(rows.2.2.2 k hk x hx).2.trans seed⟩⟩

#print axioms CriticalEmbedding.Convergence.MixedWordNativeSource.folded_input

/-- Place the real and imaginary normal displacements of the registered
folded word on its true support. Their divided metric variation recovers
the complete row-space reading, with the original stress metric and the
same material character in both quadratures. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_folded_normal_positions
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {site : MixedPhysicalSite Key ι n M} {owner : M → ι} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {H : ι → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
    {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels) («D» : MixedIntegerWord Key ι S F n q)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : MixedPhysicalWeight Key n M)
    (grade : Fin 3) (mask : X → ℝ) (N : ℕ)
    (native : MixedWordNativeSource tensor «D» (site.withMaterialPhases phase wave) U V Z grade N mask)
    (op : IsOpen «D».domain) (inside : «D».domain ⊆ (site.chart «D».source).target)
    (sample : «D».samples ⊆ «D».domain) (compact : IsCompact «D».outerBody) (buffer : «D».outerBody ⊆ «D».domain)
    (small : site.amplitude^«D».exponent ≤ 1)
    {ell Δ cG G₀ R₀ R_B F₀ E₁ : ℝ}
    (geo : PhysicalSourceRowGeometry tensor site.slope (site.G ∘ ((site.chart «D».source).symm : X → M))
      «D».frame «D».strength «D».domain «D».samples ell Δ N cG G₀ R₀ R_B F₀ E₁) :
    let e := site.chart «D».source
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U V Z grade mask
    let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
    let B := physicalMaterialShapeRow tensor site.slope (site.G ∘ (e.symm : X → M)) «D».frame «D».strength
    let P := fun y ↦ metricKernelProjection met (B y)
    let rhs := fun (im : Bool) (y : X) ↦ if im then
      (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
      (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
    let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
        ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
    ContDiffOn ℝ ∞ a «D».domain →
    ∃ mode : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ mode.imagField ∧
      tsupport mode.realField ⊆ e.symm '' W.body ∧ tsupport mode.imagField ⊆ e.symm '' W.body ∧
      (∀ y ∈ «D».domain, mode.realField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν false ∧
        mode.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν true) ∧
      ∀ y ∈ «D».domain, ∀ u v : X,
        let t := tensor.symm (symmetricSquareProduct X u v)
        let full := ((W.forcing.1 y t : ℝ):ℂ)+Complex.I*((W.forcing.2 y t : ℝ):ℂ)
        let ker := ((W.forcing.1 y (P y t) : ℝ):ℂ)+Complex.I*((W.forcing.2 y (P y t) : ℝ):ℂ)
        let strain := fun (f : M → Y) ↦ quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G f) y
        ((strain mode.realField:ℝ):ℂ)+Complex.I*((strain mode.imagField:ℝ):ℂ) = a y*(full-ker) := by
  classical
  intro e L W a B P rhs ν reg
  have input := native.folded_input op inside sample small
  change IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (site.amplitude^«D».exponent)) N «D».seed W.forcing at input
  have sub : W.body ⊆ «D».outerBody := mixedWordBody_subset W.forcing compact.isClosed input.2.2.1
  have cc : IsCompact W.body := compact.of_isClosed_subset isClosed_closure sub
  have positive (s : S) (hs : s ≠ 0) : 0 < met s s := by
    simpa only [(R i.val).metric_eq] using (R i.val).normal.positive _ (R i.val).inside s hs
  have re : ContDiffOn ℝ ∞ (fun y ↦ (a y).re) «D».domain := Complex.reCLM.contDiff.comp_contDiffOn reg
  have im : ContDiffOn ℝ ∞ (fun y ↦ (a y).im) «D».domain := Complex.imCLM.contDiff.comp_contDiffOn reg
  let C (b : Bool) : NormalMeanChart S q site.G e site.slope :=
    { domain := «D».domain, openDomain := op, inside := inside, support := W.body, compact := cc,
      buffered := sub.trans buffer, stress := tensor, metric := fun _ ↦ met, row := B,
      frame := fun x ↦ («D».frame x).comp («D».strength x), forcing := rhs b,
      metricSmooth := contDiffOn_const, rowSmooth := geo.rowSmooth, frameSmooth := geo.frameSmooth.clm_comp geo.strengthSmooth,
      forcingSmooth := by
        cases b
        · exact (re.smul input.1).sub (im.smul input.2.1)
        · exact (im.smul input.1).add (re.smul input.2.1)
      positive := fun _ _ ↦ positive, onto := geo.onto, normal := geo.normal, shape := geo.reading,
      vanishes := by
        intro x hx off
        obtain ⟨h₁,h₂⟩ := mixedWordBody_exterior W.forcing hx off
        cases b <;> simp [rhs,h₁,h₂] }
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ (site.scale:ℝ)⁻¹ • y) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  obtain ⟨realField,rs,rg⟩ := (C false).exists_placed atlas
  obtain ⟨imagField,isupp,ig⟩ := (C true).exists_placed atlas
  let output : QuarticModeField n M := ⟨realField.field,imagField.field,realField.smooth⟩
  refine ⟨output,imagField.smooth,rs,isupp,fun y hy ↦ ⟨rg y hy,ig y hy⟩,?_⟩
  intro y hy u v t full ker strain
  have rread := (C false).strain atlas smooth site.slope_ne hy (rg y hy) u v
  have iread := (C true).strain atlas smooth site.slope_ne hy (ig y hy) u v
  change strain output.realField = rhs false y t-rhs false y (P y t) at rread
  change strain output.imagField = rhs true y t-rhs true y (P y t) at iread
  rw [rread,iread]
  apply Complex.ext <;> simp [rhs,full,ker,Complex.mul_re,Complex.mul_im] <;> ring

#print axioms CriticalEmbedding.Endpoint.charged_folded_normal_positions

/-- Evaluating the original row metric through a Riesz reconstruction only
changes the covector by its moving kernel component. This identity holds at
each physical point for any covector of the selected material. -/
private theorem material_normal_position_eq
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (μ : ℝ) (G : X → Y)
    (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q) (x : X)
    (surj : Function.Surjective (physicalMaterialShapeRow tensor μ G frame strength x))
    (σ : StrongDual ℝ S) :
    let B := physicalMaterialShapeRow tensor μ G frame strength x
    let P := metricKernelProjection met B
    frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((-1/2 : ℝ) • metricRowCoefficient met B σ))) =
      normalSynthesisMap tensor μ G frame strength x ((-1/2 : ℝ) • (σ-σ.comp P)) := by
  intro B P
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse h B
  have own (w : CriticalEmbedding.E q) : B (R w) = w := metricRowRightInverse_rightInverse h
    (fun t ht ↦ real_inner_self_pos.mpr ht) B surj w
  have same : (-1/2 : ℝ) • metricRowCoefficient met B σ =
      ((-1/2 : ℝ) • (σ-σ.comp P)).comp R := by
    apply ContinuousLinearMap.ext
    intro w
    change (-1/2:ℝ)*σ (metricRowRightInverse met B w) =
      (-1/2:ℝ)*(σ (R w)-σ (R w-metricRowRightInverse met B (B (R w))))
    rw [own,map_sub]
    ring
  rw [same]
  rfl

private theorem normal_position_jet_from_synthesis
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E q →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q) (σ : X → StrongDual ℝ S)
    {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O) {b : {r : ℝ // 0 < r}} {N : ℕ}
    {projectionCost liftCost fee : ℝ} :
    let B := physicalMaterialShapeRow tensor μ G frame strength
    (∀ x ∈ O, Function.Surjective (B x)) →
    ForcingJet N b O Z (fun x ↦ metricKernelProjection met (B x)) projectionCost →
    ForcingJet N b O Z (normalSynthesisMap tensor μ G frame strength) liftCost →
    ForcingJet N b O Z σ fee →
    ForcingJet N b O Z (fun x ↦ frame x (strength x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((-1/2:ℝ) • metricRowCoefficient met (B x) (σ x)))))
      ((2:ℝ)^N*liftCost*(1/2*(fee+(2:ℝ)^N*fee*projectionCost))) := by
  intro B onto proj synth cov
  have restricted := ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ S S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) cov proj
  have corrected := ForcingJet.scale op inside (-1/2:ℝ) (ForcingJet.sub op inside cov restricted)
  rw [show |(-1/2:ℝ)| = 1/2 by norm_num] at corrected
  have read := ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (StrongDual ℝ S →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le synth corrected
  exact ForcingJet.congr op inside read (fun x hx ↦ material_normal_position_eq tensor met μ G frame strength x (onto x hx) (σ x))


private theorem folded_position_modulation
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] CriticalEmbedding.E q)
    (frame : CriticalEmbedding.E q →L[ℝ] Y) (strength : CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q)
    (R I : StrongDual ℝ S) (a : ℂ) :
    let T := fun (σ : StrongDual ℝ S) ↦ frame (strength
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met B σ)))
    T (a.re • R-a.im • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T R k:ℂ)+Complex.I*(T I k:ℂ))).re) ∧
    T (a.im • R+a.re • I) = WithLp.toLp 2 (fun k : Fin (criticalDim n) ↦
      (a*((T R k:ℂ)+Complex.I*(T I k:ℂ))).im) := by
  let lift := (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E q) S ℝ).flip (metricRowRightInverse met B)
  let sharp := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T' := frame.comp (strength.comp (sharp.comp ((-1/2:ℝ) • lift)))
  change T' (a.re • R-a.im • I) = _ ∧ T' (a.im • R+a.re • I) = _
  rw [map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  constructor <;> ext k <;> simp [T',lift,sharp,Complex.mul_re,Complex.mul_im] <;> ring

private theorem indicator_eq_of_normal_position
    (e : OpenPartialHomeomorph M X) (Ω K : Set X) (inside : Ω ⊆ e.target) (buffer : K ⊆ Ω)
    (f : M → Y) (localField : X → Y) (supp : tsupport f ⊆ e.symm '' K)
    (germ : ∀ y ∈ Ω, f ∘ (e.symm : X → M) =ᶠ[𝓝 y] localField) :
    f = e.source.indicator (Ω.indicator localField ∘ (e : M → X)) := by
  classical
  funext x
  have outside (off : x ∉ e.symm '' K) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ off (supp h))
  by_cases hx : x ∈ e.source
  · rw [Set.indicator_of_mem hx,Function.comp_apply]
    by_cases h : e x ∈ Ω
    · rw [Set.indicator_of_mem h]
      have eq := (germ (e x) h).eq_of_nhds
      simpa only [Function.comp_apply,e.left_inv hx] using eq
    · rw [Set.indicator_of_notMem h]
      apply outside
      rintro ⟨y,hy,rfl⟩
      exact h (by rw [e.right_inv (inside (buffer hy))]; exact buffer hy)
  · rw [Set.indicator_of_notMem hx]
    apply outside
    rintro ⟨y,hy,rfl⟩
    exact hx (e.map_target (inside (buffer hy)))

private theorem placed_normal_component
    {ι : Type*} [Fintype ι]
    (site : MixedPhysicalSite Key ι n M) (e : OpenPartialHomeomorph M X)
    (Ω Z K : Set X) (op : IsOpen Ω) (inside : Ω ⊆ e.target) (sample : Z ⊆ Ω) (buffer : K ⊆ Ω)
    (w : {s : ℝ // 0 < s}) (m : ℕ) (value : ℝ) (a : X → ℂ) (unit : ∀ x ∈ Ω, a x ≠ 0)
    (principal : X → X → X → ℂ) (ν : Bool → X → Y) (mode : QuarticModeField n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ mode.imagField)
    (rs : tsupport mode.realField ⊆ e.symm '' K) (isupp : tsupport mode.imagField ⊆ e.symm '' K)
    (germs : ∀ y ∈ Ω, mode.realField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν false ∧
      mode.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 y] ν true)
    (jets : ∀ im, ForcingJet (m+1) w Ω Z (ν im) value)
    (metric : ∀ y ∈ Ω, ∀ u v : X,
      let strain := fun (f : M → Y) ↦ quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G f) y
      ((strain mode.realField : ℝ):ℂ) + Complex.I*((strain mode.imagField : ℝ):ℂ) = a y*principal u v y) :
    Nonempty (PlacedIntegerMode site.G e Ω Z K site.slope w m value (value/(w:ℝ)) 0 a principal
      (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  have sreg : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun y : Y ↦ (site.scale:ℝ)⁻¹ • y) from contDiff_id.const_smul _).contMDiff.comp site.smooth
  have price (im : Bool) (z : X) (hz : z ∈ Z) :
      ‖ν im z‖ ≤ value ∧ ∀ k ≤ m, (w:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ (ν im)) z‖ ≤ value/(w:ℝ) := by
    refine ⟨by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (jets im).budget.2.2 0 (Nat.zero_le _) z hz,?_⟩
    intro k hk
    apply (le_div_iff₀ w.property).2
    rw [norm_iteratedFDeriv_fderiv,mul_right_comm,←pow_succ]
    exact (jets im).budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  refine ⟨⟨mode,indicator_eq_of_normal_position e Ω K inside buffer _ _ rs (fun y hy ↦ (germs y hy).1),
    indicator_eq_of_normal_position e Ω K inside buffer _ _ isupp (fun y hy ↦ (germs y hy).2),
    smooth,rs,isupp,?_,?_,?_,?_⟩⟩
  · intro δ hδ y hy
    exact ⟨nativePacketBound_of_integer_mode e y (inside (sample hy)) _ _ (germs y (sample hy)).1
      w.property hδ m (price false y hy).1 (price false y hy).2,
      nativePacketBound_of_integer_mode e y (inside (sample hy)) _ _ (germs y (sample hy)).2
      w.property hδ m (price true y hy).1 (price true y hy).2⟩
  · intro u v
    simpa only [mul_zero,Complex.zero_re,mul_zero] using (contDiffOn_const (c := (0:ℝ)) : ContDiffOn ℝ ∞ (fun _ : X ↦ (0:ℝ)) Ω)
  · intro δ hδ u v k hk y hy
    simp
  · intro y hy u v
    refine ⟨unit y hy,?_⟩
    let s := site.slope
    let strain := fun f ↦ quarticPacketComponent e u v (linearStrain (I:=IM) s site.G f) y
    have restore (f : M → Y) (hf : ContMDiff IM 𝓘(ℝ,Y) ∞ f) :
        primaryMetricSpeed site.G f e u v y = s*strain f := by
      have h := primaryMetricSpeed_divided site.G f sreg hf e u v y s
      calc
        _ = s*(s⁻¹*primaryMetricSpeed site.G f e u v y) := by rw [←mul_assoc,mul_inv_cancel₀ site.slope_ne,one_mul]
        _ = _ := congrArg (fun t : ℝ ↦ s*t) h
    change (a y)⁻¹*(((primaryMetricSpeed site.G mode.realField e u v y:ℝ):ℂ)+
      Complex.I*((primaryMetricSpeed site.G mode.imagField e u v y:ℝ):ℂ)) = _
    rw [restore _ mode.realSmooth,restore _ smooth]
    have read := metric y hy u v
    calc
      _ = (s:ℂ)*((a y)⁻¹*(((strain mode.realField:ℝ):ℂ)+Complex.I*((strain mode.imagField:ℝ):ℂ))) := by push_cast; ring
      _ = _ := by
        rw [read,←mul_assoc (a y)⁻¹ (a y) (principal u v y),inv_mul_cancel₀ (unit y hy),one_mul]
        simp only [mul_zero,add_zero]


/-- Every letter of a charged first Gram word is actually in its primary
support at a point of the closed folded body. Closure causes no loss since
the registered primary support is closed on the manifold. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_primary_body_in_registered_support
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key ι n M)
    («D» : MixedIntegerWord Key ι S F n q) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U : MixedPhysicalWeight Key n M) (mask : X → ℝ)
    (named : ∀ a, U.label a=Finsupp.single (Sum.inl a.val) 1)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases phase wave
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let e := site.chart «D».source
    ∀ cover : MixedPrimaryCover L U, ∀ x ∈ W.body, x ∈ e.target →
      ∀ a : Fin U.weight.count, Sum.inl a.val ∈ «D».label.support →
        e.symm x ∈ (site.chart (cover.source a)).symm '' cover.body a := by
  classical
  intro L W e cover x body target a letter
  by_contra off
  let K := (site.chart (cover.source a)).symm '' cover.body a
  let O := e.target ∩ (e.symm : X → M) ⁻¹' Kᶜ
  have openO : IsOpen O := e.isOpen_inter_preimage_symm (cover.closed a).isOpen_compl
  have atX : O ∈ 𝓝 x := openO.mem_nhds ⟨target,off⟩
  change x ∈ closure {y | y ∈ «D».domain ∧ (W.forcing.1 y ≠ 0 ∨ W.forcing.2 y ≠ 0)} at body
  obtain ⟨y,here,solve,nonzero⟩ := (mem_closure_iff_nhds.mp body) O atX
  have vanish (u v : X) : foldedIntegerSource (L.forcing U U U 0 «D».source u v y) «D».label = 0 := by
    by_contra nz
    have active := (charged_first_gram_word_support cover named «D».source y u v «D».label
      ((foldedIntegerSource_ne_zero_iff _ _).1 nz)).1 a letter
    exact here.2 active
  have all (u v : X) : integerReturnPrincipal tensor W.forcing u v y = 0 := by
    have read := «D».withFoldedSource_reads tensor site phase wave U U U 0 mask inside «D».source y solve
      (e.map_target (inside solve)) u v
    let T := (e : M → X) ∘ (e.symm : X → M)
    change integerReturnPrincipal tensor W.forcing u v y = (mask y : ℂ)*
      (foldedIntegerSource (L.forcing U U U 0 «D».source (fderiv ℝ T y u) (fderiv ℝ T y v) (T y)) «D».label+
       foldedIntegerSource (L.forcing U U U 0 «D».source (fderiv ℝ T y v) (fderiv ℝ T y u) (T y)) «D».label)/2 at read
    have self : T y = y := e.right_inv (inside solve)
    simpa only [self,vanish,add_zero,mul_zero,zero_div] using read
  have zero := integerReturnPrincipal_zero_at tensor W.forcing y all
  exact nonzero.elim (fun h ↦ h zero.1) (fun h ↦ h zero.2)

#print axioms CriticalEmbedding.Endpoint.folded_primary_body_in_registered_support

/-- The registered chart and the true body of the primary return determine
its complete axial jet at the sample. The held atlas price is measured at
the original covector, also when the word is read in another chart. -/
theorem _root_.CriticalEmbedding.Endpoint.folded_primary_phase_on_body
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (site : MixedPhysicalSite Key ι n M)
    («D» : MixedIntegerWord Key ι S F n q) (U : MixedPhysicalWeight Key n M)
    (src : Fin U.weight.count → FixedGaussianMaterial site) (other : Key → M → ℝ) (wave : Key → ℝ)
    (mask : X → ℝ) (named : ∀ a, U.label a=Finsupp.single (Sum.inl a.val) 1)
    (inside : «D».domain ⊆ (site.chart «D».source).target) :
    let L := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let W := «D».withFoldedSource tensor L U U U 0 mask
    let e := site.chart «D».source
    ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → ι × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ∀ a : Fin U.weight.count, Sum.inl a.val ∈ «D».label.support →
      ∀ x ∈ W.body, x ∈ site.obs «D».source →
      let φ := L.phase «D».source (Sum.inl a.val)
      let cov := (geometry a).2.2
      (φ =ᶠ[𝓝 x] fun y ↦ cov ((site.chart (cover.source a)) (e.symm y)-(geometry a).2.1)) ∧
      ∀ N k : ℕ, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k φ x‖ ≤
          ‖cov‖*(site.atlas.integerPacketTransitionCost site.window site.closed site.inside N)^k := by
  classical
  intro L W e cover geometry layout a letter x used observed φ cov
  have target : x ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff «D».source) _ _ observed
  have support := Endpoint.folded_primary_body_in_registered_support tensor site «D»
    (chargedPhaseRegister src other) wave U mask named inside cover x used target a letter
  have hit : e.symm x ∈ (src a).chart.symm '' (src a).body := by
    obtain ⟨y,hy,back⟩ := support
    exact ⟨y,(layout a).2.2.2.2 hy,by simpa only [FixedGaussianMaterial.chart,(layout a).2.1] using back⟩
  refine ⟨layout.observer_germ other a e target support,?_⟩
  intro N k first high
  exact (layout.phase_price_of_source_body other a «D».source x observed hit N).2 k first high

#print axioms CriticalEmbedding.Endpoint.folded_primary_phase_on_body


theorem _root_.CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (Mrow R_B : ℝ) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω Z : Set X) (row : X → S →L[ℝ] CriticalEmbedding.E q),
      IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Function.Surjective (row x)) →
      ContDiffOn ℝ ∞ row Ω →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
      (∀ x ∈ Z, ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)‖ ≤ R_B) →
      ForcingJet N b Ω Z (fun x ↦ metricKernelProjection met (row x)) fee := by
  obtain ⟨A,hA,operator⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W := CriticalEmbedding.E q) met positive R_B N
  let m₀ := max 1 Mrow
  have one : 1 ≤ m₀ := le_max_left _ _
  let cost := fun k : ℕ ↦ (k.factorial:ℝ)*A*m₀^k
  have nonneg (k : ℕ) : 0 ≤ cost k := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (pow_nonneg (zero_le_one.trans one) _)
  refine ⟨∑ k ∈ Finset.range (N+1), cost k,Finset.sum_nonneg (fun k _ ↦ nonneg k),?_⟩
  intro b Ω Z row op inside onto regRow inner inverse
  let proj := (metricKernelProjection met : (S →L[ℝ] CriticalEmbedding.E q) → (S →L[ℝ] S))
  have smooth := contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const regRow
    (fun _ _ ↦ positive) onto
  refine ⟨smooth,smooth.of_le (by simp),Finset.sum_nonneg (fun k _ ↦ nonneg k),?_⟩
  intro k hk x hx
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := metricRowRightInverse h (row x)
  have right : (row x).comp R = ContinuousLinearMap.id ℝ (CriticalEmbedding.E q) := by
    apply ContinuousLinearMap.ext
    exact metricRowRightInverse_rightInverse h (fun v hv ↦ real_inner_self_pos.mpr hv) (row x) (onto x (inside hx))
  obtain ⟨regular,outer⟩ := operator (row x) R right (inverse x hx)
  obtain ⟨nbhd,near,reg⟩ := regular.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,hO,openO,pointO⟩ := mem_nhds_iff.mp near
  have nearU : Ω ∩ row ⁻¹' O ∈ 𝓝 x := inter_mem (op.mem_nhds (inside hx))
    ((regRow.continuousOn.continuousAt (op.mem_nhds (inside hx))).preimage_mem_nhds (openO.mem_nhds pointO))
  obtain ⟨U,hU,openU,pointU⟩ := mem_nhds_iff.mp nearU
  have smoothU : ContDiffOn ℝ (k : ℕ∞ω) row U := (regRow.mono (fun _ hz ↦ (hU hz).1)).of_le (by simp)
  have maps : MapsTo row U O := fun _ hy ↦ (hU hy).2
  have chain := norm_iteratedFDerivWithin_comp_le (reg.mono hO) smoothU (n := k) le_rfl
    openO.uniqueDiffOn openU.uniqueDiffOn maps pointU (C := A) («D» := m₀/(b:ℝ))
    (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i openO pointO]; exact outer i (hi.trans hk))
    (fun i hi hik ↦ by
      rw [iteratedFDerivWithin_of_isOpen i openU pointU,div_pow]
      apply (le_div_iff₀ (pow_pos b.property i)).2
      rw [mul_comm]
      have power : m₀ ≤ m₀^i := by simpa only [pow_one] using pow_le_pow_right₀ one hi
      exact (inner i hi (hik.trans hk) x hx).trans ((le_max_right 1 Mrow).trans power))
  rw [iteratedFDerivWithin_of_isOpen k openU pointU] at chain
  calc
    _ ≤ (b:ℝ)^k*((k.factorial:ℝ)*A*(m₀/(b:ℝ))^k) := mul_le_mul_of_nonneg_left chain (pow_nonneg b.property.le _)
    _ = cost k := by dsimp only [cost]; rw [div_pow]; field_simp [b.property.ne'] <;> ring
    _ ≤ _ := Finset.single_le_sum (fun l _ ↦ nonneg l) (Finset.mem_range.mpr (by omega))

#print axioms CriticalEmbedding.Endpoint.exists_physical_projection_positive_jet_price

/-- The early constant is shared by both unmodulated normal envelopes of the
actual folded word. The price of the selected source enters linearly; the
zeroth material row comes from the divided full second form of the same map. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (N : ℕ)
    (H₀ R₀ R_B F₀ E₀ : ℝ) (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
      (site : MixedPhysicalSite Key ι n M) («D» : MixedIntegerWord Key ι S F n q)
      (U V Z : MixedPhysicalWeight Key n M) (grade : Fin 3) (mask : X → ℝ),
      let W := «D».withFoldedSource tensor site U V Z grade mask
      let e := site.chart «D».source
      let G := site.G ∘ (e.symm : X → M)
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^«D».exponent),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let source := fun im : Bool ↦ if im then W.forcing.2 else W.forcing.1
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
          ((-1/2:ℝ) • metricRowCoefficient met (B y) (source im y))))
      MixedWordNativeSource tensor «D» site U V Z grade N mask →
      IsOpen «D».domain → «D».domain ⊆ e.target → «D».samples ⊆ «D».domain → site.amplitude^«D».exponent ≤ 1 →
      ∀ (cG G₀ : ℝ), PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b N
        cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ «D».samples, ‖site.slope⁻¹ • nativeSecondFormArray G x‖ ≤ H₀) →
      ∀ im, ForcingJet N b «D».domain «D».samples (ν im) (fee*max 0 «D».seed) := by
  let B₀ := ‖Coefficients.ReachedShape.assembleShapeRows q tensor‖*(F₀*E₀*H₀)
  have hB : 0 ≤ B₀ := mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hF hE) hH)
  let Mrow := B₀+‖Coefficients.ReachedShape.assembleShapeRows q tensor‖*R₀
  obtain ⟨liftFee,liftNonneg,buyLift⟩ :=
    PhysicalSourceRowGeometry.normalSynthesisMap_jet (k:=q) tensor N B₀ R₀ R_B F₀ E₀ hB hR hinv hF hE
  obtain ⟨projectionFee,hProj,buyProjection⟩ := Endpoint.exists_physical_projection_positive_jet_price
    (n:=n) (q:=q) met positive Mrow R_B N
  let price := (2:ℝ)^N*liftFee*(1/2*(1+(2:ℝ)^N*projectionFee))
  have priceNonneg : 0 ≤ price := by dsimp only [price]; positivity
  refine ⟨price,priceNonneg,?_⟩
  intro F ι _ _ _ site «D» U V Z grade mask W e G b B source ν native op inside sample small cG G₀ geo full im
  have narrow : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have zero (x : X) (hx : x ∈ «D».samples) : ‖B x‖ ≤ B₀ :=
    PhysicalSourceRowGeometry.material_row_norm_of_full_normal tensor geo hF hE hH x hx (full x hx)
  have rows : ForcingJet N b «D».domain «D».samples B Mrow :=
    primary_material_row_jet tensor geo op sample narrow hR hB zero
  have lift := buyLift b narrow site.slope cG G₀ G «D».frame «D».strength «D».domain «D».samples op sample geo zero
  have projection := buyProjection b «D».domain «D».samples B op sample geo.onto geo.rowSmooth
    (fun k _ hk x hx ↦ rows.budget.2.2 k hk x hx) geo.inverse
  have input := native.folded_input op inside sample small
  change IntegerReturnInput «D».domain «D».samples «D».outerBody b N «D».seed W.forcing at input
  have cov : ForcingJet N b «D».domain «D».samples (source im) (max 0 «D».seed) := by
    cases im
    · exact ⟨input.1,input.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).1).trans (le_max_right _ _)⟩
    · exact ⟨input.2.1,input.2.1.of_le (by simp),le_max_left _ _,
        fun k hk x hx ↦ ((input.2.2.2 k hk x hx).2).trans (le_max_right _ _)⟩
  have result := normal_position_jet_from_synthesis tensor met site.slope G «D».frame «D».strength
    (source im) op sample geo.onto projection lift cov
  convert result using 1 <;> dsimp only [price] <;> ring

#print axioms CriticalEmbedding.Endpoint.exists_folded_normal_envelope_price


private theorem folded_normal_trig_jet (im : Bool) (N : ℕ) (Ω Z : Set X)
    (op : IsOpen Ω) (sample : Z ⊆ Ω) (w b : {s : ℝ // 0 < s}) (wb : (w:ℝ) ≤ b) (b1 : (b:ℝ) ≤ 1)
    (ψ : X → ℝ) (R : X → Y) (reg : ContDiffOn ℝ ∞ ψ Ω) {M K : ℝ}
    (phase : ∀ k < N, ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ψ x‖ ≤ M)
    (paid : ForcingJet N b Ω Z R K) :
    let C := GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n)*
      GlobalEmbedding.Paper.incrementsFastMultiplierConstant N M
    ForcingJet N w Ω Z (GlobalEmbedding.Continuation.actualTrigModulation im ψ w R) (max 0 C*K) := by
  intro C
  have smooth := GlobalEmbedding.Continuation.actualTrigModulation_contDiffOn im ψ w R Ω reg paid.smooth
  refine ⟨smooth,smooth.of_le (by simp),mul_nonneg (le_max_left _ _) paid.budget.2.1,?_⟩
  intro k hk x hx
  exact (GlobalEmbedding.Continuation.actualTrigModulation_weighted_jet_bound im N k hk Ω op
    ψ R reg paid.smooth x (sample hx) w b M K w.property wb b1 paid.budget.2.1
    (fun l hl ↦ phase l hl x hx) (fun l hl ↦ paid.budget.2.2 l hl x hx)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ C) paid.budget.2.1)


/-- The doubled charged primary has a placed normal component at its true
wavelength. The carrier and its transition price are read on the closed
folded body of the same registered material. The remaining principal is
exactly the projection tested by the ordinary tangential inverse. -/
theorem _root_.CriticalEmbedding.Endpoint.exists_priced_charged_double_normal_mode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) (m : ℕ)
    (H₀ R₀ R_B F₀ E₀ V T : ℝ) (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hinv : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hV : 0 ≤ V) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
      (site : MixedPhysicalSite Key ι n M) (owner : M → ι) {H : ι → Type*}
      {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)} {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
      {r : ℝ} (R : ∀ x : M, OriginalSpatialSiteRoom (h:=q) site (owner x) tensor met (law (owner x)) (body (owner x)) r x)
      (E : ReachedGaussianPartition R) (i : ↥E.labels) («D» : MixedIntegerWord Key ι S F n q)
      (U : MixedPhysicalWeight Key n M) (src : Fin U.weight.count → FixedGaussianMaterial site)
      (other : Key → M → ℝ) (later : Key → ℝ) (mask : X → ℝ) (slot : Fin U.weight.count),
      let e := site.chart «D».source
      let w : {s : ℝ // 0 < s} := ⟨site.amplitude^«D».exponent,Real.rpow_pos_of_pos site.positive _⟩
      let b : {s : ℝ // 0 < s} := ⟨Real.sqrt (w:ℝ),Real.sqrt_pos.2 w.property⟩
      let phase := chargedPhaseRegister src other
      let wave := chargedWaveRegister U.weight.count b later
      let L := site.withMaterialPhases phase wave
      let W := «D».withFoldedSource tensor L U U U 0 mask
      let G := site.G ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow tensor site.slope G «D».frame «D».strength
      let P := fun x ↦ metricKernelProjection met (B x)
      let a := materialIntegerPhase «D».label (L.phase «D».source) (L.wavelength «D».source)
      let rhs := fun (im : Bool) (y : X) ↦ if im then
        (a y).im • W.forcing.1 y+(a y).re • W.forcing.2 y else
        (a y).re • W.forcing.1 y-(a y).im • W.forcing.2 y
      let ν := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) • metricRowCoefficient met (B y) (rhs im y))))
      let principal := fun u v x ↦
        let t := tensor.symm (symmetricSquareProduct X u v)
        (W.forcing.1 x t : ℂ)+Complex.I*(W.forcing.2 x t:ℂ)-
          ((W.forcing.1 x (P x t):ℂ)+Complex.I*(W.forcing.2 x (P x t):ℂ))
      let value := K*max 0 «D».seed
      «D».label = Finsupp.single (.inl slot.val : Key) (2:ℤ) →
      (∀ l, U.label l=Finsupp.single (.inl l.val : Key) 1) →
      ∀ (cover : MixedPrimaryCover L U) (geometry : Fin U.weight.count → ι × X × StrongDual ℝ X),
      ChargedPhaseLayout cover src geometry → ‖(geometry slot).2.2‖ ≤ V → site.transition (m+1) ≤ T →
      MixedWordNativeSource tensor «D» L U U U 0 (m+1) mask → IsOpen «D».domain → «D».domain ⊆ e.target →
      «D».samples ⊆ «D».domain → IsCompact «D».outerBody → «D».outerBody ⊆ «D».domain →
      «D».samples ∩ W.body ⊆ site.obs «D».source → (w:ℝ) ≤ 1 → ∀ cG G₀ : ℝ,
      PhysicalSourceRowGeometry tensor site.slope G «D».frame «D».strength «D».domain «D».samples b b (m+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ «D».samples, ‖site.slope⁻¹ • nativeSecondFormArray G x‖ ≤ H₀) →
      Nonempty (PlacedIntegerMode site.G e «D».domain «D».samples W.body site.slope w m value (value/(w:ℝ)) 0
        a principal (fun _ _ _ ↦ 0) (ν false) (ν true)) := by
  classical
  obtain ⟨slowFee,hs,buy⟩ := Endpoint.exists_folded_normal_envelope_price (n:=n) (q:=q) (M:=M)
    tensor met positive (m+1) H₀ R₀ R_B F₀ E₀ hH hR hinv hF hE
  let Mφ := 2*(V*T^(m+2))
  let C := GlobalEmbedding.Continuation.euclideanTargetCoordinateCost (criticalDim n)*
    GlobalEmbedding.Paper.incrementsFastMultiplierConstant (m+1) Mφ
  let fee := 2*(max 0 C*slowFee)
  have nn : 0 ≤ fee := mul_nonneg (by norm_num) (mul_nonneg (le_max_left _ _) hs)
  refine ⟨fee,nn,?_⟩
  intro F ι _ _ _ site owner H law body r R E i «D» U src other later mask slot e w b phase wave
    L W G B P a rhs ν principal value label named cover geometry layout bounded transition native op inside sample
    compact buffer seen small cG G₀ geo full
  let key := (Sum.inl slot.val : Key)
  let φ := L.phase «D».source key
  let ψ := fun y : X ↦ (2:ℝ) • φ y
  let live := «D».samples ∩ W.body
  have liveIn : live ⊆ «D».domain := fun _ hx ↦ sample hx.1
  have sq : (b:ℝ)^2 = w := Real.sq_sqrt w.property.le
  have wb : (w:ℝ) ≤ b := by nlinarith [b.property,w.property,small,mul_nonneg w.property.le (sub_nonneg.mpr small)]
  have b1 : (b:ℝ) ≤ 1 := by simpa only [b,Real.sqrt_one] using Real.sqrt_le_sqrt small
  have atlas : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) (site.center _) site.scale
  have fReg : ContDiffOn ℝ ∞ φ «D».domain := by
    intro y hy
    change ContDiffWithinAt ℝ ∞ (chargedPhaseRegister src other (.inl slot.val) ∘ (e.symm : X → M)) «D».domain y
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
    exact ((((src slot).extension.smooth _).comp y (contMDiffAt_symm_of_mem_maximalAtlas atlas (inside hy))).contDiffAt).contDiffWithinAt
  have ψreg : ContDiffOn ℝ ∞ ψ «D».domain := fReg.const_smul 2
  have mark : key ∈ «D».label.support := by simp [label,key]
  have phasePrice (k : ℕ) (hk : k < m+1) (x : X) (hx : x ∈ live) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ψ x‖ ≤ Mφ := by
    have actual := (Endpoint.folded_primary_phase_on_body tensor site «D» U src other wave mask named inside
      cover geometry layout slot mark x hx.2 (seen hx)).2 (m+1) (k+1) (by omega) (by omega)
    have ζ : 0 ≤ site.transition (m+1) := zero_le_one.trans
      (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside (m+1)).1
    have scale : site.transition (m+1)^(k+1) ≤ T^(m+2) :=
      (pow_le_pow_left₀ ζ transition _).trans (pow_le_pow_right₀ hT (by omega))
    have read : ‖iteratedFDeriv ℝ (k+1) φ x‖ ≤ V*T^(m+2) :=
      actual.trans (mul_le_mul bounded scale (pow_nonneg ζ _) hV)
    have atX : ContDiffAt ℝ (k+1) φ x := (fReg.contDiffAt (op.mem_nhds (liveIn hx))).of_le (by simp)
    change (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ((2:ℝ) • φ) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply atX,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ b.property.le b1) (mul_nonneg (by norm_num) (norm_nonneg _))).trans
      (by simpa only [one_mul,Mφ] using mul_le_mul_of_nonneg_left read (by norm_num : (0:ℝ) ≤ 2))
  have angle (y : X) : a y = Complex.exp (((ψ y/(w:ℝ):ℝ):ℂ)*Complex.I) := by
    have atKey : L.wavelength «D».source (.inl slot.val) = (w:ℝ) := by
      change chargedWaveRegister U.weight.count (b:ℝ) later (.inl slot.val) = (w:ℝ)
      simpa only [chargedWaveRegister,if_pos slot.isLt] using sq
    have addAngles : (∑ l ∈ «D».label.support, («D».label l:ℝ)*L.phase «D».source l y/L.wavelength «D».source l) =
        ψ y/(w:ℝ) := by
      rw [label]
      simp [atKey,ψ,φ,key,smul_eq_mul]
    rw [mul_comm _ Complex.I,←addAngles]
    exact congrFun (integer_carrier_product_eq_exp «D».label (L.phase «D».source) (L.wavelength «D».source)) y
  have areg : ContDiffOn ℝ ∞ a «D».domain := by
    have f : a = fun y ↦ Complex.exp (((ψ y/(w:ℝ):ℝ):ℂ)*Complex.I) := funext angle
    rw [f]
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (ψreg.div_const _)).mul contDiffOn_const).cexp
  have unit (x : X) (_ : x ∈ «D».domain) : a x ≠ 0 := by rw [angle]; exact Complex.exp_ne_zero _
  let slow := fun (im : Bool) (y : X) ↦ «D».frame y («D».strength y
    ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm ((-1/2:ℝ) •
      metricRowCoefficient met (B y) ((if im then W.forcing.2 else W.forcing.1) y))))
  have paid (im : Bool) : ForcingJet (m+1) b «D».domain «D».samples (slow im) (slowFee*max 0 «D».seed) :=
    buy L «D» U U U 0 mask native op inside sample small cG G₀ geo full im
  have localPaid (im : Bool) : ForcingJet (m+1) b «D».domain live (slow im) (slowFee*max 0 «D».seed) :=
    ⟨(paid im).smooth,(paid im).budget.1,(paid im).budget.2.1,fun k hk y hy ↦ (paid im).budget.2.2 k hk y hy.1⟩
  let trig := fun (s im : Bool) ↦ GlobalEmbedding.Continuation.actualTrigModulation s ψ w (slow im)
  have priced (s im : Bool) : ForcingJet (m+1) w «D».domain live (trig s im) (max 0 C*(slowFee*max 0 «D».seed)) :=
    folded_normal_trig_jet s (m+1) «D».domain live op liveIn w b wb b1 ψ (slow im) ψreg phasePrice (localPaid im)
  have realPart (y : X) : ν false y = (trig false false-trig true true) y := by
    rw [(folded_position_modulation met (B y) («D».frame y) («D».strength y) (W.forcing.1 y) (W.forcing.2 y) (a y)).1]
    ext k
    change (a y*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).re = _
    simp [trig,GlobalEmbedding.Continuation.actualTrigModulation,angle,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.mul_re,Complex.mul_im]
  have imagPart (y : X) : ν true y = (trig true false+trig false true) y := by
    rw [(folded_position_modulation met (B y) («D».frame y) («D».strength y) (W.forcing.1 y) (W.forcing.2 y) (a y)).2]
    ext k
    change (a y*(((slow false y k:ℝ):ℂ)+Complex.I*((slow true y k:ℝ):ℂ))).im = _
    simp [trig,GlobalEmbedding.Continuation.actualTrigModulation,angle,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.mul_re,Complex.mul_im,add_comm]
  have jetsLive (im : Bool) : ForcingJet (m+1) w «D».domain live (ν im) value := by
    have cost : max 0 C*(slowFee*max 0 «D».seed) + max 0 C*(slowFee*max 0 «D».seed) = value := by
      dsimp only [value,fee]; ring
    cases im
    · rw [←cost,funext realPart]
      exact ForcingJet.sub op liveIn (priced false false) (priced true true)
    · rw [←cost,funext imagPart]
      exact ForcingJet.add op liveIn (priced true false) (priced false true)
  have jets (im : Bool) : ForcingJet (m+1) w «D».domain «D».samples (ν im) value := by
    refine ⟨(jetsLive im).smooth,(jetsLive im).budget.1,(jetsLive im).budget.2.1,?_⟩
    intro k hk y hy
    by_cases h : y ∈ W.body
    · exact (jetsLive im).budget.2.2 k hk y ⟨hy,h⟩
    · have closed : IsClosed W.body := isClosed_closure
      have zero : ν im =ᶠ[𝓝 y] (fun _ ↦ (0 : Y)) := by
        filter_upwards [op.mem_nhds (sample hy),closed.compl_mem_nhds h] with z hz out
        obtain ⟨re,imag⟩ := mixedWordBody_exterior W.forcing hz out
        cases im <;> simp [ν,rhs,re,imag,metricRowCoefficient]
      rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
      simpa using (jetsLive im).budget.2.1
  obtain ⟨mode,smoo,rs,isupp,germs,reading⟩ := Endpoint.charged_folded_normal_positions R E i «D»
    phase wave U U U 0 mask (m+1) native op inside sample compact buffer small geo areg
  have raw := native.folded_input op inside sample small
  have sub : W.body ⊆ «D».outerBody := mixedWordBody_subset W.forcing compact.isClosed raw.2.2.1
  exact placed_normal_component site e «D».domain «D».samples W.body op inside sample (sub.trans buffer) w m value
    a unit principal ν mode smoo rs isupp germs jets reading

#print axioms CriticalEmbedding.Endpoint.exists_priced_charged_double_normal_mode

end SampledPureReturn

section ReconstructedGroundEnergy

open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
  CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1 Endpoint.GaussianPrimary
  CriticalEmbedding.NewBatch09 Correction.IntegerCarriers Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical ComplexOrder MatrixOrder
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem chargedSpatialKernelZero (ξ : StrongDual ℝ X) (a b : X → Y)
    (y : X) (α : ℝ) (dα : StrongDual ℝ X) (u v : X) :
    spatialAmplitudeKernel ξ a b 0 y α dα u v =
      α^2 * GaussianPrimary.kernel ξ a b 0 y u v := by
  simp only [spatialAmplitudeKernel,zero_pow (by decide : (3:ℕ) ≠ 0),
    zero_pow (by decide : (4:ℕ) ≠ 0),zero_mul,add_zero]

private theorem chargedSingleGroundKernel (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → StrongDual ℝ X) (ρ : ℝ) (y u v : X) :
    let amp := m.chartAmplitude χ coord (fun _ ↦ 0) (fun _ _ ↦ 0) true
    GaussianPrimary.kernel m.frequency (amp false ρ) (amp true ρ) 0 y u v =
      (1/2:ℝ) * (χ (ρ • y))^2 * Real.exp (-(m.damping y y)) *
        (‖m.realCoeff 0‖^2 + ‖m.imagCoeff 0‖^2) * m.frequency u * m.frequency v := by
  intro amp
  let a := fun t : X ↦ χ (ρ • t) • m.realCoeff 0
  let b := fun t : X ↦ χ (ρ • t) • m.imagCoeff 0
  have read (side : Bool) :
      amp side ρ = fun t ↦ chirpedPiece side m.damping m.chirp (a t) (b t) t := by
    funext t
    have poly (w : Fin 1 → Y) :
        m.polynomial coord (fun _ ↦ 0) (fun _ _ ↦ 0) w t = w 0 := by
      simp [PolynomialMark.polynomial,Fin.sum_univ_one]
    have factor : relativeFactor (fun x ↦ m.damping x x) t =
        Real.exp ((‖t‖^2-m.damping t t)/2) := by
      unfold relativeFactor
      congr 1
      ring
    dsimp only [a,b]
    rw [chirpedPiece_common_scale]
    cases side <;> simp only [amp,PolynomialMark.chartAmplitude,PolynomialMark.chirped,
      if_true,Bool.false_eq_true,if_false,poly,factor,chirpedPiece,smul_smul,mul_comm]
  rw [read false,read true,chirped_zero_width m.frequency m.damping m.chirp a b y u v]
  simp only [a,b,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

private theorem chargedNormalGroundAgreement
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S q F e σ) (z : X) (hz : z ∈ N.domain)
    (regular : ContDiffAt ℝ ∞ (F ∘ (e.symm : X → M)) z)
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X) (b : Fin 2 → StrongDual ℝ X)
    (hb : ∀ i, b i ∈ (normedMixedStressPencil N.stress (N.row z) ξ).ker)
    (m : PolynomialMark (Fin 1) n (criticalDim n))
    (freq : m.frequency = ξ)
    (damp : m.damping = markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)
    (realCol : m.realCoeff 0 = N.groundVector z m.frequency (b 0))
    (imagCol : m.imagCoeff 0 = N.groundVector z m.frequency (b 1))
    (pre : List (Fin n → MvPolynomial (Fin n) ℂ)) (χ : X → ℝ)
    (coord : Fin n → StrongDual ℝ X) (ρ α : ℝ) (dα : StrongDual ℝ X) (y u v : X) :
    let fs := pre ++ [rankOne (nativeRightColumn b) (1 : MvPolynomial (Fin n) ℂ)]
    let AB := finitePrimaryCovectorAmplitudes H hs hp χ ρ 0 fs
    let V := primaryReconstructedAmplitudes N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) ξ AB.1 AB.2 z 0
    let amp := m.chartAmplitude χ coord (fun _ ↦ 0) (fun _ _ ↦ 0) true
    let reconstructed := spatialAmplitudeKernel ξ (fun t ↦ (V t).1) (fun t ↦ (V t).2) 0 y α dα u v
    reconstructed = spatialAmplitudeKernel m.frequency (amp false ρ) (amp true ρ) 0 y α dα u v ∧
      reconstructed = α^2 * ((1/2:ℝ) * (χ (ρ • y))^2 * Real.exp (-(primaryHessian H y y).im) *
        N.groundEnergy z ξ (b 0) (b 1) * ξ u * ξ v) := by
  intro fs AB V amp reconstructed
  have lift : reconstructed = α^2 * ((1/2:ℝ) * (χ (ρ • y))^2 * Real.exp (-(primaryHessian H y y).im) *
      N.groundEnergy z ξ (b 0) (b 1) * ξ u * ξ v) := by
    unfold reconstructed
    rw [chargedSpatialKernelZero]
    exact congrArg (fun s : ℝ ↦ α^2 * s)
      (normalMeanChart_finitePrimary_kernel_zero N z hz regular H hs hp ξ b hb pre χ ρ y u v)
  have decay : m.damping y y = (primaryHessian H y y).im := by rw [damp] <;> rfl
  refine ⟨lift.trans ?_,lift⟩
  unfold amp
  rw [chargedSpatialKernelZero,chargedSingleGroundKernel m χ coord ρ y u v,
    decay,realCol,imagCol,freq,NormalMeanChart.groundEnergy]

/-- Compare the physical ground packet with the reconstructed packet on the
same angular draw. The normal synthesis already rotates the columns to
(−N₁,N₀). The statement is confined to their masked Hermitian slot at
width zero, for arbitrary offset cutoff scale and test directions. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_ground_packet_zero
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ι H₀ : Type*} [Fintype ι] {site : MixedPhysicalSite Key ι n M} {i : ι}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=q) site i tensor met laws body r x)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : X) (hz : z ∈ R.active)
    (pre : List (Fin n → MvPolynomial (Fin n) ℂ)) (mask : X → ℝ) (ρ : ℝ) (y u v : X) :
    let P := R.packet
    let field := P.original j
    let p := (z,field.offset z + P.samplingRadius • (P.key j θ).val)
    let data := field.angular.physical p (P.phasePoint_mem j θ z (R.subset hz))
    let H := field.angular.hessian p
    let b := field.angular.right p
    let ξ := field.frequency p
    let menu := P.groundPacket j R.ground.gate R.ground.smoothGate R.ground.gateSupport
      R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut
    let m := menu.mark θ (0,z)
    let fs := pre ++ [rankOne (nativeRightColumn b) (1 : MvPolynomial (Fin n) ℂ)]
    let AB := finitePrimaryCovectorAmplitudes H data.2.2.1 data.2.2.2.2.1 R.ground.cut ρ 0 fs
    let V := primaryReconstructedAmplitudes R.normal.stress site.σ
      (site.reference ∘ ((site.chart i).symm : X → M)) R.normal.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) ξ AB.1 AB.2 z 0
    let amp := m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.multi true
    let reconstructed := spatialAmplitudeKernel ξ (fun t ↦ (V t).1) (fun t ↦ (V t).2)
      0 y (mask z) (fderiv ℝ mask z) u v
    reconstructed = spatialAmplitudeKernel m.frequency (amp false ρ) (amp true ρ)
      0 y (mask z) (fderiv ℝ mask z) u v ∧
      reconstructed = (mask z)^2 * ((1/2:ℝ) * (R.ground.cut (ρ • y))^2 *
        Real.exp (-(primaryHessian H y y).im) *
        R.normal.groundEnergy z ξ (b 0) (b 1) * ξ u * ξ v) := by
  intro P field p data H b ξ menu m fs AB V amp reconstructed
  have inRoom : z ∈ P.window := R.subset hz
  have inDomain : z ∈ R.normal.domain := P.inDomain inRoom
  have atlas : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ (site.reference ∘ ((site.chart i).symm : X → M)) z :=
    ((site.smooth ((site.chart i).symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (R.normal.inside inDomain))).contDiffAt
  have null (k : Fin 2) : b k ∈ (normedMixedStressPencil R.normal.stress (R.normal.row z) ξ).ker :=
    (mem_normedMixedStressPencil_ker_iff _ _ _ _).mpr
      ((mem_mixedStressPencil_ker_iff _ _ _ _).mp (data.1 k))
  have read := P.ground_packet_at j R.ground.smoothGate R.ground.gateSupport
    R.ground.smoothCut R.ground.compactCut R.ground.unitCut z inRoom
    (R.ground.plateau z (subset_closure hz)).eq_of_nhds θ
  exact chargedNormalGroundAgreement R.normal z inDomain regular H data.2.2.1 data.2.2.2.2.1
    ξ b null m read.1 read.2.2.1 read.2.2.2.2.1 read.2.2.2.2.2.1 pre R.ground.cut
    menu.coordinate ρ (mask z) (fderiv ℝ mask z) y u v

#print axioms CriticalEmbedding.Endpoint.charged_ground_packet_zero

end ReconstructedGroundEnergy

section RegisteredMixedCenterPlacement

open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
  (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
    (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
  (Eᵣ : ReachedGaussianPartition Rᵣ)

/-- The two positive Gaussian moment tables serve every occupied solving cell.
Each mixed word reads its determinant on the same nodes that built the two
charged phase registers and their buffered covers. -/
theorem ReachedGaussianPartition.exists_registered_mixed_cell_draws [DecidableEq L] {I : Type*} [Fintype I] [DecidableEq I]
    (order p N sheets degree slots:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (widthEq:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:Eᵣ.PhysicalBumps Rᵣ w) (wide:∀i:↥Eᵣ.labels,8*(w:ℝ)≤Eᵣ.width i.val)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.count≤sheets)
    (cut:∀i:↥Eᵣ.labels,(Rᵣ i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥Eᵣ.labels,(Rᵣ i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,Eᵣ.admitsBand Rᵣ order par (x t) site.amplitude i a)
    (arity:∀i:↥Eᵣ.labels,Fin (Rᵣ i.val).packet.count→ℕ)
    (selected:∀i,(Rᵣ i.val).packet.arity=fun j=>arity i j+1)
    (A δ fee tolerance:ℝ) (hA:1≤A) (hδ:0<δ) (feeNN:0≤fee) (tol:0<tolerance)
    (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (widths : ∀ i, Eᵣ.width i ≤ 16*(w:ℝ)) (reserve : ℝ≥0) (hr : 0 < reserve)
    (strata : ∀ i : ↥Eᵣ.labels, RadialMomentStrata (arity i) degree slots reserve) :
    let entry:=(exists_charged_lattice_reference_entry_with_span par A δ fee tolerance hA hδ feeNN tol).choose
    let e:=blockExponent stage
    let h₀:=site.amplitude
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let halo:=span*h₀^(e/2-par.β)
    let b:{s:ℝ//0<s}:=⟨Real.sqrt (h₀^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let Sites:=fun t:Fin 2=>Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)
    let Node:=Σt:Fin 2,Σi:↥Eᵣ.labels,Eᵣ.chargedGridIndex Rᵣ i (step t)×Fin slots
    let center:=fun a:Node=>physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
    let zone:=chargedVisibleClusterZone site.chart (fun a:Node=>owner a.2.1.val) center
      (fun a:Node=>(Rᵣ a.2.1.val).packet.window) halo
    h₀ ≤ entry →
    let Θ:=fun a:Node=>radialMomentBody (arity a.2.1)
    let μ:=fun a:Node=>radialMomentHaar (arity a.2.1)
    let roomCap:=materialClusterRoomPrice (n:=n) M L
    let cap:=⌈∑t:Fin 2,((roomCap*sheets*slots:ℕ):ℝ)*(2*(halo/(step t:ℝ))+5)^n⌉₊
    ∀(basis:QuarticStratumTest Node→I→StrongDual ℝ X) (rows:QuarticStratumTest Node→I→S)
      (ratio:∀a,Θ a→ℝ) (freq:∀e:QuarticStratumTest Node,∀a,Θ a→StrongDual ℝ X)
      (wave:Node→ℝ) (fast:QuarticStratumTest Node→ℝ) (ordinary mixed:ℝ) (one two:ℝ≥0),
      (∀e a,Measurable (freq e a)) →
      (∀a,(μ a).real (spectralFailure (ratio a) ordinary)≤one) →
      (∀(s:Fin 4→Fin 3)(l:Fin 4→Node),(some s,l)∈registeredClusterTests zone→
        let e:QuarticStratumTest Node:=(some s,l)
        let m:=quarticOccurrenceWord s l
        let c:=fun i=>(m i:ℝ)*(fast e/wave i)
        ∃a∈m.support,∃b∈m.support,a≠b ∧ ∀shift:StrongDual ℝ X,
          ((μ a).prod (μ b)).real {x:Θ a×Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift+c a • freq e a x.1+c b • freq e b x.2)).det| ≤ mixed}≤two) →
      Real.exp 1*((one:ℝ)/reserve+(two:ℝ)/(reserve:ℝ)^2)*
        ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ)<1 →
      ∃packets:∀t:Fin 2,∀v:Sites t,RadialFixedMomentPacket (arity v.1) degree slots,
        let draw:=fun a:Node=>(packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
        (∀a,a∈zone a→draw a∉spectralFailure (ratio a) ordinary) ∧
        ∀(other:Fin 2→(ℕ⊕ℕ)→M→ℝ) (later:Fin 2→(ℕ⊕ℕ)→ℝ),
      let index:=fun (t:Fin 2) (i:↥Eᵣ.labels)=>(Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ i (step t))).symm
      let atoms:=fun t i l=>Eᵣ.radialSiteMomentAtoms Rᵣ order i (arity i) (selected i) (packets t ⟨i,index t i l⟩)
      let prim:=fun t i=>Eᵣ.chargedGridPrimary Rᵣ order p C par (band t) i (d t) (step t)
      let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
      let lay:=fun t:Fin 2=>Σp:(Σi:↥Eᵣ.labels,Fin (Fintype.card (Eᵣ.chargedGridIndex Rᵣ i (step t)))),
        Fin 1×Fin slots
      let room:=fun (t:Fin 2) (l:Fin (U t).weight.count)=>((Fintype.equivFin (lay t)).symm l).1.1
      let ticket:=fun a:Node=>Fintype.equivFin (lay a.1)
        ⟨⟨a.2.1,Fintype.equivFin (Eᵣ.chargedGridIndex Rᵣ a.2.1 (step a.1)) a.2.2.1⟩,0,a.2.2.2⟩
      ∃(src:∀t:Fin 2,Fin (U t).weight.count→FixedGaussianMaterial site)
        (cover:∀t:Fin 2,MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (src t) (other t))
          (chargedWaveRegister (U t).weight.count (d t) (later t))) (U t)),
        (∀t,(cover t).countRate=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).coefficient ∧
          (cover t).loss=(primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2).loss*
            ⟨par.β,par.beta_pos.le⟩ ∧ Eᵣ.ChargedBufferedLayout Rᵣ (cover t) (src t)
              (Eᵣ.chargedGridPhaseData Rᵣ order (step t) (d t) (atoms t)) (room t)) ∧
        ∀(origins:L→X) (o:L) (idx:Fin n→ℤ),
          (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
          2*materialGridRadius n b≤site.atlas.radius →
          let occupied:=Finset.univ.filter fun a:Node=>∃z∈nativeGridPaletteWindow site origins b o idx,
            (site.chart o).symm z∈(site.chart ((cover a.1).source (ticket a))).symm '' (cover a.1).body (ticket a)
          ∀m:Node→₀ℤ,m∈integerPrimaryWords occupied 4 → 2≤m.support.card →
            ∃sign:Fin 4→Fin 3,∃ℓ:Fin 4→Node,
              (some sign,ℓ)∈registeredClusterTests zone ∧ quarticOccurrenceWord sign ℓ=m ∧
              (∀j,ℓ j∈m.support) ∧
              let test : QuarticStratumTest Node := (some sign,ℓ)
              mixed < |(nativeRegisteredPencilMatrix tensor (basis test) (rows test)
                (∑ a∈m.support,((m a:ℝ)*(fast test/wave a)) • freq test a (draw a))).det| := by
  classical
  intro entry e h₀ span halo b d Sites Node center zone low Θ μ roomCap cap
    basis rows ratio freq wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  obtain ⟨hn,hw,layouts⟩ := Eᵣ.charged_visible_radial_cell_words Rᵣ order p N sheets degree slots C par
    x band step spacing w widthEq within bumps wide siteSmall sheetBound cut rate value positive early admitted
    arity selected A δ fee tolerance hA hδ feeNN tol compare carried low
  obtain ⟨packets,single,passed,_⟩ := Eᵣ.registered_visible_radial_moment_grids Rᵣ w bumps widths
    step degree slots sheets reserve sheetBound arity selected hr strata halo hn hw basis rows ratio freq
    wave fast ordinary mixed one two measurable singlePrice pairPrice dependency
  refine ⟨packets,single,?_⟩
  intro other later index atoms prim U lay room ticket
  obtain ⟨src,cover,layout,visible⟩ := layouts packets other later
  refine ⟨src,cover,layout,?_⟩
  intro origins o idx active observed occupied m hm multiple
  obtain ⟨sg,letters,tested,word,retained⟩ := (visible origins o idx active observed m hm).2 multiple
  refine ⟨sg,letters,tested,word,retained,?_⟩
  simpa only [word] using passed sg letters tested

#print axioms ReachedGaussianPartition.exists_registered_mixed_cell_draws

/-- A carrier returned by the registered-band purchase gives the two physical
positions on the grid cutoff. The lower weights enter through their measured
velocity windows. The scalar inverse fees are fixed before the cell is chosen. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word
    {Idx F : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis Idx ℝ (StrongDual ℝ X))
    (basis : Module.Basis Idx ℝ F) (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (R : MixedInverseRates) (cost : MaterialGridKernelCosts) (m depth : ℕ)
    (origins : L → X) (b : {s:ℝ // 0<s}) (o : L) (idx : Fin n → ℤ)
    (label : (ℕ⊕ℕ) →₀ ℤ) (x Δ : ℝ) (hd : 0 < Δ) (h1 : Δ ≤ 1)
    (mass : (∑ l∈label.support, |(label l:ℝ)|) ≤ 4)
    (size : materialGridRadius n b ≤ (cost.spectralFraction j dual basis R:ℝ)*Δ)
    (small : (b:ℝ) ≤ 1) (fit : Real.sqrt (site.amplitude^x) ≤ b)
    (source : MaterialGridCarrierSource (q:=q) site j dual basis R cost (m+3+depth) o label
      (nativeGridCenter (origins o) b idx) (materialGridRadius n b) x Δ) :
    let N := m+3+depth
    let rates := (MaterialGridKernelCosts.rates basis R).buffered
    let fees := mixedUnitFees (κ:=ℕ⊕ℕ) (ι:=L) (q:=q) (M:=M) j dual basis rates m depth
    let cut := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N)
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx ∘
      ((site.chart o).symm : X → M)
    let ell : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ word : MixedIntegerWord (ℕ⊕ℕ) L S F n q,
      MaterialGridWordReceipt site j dual basis R cost N origins b o idx label x Δ source word ∧
      ∀ (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (grade : Fin 3)
        (primary second third : ForcingSeedRate) (τ : ℝ), 0 ≤ τ →
        (∀ z ∈ site.obs o, site.observedVelocityWindow U o N ell primary τ 0 z) →
        (1 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow V o N ell second τ 1 z) →
        (2 ≤ grade.val → ∀ z ∈ site.obs o, site.observedVelocityWindow Z o N ell third τ 2 z) →
        let actual := word.prepaidMaterialCell j site U V Z grade mask N cut primary second third τ
        actual.sourcePlaced j (site.chart o) site.G m depth site.slope site.amplitude fees.1 fees.2 ∧
          (site.chart o).symm '' actual.body ⊆ tsupport (physicalGridMask site.atlas site.center site.scale
            origins b o idx) := by
  classical
  intro N rates fees cut mask ell
  obtain ⟨word,receipt⟩ := exists_materialGridWordReceipt site j dual basis R cost N origins b o idx label
    x Δ hd h1 mass size source
  refine ⟨word,receipt,?_⟩
  intro U V Z grade primary second third τ nonnegative first priorSecond priorThird actual
  have raw := receipt.raw
  have whereRead := receipt.origin
  subst o
  have narrow : site.amplitude^word.exponent ≤ 1 := by
    rw [receipt.exponent,←Real.sq_sqrt (Real.rpow_nonneg site.positive.le x)]
    simpa using pow_le_pow_left₀ (Real.sqrt_nonneg _) (fit.trans small) 2
  have outside (y : X) (hy : y ∈ word.domain) (off : y ∉ word.outerBody) : mask y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ off (receipt.maskSupport ⟨hy,h⟩))).eq_of_nhds
  have tables (z : X) (hz : z ∈ word.samples ∩ tsupport mask) :
      MixedCellPointTables word site U V Z grade N mask cut primary second third τ z := by
    have inBody : z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b word.source idx := by
      rw [←receipt.samples]
      exact hz.1
    have obs := receipt.observed hz.1
    apply Nonempty.some
    apply word.observedGridPointTable site origins b idx N small (by rwa [receipt.exponent])
      raw.openDomain raw.inChart z (receipt.solving hz.1) inBody U V Z grade primary second third τ
    · simpa only [receipt.exponent] using first z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorSecond h z obs
    · exact fun h ↦ by simpa only [receipt.exponent] using priorThird h z obs
  have paid := word.prepaid_geometry_of_mask_samples j dual basis site rates U V Z grade N mask
    cut primary second third τ nonnegative raw outside narrow tables
  have placed := (mixedUnitFees_spec (κ:=ℕ⊕ℕ) (ι:=L) (q:=q) (M:=M) j dual basis rates m depth).2.2 actual
    (site.chart word.source) (nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _) site.G
    (contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹) site.slope site.amplitude
    site.slope_ne site.positive (show 0 < word.determinant by rw [receipt.determinant]; exact half_pos hd) narrow paid
  refine ⟨placed,?_⟩
  have support : actual.body ⊆ word.outerBody :=
    mixedWordBody_subset actual.forcing paid.compact.isClosed paid.input.2.2.1
  rw [←receipt.physicalSupport]
  exact Set.image_mono support

#print axioms CriticalEmbedding.Convergence.MaterialGridCarrierSource.exists_prepaid_placed_grid_word

/-- A compact family of registered graph rows has one determinant conversion price.
The two registered bases, the fixed receiver bases and the pivot window set the
price before the receiver chooses an isometry of its actual kernel. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem registered_graph_to_material_grid_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker) (window : Set (S →L[ℝ] CriticalEmbedding.E q))
    (compact : IsCompact window) (pivots : ∀ B ∈ window, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ B ∈ window, ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let rows := fun (B : S →L[ℝ] CriticalEmbedding.E q) (i : Idx) ↦
    rankQKernelGraph base B (registeredRows i)
  have reg : ContinuousOn (fun B ↦ ‖rows B‖) window := by
    apply ContinuousOn.norm
    apply continuousOn_pi.mpr
    intro l B hB
    have inv := (pivots B hB).contDiffAt_map_inverse.comp B (rankQBlockA_contDiff base).contDiffAt
    have smooth : ContDiffAt ℝ ∞ (rankQKernelGraph base) B := by
      unfold rankQKernelGraph
      exact contDiffAt_const.sub (contDiffAt_const.clm_comp (inv.clm_comp (rankQBlockN_contDiff base).contDiffAt))
    exact (smooth.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨bound,hbound⟩ := compact.bddAbove_image reg
  let bound₊ := max 0 bound
  let A := fun (v : Idx → F) ↦ (fun i k ↦ (basis.coord k).toContinuousLinearMap (v i) : Matrix Idx Idx ℝ)
  let T : Matrix Idx Idx ℝ := fun k l ↦ dual.repr (registeredDual l) k
  have continuousPrice : Continuous (fun v : Idx → F ↦ |(A v).det*T.det|) := by
    apply Continuous.abs
    apply Continuous.mul _ continuous_const
    simp only [A,Matrix.det_apply']
    fun_prop
  obtain ⟨price,cap⟩ := (isCompact_closedBall (0 : Idx → F) bound₊).bddAbove_image
    continuousPrice.continuousOn
  refine ⟨max 1 price,le_max_left _ _,?_⟩
  intro B hB frame ξ
  have orth : base.rangeᗮ = ⊥ := by simp [show base.range=⊤ from LinearMap.range_eq_top.mpr onto]
  have inKernel (l : Idx) : rows B l ∈ B.ker := by
    apply (rankQKernelGraph_mem_ker_iff base B (pivots B hB) (registeredRows l)).mpr
    apply Subtype.ext
    have vanishes := orth.le (rankQSchur base B (registeredRows l)).property
    simpa using vanishes
  let coords := fun l ↦ frame ⟨rows B l,inKernel l⟩
  have actualNorm : ‖rows B‖ ≤ bound₊ := (hbound ⟨B,hB,rfl⟩).trans (le_max_right _ _)
  have close : coords ∈ Metric.closedBall (0 : Idx → F) bound₊ := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_left 0 bound)]
    intro l
    change ‖frame ⟨rows B l,inKernel l⟩‖ ≤ _
    rw [frame.norm_map]
    exact (norm_le_pi_norm (rows B) l).trans actualNorm
  let cols := B.ker.subtypeL.comp frame.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have repr (l : Idx) : rows B l = ∑ k, A coords l k • (frame.symm (basis k) : S) := by
    have exp := congrArg cols (basis.sum_repr (coords l)).symm
    have ret : cols (coords l) = rows B l :=
      congrArg (fun x : B.ker ↦ (x:S)) (frame.symm_apply_apply ⟨rows B l,inKernel l⟩)
    rw [ret,map_sum] at exp
    simpa only [A,map_smul] using exp
  have dualRepr (l : Idx) : registeredDual l = ∑ k, T k l • dual k := (dual.sum_repr _).symm
  have det := nativeRegisteredPencilMatrix_change j dual registeredDual (fun l ↦ (frame.symm (basis l):S))
    (rows B) (A coords) T repr dualRepr ξ
  rw [materialGridCenterMatrix_registered]
  change |(nativeRegisteredPencilMatrix j registeredDual (rows B) ξ).det| ≤ _
  rw [det,abs_mul]
  exact mul_le_mul_of_nonneg_right ((cap ⟨coords,close,rfl⟩).trans (le_max_right _ _)) (abs_nonneg _)

#print axioms registered_graph_to_material_grid_det_price

/-- A finite cover of the bounded nominal shapes pays for every live row
in the half-radius tube. The pivot is tested on the original full-radius
tube, so the constant precedes the live sheet, the mesh and the draw. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem registered_graph_tube_det_price
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual registeredDual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (base : S →L[ℝ] CriticalEmbedding.E q) (onto : Function.Surjective base)
    (registeredRows : Module.Basis Idx ℝ base.ker)
    (nominal shell : Set (S →L[ℝ] CriticalEmbedding.E q)) (small : nominal ⊆ shell)
    (compact : IsCompact shell) (radius : ℝ) (positive : 0 < radius)
    (pivots : ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a radius, (rankQBlockA base B).IsInvertible) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ a ∈ nominal, ∀ B ∈ Metric.closedBall a (radius/2),
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph base B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  have compactNominal : IsCompact (closure nominal) :=
    compact.of_isClosed_subset isClosed_closure (closure_minimal small compact.isClosed)
  let balls := fun a : nominal ↦ Metric.ball a.val (radius/2)
  have covers : closure nominal ⊆ ⋃ a : nominal, balls a := by
    intro y hy
    obtain ⟨a,ha,nearby⟩ := Metric.mem_closure_iff.mp hy (radius/2) (half_pos positive)
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,by simpa only [balls,Metric.mem_ball,dist_comm] using nearby⟩
  obtain ⟨centers,covered⟩ := compactNominal.elim_finite_subcover balls (fun _ ↦ Metric.isOpen_ball) covers
  have pay (a : nominal) := registered_graph_to_material_grid_det_price j dual registeredDual basis
    base onto registeredRows (Metric.closedBall a.val radius) (isCompact_closedBall _ _)
    (pivots a.val a.property)
  choose cost one convertRows using pay
  let fee := 1+∑ a∈centers,cost a
  have nonnegative : 0 ≤ ∑ a∈centers,cost a := Finset.sum_nonneg fun a _ ↦ zero_le_one.trans (one a)
  refine ⟨fee,by dsimp only [fee]; linarith only [nonnegative],?_⟩
  intro a ha B hB frame ξ
  obtain ⟨c,hc,ac⟩ := mem_iUnion₂.mp (covered (subset_closure ha))
  have full : B ∈ Metric.closedBall c.val radius := by
    change dist B c.val ≤ radius
    have d₁ : dist B a ≤ radius/2 := hB
    have d₂ : dist a c.val < radius/2 := ac
    linarith only [dist_triangle B a c.val,d₁,d₂]
  have cap : cost c ≤ fee := by
    have sub := Finset.single_le_sum (s:=centers) (f:=cost) (fun p _ ↦ zero_le_one.trans (one p)) hc
    dsimp only [fee]
    linarith only [sub]
  exact (convertRows c B full frame ξ).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _))

#print axioms registered_graph_tube_det_price

/-- On a nominated Gaussian cell, its purchased quadratic windows guarantee the
pivot on an entire closed tube. Every independently registered row basis has
one price against the receiver's isometric kernel coordinates. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r/2 →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z ↦ C z.val) '' T.window cell
  let shell := C '' Z
  have contains : image ⊆ shell := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have compact : IsCompact shell :=
    (i.compact.prod (isCompact_orthogonalOutputActions (N:=CriticalEmbedding.E h))).image_of_continuousOn
      boundedNominals
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a r) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    obtain ⟨_,_,_,_,_,_,pivot⟩ := windows cell
    exact (pivot (z.val,(B,jet z.val)) ⟨z,hz,by simp [T.positive.le],
      by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close,by simp [T.positive.le]⟩).1
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact r T.positive guards
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_material_center_price

/-- A single determinant price for all the nominated centers, including
an empty family. It is fixed before the receiver, angle and installed
rows are read. The two row maps are common to the entire family. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 in
theorem ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows)
    (onto : ∀ cell : T.centers, Function.Surjective (T.nominatedShape cell))
    (boundedNominals : ContinuousOn (outputOrbitShape (i.shape packet))
      (i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : ∀ cell : T.centers, Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (H₀ : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Q₀ : PencilStressCoordinates n →ₗ[ℝ] Z) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ cell : T.centers, ∀ z ∈ T.window cell,
      ∀ (B : S →L[ℝ] CriticalEmbedding.E h), ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r/2 →
      ∀ (frame : B.ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j B dual H₀ Q₀)
        (ξ : StrongDual ℝ X) (cut debit quoted : ℝ), 0 ≤ debit → debit*fee ≤ quoted →
        cut ≤ debit*|(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows cell l)) ξ).det| →
        cut ≤ quoted*|(materialCenterCoefficientMatrix j dual basis B frame rows ξ).det| := by
  classical
  choose rate one compare using fun cell : T.centers ↦
    T.registered_material_center_price windows cell (onto cell) boundedNominals dual registeredDual
      basis (registeredRows cell)
  have nonneg (cell : T.centers) : 0 ≤ rate cell := zero_le_one.trans (one cell)
  let fee := 1 + ∑ cell : T.centers, rate cell
  have lower : 1 ≤ fee := le_add_of_nonneg_right (Finset.sum_nonneg fun cell _ ↦ nonneg cell)
  refine ⟨fee,lower,?_⟩
  intro cell z hz B close frame rows ξ cut debit quoted hd paid received
  have included : rate cell ≤ fee :=
    (Finset.single_le_sum (f := rate) (fun a _ ↦ nonneg a) (Finset.mem_univ cell)).trans
      (le_add_of_nonneg_left zero_le_one)
  have bound := compare cell z hz B close frame ξ
  rw [materialGridCenterMatrix_eq_measured j dual basis B frame rows ξ] at bound
  refine received.trans ((mul_le_mul_of_nonneg_left bound hd).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left included hd).trans paid) (abs_nonneg _)

#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants

/-- Pivot control on twice the radius pays for the full live perturbation
of the original template, keeping the same windows and nominated shapes. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
theorem ReferenceOutputRoom.SamplingTemplate.registered_material_center_price_full
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (pivots : T.ShapePivotRadius (2*r)) (cell : T.centers)
    (onto : Function.Surjective (T.nominatedShape cell))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ z ∈ T.window cell, ∀ (B : S →L[ℝ] CriticalEmbedding.E h),
      ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r →
      ∀ frame : B.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
      |(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows l)) ξ).det| ≤
        fee*|(materialGridCenterMatrix j dual basis B frame ξ).det| := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
  let C := outputOrbitShape (i.shape packet)
  let jet := outputOrbitJet (i.jet angular)
  let image := (fun z : Z ↦ C z.val) '' T.window cell
  obtain ⟨_,_,_,_,_,p₀,b,raw,_⟩ := (windows cell).1
  let shell := Metric.closedBall p₀.2.1 b
  have contains : image ⊆ shell := by
    rintro _ ⟨z,hz,rfl⟩
    have inBall : (z.val,(C z.val,jet z.val)) ∈ Metric.closedBall p₀ b := by
      apply raw
      exact ⟨z,hz,by simp [T.positive.le],by simp [C,T.positive.le],by simp [jet,T.positive.le]⟩
    have d := Metric.mem_closedBall.mp inBall
    change max (dist z.val p₀.1)
      (max (dist (C z.val) p₀.2.1) (dist (jet z.val) p₀.2.2)) ≤ b at d
    exact Metric.mem_closedBall.mpr (max_le_iff.mp (max_le_iff.mp d).2).1
  have compact : IsCompact shell := isCompact_closedBall _ _
  have guards (a : S →L[ℝ] CriticalEmbedding.E h) (ha : a ∈ image)
      (B : S →L[ℝ] CriticalEmbedding.E h) (close : B ∈ Metric.closedBall a (2*r)) :
      (rankQBlockA (T.nominatedShape cell) B).IsInvertible := by
    obtain ⟨z,hz,rfl⟩ := ha
    exact pivots cell z hz B (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)
  obtain ⟨fee,one,bound⟩ := registered_graph_tube_det_price j dual registeredDual basis
    (T.nominatedShape cell) onto registeredRows image shell contains compact (2*r)
      (mul_pos (by norm_num : (0:ℝ) < 2) T.positive) guards
  have half : 2*r/2 = r := by ring
  rw [half] at bound
  exact ⟨fee,one,fun z hz B close ↦ bound (C z.val) ⟨z,hz,rfl⟩ B
    (by simpa only [Metric.mem_closedBall,dist_eq_norm,C] using close)⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_material_center_price_full

/-- A single determinant price for all the nominated centers, including
an empty family. It is fixed before the receiver, angle and installed
rows are read. The two row maps are common to the entire family. -/
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 in
theorem ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants_full
    {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)
    (windows : T.QuadraticWindows) (pivots : T.ShapePivotRadius (2*r))
    (onto : ∀ cell : T.centers, Function.Surjective (T.nominatedShape cell))
    (dual registeredDual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ F)
    (registeredRows : ∀ cell : T.centers, Module.Basis (Fin n) ℝ (T.nominatedShape cell).ker)
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (H₀ : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Q₀ : PencilStressCoordinates n →ₗ[ℝ] Z) :
    ∃ fee : ℝ, 1 ≤ fee ∧ ∀ cell : T.centers, ∀ z ∈ T.window cell,
      ∀ (B : S →L[ℝ] CriticalEmbedding.E h), ‖B-outputOrbitShape (i.shape packet) z‖ ≤ r →
      ∀ (frame : B.ker ≃ₗᵢ[ℝ] F) (rows : InstalledPencilRows j B dual H₀ Q₀)
        (ξ : StrongDual ℝ X) (cut debit quoted : ℝ), 0 ≤ debit → debit*fee ≤ quoted →
        cut ≤ debit*|(nativeRegisteredPencilMatrix j registeredDual
          (fun l ↦ rankQKernelGraph (T.nominatedShape cell) B (registeredRows cell l)) ξ).det| →
        cut ≤ quoted*|(materialCenterCoefficientMatrix j dual basis B frame rows ξ).det| := by
  classical
  choose rate one compare using fun cell : T.centers ↦
    T.registered_material_center_price_full windows pivots cell (onto cell) dual registeredDual
      basis (registeredRows cell)
  have nonneg (cell : T.centers) : 0 ≤ rate cell := zero_le_one.trans (one cell)
  let fee := 1 + ∑ cell : T.centers, rate cell
  have lower : 1 ≤ fee := le_add_of_nonneg_right (Finset.sum_nonneg fun cell _ ↦ nonneg cell)
  refine ⟨fee,lower,?_⟩
  intro cell z hz B close frame rows ξ cut debit quoted hd paid received
  have included : rate cell ≤ fee :=
    (Finset.single_le_sum (f := rate) (fun a _ ↦ nonneg a) (Finset.mem_univ cell)).trans
      (le_add_of_nonneg_left zero_le_one)
  have bound := compare cell z hz B close frame ξ
  rw [materialGridCenterMatrix_eq_measured j dual basis B frame rows ξ] at bound
  refine received.trans ((mul_le_mul_of_nonneg_left bound hd).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left included hd).trans paid) (abs_nonneg _)

#print axioms ReferenceOutputRoom.SamplingTemplate.uniform_measured_center_determinants_full

section OriginalMixedMomentCost

open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}

local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))

variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}

open CriticalEmbedding.NewBatch06 in
/-- One registered chart gives the standard coordinates, corank and projected
first derivatives for each actual sheet, at every draw in its own support. -/
theorem OriginalRadialRoomTrace.standard_sheet_jets
    {book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
    {anchors : book.Anchors δ₁ δpos δsmall}
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm}
    (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors R true) :
    R.packet.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∧
    ∀ (j : Fin R.packet.count) (c : X), c ∈ R.packet.window →
    ∀ t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j),
      let field := R.packet.original j
      let p := (c,field.offset c+R.packet.samplingRadius • t.val)
      let ξ := field.frequency p
      let β := field.angular.right p
      finrank ℝ (mixedStressPencil R.normal.stress (R.normal.row c) ξ).ker = 2 ∧
      p ∈ field.angular.guard ∧
      NativePhysicalSampleAt R.normal.stress (R.normal.metric c) R.packet.basis
        (R.normal.row c) (fderiv ℝ R.normal.row c) ξ β (field.angular.left p) (field.angular.hessian p) ∧
      ∀ (k : Fin 2) (w : (R.normal.row c).ker) (v : X),
        let sym := R.packet.projectedOrdinarySymbol c ξ (β k) w
        sym c = 0 ∧ fderiv ℝ sym c v =
          -metricRowCoefficient (R.normal.metric c) (R.normal.row c)
            (mixedStressCovector R.normal.stress ξ (β k)) (fderiv ℝ R.normal.row c v w.val) := by
  refine ⟨trace.basis_eq (anchors:=anchors),?_⟩
  intro j c hc t field p ξ β
  have inside := field.inside c hc t
  have physical := field.angular.physical p inside
  refine ⟨trace.sheet_kernel_dimension (anchors:=anchors) j c hc t,inside,physical,?_⟩
  intro k w v sym
  have jet := R.packet.projectedOrdinarySymbol_jet c hc ξ (β k) w v
  exact ⟨jet.1.trans (DFunLike.congr_fun (physical.1 k) w),jet.2⟩

#print axioms OriginalRadialRoomTrace.standard_sheet_jets

section ChargedAngularMaterial

open CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
open PhysicalSiteSampling Matrix MvPolynomial
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S q F e σ} {y : CriticalEmbedding.E n}
  (P : MaterialHaarRoom law body N y)

local notation "stdX" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- Use the purchased window as the common domain of the original graph
and the normal chart. The maps of the original graph are unchanged. -/
private def chargedKernelGraph : KernelAtlasChart N.row (N.row y).ker y where
  domain := P.window
  isOpen_domain := P.openWindow
  center_mem := P.atCenter
  inclusion := P.graph.inclusion
  smooth_inclusion := P.graph.smooth_inclusion.mono P.inGraph
  coordinates := P.graph.coordinates
  fiberEquiv := fun z hz => P.graph.fiberEquiv z (P.inGraph hz)
  inclusion_eq := fun z hz => P.graph.inclusion_eq z (P.inGraph hz)
  coordinates_eq := fun z hz => P.graph.coordinates_eq z (P.inGraph hz)

private def chargedKernelBasis : Basis (Fin n) ℝ (N.row y).ker :=
  (stdX).map P.coordinates.symm.toLinearEquiv

private theorem chargedKernelFrame_read (c : X) (hc : c ∈ P.window) (a : Fin n) :
    nativeGraphFrame N (chargedKernelGraph P) (chargedKernelBasis P) c hc a =
      ((stdX).map (P.menu c hc).coordinates.symm.toLinearEquiv) a := by
  unfold nativeGraphFrame chargedKernelBasis
  simp only [Module.Basis.map_apply] <;> rfl

include P in
private theorem chargedKernelBalance :
    finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n := by
  have rank := (N.row y).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ (N.row y).range + finrank ℝ (N.row y).ker = finrank ℝ S at rank
  rw [show (N.row y).range = ⊤ from LinearMap.range_eq_top.mpr (N.onto y (P.inDomain P.atCenter)),
    finrank_top] at rank
  have dim : finrank ℝ (N.row y).ker = n := by
    simpa only [finrank_euclideanSpace_fin] using P.coordinates.toLinearEquiv.finrank_eq
  rw [← dim]
  exact rank.symm

/-- Only the fixed, already sampled angular coordinate varies with the
spatial offset. Ordinary rank is used on this graph alone. -/
private def chargedAngularMaterial (j : Fin P.count) (t : body (P.sheet j) (P.arity j))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window,
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2) :
    OrdinaryRecursionMaterial N (chargedKernelGraph P) X := by
  let fresh := P.original j
  let Φ := fun z : X => (z,fresh.offset z + P.samplingRadius • t.val)
  have smooth : ContDiffOn ℝ ∞ Φ P.window :=
    contDiffOn_id.prodMk (fresh.offsetSmooth.add contDiffOn_const)
  have inside : MapsTo Φ P.window fresh.angular.guard := fun z hz => fresh.inside z hz t
  exact {
    domain := P.window
    opened := P.openWindow
    center := id
    frequency := fresh.frequency ∘ Φ
    rightMark := fresh.angular.right ∘ Φ
    leftMark := fresh.angular.left ∘ Φ
    hessian := fresh.angular.hessian ∘ Φ
    center_inside := fun _ hz => hz
    center_smooth := contDiffOn_id
    frequency_smooth := fresh.angular.face.comp smooth inside
    right_smooth := fun i => (fresh.angular.smoothRight i).comp smooth inside
    left_smooth := fun i => (fresh.angular.smoothLeft i).comp smooth inside
    hessian_smooth := fun i l =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp fresh.angular.smoothHessian i) l).comp smooth inside
    sample := by
      intro z hz
      rw [← standard]
      exact fresh.angular.physical (Φ z) (inside hz)
    ordinary := ordinary }

/-- A common image section, chosen before the order, supports the actual
buffered history at all separated points of its parameter window. -/
private def ChargedAngularHistory {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    (ratio : X → ℝ) (c : X) : Prop :=
  let rank := finrank ℂ (T.symbol basis c).mulVecLin.range
  ∃ (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (W : T.ImageWindow basis probe cols), c ∈ W.parameters ∧
    ∀ z, ∀ hz : z ∈ W.parameters, ∀ ε₀ : ℝ, 0 < ε₀ → Endpoint.SpectralSeparated (ratio z) ε₀ →
      (∀ a b : ℕ, |T.branchMinus basis z| * ε₀/((a:ℝ)+1)^2 ≤
        |((a:ℝ)+1)*T.branchPlus basis z+((b:ℝ)+1)*T.branchMinus basis z|) ∧
      ∀ s : ℕ, T.Divisors basis s z ∧
        let vs := T.history basis probe cols s z (W.inside hz)
        vs.length = s+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish (T.operator basis z (W.inside hz)) vs ∧
          (∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree ≤ 3*s) ∧
          ∀ b : ℝ, (T.bufferedRows basis probe cols s).map (fun f => f (z,b)) =
            normalizeHistory (b:ℂ) vs

private theorem chargedAngularHistory_core {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    (sub : graph.domain ⊆ N.domain)
    (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
    (ratio : X → ℝ) (read : ∀ z, ratio z = T.originalRate z) (c : X) (hc : c ∈ T.domain) :
    ChargedAngularHistory T basis ratio c := by
  obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis sub balance c hc
  refine ⟨probe,cols,W,hit,?_⟩
  intro z hz ε₀ positive selected
  have neg := (T.ordinary_branches basis sub).2.2 z (W.inside hz)
  have rate := (read z).trans (T.originalRate_eq basis sub z (W.inside hz))
  have floor := shiftedCurlFloor_of_diophantine positive neg rate selected
  refine ⟨floor.1,?_⟩
  intro s
  have sep : T.Divisors basis s z := by
    intro i _ l _
    apply abs_pos.mp
    exact lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr neg.ne) positive)
      (by positivity : (0:ℝ) < ((i:ℝ)+1)^2)) (floor.1 i l)
  obtain ⟨len,graded,vanish⟩ := T.history_equations basis probe cols sub balance s z (W.inside hz)
    sep (W.inverse_image z hz)
  exact ⟨sep,len,graded,vanish,receiver_transport_cap _ graded s len.le,
    T.bufferedRows_read basis probe cols s z (W.inside hz)⟩

private theorem chargedAngularMaterial_history (j : Fin P.count) (t : body (P.sheet j) (P.arity j))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window,
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2)
    (c : X) (hc : c ∈ P.window) :
    ChargedAngularHistory (chargedAngularMaterial P j t standard ordinary) (chargedKernelBasis P)
      (fun z => P.fieldRatio j z t) c := by
  let T := chargedAngularMaterial P j t standard ordinary
  have read (z : X) : P.fieldRatio j z t = T.originalRate z := by
    unfold OrdinaryRecursionMaterial.originalRate
    rw [← standard] <;> rfl
  exact chargedAngularHistory_core T (chargedKernelBasis P) P.inDomain (chargedKernelBalance P)
    (fun z => P.fieldRatio j z t) read c hc

/-- At fixed finite order the separated point has an open divisor
neighborhood on the same pivot. Its closed inner ball can be used for
every derivative order. -/
private theorem chargedHistory_collar_core {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
    (W : T.ImageWindow basis probe cols) (sub : graph.domain ⊆ N.domain)
    (s : ℕ) (c : X) (hc : c ∈ W.parameters) (sep : T.Divisors basis s c) :
    ∃ (O : Set X) (d : ℝ), 0 < d ∧ IsOpen O ∧ Metric.closedBall c d ⊆ O ∧
      O ⊆ W.parameters ∧ ∀ z ∈ O, T.Divisors basis s z := by
  let K := ({c} : Set X)
  have ki : K ⊆ W.parameters := singleton_subset_iff.mpr hc
  have nonzero z (hz : z ∈ K) : T.Divisors basis s z := by
    have eq := mem_singleton_iff.mp hz
    subst z
    exact sep
  obtain ⟨O,m,hm,op,inner,small,fees⟩ := T.exists_divisor_collar basis sub W.parameters K
    W.openParameters W.inside isCompact_singleton ki s nonzero
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (inner (mem_singleton _)))
  have inside : Metric.closedBall c (r/2) ⊆ O :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans near
  refine ⟨O,r/2,half_pos hr,op,inside,small,?_⟩
  intro z hz i hi j hj zero
  have paid := fees z hz i hi j hj
  rw [zero,abs_zero] at paid
  exact lt_asymm hm paid

/-- These prices are local to a single fixed angular draw and finite
transport order. The same rows can be differentiated through zero buffer. -/
private theorem chargedHistory_local_price {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
    (W : T.ImageWindow basis probe cols) (sub : graph.domain ⊆ N.domain)
    (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (s : ℕ) (c : X) (hc : c ∈ W.parameters) (sep : T.Divisors basis s c) :
    ∃ (O : Set X) (d : ℝ), 0 < d ∧ IsOpen O ∧ Metric.closedBall c d ⊆ O ∧
      O ⊆ W.parameters ∧ (∀ z ∈ O, T.Divisors basis s z) ∧
      (∀ f ∈ T.bufferedRows basis probe cols s, SmoothColumnOn (O ×ˢ (univ : Set ℝ)) f) ∧
      ∀ J L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧
        T.BufferCoefficientPrice basis probe cols s L (Metric.closedBall c d) C ∧
        ∀ z ∈ Metric.closedBall c d, ∀ hz : z ∈ T.domain,
          let vs := T.history basis probe cols s z hz
          vs.length = s+1 ∧ CoefficientsVanish (T.operator basis z hz) vs ∧
            ∀ b ∈ Icc (0:ℝ) 1, ∀ u : X, PrimaryColumnJets J 1 (whitenedHessian (T.hessian z))
              u b vs (A*(1+‖u‖)^(3*s+1)) := by
  obtain ⟨O,d,hd,op,inside,ow,avoid⟩ := chargedHistory_collar_core T basis W sub s c hc sep
  have smooth := T.bufferedRows_smooth basis probe cols sub hG imm O W.observers op W.openObservers
    (ow.trans W.inside) (fun _ hp => W.centers (ow hp)) (fun p hp => W.rays p (ow hp))
    (fun p hp => W.det p (ow hp)) s avoid
  refine ⟨O,d,hd,op,inside,ow,avoid,smooth,?_⟩
  intro J L
  exact T.exists_buffered_history_price basis probe cols sub balance hG imm O W.observers op
    W.openObservers (ow.trans W.inside) (fun _ hp => W.centers (ow hp)) (fun p hp => W.rays p (ow hp))
    (fun p hp => W.det p (ow hp)) (fun p hp => W.inverse_image p (ow hp))
    (Metric.closedBall c d) (isCompact_closedBall _ _) inside s J L avoid

/-- For a fixed margin, take the closed set of bounds on the two branches.
This gives a compact pricing set before any of the centers is drawn. -/
private theorem charged_closed_divisor_set {E : Type*} [TopologicalSpace E]
    (K : Set E) (ck : IsCompact K) (p m : E → ℝ)
    (cp : ContinuousOn p K) (cm : ContinuousOn m K) (ε : ℝ) :
    ∃ H : Set E, IsCompact H ∧ H ⊆ K ∧
      ∀ z ∈ K, z ∈ H ↔ ∀ i l : ℕ, |m z| * ε / ((i:ℝ)+1)^2 ≤
        |((i:ℝ)+1)*p z + ((l:ℝ)+1)*m z| := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let C (i l : ℕ) : Set K :=
    {z | |m z| * ε / ((i:ℝ)+1)^2 ≤ |((i:ℝ)+1)*p z + ((l:ℝ)+1)*m z|}
  have hp : Continuous (fun z : K ↦ p z) := continuousOn_iff_continuous_domRestrict.mp cp
  have hm : Continuous (fun z : K ↦ m z) := continuousOn_iff_continuous_domRestrict.mp cm
  have closed : IsClosed (⋂ i, ⋂ l, C i l) := by
    refine isClosed_iInter fun i ↦ isClosed_iInter fun l ↦ ?_
    exact isClosed_le ((hm.abs.mul continuous_const).div_const _)
      ((continuous_const.mul hp).add (continuous_const.mul hm)).abs
  refine ⟨Subtype.val '' (⋂ i, ⋂ l, C i l),closed.isCompact.image continuous_subtype_val,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  intro z hz
  constructor
  · rintro ⟨x,hx,rfl⟩ i l
    exact mem_iInter.mp (mem_iInter.mp hx i) l
  · intro floor
    exact ⟨⟨z,hz⟩,mem_iInter.mpr (fun i ↦ mem_iInter.mpr (fun l ↦ floor i l)),rfl⟩

/-- The price is uniform over all draws of the center on this compact
pivot patch with the stated spectral margin. No angle is reselected. -/
private theorem chargedHistory_compact_price {graph : KernelAtlasChart N.row (N.row y).ker y}
    (T : OrdinaryRecursionMaterial N graph X) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
    (W : T.ImageWindow basis probe cols) (sub : graph.domain ⊆ N.domain)
    (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (K : Set X) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ H : Set X, IsCompact H ∧ H ⊆ K ∧
      (∀ z ∈ K, Endpoint.SpectralSeparated (T.originalRate z) ε → z ∈ H) ∧
      ∀ s J L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℝ, 0 ≤ C ∧
        T.BufferCoefficientPrice basis probe cols s L H C ∧
        ∀ z ∈ H, ∀ hz : z ∈ T.domain,
          let vs := T.history basis probe cols s z hz
          vs.length = s+1 ∧ CoefficientsVanish (T.operator basis z hz) vs ∧
            ∀ b ∈ Icc (0:ℝ) 1, ∀ u : X, PrimaryColumnJets J 1 (whitenedHessian (T.hessian z))
              u b vs (A*(1+‖u‖)^(3*s+1)) := by
  obtain ⟨plus,minus,negative⟩ := T.ordinary_branches basis sub
  have inD := ki.trans W.inside
  obtain ⟨H,compact,small,read⟩ := charged_closed_divisor_set K ck _ _
    (plus.continuousOn.mono inD) (minus.continuousOn.mono inD) ε
  refine ⟨H,compact,small,?_,?_⟩
  · intro z hz selected
    exact (read z hz).mpr (shiftedCurlFloor_of_diophantine positive (negative z (inD hz))
      (T.originalRate_eq basis sub z (inD hz)) selected).1
  intro s J L
  have avoid (z : X) (hz : z ∈ H) : T.Divisors basis s z := by
    intro i _ l _
    have neg := negative z (inD (small hz))
    apply abs_pos.mp
    exact lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr neg.ne) positive)
      (by positivity : (0:ℝ) < ((i:ℝ)+1)^2)) ((read z (small hz)).mp hz i l)
  obtain ⟨A,hA,C,hC,coeff,history⟩ :=
    OrdinaryRecursionMaterial.ImageWindow.exists_history_observer_price T basis W sub balance hG imm
      s J L H compact (small.trans ki) avoid
  refine ⟨A,hA,C,hC,coeff,?_⟩
  intro z hz dom vs
  have paid := history z hz dom
  exact ⟨paid.1,paid.2.1,paid.2.2.1⟩

section ChargedPositiveEstimate

open CriticalEmbedding.NewBatch09 GaussianPrimary IsManifold Filter
open scoped InnerProductSpace Classical BigOperators ENNReal

/-- A bounded right section and the fixed stress decoder give the lower
bound for the true synthesis map. The estimate also covers zero codimension. -/
private theorem charged_synthesis_lower {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (D : A →L[ℝ] StrongDual ℝ S) (R : S →L[ℝ] V) (I : V →L[ℝ] S)
    (right : Function.RightInverse I R) {K : ℝ} (bound : ‖I‖ ≤ K)
    (b : V) (a : A) (read : D a = (InnerProductSpace.toDual ℝ V b).comp R) :
    (1 + ‖D‖*K)⁻¹ * ‖b‖ ≤ ‖a‖ := by
  have hK := (norm_nonneg I).trans bound
  have pos : 0 < 1+‖D‖*K := by positivity
  have eq : (D a).comp I = InnerProductSpace.toDual ℝ V b := by
    rw [read]
    apply ContinuousLinearMap.ext
    intro v
    change InnerProductSpace.toDual ℝ V b (R (I v)) = _
    rw [right v]
  rw [← div_eq_inv_mul,div_le_iff₀ pos]
  calc
    ‖b‖ = ‖(D a).comp I‖ := by
      rw [eq]
      exact ((InnerProductSpace.toDual ℝ V).norm_map b).symm
    _ ≤ ‖D a‖ * ‖I‖ := (D a).opNorm_comp_le I
    _ ≤ (‖D‖ * ‖a‖) * K := mul_le_mul (D.le_opNorm _) bound (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by nlinarith only [norm_nonneg a]

/-- The observation tube gets a quantitative shape source directly from
the normal chart. Its stress metric need not be constant on the tube. -/
private theorem charged_shape_source (N : NormalMeanChart S q F e σ)
    (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : X → M)) N.domain)
    (K : Set X) (ck : IsCompact K) (ki : K ⊆ N.domain) :
    ∃ (O : Set X) (α : ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ N.domain ∧
      PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) N.frame
        (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) O := by
  obtain ⟨buf⟩ := exists_nativeMaterialBuffer K N.domain ck N.openDomain ki
  let I := fun x => metricRowRightInverse (N.metric x) (N.row x)
  have sm : ContDiffOn ℝ ∞ I N.domain :=
    (contMDiffOn_metricRowRightInverse N.metric N.row N.metricSmooth.contMDiffOn
      N.rowSmooth.contMDiffOn N.positive N.onto).contDiffOn
  have cc : IsCompact (tsupport buf.cutoff) := buf.compact
  obtain ⟨B,price⟩ := cc.exists_bound_of_continuousOn (sm.continuousOn.mono buf.supported)
  let A := normalMeanStressReader N.stress
  let D := A.toLinearMap.leftInverse.toContinuousLinearMap
  have inj : Function.Injective A := by
    intro a b h
    apply mean_stress_read_ext N.stress
    intro u v
    exact congrArg (fun f : ChartForm X => f u v) h
  have left (a : StrongDual ℝ S) : D (A a) = a :=
    LinearMap.leftInverse_apply_of_inj (f:=A.toLinearMap) (LinearMap.ker_eq_bot.mpr inj) a
  have nonneg : 0 ≤ max 0 B := le_max_left _ _
  refine ⟨buf.body,(1+‖D‖*max 0 B)⁻¹,buf.openBody,buf.includes,buf.body_in,
    by positivity,fun _ hx => hG.contDiffAt (N.openDomain.mem_nhds (buf.body_in hx)),?_⟩
  intro x hx b
  have dom := buf.body_in hx
  have supp : x ∈ tsupport buf.cutoff := by
    apply subset_tsupport
    change buf.cutoff x ≠ 0
    rw [buf.plateau hx]
    exact one_ne_zero
  apply charged_synthesis_lower D (N.row x) (I x)
    (metricRowRightInverse_rightInverse (N.metric x) (N.positive x dom) (N.row x) (N.onto x dom))
    ((price x supp).trans (le_max_right 0 B)) b
  refine Eq.trans (congrArg D ?_) (left _)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact RealizedNormalMean.synthesis_pair N x dom b u v

/-- Read the scalar component of the zero-th derivative estimate. -/
private theorem charged_receiver_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (J : ℕ) (x z v : V) {fee : ℝ}
    (bound : ‖iteratedFDeriv ℝ 0 f x - frechetTaylor (iteratedFDeriv ℝ 0 f) J z v‖ ≤ fee) :
    ‖f x - frechetTaylor (iteratedFDeriv ℝ 0 f) J z v (0 : Fin 0 → V)‖ ≤ fee := by
  let A := iteratedFDeriv ℝ 0 f x - frechetTaylor (iteratedFDeriv ℝ 0 f) J z v
  change ‖A (0 : Fin 0 → V)‖ ≤ fee
  exact (A.le_opNorm _).trans (by simpa only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] using
    (show ‖A‖ ≤ fee from bound))

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
  (W : T.ImageWindow basis probe cols)

private theorem charged_divisor_price_window (sub : graph.domain ⊆ N.domain)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters) (ε : ℝ) (positive : 0 < ε) (s : ℕ) :
    ∃ H U : Set Z, IsCompact H ∧ IsOpen U ∧ H ⊆ U ∧ U ⊆ W.parameters ∧
      (∀ z ∈ K, Endpoint.SpectralSeparated (T.originalRate z) ε → z ∈ H) ∧
      ∀ z ∈ U, T.Divisors basis s z := by
  obtain ⟨plus,minus,negative⟩ := T.ordinary_branches basis sub
  have inD := ki.trans W.inside
  obtain ⟨H,compact,small,read⟩ := charged_closed_divisor_set K ck _ _
    (plus.continuousOn.mono inD) (minus.continuousOn.mono inD) ε
  have avoid (z : Z) (hz : z ∈ H) : T.Divisors basis s z := by
    intro i _ l _
    have neg := negative z (inD (small hz))
    apply abs_pos.mp
    exact lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr neg.ne) positive)
      (by positivity : (0:ℝ) < ((i:ℝ)+1)^2)) ((read z (small hz)).mp hz i l)
  obtain ⟨U,r,hr,op,hu,uw,fees⟩ := T.exists_divisor_collar basis sub W.parameters H
    W.openParameters W.inside compact (small.trans ki) s avoid
  refine ⟨H,U,compact,op,hu,uw,?_,?_⟩
  · intro z hz selected
    exact (read z hz).mpr (shiftedCurlFloor_of_diophantine positive (negative z (inD hz))
      (T.originalRate_eq basis sub z (inD hz)) selected).1
  · intro z hz i hi l hl zero
    have paid := fees z hz i hi l hl
    rw [zero,abs_zero] at paid
    exact lt_asymm hr paid

/-- The physical two-column energy, before the outer mask. The buffer
does not enter the field. Only the Taylor coordinates depend on it. -/
def _root_.CriticalEmbedding.Endpoint.chargedPositiveGram
    (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : ℝ) (x u v : X) : ℝ :=
  let sample := T.sample p hp
  let f := pulledPrimary (T.hessian p) sample.2.2.1 sample.2.2.2.2.1 (T.frequency p) (T.center p) d
    (T.history basis probe cols s p hp)
  let V := fun im => reconstructedPosition N.stress σ (F ∘ (e.symm : X → M)) (covectorChannel im f)
    N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q))
  (1/2:ℝ) * (inner ℝ (fderiv ℝ (V false) x u) (fderiv ℝ (V false) x v) +
    inner ℝ (fderiv ℝ (V true) x u) (fderiv ℝ (V true) x v))

/-- On the inner plateau this is the energy of the actual placed pair.
No constancy at the edge of the cutoff is required or asserted. -/
theorem _root_.CriticalEmbedding.Endpoint.chargedPositiveGram_placed
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {i : ι}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : {r : ℝ // 0 < r}) (x u v : X)
    {χ η : X → ℝ} {ρ : ℝ} (inside : ‖ρ • primaryOffset (T.center p) d x‖ < 1)
    (one : ∀ w : X, ‖w‖ < 1 → χ w = 1)
    (B : PositiveForwardMaterial site i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d) :
    chargedPositiveGram T basis probe cols s p hp d x u v =
      (1/2:ℝ) * (inner ℝ (fderiv ℝ B.placed.nativeReal x u) (fderiv ℝ B.placed.nativeReal x v) +
        inner ℝ (fderiv ℝ B.placed.nativeImag x u) (fderiv ℝ B.placed.nativeImag x v)) :=
  (B.inner_hermitian x u v inside one).symm

/-- Independent ratio and buffer coordinates. The chosen section is fixed
throughout the Taylor expansion, including its base at ratio zero. -/
def _root_.CriticalEmbedding.Endpoint.chargedReceiver
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
    (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
    {rank : ℕ} (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (a l : Fin n) : ((ℝ × (Z × ℝ)) × X) × X → ℝ :=
  ratioReceiverEnergy tensorBasis N.stress σ (F ∘ (e.symm : X → M)) N.frame
    (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q))
    (fun p : Z × ℝ => T.hessian p.1) (fun p => T.frequency p.1)
    (T.bufferedRows basis probe cols s) Prod.snd (fun _ => 1) (3*s) a l

variable {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

include sub balance hG imm in
/-- Uniform Taylor price for the ordinary history at positive width. The
price is chosen before the separated mark and before either scale. The
mixed derivative bounds concern the smooth extension in all coordinates. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_positive_history_taylor
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (ε : ℝ) (positive : 0 < ε) (s m J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let e₁ := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ hp : p ∈ T.domain,
      Endpoint.SpectralSeparated (T.originalRate p) ε →
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ h ∈ Ioc (0:ℝ) 1, ∀ w : X,
      let z := T.center p
      let d := h*b
      let x := z + d • w
      (∀ t ∈ Icc (0:ℝ) 1, z + t • (d • w) ∈ L₀) →
      E₁ (((h,(p,b)),x),w) = chargedPositiveGram T basis probe cols s p hp d x (e₁ a) (e₁ l) ∧
      ∀ k ≤ m, ‖iteratedFDeriv ℝ k E₁ (((h,(p,b)),x),w) -
        frechetTaylor (iteratedFDeriv ℝ k E₁) J ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w)
          (h • (((1,0),b • w),0))‖ ≤ C * h^(J+1) * Real.exp (-c * ‖w‖^2) := by
  intro E₁ e₁
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl li
  obtain ⟨H,U,ch,ou,hu,uw,selected,avoid⟩ := charged_divisor_price_window T basis W sub K ck ki ε positive s
  let Ω := U ×ˢ (univ : Set ℝ)
  let B := H ×ˢ Icc (0:ℝ) 1
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)
  let A := fun p : Z × ℝ => T.hessian p.1
  let ξ := fun p : Z × ℝ => T.frequency p.1
  let fs := T.bufferedRows basis probe cols s
  have bo : B ⊆ Ω := fun _ hp => ⟨hu hp.1,mem_univ _⟩
  have ud : U ⊆ T.domain := uw.trans W.inside
  have od : MapsTo Prod.fst Ω T.domain := fun _ hp => ud hp.1
  have sh (i j) : ContDiffOn ℝ ∞ (fun p => A p i j) Ω :=
    (T.hessian_smooth i j).comp contDiffOn_fst od
  have reg : ContDiffOn ℝ ∞ ξ Ω := T.frequency_smooth.comp contDiffOn_fst od
  have sym (p : Z × ℝ) (hp : p ∈ Ω) : (A p).transpose = A p := (T.sample _ (od hp)).2.2.1
  have pos (p : Z × ℝ) (hp : p ∈ Ω) : (phaseImaginaryWeight (A p)).PosDef :=
    (T.sample _ (od hp)).2.2.2.2.1
  have sf := T.bufferedRows_smooth basis probe cols sub hG imm U W.observers ou W.openObservers
    ud (fun _ hp => W.centers (uw hp)) (fun p hp => W.rays p (uw hp))
    (fun p hp => W.det p (uw hp)) s avoid
  have inj := fun x (hx : x ∈ O) => imm x (ond hx)
  have norm := fun x (hx : x ∈ O) => N.normal x (ond hx)
  obtain ⟨c,hc,C,hC,price⟩ := exists_marked_receiver_taylor tensorBasis N.stress σ α G N.frame str
    A ξ fs Prod.snd (fun _ => 1) m J (3*s) Ω O (ou.prod isOpen_univ) op B L₀
    (ch.prod isCompact_Icc) cl bo lo phys inj (N.frameSmooth.mono ond) contDiffOn_const
    norm sh reg sym pos contDiffOn_snd contDiffOn_const sf a l
  refine ⟨c,hc,C,hC,?_⟩
  intro p hk hp sep b hb h hh w z d x track
  have key := selected p hk sep
  have pk : (p,b) ∈ B := ⟨key,hb.1.le,hb.2⟩
  refine ⟨?_,price (p,b) pk z w h ⟨hh.1.le,hh.2⟩ ⟨hb.1.le,hb.2⟩ track⟩
  have hx : x ∈ O := lo (by simpa only [x,one_smul] using track 1 ⟨zero_le_one,le_rfl⟩)
  obtain ⟨len,graded,_⟩ := T.history_equations basis probe cols sub balance s p hp
    (avoid p (hu key)) (W.inverse_image p (uw (hu key)))
  have actual := same_material_receiver_hermitian tensorBasis N.stress σ α G N.frame str A ξ fs
    Prod.snd (fun _ => 1) (3*s) Ω O (ou.prod isOpen_univ) op phys inj (N.frameSmooth.mono ond)
    contDiffOn_const norm sh reg sym pos contDiffOn_snd sf (p,b) (bo pk) z x hx h hh.1 hb.1
    _ (T.bufferedRows_read basis probe cols s p hp b) (receiver_transport_cap _ graded s len.le) a l
  have hd : 0 < d := mul_pos hh.1 hb.1
  have offset : primaryOffset z d x = w := by simp [primaryOffset,x,smul_smul,hd.ne']
  change E₁ (((h,(p,b)),x),primaryOffset z d x) =
    1 * chargedPositiveGram T basis probe cols s p hp d x (e₁ a) (e₁ l) at actual
  rw [offset,one_mul] at actual
  exact actual

#print axioms CriticalEmbedding.Endpoint.charged_positive_history_taylor

section ChargedMovingJets

open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Endpoint.GaussianPrimary Metric Filter

private theorem charged_affine_jet {A V B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : V → B} (p : V) (L : A →L[ℝ] V)
    (x : A) (k : ℕ) (reg : ContDiffAt ℝ ∞ f (p+L x)) :
    iteratedFDeriv ℝ k (fun t => f (p+L t)) x =
      (iteratedFDeriv ℝ k f (p+L x)).compContinuousLinearMap (fun _ => L) := by
  let g := fun y => f (p+y)
  have sg : ContDiffAt ℝ ∞ g (L x) := reg.comp _ (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U,nearU,regU⟩ := sg.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,sub,op,hit⟩ := mem_nhds_iff.mp nearU
  have eq := L.iteratedFDerivWithin_comp_right (regU.mono sub) op.uniqueDiffOn
    (op.preimage L.continuous).uniqueDiffOn hit (i:=k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (op.preimage L.continuous) hit,
    iteratedFDerivWithin_of_isOpen k op hit] at eq
  refine eq.trans ?_
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left]

private theorem charged_affine_jet_le {A V B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : V → B} (p : V) (L : A →L[ℝ] V)
    (x : A) (k : ℕ) (reg : ContDiffAt ℝ ∞ f (p+L x)) :
    ‖iteratedFDeriv ℝ k (fun t => f (p+L t)) x‖ ≤ ‖iteratedFDeriv ℝ k f (p+L x)‖ * ‖L‖^k := by
  rw [charged_affine_jet p L x k reg]
  apply ((iteratedFDeriv ℝ k f (p+L x)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,le_refl]

private theorem charged_zero_taylor_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (base v : V) (h : ℝ) (J : ℕ) (reg : ContDiffAt ℝ ∞ f base) :
    frechetTaylor (fun t : ℝ => f (base+t • v)) J 0 h =
      frechetTaylor (iteratedFDeriv ℝ 0 f) J base (h • v) (0 : Fin 0 → V) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ℝ 0
  have map : E (frechetTaylor (iteratedFDeriv ℝ 0 f) J base (h • v)) =
      frechetTaylor f J base (h • v) := by
    have reg₀ := reg.iteratedFDeriv_right (i:=0) (m:=∞) (by simp)
    change _ = frechetTaylor (E ∘ iteratedFDeriv ℝ 0 f) J base (h • v)
    unfold frechetTaylor
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,E.iteratedFDeriv_comp_left reg₀ (by simp)]
    rfl
  refine Eq.trans ?_ map.symm
  unfold frechetTaylor
  apply Finset.sum_congr rfl
  intro k _
  have sf : ContDiffAt ℝ ∞ f (base+L 0) := by simpa using reg
  change ((k.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ k (fun t => f (base+L t)) 0 (fun _ => h) = _
  rw [charged_affine_jet base L 0 k sf,map_zero,add_zero] <;> rfl

section WidthExchange

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem charged_width_exchange (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (j k : ℕ) (z : V) (h : ℝ) (hit : (0,z) ∈ O) :
    iteratedFDeriv ℝ j (fun a : ℝ => iteratedFDeriv ℝ k (fun x : V => g (a,x)) z) 0 (fun _ => h) =
      iteratedFDeriv ℝ k (fun x : V => iteratedFDeriv ℝ j (fun a : ℝ => g (a,x)) 0 (fun _ => h)) z := by
  let p₀ : ℝ × V := (0,z)
  let I := ContinuousLinearMap.inl ℝ ℝ V
  let J := ContinuousLinearMap.inr ℝ ℝ V
  let Q := fun (a : ℝ) (x : V) => g (a,x)
  let H := fun x : V => iteratedFDeriv ℝ j (fun a => Q a x) 0 (fun _ => h)
  have hMx := material_mixed_slices op g sg (p:=p₀) hit I J j k (fun _ => h)
  have inWX (a : ℝ) (b : V) : p₀ + I a + J b = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have inXW (b : V) (a : ℝ) : p₀ + J b + I a = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have lf : (fun a : ℝ => iteratedFDeriv ℝ k (fun b : V => g (p₀+I a+J b)) 0) =
      (fun a => iteratedFDeriv ℝ k (Q a) z) := by
    funext a
    simp only [inWX]
    exact (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=Q a) k z 0).trans
      (congrArg (iteratedFDeriv ℝ k (Q a)) (add_zero z))
  have rf : (fun b : V => iteratedFDeriv ℝ j (fun a : ℝ => g (p₀+J b+I a)) 0 (fun _ => h)) =
      (fun b : V => H (z+b)) := by
    funext b
    simp only [inXW,H,Q]
  rw [lf,rf,iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=H) k z 0,add_zero] at hMx
  exact hMx

private theorem charged_width_coefficient_regular (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (j : ℕ) (z : V) (h : ℝ) (hit : (0,z) ∈ O) :
    ContDiffAt ℝ ∞ (fun x : V => iteratedFDeriv ℝ j (fun a : ℝ => g (a,x)) 0 (fun _ => h)) z := by
  let I := ContinuousLinearMap.inl ℝ ℝ V
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × V) ℝ (fun _ => I h)
  have smooth := (sg.contDiffAt (op.mem_nhds hit)).iteratedFDeriv_right (i:=j) (m:=∞) (by simp)
  have reg : ContDiffAt ℝ ∞ (fun x => ev (iteratedFDeriv ℝ j g (0,x))) z :=
    ev.contDiff.contDiffAt.comp z (smooth.comp z (contDiffAt_const.prodMk contDiffAt_id))
  apply reg.congr_of_eventuallyEq
  have nearHit : ∀ᶠ x in 𝓝 z, ((0:ℝ),x) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (op.mem_nhds hit)
  filter_upwards [nearHit] with x hx
  have map (s : ℝ) : ((0:ℝ),x)+I s = (s,x) := by simp [I]
  have eq := charged_affine_jet (f:=g) (0,x) I 0 j
    (sg.contDiffAt (op.mem_nhds (by rw [map]; exact hx)))
  simp only [map] at eq
  exact DFunLike.congr_fun eq (fun _ => h)

private theorem charged_width_polynomial (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (J k : ℕ) (z : V) (h : ℝ) (hit : (0,z) ∈ O) :
    let P := fun x : V => frechetTaylor (fun t : ℝ => g (t,x)) J 0 h
    ContDiffAt ℝ ∞ P z ∧ iteratedFDeriv ℝ k P z =
      frechetTaylor (fun t : ℝ => iteratedFDeriv ℝ k (fun x => g (t,x)) z) J 0 h := by
  intro P
  let term := fun (j : ℕ) (x : V) =>
    ((j.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ j (fun s : ℝ => g (s,x)) 0 (fun _ => h)
  have eq : P = ∑ j ∈ Finset.range (J+1),term j := by
    funext x
    simp only [P,frechetTaylor,term,Finset.sum_apply]
  let U := (fun x : V => ((0:ℝ),x)) ⁻¹' O
  have ou : IsOpen U := op.preimage (continuous_const.prodMk continuous_id)
  have reg (j : ℕ) : ContDiffOn ℝ ∞ (term j) U :=
    fun x hx => ((charged_width_coefficient_regular g op sg j x h hx).const_smul _).contDiffWithinAt
  constructor
  · have all : ContDiffOn ℝ ∞ (fun x => ∑ j ∈ Finset.range (J+1),term j x) U :=
      ContDiffOn.sum (s:=Finset.range (J+1)) fun j _ => reg j
    exact all.contDiffAt (ou.mem_nhds (show z ∈ U from hit))
  · rw [eq,iteratedFDeriv_sum_apply (fun j _ => ((reg j).contDiffAt
      (ou.mem_nhds (show z ∈ U from hit))).of_le (by simp))]
    unfold frechetTaylor
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    rw [iteratedFDeriv_const_smul_apply'
      ((charged_width_coefficient_regular g op sg j z h hit).of_le (by simp)),
      ← charged_width_exchange g op sg j k z h hit]

private theorem charged_width_slice (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (k j : ℕ) (z : V) (s : ℝ) (hit : (s,z) ∈ O) :
    let row := fun t : ℝ => iteratedFDeriv ℝ k (fun x => g (t,x)) z
    ContDiffAt ℝ ∞ row s ∧
      ‖iteratedFDeriv ℝ j row s‖ ≤ ‖iteratedFDeriv ℝ (k+j) g (s,z)‖ := by
  intro row
  let I := ContinuousLinearMap.inl ℝ ℝ V
  let L := ContinuousLinearMap.inr ℝ ℝ V
  let P : ((ℝ × V) [×k]→L[ℝ] ℝ) →L[ℝ] (V [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
  let A := fun t : ℝ => iteratedFDeriv ℝ k g (t,z)
  have germ : row =ᶠ[𝓝 s] P ∘ A := by
    have localHit : ∀ᶠ t in 𝓝 s, (t,z) ∈ O :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (op.mem_nhds hit)
    filter_upwards [localHit] with t ht
    have trans (x : V) : (t,(0:V))+L x = (t,x) := by simp [L]
    have eq := charged_affine_jet (f:=g) (t,0) L z k
      (sg.contDiffAt (op.mem_nhds (by rw [trans]; exact ht)))
    simp only [trans] at eq
    exact eq
  have point := (sg.contDiffAt (op.mem_nhds hit)).iteratedFDeriv_right (m:=∞) (i:=k) (by simp)
  have reg : ContDiffAt ℝ ∞ A s := point.comp s (contDiffAt_id.prodMk contDiffAt_const)
  have nP : ‖P‖ ≤ 1 := by
    have nL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simp [L,Prod.norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro jet
    apply (jet.norm_compContinuousLinearMap_le (fun _ : Fin k => L)).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)
  have nI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    simp [I,Prod.norm_def]
  refine ⟨(P.contDiff.contDiffAt.comp s reg).congr_of_eventuallyEq germ,?_⟩
  rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds,P.iteratedFDeriv_comp_left reg (by simp)]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) nP).trans
  have trans (t : ℝ) : ((0:ℝ),z)+I t = (t,z) := by simp [I]
  have bound := charged_affine_jet_le (f:=iteratedFDeriv ℝ k g) (0,z) I s j
    (by rw [trans]; exact point)
  simp only [trans,material_jet_tower_norm] at bound
  simpa only [Nat.add_comm j k] using
    bound.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nI))

private theorem charged_width_jet (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (J k : ℕ) (z : V)
    (h C : ℝ) (hh : 0 ≤ h) (track : ∀ t ∈ Icc (0:ℝ) 1, (t*h,z) ∈ O)
    (top : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k+(J+1)) g (t*h,z)‖ ≤ C) :
    let err := fun x : V => g (h,x) - frechetTaylor (fun t : ℝ => g (t,x)) J 0 h
    ContDiffAt ℝ ∞ err z ∧
      ‖iteratedFDeriv ℝ k err z‖ ≤ C*h^(J+1)/(J.factorial:ℝ) := by
  intro err
  have origin : (0,z) ∈ O := by simpa using track 0 (by simp)
  have finish : (h,z) ∈ O := by simpa using track 1 (by simp)
  have sh : ContDiffAt ℝ ∞ (fun x => g (h,x)) z :=
    (sg.contDiffAt (op.mem_nhds finish)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨reg,eq⟩ := charged_width_polynomial g op sg J k z h origin
  refine ⟨sh.sub reg,?_⟩
  let row := fun t : ℝ => iteratedFDeriv ℝ k (fun x => g (t,x)) z
  have slice (t) (ht : t ∈ Icc (0:ℝ) 1) :=
    charged_width_slice g op sg k (J+1) z (t*h) (track t ht)
  have est := norm_sub_frechetTaylor_le_of_contDiffAt (n:=J) (u:=row) 0 h C
    (fun t ht => by rw [zero_add,smul_eq_mul]; exact (slice t ht).1.of_le (by simp))
    (fun t ht => by rw [zero_add,smul_eq_mul]; exact (slice t ht).2.trans (top t ht))
  unfold err
  rw [iteratedFDeriv_sub_apply (sh.of_le (by simp)) (reg.of_le (by simp)),eq]
  rw [zero_add,Real.norm_of_nonneg hh] at est
  exact est

end WidthExchange

private theorem charged_inner_chain {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (g : A → V) (x : A) (k : ℕ) (C M₀ : ℝ)
    (sf : ContDiffAt ℝ ∞ f (g x)) (sg : ContDiff ℝ ∞ g)
    (outer : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f (g x)‖ ≤ C)
    (inner : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j g x‖ ≤ M₀^j) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ (k.factorial:ℝ)*C*M₀^k := by
  obtain ⟨W,nh,reg⟩ := sf.contDiffOn (m:=(k:ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,inW,op,hit⟩ := mem_nhds_iff.mp nh
  let U := g ⁻¹' O
  have ou : IsOpen U := op.preimage sg.continuous
  have here : x ∈ U := hit
  have gu : ContDiffOn ℝ (k:ℕ∞ω) g U := sg.contDiffOn.of_le (by simp)
  have chain := norm_iteratedFDerivWithin_comp_le (reg.mono inW) gu (n:=k) le_rfl
    op.uniqueDiffOn ou.uniqueDiffOn (fun _ hy => hy) here (C:=C) («D»:=M₀)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i op hit]; exact outer i hi)
    (fun i hi hik => by rw [iteratedFDerivWithin_of_isOpen i ou here]; exact inner i hi hik)
  rw [iteratedFDerivWithin_of_isOpen k ou here] at chain
  exact chain

private def charged_unit_map {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ℝ × V) :
    (ℝ × V) × V := ((x.1,x.1 • x.2),x.2)

private theorem charged_unit_price (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (N₀ : ℕ) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ (x : ℝ × V), ‖x‖ ≤ 1 → ∀ j, 1 ≤ j → j ≤ N₀ →
      ‖iteratedFDeriv ℝ j (charged_unit_map (V:=V)) x‖ ≤ M₀^j := by
  classical
  let g := charged_unit_map (V:=V)
  have sg : ContDiff ℝ ∞ g := by unfold g charged_unit_map; fun_prop
  choose C bound using fun j : Fin (N₀+1) =>
    (isCompact_closedBall (0:ℝ × V) 1).exists_bound_of_continuousOn
      (f:=iteratedFDeriv ℝ j.val g)
      ((sg.iteratedFDeriv_right (m:=∞) (i:=j.val) (by simp)).continuous.continuousOn)
  let M₀ := 1+∑ j, |C j|
  have hd : 1 ≤ M₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨M₀,hd,?_⟩
  intro x hx j pos high
  let i : Fin (N₀+1) := ⟨j,by omega⟩
  have inBall : x ∈ closedBall (0 : ℝ × V) 1 := by rwa [Metric.mem_closedBall,dist_zero_right]
  have one := Finset.single_le_sum (f:=fun v => |C v|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  have cost : C i ≤ M₀ := (le_abs_self _).trans (one.trans (le_add_of_nonneg_left zero_le_one))
  apply ((bound i x inBall).trans cost).trans
  simpa only [pow_one] using pow_le_pow_right₀ hd pos

private def charged_track {P : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : P) (z : V) (b : ℝ) (u : ℝ × V) : ((ℝ × P) × V) × V :=
  (((u.1,p),z+(u.1*b) • u.2),u.2)

private theorem charged_track_price {P : Type*} {V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ((ℝ × P) × V) × V → ℝ) (p : P) (z w : V) (b t : ℝ)
    (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (m k : ℕ) (hk : k ≤ m)
    (C M₀ : ℝ) (hC : 0 ≤ C)
    (unit : ∀ x : ℝ × V, ‖x‖ ≤ 1 → ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j charged_unit_map x‖ ≤ M₀^j)
    (reg : ContDiffAt ℝ ∞ f (charged_track p z b (t,w)))
    (paid : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f (charged_track p z b (t,w))‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (f ∘ charged_track p z b) (t,w)‖ ≤
      (k.factorial:ℝ) * (C * (1+‖w‖)^m) * M₀^k := by
  let R := 1+‖w‖
  have hr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have rp := zero_lt_one.trans_le hr
  let T := ContinuousLinearMap.fst ℝ ℝ V
  let Y := ContinuousLinearMap.snd ℝ ℝ V
  let A := T.prod (R⁻¹ • Y)
  let H := ContinuousLinearMap.fst ℝ (ℝ × V) V
  let K := ContinuousLinearMap.snd ℝ (ℝ × V) V
  let L := (((T.comp H).prod (0 : (ℝ × V) × V →L[ℝ] P)).prod ((R*b) • (Y.comp H))).prod (R • K)
  let a : ((ℝ × P) × V) × V := (((0,p),z),0)
  let g := charged_unit_map (V:=V) ∘ A
  let F₀ := fun u => f (a+L u)
  have nA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖(u.1,R⁻¹ • u.2)‖ ≤ 1*‖u‖
    rw [one_mul,Prod.norm_mk,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
    have ip : R⁻¹ ≤ 1 := by rw [inv_eq_one_div]; exact (div_le_one rp).mpr hr
    exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (norm_nonneg _) ip).trans (le_max_right _ _))
  have nL : ‖L‖ ≤ R := by
    apply ContinuousLinearMap.opNorm_le_bound _ rp.le
    rintro ⟨⟨s,y⟩,v⟩
    change ‖(((s,(0:P)),(R*b) • y),R • v)‖ ≤ R*‖((s,y),v)‖
    simp only [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg s),norm_smul,
      Real.norm_of_nonneg rp.le,Real.norm_of_nonneg (mul_nonneg rp.le hb.1)]
    apply max_le
    · apply max_le
      · exact ((le_max_left _ _).trans (le_max_left _ _)).trans
          (le_mul_of_one_le_left (by positivity) hr)
      · exact mul_le_mul (mul_le_of_le_one_right rp.le hb.2)
          ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _) rp.le
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) rp.le
  have move (u : ℝ × V) : a+L (g u) = charged_track p z b u := by
    change (((0+u.1,p+0),z+(R*b) • (u.1 • (R⁻¹ • u.2))),0+R • (R⁻¹ • u.2)) = _
    have scale : R*b*u.1*R⁻¹=u.1*b := by field_simp <;> ring
    rw [smul_smul,smul_smul,scale,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
    simp only [charged_track,zero_add,add_zero]
  have inBall : ‖A (t,w)‖ ≤ 1 := by
    change ‖(t,R⁻¹ • w)‖ ≤ 1
    rw [Prod.norm_mk,Real.norm_of_nonneg ht.1,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
    refine max_le ht.2 ?_
    exact (mul_le_mul_of_nonneg_left (show ‖w‖ ≤ R from le_add_of_nonneg_left zero_le_one)
      (inv_nonneg.mpr rp.le)).trans_eq (inv_mul_cancel₀ rp.ne')
  have mapReg : ContDiff ℝ ∞ (charged_unit_map (V:=V)) := by unfold charged_unit_map; fun_prop
  have sg := mapReg.comp A.contDiff
  have sa : ContDiffAt ℝ ∞ f (a+L (g (t,w))) := by rw [move]; exact reg
  have sf : ContDiffAt ℝ ∞ F₀ (g (t,w)) := sa.comp _ (contDiffAt_const.add L.contDiff.contDiffAt)
  have out (j) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j F₀ (g (t,w))‖ ≤ C * R^m := by
    have estimate := charged_affine_jet_le a L (g (t,w)) j sa
    rw [move] at estimate
    exact estimate.trans (mul_le_mul (paid j (hj.trans hk))
      ((pow_le_pow_left₀ (norm_nonneg _) nL j).trans (pow_le_pow_right₀ hr (hj.trans hk)))
      (pow_nonneg (norm_nonneg _) j) hC)
  have inn (j) (hj : 1 ≤ j) (high : j ≤ k) : ‖iteratedFDeriv ℝ j g (t,w)‖ ≤ M₀^j := by
    unfold g
    rw [A.iteratedFDeriv_comp_right mapReg (t,w) (by simp)]
    apply ((iteratedFDeriv ℝ j charged_unit_map (A (t,w))).norm_compContinuousLinearMap_le _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nA)).trans
      (unit _ inBall j hj (high.trans hk))
  have same : f ∘ charged_track p z b = F₀ ∘ g := funext fun u => congrArg f (move u).symm
  rw [same]
  exact charged_inner_chain F₀ g (t,w) k (C*R^m) M₀ sf sg out inn

private theorem charged_track_taylor {P : Type*} {V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : ((ℝ × P) × V) × V → ℝ) (U K : Set ((ℝ × P) × V)) (op : IsOpen U) (inside : K ⊆ U)
    (smooth : ∀ u ∈ U, ∀ w, ContDiffAt ℝ ∞ f (u,w)) (N₀ J : ℕ)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (price : ∀ u ∈ K, ∀ w, ∀ j ≤ N₀+(J+1), ‖iteratedFDeriv ℝ j f (u,w)‖ ≤ C*Real.exp (-c*‖w‖^2)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (p : P) (z w : V) (b h : ℝ), b ∈ Icc (0:ℝ) 1 → h ∈ Icc (0:ℝ) 1 →
      (∀ t ∈ Icc (0:ℝ) 1, ((t*h,p),z+t • ((h*b) • w)) ∈ K) →
      let err := fun y : V => f (((h,p),z+(h*b) • y),y) -
        frechetTaylor (iteratedFDeriv ℝ 0 f) J ((((0,p),z) : (ℝ × P) × V),y)
          (h • (((1,0),b • y),0)) 0
      ContDiffAt ℝ ∞ err w ∧ ∀ k ≤ N₀,
        ‖iteratedFDeriv ℝ k err w‖ ≤ C₁ * h^(J+1) * Real.exp (-(c/2)*‖w‖^2) := by
  let m := N₀+(J+1)
  obtain ⟨M₀,one,unit⟩ := charged_unit_price V m
  have hm := zero_lt_one.trans_le one
  let B := (m.factorial:ℝ)*C*M₀^m
  let A := (m.factorial:ℝ)*Real.exp (1+1/(2*c))
  have bn : 0 ≤ B := by unfold B; positivity
  have an : 0 ≤ A := by unfold A; positivity
  refine ⟨B*A/(J.factorial:ℝ),by positivity,?_⟩
  intro p z w b h hb hh track err
  let g := f ∘ charged_track p z b
  let O := (Prod.fst ∘ charged_track p z b) ⁻¹' U
  have sr : ContDiff ℝ ∞ (charged_track p z b) := by unfold charged_track; fun_prop
  have oo : IsOpen O := op.preimage (continuous_fst.comp sr.continuous)
  have sf : ContDiffOn ℝ ∞ f (U ×ˢ univ) := fun u hu => (smooth u.1 hu.1 u.2).contDiffWithinAt
  have sg : ContDiffOn ℝ ∞ g O := sf.comp sr.contDiffOn (fun _ hx => ⟨hx,mem_univ _⟩)
  have hit (t) (ht : t ∈ Icc (0:ℝ) 1) : (charged_track p z b (t*h,w)).1 ∈ K := by
    change ((t*h,p),z+(t*h*b) • w) ∈ K
    simpa only [smul_smul,mul_assoc] using track t ht
  have origin : (((0:ℝ),p),z) ∈ U := inside (by simpa using track 0 (by simp))
  have same : err = (fun y : V => g (h,y) - frechetTaylor (fun t : ℝ => g (t,y)) J 0 h) := by
    funext y
    let base : ((ℝ × P) × V) × V := (((0,p),z),y)
    let v : ((ℝ × P) × V) × V := (((1,0),b • y),0)
    have path : (fun t : ℝ => g (t,y)) = (fun t : ℝ => f (base+t • v)) := by
      funext t
      apply congrArg f
      change (((t,p),z+(t*b) • y),y) = (((0+t•(1:ℝ),p+t•(0:P)),z+t•(b•y)),y+t•(0:V))
      simp [smul_smul]
    rw [path,charged_zero_taylor_line f base v h J (smooth _ origin y)] <;> rfl
  rw [same]
  have high (k) (hk : k ≤ N₀) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (k+(J+1)) g (t*h,w)‖ ≤ B*A*Real.exp (-(c/2)*‖w‖^2) := by
    have small : t*h ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg ht.1 hh.1,(mul_le_of_le_one_left hh.1 ht.2).trans hh.2⟩
    have km : k+(J+1) ≤ m := Nat.add_le_add_right hk _
    have est := charged_track_price f p z w b (t*h) hb small m _ km
      (C*Real.exp (-c*‖w‖^2)) M₀ (by positivity) unit
      (smooth _ (inside (hit t ht)) w) (price _ (hit t ht) w)
    have fac : ((k+(J+1)).factorial:ℝ) ≤ (m.factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le km
    have absb : (1+‖w‖)^m * Real.exp (-c*‖w‖^2) ≤ A*Real.exp (-(c/2)*‖w‖^2) :=
      absorb_gaussian_power m hc ‖w‖ (norm_nonneg _)
    apply est.trans
    calc
      _ ≤ (m.factorial:ℝ)*((C*Real.exp (-c*‖w‖^2))*(1+‖w‖)^m)*M₀^m :=
        mul_le_mul (mul_le_mul_of_nonneg_right fac (by positivity)) (pow_le_pow_right₀ one km)
          (by positivity) (by positivity)
      _ = B*((1+‖w‖)^m*Real.exp (-c*‖w‖^2)) := by unfold B; ring
      _ ≤ B*(A*Real.exp (-(c/2)*‖w‖^2)) := mul_le_mul_of_nonneg_left absb bn
      _ = _ := by ring
  have priced (k) (hk : k ≤ N₀) := charged_width_jet g oo sg J k w h _
    hh.1 (fun t ht => inside (hit t ht)) (high k hk)
  refine ⟨(priced 0 (Nat.zero_le _)).1,?_⟩
  intro k hk
  exact (priced k hk).2.trans_eq (by ring)

end ChargedMovingJets

section ChargedMarkedPrice
local notation "Vᵣ" => CriticalEmbedding.E n
local notation "Aᵣ" => Fin (criticalDim n)
local notation "Nᵣ" => CriticalEmbedding.E q
local notation "Yᵣ" => CriticalEmbedding.E (criticalDim n)
local notation "Matᵣ" => Matrix (Fin n) (Fin n) ℂ
local notation "Colᵣ" => Fin n → MvPolynomial (Fin n) ℂ

private theorem charged_marked_receiver_jets {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {τ : Type*} [Fintype τ]
    (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare Vᵣ)
    (μ α : ℝ) (G : Vᵣ → Yᵣ) (frame : Vᵣ → Nᵣ →L[ℝ] Yᵣ) (strength : Vᵣ → Nᵣ →L[ℝ] Nᵣ)
    (H : P → Matᵣ) (ξ : P → StrongDual ℝ Vᵣ) (fs : List (P → Colᵣ)) (b weight : P → ℝ)
    (m J «D» : ℕ) (Ω : Set P) (O : Set Vᵣ) (opΩ : IsOpen Ω) (op : IsOpen O)
    (K : Set P) (L : Set Vᵣ) (ck : IsCompact K) (cl : IsCompact L) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : Nᵣ,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : Fin n) :
    let E₁ := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» i l
    ∃ c>0,∃ C≥0,∀ p∈K,∀ z w : Vᵣ,∀ h∈Icc (0:ℝ) 1,b p∈Icc (0:ℝ) 1 →
      (∀ t∈Icc (0:ℝ) 1,z+t • ((h*b p) • w)∈L) →
      let err := fun y : Vᵣ => E₁ (((h,p),z+(h*b p) • y),y) -
        frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,p),z) : (ℝ × P) × Vᵣ),y)
          (h • (((1,0),b p • y),0)) 0
      ContDiffAt ℝ ∞ err w ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err w‖ ≤
        C*h^(J+1)*Real.exp (-c*‖w‖^2) := by
  intro E₁
  let U := ((univ : Set ℝ) ×ˢ Ω) ×ˢ O
  let K₀ := (Icc (0:ℝ) 1 ×ˢ K) ×ˢ L
  have cc : IsCompact K₀ := (isCompact_Icc.prod ck).prod cl
  have subK : K₀⊆U := fun p hp => ⟨⟨mem_univ _,ko hp.1.2⟩,lo hp.2⟩
  have opU : IsOpen U := (isOpen_univ.prod opΩ).prod op
  let mark : ((ℝ × P) × Vᵣ) →L[ℝ] P :=
    (ContinuousLinearMap.snd ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) Vᵣ)
  let time : ((ℝ × P) × Vᵣ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) Vᵣ)
  let view := mark.prod (ContinuousLinearMap.snd ℝ (ℝ × P) Vᵣ)
  have markIn : MapsTo mark U Ω := fun _ h => h.1.2
  have viewIn : MapsTo view U (Ω ×ˢ O) := fun _ h => ⟨h.1.2,h.2⟩
  let grade := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
  let shift := fun u : Fin fs.length × Fin 3 => u.2.val
  let rows := fun (u : Fin fs.length × Fin 3) (a : Aᵣ) (p : (ℝ × P) × Vᵣ) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (view p)
  have rs (u a) : SmoothCoefficientsOn U (rows u a) := by
    have reg := markedReceiverRow_regular basis j μ α G frame strength H ξ (fs.get u.1) «D» Ω O op
      phys imm hf ht normal sH symm positive sξ (sf _ (List.get_mem _ _)) a u.2
    exact fun e => (reg e).comp view.contDiff.contDiffOn viewIn
  have mp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → V} (h : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (fun p : (ℝ × P) × Vᵣ => f (mark p)) U := h.comp mark.contDiff.contDiffOn markIn
  have packet (B : Set ((ℝ × P) × Vᵣ)) (cb : IsCompact B) (subB : B ⊆ U) :
      ∃ c>0,∃ C>0,∀ p∈B,∀ w,ContDiffAt ℝ ∞ E₁ (p,w) ∧ ∀ k≤m+(J+1),
        ‖iteratedFDeriv ℝ k E₁ (p,w)‖≤C*Real.exp (-c*‖w‖^2) :=
    exists_compact_receiver_energy_jets (m+(J+1)) (n*(«D»+1)) U B opU cb subB grade shift
      (fun p => time p*b (mark p)) time
      (fun p => weight (mark p)) (fun p => H (mark p)) (fun p => ξ (mark p)) rows receiverLift i l
      (time.contDiff.contDiffOn.mul (mp sb)) time.contDiff.contDiffOn (mp sw) (fun a d => mp (sH a d)) (mp sξ)
      (fun p hp => symm _ (markIn (subB hp))) (fun p hp => positive _ (markIn (subB hp))) rs
      (fun _ _ _ _ => rebasePolynomial_degree ..)
  have smooth (u) (hu : u ∈ U) (w) : ContDiffAt ℝ ∞ E₁ (u,w) := by
    obtain ⟨_,_,_,_,paid⟩ := packet {u} isCompact_singleton (singleton_subset_iff.mpr hu)
    exact (paid u (mem_singleton _) w).1
  obtain ⟨c,hc,C,hC,paid⟩ := packet K₀ cc subK
  obtain ⟨C₁,hC₁,price⟩ := charged_track_taylor E₁ U K₀ opU subK smooth m J c C hc hC
    (fun u hu w => (paid u hu w).2)
  refine ⟨c/2,by positivity,C₁,hC₁,?_⟩
  intro p hp z w h hh hb track
  exact price p z w (b p) h hb hh (fun t ht =>
    ⟨⟨⟨mul_nonneg ht.1 hh.1,(mul_le_of_le_one_left hh.1 ht.2).trans hh.2⟩,hp⟩,track t ht⟩)

end ChargedMarkedPrice

include sub balance hG imm in
/-- Offset derivatives of one scalar error. All orders use the same
history and the same Taylor polynomial, including when m exceeds J. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_positive_history_jets
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (ε : ℝ) (positive : 0 < ε) (s m J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let e₁ := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ hp : p ∈ T.domain,
      Endpoint.SpectralSeparated (T.originalRate p) ε →
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ h ∈ Ioc (0:ℝ) 1, ∀ Q : Set X, IsOpen Q →
      let z := T.center p
      let d := h*b
      let err := fun w : X => chargedPositiveGram T basis probe cols s p hp d
          (z+d • w) (e₁ a) (e₁ l) -
        frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w)
          (h • (((1,0),b • w),0)) 0
      (∀ w ∈ Q, ∀ t ∈ Icc (0:ℝ) 1, z + t • (d • w) ∈ L₀) →
      ContDiffOn ℝ ∞ err Q ∧ ∀ k ≤ m, ∀ w ∈ Q,
        ‖iteratedFDeriv ℝ k err w‖ ≤ C * h^(J+1) * Real.exp (-c * ‖w‖^2) := by
  intro E₁ e₁
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl li
  obtain ⟨H,U,ch,ou,hu,uw,selected,avoid⟩ := charged_divisor_price_window T basis W sub K ck ki ε positive s
  let Ω := U ×ˢ (univ : Set ℝ)
  let B := H ×ˢ Icc (0:ℝ) 1
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)
  let A := fun p : Z × ℝ => T.hessian p.1
  let ξ := fun p : Z × ℝ => T.frequency p.1
  let fs := T.bufferedRows basis probe cols s
  have bo : B ⊆ Ω := fun _ hp => ⟨hu hp.1,mem_univ _⟩
  have ud : U ⊆ T.domain := uw.trans W.inside
  have od : MapsTo Prod.fst Ω T.domain := fun _ hp => ud hp.1
  have sh (i j) : ContDiffOn ℝ ∞ (fun p => A p i j) Ω :=
    (T.hessian_smooth i j).comp contDiffOn_fst od
  have reg : ContDiffOn ℝ ∞ ξ Ω := T.frequency_smooth.comp contDiffOn_fst od
  have sym (p : Z × ℝ) (hp : p ∈ Ω) : (A p).transpose = A p := (T.sample _ (od hp)).2.2.1
  have pos (p : Z × ℝ) (hp : p ∈ Ω) : (phaseImaginaryWeight (A p)).PosDef :=
    (T.sample _ (od hp)).2.2.2.2.1
  have sf := T.bufferedRows_smooth basis probe cols sub hG imm U W.observers ou W.openObservers
    ud (fun _ hp => W.centers (uw hp)) (fun p hp => W.rays p (uw hp))
    (fun p hp => W.det p (uw hp)) s avoid
  have inj := fun x (hx : x ∈ O) => imm x (ond hx)
  have norm := fun x (hx : x ∈ O) => N.normal x (ond hx)
  obtain ⟨c,hc,C,hC,price⟩ := charged_marked_receiver_jets tensorBasis N.stress σ α G N.frame str
    A ξ fs Prod.snd (fun _ => 1) m J (3*s) Ω O (ou.prod isOpen_univ) op B L₀
    (ch.prod isCompact_Icc) cl bo lo phys inj (N.frameSmooth.mono ond) contDiffOn_const
    norm sh reg sym pos contDiffOn_snd contDiffOn_const sf a l
  refine ⟨c,hc,C,hC,?_⟩
  intro p hk hp sep b hb h hh Q oq z d err track
  have key := selected p hk sep
  have pk : (p,b) ∈ B := ⟨key,hb.1.le,hb.2⟩
  let raw := fun w : X => E₁ (((h,(p,b)),z+d • w),w) -
    frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w)
      (h • (((1,0),b • w),0)) 0
  have smooth (w) (hw : w ∈ Q) : ContDiffAt ℝ ∞ raw w ∧ ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k raw w‖ ≤ C * h^(J+1) * Real.exp (-c * ‖w‖^2) :=
    price (p,b) pk z w h ⟨hh.1.le,hh.2⟩ ⟨hb.1.le,hb.2⟩ (track w hw)
  obtain ⟨_,_,_,_,receipt⟩ := Endpoint.charged_positive_history_taylor T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl li ε positive s 0 0 a l
  have same (w) (hw : w ∈ Q) : err =ᶠ[𝓝 w] raw := by
    filter_upwards [oq.mem_nhds hw] with x hx
    have eq := (receipt p hk hp sep b hb h hh x (track x hx)).1
    exact congrArg (fun r : ℝ => r - frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
      ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),x) (h • (((1,0),b • x),0)) 0) eq.symm
  refine ⟨fun w hw => ((smooth w hw).1.congr_of_eventuallyEq (same w hw)).contDiffWithinAt,?_⟩
  intro k hk w hw
  rw [((same w hw).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (smooth w hw).2 k hk

#print axioms CriticalEmbedding.Endpoint.charged_positive_history_jets


/-- Total variation of the input weight pays for the average. The error
may be measured with any law, including a restricted native angular law. -/
private theorem charged_mean_from_price {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (β err : Θ → ℝ) (hβ : Integrable β μ) (fee : ℝ)
    (bound : ∀ᵐ θ ∂μ, ‖err θ‖ ≤ fee) :
    (∫⁻ θ, ENNReal.ofReal ‖β θ * err θ‖ ∂μ) ≤ (∫⁻ θ, ENNReal.ofReal (fee * ‖β θ‖) ∂μ) ∧
    ‖∫ θ, β θ * err θ ∂μ‖ ≤ fee * (∫ θ, ‖β θ‖ ∂μ) ∧
    (AEStronglyMeasurable err μ → Integrable (fun θ => β θ * err θ) μ) := by
  have dom : ∀ᵐ θ ∂μ, ‖β θ * err θ‖ ≤ fee * ‖β θ‖ := by
    filter_upwards [bound] with θ hθ
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
  have paid := hβ.norm.const_mul fee
  refine ⟨lintegral_mono_ae (dom.mono (fun _ h => ENNReal.ofReal_le_ofReal h)),?_,
    fun hm => paid.mono' (hβ.aestronglyMeasurable.mul hm) dom⟩
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le paid dom

include sub balance hG imm in
/-- A common physical width for a signed mixture of actual marks. Each
mark keeps its own center, normalized history and buffer. The price only
uses the lower bound for the buffers and the weight's integrated mass.
The upper integral estimate is valid even before proving measurability. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_positive_history_mean
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (ε : ℝ) (positive : 0 < ε) (s J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let e₁ := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) (β : Θ → ℝ), Integrable β μ →
    ∀ (key : Θ → T.domain) (b : Θ → ℝ) (r : ℝ), 0 < r →
      (∀ᵐ θ ∂μ, (key θ).val ∈ K ∧ Endpoint.SpectralSeparated (T.originalRate (key θ).val) ε ∧
        b θ ∈ Icc r 1) →
      ∀ d ∈ Ioc (0:ℝ) r, ∀ w : X,
      (∀ᵐ θ ∂μ, ∀ t ∈ Icc (0:ℝ) 1, T.center (key θ).val + t • (d • w) ∈ L₀) →
      let err := fun θ =>
        let p := (key θ).val
        let z := T.center p
        chargedPositiveGram T basis probe cols s p (key θ).property d (z + d • w) (e₁ a) (e₁ l) -
          frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,(p,b θ)),z) : (ℝ × (Z × ℝ)) × X),w)
            ((d/b θ) • (((1,0),b θ • w),0)) 0
      let fee := C * (d/r)^(J+1) * Real.exp (-c * ‖w‖^2)
      (∫⁻ θ, ENNReal.ofReal ‖β θ * err θ‖ ∂μ) ≤ (∫⁻ θ, ENNReal.ofReal (fee * ‖β θ‖) ∂μ) ∧
      ‖∫ θ, β θ * err θ ∂μ‖ ≤ fee * (∫ θ, ‖β θ‖ ∂μ) ∧
      (AEStronglyMeasurable err μ → Integrable (fun θ => β θ * err θ) μ) := by
  intro E₁ e₁
  obtain ⟨c,hc,C,hC,price⟩ := Endpoint.charged_positive_history_taylor T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl li ε positive s 0 J a l
  refine ⟨c,hc,C,hC,?_⟩
  intro Θ _ μ β hβ key b r hr marks d hd w track err fee
  apply charged_mean_from_price μ β err hβ fee
  filter_upwards [marks,track] with θ good path
  let p := (key θ).val
  have bp : 0 < b θ := hr.trans_le good.2.2.1
  have quot : d/b θ ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hd.1 bp,(div_le_one bp).mpr (hd.2.trans good.2.2.1)⟩
  have eq : d/b θ*b θ = d := div_mul_cancel₀ d bp.ne'
  obtain ⟨read,paid⟩ := price p good.1 (key θ).property good.2.1 (b θ) ⟨bp,good.2.2.2⟩
    (d/b θ) quot w (fun t ht => by simpa only [eq] using path t ht)
  have est := charged_receiver_zero E₁ J _ _ _ (paid 0 le_rfl)
  rw [read,eq] at est
  have ratio : d/b θ ≤ d/r := div_le_div_of_nonneg_left hd.1.le hr good.2.2.1
  exact est.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ quot.1.le ratio _) hC) (Real.exp_pos _).le)

#print axioms CriticalEmbedding.Endpoint.charged_positive_history_mean

end ChargedPositiveEstimate

section ChargedMaskedPositiveEstimate

open GaussianPrimary
open scoped InnerProductSpace

private theorem charged_masked_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R I : X → V) (mask : X → ℝ) (x u v : X)
    (dr : DifferentiableAt ℝ R x) (di : DifferentiableAt ℝ I x)
    (dm : DifferentiableAt ℝ mask x) :
    let A := mask x
    let dA := fderiv ℝ mask x
    let mixed := fun t => inner ℝ (R x) (fderiv ℝ R x t) + inner ℝ (I x) (fderiv ℝ I x t)
    let mass := inner ℝ (R x) (R x) + inner ℝ (I x) (I x)
    let gram := fun r i : X → V => (1/2:ℝ) * (inner ℝ (fderiv ℝ r x u) (fderiv ℝ r x v) +
      inner ℝ (fderiv ℝ i x u) (fderiv ℝ i x v))
    gram (fun z => mask z • R z) (fun z => mask z • I z) =
      A^2 * gram R I + (1/2:ℝ) *
        (A * (dA u * mixed v + dA v * mixed u) + dA u * dA v * mass) := by
  dsimp only
  rw [fderiv_fun_smul dm dr,fderiv_fun_smul dm di]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (fderiv ℝ R x u) (R x),real_inner_comm (fderiv ℝ I x u) (I x)]
  ring

private theorem charged_masked_error_read (A d core p₃ p₄ model fee : ℝ)
    (bound : ‖core - model‖ ≤ fee) :
    ‖(A^2 * core + d^3 * p₃ + d^4 * p₄) - (A^2 * model + d^3 * p₃ + d^4 * p₄)‖ ≤ A^2 * fee := by
  rw [show (A^2 * core + d^3 * p₃ + d^4 * p₄) - (A^2 * model + d^3 * p₃ + d^4 * p₄) =
      A^2 * (core - model) by ring,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg A)]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg A)

/-- The true spatial kernel of a masked native pair at positive width.
The cubic and quartic terms use the actual shapes at this width. Keeping
both terms exact transfers any approximation of the unmasked Gram
with just the squared mask factor. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_masked_native_estimate
    {ι : Type*} [Fintype ι] {site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M}
    (B : FixedGaussianMaterial site) (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (w u v : X) :
    let d := (B.width:ℝ)
    let x := B.center + d • w
    let A := mask x
    let dA := fderiv ℝ mask x
    let a := B.realShape
    let b := B.imagShape
    let mixed := fun t => inner ℝ (a w) (envelopeRow a w t) + inner ℝ (b w) (envelopeRow b w t)
    let mass := inner ℝ (a w) (a w) + inner ℝ (b w) (b w)
    let p₃ := (1/2:ℝ) * envelope w^2 * A * (dA u * mixed v + dA v * mixed u)
    let p₄ := (1/2:ℝ) * envelope w^2 * (dA u * dA v) * mass
    let gram := fun C : FixedGaussianMaterial site =>
      (1/2:ℝ) * (inner ℝ (fderiv ℝ C.nativeReal x u) (fderiv ℝ C.nativeReal x v) +
        inner ℝ (fderiv ℝ C.nativeImag x u) (fderiv ℝ C.nativeImag x v))
    gram (B.masked mask sm) = spatialAmplitudeKernel B.frequency a b d w A dA u v ∧
    ∀ model fee : ℝ, ‖gram B - model‖ ≤ fee →
      ‖gram (B.masked mask sm) - (A^2 * model + d^3 * p₃ + d^4 * p₄)‖ ≤ A^2 * fee := by
  intro d x A dA a b mixed mass p₃ p₄ gram
  have da := B.smooth_shapes.1.differentiable (by simp) w
  have db := B.smooth_shapes.2.differentiable (by simp) w
  have gram₀ : gram B = GaussianPrimary.kernel B.frequency a b d w u v :=
    actual_hermitian B.frequency a b B.width.property.ne' B.center w u v da db
  obtain ⟨square,moment⟩ := gaussian_position_moments B.frequency a b B.width.property.ne' B.center w da db
  change inner ℝ (B.nativeReal x) (B.nativeReal x) + inner ℝ (B.nativeImag x) (B.nativeImag x) =
    d^4 * envelope w^2 * mass at square
  change ∀ t : X, inner ℝ (B.nativeReal x) (fderiv ℝ B.nativeReal x t) +
    inner ℝ (B.nativeImag x) (fderiv ℝ B.nativeImag x t) = d^3 * envelope w^2 * mixed t at moment
  have split : gram (B.masked mask sm) = A^2 * gram B + d^3 * p₃ + d^4 * p₄ := by
    have re : (B.masked mask sm).nativeReal = fun z => mask z • B.nativeReal z :=
      funext fun z => (B.masked_positions mask sm z).1
    have im : (B.masked mask sm).nativeImag = fun z => mask z • B.nativeImag z :=
      funext fun z => (B.masked_positions mask sm z).2
    have product := charged_masked_pair B.nativeReal B.nativeImag mask x u v
      (B.native_regular.1.differentiable (by simp) x) (B.native_regular.2.differentiable (by simp) x)
      (sm.differentiable (by simp) x)
    dsimp only at product
    rw [← re,← im,moment v,moment u,square] at product
    refine product.trans ?_
    dsimp only [A,dA,p₃,p₄,gram]
    ring
  refine ⟨?_,fun model fee bound => ?_⟩
  · rw [split,gram₀] <;> rfl
  · rw [split]
    exact charged_masked_error_read A d (gram B) p₃ p₄ model fee bound

#print axioms CriticalEmbedding.Endpoint.charged_masked_native_estimate

end ChargedMaskedPositiveEstimate


section ChargedPlacedReturn
open GaussianPrimary Filter
open scoped InnerProductSpace ENNReal

/-- Two terms from differentiating the spatial mask, read on the
actual positive-width pair. They are kept in the comparison model. -/
def _root_.CriticalEmbedding.Endpoint.chargedMaskedModel
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M}
    (B : FixedGaussianMaterial base) (mask : X → ℝ) (w u v : X) (model : ℝ) : ℝ :=
  let d := (B.width:ℝ)
  let x := B.center + d • w
  let A := mask x
  let dA := fderiv ℝ mask x
  let a := B.realShape
  let b := B.imagShape
  let mixed := fun t => inner ℝ (a w) (envelopeRow a w t) + inner ℝ (b w) (envelopeRow b w t)
  let mass := inner ℝ (a w) (a w) + inner ℝ (b w) (b w)
  let p₃ := (1/2:ℝ) * envelope w^2 * A * (dA u * mixed v + dA v * mixed u)
  let p₄ := (1/2:ℝ) * envelope w^2 * (dA u * dA v) * mass
  A^2 * model + d^3 * p₃ + d^4 * p₄

def _root_.CriticalEmbedding.Endpoint.chargedMaskedGram
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M}
    (B : FixedGaussianMaterial base) (mask : X → ℝ) (w u v : X) : ℝ :=
  let x := B.center + (B.width:ℝ) • w
  spatialAmplitudeKernel B.frequency B.realShape B.imagShape B.width w
    (mask x) (fderiv ℝ mask x) u v

private theorem charged_native_gram_transfer
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M}
    (B : FixedGaussianMaterial base) (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask)
    (w u v : X) (model fee : ℝ) :
    let x := B.center + (B.width:ℝ) • w
    let gram := (1/2:ℝ) * (inner ℝ (fderiv ℝ B.nativeReal x u) (fderiv ℝ B.nativeReal x v) +
      inner ℝ (fderiv ℝ B.nativeImag x u) (fderiv ℝ B.nativeImag x v))
    ‖gram - model‖ ≤ fee →
    ‖chargedMaskedGram B mask w u v - chargedMaskedModel B mask w u v model‖ ≤ (mask x)^2 * fee := by
  intro x gram close
  obtain ⟨value,price⟩ := Endpoint.charged_masked_native_estimate B mask sm w u v
  have result := price model fee close
  rw [value] at result
  exact result

private theorem charged_plateau_offset {z w : X} {ρ : ℝ} {d : {s:ℝ // 0<s}}
    (inside : ‖ρ • w‖ < 1) :
    ‖ρ • primaryOffset z d (z + (d:ℝ) • w)‖ < 1 := by
  have same : primaryOffset z d (z + (d:ℝ) • w) = w := by
    simp [primaryOffset,smul_smul,d.property.ne']
  rwa [same]

private theorem charged_ball_displacement {r A d ρ : ℝ}
    (hd : 0 < d) (hp : 0 < ρ) (flight : d/ρ*A ≤ r/4)
    {y z w : X} (center : z ∈ Metric.closedBall y (r/2)) (cut : ‖ρ • w‖ ≤ 3*A/2) :
    z + d • w ∈ Metric.closedBall y (7*r/8) := by
  apply Metric.mem_closedBall.mpr
  apply (dist_triangle _ z _).trans
  have move : _root_.dist (z+d • w) z = d/ρ * ‖ρ • w‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hd,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [move]
  linarith only [Metric.mem_closedBall.mp center,flight,mul_le_mul_of_nonneg_left cut (div_pos hd hp).le]

/-- On the paid half-radius ball the outer cutoff can extend past all
of the ground cutoff and still stay strictly in the original room. -/
private theorem charged_outer_cutoff (χ : X → ℝ) (compact : HasCompactSupport χ)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A) :
    ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ y ∈ tsupport χ, η y = 1) ∧
    ∀ (y z : X) (r : ℝ), z ∈ Metric.closedBall y (r/2) →
    ∀ (d : {s:ℝ // 0<s}) (ρ : ℝ), 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
      let L₀ := Metric.closedBall y (7*r/8)
      primaryCutoffBody (fun w => χ (ρ • w)) z d ⊆ L₀ ∧
      primaryCutoffBody (fun w => η (ρ • w)) z d ⊆ L₀ ∧
      ∀ w : X, ‖ρ • w‖ < 1 → ∀ t ∈ Icc (0:ℝ) 1, z + t • ((d:ℝ) • w) ∈ L₀ := by
  have inside : tsupport χ ⊆ Metric.ball (0:X) (3*A/2) := by
    intro y hy
    rw [Metric.mem_ball,dist_zero_right]
    linarith only [one,bound y hy]
  obtain ⟨buf⟩ := exists_nativeMaterialBuffer (tsupport χ) _ compact Metric.isOpen_ball inside
  refine ⟨buf.cutoff,buf.smooth,buf.compact,fun _ hx => buf.plateau (buf.includes hx),?_⟩
  intro y z r center d ρ hp flight L₀
  have body (f : X → ℝ) (fit : tsupport f ⊆ Metric.ball (0:X) (3*A/2)) :
      primaryCutoffBody (fun w => f (ρ • w)) z d ⊆ L₀ := by
    intro x hx
    let w := offset z (d:ℝ) x
    have hw : ρ • w ∈ tsupport f :=
      (tsupport_comp_subset_preimage f (continuous_const_smul ρ))
        ((primaryCutoffBody_offset _ z d x).1 hx)
    have cut : ‖ρ • w‖ ≤ 3*A/2 := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp (fit hw)).le
    have same : z+(d:ℝ) • w=x := by
      simp only [w,offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
      abel
    exact same ▸ charged_ball_displacement d.property hp flight center cut
  refine ⟨body χ inside,body buf.cutoff buf.supported,?_⟩
  intro w hw t ht
  rw [smul_comm t (d:ℝ)]
  apply charged_ball_displacement d.property hp flight center
  rw [smul_comm ρ t,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw.le).trans (by linarith only [one])

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
  (W : T.ImageWindow basis probe cols)
  {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

private theorem charged_masked_history_transfer
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {i : ι}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : {t:ℝ // 0<t})
    {χ η : X → ℝ} {ρ : ℝ}
    (B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d)
    (w u v : X) (inside : ‖ρ • w‖ < 1) (one : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (model fee : ℝ) :
    let x := T.center p + (d:ℝ) • w
    ‖chargedPositiveGram T basis probe cols s p hp d x u v - model‖ ≤ fee →
    ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v model‖ ≤
      (mask x)^2 * fee := by
  intro x close
  have read := Endpoint.chargedPositiveGram_placed T basis probe cols s p hp d x u v
    (charged_plateau_offset inside) one B
  rw [read] at close
  have transfer := charged_native_gram_transfer B.placed mask sm w u v model fee
  dsimp only at transfer
  rw [B.center,B.width] at transfer
  exact transfer close

include sub balance hG imm in
/-- The constants precede the separated mark, physical width and mask.
The original angular history at that mark constructs both real positions.
The exact mask derivative terms are included throughout the inner region. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_return
    {ι : Type*} [Fintype ι] (base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M) (i : ι)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base i)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
      T.center p ∈ Metric.closedBall y₀ (r/2) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
    ∃ B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
    ∀ (mask : X → ℝ), ContDiff ℝ ∞ mask → ∀ w : X, ‖ρ • w‖ < 1 →
      let z := T.center p
      let x := z + (d:ℝ) • w
      let t := (d:ℝ)/b
      let approx := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
        ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
      ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v approx‖ ≤
        (mask x)^2 * (C * t^(J+1) * Real.exp (-c * ‖w‖^2)) := by
  intro E₁ u v
  let L₀ := Metric.closedBall y₀ (7*r/8)
  have cl : IsCompact L₀ := isCompact_closedBall _ _
  obtain ⟨η,se,ce,plateau,fit⟩ := charged_outer_cutoff χ cc A one bound
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl room
  obtain ⟨c,hc,C,hC,price⟩ := Endpoint.charged_positive_history_taylor T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl room ε positive s 0 J a l
  refine ⟨η,c,hc,C,hC,?_⟩
  intro p hk hp sep center b hb d db ρ rp flight
  obtain ⟨cut,outer,track⟩ := fit y₀ _ r center d ρ rp flight
  have inside := outer.trans source
  have sample := T.sample p hp
  obtain ⟨B,src,cz,wd,fr,co,re,im,R,I⟩ := exists_finitePrimary_reconstructed_material
    base i N.stress σ α nz (F ∘ (e.symm : X → M)) N.frame
    (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) O op phys
    (fun x hx => imm x (ond hx)) (N.frameSmooth.mono ond) contDiffOn_const
    (fun x hx => N.normal x (ond hx)) (T.hessian p) sample.2.2.1 sample.2.2.2.2.1
    (T.frequency p) (T.history basis probe cols s p hp) χ η sc se ce plateau ρ rp.ne' (T.center p) d
    (cut.trans lo) (fun _ hx => (interior_subset (inside hx)).1)
    (by rintro _ ⟨x,hx,rfl⟩; exact (interior_subset (inside hx)).2)
  let forward : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      sample.2.2.1 sample.2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d :=
    ⟨B,src,cz,wd,fr,co,re,im,R,I⟩
  refine ⟨forward,?_⟩
  intro mask sm w hw z x t approx
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos d.property hb.1,(div_le_one hb.1).mpr db⟩
  have eq : t*b = (d:ℝ) := div_mul_cancel₀ _ hb.1.ne'
  obtain ⟨read,paid⟩ := price p hk hp sep b hb t ht w
    (fun a ha => by simpa only [eq] using track w hw a ha)
  have est := charged_receiver_zero E₁ J _ _ _ (paid 0 le_rfl)
  rw [read,eq] at est
  exact charged_masked_history_transfer T basis probe cols s p hp d forward w u v hw unit mask sm
    approx (C * t^(J+1) * Real.exp (-c * ‖w‖^2)) est

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_return

private theorem charged_masked_difference
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {i : ι}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : {t:ℝ // 0<t})
    {χ η : X → ℝ} {ρ : ℝ}
    (B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d)
    (w u v : X) (inside : ‖ρ • w‖ < 1) (one : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (model : ℝ) :
    let x := T.center p + (d:ℝ) • w
    let core := chargedPositiveGram T basis probe cols s p hp d x u v
    chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v model =
      mask x • (mask x • (core - model)) := by
  intro x core
  have bound := charged_masked_history_transfer T basis probe cols s p hp d B w u v inside one mask sm core 0
    (by rw [sub_self,norm_zero])
  rw [mul_zero] at bound
  have exactCore := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
  rw [exactCore]
  have pos : B.placed.center+(B.placed.width:ℝ) • w = x := by rw [B.center,B.width]
  dsimp only [chargedMaskedModel]
  rw [pos,smul_eq_mul,smul_eq_mul]
  ring

private theorem charged_double_mask_price (m : ℕ) (Q : Set X) (op : IsOpen Q)
    (error mask actual : X → ℝ) (reg : ContDiffOn ℝ ∞ error Q)
    (same : ∀ x ∈ Q, actual x = mask x • (mask x • error x))
    (fee bound : ℝ) (nn : 0 ≤ bound) (x : X) (hx : x ∈ Q)
    (paid : ∀ k ≤ m, ‖iteratedFDeriv ℝ k error x‖ ≤ bound)
    (bump : ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) univ {x} mask fee) :
    ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {x} actual
      ((2:ℝ)^m*fee*((2:ℝ)^m*fee*bound)) := by
  have sub : ({x} : Set X) ⊆ Q := singleton_subset_iff.mpr hx
  have jet : ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {x} error bound := by
    refine ⟨reg,reg.of_le (by simp),nn,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    simpa only [one_pow,one_mul] using paid k hk
  have cut : ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {x} mask fee :=
    ⟨bump.smooth.mono (subset_univ _),bump.budget.1.mono (subset_univ _),bump.budget.2⟩
  exact ForcingJet.congr op sub (ForcingJet.product op sub cut (ForcingJet.product op sub cut jet)) same

include sub balance hG imm in
/-- A single reconstructed pair pays the complete offset jet of the
positive-width error. The cubic and quartic mask terms remain exact.
The two multiplier costs are taken from the registered partition. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_jets
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {own : M → ι}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : ι → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base (own i.val))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s m J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let mask := materialChartPart (base.chart (own i.val)) (E₀.amplitude R i)
    let fee := materialNativeAmplitudePrice base.atlas ⟨base.window,base.closed,base.inside⟩ m
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
      T.center p ∈ Metric.closedBall y₀ (r/2) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
    ∃ B : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
    ∀ ell : {s:ℝ // 0<s}, (d:ℝ) ≤ ell → E₀.PhysicalBumps R ell → (base.scale:ℝ) ≤ 1 →
      let z := T.center p
      let t := (d:ℝ)/b
      let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
        ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
      let err := fun w : X => chargedMaskedGram B.placed mask w u v -
        chargedMaskedModel B.placed mask w u v (approx w)
      let Q := {w : X | ‖ρ • w‖ < 1}
      ∀ w ∈ Q, ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {w} err
        ((2:ℝ)^m*fee*((2:ℝ)^m*fee*(C*t^(J+1)*Real.exp (-c*‖w‖^2)))) := by
  intro E₁ u v mask fee
  let L₀ := Metric.closedBall y₀ (7*r/8)
  have cl : IsCompact L₀ := isCompact_closedBall _ _
  obtain ⟨η,_,_,_,_,construct⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    sub balance hG imm base (own i.val) nz K ck ki y₀ r room source χ sc cc unit A one bound ε positive s J a l
  obtain ⟨c,hc,C,hC,price⟩ := Endpoint.charged_positive_history_jets T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl room ε positive s m J a l
  refine ⟨η,c,hc,C,hC,?_⟩
  intro p hk hp sep center b hb d db ρ rp flight
  obtain ⟨B,_⟩ := construct p hk hp sep center b hb d db ρ rp flight
  refine ⟨B,?_⟩
  intro ell within bumps small z t approx err Q w hw
  have sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have cont : Continuous (fun w : X => ‖ρ • w‖) := by fun_prop
  have oq : IsOpen Q := isOpen_lt cont continuous_const
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos d.property hb.1,(div_le_one hb.1).mpr db⟩
  have eq : t*b = (d:ℝ) := div_mul_cancel₀ _ hb.1.ne'
  have track (y) (hy : y ∈ Q) (τ) (hτ : τ ∈ Icc (0:ℝ) 1) :
      z + τ • ((d:ℝ) • y) ∈ L₀ := by
    rw [smul_comm τ (d:ℝ)]
    apply charged_ball_displacement d.property rp flight center
    rw [smul_comm ρ τ,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    change ‖ρ • y‖ < 1 at hy
    exact ((mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hy.le).trans (by linarith only [one])
  have result := price p hk hp sep b hb t ht Q oq
  dsimp only at result
  rw [eq] at result
  obtain ⟨reg,paid⟩ := result track
  let raw := fun y : X => chargedPositiveGram T basis probe cols s p hp d
    (z+(d:ℝ) • y) u v - approx y
  let scaled := fun y : X => mask (z+(d:ℝ) • y)
  have same (y) (hy : y ∈ Q) : err y = scaled y • (scaled y • raw y) :=
    charged_masked_difference T basis probe cols s p hp d B y u v hy unit mask sm (approx y)
  have nonneg : 0 ≤ C*t^(J+1)*Real.exp (-c*‖w‖^2) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg ht.1.le _)) (Real.exp_pos _).le
  exact charged_double_mask_price m Q oq raw scaled err reg same fee _ nonneg w hw
    (fun k hk => paid k hk w hw)
    (E₀.charged_offset_mask_price R i m ell d within bumps small z {w})

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_jets

section ChargedExterior

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 Matrix MvPolynomial
open scoped Matrix ComplexOrder
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
@[reducible] private local instance chargedExteriorFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance chargedExteriorFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
local notation "FlightWidth" => {d : ℝ // 0 < d}

private theorem charged_exterior_columns {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (J N «D» : ℕ)
    (K O : Set P) (ck : IsCompact K) (ko : K⊆O)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (CriticalEmbedding.E n))
    (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ))
    (sH : ∀ i l,ContDiffOn ℝ ∞ (fun p => H p i l) O) (sξ : ContDiffOn ℝ ∞ ξ O)
    (sc : ∀ f∈fs,SmoothColumnOn O f) (symm : ∀ p∈O,(H p).transpose=H p)
    (pd : ∀ p∈O,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H p)).PosDef) :
    ∃ c > (0:ℝ), ∃ A : ℝ, 0 ≤ A ∧ ∀ p (hp : p∈K) (z x : X) (v d b : FlightWidth),
      (d:ℝ) ≤ 1 → (d:ℝ) ≤ b → (v:ℝ) ≤ (d:ℝ)^2 → ∀ ρ ≥ (0:ℝ),
      1 ≤ ‖ρ • primaryOffset z d x‖ → ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
      fs.map (fun f => f p)=normalizeHistory ((b:ℝ):ℂ) vs → (∀ t : Fin vs.length,∀ a,(vs.get t a).totalDegree≤«D») →
      ∀ im : Bool, let C := covectorChannel im
        (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)
      ForcingJet J v univ {x} C (A*((d:ℝ)^4*(ρ^N*Real.exp (-c*‖primaryOffset z d x‖^2)))) := by
  classical
  obtain ⟨amp,ha,columns⟩ := compact_column_spatial_jet K ck fs H 1 J «D»
    (fun f hf a e => (sc f hf a e).mono ko) (fun i l => (sH i l).mono ko)
  obtain ⟨c,hc,B,hB,tail⟩ := exists_physical_annular_carrier K ck H ξ
    (fun i l => (sH i l).continuousOn.mono ko) (sξ.continuousOn.mono ko)
    (fun p hp => symm p (ko hp)) (fun p hp => pd p (ko hp)) J N («D»+1)
  let ball := Metric.closedBall (0:CriticalEmbedding.E n) 1
  have compactBall : IsCompact ball := isCompact_closedBall _ _
  have cont := (nativeCoordinatePoint_joint O H sH symm pd).1.continuousOn.norm
  obtain ⟨W₀,bound⟩ := (ck.prod compactBall).bddAbove_image
    (cont.mono (show K ×ˢ ball ⊆ O ×ˢ (univ:Set (CriticalEmbedding.E n)) from fun _ h => ⟨ko h.1,mem_univ _⟩))
  let w := max 1 W₀
  let root := Real.sqrt (2:ℝ)
  let grow := max 1 (root*w)
  let channel := max (channelBasisPrice n false) (channelBasisPrice n true)
  have cn (i : Bool) : 0 ≤ channelBasisPrice n i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hch : 0 ≤ channel := (cn false).trans (le_max_left ..)
  let A := channel*((2:ℝ)^J*B*(w^J*((fs.length:ℝ)*((max 1 root)^J*(amp*grow^(«D»+1))))))
  have hw : 1≤w := le_max_left .. 
  have hg : 1≤grow := le_max_left ..
  have wpos : 0≤w := zero_le_one.trans hw
  have gpos : 0≤grow := zero_le_one.trans hg
  have hA : 0≤A := by dsimp only [A]; positivity
  refine ⟨c,hc,A,hA,?_⟩
  intro p hp z x v d b small db fast ρ hρ outside vs same degree im C
  let W := physicalCoframe (H p) (symm p (ko hp)) (pd p (ko hp))
  have wBound : ‖W.toContinuousLinearMap‖≤w := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hw)
    intro a
    by_cases hz : a=0
    · simp [hz]
    have hpos : 0<‖a‖ := norm_pos_iff.mpr hz
    let y := ‖a‖⁻¹ • a
    have hy : ‖y‖=1 := by simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,hpos.ne']
    have hb : y∈ball := by simpa [ball,Metric.mem_closedBall,dist_zero_right,hy]
    have at_unit : ‖W y‖≤w := (show ‖W y‖≤W₀ by
      rw [←nativeForwardPoint_same (H p) (symm p (ko hp)) (pd p (ko hp))]
      exact bound ⟨(p,y),⟨hp,hb⟩,rfl⟩).trans (le_max_right ..)
    have equal : a=‖a‖ • y := by simp [y,smul_smul,hpos.ne']
    calc
      ‖W.toContinuousLinearMap a‖ = ‖‖a‖ • W y‖ := by change ‖W a‖=_; conv_lhs => rw [equal,map_smul]
      _ ≤ w*‖a‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,mul_comm]; gcongr
  let Y₀ := primaryNormalized 1 (W z) d (W x)
  have col (f) (mem : f∈normalizeHistory ((b:ℝ):ℂ) vs) (a : Fin n) :
      SpatialObserverJet J Y₀ (fun y => eval (fun i => (y i:ℂ)) (f a)) (amp*(1+‖Y₀‖)^(«D»+1)) := by
    obtain ⟨g,hg,gEq⟩ := List.mem_map.mp (same.symm ▸ mem)
    have deg : RowDegree «D» f := by
      obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp mem
      let u : Fin vs.length := ⟨t,by simpa only [normalizeHistory_length] using ht⟩
      have row := normalizeHistory_get ((b:ℝ):ℂ) vs u
      change (normalizeHistory ((b:ℝ):ℂ) vs)[t] = _ at row
      rw [←eq,row]
      exact fun i => (totalDegree_smul_le _ _).trans (degree u i)
    subst f
    exact (columns g hg p hp deg Y₀ a).1
  have vd : (v:ℝ) ≤ d := fast.trans (by nlinarith [mul_nonneg d.property.le (sub_nonneg.mpr small)])
  have phase := tail p hp z x v d small fast ρ hρ outside
  have rows := pulledPrimary_annular_component (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p)
    z x v d b vd db J N («D»+1) ρ B c amp hρ hB.le ha vs col phase
  have raw := covectorChannel_jet im (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) z d vs)
    J v univ isOpen_univ x (mem_univ _) _ rows
  have len : vs.length=fs.length := by
    simpa only [List.length_map,normalizeHistory_length] using (congrArg List.length same).symm
  have wone : max 1 ‖W.toContinuousLinearMap‖≤w := max_le hw wBound
  have gone : coframeGrowth W≤grow := max_le hg ((mul_le_mul_of_nonneg_left wBound (Real.sqrt_nonneg _)).trans (le_max_right ..))
  have ci : channelBasisPrice n im ≤ channel := by
    cases im
    · exact le_max_left ..
    · exact le_max_right ..
  have dp := d.property
  have ci0 := cn im
  have gp : 0 ≤ coframeGrowth W := zero_le_one.trans (le_max_left ..)
  have wp : 0 ≤ max 1 ‖W.toContinuousLinearMap‖ := zero_le_one.trans (le_max_left ..)
  let R₀ := Real.exp (-c*‖primaryOffset z d x‖^2)
  have rp : 0 ≤ R₀ := (Real.exp_pos _).le
  apply raw.increase
  unfold physicalAnnulusPrice
  rw [len]
  change channelBasisPrice n im*((d:ℝ)^4*((2:ℝ)^J*(ρ^N*(B*R₀))*
    ((max 1 ‖W.toContinuousLinearMap‖)^J*((fs.length:ℝ)*((max 1 (Real.sqrt (2*1)))^J*
      (amp*(coframeGrowth W)^(«D»+1))))))) ≤ _
  rw [mul_one]
  calc
    _ ≤ channel*((d:ℝ)^4*((2:ℝ)^J*(ρ^N*(B*R₀))*
        (w^J*((fs.length:ℝ)*((max 1 root)^J*(amp*grow^(«D»+1))))))) := by
      unfold root
      gcongr
    _ = _ := by dsimp only [A,R₀]; ring

open scoped InnerProductSpace
local notation "Y₉" => CriticalEmbedding.E (criticalDim n)
local notation "V₉" => CriticalEmbedding.E q
local notation "ReadJet" => X × (X →L[ℝ] X)

private theorem charged_read_linear (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    (G : X → Y₉) (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    (x : X) (F A B : X → X) (a b : ℝ)
    (hv : F x = a • A x + b • B x)
    (hj : fderiv ℝ F x = a • fderiv ℝ A x + b • fderiv ℝ B x) :
    reconstructedPosition j μ G F frame strength x =
      a • reconstructedPosition j μ G A frame strength x +
      b • reconstructedPosition j μ G B frame strength x := by
  let «D» := fderiv ℝ G x
  let H := fderiv ℝ (fderiv ℝ G) x
  let lc (C : X → X) (u v : X) :=
    inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u -
      2 * inner ℝ ((«D».adjoint.comp «D»).inverse («D».adjoint (H u v))) (C x)
  have forms : packetLeviCivitaForm G F x =
      a • packetLeviCivitaForm G A x + b • packetLeviCivitaForm G B x := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change lc F u v = a * lc A u v + b * lc B u v
    dsimp only [lc]
    rw [hj,hv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have stress : homogeneousStress j G F x =
      a • homogeneousStress j G A x + b • homogeneousStress j G B x := by
    simp only [homogeneousStress,forms,map_add,map_smul]
    module
  let L := freeGramRightInverse (fderiv ℝ G x)
  let T := normalSynthesisMap j μ G frame strength x
  change L (μ • F x) + T (homogeneousStress j G F x) =
    a • (L (μ • A x) + T (homogeneousStress j G A x)) +
    b • (L (μ • B x) + T (homogeneousStress j G B x))
  rw [hv,stress]
  simp only [map_add,map_smul]
  module

private theorem charged_reconstruction_read
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (G : X → Y₉)
    (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    {Ω : Set X} (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : V₉, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) :
    ∃ A : X → (ReadJet) →L[ℝ] Y₉, ContDiffOn ℝ ∞ A Ω ∧ ∀ (C : X → X) x,
      A x (C x, fderiv ℝ C x) = reconstructedPosition j μ G C frame strength x := by
  let U (x : X) (p : ReadJet) := fun y : X => p.1+p.2 (y-x)
  have val (x p) : U x p x = p.1 := by simp [U]
  have der (x p) : fderiv ℝ (U x p) x = p.2 := by
    simpa only [U,Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      ((p.2.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add p.1).fderiv
  let A₀ (x : X) : (ReadJet) →ₗ[ℝ] Y₉ :=
    { toFun := fun p => reconstructedPosition j μ G (U x p) frame strength x
      map_add' := by
        intro p u
        simpa only [one_smul] using charged_read_linear j μ G frame strength x
          (U x (p+u)) (U x p) (U x u) 1 1
          (by simp only [val,one_smul] <;> rfl) (by simp only [der,one_smul] <;> rfl)
      map_smul' := by
        intro t p
        simpa only [RingHom.id_apply,zero_smul,add_zero] using charged_read_linear j μ G frame strength x
          (U x (t • p)) (U x p) (U x p) t 0
          (by simp only [val,zero_smul,add_zero] <;> rfl) (by simp only [der,zero_smul,add_zero] <;> rfl) }
  refine ⟨fun x => (A₀ x).toContinuousLinearMap,?_,?_⟩
  · apply contDiffOn_clm_apply.mpr
    intro p
    let row := physicalMaterialShapeRow j μ G frame strength
    let rinv := fun x => metricRowRightInverse
      (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)
    have g : ContDiffOn ℝ ∞ G Ω := fun x h => (source.regular x h).contDiffWithinAt
    have dg := g.fderiv_of_isOpen op (m := ∞) (by simp)
    have hess := dg.fderiv_of_isOpen op (m := ∞) (by simp)
    have gg := (smooth_frame_gram_coefficients (fderiv ℝ G) dg.contMDiffOn imm).contDiffOn
    have gin := (freeGramRightInverse_contMDiffOn (fderiv ℝ G) dg.contMDiffOn imm).contDiffOn
    have rowReg : ContDiffOn ℝ ∞ row Ω := by
      apply physicalMaterialShapeRow_smooth j μ G frame strength
      intro i
      apply contDiffOn_infty.mpr
      intro q
      exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ G _ op q
        (g.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
        (fun y hy => normal y hy _)
    have rin : ContDiffOn ℝ ∞ rinv Ω :=
      (contMDiffOn_metricRowRightInverse
        (fun _ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv)
        row contMDiffOn_const rowReg.contMDiffOn
        (fun _ _ v hv => real_inner_self_pos.mpr hv) (source.material_onto j)).contDiffOn
    let sharp := (InnerProductSpace.toDual ℝ V₉).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have cv : ContDiffOn ℝ ∞ (fun x => U x p x) Ω := by simp only [val]; exact contDiffOn_const
    have cd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (U x p) x) Ω := by
      simp only [der]
      exact contDiffOn_const
    have form : ContDiffOn ℝ ∞ (fun x => packetLeviCivitaForm G (U x p) x) Ω := by
      apply contDiffOn_clm_apply.mpr
      intro u
      apply contDiffOn_clm_apply.mpr
      intro w
      have uw := (cd.clm_apply (contDiffOn_const (c := u))).inner ℝ (contDiffOn_const (c := w))
      have wu := (cd.clm_apply (contDiffOn_const (c := w))).inner ℝ (contDiffOn_const (c := u))
      have h := (hess.clm_apply (contDiffOn_const (c := u))).clm_apply (contDiffOn_const (c := w))
      exact (uw.add wu).sub (contDiffOn_const.mul ((gg.clm_apply h).inner ℝ cv))
    have stressReg : ContDiffOn ℝ ∞ (fun x => homogeneousStress j G (U x p) x) Ω :=
      ((integerFeedbackStressRead j).contDiff.comp_contDiffOn form).const_smul (1/2 : ℝ)
    have normalReg := hf.clm_apply
      (hs.clm_apply (sharp.contDiff.comp_contDiffOn (stressReg.clm_comp rin)))
    exact (gin.clm_apply (cv.const_smul μ)).add normalReg
  · intro C x
    simpa only [one_smul,zero_smul,add_zero] using charged_read_linear j μ G frame strength x
      (U x (C x,fderiv ℝ C x)) C C 1 0
      (by simp only [val,one_smul,zero_smul,add_zero]) (by simp only [der,one_smul,zero_smul,add_zero])

private theorem charged_front_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (δ : FlightWidth) {O : Set X} (op : IsOpen O) {x : X} {f : X → V}
    (A : ℝ) (nn : 0 ≤ A) (jet : ForcingJet (m+1) δ O {x} f (A*(δ:ℝ))) :
    ForcingJet m δ O {x} (fderiv ℝ f) A := by
  apply ForcingJet.derivative op jet.smooth nn
  intro k hk y hy
  calc
    _ ≤ A*(δ:ℝ)/(δ:ℝ) := by
      apply (le_div_iff₀ δ.property).mpr
      calc
        _ = (δ:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) f y‖ := by rw [pow_succ]; ring
        _ ≤ A*(δ:ℝ) := jet.budget.2.2 _ (Nat.succ_le_succ hk) y hy
    _ = A := (div_eq_iff δ.property.ne').mpr rfl

private theorem charged_outer_jet {m : ℕ} {δ : FlightWidth} (small : (δ:ℝ) ≤ 1)
    {O : Set X} (op : IsOpen O) {x : X} (hx : x ∈ O)
    {f : X → X} {A : X → (ReadJet) →L[ℝ] Y₉} {L P : ℝ} (nn : 0 ≤ P)
    (reg : ForcingJet (m+1) δ O {x} A L)
    (jet : ForcingJet (m+2) δ univ {x} f (P*((δ:ℝ)^2))) :
    ForcingJet m δ O {x} (fderiv ℝ (fun y => A y (f y,fderiv ℝ f y)))
      (((2:ℝ)^(m+1)*L*(1+1))*P) := by
  have dn := δ.property.le
  have seen := singleton_subset_iff.mpr hx
  have d₀ := jet.change_width (v:=δ) (U':=O) (Z':={x}) (Nat.le_succ (m+1)) (subset_univ _) Subset.rfl
  have d₁ : ForcingJet (m+1) δ O {x} f (P*(δ:ℝ)) := by
    have h : P*(δ:ℝ)^2 ≤ P*(δ:ℝ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right dn small) nn
    apply ForcingJet.increase _ h
    simpa only [div_self δ.property.ne',max_self,one_pow,one_mul] using d₀
  have d₂ : ForcingJet (m+1) δ O {x} (fderiv ℝ f) (P*(δ:ℝ)) := by
    apply charged_front_derivative _ _ op _ (mul_nonneg nn dn)
    rw [mul_assoc,← sq]
    exact ⟨jet.smooth.mono (subset_univ _),jet.budget.1.mono (subset_univ _),jet.budget.2⟩
  let I := ContinuousLinearMap.inl ℝ X (X →L[ℝ] X)
  let B := ContinuousLinearMap.inr ℝ X (X →L[ℝ] X)
  have hi : ‖I‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simp [I])
  have hb : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simp [B])
  have left := (ForcingJet.linear op seen I d₁).increase (mul_le_mul_of_nonneg_right hi d₁.budget.2.1)
  have right := (ForcingJet.linear op seen B d₂).increase (mul_le_mul_of_nonneg_right hb d₂.budget.2.1)
  have pair : ForcingJet (m+1) δ O {x} (fun y => (f y,fderiv ℝ f y)) (P*(δ:ℝ)+P*(δ:ℝ)) := by
    have both := ForcingJet.add op seen left right
    rw [one_mul] at both
    apply ForcingJet.congr op seen both
    intro y _
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have product := ForcingJet.bilinear op seen (ContinuousLinearMap.id ℝ ((ReadJet) →L[ℝ] Y₉))
    ContinuousLinearMap.norm_id_le reg pair
  have hL := reg.budget.2.1
  apply charged_front_derivative _ _ op _ (by positivity)
  exact product.increase (by apply le_of_eq; ring)

private def charged_pair_value (R I : X → Y₉) (u v x : X) : ℝ :=
  (1/2:ℝ)*(inner ℝ (fderiv ℝ R x u) (fderiv ℝ R x v)+
    inner ℝ (fderiv ℝ I x u) (fderiv ℝ I x v))

private theorem charged_pair_price {m : ℕ} {δ : FlightWidth}
    {O : Set X} (op : IsOpen O) {x : X} (hx : x ∈ O)
    (R I : X → Y₉) (u v : X) {r P : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (paidR : ForcingJet m δ O {x} (fderiv ℝ R) (P*r))
    (paidI : ForcingJet m δ O {x} (fderiv ℝ I) (P*r)) :
    ForcingJet m δ O {x} (charged_pair_value R I u v) ((2:ℝ)^m*(P*‖u‖)*(P*‖v‖)*r) := by
  have seen := singleton_subset_iff.mpr hx
  let L : Y₉ →L[ℝ] Y₉ →L[ℝ] ℝ := innerSL ℝ
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun b => norm_inner_le_norm a b)
  have view (F : X → Y₉) (paid : ForcingJet m δ O {x} (fderiv ℝ F) (P*r)) (a : X) :
      ForcingJet m δ O {x} (fun y => fderiv ℝ F y a) (P*r*‖a‖) := by
    let ev : (X →L[ℝ] Y₉) →L[ℝ] Y₉ := ContinuousLinearMap.apply ℝ Y₉ a
    have he : ‖ev‖ ≤ ‖a‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun t => (t.le_opNorm a).trans_eq (mul_comm _ _))
    exact (ForcingJet.linear op seen ev paid).increase
      ((mul_le_mul_of_nonneg_right he paid.budget.2.1).trans_eq (mul_comm _ _))
  have realPart := ForcingJet.bilinear op seen L hL (view R paidR u) (view R paidR v)
  have imagPart := ForcingJet.bilinear op seen L hL (view I paidI u) (view I paidI v)
  have total := ForcingJet.scale op seen (1/2:ℝ) (ForcingJet.add op seen realPart imagPart)
  apply total.increase
  rw [abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  calc
    _ = (2:ℝ)^m*P^2*‖u‖*‖v‖*(r*r) := by ring
    _ ≤ (2:ℝ)^m*P^2*‖u‖*‖v‖*r :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.1 hr.2) (by positivity)
    _ = _ := by ring

private theorem charged_reconstruction_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (G : X → Y₉)
    (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    {Ω : Set X} (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω, Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ x∈Ω, ∀ v : V₉, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (K : Set X) (ck : IsCompact K) (subK : K ⊆ Ω) (m : ℕ) (u v : X) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ δ : FlightWidth, (δ:ℝ) ≤ 1 →
    ∀ (P r : ℝ), 0 ≤ P → r ∈ Icc (0:ℝ) 1 → ∀ C : Bool → X → X,
    (∀ im, ForcingJet (m+2) δ univ {x} (C im) (P*((δ:ℝ)^2*r))) →
    let V := fun im => reconstructedPosition j μ G (C im) frame strength
    ForcingJet m δ Ω {x} (charged_pair_value (V false) (V true) u v) (L*P^2*r) := by
  obtain ⟨A,reg,eq⟩ := charged_reconstruction_read j μ α G frame strength op source imm hf hs normal
  obtain ⟨B,hB,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => K) (fun _ => ck)
    (fun _ => A) (fun _ y hy => reg.contDiffAt (op.mem_nhds (subK hy))) 0 (m+1)
  let cost := (2:ℝ)^(m+1)*B*(1+1)
  have hn : 0 ≤ cost := by dsimp only [cost]; positivity
  refine ⟨(2:ℝ)^m*(cost*‖u‖)*(cost*‖v‖),by positivity,?_⟩
  intro x hx δ small P r pn hr C raw V
  have front : ForcingJet (m+1) δ Ω {x} A B := by
    refine ⟨reg,reg.of_le (by simp),hB,?_⟩
    intro k hk z hz
    rw [mem_singleton_iff.mp hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ δ.property.le small)).trans
      (by simpa only [Nat.add_zero] using cap () k hk _ hx)
  have priced (im) : ForcingJet m δ Ω {x} (fderiv ℝ (V im)) (cost*P*r) := by
    have input : ForcingJet (m+2) δ univ {x} (C im) (P*r*((δ:ℝ)^2)) :=
      (raw im).increase (by apply le_of_eq; ring)
    have upper := charged_outer_jet small op (subK hx) (mul_nonneg pn hr.1) front input
    have same : (fun y => A y (C im y,fderiv ℝ (C im) y)) = V im := funext (eq (C im))
    rw [same] at upper
    exact upper.increase (by unfold cost; apply le_of_eq; ring)
  exact (charged_pair_price op (subK hx) (V false) (V true) u v hr (priced false) (priced true)).increase
    (by apply le_of_eq; ring)

private theorem charged_shift_price (m : ℕ) (z x : X) (d δ : FlightWidth)
    (sq : (δ:ℝ) = (d:ℝ)^2) (small : (d:ℝ) ≤ 1) {Q : Set X}
    (oq : IsOpen Q) (hit : primaryOffset z d x ∈ Q) (err : X → ℝ)
    (reg : ContDiffOn ℝ ∞ err Q) (price : ℝ) (nn : 0 ≤ price)
    (paid : ∀ j ≤ m, ‖iteratedFDeriv ℝ j err (primaryOffset z d x)‖ ≤ price) :
    ForcingJet m δ (primaryOffset z d ⁻¹' Q) {x} (err ∘ primaryOffset z d) price := by
  have so : ContDiff ℝ ∞ (primaryOffset z (d:ℝ)) := by unfold primaryOffset; fun_prop
  have ready : ContDiffOn ℝ ∞ (err ∘ primaryOffset z d) (primaryOffset z d ⁻¹' Q) :=
    reg.comp so.contDiffOn (fun _ hx => hx)
  refine ⟨ready,ready.of_le (by simp),nn,?_⟩
  intro j hj y hy
  rw [mem_singleton_iff.mp hy]
  let M₀ := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  let a := -((d:ℝ)⁻¹ • z)
  have eq (u : X) : a+M₀ u = primaryOffset z d u := by
    simp only [M₀,a,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,primaryOffset,smul_sub]
    abel
  have op : ‖M₀‖ ≤ (d:ℝ)⁻¹ := by
    unfold M₀
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr d.property.le) ContinuousLinearMap.norm_id_le
  have estimate := charged_affine_jet_le (f:=err) a M₀ x j
    (by rw [eq]; exact reg.contDiffAt (oq.mem_nhds hit))
  simp only [eq] at estimate
  apply (mul_le_mul_of_nonneg_left estimate (pow_nonneg δ.property.le j)).trans
  have nm : (δ:ℝ)*‖M₀‖ ≤ 1 := calc
    _ ≤ (δ:ℝ)*(d:ℝ)⁻¹ := mul_le_mul_of_nonneg_left op δ.property.le
    _ = (d:ℝ) := by rw [sq,pow_two,mul_assoc,mul_inv_cancel₀ d.property.ne',mul_one]
    _ ≤ 1 := small
  rw [mul_left_comm,← mul_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (mul_nonneg δ.property.le (norm_nonneg _)) nm)).trans (paid j hj)

private theorem charged_squared_mask {m : ℕ} {δ : FlightWidth} {x : X} {U : Set X}
    (op : IsOpen U) (inside : x ∈ U) {mask f : X → ℝ} {A P : ℝ}
    (maskJet : ForcingJet m δ univ {x} mask A) (jet : ForcingJet m δ U {x} f P) :
    ForcingJet m δ U {x} (fun y => mask y ^ 2 * f y) (((2:ℝ)^m*A)^2*P) := by
  have seen := singleton_subset_iff.mpr inside
  have small : ForcingJet m δ U {x} mask A :=
    ⟨maskJet.smooth.mono (subset_univ _),maskJet.budget.1.mono (subset_univ _),maskJet.budget.2⟩
  have total := ForcingJet.product op seen small (ForcingJet.product op seen small jet)
  apply ForcingJet.congr op seen (total.increase (by apply le_of_eq; ring))
  intro y _
  change mask y^2*f y = mask y*(mask y*f y)
  ring

private theorem charged_gram_price_join
    {m : ℕ} {δ : FlightWidth} {x : X} {U : Set X} (op : IsOpen U) (inside : x ∈ U)
    {mask cut raw forward model : X → ℝ} {A B R P₀ P₁ : ℝ}
    (outer : ForcingJet m δ univ {x} mask A) (inner : ForcingJet m δ univ {x} cut B)
    (taylor : ForcingJet m δ U {x} (raw-model) R)
    (annulus : (forward =ᶠ[𝓝 x] raw ∧ cut =ᶠ[𝓝 x] fun _ => 1) ∨
      (ForcingJet m δ U {x} forward P₁ ∧ ForcingJet m δ U {x} raw P₀))
    (pn : 0 ≤ P₀) (qn : 0 ≤ P₁) :
    let cost := fun C : ℝ => ((2:ℝ)^m*C)^2
    let actual := fun y => mask y^2*(forward y-cut y^2*model y)
    ContDiffAt ℝ ∞ actual x ∧ ∀ j ≤ m, (δ:ℝ)^j*‖iteratedFDeriv ℝ j actual x‖ ≤
      cost A*((P₁+cost B*P₀)+cost B*R) := by
  intro cost actual
  have seen := singleton_subset_iff.mpr inside
  rcases annulus with ⟨eq,h1⟩ | ⟨fj,rj⟩
  · have localEq : actual =ᶠ[𝓝 x] (fun y => mask y^2*(cut y^2*((raw-model) y))) := by
      filter_upwards [eq,h1] with y fy cy
      simp only [actual,fy,cy,one_pow,one_mul,Pi.sub_apply]
    have gram := charged_squared_mask op inside outer (charged_squared_mask op inside inner taylor)
    refine ⟨(gram.smooth.contDiffAt (op.mem_nhds inside)).congr_of_eventuallyEq localEq,?_⟩
    intro j hj
    rw [(localEq.iteratedFDeriv ℝ j).eq_of_nhds]
    apply (gram.budget.2.2 j hj x (mem_singleton _)).trans
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (add_nonneg qn (mul_nonneg (sq_nonneg _) pn))) (sq_nonneg _)
  · have gap := ForcingJet.sub op seen fj (charged_squared_mask op inside inner rj)
    have joint := ForcingJet.add op seen gap (charged_squared_mask op inside inner taylor)
    have jet : ForcingJet m δ U {x} actual (cost A*((P₁+cost B*P₀)+cost B*R)) := by
      apply ForcingJet.congr op seen (charged_squared_mask op inside outer joint)
      intro y _
      simp only [actual,Pi.sub_apply,Pi.add_apply]
      ring
    exact ⟨jet.smooth.contDiffAt (op.mem_nhds inside),fun j hj => jet.budget.2.2 _ hj x (mem_singleton _)⟩

private def charged_cut_core (probe : Matrix (Fin rank) (Fin n) ℂ)
    (cols : Matrix (Fin n) (Fin rank) ℂ) (s : ℕ) (p : Z) (hp : p ∈ T.domain)
    (d : FlightWidth) (χ : X → ℝ) (ρ : ℝ) (u v : X) : X → ℝ :=
  let C := pulledPrimary (T.hessian p) (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1
    (T.frequency p) (T.center p) d (T.history basis probe cols s p hp)
  let θ := observationCut χ (T.center p) d ρ
  let V := fun im => reconstructedPosition N.stress σ (F ∘ (e.symm : X → M))
    (fun x => θ x • covectorChannel im C x) N.frame (fun _ => ContinuousLinearMap.id ℝ V₉)
  charged_pair_value (V false) (V true) u v

include sub balance hG imm in
private theorem charged_history_exterior_pair
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (ε : ℝ) (positive : 0 < ε) (s m depth : ℕ) (u v : X) :
    ∃ O : Set X, IsOpen O ∧ L₀ ⊆ O ∧ ∃ c > (0:ℝ), ∃ L ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ d δ : FlightWidth, (δ:ℝ) = (d:ℝ)^2 → (d:ℝ) ≤ b →
    ∀ ρ ∈ Icc (0:ℝ) 1, ∀ x ∈ L₀, 1 ≤ ‖ρ • primaryOffset (T.center p) d x‖ →
      let cost := L*(ρ^depth*Real.exp (-c*‖primaryOffset (T.center p) d x‖^2))
      ForcingJet m δ O {x} (charged_cut_core T basis probe cols s p hp d χ ρ u v) cost ∧
      ForcingJet m δ O {x} (fun y => chargedPositiveGram T basis probe cols s p hp d y u v) cost := by
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl li
  obtain ⟨H,U,ch,ou,hu,uw,selected,avoid⟩ := charged_divisor_price_window T basis W sub K ck ki ε positive s
  let Ω := U ×ˢ (univ : Set ℝ)
  let B := H ×ˢ Icc (0:ℝ) 1
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)
  let A := fun p : Z × ℝ => T.hessian p.1
  let ξ := fun p : Z × ℝ => T.frequency p.1
  let fs := T.bufferedRows basis probe cols s
  have bo : B ⊆ Ω := fun _ hp => ⟨hu hp.1,mem_univ _⟩
  have ud : U ⊆ T.domain := uw.trans W.inside
  have od : MapsTo Prod.fst Ω T.domain := fun _ hp => ud hp.1
  have sh (i j) : ContDiffOn ℝ ∞ (fun p => A p i j) Ω :=
    (T.hessian_smooth i j).comp contDiffOn_fst od
  have reg : ContDiffOn ℝ ∞ ξ Ω := T.frequency_smooth.comp contDiffOn_fst od
  have sym (p : Z × ℝ) (hp : p ∈ Ω) : (A p).transpose = A p := (T.sample _ (od hp)).2.2.1
  have pos (p : Z × ℝ) (hp : p ∈ Ω) : (phaseImaginaryWeight (A p)).PosDef :=
    (T.sample _ (od hp)).2.2.2.2.1
  have sf := T.bufferedRows_smooth basis probe cols sub hG imm U W.observers ou W.openObservers
    ud (fun _ hp => W.centers (uw hp)) (fun p hp => W.rays p (uw hp))
    (fun p hp => W.det p (uw hp)) s avoid
  have inj := fun x (hx : x ∈ O) => imm x (ond hx)
  have norm := fun x (hx : x ∈ O) => N.normal x (ond hx)
  obtain ⟨L,hL,lift⟩ := charged_reconstruction_price N.stress σ α G N.frame str
    op phys inj (N.frameSmooth.mono ond) contDiffOn_const norm L₀ cl lo m u v
  obtain ⟨c,hc,D₀,hD,pay⟩ := charged_exterior_columns (m+2) depth (3*s) B Ω
    (ch.prod isCompact_Icc) bo A ξ fs sh reg sf sym pos
  obtain ⟨L₀',hL₀,cut⟩ := exists_observation_cut_prices χ cc sc (m+2)
  let D₁ := (2:ℝ)^(m+2)*L₀'*D₀
  have hn : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  refine ⟨O,op,lo,c,hc,L*D₁^2+L*D₀^2,by positivity,?_⟩
  intro p hk hp sep b hb d δ sq db ρ hr x hx off cost
  have key := selected p hk sep
  have pk : (p,b) ∈ B := ⟨key,hb.1.le,hb.2⟩
  obtain ⟨len,graded,_⟩ := T.history_equations basis probe cols sub balance s p hp
    (avoid p (hu key)) (W.inverse_image p (uw (hu key)))
  let z := T.center p
  let R₀ := ρ^depth*Real.exp (-c*‖primaryOffset z d x‖^2)
  have rp : R₀ ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (pow_nonneg hr.1 _) (Real.exp_pos _).le,
    mul_le_one₀ (pow_le_one₀ hr.1 hr.2) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))⟩
  have d1 := db.trans hb.2
  have vd : (δ:ℝ) ≤ d := by rw [sq,pow_two]; exact mul_le_of_le_one_right d.property.le d1
  have small := vd.trans d1
  let θ := observationCut χ z d ρ
  let vs := T.history basis probe cols s p hp
  let C := fun im => covectorChannel im (pulledPrimary (T.hessian p) (T.sample p hp).2.2.1
    (T.sample p hp).2.2.2.2.1 (T.frequency p) z d vs)
  have raw (im : Bool) : ForcingJet (m+2) δ univ {x} (C im) (D₀*((δ:ℝ)^2*R₀)) := by
    have h := pay (p,b) pk z x δ d ⟨b,hb.1⟩ d1 db sq.le ρ hr.1 off vs
      (T.bufferedRows_read basis probe cols s p hp b) (receiver_transport_cap _ graded s len.le) im
    rw [sq,← pow_mul,show 2*2=4 by decide]
    exact h
  have cutJet := (cut z x δ d vd ρ hr).1
  have masked (im : Bool) : ForcingJet (m+2) δ univ {x} (fun y => θ y • C im y)
      (D₁*((δ:ℝ)^2*R₀)) :=
    (ForcingJet.product isOpen_univ (subset_univ _) cutJet (raw im)).increase
      (by unfold D₁; apply le_of_eq; ring)
  constructor
  · exact (lift x hx δ small D₁ R₀ hn rp (fun im y => θ y • C im y) masked).increase
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hL (sq_nonneg D₀))) rp.1)
  · exact (lift x hx δ small D₀ R₀ hD rp C raw).increase
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hL (sq_nonneg D₁))) rp.1)

private theorem charged_outer_zero (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ)
    (G : X → Y₉) (frame : X → V₉ →L[ℝ] Y₉) (strength : X → V₉ →L[ℝ] V₉)
    (C : Bool → X → X) (θ : X → ℝ) (u v : X) {U : Set X}
    (op : IsOpen U) (zero : ∀ x ∈ U, θ x = 0) :
    let V := fun im => reconstructedPosition j μ G (fun y => θ y • C im y) frame strength
    ∀ x ∈ U, charged_pair_value (V false) (V true) u v x = 0 := by
  intro V
  have vanishes (im) : EqOn (V im) (fun _ => 0) U := by
    intro y hy
    let f := fun w => θ w • C im w
    have germ : f =ᶠ[𝓝 y] (fun _ => (0:X)) := by
      filter_upwards [op.mem_nhds hy] with w hw
      simp only [f,zero w hw,zero_smul]
    have df : fderiv ℝ f y = 0 := by rw [germ.fderiv_eq]; simp
    simpa only [zero_smul,add_zero] using charged_read_linear j μ G frame strength y f f f 0 0
      (by rw [germ.eq_of_nhds]; simp) (by rw [df]; simp)
  intro x hx
  have df (im) : fderiv ℝ (V im) x = 0 := by
    rw [((vanishes im).eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq]
    simp
  simp [charged_pair_value,df]

private theorem charged_back (z : X) (d : FlightWidth) (x : X) :
    z+(d:ℝ) • primaryOffset z d x = x := by
  simp only [primaryOffset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
  abel

private theorem charged_cut_read
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {i : ι}
    (probe : Matrix (Fin rank) (Fin n) ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
    (s : ℕ) (p : Z) (hp : p ∈ T.domain) (d : FlightWidth)
    {χ η : X → ℝ} {ρ : ℝ}
    (B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d)
    (u v : X) (one : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (approx : X → ℝ) :
    let z := T.center p
    let raw := fun x => chargedPositiveGram T basis probe cols s p hp d x u v
    let core := charged_cut_core T basis probe cols s p hp d χ ρ u v
    let θ := observationCut χ z d ρ
    let err := fun x =>
      let w := primaryOffset z d x
      chargedMaskedGram B.placed mask w u v -
        chargedMaskedModel B.placed mask w u v ((χ (ρ • w))^2*approx w)
    err = (fun x => mask x^2*(core x-θ x^2*approx (primaryOffset z d x))) ∧
    (∀ x, ‖ρ • primaryOffset z d x‖ < 1 → core x = raw x) ∧
    (∀ U : Set X, IsOpen U → (∀ x ∈ U, θ x = 0) → ∀ x ∈ U, core x = 0) := by
  intro z raw core θ err
  have read : charged_pair_value B.placed.nativeReal B.placed.nativeImag u v = core := by
    rw [B.realField,B.imagField] <;> rfl
  refine ⟨?_,?_,?_⟩
  · funext x
    let w := primaryOffset z d x
    have back : B.placed.center+(B.placed.width:ℝ) • w = x := by
      rw [B.center,B.width]
      exact charged_back z d x
    have h := charged_native_gram_transfer B.placed mask sm w u v (core x) 0
    dsimp only at h
    rw [back,mul_zero] at h
    have cost := h (by
      change ‖charged_pair_value B.placed.nativeReal B.placed.nativeImag u v x - core x‖ ≤ 0
      rw [read,sub_self,norm_zero])
    have exactCore := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm cost (norm_nonneg _)))
    change chargedMaskedGram B.placed mask w u v -
      chargedMaskedModel B.placed mask w u v (θ x^2*approx w) = mask x^2*(core x-θ x^2*approx w)
    rw [exactCore]
    dsimp only [chargedMaskedModel]
    rw [back]
    ring
  · intro x inside
    rw [← read]
    exact (Endpoint.chargedPositiveGram_placed T basis probe cols s p hp d x u v inside one B).symm
  · intro U op off
    let C := pulledPrimary (T.hessian p) (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1
      (T.frequency p) z d (T.history basis probe cols s p hp)
    exact charged_outer_zero N.stress σ (F ∘ (e.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q))
      (fun im => covectorChannel im C) θ u v op off


private theorem charged_global_fee {m : ℕ} {z : X} {d δ : FlightWidth}
    {O : Set X} {χ mask raw core approx : X → ℝ} {ρ A C L fee cut cT cA R P : ℝ}
    (sq : (δ:ℝ) = (d:ℝ)^2) (d1 : (d:ℝ) ≤ 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (unit : ∀ y, ‖y‖ < 1 → χ y = 1) (one : 1 ≤ A)
    (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (op : IsOpen O) (place : ∀ x, ‖ρ • primaryOffset z d x‖ < 3*A/2 → x ∈ O)
    (inner : ∀ x, ‖ρ • primaryOffset z d x‖ < 1 → core x = raw x)
    (zero : ∀ U : Set X, IsOpen U → (∀ x ∈ U, observationCut χ z d ρ x = 0) → ∀ x ∈ U, core x = 0)
    (maskJet : ∀ x, ForcingJet m δ univ {x} mask fee)
    (cutJet : ∀ x, ForcingJet m δ univ {x} (observationCut χ z d ρ) cut)
    (annular : ∀ x, ‖ρ • primaryOffset z d x‖ < 3*A/2 → 1 ≤ ‖ρ • primaryOffset z d x‖ →
      let cost := L*(P*Real.exp (-cA*‖primaryOffset z d x‖^2))
      ForcingJet m δ O {x} core cost ∧ ForcingJet m δ O {x} raw cost)
    (history :
      let Q := {w : X | ‖ρ • w‖ < 3*A/2}
      let diff := fun w => raw (z+(d:ℝ) • w)-approx w
      ContDiffOn ℝ ∞ diff Q ∧ ∀ k ≤ m, ∀ w ∈ Q,
        ‖iteratedFDeriv ℝ k diff w‖ ≤ C*R*Real.exp (-cT*‖w‖^2)) :
    let θ := observationCut χ z d ρ
    let err := fun x => mask x^2*(core x-θ x^2*approx (primaryOffset z d x))
    let B := ((2:ℝ)^m*cut)^2
    let H := ((2:ℝ)^m*fee)^2*((L+B*L)+B*C)
    ContDiff ℝ ∞ err ∧ ∀ x, ∀ k ≤ m, (δ:ℝ)^k * ‖iteratedFDeriv ℝ k err x‖ ≤
      H*(R+P)*Real.exp (-(min cA cT)*‖primaryOffset z d x‖^2) := by
  intro θ err B H
  let Q := {w : X | ‖ρ • w‖ < 3*A/2}
  let diff := fun w => raw (z+(d:ℝ) • w)-approx w
  have oq : IsOpen Q := isOpen_lt (by fun_prop) continuous_const
  let φ := primaryOffset z (d:ℝ)
  have so : Continuous φ := by unfold φ primaryOffset; fun_prop
  have cont : Continuous (fun x => ρ • φ x) := so.const_smul ρ
  have hB : 0 ≤ B := sq_nonneg _
  have hH : 0 ≤ H := by unfold H; positivity
  suffices all : ∀ x, ContDiffAt ℝ ∞ err x ∧ ∀ k ≤ m,
      (δ:ℝ)^k * ‖iteratedFDeriv ℝ k err x‖ ≤ H*(R+P)*Real.exp (-(min cA cT)*‖φ x‖^2) from
    ⟨contDiff_iff_contDiffAt.mpr (fun x => (all x).1),fun x => (all x).2⟩
  intro x
  by_cases hit : φ x ∈ Q
  · let U := O ∩ (φ ⁻¹' Q)
    have ou : IsOpen U := op.inter (oq.preimage so)
    have xu : x ∈ U := ⟨place x hit,hit⟩
    let F₀ := L*(P*Real.exp (-cA*‖φ x‖^2))
    let T₀ := C*R*Real.exp (-cT*‖φ x‖^2)
    have f0 : 0 ≤ F₀ := by dsimp only [F₀]; positivity
    have t0 : 0 ≤ T₀ := by dsimp only [T₀]; positivity
    have jet := charged_shift_price m z x d δ sq d1 oq hit diff history.1 T₀ t0
      (fun k hk => history.2 k hk _ hit)
    have restricted : ForcingJet m δ U {x} (diff ∘ φ) T₀ :=
      ⟨jet.smooth.mono inter_subset_right,jet.budget.1.mono inter_subset_right,jet.budget.2⟩
    have tay : ForcingJet m δ U {x} (raw-(approx ∘ φ)) T₀ := by
      apply ForcingJet.congr ou (singleton_subset_iff.mpr xu) restricted
      intro y _
      simp only [Pi.sub_apply,Function.comp_apply,diff,φ,charged_back]
    have mixed : (core =ᶠ[𝓝 x] raw ∧ θ =ᶠ[𝓝 x] fun _ => 1) ∨
        (ForcingJet m δ U {x} core F₀ ∧ ForcingJet m δ U {x} raw F₀) := by
      by_cases ins : ‖ρ • φ x‖ < 1
      · have patch : ∀ᶠ y in 𝓝 x, ‖ρ • φ y‖ < 1 :=
          cont.norm.continuousAt.eventually_lt continuousAt_const ins
        exact Or.inl ⟨patch.mono (fun y hy => inner y hy),patch.mono (fun _ hy => unit _ hy)⟩
      obtain ⟨a,b⟩ := annular x hit (le_of_not_gt ins)
      exact Or.inr ⟨⟨a.smooth.mono inter_subset_left,a.budget.1.mono inter_subset_left,a.budget.2⟩,
        ⟨b.smooth.mono inter_subset_left,b.budget.1.mono inter_subset_left,b.budget.2⟩⟩
    obtain ⟨smooth,pay⟩ := charged_gram_price_join ou xu (maskJet x) (cutJet x) tay mixed f0 f0
    refine ⟨smooth,?_⟩
    intro k hk
    apply (pay k hk).trans
    let D₀ := (R+P)*Real.exp (-(min cA cT)*‖φ x‖^2)
    have expBound (t : ℝ) (ht : min cA cT ≤ t) :
        Real.exp (-t*‖φ x‖^2) ≤ Real.exp (-(min cA cT)*‖φ x‖^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) (sq_nonneg _))
    have ann : F₀ ≤ L*D₀ := mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_left hR) (expBound cA (min_le_left ..))
        (Real.exp_pos _).le (add_nonneg hR hP)) hL
    have tayCost : T₀ ≤ C*D₀ := by
      dsimp only [T₀]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right hP)
        (expBound cT (min_le_right ..)) (Real.exp_pos _).le (add_nonneg hR hP)) hC
    calc
      _ ≤ ((2:ℝ)^m*fee)^2 * ((L*D₀+B*(L*D₀))+B*(C*D₀)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add ann (mul_le_mul_of_nonneg_left ann hB))
          (mul_le_mul_of_nonneg_left tayCost hB)) (sq_nonneg _)
      _ = _ := by dsimp only [D₀,H]; ring
  · let V := (fun y => ρ • φ y) ⁻¹' (tsupport χ)ᶜ
    have ov : IsOpen V := (isClosed_tsupport χ).isOpen_compl.preimage cont
    have xv : x ∈ V := by
      intro bad
      apply hit
      change ‖ρ • φ x‖ < 3*A/2
      linarith only [one,bound (ρ • φ x) bad]
    have off : ∀ y ∈ V, θ y = 0 := fun _ hy => image_eq_zero_of_notMem_tsupport hy
    have vanishes : err =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ov.mem_nhds xv] with y hy
      simp [err,zero V ov off y hy,off y hy]
    refine ⟨(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq vanishes,?_⟩
    intro k hk
    rw [(vanishes.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hH (add_nonneg hR hP)) (Real.exp_pos _).le

include sub balance hG imm in
/-- Physical jets of the actual pair. Only the leading comparison term
is multiplied by the square of the observer cutoff. The two terms from
differentiating the spatial amplitude remain exact at every point. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_global_jets
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {own : M → ι}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : ι → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base (own i.val))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s m J depth : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let mask := materialChartPart (base.chart (own i.val)) (E₀.amplitude R i)
    let fee := materialNativeAmplitudePrice base.atlas ⟨base.window,base.closed,base.inside⟩ m
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ p ∈ K, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
      T.center p ∈ Metric.closedBall y₀ (r/2) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ ∈ Ioc (0:ℝ) 1, (d:ℝ)/ρ*A ≤ r/4 →
    ∃ B : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
    ∀ ell : {s:ℝ // 0<s}, (d:ℝ) ≤ ell → E₀.PhysicalBumps R ell → (base.scale:ℝ) ≤ 1 →
      let z := T.center p
      let t := (d:ℝ)/b
      let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
        ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
      let err := fun x : X =>
        let w := primaryOffset z d x
        chargedMaskedGram B.placed mask w u v -
          chargedMaskedModel B.placed mask w u v ((χ (ρ • w))^2*approx w)
      ContDiff ℝ ∞ err ∧ ∀ x, ∀ j ≤ m,
        ((d:ℝ)^2)^j * ‖iteratedFDeriv ℝ j err x‖ ≤
          C*(t^(J+1)+ρ^depth)*Real.exp (-c*‖primaryOffset z d x‖^2) := by
  intro E₁ u v mask fee
  let L₀ := Metric.closedBall y₀ (7*r/8)
  have cl : IsCompact L₀ := isCompact_closedBall _ _
  obtain ⟨η,_,_,_,_,construct⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    sub balance hG imm base (own i.val) nz K ck ki y₀ r room source χ sc cc unit A one bound ε positive s J a l
  obtain ⟨cT,hcT,C,hC,price⟩ := Endpoint.charged_positive_history_jets T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl room ε positive s m J a l
  obtain ⟨O,op,lo,cA,hcA,L,hL,pair⟩ := charged_history_exterior_pair T basis W sub balance hG imm
    K ck ki L₀ cl room χ sc cc ε positive s m depth u v
  obtain ⟨cut,hcut,cutJet⟩ := exists_observation_cut_prices χ cc sc m
  let D₀ := ((2:ℝ)^m*cut)^2
  let H := ((2:ℝ)^m*fee)^2*((L+D₀*L)+D₀*C)
  have hD : 0 ≤ D₀ := sq_nonneg _
  refine ⟨η,min cA cT,lt_min hcA hcT,H,by dsimp only [H]; positivity,?_⟩
  intro p hk hp sep center b hb d db ρ hr flight
  obtain ⟨B,_⟩ := construct p hk hp sep center b hb d db ρ hr.1 flight
  refine ⟨B,?_⟩
  intro ell within bumps small z t approx err
  have sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨div_pos d.property hb.1,(div_le_one hb.1).mpr db⟩
  have eq : t*b = (d:ℝ) := div_mul_cancel₀ _ hb.1.ne'
  let Q := {w : X | ‖ρ • w‖ < 3*A/2}
  have oq : IsOpen Q := isOpen_lt (by fun_prop) continuous_const
  have track (y) (hy : y ∈ Q) (τ) (hτ : τ ∈ Icc (0:ℝ) 1) :
      z + τ • ((d:ℝ) • y) ∈ L₀ := by
    rw [smul_comm τ (d:ℝ)]
    apply charged_ball_displacement d.property hr.1 flight center
    rw [smul_comm ρ τ,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.1]
    change ‖ρ • y‖ < 3*A/2 at hy
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans hy.le
  have inBall (x) (hx : ‖ρ • primaryOffset z d x‖ < 3*A/2) : x ∈ L₀ := by
    simpa only [one_smul,charged_back] using track _ hx 1 ⟨zero_le_one,le_rfl⟩
  have result := price p hk hp sep b hb t ht Q oq
  dsimp only at result
  rw [eq] at result
  have history := result track
  let δ : FlightWidth := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  have d1 := db.trans hb.2
  have vd : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le d1
  have hr' : ρ ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  obtain ⟨read,inner,zero⟩ := charged_cut_read T basis probe cols s p hp d B u v unit mask sm approx
  unfold err
  rw [read]
  exact charged_global_fee (m:=m) (z:=z) (d:=d) (δ:=δ) (χ:=χ) (ρ:=ρ) (approx:=approx)
    (cT:=cT) (cA:=cA) (cut:=cut) (fee:=fee)
    rfl d1 hC hL (pow_nonneg ht.1.le (J+1)) (pow_nonneg hr.1.le depth)
    unit one bound op (fun x hx => lo (inBall x hx)) inner zero
    (fun x => E₀.charged_source_mask_jet R i m ell δ (vd.trans within) bumps small univ {x})
    (fun x => (cutJet z x δ d vd ρ hr').1)
    (fun x hx => pair p hk hp sep b hb d δ rfl db ρ hr' x (inBall x hx)) history

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_global_jets

end ChargedExterior




end ChargedPlacedReturn

section ChargedPlacedMean

open GaussianPrimary Filter
open scoped InnerProductSpace Classical BigOperators ENNReal

/-- A price for a signed average and every partial sum. The summands may
have different Gaussian offsets and may vanish on the mask's zero set. -/
def _root_.CriticalEmbedding.Endpoint.ChargedSignedControl {Θ : Type*}
    (err mass : Θ → ℝ) (fee : ℝ) : Prop :=
  ∀ β : Θ → ℝ,
    (∀ I : Finset Θ, ‖∑ θ ∈ I, β θ * err θ‖ ≤ fee * ∑ θ ∈ I, ‖β θ‖ * mass θ) ∧
    ∀ [MeasurableSpace Θ] (μ : Measure Θ),
    (∫⁻ θ, ENNReal.ofReal ‖β θ * err θ‖ ∂μ) ≤
      (∫⁻ θ, ENNReal.ofReal (fee * (‖β θ‖ * mass θ)) ∂μ) ∧
    (Integrable (fun θ => ‖β θ‖ * mass θ) μ →
      ‖∫ θ, β θ * err θ ∂μ‖ ≤ fee * (∫ θ, ‖β θ‖ * mass θ ∂μ) ∧
      (AEStronglyMeasurable (fun θ => β θ * err θ) μ →
        Integrable (fun θ => β θ * err θ) μ))

private theorem charged_signed_control {Θ : Type*} (err mass : Θ → ℝ) (fee : ℝ)
    (price : ∀ θ, ‖err θ‖ ≤ fee * mass θ) : ChargedSignedControl err mass fee := by
  intro β
  have dom (θ : Θ) : ‖β θ * err θ‖ ≤ fee * (‖β θ‖ * mass θ) := by
    rw [norm_mul,mul_left_comm fee]
    exact mul_le_mul_of_nonneg_left (price θ) (norm_nonneg _)
  refine ⟨?_,?_⟩
  · intro I
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ _ => dom θ)
  · intro _ μ
    refine ⟨lintegral_mono (fun θ => ENNReal.ofReal_le_ofReal (dom θ)),?_⟩
    intro paid
    have major := paid.const_mul fee
    have ae : ∀ᵐ θ ∂μ, ‖β θ * err θ‖ ≤ fee * (‖β θ‖ * mass θ) :=
      Filter.Eventually.of_forall dom
    refine ⟨?_,fun hm => major.mono' hm ae⟩
    simpa only [integral_const_mul] using norm_integral_le_of_norm_le major ae

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
  (W : T.ImageWindow basis probe cols)
  {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

include sub balance hG imm in
/-- A single buffer and physical width are used throughout a band. The
positions are chosen before the observer and the mask. In particular a
fixed observer may use different offsets from different lattice sites. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_placed_history_mean
    {ι : Type*} [Fintype ι] (base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M) (i : ι)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base i)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (Θ : Type*) (key : Θ → ↥K),
    (∀ θ, Endpoint.SpectralSeparated (T.originalRate (key θ).val) ε ∧
      T.center (key θ).val ∈ Metric.closedBall y₀ (r/2)) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
    let p := fun θ => (key θ).val
    let hp := fun θ => W.inside (ki (key θ).property)
    ∃ B : ∀ θ, PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian (p θ))
      (T.sample (p θ) (hp θ)).2.2.1 (T.sample (p θ) (hp θ)).2.2.2.2.1 (T.frequency (p θ))
      (T.history basis probe cols s (p θ) (hp θ)) χ η ρ (T.center (p θ)) d,
    ∀ mask : X → ℝ, ContDiff ℝ ∞ mask → ∀ w : Θ → X, (∀ θ, ‖ρ • w θ‖ < 1) →
      let t := (d:ℝ)/b
      let z := fun θ => T.center (p θ)
      let x := fun θ => z θ + (d:ℝ) • w θ
      let err := fun θ =>
        let model := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(p θ,b)),z θ) : (ℝ × (Z × ℝ)) × X),w θ) (t • (((1,0),b • w θ),0)) 0
        chargedMaskedGram (B θ).placed mask (w θ) u v -
          chargedMaskedModel (B θ).placed mask (w θ) u v model
      let mass := fun θ => (mask (x θ))^2 * Real.exp (-c * ‖w θ‖^2)
      ChargedSignedControl err mass (C * t^(J+1)) := by
  intro E₁ u v
  obtain ⟨η,c,hc,C,hC,read⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    sub balance hG imm base i nz K ck ki y₀ r room source χ sc cc unit A one bound ε positive s J a l
  refine ⟨η,c,hc,C,hC,?_⟩
  intro Θ key admitted b hb d db ρ rp flight p hp
  choose B paid using fun θ => read (p θ) (key θ).property (hp θ) (admitted θ).1 (admitted θ).2
    b hb d db ρ rp flight
  refine ⟨B,?_⟩
  intro mask sm w inside t z x err mass
  apply charged_signed_control
  intro θ
  have good := paid θ mask sm (w θ) (inside θ)
  change ‖err θ‖ ≤ (mask (x θ))^2 * (C * t^(J+1) * Real.exp (-c * ‖w θ‖^2)) at good
  rw [mul_left_comm ((mask (x θ))^2)] at good
  exact good

#print axioms CriticalEmbedding.Endpoint.charged_placed_history_mean

end ChargedPlacedMean

section ChargedTrace

private def chargedTraceMaterial
    {book₀ : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
    (fields:=fields) j₀ basis₀ chart met stdX (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
  {anchors₀ : book₀.Anchors δ₁ δpos δsmall}
  {i : L} {xm : M} {a : ℝ}
  {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
    (nativeRadialBodies (ordinaryBody i)) a xm}
  (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors₀ R true)
  (j : Fin R.packet.count)
  (t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j)) :
    OrdinaryRecursionMaterial R.normal (chargedKernelGraph R.packet) X :=
  chargedAngularMaterial R.packet j t (trace.basis_eq (anchors:=anchors₀))
    (fun z hz => trace.sheet_kernel_dimension (anchors:=anchors₀) j z hz t)

private theorem chargedTraceMaterial_history
    {book₀ : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
    (fields:=fields) j₀ basis₀ chart met stdX (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
  {anchors₀ : book₀.Anchors δ₁ δpos δsmall}
  {i : L} {xm : M} {a : ℝ}
  {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
    (nativeRadialBodies (ordinaryBody i)) a xm}
  (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors₀ R true)
  (j : Fin R.packet.count)
  (t : nativeRadialBodies (ordinaryBody i) (R.packet.sheet j) (R.packet.arity j))
    (c : X) (hc : c ∈ R.packet.window) :
    ChargedAngularHistory (chargedTraceMaterial trace j t) (chargedKernelBasis R.packet)
      (fun z => R.packet.fieldRatio j z t) c :=
  chargedAngularMaterial_history R.packet j t (trace.basis_eq (anchors:=anchors₀))
    (fun z hz => trace.sheet_kernel_dimension (anchors:=anchors₀) j z hz t) c hc

/-- A registered sheet, at an actual lattice center, uses the width of
its admitted band and the mask of its own partition. The rate test refers
to the original draw. Prices apply on a compact part of one fixed pivot. -/
theorem ReachedGaussianPartition.charged_registered_sheet_return
    {book₀ : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met stdX (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
    {anchors₀ : book₀.Anchors δ₁ δpos δsmall} {radius : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=qFrame) (Hh:=momentCore (owner xm)) site (owner xm) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner xm))) (nativeRadialBodies (ordinaryBody (owner xm))) radius xm)
    (E₀ : ReachedGaussianPartition R) (kept : E₀.width = fun x => (R x).radius/2)
    (i : ↥E₀.labels) (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors₀ (R i.val) true)
    (imm : ∀ z ∈ (R i.val).normal.domain, Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z))
    (j : Fin (R i.val).packet.count) (θ₀ : (R i.val).packet.commonBody)
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S) (order s J : ℕ)
    (a l : Fin n) (ε₀ : ℝ) (pos₀ : 0 < ε₀) :
    let D₀ := R i.val
    let P₀ := D₀.packet
    let N₀ := D₀.normal
    let t := P₀.key j θ₀
    let T := chargedTraceMaterial (parameter:=parameter) (book₀:=book₀) (anchors₀:=anchors₀) trace j t
    let basis := chargedKernelBasis P₀
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    ∀ {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
      (W : T.ImageWindow basis probe cols) (K : Set X), IsCompact K → K ⊆ W.parameters →
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    ∃ η : X → ℝ, ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
      (h : ℝ) (hp : 0 < h) (x : ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      E₀.admitsBand R order par x h i j →
      ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
      let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let ρ₀ := h^par.β
      let b := 33*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step : {v:ℝ // 0<v} := ⟨(d:ℝ)*ρ₀,mul_pos d.property (Real.rpow_pos_of_pos hp _)⟩
      ∀ k : E₀.chargedGridIndex R i step,
      let z := physicalLatticeSite (step:ℝ) k.2.val
      z ∈ K → Endpoint.SpectralSeparated (P₀.fieldRatio j z t) ε₀ →
      ∃ hz : z ∈ T.domain, ∃ B : PositiveForwardMaterial site (owner i.val) N₀.stress site.σ
        (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.frame
        (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (T.hessian z)
        (T.sample z hz).2.2.1 (T.sample z hz).2.2.2.2.1 (T.frequency z)
        (T.history basis probe cols s z hz) D₀.ground.cut η ρ₀ z d,
      B.placed.center = z ∧ B.placed.width = d ∧
      B.placed.frequency = (((E₀.gaussian R order i).menu j).mark θ₀ ((d:ℝ),z)).frequency ∧
      ∀ w : X, ‖ρ₀ • w‖ < 1 →
        let ξ := (d:ℝ)/b
        let model := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(z,b)),z) : (ℝ × (X × ℝ)) × X),w) (ξ • (((1,0),b • w),0)) 0
        ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v model‖ ≤
          (mask (z + (d:ℝ) • w))^2 * (fee * ξ^(J+1) * Real.exp (-c * ‖w‖^2)) := by
  intro D₀ P₀ N₀ t T basis mask u v rank probe cols W K ck ki E₁
  let G := E₀.gaussian R order i
  let A := materialCutoffBound G j
  have live : Metric.closedBall D₀.center (7*D₀.radius/8) ⊆ D₀.active :=
    Metric.closedBall_subset_ball (by linarith only [D₀.positive])
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have charts : site.chart (owner i.val) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  have reg : ContDiffOn ℝ ∞
      (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.domain :=
    ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas charts)).contDiffOn).mono N₀.inside
  have smooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  obtain ⟨η,c,hc,fee,nn,read⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    P₀.inDomain (chargedKernelBalance P₀) reg imm site (owner i.val) nz K ck ki D₀.center D₀.radius
    (live.trans (D₀.subset.trans P₀.inDomain)) (fun _ hx => D₀.source (subset_closure (live hx)))
    D₀.ground.cut D₀.ground.smoothCut D₀.ground.compactCut D₀.ground.unitCut
    A (materialCutoffBound_one G j) (materialCutoffBound_support G j) ε₀ pos₀ s J a l
  refine ⟨η,c,hc,fee,nn,?_⟩
  intro stage par h hp x band admission det row d ρ₀ b step k z hz separated
  have native : (d:ℝ)/ρ₀ = h^(x/2-par.β) := par.growing_radius_identity hp
  have width : E₀.width i.val = D₀.radius/2 := congrFun kept i.val
  have flight : (d:ℝ)/ρ₀*A ≤ D₀.radius/4 := by
    rw [native]
    apply admission.2.2.2.trans
    rw [width]
    exact (by ring : D₀.radius/2/2 = D₀.radius/4).le
  have center : z ∈ Metric.closedBall D₀.center (D₀.radius/2) := by
    rw [← width]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp k.2.property
  have sep : h^par.detLoss ≤ (det:ℝ)*(h^par.detLoss/(det:ℝ)) := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ det.property.ne').symm.le
  have within := row.2 _ x sep band
  have hit := W.inside (ki hz)
  have rate : P₀.fieldRatio j z t = T.originalRate z := by
    unfold OrdinaryRecursionMaterial.originalRate
    rw [← trace.basis_eq (anchors:=anchors₀) (q:=parameter)] <;> rfl
  have good : Endpoint.SpectralSeparated (T.originalRate z) ε₀ := rate ▸ separated
  obtain ⟨B,paid⟩ := read z hz hit good center b ⟨within.1,within.2.1⟩ d within.2.2.1 ρ₀
    (Real.rpow_pos_of_pos hp _) flight
  have active : z ∈ D₀.active := Metric.closedBall_subset_ball (half_lt_self D₀.positive) center
  refine ⟨hit,B,B.center,B.width,B.frequency.trans ?_,paid mask smooth⟩
  change T.frequency z = D₀.ground.gate z • T.frequency z
  rw [(D₀.ground.plateau z (subset_closure active)).eq_of_nhds,one_smul]

#print axioms ReachedGaussianPartition.charged_registered_sheet_return

/-- Uniform constants on a compact body. Different members of its finite
cover may carry different witnesses for the predicate. -/
private theorem charged_compact_prices {V : Type*} [MetricSpace V]
    (B : Set V) (ck : IsCompact B) (Q : V → ℝ → ℝ → Prop)
    (cover : ∀ y ∈ B, ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ z ∈ Metric.closedBall y r, ∀ c₀ ≤ c, ∀ C₀ ≥ C, Q z c₀ C₀) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ z ∈ B, Q z c C := by
  classical
  choose r pos c decay cost nn data using fun y : ↥B => cover y.val y.property
  let balls := fun y : ↥B => Metric.ball y.val (r y)
  have all : B ⊆ ⋃ y : ↥B, balls y :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (pos ⟨z,hz⟩)⟩
  obtain ⟨cells,hit⟩ := ck.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) all
  have extrema (I : Finset ↥B) : ∃ u > (0:ℝ), ∃ U ≥ (0:ℝ), ∀ y ∈ I, u ≤ c y ∧ cost y ≤ U := by
    induction I using Finset.induction_on with
    | empty => exact ⟨1,one_pos,0,le_rfl,by simp⟩
    | @insert y I _ ih =>
      obtain ⟨u,hu,U,hU,paid⟩ := ih
      refine ⟨min (c y) u,lt_min (decay y) hu,max (cost y) U,hU.trans (le_max_right _ _),?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | old
      · exact ⟨min_le_left _ _,le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans (paid z old).1,(paid z old).2.trans (le_max_right _ _)⟩
  obtain ⟨u,hu,U,hU,paid⟩ := extrema cells
  refine ⟨u,hu,U,hU,?_⟩
  intro z hz
  obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (hit hz)
  exact data y z (Metric.ball_subset_closedBall near) u (paid y hy).1 U (paid y hy).2

private theorem charged_widen_gaussian {c c₀ C C₀ t : ℝ} (scale : 0 ≤ t) (nn : 0 ≤ C)
    (decay : c₀ ≤ c) (price : C ≤ C₀) (J : ℕ) (mask w : ℝ) :
    mask^2 * (C * t^(J+1) * Real.exp (-c * w^2)) ≤
      mask^2 * (C₀ * t^(J+1) * Real.exp (-c₀ * w^2)) := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right price (pow_nonneg scale _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg decay) (sq_nonneg _)))
    (Real.exp_pos _).le (mul_nonneg (nn.trans price) (pow_nonneg scale _))

/-- At fixed sheet, angular draw, order and rate margin, the entire
half-radius ball is priced before the grid is chosen. Each actual
lattice center has its own section of the ordinary image, with a
window containing that point. The two positive-width positions
use precisely the same section as the comparison polynomial. -/
theorem ReachedGaussianPartition.charged_registered_grid_return
    {book₀ : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met stdX (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
    {anchors₀ : book₀.Anchors δ₁ δpos δsmall} {radius : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=qFrame) (Hh:=momentCore (owner xm)) site (owner xm) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner xm))) (nativeRadialBodies (ordinaryBody (owner xm))) radius xm)
    (E₀ : ReachedGaussianPartition R) (kept : E₀.width = fun x => (R x).radius/2)
    (i : ↥E₀.labels) (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors₀ (R i.val) true)
    (imm : ∀ z ∈ (R i.val).normal.domain, Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z))
    (j : Fin (R i.val).packet.count) (θ₀ : (R i.val).packet.commonBody)
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S) (order s J : ℕ)
    (a l : Fin n) (ε₀ : ℝ) (pos₀ : 0 < ε₀) :
    let D₀ := R i.val
    let P₀ := D₀.packet
    let N₀ := D₀.normal
    let t := P₀.key j θ₀
    let T := chargedTraceMaterial (parameter:=parameter) (book₀:=book₀) (anchors₀:=anchors₀) trace j t
    let basis := chargedKernelBasis P₀
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let Receipt := fun (z : X) (d : {v:ℝ // 0<v}) (ρ₀ b c fee : ℝ) =>
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      ({z} : Set X) ⊆ W.parameters ∧
      let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
      ∃ η : X → ℝ,
      ∃ hz : z ∈ T.domain, ∃ B : PositiveForwardMaterial site (owner i.val) N₀.stress site.σ
        (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.frame
        (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (T.hessian z)
        (T.sample z hz).2.2.1 (T.sample z hz).2.2.2.2.1 (T.frequency z)
        (T.history basis probe cols s z hz) D₀.ground.cut η ρ₀ z d,
      B.placed.center = z ∧ B.placed.width = d ∧
      B.placed.frequency = (((E₀.gaussian R order i).menu j).mark θ₀ ((d:ℝ),z)).frequency ∧
      ∀ w : X, ‖ρ₀ • w‖ < 1 →
        let ξ := (d:ℝ)/b
        let model := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(z,b)),z) : (ℝ × (X × ℝ)) × X),w) (ξ • (((1,0),b • w),0)) 0
        ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v model‖ ≤
          (mask (z + (d:ℝ) • w))^2 * (fee * ξ^(J+1) * Real.exp (-c * ‖w‖^2))
    ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
      (h : ℝ) (hp : 0 < h) (x : ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      E₀.admitsBand R order par x h i j →
      ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
      let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let ρ₀ := h^par.β
      let b := 33*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step : {v:ℝ // 0<v} := ⟨(d:ℝ)*ρ₀,mul_pos d.property (Real.rpow_pos_of_pos hp _)⟩
      ∀ k : E₀.chargedGridIndex R i step,
      let z := physicalLatticeSite (step:ℝ) k.2.val
      Endpoint.SpectralSeparated (P₀.fieldRatio j z t) ε₀ → Receipt z d ρ₀ b c fee := by
  intro D₀ P₀ N₀ t T basis mask u v Receipt
  let body := Metric.closedBall D₀.center (D₀.radius/2)
  have inside : body ⊆ T.domain :=
    (Metric.closedBall_subset_ball (half_lt_self D₀.positive)).trans D₀.subset
  let Q := fun (y : X) (c fee : ℝ) =>
    ∀ (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
      (h : ℝ) (hp : 0 < h) (x : ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      E₀.admitsBand R order par x h i j →
      ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
      let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let ρ₀ := h^par.β
      let b := 33*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step : {v:ℝ // 0<v} := ⟨(d:ℝ)*ρ₀,mul_pos d.property (Real.rpow_pos_of_pos hp _)⟩
      ∀ k : E₀.chargedGridIndex R i step,
      let z := physicalLatticeSite (step:ℝ) k.2.val
      z = y → Endpoint.SpectralSeparated (P₀.fieldRatio j z t) ε₀ → Receipt z d ρ₀ b c fee
  have cover : ∀ y ∈ body, ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ z ∈ Metric.closedBall y r, ∀ c₀ ≤ c, ∀ C₀ ≥ C, Q z c₀ C₀ := by
    intro y hy
    obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis P₀.inDomain
      (chargedKernelBalance P₀) y (inside hy)
    obtain ⟨s₀,pos,near⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
    let K := Metric.closedBall y (s₀/2)
    have small : K ⊆ W.parameters := (Metric.closedBall_subset_ball (half_lt_self pos)).trans near
    obtain ⟨η,c,hc,fee,nn,price⟩ :=
      ReachedGaussianPartition.charged_registered_sheet_return (parameter:=parameter)
        (book₀:=book₀) (anchors₀:=anchors₀) R E₀ kept i trace imm j θ₀ tensorBasis order s J a l
        ε₀ pos₀ W K (isCompact_closedBall _ _) small
    refine ⟨s₀/2,half_pos pos,c,hc,fee,nn,?_⟩
    intro y₀ hy₀ c₀ less C₀ more stage par h hp x band admission det row d ρ₀ b step k z eq sep
    have hk : z ∈ K := by rw [eq]; exact hy₀
    obtain ⟨hz,B,center,width,freq,paid⟩ := price stage par h hp x band admission det row k hk sep
    refine ⟨_,probe,cols,W,singleton_subset_iff.mpr (small hk),η,hz,B,center,width,freq,?_⟩
    intro w hw
    have hb : 0 < b := by dsimp only [b]; positivity
    exact (paid w hw).trans (charged_widen_gaussian (div_pos d.property hb).le nn less more
      J (mask (z + (d:ℝ) • w)) ‖w‖)
  obtain ⟨c,hc,fee,nn,pay⟩ := charged_compact_prices body (isCompact_closedBall _ _) Q cover
  refine ⟨c,hc,fee,nn,?_⟩
  intro stage par h hp x band admission det row d ρ₀ b step k z sep
  have width : E₀.width i.val = D₀.radius/2 := congrFun kept i.val
  have center : z ∈ body := by
    dsimp only [body]
    rw [← width]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp k.2.property
  exact pay z center stage par h hp x band admission det row k rfl sep

#print axioms ReachedGaussianPartition.charged_registered_grid_return

section ChargedJointWindows

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

include sub balance hG imm in
/-- The image section can depend on the point of the compact parameter
body. The constants are chosen before the point, the ratio and the mask. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_compact_placed_return
    {ι : Type*} [Fintype ι] (base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M) (i : ι)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ T.domain)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base i)
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s J : ℕ) (a l : Fin n) :
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let Q := fun (p : Z) (c C : ℝ) =>
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      p ∈ W.parameters ∧
      let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
      ∃ η : X → ℝ, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
        T.center p ∈ Metric.closedBall y₀ (r/2) →
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
      ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
      ∃ B : PositiveForwardMaterial base i N.stress σ (F ∘ (e.symm : X → M))
        N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
        (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
        (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
      ∀ (mask : X → ℝ), ContDiff ℝ ∞ mask → ∀ w : X, ‖ρ • w‖ < 1 →
        let z := T.center p
        let x := z + (d:ℝ) • w
        let t := (d:ℝ)/b
        let approx := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
        ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v approx‖ ≤
          (mask x)^2 * (C * t^(J+1) * Real.exp (-c * ‖w‖^2))
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ K, Q p c C := by
  intro u v Q
  apply charged_compact_prices K ck Q
  intro p pk
  obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis sub balance p (ki pk)
  obtain ⟨d₀,dp,near⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
  let K₁ := Metric.closedBall p (d₀/2)
  have inside : K₁ ⊆ W.parameters := (Metric.closedBall_subset_ball (half_lt_self dp)).trans near
  obtain ⟨η,c,hc,C,nn,read⟩ := Endpoint.charged_placed_history_return T basis W tensorBasis
    sub balance hG imm base i nz K₁ (isCompact_closedBall _ _) inside y₀ r room source
    χ sc cc unit A one bound ε positive s J a l
  refine ⟨d₀/2,half_pos dp,c,hc,C,nn,?_⟩
  intro p₁ hk c₀ decay C₀ price
  refine ⟨_,probe,cols,W,inside hk,η,?_⟩
  intro hp sep center b hb d db ρ rp flight
  obtain ⟨B,paid⟩ := read p₁ hk hp sep center b hb d db ρ rp flight
  refine ⟨B,?_⟩
  intro mask smooth w inner
  exact (paid mask smooth w inner).trans (charged_widen_gaussian (div_pos d.property hb.1).le
    nn decay price J (mask (T.center p₁ + (d:ℝ) • w)) ‖w‖)

#print axioms CriticalEmbedding.Endpoint.charged_compact_placed_return

end ChargedJointWindows

section ChargedAngleKeys

open CriticalEmbedding.Coefficients.Continuation

/-- Smooth parameterization of a closed sampling body. Only the map
into the body is differentiated. Its continuous right inverse is
used to keep the actual samples in a compact parameter set. -/
private structure ChargedSmoothKeys {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set V) where
  key : V → V
  lift : V → V
  smooth : ContDiff ℝ ∞ key
  continuous : Continuous lift
  inside : ∀ t, key t ∈ K
  read : ∀ t ∈ K, key (lift t) = t

private def chargedKeys_interval : ChargedSmoothKeys nativeRadialInterval where
  key := fun t => Real.sin t / 2
  lift := fun t => Real.arcsin (2*t)
  smooth := by fun_prop
  continuous := Real.continuous_arcsin.comp (continuous_const.mul continuous_id)
  inside := by
    intro t
    have h := abs_le.mp (Real.abs_sin_le_one t)
    change -(1/2:ℝ) ≤ Real.sin t / 2 ∧ Real.sin t / 2 ≤ 1/2
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  read := by
    intro t ht
    change -(1/2:ℝ) ≤ t ∧ t ≤ 1/2 at ht
    have low : -1 ≤ 2*t := by linarith only [ht.1]
    have high : 2*t ≤ 1 := by linarith only [ht.2]
    change Real.sin (Real.arcsin (2*t)) / 2 = t
    rw [Real.sin_arcsin low high]
    ring

private def chargedKeys_line : ChargedSmoothKeys (Metric.closedBall (0:ℝ) 1) where
  key := Real.sin
  lift := Real.arcsin
  smooth := by fun_prop
  continuous := Real.continuous_arcsin
  inside := fun t => by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact Real.abs_sin_le_one t
  read := fun t ht => by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at ht
    exact Real.sin_arcsin ht.1 ht.2

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

private def chargedKeys_prod {K : Set V} {L : Set U} (A : ChargedSmoothKeys K)
    (B : ChargedSmoothKeys L) : ChargedSmoothKeys (K ×ˢ L) where
  key := fun p => (A.key p.1,B.key p.2)
  lift := fun p => (A.lift p.1,B.lift p.2)
  smooth := (A.smooth.comp contDiff_fst).prodMk (B.smooth.comp contDiff_snd)
  continuous := (A.continuous.comp continuous_fst).prodMk (B.continuous.comp continuous_snd)
  inside := fun p => ⟨A.inside p.1,B.inside p.2⟩
  read := fun p hp => Prod.ext (A.read p.1 hp.1) (B.read p.2 hp.2)

private def chargedKeys_ball_prod (A : ChargedSmoothKeys (Metric.closedBall (0:V) 1))
    (B : ChargedSmoothKeys (Metric.closedBall (0:U) 1)) :
    ChargedSmoothKeys (Metric.closedBall (0:V × U) 1) := by
  have eq : Metric.closedBall (0:V × U) 1 =
      Metric.closedBall (0:V) 1 ×ˢ Metric.closedBall (0:U) 1 := by
    ext p
    simp only [mem_prod,Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  rw [eq]
  exact chargedKeys_prod A B

private def chargedKeys_ball_pi (I : Type*) [Fintype I]
    (A : ChargedSmoothKeys (Metric.closedBall (0:V) 1)) :
    ChargedSmoothKeys (Metric.closedBall (0:I → V) 1) where
  key := fun f i => A.key (f i)
  lift := fun f i => A.lift (f i)
  smooth := contDiff_pi.mpr fun i =>
    A.smooth.comp (contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : (I → V) → I → V)) i)
  continuous := continuous_pi fun i => A.continuous.comp (continuous_apply i)
  inside := by
    intro f
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => by simpa only [Metric.mem_closedBall,dist_zero_right] using A.inside (f i)
  read := by
    intro f hf
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at hf
    exact funext fun i => A.read (f i) (by rw [Metric.mem_closedBall,dist_zero_right]; exact hf i)

private def chargedKeys_preimage {K : Set V} (e : U ≃L[ℝ] V) (A : ChargedSmoothKeys K) :
    ChargedSmoothKeys (e ⁻¹' K) where
  key := fun p => e.symm (A.key (e p))
  lift := fun p => e.symm (A.lift (e p))
  smooth := e.symm.contDiff.comp (A.smooth.comp e.contDiff)
  continuous := e.symm.continuous.comp (A.continuous.comp e.continuous)
  inside := fun t => by
    change e (e.symm (A.key (e t))) ∈ K
    rw [e.apply_symm_apply]
    exact A.inside _
  read := fun t ht => by
    rw [e.apply_symm_apply,A.read (e t) ht,e.symm_apply_apply]

private def chargedKeys_block (a b : ℕ) : ChargedSmoothKeys (Metric.closedBall (0:RectBlock a b) 1) :=
  chargedKeys_ball_pi (Fin a) (chargedKeys_ball_pi (Fin b) chargedKeys_line)

private def chargedKeys_unit (k : ℕ) : ChargedSmoothKeys (nativeSamplingUnitBall k) :=
  chargedKeys_ball_prod
    (chargedKeys_ball_prod (chargedKeys_block (96-2) (96-2))
      (chargedKeys_ball_prod (chargedKeys_block (96-2) 2) (chargedKeys_block 2 (96-2))))
    (chargedKeys_ball_pi (Fin k) chargedKeys_line)

private def chargedRadialKeys {H : Type*} (label : H) (k : ℕ) :
    ChargedSmoothKeys (nativeRadialBodies (fun (_ : H) a => nativeSamplingUnitBall a) label k) := by
  cases k with
  | zero => exact chargedKeys_unit 0
  | succ a =>
    exact chargedKeys_preimage (nativeRadialSourceSplit a)
      (chargedKeys_prod (chargedKeys_unit a) chargedKeys_interval)

/-- Pull back one sheet to an open product in the original center
and an auxiliary angular parameter. Even at the boundary the key maps
back into the original compact body, where the trace gives corank two. -/
private def chargedJointMaterial (j : Fin P.count)
    (D : ChargedSmoothKeys (body (P.sheet j) (P.arity j)))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window, ∀ t : body (P.sheet j) (P.arity j),
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2) :
    OrdinaryRecursionMaterial N (chargedKernelGraph P) (X × NativeMarkSource 96 (P.arity j)) := by
  let Z := NativeMarkSource 96 (P.arity j)
  let fresh := P.original j
  let Ω := P.window ×ˢ (univ : Set Z)
  let Φ := fun p : X × Z => (p.1,fresh.offset p.1 + P.samplingRadius • D.key p.2)
  have centers : MapsTo Prod.fst Ω P.window := fun _ hp => hp.1
  have off : ContDiffOn ℝ ∞ (fun p : X × Z => fresh.offset p.1) Ω :=
    fresh.offsetSmooth.comp contDiffOn_fst centers
  have keys : ContDiffOn ℝ ∞ (fun p : X × Z => D.key p.2) Ω :=
    (D.smooth.comp contDiff_snd).contDiffOn
  have smooth : ContDiffOn ℝ ∞ Φ Ω :=
    contDiffOn_fst.prodMk (off.add (keys.const_smul P.samplingRadius))
  have inside : MapsTo Φ Ω fresh.angular.guard := fun p hp =>
    fresh.inside p.1 hp.1 ⟨D.key p.2,D.inside p.2⟩
  exact {
    domain := Ω
    opened := P.openWindow.prod isOpen_univ
    center := Prod.fst
    frequency := fresh.frequency ∘ Φ
    rightMark := fresh.angular.right ∘ Φ
    leftMark := fresh.angular.left ∘ Φ
    hessian := fresh.angular.hessian ∘ Φ
    center_inside := fun _ hp => hp.1
    center_smooth := contDiffOn_fst
    frequency_smooth := fresh.angular.face.comp smooth inside
    right_smooth := fun i => (fresh.angular.smoothRight i).comp smooth inside
    left_smooth := fun i => (fresh.angular.smoothLeft i).comp smooth inside
    hessian_smooth := fun i l =>
      (contDiffOn_pi.mp (contDiffOn_pi.mp fresh.angular.smoothHessian i) l).comp smooth inside
    sample := by
      intro p hp
      rw [← standard]
      exact fresh.angular.physical (Φ p) (inside hp)
    ordinary := fun p hp => ordinary p.1 hp.1 ⟨D.key p.2,D.inside p.2⟩ }

/-- Reading the compact lift gives the same four entries as the
single-angle material on the original sheet. -/
private theorem chargedJointMaterial_read (j : Fin P.count)
    (D : ChargedSmoothKeys (body (P.sheet j) (P.arity j)))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window, ∀ t : body (P.sheet j) (P.arity j),
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2)
    (z : X) (t : body (P.sheet j) (P.arity j)) :
    let T := chargedJointMaterial P j D standard ordinary
    let S₀ := chargedAngularMaterial P j t standard (fun y hy => ordinary y hy t)
    let p := (z,D.lift t.val)
    T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
      T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
      T.originalRate p = P.fieldRatio j z t := by
  intro T S₀ p
  let fresh := P.original j
  have eq : (z,fresh.offset z + P.samplingRadius • D.key (D.lift t.val)) =
      (z,fresh.offset z + P.samplingRadius • t.val) := by rw [D.read t.val t.property]
  have freq : T.frequency p = S₀.frequency z := congrArg fresh.frequency eq
  have hess : T.hessian p = S₀.hessian z := congrArg fresh.angular.hessian eq
  have right : T.rightMark p = S₀.rightMark z := congrArg fresh.angular.right eq
  have left : T.leftMark p = S₀.leftMark z := congrArg fresh.angular.left eq
  refine ⟨freq,hess,right,left,?_⟩
  unfold OrdinaryRecursionMaterial.originalRate
  rw [freq,hess,right,left,← standard] <;> rfl

/-- The compact parameters combine actual centers and all angular draws
of one registered sheet. They include the boundary of the lifted support.
Both columns, the Hessian, the ratio and the frequency are read at the
original draw. The chart only covers those data and changes no law. -/
theorem ReachedGaussianPartition.charged_registered_angles_return
    {book₀ : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met stdX (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
    {anchors₀ : book₀.Anchors δ₁ δpos δsmall} {radius : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=qFrame) (Hh:=momentCore (owner xm)) site (owner xm) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner xm))) (nativeRadialBodies (ordinaryBody (owner xm))) radius xm)
    (E₀ : ReachedGaussianPartition R) (kept : E₀.width = fun x => (R x).radius/2)
    (i : ↥E₀.labels) (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors₀ (R i.val) true)
    (imm : ∀ z ∈ (R i.val).normal.domain, Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z))
    (j : Fin (R i.val).packet.count)
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S) (order s J : ℕ)
    (a l : Fin n) (ε₀ : ℝ) (pos₀ : 0 < ε₀) :
    let D₀ := R i.val
    let P₀ := D₀.packet
    let N₀ := D₀.normal
    let basis := chargedKernelBasis P₀
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let D := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
    let T := chargedJointMaterial P₀ j D (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
      (fun z hz t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j z hz t)
    ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
      (h : ℝ) (hp : 0 < h) (x : ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      E₀.admitsBand R order par x h i j →
      ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
      let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let ρ₀ := h^par.β
      let b := 33*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step : {v:ℝ // 0<v} := ⟨(d:ℝ)*ρ₀,mul_pos d.property (Real.rpow_pos_of_pos hp _)⟩
      ∀ k : E₀.chargedGridIndex R i step,
      let z := physicalLatticeSite (step:ℝ) k.2.val
      ∀ θ₀ : P₀.commonBody, let t := P₀.key j θ₀
      let S₀ := chargedTraceMaterial (parameter:=parameter) (book₀:=book₀) (anchors₀:=anchors₀) trace j t
      let p := (z,D.lift t.val)
      Endpoint.SpectralSeparated (P₀.fieldRatio j z t) ε₀ →
      T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
      T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
      T.originalRate p = P₀.fieldRatio j z t ∧
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      p ∈ W.parameters ∧
      let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
      ∃ η : X → ℝ,
      ∃ hz : p ∈ T.domain, ∃ B : PositiveForwardMaterial site (owner i.val) N₀.stress site.σ
        (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.frame
        (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (T.hessian p)
        (T.sample p hz).2.2.1 (T.sample p hz).2.2.2.2.1 (T.frequency p)
        (T.history basis probe cols s p hz) D₀.ground.cut η ρ₀ z d,
      B.placed.center = z ∧ B.placed.width = d ∧
      B.placed.frequency = (((E₀.gaussian R order i).menu j).mark θ₀ ((d:ℝ),z)).frequency ∧
      ∀ w : X, ‖ρ₀ • w‖ < 1 →
        let ξ := (d:ℝ)/b
        let model := frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(p,b)),z) : (ℝ × ((X × NativeMarkSource 96 (P₀.arity j)) × ℝ)) × X),w) (ξ • (((1,0),b • w),0)) 0
        ‖chargedMaskedGram B.placed mask w u v - chargedMaskedModel B.placed mask w u v model‖ ≤
          (mask (z + (d:ℝ) • w))^2 * (fee * ξ^(J+1) * Real.exp (-c * ‖w‖^2)) := by
  intro D₀ P₀ N₀ basis mask u v D T
  let supports := nativeRadialBodies (ordinaryBody (owner i.val)) (P₀.sheet j) (P₀.arity j)
  have cp : IsCompact supports := D₀.compact j
  let K := Metric.closedBall D₀.center (D₀.radius/2) ×ˢ (D.lift '' supports)
  have ck : IsCompact K := (isCompact_closedBall _ _).prod (cp.image D.continuous)
  have ki : K ⊆ T.domain := fun p hp =>
    ⟨D₀.subset (Metric.closedBall_subset_ball (half_lt_self D₀.positive) hp.1),mem_univ _⟩
  let G := E₀.gaussian R order i
  let A := materialCutoffBound G j
  have live : Metric.closedBall D₀.center (7*D₀.radius/8) ⊆ D₀.active :=
    Metric.closedBall_subset_ball (by linarith only [D₀.positive])
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have charts : site.chart (owner i.val) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  have reg : ContDiffOn ℝ ∞
      (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.domain :=
    ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas charts)).contDiffOn).mono N₀.inside
  have smooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  obtain ⟨c,hc,fee,nn,read⟩ := Endpoint.charged_compact_placed_return T basis tensorBasis
    P₀.inDomain (chargedKernelBalance P₀) reg imm site (owner i.val) nz K ck ki D₀.center D₀.radius
    (live.trans (D₀.subset.trans P₀.inDomain)) (fun _ hx => D₀.source (subset_closure (live hx)))
    D₀.ground.cut D₀.ground.smoothCut D₀.ground.compactCut D₀.ground.unitCut
    A (materialCutoffBound_one G j) (materialCutoffBound_support G j) ε₀ pos₀ s J a l
  refine ⟨c,hc,fee,nn,?_⟩
  intro stage par h hp x band admission det row d ρ₀ b step k z θ₀ t S₀ p separated
  have native : (d:ℝ)/ρ₀ = h^(x/2-par.β) := par.growing_radius_identity hp
  have width : E₀.width i.val = D₀.radius/2 := congrFun kept i.val
  have flight : (d:ℝ)/ρ₀*A ≤ D₀.radius/4 := by
    rw [native]
    apply admission.2.2.2.trans
    rw [width]
    exact (by ring : D₀.radius/2/2 = D₀.radius/4).le
  have center : z ∈ Metric.closedBall D₀.center (D₀.radius/2) := by
    rw [← width]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp k.2.property
  have sep : h^par.detLoss ≤ (det:ℝ)*(h^par.detLoss/(det:ℝ)) := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ det.property.ne').symm.le
  have within := row.2 _ x sep band
  have pk : p ∈ K := ⟨center,t.val,t.property,rfl⟩
  have same : T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
      T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
      T.originalRate p = P₀.fieldRatio j z t :=
    chargedJointMaterial_read P₀ j D (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
      (fun y hy t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j y hy t) z t
  obtain ⟨freq,hess,right,left,rate⟩ := same
  have good : Endpoint.SpectralSeparated (T.originalRate p) ε₀ := by rw [rate]; exact separated
  obtain ⟨rank,probe,cols,W,hit,η,price⟩ := read p pk
  have hz := W.inside hit
  obtain ⟨B,paid⟩ := price hz good center b ⟨within.1,within.2.1⟩ d within.2.2.1 ρ₀
    (Real.rpow_pos_of_pos hp _) flight
  have active : z ∈ D₀.active := Metric.closedBall_subset_ball (half_lt_self D₀.positive) center
  refine ⟨freq,hess,right,left,rate,rank,probe,cols,W,hit,η,hz,B,B.center,B.width,
    B.frequency.trans (freq.trans ?_),paid mask smooth⟩
  change S₀.frequency z = D₀.ground.gate z • S₀.frequency z
  rw [(D₀.ground.plateau z (subset_closure active)).eq_of_nhds,one_smul]

#print axioms ReachedGaussianPartition.charged_registered_angles_return

end ChargedAngleKeys
section ChargedJointWindows

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

include sub balance hG imm in
/-- The derivative price is uniform on a compact collection of marks,
even when their image sections are taken in different windows. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_compact_placed_jets
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {own : M → ι}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : ι → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ T.domain)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base (own i.val))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s m J : ℕ) (a l : Fin n) :
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let mask := materialChartPart (base.chart (own i.val)) (E₀.amplitude R i)
    let fee := materialNativeAmplitudePrice base.atlas ⟨base.window,base.closed,base.inside⟩ m
    let Q := fun (p : Z) (c C : ℝ) =>
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      p ∈ W.parameters ∧
      let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
      ∃ η : X → ℝ, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
        T.center p ∈ Metric.closedBall y₀ (r/2) →
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
      ∀ ρ : ℝ, 0 < ρ → (d:ℝ)/ρ*A ≤ r/4 →
      ∃ B : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
        N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
        (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
        (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
      ∀ ell : {s:ℝ // 0<s}, (d:ℝ) ≤ ell → E₀.PhysicalBumps R ell → (base.scale:ℝ) ≤ 1 →
        let z := T.center p
        let t := (d:ℝ)/b
        let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
        let err := fun w : X => chargedMaskedGram B.placed mask w u v -
          chargedMaskedModel B.placed mask w u v (approx w)
        let Q := {w : X | ‖ρ • w‖ < 1}
        ∀ w ∈ Q, ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {w} err
          ((2:ℝ)^m*fee*((2:ℝ)^m*fee*(C*t^(J+1)*Real.exp (-c*‖w‖^2))))
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ K, Q p c C := by
  intro u v mask fee Q
  apply charged_compact_prices K ck Q
  intro p pk
  obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis sub balance p (ki pk)
  obtain ⟨d₀,dp,nearby⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
  let K₁ := Metric.closedBall p (d₀/2)
  have inside : K₁ ⊆ W.parameters := (Metric.closedBall_subset_ball (half_lt_self dp)).trans nearby
  obtain ⟨η,c,hc,C,nn,read⟩ := Endpoint.charged_placed_history_jets T basis W tensorBasis
    sub balance hG imm R E₀ i nz K₁ (isCompact_closedBall _ _) inside y₀ r room source
    χ sc cc unit A one bound ε positive s m J a l
  refine ⟨d₀/2,half_pos dp,c,hc,C,nn,?_⟩
  intro p₁ hk c₀ decay C₀ price
  refine ⟨_,probe,cols,W,inside hk,η,?_⟩
  intro hp sep center b hb d db ρ rp flight
  obtain ⟨B,paid⟩ := read p₁ hk hp sep center b hb d db ρ rp flight
  refine ⟨B,?_⟩
  intro ell within bumps small z t approx err Q₀ w hw
  apply (paid ell within bumps small w hw).increase
  have widened := charged_widen_gaussian (div_pos d.property hb.1).le nn decay price J
    ((2:ℝ)^m*fee) ‖w‖
  simpa only [sq,mul_assoc] using widened

#print axioms CriticalEmbedding.Endpoint.charged_compact_placed_jets

end ChargedJointWindows

section ChargedAngleJets

open CriticalEmbedding.Coefficients.Continuation

/-- Simultaneous offset derivatives at the actual angular samples and
physical lattice centers retain one Taylor model through every order. -/
theorem ReachedGaussianPartition.charged_registered_angles_jets
    {book₀ : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met stdX (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
    {anchors₀ : book₀.Anchors δ₁ δpos δsmall} {radius : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=qFrame) (Hh:=momentCore (owner xm)) site (owner xm) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner xm))) (nativeRadialBodies (ordinaryBody (owner xm))) radius xm)
    (E₀ : ReachedGaussianPartition R) (kept : E₀.width = fun x => (R x).radius/2)
    (i : ↥E₀.labels) (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors₀ (R i.val) true)
    (imm : ∀ z ∈ (R i.val).normal.domain, Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z))
    (j : Fin (R i.val).packet.count)
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S) (order s m J : ℕ)
    (a l : Fin n) (ε₀ : ℝ) (pos₀ : 0 < ε₀) :
    let D₀ := R i.val
    let P₀ := D₀.packet
    let N₀ := D₀.normal
    let basis := chargedKernelBasis P₀
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let feeA := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ m
    let u := EuclideanSpace.basisFun (Fin n) ℝ a
    let v := EuclideanSpace.basisFun (Fin n) ℝ l
    let D := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
    let T := chargedJointMaterial P₀ j D (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
      (fun z hz t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j z hz t)
    ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
      (h : ℝ) (hp : 0 < h) (x : ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
      E₀.admitsBand R order par x h i j →
      ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
      let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let ρ₀ := h^par.β
      let b := 33*h^(blockExponent stage/2-blockExponent stage/640)/128
      let step : {v:ℝ // 0<v} := ⟨(d:ℝ)*ρ₀,mul_pos d.property (Real.rpow_pos_of_pos hp _)⟩
      ∀ k : E₀.chargedGridIndex R i step,
      let z := physicalLatticeSite (step:ℝ) k.2.val
      ∀ θ₀ : P₀.commonBody, let t := P₀.key j θ₀
      let S₀ := chargedTraceMaterial (parameter:=parameter) (book₀:=book₀) (anchors₀:=anchors₀) trace j t
      let p := (z,D.lift t.val)
      Endpoint.SpectralSeparated (P₀.fieldRatio j z t) ε₀ →
      T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
      T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
      T.originalRate p = P₀.fieldRatio j z t ∧
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      p ∈ W.parameters ∧
      let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
      ∃ η : X → ℝ,
      ∃ hz : p ∈ T.domain, ∃ B : PositiveForwardMaterial site (owner i.val) N₀.stress site.σ
        (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.frame
        (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (T.hessian p)
        (T.sample p hz).2.2.1 (T.sample p hz).2.2.2.2.1 (T.frequency p)
        (T.history basis probe cols s p hz) D₀.ground.cut η ρ₀ z d,
      B.placed.center = z ∧ B.placed.width = d ∧
      B.placed.frequency = (((E₀.gaussian R order i).menu j).mark θ₀ ((d:ℝ),z)).frequency ∧
      ∀ ell : {s:ℝ // 0<s}, (ell:ℝ) = b → E₀.PhysicalBumps R ell → (site.scale:ℝ) ≤ 1 →
        let ξ := (d:ℝ)/b
        let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(p,b)),z) : (ℝ × ((X × NativeMarkSource 96 (P₀.arity j)) × ℝ)) × X),w) (ξ • (((1,0),b • w),0)) 0
        let err := fun w : X => chargedMaskedGram B.placed mask w u v -
          chargedMaskedModel B.placed mask w u v (approx w)
        let Q := {w : X | ‖ρ₀ • w‖ < 1}
        ∀ w ∈ Q, ForcingJet m (⟨1,one_pos⟩ : {s:ℝ // 0<s}) Q {w} err
          ((2:ℝ)^m*feeA*((2:ℝ)^m*feeA*(fee*ξ^(J+1)*Real.exp (-c*‖w‖^2)))) := by
  intro D₀ P₀ N₀ basis mask feeA u v D T
  let supports := nativeRadialBodies (ordinaryBody (owner i.val)) (P₀.sheet j) (P₀.arity j)
  have cp : IsCompact supports := D₀.compact j
  let K := Metric.closedBall D₀.center (D₀.radius/2) ×ˢ (D.lift '' supports)
  have ck : IsCompact K := (isCompact_closedBall _ _).prod (cp.image D.continuous)
  have ki : K ⊆ T.domain := fun p hp =>
    ⟨D₀.subset (Metric.closedBall_subset_ball (half_lt_self D₀.positive) hp.1),mem_univ _⟩
  let G := E₀.gaussian R order i
  let A := materialCutoffBound G j
  have live : Metric.closedBall D₀.center (7*D₀.radius/8) ⊆ D₀.active :=
    Metric.closedBall_subset_ball (by linarith only [D₀.positive])
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have charts : site.chart (owner i.val) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  have reg : ContDiffOn ℝ ∞
      (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.domain :=
    ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas charts)).contDiffOn).mono N₀.inside
  obtain ⟨c,hc,fee,nn,read⟩ := Endpoint.charged_compact_placed_jets T basis tensorBasis
    P₀.inDomain (chargedKernelBalance P₀) reg imm R E₀ i nz K ck ki D₀.center D₀.radius
    (live.trans (D₀.subset.trans P₀.inDomain)) (fun _ hx => D₀.source (subset_closure (live hx)))
    D₀.ground.cut D₀.ground.smoothCut D₀.ground.compactCut D₀.ground.unitCut
    A (materialCutoffBound_one G j) (materialCutoffBound_support G j) ε₀ pos₀ s m J a l
  refine ⟨c,hc,fee,nn,?_⟩
  intro stage par h hp x band admission det row d ρ₀ b step k z θ₀ t S₀ p separated
  have native : (d:ℝ)/ρ₀ = h^(x/2-par.β) := par.growing_radius_identity hp
  have width : E₀.width i.val = D₀.radius/2 := congrFun kept i.val
  have flight : (d:ℝ)/ρ₀*A ≤ D₀.radius/4 := by
    rw [native]
    apply admission.2.2.2.trans
    rw [width]
    exact (by ring : D₀.radius/2/2 = D₀.radius/4).le
  have center : z ∈ Metric.closedBall D₀.center (D₀.radius/2) := by
    rw [← width]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp k.2.property
  have sep : h^par.detLoss ≤ (det:ℝ)*(h^par.detLoss/(det:ℝ)) := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ det.property.ne').symm.le
  have within := row.2 _ x sep band
  have pk : p ∈ K := ⟨center,t.val,t.property,rfl⟩
  have same : T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
      T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
      T.originalRate p = P₀.fieldRatio j z t :=
    chargedJointMaterial_read P₀ j D (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
      (fun y hy t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j y hy t) z t
  obtain ⟨freq,hess,right,left,rate⟩ := same
  have good : Endpoint.SpectralSeparated (T.originalRate p) ε₀ := by rw [rate]; exact separated
  obtain ⟨rank,probe,cols,W,hit,η,price⟩ := read p pk
  have hz := W.inside hit
  obtain ⟨B,paid⟩ := price hz good center b ⟨within.1,within.2.1⟩ d within.2.2.1 ρ₀
    (Real.rpow_pos_of_pos hp _) flight
  have active : z ∈ D₀.active := Metric.closedBall_subset_ball (half_lt_self D₀.positive) center
  refine ⟨freq,hess,right,left,rate,rank,probe,cols,W,hit,η,hz,B,B.center,B.width,
    B.frequency.trans (freq.trans ?_),?_⟩
  · change S₀.frequency z = D₀.ground.gate z • S₀.frequency z
    rw [(D₀.ground.plateau z (subset_closure active)).eq_of_nhds,one_smul]

  · intro ell equality bumps small
    have fit : (d:ℝ) ≤ (ell:ℝ) := by rw [equality]; exact within.2.2.1
    exact paid ell fit bumps small

#print axioms ReachedGaussianPartition.charged_registered_angles_jets

end ChargedAngleJets

section ChargedJointWindows

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

private theorem charged_joint_prices {I : Type*} [Fintype I] (Q : I → ℝ → ℝ → Prop)
    (each : ∀ j, ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ c₀ ≤ c, ∀ C₀ ≥ C, Q j c₀ C₀) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ j, Q j c C := by
  classical
  choose c decay cost nn data using each
  have extrema (F₀ : Finset I) : ∃ u > (0:ℝ), ∃ U ≥ (0:ℝ), ∀ y ∈ F₀, u ≤ c y ∧ cost y ≤ U := by
    induction F₀ using Finset.induction_on with
    | empty => exact ⟨1,one_pos,0,le_rfl,by simp⟩
    | @insert y F₀ _ ih =>
      obtain ⟨u,hu,U,hU,paid⟩ := ih
      refine ⟨min (c y) u,lt_min (decay y) hu,max (cost y) U,hU.trans (le_max_right _ _),?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | old
      · exact ⟨min_le_left _ _,le_max_left _ _⟩
      · exact ⟨(min_le_right _ _).trans (paid z old).1,(paid z old).2.trans (le_max_right _ _)⟩
  obtain ⟨u,hu,U,hU,paid⟩ := extrema Finset.univ
  exact ⟨u,hu,U,hU,fun j => data j u (paid j (Finset.mem_univ _)).1 U (paid j (Finset.mem_univ _)).2⟩



include sub balance hG imm in
/-- The window is chosen once for each mark. Every component of the
physical tensor uses that window and one common material pair. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_compact_placed_tensor_jets
    {ι : Type*} [Fintype ι] {base : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M} {own : M → ι}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : ι → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (nz : σ ≠ 0) (K : Set Z) (ck : IsCompact K) (ki : K ⊆ T.domain)
    (y₀ : X) (r : ℝ) (room : Metric.closedBall y₀ (7*r/8) ⊆ N.domain)
    (source : Metric.closedBall y₀ (7*r/8) ⊆ CenteredGaussianMenu.sourceInterior base (own i.val))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (cc : HasCompactSupport χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (A : ℝ) (one : 1 ≤ A) (bound : ∀ y ∈ tsupport χ, ‖y‖ ≤ A)
    (ε : ℝ) (positive : 0 < ε) (s m J depth : ℕ) :
    let mask := materialChartPart (base.chart (own i.val)) (E₀.amplitude R i)
    let Q := fun (p : Z) (c C : ℝ) =>
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      p ∈ W.parameters ∧
      ∃ η : X → ℝ, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
        T.center p ∈ Metric.closedBall y₀ (r/2) →
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
      ∀ ρ ∈ Ioc (0:ℝ) 1, (d:ℝ)/ρ*A ≤ r/4 →
      ∃ B : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
        N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
        (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
        (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
      ∀ ell : {s:ℝ // 0<s}, (d:ℝ) ≤ ell → E₀.PhysicalBumps R ell → (base.scale:ℝ) ≤ 1 →
        ∀ a l : Fin n,
        let u := EuclideanSpace.basisFun (Fin n) ℝ a
        let v := EuclideanSpace.basisFun (Fin n) ℝ l
        let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
        let z := T.center p
        let t := (d:ℝ)/b
        let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
          ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
        let err := fun x : X =>
          let w := primaryOffset z d x
          chargedMaskedGram B.placed mask w u v -
            chargedMaskedModel B.placed mask w u v ((χ (ρ • w))^2*approx w)
        ContDiff ℝ ∞ err ∧ ∀ x, ∀ k ≤ m, ((d:ℝ)^2)^k*‖iteratedFDeriv ℝ k err x‖ ≤
          C*(t^(J+1)+ρ^depth)*Real.exp (-c*‖primaryOffset z d x‖^2)
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ c₀ ≤ c, ∀ C₀ ≥ C, Q p c₀ C₀ := by
  intro mask Q
  apply charged_compact_prices K ck (fun p c C => ∀ c₀ ≤ c, ∀ C₀ ≥ C, Q p c₀ C₀)
  intro p pk
  obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis sub balance p (ki pk)
  obtain ⟨d₀,dp,nearby⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
  let K₁ := Metric.closedBall p (d₀/2)
  have inside : K₁ ⊆ W.parameters := (Metric.closedBall_subset_ball (half_lt_self dp)).trans nearby
  let L₀ := Metric.closedBall y₀ (7*r/8)
  have cl : IsCompact L₀ := isCompact_closedBall _ _
  obtain ⟨η,se,ce,plateau,fit⟩ := charged_outer_cutoff χ cc A one bound
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl room
  let Price := fun (r₁ : Fin n × Fin n) (c C : ℝ) =>
    ∀ c₀ ≤ c, ∀ C₀ ≥ C,
    ∀ p ∈ K₁, ∀ hp : p ∈ T.domain, Endpoint.SpectralSeparated (T.originalRate p) ε →
      T.center p ∈ Metric.closedBall y₀ (r/2) →
    ∀ b ∈ Ioc (0:ℝ) 1, ∀ (d : {t:ℝ // 0<t}), (d:ℝ) ≤ b →
    ∀ ρ ∈ Ioc (0:ℝ) 1, (d:ℝ)/ρ*A ≤ r/4 →
    ∀ B : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p)
      (T.sample p hp).2.2.1 (T.sample p hp).2.2.2.2.1 (T.frequency p)
      (T.history basis probe cols s p hp) χ η ρ (T.center p) d,
    ∀ ell : {s:ℝ // 0<s}, (d:ℝ) ≤ ell → E₀.PhysicalBumps R ell → (base.scale:ℝ) ≤ 1 →
    let u := EuclideanSpace.basisFun (Fin n) ℝ r₁.1
    let v := EuclideanSpace.basisFun (Fin n) ℝ r₁.2
    let E₁ := chargedReceiver tensorBasis T basis probe cols s r₁.1 r₁.2
    let z := T.center p
    let t := (d:ℝ)/b
    let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
      ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w) (t • (((1,0),b • w),0)) 0
    let err := fun x : X =>
      let w := primaryOffset z d x
      chargedMaskedGram B.placed mask w u v -
        chargedMaskedModel B.placed mask w u v ((χ (ρ • w))^2*approx w)
    ContDiff ℝ ∞ err ∧ ∀ x, ∀ k ≤ m, ((d:ℝ)^2)^k*‖iteratedFDeriv ℝ k err x‖ ≤
      C₀*(t^(J+1)+ρ^depth)*Real.exp (-c₀*‖primaryOffset z d x‖^2)
  have each (r₁) : ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ c₁ ≤ c, ∀ C₁ ≥ C, Price r₁ c₁ C₁ := by
    obtain ⟨η',c,hc,C,nn,read⟩ := Endpoint.charged_placed_history_global_jets T basis W tensorBasis
      sub balance hG imm R E₀ i nz K₁ (isCompact_closedBall _ _) inside y₀ r room source
      χ sc cc unit A one bound ε positive s m J depth r₁.1 r₁.2
    refine ⟨c,hc,C,nn,?_⟩
    intro c₁ h₁ C₁ q₁ c₀ h₀' C₀ q₀ p₁ hk hp sep center b hb d db ρ rp flight B ell within bumps small
      u v E₁ z t approx err
    have decay := h₀'.trans h₁
    have price := q₁.trans q₀
    obtain ⟨B₁,paid⟩ := read p₁ hk hp sep center b hb d db ρ rp flight
    have smooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    have eq := (charged_cut_read T basis probe cols s p₁ hp d B u v unit mask smooth approx).1.trans
      (charged_cut_read T basis probe cols s p₁ hp d B₁ u v unit mask smooth approx).1.symm
    have ht : 0 ≤ t := (div_pos d.property hb.1).le
    have total := add_nonneg (pow_nonneg ht (J+1)) (pow_nonneg rp.1.le depth)
    obtain ⟨sm,pay⟩ := paid ell within bumps small
    unfold err
    rw [eq]
    refine ⟨sm,?_⟩
    intro x k hk'
    exact (pay x k hk').trans
      (mul_le_mul (mul_le_mul_of_nonneg_right price total)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg decay) (sq_nonneg _)))
        (Real.exp_pos _).le (mul_nonneg (nn.trans price) total))
  obtain ⟨c,hc,C,nn,all⟩ := charged_joint_prices Price each
  refine ⟨d₀/2,half_pos dp,c,hc,C,nn,?_⟩
  intro p₁ hk c₁ h₁ C₁ q₁ c₀ h₀' C₀ q₀
  refine ⟨_,probe,cols,W,inside hk,η,?_⟩
  intro hp sep center b hb d db ρ rp flight
  obtain ⟨cut,outer,_⟩ := fit y₀ _ r center d ρ rp.1 flight
  have active := outer.trans source
  have sample := T.sample p₁ hp
  obtain ⟨B,src,cz,wd,fr,co,re,im,realField,imagField⟩ := exists_finitePrimary_reconstructed_material
    base (own i.val) N.stress σ α nz (F ∘ (e.symm : X → M)) N.frame
    (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) O op phys
    (fun x hx => imm x (ond hx)) (N.frameSmooth.mono ond) contDiffOn_const
    (fun x hx => N.normal x (ond hx)) (T.hessian p₁) sample.2.2.1 sample.2.2.2.2.1
    (T.frequency p₁) (T.history basis probe cols s p₁ hp) χ η sc se ce plateau ρ rp.1.ne' (T.center p₁) d
    (cut.trans lo) (fun _ hx => (interior_subset (active hx)).1)
    (by rintro _ ⟨x,hx,rfl⟩; exact (interior_subset (active hx)).2)
  let forward : PositiveForwardMaterial base (own i.val) N.stress σ (F ∘ (e.symm : X → M))
      N.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)) (T.hessian p₁)
      sample.2.2.1 sample.2.2.2.2.1 (T.frequency p₁)
      (T.history basis probe cols s p₁ hp) χ η ρ (T.center p₁) d :=
    ⟨B,src,cz,wd,fr,co,re,im,realField,imagField⟩
  exact ⟨forward,fun ell within bumps small a l =>
    all (a,l) c₀ (h₀'.trans h₁) C₀ (q₁.trans q₀) p₁ hk hp sep center b hb d db ρ rp flight
      forward ell within bumps small⟩

#print axioms CriticalEmbedding.Endpoint.charged_compact_placed_tensor_jets

end ChargedJointWindows

section ChargedTensorAngleJets

open CriticalEmbedding.Coefficients.Continuation

/-- All sheets of this room share the same Gaussian constants. Physical
derivatives at every observer retain the actual angular marks and positions. -/
theorem ReachedGaussianPartition.charged_registered_angles_tensor_jets
    {book₀ : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met stdX (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r}
    {anchors₀ : book₀.Anchors δ₁ δpos δsmall} {radius : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=qFrame) (Hh:=momentCore (owner xm)) site (owner xm) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner xm))) (nativeRadialBodies (ordinaryBody (owner xm))) radius xm)
    (E₀ : ReachedGaussianPartition R) (kept : E₀.width = fun x => (R x).radius/2)
    (i : ↥E₀.labels) (trace : OriginalRadialRoomTrace (δ₁:=δ₁) anchors₀ (R i.val) true)
    (imm : ∀ z ∈ (R i.val).normal.domain, Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z))
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S) (order s m J depth : ℕ)
    (ε₀ : ℝ) (pos₀ : 0 < ε₀) :
    let D₀ := R i.val
    let P₀ := D₀.packet
    let N₀ := D₀.normal
    let basis := chargedKernelBasis P₀
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let Receipt := fun (j : Fin P₀.count) (c fee : ℝ) =>
      let D := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
      let T := chargedJointMaterial P₀ j D (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
        (fun z hz t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j z hz t)
      ∀ (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
        (h : ℝ) (hp : 0 < h) (hs : h ≤ 1) (x : ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        E₀.admitsBand R order par x h i j →
        ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
        let d : {v:ℝ // 0<v} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
        let ρ₀ := h^par.β
        let b := (1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128
        let step : {v:ℝ // 0<v} := ⟨(d:ℝ)*ρ₀,mul_pos d.property (Real.rpow_pos_of_pos hp _)⟩
        ∀ k : E₀.chargedGridIndex R i step,
        let z := physicalLatticeSite (step:ℝ) k.2.val
        ∀ θ₀ : P₀.commonBody, let t := P₀.key j θ₀
        let S₀ := chargedTraceMaterial (parameter:=parameter) (book₀:=book₀) (anchors₀:=anchors₀) trace j t
        let p := (z,D.lift t.val)
        Endpoint.SpectralSeparated (P₀.fieldRatio j z t) ε₀ →
        T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
        T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
        T.originalRate p = P₀.fieldRatio j z t ∧
        ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
          (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
        p ∈ W.parameters ∧
        ∃ η : X → ℝ,
        ∃ hz : p ∈ T.domain, ∃ B : PositiveForwardMaterial site (owner i.val) N₀.stress site.σ
          (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.frame
          (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (T.hessian p)
          (T.sample p hz).2.2.1 (T.sample p hz).2.2.2.2.1 (T.frequency p)
          (T.history basis probe cols s p hz) D₀.ground.cut η ρ₀ z d,
        B.placed.source = owner i.val ∧ B.placed.center = z ∧ B.placed.width = d ∧
        B.placed.frequency = (((E₀.gaussian R order i).menu j).mark θ₀ ((d:ℝ),z)).frequency ∧
        ∀ ell : {s:ℝ // 0<s}, (ell:ℝ) = b → E₀.PhysicalBumps R ell → (site.scale:ℝ) ≤ 1 →
          ∀ a l : Fin n,
          let u := EuclideanSpace.basisFun (Fin n) ℝ a
          let v := EuclideanSpace.basisFun (Fin n) ℝ l
          let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
          let ξ := (d:ℝ)/b
          let approx := fun w : X => frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
            ((((0,(p,b)),z) : (ℝ × ((X × NativeMarkSource 96 (P₀.arity j)) × ℝ)) × X),w) (ξ • (((1,0),b • w),0)) 0
          let err := fun y : X =>
            let w := primaryOffset z d y
            chargedMaskedGram B.placed mask w u v -
              chargedMaskedModel B.placed mask w u v ((D₀.ground.cut (ρ₀ • w))^2*approx w)
          ContDiff ℝ ∞ err ∧ ∀ y, ∀ k ≤ m, ((d:ℝ)^2)^k*‖iteratedFDeriv ℝ k err y‖ ≤
            fee*(ξ^(J+1)+ρ₀^depth)*Real.exp (-c*‖primaryOffset z d y‖^2)
    ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ j, Receipt j c fee := by
  intro D₀ P₀ N₀ basis mask Receipt
  apply charged_joint_prices Receipt
  intro j
  let D := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
  let T := chargedJointMaterial P₀ j D (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
    (fun z hz t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j z hz t)
  let supports := nativeRadialBodies (ordinaryBody (owner i.val)) (P₀.sheet j) (P₀.arity j)
  have cp : IsCompact supports := D₀.compact j
  let K := Metric.closedBall D₀.center (D₀.radius/2) ×ˢ (D.lift '' supports)
  have ck : IsCompact K := (isCompact_closedBall _ _).prod (cp.image D.continuous)
  have ki : K ⊆ T.domain := fun p hp =>
    ⟨D₀.subset (Metric.closedBall_subset_ball (half_lt_self D₀.positive) hp.1),mem_univ _⟩
  let G := E₀.gaussian R order i
  let A := materialCutoffBound G j
  have live : Metric.closedBall D₀.center (7*D₀.radius/8) ⊆ D₀.active :=
    Metric.closedBall_subset_ball (by linarith only [D₀.positive])
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have charts : site.chart (owner i.val) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val)) (site.center (owner i.val)) site.scale
  have reg : ContDiffOn ℝ ∞
      (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) N₀.domain :=
    ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas charts)).contDiffOn).mono N₀.inside
  obtain ⟨c,hc,fee,nn,read⟩ := Endpoint.charged_compact_placed_tensor_jets T basis tensorBasis
    P₀.inDomain (chargedKernelBalance P₀) reg imm R E₀ i nz K ck ki D₀.center D₀.radius
    (live.trans (D₀.subset.trans P₀.inDomain)) (fun _ hx => D₀.source (subset_closure (live hx)))
    D₀.ground.cut D₀.ground.smoothCut D₀.ground.compactCut D₀.ground.unitCut
    A (materialCutoffBound_one G j) (materialCutoffBound_support G j) ε₀ pos₀ s m J depth
  refine ⟨c,hc,fee,nn,?_⟩
  intro c₁ h₁ fee₁ hf₁ D' T' stage par h hp hs x band admission det row d ρ₀ b step k z θ₀ t S₀ p separated
  have native : (d:ℝ)/ρ₀ = h^(x/2-par.β) := par.growing_radius_identity hp
  have width : E₀.width i.val = D₀.radius/2 := congrFun kept i.val
  have flight : (d:ℝ)/ρ₀*A ≤ D₀.radius/4 := by
    rw [native]
    apply admission.2.2.2.trans
    rw [width]
    exact (by ring : D₀.radius/2/2 = D₀.radius/4).le
  have center : z ∈ Metric.closedBall D₀.center (D₀.radius/2) := by
    rw [← width]
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp k.2.property
  have sep : h^par.detLoss ≤ (det:ℝ)*(h^par.detLoss/(det:ℝ)) := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ det.property.ne').symm.le
  have within := row.2 _ x sep band
  rw [← show (1+32:ℝ)=33 by norm_num] at within
  have pk : p ∈ K := ⟨center,t.val,t.property,rfl⟩
  have same : T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
      T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
      T.originalRate p = P₀.fieldRatio j z t :=
    chargedJointMaterial_read P₀ j D (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
      (fun y hy t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j y hy t) z t
  obtain ⟨freq,hess,right,left,rate⟩ := same
  have good : Endpoint.SpectralSeparated (T.originalRate p) ε₀ := by rw [rate]; exact separated
  obtain ⟨rank,probe,cols,W,hit,η,price⟩ := read p pk c₁ h₁ fee₁ hf₁
  have hz := W.inside hit
  obtain ⟨B,paid⟩ := price hz good center b ⟨within.1,within.2.1⟩ d within.2.2.1 ρ₀
    ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one hp.le hs par.beta_pos.le⟩ flight
  have active : z ∈ D₀.active := Metric.closedBall_subset_ball (half_lt_self D₀.positive) center
  refine ⟨freq,hess,right,left,rate,rank,probe,cols,W,hit,η,hz,B,B.source,B.center,B.width,
    B.frequency.trans (freq.trans ?_),?_⟩
  · change S₀.frequency z = D₀.ground.gate z • S₀.frequency z
    rw [(D₀.ground.plateau z (subset_closure active)).eq_of_nhds,one_smul]

  · intro ell equality bumps small
    have fit : (d:ℝ) ≤ (ell:ℝ) := by rw [equality]; exact within.2.2.1
    exact paid ell fit bumps small

#print axioms ReachedGaussianPartition.charged_registered_angles_tensor_jets

end ChargedTensorAngleJets






end ChargedTrace

end ChargedAngularMaterial

/-- Restrict the perturbation radius of the elected sheets. Their centers,
addresses, laws, angular coordinates and original room windows are shared. -/
def OriginalTerminalTemplates.halfRadius
    (book : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) r)
    (positive : 0 < r) :
    OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
      (fields:=fields) j₀ basis₀ chart met eb (fun i ↦ ordinaryLaw i) (fun i ↦ ordinaryBody i) (r/2) where
  rooms := book.rooms
  cover := book.cover
  margin := fun i side room ↦ (half_le_self positive.le).trans (book.margin i side room)
  template := fun i side room ↦ (book.template i side room).smaller (r/2) (half_pos positive) (half_le_self positive.le)

variable (rp : 0 < r) {δhalf : δ₁ ≤ r/2} (bank : (cbk.halfRadius rp).Anchors δ₁ δpos δhalf)


/-- Isometric coordinates of a live kernel determine the nominal rank as
soon as both kernels have the registered number of coordinates. -/
private theorem registered_nominal_onto_of_live_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {base B : S →L[ℝ] CriticalEmbedding.E h} {Idx : Type*} [Fintype Idx]
    (nominal : Basis Idx ℝ base.ker) (fixed : Basis Idx ℝ F) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (onto : Function.Surjective B) : Function.Surjective base := by
  have nullity : Module.finrank ℝ base.ker = Module.finrank ℝ B.ker :=
    (Module.finrank_eq_card_basis nominal).trans
      ((Module.finrank_eq_card_basis fixed).symm.trans frame.toLinearEquiv.finrank_eq.symm)
  have nominalRank := base.toLinearMap.finrank_range_add_finrank_ker
  have liveRank := B.toLinearMap.finrank_range_add_finrank_ker
  have full : B.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [full,finrank_top] at liveRank
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

/-- The original two Haar sheets price the sublevel event of the receiver's
physical matrix. Its arbitrary isometric kernel coordinates can be chosen
after the cubature laws and both inverse prices have been fixed. -/
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i))
    (spatial : 2 ≤ n) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=(r/2)*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i₁ i₂:L} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) bank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=bank) j
      let B₂:=tr₂.registered_sheet (anchors:=bank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(transport:StrongDual ℝ X≃L[ℝ]StrongDual ℝ X),‖transport.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Letter:Type*} [DecidableEq Letter] (word:Letter→₀ℤ) (fine:Letter→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk.halfRadius rp) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk.halfRadius rp) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det| ≤ gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    bank.registered_moment_word_cost
      (fun i side room ↦ (cbk.template i side room).quadraticWindows_smaller (windows i side room)
        (r/2) (half_pos rp) (half_le_self rp.le)) (half_pos rp) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r/2 →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price (windows _ _ _) u.2.2.2
        full (by
          apply continuous_snd.continuousOn.clm_comp
          apply (u.2.2.1.val.continuousCarrier.clm_comp ((smoothShape u.1).mono u.2.2.1.val.subset)).comp
            continuous_fst.continuousOn
          exact fun _ hz ↦ hz.1) dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ close⟩
    · exact ⟨1,le_rfl,fun _ _ _ _ onto frame _ ↦
        (full (registered_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1+∑ u : Idx,cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s:=Finset.univ) (f:=cost)
      (fun v _ ↦ zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (one u))
  refine ⟨ε₀,openThreshold,order,dimension,po,pd,positive,?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee,hfee,paid⟩ := charged inverseBound (conversion*gain) hi (mul_nonneg nn hg)
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine mass a ha b hb distinct
    fast wave coeff raw₁ raw₂ idx angle₁ angle₂ f₁ f₂ frame shift
  have original := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    arity₁ arity₂ shape₁ shape₂ word fine mass a ha b hb distinct shift
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark,A.live.action),A.live.inCore,A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁-(A.live.nominalJetPair (cbk.halfRadius rp)).1‖ ≤ r/2 := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i ↦
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i))))).1
  letI := finite arity₁
  letI := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift+coeff a • f₁ draw.1+coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain*h^par.detLoss at bad
  calc
    _ ≤ cost idx*|(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion*(gain*h^par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

#print axioms OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost



/-- Read a physical sheet from the full cubature node. The other coordinates
of the same Gaussian product remain part of its native moment law. -/
def OriginalRadialSheetReading.momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1)
    (node : radialMomentBody arity) : StrongDual ℝ X :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark,reading.frozen.action) z₀
  (1+radius*(u.2+1/2)) • reading.live.directionAt (book:=cbk) jet radius u.1

theorem OriginalRadialSheetReading.measurable_momentFrequency
    {i : L} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book:=cbk) R j) (z₀ : X) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k ↦ arity k+1) :
    Measurable (reading.momentFrequency z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

private theorem four_registered_occurrences_mass {Letter : Type*} [DecidableEq Letter]
    (sign : Fin 4 → Fin 3) (letters : Fin 4 → Letter) :
    let word := quarticOccurrenceWord sign letters
    (∑ a∈word.support, |(word a:ℝ)|) ≤ 4 := by
  classical
  intro word
  let term := fun (a : Letter) (i : Fin 4) ↦
    if letters i = a then (quarticOccurrenceSign (sign i):ℝ) else 0
  have evaluate (a : Letter) : (word a:ℝ) = ∑ i : Fin 4,term a i := by
    simp only [word,quarticOccurrenceWord,Finsupp.finsetSum_apply,Finsupp.single_apply,Int.cast_sum,term]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have each (i : Fin 4) : ∑a∈word.support,|term a i| ≤ 1 := by
    have one : |(quarticOccurrenceSign (sign i):ℝ)| ≤ 1 := by
      generalize sign i = sg
      fin_cases sg <;> norm_num [quarticOccurrenceSign]
    have value (a : Letter) : |term a i| = if letters i=a then |(quarticOccurrenceSign (sign i):ℝ)| else 0 := by
      by_cases same : letters i=a <;> simp [term,same]
    simp_rw [value]
    by_cases present : letters i ∈ word.support
    · simpa [present] using one
    · simp [present]
  calc
    _ ≤ ∑ a∈word.support,∑ i : Fin 4,|term a i| := by
      apply Finset.sum_le_sum
      intro a _
      rw [evaluate]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4,∑ a∈word.support,|term a i| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4,(1:ℝ) := Finset.sum_le_sum (fun i _ ↦ each i)
    _ = 4 := by norm_num

/-- The receivers use an isometric trivialization of the actual kernel at
the donor's reference point, obtained from the dimension witnessed by the
original Gaussian menu. -/
noncomputable def MaterialHaarRoom.actualKernelCoordinates
    {F₁ : M → Y} {e : OpenPartialHomeomorph M X} {σ₁ : ℝ}
    {N₁ : NormalMeanChart S h F₁ e σ₁} {y : X}
    {K : Type*} {ν : K → ∀ k,Measure (NativeMarkSource 96 k)} {sets : K → ∀ k,Set (NativeMarkSource 96 k)}
    (P : MaterialHaarRoom ν sets N₁ y) (z₀ : X) (hz : z₀ ∈ P.window) :
    (N₁.row z₀).ker ≃ₗᵢ[ℝ] X :=
  let dim : Module.finrank ℝ (N₁.row z₀).ker = n :=
    (P.menu z₀ hz).coordinates.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  ((stdOrthonormalBasis ℝ (N₁.row z₀).ker).reindex (finCongr dim)).repr

#print axioms OriginalRadialSheetReading.measurable_momentFrequency
#print axioms MaterialHaarRoom.actualKernelCoordinates

/-- A pair of actual leaves of each registered mixed test is purchased on
the original node product. All other leaf frequencies use the same first
reference point. The deterministic interferer can contain all those leaves. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) ((r/2)*h₀^par.β) (anchor a))
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true)
      (sheet : ∀ a,Fin (R a).packet.count) (arity : ∀ a,Fin (R a).packet.count → ℕ)
      (shape : ∀ a,(R a).packet.arity=fun j ↦ arity a j+1) (fine : Letter → Bool)
      (centers : Letter → X) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a ↦ (R a).packet.window) halo
      let ref := fun a k ↦ (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k ↦ if a=k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k ↦ if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) ↦ chartRead a k
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
        else fun _ ↦ 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg,letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let fast := decide (∃ l∈word.support,fine l=true)
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        let coeff := fun l ↦ (word l:ℝ)*(wave fast/wave (fine l))
        ∃ a∈word.support, ∃ b∈word.support, a≠b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := (R a).packet.actualKernelCoordinates (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ X,
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift+coeff a • freq a a t.1+coeff b • freq a b t.2)).det| ≤ gain*h₀^par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal*(radialOtherSheetMass (arity b) (sheet b)).toReal)*
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  obtain ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,purchase⟩ :=
    bank.registered_material_moment_word_cost rp dual basis windows smoothShape spatial
  refine ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee,costPos,paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee,costPos,?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine centers halo
    coord zone ref idv chartRead freq sg letters tested word fast wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a,ha,b,hb,distinct,va,?_⟩
  intro frame
  refine ⟨?_,?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq,if_pos whereRead] using
        (chartRead a k).continuous.measurable.comp
          (((trace k).registered_sheet (anchors:=bank) (sheet k)).measurable_momentFrequency
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq,if_neg whereRead] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) ↦ (0 : StrongDual ℝ X)))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg distinct]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (four_registered_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq,if_pos va,if_pos vb,chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,
      OriginalRadialSheetReading.momentFrequency,map_smul] using raw

#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_test_price

/-- One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (smoothShape : ∀ i : L, ContinuousOn (packetAt i) (momentCore i)) (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          ((r/2)*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=bank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,price⟩ :=
    bank.charged_mixed_test_price rp dual basis windows smoothShape spatial
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(bank.ordinaryRatioBudget/(r/2))).toNNReal
  let pair : ℝ≥0 := ((sheetMass*sheetMass)*fee).toNNReal
  refine ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,single,pair,?_⟩
  intro stage par site thin own R E₀ trace w bumps widths step degree slots reserve reservePos count arity shape
    within strata halo nonnegative inside Sites Node centers owner zone ref ticket mass reading ratio cap h₀ cost₁ cost₂
    dependency coord fine idv chartRead rf wave
  let pow₁ := h₀^(par.η-par.β)
  let pow₂ := h₀^(min (1/(2*(order:ℝ))) (1/(4*(n:ℝ)))*par.η-2*(dimension:ℝ)*par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁,c₁⟩
  let two : ℝ≥0 := ⟨cost₂,c₂⟩
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg,letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner (fun a : Node ↦ a.2.1.val)
      (fun a ↦ R a.2.1.val) (fun a ↦ trace a.2.1.val) ticket (fun a ↦ arity a.2.1)
      (fun a ↦ shape a.2.1) fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => e.2 0
    | some s => if ok : (some s,e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) ↦
    if ok : ref (first e) (first e) ∈ (R (first e).2.1.val).packet.window then
      (((R (first e).2.1.val).packet.actualKernelCoordinates (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => wave false
    | some sg => wave (decide (∃ k∈(quarticOccurrenceWord sg e.2).support,fine k=true))
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (R k.2.1.val).packet.window
    · simpa only [rf,if_pos vis] using (chartRead (first e) k).continuous.measurable.comp
        ((reading k).measurable_momentFrequency (ref (first e) k) vis (arity k.2.1) (shape k.2.1))
    · simp only [rf,if_neg vis]
      exact measurable_const
  have singles (a : Node) : (mass a).real (spectralFailure (ratio a) (h₀^par.η)) ≤ one := by
    have centerIn : centers a ∈ (R a.2.1.val).packet.window := by
      apply (R a.2.1.val).subset
      apply ((E₀.buffer a.2.1.val).2 ?_).1
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (bank:=bank) par site.positive site.small
      (half_pos rp) (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ bank.ordinaryRatioBudget/(r/2) :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) (half_pos rp).le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node) (ok : (some sg,letters)∈registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg,letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k ↦ (word k:ℝ)*(fastest e/wave (fine k))
      ∃ a∈word.support,∃ b∈word.support,a≠b ∧ ∀ shift : StrongDual ℝ X,
        ((mass a).prod (mass b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift+coeff a • rf (first e) a z.1+coeff b • rf (first e) b z.2)).det| ≤ gain*h₀^par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b,hb,diff,visible,_,costed⟩ := ha.2
    have fixed : first e = a := by simp only [first,e,dif_pos ok,a]
    refine ⟨a,ha.1,b,hb,diff,?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have bCap := (upper (arity b.2.1) (count b.2.1) (within b.2.1) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arity a.2.1) (ticket a)).toReal*
      (radialOtherSheetMass (arity b.2.1) (ticket b)).toReal)*(fee*pow₂)
    · simpa only [coeff,fastest,e,stress,fixed,dif_pos visible,Prod.fst,Prod.snd] using sold
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  obtain ⟨packets,ordinaryPassed,allPassed,_⟩ := E₀.registered_visible_radial_moment_grids R w bumps widths
    step degree slots sheets reserve count arity shape reservePos strata halo nonnegative inside
    (fun _ ↦ dual) stress ratio (fun e ↦ rf (first e)) (fun a ↦ wave (fine a)) fastest
    (h₀^par.η) (gain*h₀^par.detLoss) one two measures singles pairs dependency
  refine ⟨packets,ordinaryPassed,?_⟩
  intro sg letters tested word fast
  let a := (original sg letters tested).choose
  have ha := (original sg letters tested).choose_spec
  obtain ⟨b,_,_,visible,_,_⟩ := ha.2
  refine ⟨a,ha.1,visible,?_⟩
  intro frame
  rw [materialGridCenterMatrix_registered]
  have fixed : first (some sg,letters) = a := by simp only [first,dif_pos tested,a]
  simpa only [first,fastest,stress,word,fast,dif_pos tested,dif_pos visible,a] using allPassed sg letters tested

#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets

variable (fullBank : cbk.Anchors δ₁ δpos δsmall)

/-- The original two Haar sheets price the sublevel event of the receiver's
physical matrix. Its arbitrary isometric kernel coordinates can be chosen
after the cubature laws and both inverse prices have been fixed. -/
theorem OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost_full
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ F)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n) :
    let Idx := Σ i:L,Σ side:Bool,Σ room:cbk.rooms i side,(cbk.template i side room).centers
    let templ := fun u : Idx ↦ cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧
      ∀inverseBound gain:ℝ,0≤inverseBound→0≤gain→∃ fee>0,
      ∀stage:ℕ,∀par:PhysicalFeedbackParameters n stage,∀h:ℝ,0<h→h≤1→h^(par.η/2)<ε₀→
      let radius:=r*h^par.β
      ∀{site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i₁ i₂:L} {xm₁ xm₂:M}
        (R₁:OriginalSpatialSiteRoom (h:=qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂:OriginalSpatialSiteRoom (h:=qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁:OriginalRadialRoomTrace (δ₁:=δ₁) fullBank R₁ true)
        (tr₂:OriginalRadialRoomTrace (δ₁:=δ₁) fullBank R₂ true) (j:Fin R₁.packet.count) (k:Fin R₂.packet.count),
      let A:=tr₁.registered_sheet (anchors:=fullBank) j
      let B₂:=tr₂.registered_sheet (anchors:=fullBank) k
      ∀z₁∈R₁.packet.window,∀z₂∈R₂.packet.window,
      ∀(transport:StrongDual ℝ X≃L[ℝ]StrongDual ℝ X),‖transport.symm.toContinuousLinearMap‖≤inverseBound→
      ∀(arity₁:Fin R₁.packet.count→ℕ) (arity₂:Fin R₂.packet.count→ℕ)
        (shape₁:R₁.packet.arity=fun j=>arity₁ j+1) (shape₂:R₂.packet.arity=fun j=>arity₂ j+1),
      ∀{Letter:Type*} [DecidableEq Letter] (word:Letter→₀ℤ) (fine:Letter→Bool),
        (∑l∈word.support,|(word l:ℝ)|)≤4 → ∀a∈word.support,∀b∈word.support,a≠b →
        let fast:=decide (∃l∈word.support,fine l=true)
        let wave:=fun t:Bool=>if t then h^(blockExponent stage+2*par.β) else h^(blockExponent stage)
        let coeff:=fun l=>(word l:ℝ)*(wave fast/wave (fine l))
        let raw₁:=frozen_mean_jet R₁.normal (A.frozen.mark,A.frozen.action) z₁
        let raw₂:=frozen_mean_jet R₂.normal (B₂.frozen.mark,B₂.frozen.action) z₂
        let idx:Idx:=⟨i₁,true,A.live.room,A.live.center⟩
        let angle₁:=radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
        let angle₂:=radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
        let f₁:=fun θ:radialMomentBody arity₁=>
          let u:=nativeRadialSourceSplit _ (A.take (R₁.packet.key j (angle₁ θ))).val
          (1+radius*(u.2+1/2)) • A.live.directionAt (book:=cbk) raw₁ radius u.1
        let f₂:=fun θ:radialMomentBody arity₂=>
          let u:=nativeRadialSourceSplit _ (B₂.take (R₂.packet.key k (angle₂ θ))).val
          (1+radius*(u.2+1/2)) • transport (B₂.live.directionAt (book:=cbk) raw₂ radius u.1)
        ∀ frame : (R₁.normal.row z₁).ker ≃ₗᵢ[ℝ] F, ∀ shift : StrongDual ℝ X,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame
              (shift+coeff a • f₁ x.1+coeff b • f₂ x.2)).det| ≤ gain*h^par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal*(radialOtherSheetMass arity₂ k).toReal)*
              (fee*h^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀,openThreshold,order,dimension,po,pd,positive,registeredDual,rows,charged⟩ :=
    fullBank.registered_moment_word_cost windows (δpos.trans_le δsmall) spatial
  have convertCell (u : Idx) :
      ∃ fee : ℝ, 1 ≤ fee ∧ ∀ w ∈ (templ u).window u.2.2.2,
        ∀ (B₁ : S →L[ℝ] CriticalEmbedding.E qFrame),
          ‖B₁-outputOrbitShape (u.2.2.1.val.shape (packetAt u.1)) w‖ ≤ r →
          Function.Surjective B₁ → ∀ frame : B₁.ker ≃ₗᵢ[ℝ] F, ∀ ξ : StrongDual ℝ X,
          |(nativeRegisteredPencilMatrix j₀ (registeredDual u)
            (fun l ↦ rankQKernelGraph ((templ u).nominatedShape u.2.2.2) B₁ (rows u l)) ξ).det| ≤
            fee*|(materialGridCenterMatrix j₀ dual basis B₁ frame ξ).det| := by
    by_cases full : Function.Surjective ((templ u).nominatedShape u.2.2.2)
    · obtain ⟨fee,hfee,works⟩ := (templ u).registered_material_center_price_full
        (windows _ _ _) (pivots _ _ _) u.2.2.2 full dual (registeredDual u) basis (rows u)
      exact ⟨fee,hfee,fun w hw B₁ close _ ↦ works w hw B₁ close⟩
    · exact ⟨1,le_rfl,fun _ _ _ _ onto frame _ ↦
        (full (registered_nominal_onto_of_live_kernel (rows u) basis frame onto)).elim⟩
  choose cost one comparison using convertCell
  let conversion := 1+∑ u : Idx,cost u
  have each (u : Idx) : cost u ≤ conversion := by
    have ub := Finset.single_le_sum (s:=Finset.univ) (f:=cost)
      (fun v _ ↦ zero_le_one.trans (one v)) (Finset.mem_univ u)
    dsimp only [conversion]
    linarith only [ub]
  have nn : 0 ≤ conversion := add_nonneg zero_le_one (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (one u))
  refine ⟨ε₀,openThreshold,order,dimension,po,pd,positive,?_⟩
  intro inverseBound gain hi hg
  obtain ⟨fee,hfee,paid⟩ := charged inverseBound (conversion*gain) hi (mul_nonneg nn hg)
  refine ⟨fee,hfee,?_⟩
  intro stage par h hp hs thin radius site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂ z₁ hz₁ z₂ hz₂
    transport hTransport arity₁ arity₂ shape₁ shape₂ Letter decideLetter word fine mass a ha b hb distinct
    fast wave coeff raw₁ raw₂ idx angle₁ angle₂ f₁ f₂ frame shift
  have original := paid stage par h hp hs thin R₁ R₂ tr₁ tr₂ j k z₁ hz₁ z₂ hz₂ transport hTransport
    arity₁ arity₂ shape₁ shape₂ word fine mass a ha b hb distinct shift
  let stem : A.live.room.val.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E qFrame) :=
    ⟨(A.live.mark,A.live.action),A.live.inCore,A.live.orthogonal⟩
  have nearRow : ‖R₁.normal.row z₁-(A.live.nominalJetPair cbk).1‖ ≤ r := by
    have close := (A.reference z₁ hz₁).2.1
    have bound := (max_lt_iff.mp (max_lt_iff.mp close).2).1.le
    simpa only [dist_eq_norm] using bound
  have changeFrame := comparison idx stem A.live.selected (R₁.normal.row z₁) nearRow (R₁.normal.onto z₁ (R₁.packet.inDomain hz₁)) frame
  have finite {num : ℕ} (a₀ : Fin num → ℕ) : IsFiniteMeasure (radialMomentHaar a₀) :=
    (compactMaterialHaar_spec _ _ (isCompact_univ_pi (fun i ↦
      nativeRadialBody_compact (nativeSamplingUnitBall_compact (a₀ i))))).1
  letI := finite arity₁
  letI := finite arity₂
  apply le_trans _ original
  apply measureReal_mono
  intro draw bad
  let ξ := shift+coeff a • f₁ draw.1+coeff b • f₂ draw.2
  change |(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| ≤ gain*h^par.detLoss at bad
  calc
    _ ≤ cost idx*|(materialGridCenterMatrix j₀ dual basis (R₁.normal.row z₁) frame ξ).det| := changeFrame ξ
    _ ≤ conversion*(gain*h^par.detLoss) := mul_le_mul (each idx) bad (abs_nonneg _) nn
    _ = _ := (mul_assoc _ _ _).symm

#print axioms OriginalTerminalTemplates.Anchors.registered_material_moment_word_cost_full

/-- A pair of actual leaves of each registered mixed test is purchased on
the original node product. All other leaf frequencies use the same first
reference point. The deterministic interferer can contain all those leaves. -/
theorem OriginalTerminalTemplates.Anchors.charged_mixed_test_price_full
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∀ inverseBound gain : ℝ, 1 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
    ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage, ∀ h₀ : ℝ,
      0 < h₀ → h₀ ≤ 1 → h₀^(par.η/2) < ε₀ →
    ∀ {Letter : Type*} [Fintype Letter] [DecidableEq Letter]
      {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} (own : Letter → L) (anchor : Letter → M)
      (R : ∀ a,OriginalSpatialSiteRoom (h:=qFrame) site (own a) j₀ met (nativeRadialLaws (ordinaryLaw (own a)))
        (nativeRadialBodies (ordinaryBody (own a))) (r*h₀^par.β) (anchor a))
      (trace : ∀ a,OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R a) true)
      (sheet : ∀ a,Fin (R a).packet.count) (arity : ∀ a,Fin (R a).packet.count → ℕ)
      (shape : ∀ a,(R a).packet.arity=fun j ↦ arity a j+1) (fine : Letter → Bool)
      (centers : Letter → X) (halo : ℝ)
      (coord : Letter → Letter → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X),
      let zone := chargedVisibleClusterZone site.chart own centers (fun a ↦ (R a).packet.window) halo
      let ref := fun a k ↦ (site.chart (own k)) ((site.chart (own a)).symm (centers a))
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
      let chartRead := fun a k ↦ if a=k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
      let freq := fun a k ↦ if ref a k ∈ (R k).packet.window then
        fun t : radialMomentBody (arity k) ↦ chartRead a k
          (((trace k).registered_sheet (anchors:=fullBank) (sheet k)).momentFrequency (ref a k) (arity k) (shape k) t)
        else fun _ ↦ 0
      ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Letter), (some sg,letters) ∈ registeredClusterTests zone →
        let word := quarticOccurrenceWord sg letters
        let fast := decide (∃ l∈word.support,fine l=true)
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        let coeff := fun l ↦ (word l:ℝ)*(wave fast/wave (fine l))
        ∃ a∈word.support, ∃ b∈word.support, a≠b ∧
          ∃ visible : ref a a ∈ (R a).packet.window,
          let frame := (R a).packet.actualKernelCoordinates (ref a a) visible
          (∀ k, Measurable (freq a k)) ∧
          ∀ shift : StrongDual ℝ X,
            ((radialMomentHaar (arity a)).prod (radialMomentHaar (arity b))).real
              {t | |(materialGridCenterMatrix j₀ dual basis ((R a).normal.row (ref a a)) frame
                (shift+coeff a • freq a a t.1+coeff b • freq a b t.2)).det| ≤ gain*h₀^par.detLoss} ≤
              ((radialOtherSheetMass (arity a) (sheet a)).toReal*(radialOtherSheetMass (arity b) (sheet b)).toReal)*
                (fee*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)) := by
  classical
  obtain ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,purchase⟩ :=
    fullBank.registered_material_moment_word_cost_full dual basis windows pivots spatial
  refine ⟨ε₀,opened,order,dimension,orderPos,dimensionPos,positive,?_⟩
  intro inverseBound gain hbound hg
  obtain ⟨fee,costPos,paid⟩ := purchase inverseBound gain (zero_le_one.trans hbound) hg
  refine ⟨fee,costPos,?_⟩
  intro stage par h₀ pos small thin Letter fin dec site own anchor R trace sheet arity shape fine centers halo
    coord zone ref idv chartRead freq sg letters tested word fast wave coeff
  have multiple : 1 < word.support.card := (Finset.mem_filter.mp tested).2.2
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp multiple
  have visible (l k : Letter) (hl : l ∈ word.support) (hk : k ∈ word.support) :
      ref l k ∈ (R k).packet.window := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hl)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support sg letters hk)
    exact (Finset.mem_filter.mp ((Finset.mem_filter.mp tested).2.1 i j)).2.2.1
  have va := visible a a ha ha
  have vb := visible a b ha hb
  refine ⟨a,ha,b,hb,distinct,va,?_⟩
  intro frame
  refine ⟨?_,?_⟩
  · intro k
    by_cases whereRead : ref a k ∈ (R k).packet.window
    · simpa only [freq,if_pos whereRead] using
        (chartRead a k).continuous.measurable.comp
          (((trace k).registered_sheet (anchors:=fullBank) (sheet k)).measurable_momentFrequency
            (ref a k) whereRead (arity k) (shape k))
    · simpa only [freq,if_neg whereRead] using
        (measurable_const : Measurable (fun _ : radialMomentBody (arity k) ↦ (0 : StrongDual ℝ X)))
  · intro shift
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg distinct]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=StrongDual ℝ X)).trans hbound
    have raw := paid stage par h₀ pos small thin (R a) (R b) (trace a) (trace b) (sheet a) (sheet b)
      (ref a a) va (ref a b) vb (chartRead a b) capped (arity a) (arity b) (shape a) (shape b)
      word fine (four_registered_occurrences_mass sg letters) a ha b hb distinct frame shift
    simpa only [freq,if_pos va,if_pos vb,chartRead,if_pos rfl,idv,ContinuousLinearEquiv.refl_apply,
      OriginalRadialSheetReading.momentFrequency,map_smul] using raw

#print axioms OriginalTerminalTemplates.Anchors.charged_mixed_test_price_full

/-- One choice of the original positive Gaussian moment packets works on both
charged meshes. Its ordinary ratios and all mixed determinants are evaluated
on the same cubature nodes and original registered sheet laws. -/
theorem OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets_full [DecidableEq L]
    (dual : Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Basis (Fin n) ℝ X)
    (windows : ∀ i side room,(cbk.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(cbk.template i side room).ShapePivotRadius (2*r))
    (spatial : 2 ≤ n)
    (sheets arityCap : ℕ) (inverseBound gain : ℝ) (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m dᵥ : ℕ, 0 < m ∧ 0 < dᵥ ∧
    let exponent := min (1/(2*(m:ℝ))) (1/(4*(n:ℝ)))
    0 < exponent ∧ ∃ single pair : ℝ≥0, ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}, site.amplitude^(par.η/2)<ε₀ →
      ∀ (own : M→L) (R : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (own p) j₀ met
          (nativeRadialLaws (ordinaryLaw (own p))) (nativeRadialBodies (ordinaryBody (own p)))
          (r*site.amplitude^par.β) p) (E₀ : ReachedGaussianPartition R)
        (trace : ∀p,OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R p) true)
        (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀x,E₀.width x≤16*w)
        (step : Fin 2 → {s:ℝ // 0<s}) (degree slots : ℕ) (reserve : ℝ≥0),
        0 < reserve → (∀i:↥E₀.labels,(R i.val).packet.count≤sheets) →
        ∀ (arity : ∀i:↥E₀.labels,Fin (R i.val).packet.count → ℕ)
          (shape : ∀i,(R i.val).packet.arity=fun j ↦ arity i j+1),
          (∀i j,arity i j≤arityCap) → (∀i,RadialMomentStrata (arity i) degree slots reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ w →
        let Sites := fun t:Fin 2 ↦ Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t)
        let Node := Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (step t) × Fin slots
        let centers := fun a : Node ↦ physicalLatticeSite (step a.1:ℝ) a.2.2.1.2.val
        let owner := fun a : Node ↦ own a.2.1.val
        let zone := chargedVisibleClusterZone site.chart owner centers (fun a ↦ (R a.2.1.val).packet.window) halo
        let ref := fun (a k : Node) ↦ (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let ticket := fun a : Node ↦ a.2.2.1.1
        let mass := fun a : Node ↦ radialMomentHaar (arity a.2.1)
        let reading := fun a : Node ↦ (trace a.2.1.val).registered_sheet (anchors:=fullBank) (ticket a)
        let ratio := fun a : Node ↦ (R a.2.1.val).packet.fieldRatio (ticket a) (centers a) ∘
          (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
            (R a.2.1.val).packet.arity (arity a.2.1) (shape a.2.1)
        let cap := ⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots:ℕ):ℝ)*
          (2*(halo/(step t:ℝ))+5)^n⌉₊
        let h₀ := site.amplitude
        let cost₁ := (single:ℝ)*h₀^(par.η-par.β)
        let cost₂ := (pair:ℝ)*h₀^(exponent*par.η-2*(dᵥ:ℝ)*par.β)
        Real.exp 1*(cost₁/reserve+cost₂/(reserve:ℝ)^2)*
          ((4*(Fintype.card (Option (Fin 4→Fin 3))*cap^4):ℕ)+1:ℝ) < 1 →
        ∀ (coord : Node → Node → StrongDual ℝ X ≃L[ℝ] StrongDual ℝ X) (fine : Node → Bool),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ X)
        let chartRead := fun a k ↦ if a=k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf := fun a k ↦ if ref a k ∈ (R k.2.1.val).packet.window then
          fun t : radialMomentBody (arity k.2.1) ↦ chartRead a k ((reading k).momentFrequency
            (ref a k) (arity k.2.1) (shape k.2.1) t) else fun _ ↦ 0
        let wave := fun t : Bool ↦ if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
        ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) degree slots,
          let draw := fun a : Node ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
          (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg,letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            let fast := decide (∃ l∈word.support,fine l=true)
            ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
              let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
              gain*h₀^par.detLoss < |(materialGridCenterMatrix j₀ dual basis ((R a.2.1.val).normal.row (ref a a))
                frame (∑ k∈word.support,((word k:ℝ)*(wave fast/wave (fine k))) • rf a k (draw k))).det| := by
  classical
  obtain ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,price⟩ :=
    fullBank.charged_mixed_test_price_full dual basis windows pivots spatial
  obtain ⟨fee,feePos,mixedPrice⟩ := price inverseBound gain boundOne gainNN
  obtain ⟨sheetMass,massOne,upper⟩ := finite_radial_sheet_masses sheets arityCap
  let single : ℝ≥0 := (sheetMass*(fullBank.ordinaryRatioBudget/r)).toNNReal
  let pair : ℝ≥0 := ((sheetMass*sheetMass)*fee).toNNReal
  refine ⟨ε₀,thinPos,order,dimension,orderPos,dimPos,positive,single,pair,?_⟩
  intro stage par site thin own R E₀ trace w bumps widths step degree slots reserve reservePos count arity shape
    within strata halo nonnegative inside Sites Node centers owner zone ref ticket mass reading ratio cap h₀ cost₁ cost₂
    dependency coord fine idv chartRead rf wave
  let pow₁ := h₀^(par.η-par.β)
  let pow₂ := h₀^(min (1/(2*(order:ℝ))) (1/(4*(n:ℝ)))*par.η-2*(dimension:ℝ)*par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  have c₁ : 0 ≤ cost₁ := mul_nonneg single.property p₁
  have c₂ : 0 ≤ cost₂ := mul_nonneg pair.property p₂
  let one : ℝ≥0 := ⟨cost₁,c₁⟩
  let two : ℝ≥0 := ⟨cost₂,c₂⟩
  have original (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node)
      (ok : (some sg,letters) ∈ registeredClusterTests zone) :=
    mixedPrice stage par h₀ site.positive site.small thin owner (fun a : Node ↦ a.2.1.val)
      (fun a ↦ R a.2.1.val) (fun a ↦ trace a.2.1.val) ticket (fun a ↦ arity a.2.1)
      (fun a ↦ shape a.2.1) fine centers halo coord sg letters ok
  let first := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => e.2 0
    | some s => if ok : (some s,e.2) ∈ registeredClusterTests zone then (original s e.2 ok).choose else e.2 0
  let stress := fun (e : QuarticStratumTest Node) (j : Fin n) ↦
    if ok : ref (first e) (first e) ∈ (R (first e).2.1.val).packet.window then
      (((R (first e).2.1.val).packet.actualKernelCoordinates (ref (first e) (first e)) ok).symm (basis j) : S)
    else 0
  let fastest := fun e : QuarticStratumTest Node ↦ match e.1 with
    | none => wave false
    | some sg => wave (decide (∃ k∈(quarticOccurrenceWord sg e.2).support,fine k=true))
  have measures (e : QuarticStratumTest Node) (k : Node) : Measurable (rf (first e) k) := by
    by_cases vis : ref (first e) k ∈ (R k.2.1.val).packet.window
    · simpa only [rf,if_pos vis] using (chartRead (first e) k).continuous.measurable.comp
        ((reading k).measurable_momentFrequency (ref (first e) k) vis (arity k.2.1) (shape k.2.1))
    · simp only [rf,if_neg vis]
      exact measurable_const
  have singles (a : Node) : (mass a).real (spectralFailure (ratio a) (h₀^par.η)) ≤ one := by
    have centerIn : centers a ∈ (R a.2.1.val).packet.window := by
      apply (R a.2.1.val).subset
      apply ((E₀.buffer a.2.1.val).2 ?_).1
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (step a.1) _).mp a.2.2.1.2.property
    have paid := (trace a.2.1.val).ordinary_moment_word_cost (bank:=fullBank) par site.positive site.small
      (δpos.trans_le δsmall) (ticket a) (arity a.2.1) (shape a.2.1) (centers a) centerIn
    have sheetBound := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have quota : 0 ≤ fullBank.ordinaryRatioBudget/r :=
      div_nonneg (zero_le_one.trans fullBank.ordinaryRatioBudget_spec.1) (δpos.trans_le δsmall).le
    exact paid.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sheetBound quota).trans
      (Real.le_coe_toNNReal _)) p₁)
  have pairs (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node) (ok : (some sg,letters)∈registeredClusterTests zone) :
      let e : QuarticStratumTest Node := (some sg,letters)
      let word := quarticOccurrenceWord sg letters
      let coeff := fun k ↦ (word k:ℝ)*(fastest e/wave (fine k))
      ∃ a∈word.support,∃ b∈word.support,a≠b ∧ ∀ shift : StrongDual ℝ X,
        ((mass a).prod (mass b)).real {z | |(nativeRegisteredPencilMatrix j₀ dual (stress e)
          (shift+coeff a • rf (first e) a z.1+coeff b • rf (first e) b z.2)).det| ≤ gain*h₀^par.detLoss} ≤ two := by
    intro e word coeff
    let a := (original sg letters ok).choose
    have ha := (original sg letters ok).choose_spec
    obtain ⟨b,hb,diff,visible,_,costed⟩ := ha.2
    have fixed : first e = a := by simp only [first,e,dif_pos ok,a]
    refine ⟨a,ha.1,b,hb,diff,?_⟩
    intro shift
    have sold := costed shift
    rw [materialGridCenterMatrix_registered] at sold
    have aCap := (upper (arity a.2.1) (count a.2.1) (within a.2.1) (ticket a)).1
    have bCap := (upper (arity b.2.1) (count b.2.1) (within b.2.1) (ticket b)).1
    have less := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    trans ((radialOtherSheetMass (arity a.2.1) (ticket a)).toReal*
      (radialOtherSheetMass (arity b.2.1) (ticket b)).toReal)*(fee*pow₂)
    · simpa only [coeff,fastest,e,stress,fixed,dif_pos visible,Prod.fst,Prod.snd] using sold
    · rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right less feePos.le).trans
        (Real.le_coe_toNNReal _)) p₂
  obtain ⟨packets,ordinaryPassed,allPassed,_⟩ := E₀.registered_visible_radial_moment_grids R w bumps widths
    step degree slots sheets reserve count arity shape reservePos strata halo nonnegative inside
    (fun _ ↦ dual) stress ratio (fun e ↦ rf (first e)) (fun a ↦ wave (fine a)) fastest
    (h₀^par.η) (gain*h₀^par.detLoss) one two measures singles pairs dependency
  refine ⟨packets,ordinaryPassed,?_⟩
  intro sg letters tested word fast
  let a := (original sg letters tested).choose
  have ha := (original sg letters tested).choose_spec
  obtain ⟨b,_,_,visible,_,_⟩ := ha.2
  refine ⟨a,ha.1,visible,?_⟩
  intro frame
  rw [materialGridCenterMatrix_registered]
  have fixed : first (some sg,letters) = a := by simp only [first,dif_pos tested,a]
  simpa only [first,fastest,stress,word,fast,dif_pos tested,dif_pos visible,a] using allPassed sg letters tested

#print axioms OriginalTerminalTemplates.Anchors.exists_charged_mixed_grid_packets_full

end OriginalMixedMomentCost

end RegisteredMixedCenterPlacement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths


end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
private abbrev registeredRadialRawDecode :
    (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ) ≃L[ℝ]
      (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) :=
  (Module.finBasis ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)).equivFun.toContinuousLinearEquiv.symm

local notation "radialOrder" => (materialPulseInterval 4).2.1.le
local notation "radialUnitRadius" => (fun (_ : OldLine n) (_ : M × ℝ) ↦ (1 : ℝ))

/-- One elected pulse on a preferred atlas. Its quadratic sampling and registered
installation share the spray, rotation, material basis, radius and tolerance. -/
structure RegisteredRadialData (g : Reference.Draft.Metric n M) (distance : M → M → ℝ) where
  h7 : 7 ≤ n
  heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2)
  hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ heightMap
  scale : ℝ
  posScale : 0 < scale
  reserved : Reference.Draft.Metric n M
  chord : ℝ
  gap : ℝ
  bounds : Reference.Draft.heightMargins (fun x ↦ scale • heightMap x) distance chord gap
  lim : M → ReferenceAmbient n
  P : M → ReferenceAmbient n
  refSmooth : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ P
  refImm : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) P x)
  seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) P
  weight : Fin 4 → M → ℝ
  weak : Fin 4 → M → ReferenceAmbient n
  fields : ReferencePulseFields (f:=P) weight weak
  r : ℝ
  rpos : 0 < r
  hpos : 0 < n
  inventory : NativeInventory IM M n hpos
  b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)
  C : Matrix (Fin (count n)) (Fin (colors n)) ℝ
  raw' : inventory.Inputs → M → ℝ
  smoothRaw : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j)
  ρ : OldLine n → M → ℝ
  sf : OldLine n → M → ℝ
  θ : Fin 2 → M → ℝ
  core : RetainedSite n (inventory.beforePulse+1) → Set M
  d : RetainedSite n (inventory.beforePulse+1) → M → ℝ
  ds : RetainedSite n (inventory.beforePulse+1) → M → ℝ
  copies : ClosedCopyPrograms inventory.name core d ds
  χ : RetainedSite n (inventory.beforePulse+1) → M → ℝ
  code : Fin ((inventory.beforePulse+1)*colors n) → ℝ
  z : NativeInteger n hpos (fun _ : Fin 2 ↦ 0)
  m : MasterChoices n
  ε : ℝ
  hε : ε ∈ Ioo (0:ℝ) 1
  pulseGeometry : ElectedPulseGeometry inventory raw' z seed m ρ sf θ d ds ε 1 C code b g weight r
  indices : Finset M
  preferredAtlas : BufferedScalarAtlas (↥indices) n M
  unitCut : ∀ i y, |preferredAtlas.cutoff i y| ≤ 1
  charted : ∀ i : ↥indices, (preferredAtlas.chart i).toPartialEquiv = extChartAt IM (i:M)
  B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)
  live : NativePhysicalSprayAt inventory raw' z m ρ sf θ d ds ε 1 C code (f:=P)
    radialOrder radialUnitRadius B'
  p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ
  inBall : p ∈ Metric.ball 0 1
  regular : OriginalRegularSignedGroupRotation b inventory raw' z m ρ sf θ d ds ε 1 C code
    radialOrder radialUnitRadius B' refImm p
  rot : OriginalFourRotation b inventory raw' z m ρ sf θ d ds 1 C code ε
    radialOrder radialUnitRadius B' refImm p
  unit : ∀ (y : M × Icc (materialPulseLower 4) (materialPulseUpper 4)) (i : Fin (4*n)),
    seedColumnEnergy (materialSpray (f:=P) radialUnitRadius B' (registeredRadialRawDecode (n:=n) p) y i) = 1
  reads : OriginalGaussianReads («D»:=inventory) (raw:=raw') (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=1) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
    (weight:=weight) (weak:=weak) (fields:=fields) live p
  pair : MaterialPairRegular z (f:=P) radialOrder radialUnitRadius B' p
  complex : OriginalSignedComplexCharts b inventory raw' z m ρ sf θ d ds 1 C code ε
    radialOrder radialUnitRadius B' refImm p
  radius : ℝ
  posRadius : 0 < radius
  tolerance : ℝ
  posTol : 0 < tolerance
  fit : tolerance ≤ radius
  sampling : OriginalQuadraticFixedMomentSamplingAt
    (j₀:=registeredMaterialTensor n) (basis₀:=b) (chart:=fun i : ↥indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (names:=inventoryMeasuredRowNames inventory) (atlas:=preferredAtlas) (g:=g)
    (spray:=live) (q:=p) (fields:=fields) radius tolerance
  installation : OriginalRadialPrimaryInstallationFor true (tol:=tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=b) (chart:=fun i : ↥indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
    (g:=g) (g₀:=reserved) (h₇:=h7) (height:=heightMap) (s:=scale) (dist:=distance)
    (cb:=chord) (db:=gap) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
    (rawSmooth:=smoothRaw) (core:=core) (copies:=copies)
    (atlas:=preferredAtlas) (names:=inventoryMeasuredRowNames inventory) radius

/-- Additional pivot evidence for this specific elected atlas and spray. -/
abbrev RegisteredRadialData.PivotInstallation
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) : Prop :=
  OriginalRadialPrimaryInstallationAt true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ elected : RegisteredRadialData g distance, elected.PivotInstallation := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
  have hg : max originalFourThreshold physicalSchurThreshold ≤ n := (le_max_right _ _).trans dimension
  have hSchur : physicalSchurThreshold ≤ n := (le_max_right _ _).trans hg
  have h7 : 7 ≤ n := (show 7 ≤ 6400*(2048+1) by decide).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans hg))
  obtain ⟨b₀,smoothHeight,embedHeight,scale,posScale,reserved,chord,gap,metricEq,half,bounds,elect⟩ :=
    elected_buffered_gaussian_graphs_for_original_metric hg g
      (fun _ ↦ univ) (fun _ ↦ Filter.univ_mem) (fun _ ↦ 0)
  let inclusion := verticalHeightInclusion (Phase1Check.reference_inventory n h7).2.2.1
  let heightMap := inclusion ∘ b₀
  have hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ heightMap :=
    inclusion.toContinuousLinearMap.contMDiff.comp smoothHeight
  obtain ⟨lim,exactMetric,contract⟩ := Reference.exists_c1_reference ((show 3 ≤ 7 by decide).trans h7) reserved
  obtain ⟨P,a,apos,asmall,refSmooth,refImm,approx,derBound,material⟩ := elect lim exactMetric contract
  obtain ⟨seed,weight,weak,fields,r,rpos,hpos,inventory,_,C,_,_,old,_,bank,_,library,w,t,_,_,atRegion⟩ :=
    material
  have room : 0 < volume (univ : Set (Fin ((inventory.beforePulse+1)*colors n) → ℝ)) :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex
    (finCongr (show Module.finrank ℝ (CriticalEmbedding.E n) = n by simp [CriticalEmbedding.E]))
  let f₀ : inventory.Inputs → M → ℝ := fun _ _ ↦ 0
  have hf₀ : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j) := fun _ ↦ contMDiff_const
  let raw' := affineGlobalField inventory.atlas f₀ (inventory.jetCoordinates t)
  have smoothRaw (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw' j) :=
    (hf₀ j).add (finiteJetField_contMDiff inventory.atlas (inventory.jetCoordinates t) j)
  let baseCoords : AllCoordinates n hpos (RemainingRegister n) (MasterRegister n) :=
    ((w,fun _ ↦ 1),initialMasterChoices n)
  obtain ⟨ρ,_,sf,_,θ,hθ,sw,_,prog,tubes,_,core,outerSet,d,ds,dw,sites,copies,χ,inner,layer,_,
    code,_,_,pick⟩ := atRegion univ room
  obtain ⟨z,m,_,candidate,_,_,_,coupled,_,_⟩ := pick 1 zero_lt_one univ isOpen_univ (mem_univ _)
  obtain ⟨hn,hz⟩ := candidate.2.2.2.2.2
  have buy := original_copy_firsts_and_election inventory z m 35 f₀ hf₀ t b g ρ sf θ sw core outerSet d ds
    baseCoords dw (materialPulseLower 4) (materialPulseUpper 4) 1 sites tubes (library.1 θ hθ)
    code C candidate copies coupled
  obtain ⟨indices,preferredAtlas,unitCut,charted⟩ :=
    exists_preferred_unit_bufferedScalarAtlas (n:=n) (M:=M)
  let parent : ↥indices → M := fun i ↦ i.val
  let rowNames := inventoryMeasuredRowNames inventory
  let tensor := registeredMaterialTensor n
  let eb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let met := registeredStressCoordinateMetric n
  obtain ⟨ε,hε,⟨solved,pulseGeometry,rotation,prices⟩,firsts⟩ := buy 1 zero_lt_one
  have measured := BufferedGaussianProgram.to_measured_pencil
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames) (material:=tensor)
    unitCut refSmooth refImm inner prog.switch_smooth sites.layout.selector_smooth
    sites.layout.donor_smooth sites.layout.selector_plateau layer (@firsts) hn hz solved prices
    hSchur pulseGeometry rotation
  have preferred := BufferedMeasuredPencilProgram.preferred_gaussian_program
    (b:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    tensor parent charted refSmooth refImm sites.layout.donor_smooth
    prog.switch_smooth sites.layout.selector_smooth solved pulseGeometry measured
  have registered := PreferredMeasuredGaussianProgram.installed_radial_registered_budgets_with_pivot
    (basis₀:=b) («D»:=inventory) (raw:=raw') (hh:=hh) (seed:=seed) (rawSmooth:=smoothRaw)
    (core:=core) (copies:=copies) (atlas:=preferredAtlas) (names:=rowNames)
    (j₀:=tensor) (met:=met) (eb:=eb) (chart:=parent)
    (registeredStressCoordinateMetric_positive n) refSmooth refImm solved r pulseGeometry
    sites.layout.donor_smooth prog.switch_smooth sites.layout.selector_smooth
    charted unitCut (fun i ↦ (inner i).1) (fun i ↦ (inner i).2) layer (@firsts) hn hz prices preferred
  obtain ⟨B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,installation⟩ := registered
  refine ⟨⟨h7,heightMap,hh,scale,posScale,reserved,chord,gap,bounds,lim,P,refSmooth,refImm,
    seed,weight,weak,fields,r,rpos,hpos,inventory,b,C,raw',smoothRaw,ρ,sf,θ,core,d,ds,copies,χ,code,
    z,m,ε,hε,pulseGeometry,indices,preferredAtlas,unitCut,charted,
    B',live,p,inBall,regular,rot,unit,reads,pair,complex,
    radius,posRadius,tolerance,posTol,fit,sampling,?_⟩,?_⟩
  · obtain ⟨book,δ₁,hδ,small,anchors,within,cash,tail⟩ := installation
    exact ⟨book,δ₁,hδ,small,anchors,within,⟨cash.1,cash.2.1⟩,tail⟩
  · exact installation

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot

/-- For the prescribed metric, elect the full charts before choosing the
rotation and retain the registered installation of those same samples. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    Nonempty (RegisteredRadialData g distance) := by
  obtain ⟨elected,_⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot g dimension
  exact ⟨elected⟩

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data



end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Convergence Endpoint Installation
open scoped BigOperators Classical ContDiff NNReal

variable {n k : ℕ}

/-- Pay two copies of the flight error for the observed projection
and one copy for the extra square in the masked Taylor error. -/
private theorem flight_three_powers {h θ d : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (nn : 0 ≤ θ) (one : θ ≤ 1) (d1 : d^2 ≤ 1) (lower : h^(9/8:ℝ) ≤ d^2)
    (P Q : ℕ) (order : 3*P ≤ Q+1) (cost : θ^P ≤ h^(9/8:ℝ)) :
    d^2*θ^(2*P) ≤ h^(2:ℝ) ∧ θ^(Q+1) ≤ θ^(2*P)*d^2 := by
  have two : θ^(2*P) ≤ h^(2:ℝ) := calc
    _ = θ^P*θ^P := by rw [two_mul,pow_add]
    _ ≤ h^(9/8:ℝ)*h^(9/8:ℝ) :=
      mul_le_mul cost cost (pow_nonneg nn _) (Real.rpow_nonneg hp.le _)
    _ = h^((9/8:ℝ)+9/8) := (Real.rpow_add hp _ _).symm
    _ ≤ h^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hp small (by norm_num)
  refine ⟨(mul_le_of_le_one_left (pow_nonneg nn (2*P)) d1).trans two,?_⟩
  calc
    θ^(Q+1) ≤ θ^(2*P+P) := pow_le_pow_of_le_one nn one (by omega)
    _ = θ^(2*P)*θ^P := pow_add _ _ _
    _ ≤ θ^(2*P)*d^2 := mul_le_mul_of_nonneg_left (cost.trans lower) (pow_nonneg nn _)

/-- The flight window is narrower than the standard-state buffer.
The two readings below use its actual radius on both bands. -/
def RegisteredFlightGain (par : PhysicalFeedbackParameters n k) (h : ℝ) : Prop :=
  let D := nativeGridFeedbackDepth n k
  let P := D-520+1
  let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
  0 < b ∧ b ≤ 1 ∧ ∀ x : ℝ, (x=blockExponent k ∨ x=blockExponent k+2*par.β) →
    let d := Real.sqrt (h^x)
    let θ := d/b
    0 < d ∧ d ≤ b ∧ d^2*θ^(2*P) ≤ h^(2:ℝ) ∧
    (∀ m : ℕ,
    let Q := m+3*D+2
    Q+1 ≤ quarticFeedbackOrder m D ∧ θ^(Q+1) ≤ θ^(2*P)*d^2) ∧
    ∀ m : ℕ,
    let Q := m+3*P
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k m) D (0:Fin 2).castSucc+3
    m+1 ≤ Q ∧ Q+1 ≤ quarticFeedbackOrder m D ∧ Q+2 ≤ J ∧ θ^(Q+1) ≤ θ^(2*P)*d^2

theorem exists_registered_flight_gain (par : PhysicalFeedbackParameters n k) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ h : ℝ, 0 < h → h ≤ cap → RegisteredFlightGain par h := by
  obtain ⟨cap,positive,small,spend⟩ :=
    exists_fixed_positive_primary_entry n k par 1 1 le_rfl zero_lt_one
  refine ⟨cap,positive,?_⟩
  intro h hp hcap
  unfold RegisteredFlightGain
  intro D P b
  have h1 := hcap.trans small
  have ep := blockExponent_pos k
  have bp : 0 < b := by dsimp only [b]; positivity
  have b1 : b ≤ 1 := by
    have low := Real.rpow_le_one hp.le h1 (show 0 ≤ blockExponent k/2-blockExponent k/640 by linarith only [ep])
    dsimp only [b]
    linarith only [low]
  refine ⟨bp,b1,?_⟩
  intro x band d θ
  have det : 0 ≤ par.detLoss := add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)
  have upper : x ≤ 9/8 := by
    have gap := par.sampling_ratio_gap
    unfold physicalFeedbackMargin at gap
    rcases band with eq | eq <;> rw [eq] <;> linarith only [det,gap,blockExponent_le k]
  have dp : 0 < d := Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)
  have wave : d^2 = h^x := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  have lower : h^(9/8:ℝ) ≤ d^2 := (Real.rpow_le_rpow_of_exponent_ge hp h1 upper).trans_eq wave.symm
  obtain ⟨bill,db⟩ := spend h hp hcap x band
  have cost : θ^P ≤ h^(9/8:ℝ) := by simpa only [one_mul] using bill
  have d1 : d^2 ≤ 1 := pow_le_one₀ dp.le (db.trans b1)
  have paid (m : ℕ) := flight_three_powers hp h1 (div_nonneg dp.le bp.le) ((div_le_one bp).2 db)
    d1 lower P (m+3*D+2) (by dsimp only [P]; omega) cost
  refine ⟨dp,db,(paid 0).1,?_,?_⟩
  · intro m Q
    refine ⟨?_,(paid m).2⟩
    change m+3*D+2+1 ≤ m+5+3*D
    omega
  intro m Q J
  have bound := flight_three_powers hp h1 (div_nonneg dp.le bp.le)
    ((div_le_one bp).2 db) d1 lower P Q (by dsimp only [Q]; omega) cost
  refine ⟨?_,?_,?_,bound.2⟩
  · dsimp only [Q,P]
    omega
  · change m+3*(D-520+1)+1 ≤ m+5+3*D
    omega
  · change m+3*(D-520+1)+2 ≤ m+(D-520)+3+2*(D+1)+3
    omega

/-- Decrease only the cluster allowance. All lattice, displacement
and collision receipts that used the original charges remain available. -/
theorem RegisteredRadialCharges.with_flight_gain (c : RegisteredRadialCharges)
    (par : ∀ k, PhysicalFeedbackParameters n k) :
    ∃ refined : RegisteredRadialCharges, refined.transferFee = c.transferFee ∧
      refined.tolerance = c.tolerance ∧
      ∀ {M I : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
        [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
        [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype I]
        (atlas : BufferedScalarAtlas I n M) (geometry : MixedPriceGeometry atlas)
        (k : ℕ) (slow joint eps h : ℝ), 0 < h →
        h ≤ (refined.cap atlas geometry (par k) slow joint eps : ℝ) →
        h ≤ (c.cap atlas geometry (par k) slow joint eps : ℝ) ∧ RegisteredFlightGain (par k) h := by
  choose threshold pos spend using fun k => exists_registered_flight_gain (par k)
  let refined : RegisteredRadialCharges := ⟨c.transferFee,c.tolerance,fun k slow joint eps =>
    ⟨min (c.clusterEntry k slow joint eps : ℝ) (threshold k),
      lt_min (c.clusterEntry k slow joint eps).property (pos k)⟩⟩
  refine ⟨refined,rfl,rfl,?_⟩
  intro M I top charts smooth haus compact closed finite atlas geometry k slow joint eps h hp paid
  have read := (refined.cap_iff atlas geometry (par k) slow joint eps h).mp paid
  have both : h ≤ (c.clusterEntry k slow joint eps : ℝ) ∧ h ≤ threshold k :=
    le_min_iff.mp read.1
  exact ⟨(c.cap_iff atlas geometry (par k) slow joint eps h).mpr ⟨both.1,read.2⟩,
    spend k h hp both.2⟩

#print axioms RegisteredRadialCharges.with_flight_gain

/-- A power loss strictly below seven eighths can be reserved before
the individual prices are read. Only the final numerical ceiling is chosen
after the price. -/
private theorem registered_pay_tail
    {h u a W mass : ℝ} (hp : 0 < h) (pos : 0 < u) (loss : a < 7/8)
    (small : h ≤ u^((2:ℝ)/(7/8-a))) (nn : 0 ≤ W)
    (budget : W*u ≤ 1) (bound : mass ≤ W*h^(-a)) :
    mass*h^(7/8:ℝ) ≤ u := by
  have gap : 0 < (7/8:ℝ)-a := sub_pos.mpr loss
  have pay := Real.rpow_le_rpow hp.le small gap.le
  rw [← Real.rpow_mul pos.le,div_mul_cancel₀ _ gap.ne',
    show (2:ℝ)=(1:ℝ)+1 by norm_num,Real.rpow_add pos,Real.rpow_one] at pay
  calc
    _ ≤ (W*h^(-a))*h^(7/8:ℝ) :=
      mul_le_mul_of_nonneg_right bound (Real.rpow_pos_of_pos hp _).le
    _ = W*h^((7/8:ℝ)-a) := by
      rw [mul_assoc,← Real.rpow_add hp,sub_eq_add_neg,add_comm (-a)]
    _ ≤ W*(u*u) := mul_le_mul_of_nonneg_left pay nn
    _ = (W*u)*u := (mul_assoc _ _ _).symm
    _ ≤ u := mul_le_of_le_one_left pos.le budget

/-- A tighter cluster entry leaves the lattice tariff and the displacement
tolerance unchanged. The new power is paid at the same stage and angle. -/
def RegisteredRadialCharges.reserve_mass (c : RegisteredRadialCharges) (a : ℕ → ℝ) :
    RegisteredRadialCharges :=
  ⟨c.transferFee,c.tolerance,fun k slow joint u =>
    if hu : 0 < u then
      ⟨min (c.clusterEntry k slow joint u : ℝ) (u^((2:ℝ)/(7/8-a k))),
        lt_min (c.clusterEntry k slow joint u).property (Real.rpow_pos_of_pos hu _)⟩
    else c.clusterEntry k slow joint u⟩

theorem RegisteredRadialCharges.read_reserved_mass (c : RegisteredRadialCharges) (a : ℕ → ℝ)
    {M I : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype I]
    (atlas : BufferedScalarAtlas I n M) (geometry : MixedPriceGeometry atlas)
    (par : PhysicalFeedbackParameters n k) (slow joint u h : ℝ)
    (hu : 0 < u) (hp : 0 < h) (loss : a k < 7/8)
    (entry : h ≤ ((c.reserve_mass a).cap atlas geometry par slow joint u : ℝ)) :
    h ≤ (c.cap atlas geometry par slow joint u : ℝ) ∧
    ∀ W mass : ℝ, 0 ≤ W → W*u ≤ 1 → mass ≤ W*h^(-a k) → mass*h^(7/8:ℝ) ≤ u := by
  obtain ⟨start,lattice⟩ := ((c.reserve_mass a).cap_iff atlas geometry par slow joint u h).mp entry
  simp only [reserve_mass,dif_pos hu] at start
  obtain ⟨first,second⟩ := le_min_iff.mp start
  refine ⟨(c.cap_iff atlas geometry par slow joint u h).mpr ⟨first,lattice⟩,?_⟩
  exact fun _ _ nn fits bound => registered_pay_tail hp hu loss second nn fits bound

#print axioms RegisteredRadialCharges.read_reserved_mass

/-- The zeroth price is already known. Later ceilings may be picked
after receiving the corresponding rows and inverse costs. -/
theorem registered_price_ceilings (W : ℕ → ℝ) {eps : ℝ} (pos : 0 < eps)
    (first : W 0 * eps ≤ 1) :
    ∃ u : ℕ → ℝ, (∀ k, 0 < u k) ∧ u 0 = eps ∧ ∀ k, W k * u k ≤ 1 := by
  let u := fun k : ℕ => if k = 0 then eps else 1 / max 1 (W k)
  have good (k : ℕ) : 0 < max 1 (W k) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨u,?_,if_pos rfl,?_⟩
  · intro k
    by_cases h : k = 0
    · simpa only [u,if_pos h] using pos
    · simp only [u,if_neg h]
      exact div_pos zero_lt_one (good k)
  · intro k
    by_cases h : k = 0
    · subst k
      simpa only [u,if_pos rfl] using first
    · simp only [u,if_neg h,← mul_div_assoc,mul_one]
      exact (div_le_one (good k)).mpr (le_max_right _ _)

#print axioms registered_price_ceilings


end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- Generate the three later weights from the chosen primary and the selected
grid sources. The middle solve needs only its nonzero words. The final source
can use the normalized fourth tensor of the realized second and third weights. -/
theorem spatial_generation_of_selected_primary
    {ι J S F M : Type*} {n q : ℕ} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (o : ι → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (stencil : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
    {K₀ E₀ : ℝ≥0} (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀)
    (same : primary.selected = U) (zero : U.weight.mean = 0)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a) :
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let R := fun i : Fin 3 => (raw i).buffered
    let P := nativeGridFeedbackParameters (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate ι n)
    let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M)
      j dual basis m d R Q (nativeGridCountRate ι n)
    let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M)
      j dual basis r m d R Q (nativeGridCountRate ι n) P
    let order := quarticFeedbackSourceOrder m d
    let stage := fun (i : Fin 3) (V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) =>
      MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))) (q:=q)
        j dual basis L (R i) (rates i) (quarticFeedbackBase m d i) d U V U i cover
    let source := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) =>
      SelectedMaterialGridForcing (q:=q) j dual basis site phase wave r m raw cost o b box U cover V Z i
    (b:ℝ) ≤ 1 →
    (∀ y, y = blockExponent r ∨ y = blockExponent r + 2*P.β → Real.sqrt (site.amplitude^y) ≤ b) →
    site.exponent = blockExponent r + 2*P.β →
    site.amplitude ≤ prepaidGridCap (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M) j dual basis r m d R Q →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), (y = blockExponent r ∨ y = blockExponent r + 2*P.β) →
      ∀ a z, z ∈ L.obs a →
        let w : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        L.observedVelocityWindow U a (order i) w (book.2 0) (P.β+P.η) 0 z) →
    source U U 0 →
    (∀ s : stage 0 U, MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m raw cost o b box U cover
        (s.output j dual basis) U 1) →
    (∀ (s : stage 0 U) (t : stage 1 (s.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t →
      (t.output j dual basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor L U (s.output j dual basis) (t.output j dual basis)
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let w : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
        Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let rate := quarticGramSeedRate (order 2) (book.2 0) (book.2 1) (book.2 2) 2
      (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M (E n), ob ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (source (s.output j dual basis) (t.output j dual basis) 2)) →
    ∃ (φ : (ℕ ⊕ ℕ) → M → ℝ) (ω : (ℕ ⊕ ℕ) → ℝ) (cuts : Finset (Fin n → ℤ))
      (entry : PrimaryFeedbackComponents (site.withMaterialPhases φ ω) m K₀ E₀)
      (atlas : MixedPrimaryCover (site.withMaterialPhases φ ω) entry.selected),
      atlas.countRate ≤ cost.primaryCount.coefficient ∧
      Nonempty (SpatialQuarticHistory (q:=q) j dual basis site φ ω r m inverse cost cuts entry.selected atlas) := by
  subst U
  let U := primary.selected
  intro L d Q raw R P book rates order stage source small fits width cap loss velocity
    firstData secondWords fourthData
  obtain ⟨s,hs,t,ht,_,v,hv⟩ := exists_selected_history_with_zero_cubic_mean (q:=q)
    j dual basis site phase wave r m raw cost o b box stencil U cover small fits width cap
    many loss carry velocity firstData zero secondWords
    (fun s t hs ht cubic => fourthData s t hs ht cubic
      (MaterialGridReturn.normalized_fourth_tensor_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2))
      (MaterialGridReturn.normalized_fourth_tensor_regular_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2)))
  have history : SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box U cover :=
    ⟨s,hs,t,ht,v,hv⟩
  exact ⟨phase,wave,box,primary,cover,many,⟨history⟩⟩

#print axioms spatial_generation_of_selected_primary

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped ContDiff Topology NNReal

/-- Consume one generated spatial history on this state. Its cover belongs
to the selected primary. Its three later weights use the same windows and
the same price schedule as the chosen physical blocks. -/
theorem physicalQuarticPacketSolve_of_spatial_generation
    {ι J S F M : Type*} {n q : ℕ} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas ι n M)
    (geometry : MixedPriceGeometry atlas) (inverse : ℕ → Fin 3 → MixedInverseRates)
    (cost : ℕ → NativeGridSeedCosts) (primaryK primaryFee : ℕ → ℝ≥0)
    (chosen : PhysicalTransferBlocks atlas) (centers : ι → E n)
    (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
    (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (phase₀ : ι → (ℕ ⊕ ℕ) → E n → ℝ) (wave₀ : ι → (ℕ ⊕ ℕ) → ℝ) :
    let grade := fun k => Checks.outputGrade (blockExponent (k+1))
    let book := fun k m => spatialFeedbackPrices (q:=q) j dual basis atlas geometry k m (inverse k) (cost k)
    let K := fun k m => (Fin.cases (primaryK k) (fun i => (book k m i).1.toNNReal) : Fin 4 → ℝ≥0)
    let fee := fun k m => (Fin.cases (primaryFee k) (fun i => (book k m i).2.toNNReal) : Fin 4 → ℝ≥0)
    QuarticBlockPrices chosen
      (fun k => quarticBlockComparisonPrice (grade k) (K k (grade k)) (fee k (grade k)))
      (fun k => quarticBlockVelocityPrice (K k (grade k))) →
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ μpos μone r sampling.β sampling.beta_pos.le sampling.fine_width state phase₀ wave₀
    (∃ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (box : Finset (Fin n → ℤ))
       (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (primaryK r) (primaryFee r))
       (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
       cover.countRate ≤ (cost r).primaryCount.coefficient ∧
       Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m
         (inverse r) (cost r) box primary.selected cover)) →
    PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ) r sampling.β state := by
  intro grade book K fee prices m site generation
  obtain ⟨phase,wave,box,primary,cover,many,⟨history⟩⟩ := generation
  let windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ) := ⟨geometry,phase₀,wave₀⟩
  obtain ⟨selected,raw⟩ := reached_quartic_components_of_spatial_history (q:=q)
    j dual basis atlas chosen centers e small g Fout smooth μ μpos μone r sampling windows
    (inverse r) (cost r) (primaryK r) (primaryFee r) state phase wave box primary cover many history
  have same : m = grade r := (prices (r+1)).1
  have velocity : quarticBlockVelocityPrice (K r m) ≤ (chosen.block r).velocityPrice := by
    rw [same]
    exact (prices r).2.2.2.ge
  have comparison : quarticBlockComparisonPrice m (K r m) (fee r m) ≤ (chosen.block r).comparisonPrice := by
    rw [same]
    exact (prices r).2.2.1.ge
  exact physicalQuarticPacketSolve_of_components atlas centers e small chosen.block g Fout
    ((e:ℝ)*μ) r sampling.β state (K r m) (fee r m) velocity comparison (selected:=selected) raw

#print axioms physicalQuarticPacketSolve_of_spatial_generation

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Reference Endpoint Convergence Convergence.Smoothing Correction.Phase1 Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {L : Type*} [Fintype L]

/-- The window purchased for the preferred chart contains the entire
support of its partition row, with the original chart and atlas. -/
theorem registered_geometry_carries
    (atlas : BufferedScalarAtlas L n M) (chart : L → M)
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i))
    (geometry : MixedPriceGeometry atlas)
    (cover : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) (i : L) :
    tsupport (atlas.part i) ⊆ geometry.window i := by
  intro x hx
  have inside := atlas.subordinate i hx
  have one : atlas.cutoff i (atlas.chart i x) = 1 :=
    atlas.plateau i x hx (Metric.mem_ball_self atlas.radius_pos)
  apply interior_subset
  apply cover i
  refine ⟨atlas.chart i x,subset_tsupport _ (one.trans_ne one_ne_zero),?_⟩
  change (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)).symm (atlas.chart i x) = x
  exact (congrArg (fun e : PartialEquiv M (CriticalEmbedding.E n) => e.symm (atlas.chart i x))
    (charts i)).symm.trans ((atlas.chart i).left_inv inside)

#print axioms registered_geometry_carries

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
noncomputable section
open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

/-- Only for the outgoing width and the independent fourth correction.
The determinant and quadrature exponents of the earlier frequency bands are unchanged. -/
def fourthExitSlope (r : ℕ) : ℝ := blockExponent r / 8192

theorem fourthExitSlope_spec (r : ℕ) :
    0 < fourthExitSlope r ∧ 2 * fourthExitSlope r ≤ blockExponent r / 4096 :=
  ⟨div_pos (blockExponent_pos r) (by norm_num), by unfold fourthExitSlope; linarith⟩

theorem fourthExitSlope_order (n r m : ℕ) :
    let e := blockExponent r
    let d := nativeGridFeedbackDepth n r
    let p := d - 520
    m + p + 5 ≤ quarticFeedbackSourceOrder m d 2 ∧
    1/8 + 3*e + e/32 + 1/40 < ((p+1:ℕ):ℝ) * fourthExitSlope r := by
  intro e d p
  have paid := (nativeGridFeedbackDepth_spec n r).1
  change 4 < ((d+1:ℕ):ℝ) * ((32/10000)*e) at paid
  have he : e ≤ 1/32768 := blockExponent_le r
  have hd : 520 ≤ d := by
    by_contra! small
    have cap : ((d+1:ℕ):ℝ) ≤ 520 := by exact_mod_cast (show d+1 ≤ 520 by omega)
    have hit := mul_le_mul_of_nonneg_right cap (show 0 ≤ (32/10000)*e from
      mul_nonneg (by norm_num) (blockExponent_pos r).le)
    linarith only [hit,paid,he]
  have count : ((d+1:ℕ):ℝ) = ((p+1:ℕ):ℝ) + 520 := by
    dsimp only [p]
    exact_mod_cast (show d+1 = d-520+1+520 by omega)
  rw [count] at paid
  constructor
  · rw [(quarticFeedbackSourceOrder_values m d).2.2]
    dsimp only [p]
    omega
  · change _ < ((p+1:ℕ):ℝ) * (e/8192)
    linarith only [paid,he]

/-- The paid coarse order gives a spare power after undoing the normalization
of the fourth tensor. The domain widths here are square roots of wavelengths. -/
theorem fourthExitSlope_zero_price (n r : ℕ) {h : ℝ} (hh : 0 < h) (small : h ≤ 1) :
    let e := blockExponent r
    let p := nativeGridFeedbackDepth n r - 520
    let gain := (h^e)^(-3:ℝ)*h^(-(e/32))
    let coarse := Real.sqrt (h^e)
    let fine := Real.sqrt (h^(e + 2*fourthExitSlope r))
    gain * (fine / coarse)^(p+1) ≤ h^(1/8+1/40:ℝ) := by
  intro e p gain coarse fine
  have ratio : fine / coarse = h^(fourthExitSlope r) := by
    dsimp only [fine,coarse]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le,
      ← Real.rpow_mul hh.le, ← Real.rpow_sub hh]
    congr 1
    ring
  have order : 1/8 + 3*e + e/32 + 1/40 < ((p+1:ℕ):ℝ) * fourthExitSlope r :=
    (fourthExitSlope_order n r 0).2
  rw [ratio]
  dsimp only [gain]
  rw [← Real.rpow_natCast (h ^ fourthExitSlope r), ← Real.rpow_mul hh.le,
    ← Real.rpow_mul hh.le, ← Real.rpow_add hh, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh small
  linarith only [order]

theorem fourthExitSlope_width {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h : ℝ} (hh : 0 < h) (small : h ≤ 1) :
    h^(blockExponent r + 2*fourthExitSlope r) ≤ h^(blockExponent r + 2*P.β) :=
  Real.rpow_le_rpow_of_exponent_ge hh small
    (by unfold fourthExitSlope; linarith only [P.fine_width])

#print axioms fourthExitSlope_order
#print axioms fourthExitSlope_zero_price
#print axioms fourthExitSlope_width
end CriticalEmbedding.Convergence
end


noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Reference Endpoint Convergence Convergence.Smoothing Correction.Phase1 Installation
open Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open scoped ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {L : Type*} [Fintype L]

/-- The exit comparison uses only this upper bound. Angular prices
and the material determinant still read the original parameters. -/
abbrev RegisteredExitRule (d : ℕ) :=
  ∀ k : ℕ, PhysicalFeedbackParameters d k → {x : ℝ // 0 ≤ x ∧ 2*x ≤ blockExponent k / 4096}

def registeredOriginalExit (d : ℕ) : RegisteredExitRule d :=
  fun _ p => ⟨p.β,p.beta_pos.le,p.fine_width⟩

def registeredFineExit (d : ℕ) : RegisteredExitRule d :=
  fun k _ => ⟨fourthExitSlope k,(fourthExitSlope_spec k).1.le,(fourthExitSlope_spec k).2⟩


/-- The endpoint first reserves the height margins. On the chosen blocks,
the same terminal map supplies the reference rows of each incoming state.
A packet solve on these states suffices for the physical series at that
map, with the analytic budget restricted by the installed amplitude. -/
theorem exists_registered_quartic_return_using (route : RegisteredExitRule n)
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    let spec := installedQuarticAmplitude_spec atlas chosen initial hp room positive
    let σ := (e:ℝ)*μ
    let β := fun k => (route k (parAt k) : ℝ)
    let cap := finiteExitCap atlas chosen caps room positive
    let clipped := fun k => min (caps k) h₀
    ∃ C ≥ (0:ℝ), InstalledReferenceRows atlas chosen.block centers e Fout h₀
      (fun _ _ => C) (fun _ _ => C) ∧
    ((∀ k (state : PhysicalIterationState (n:=n) (M:=M)),
       PhysicalIterationStandard atlas centers e small chosen.block g Fout σ k state →
       state.amplitude ≤ h₀ → state.amplitude ≤ cap k → ‖state.low atlas centers e‖ < room →
       IncomingReferenceRows atlas chosen.block centers e Fout (fun _ _ => C) (fun _ _ => C) k state →
       PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout σ k (β k) state) →
     FixedScaleQuarticResult atlas chosen.block g Fout centers e small μ β
       (finiteExitCap atlas chosen clipped room positive) room h₀ spec.1 spec.2.1 ∧
     ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) := by
  obtain ⟨price,pricePos,endpoint⟩ := exists_observed_fixed_quartic_endpoint g g atlas cutoff
  obtain ⟨reserve,reservePos,chord,value,run⟩ :=
    endpoint (criticalHeightReadout n h₇) (half_pos cbPos) (half_pos dbPos)
  refine ⟨price,pricePos,reserve,reservePos,chord,value,?_⟩
  intro comparison velocity chosen observed room positive fits initial hp parAt
    height₀ Fout e μ μpos μone installed centers small caps capsPos atZero table
    h₀ spec σ β cap clipped
  obtain ⟨_,_,entered,_,_,_⟩ := installed.2.2.2.2 centers
  have standard : PhysicalIterationStandard atlas centers e small chosen.block g Fout σ 0
      (PhysicalIterationState.first h₀ spec.1 spec.2.1) := entered.1
  have first : h₀ ≤ cap 0 := by
    change h₀ ≤ finiteExitCap atlas chosen caps room positive 0
    rw [finiteExitCap_congr_at atlas chosen caps initial room positive 0 atZero]
    exact entered.2.2.2.1
  obtain ⟨C,hC,rows⟩ := exists_measured_installed_reference_rows atlas chosen.block centers e
    Fout installed.1 spec.1.le spec.2.1.le
  refine ⟨C,hC,rows,?_⟩
  intro solve
  obtain ⟨paid,start,available⟩ :=
    quarticReturnAvailable_at_installed_amplitude atlas chosen centers e small g Fout σ β caps
      capsPos room positive h₀ spec.1 first (fun k state std init exit low =>
        solve k state std init exit low (table.at_amplitude (r:=k) (p:=state) rows init exit))
  have result := run comparison velocity chosen observed room positive fits clipped β paid
    (fun k => (route k (parAt k)).property.1) (fun k => (route k (parAt k)).property.2)
    Fout installed.1 centers e small μ μpos μone h₀ spec.1 spec.2.1
    standard start available installed.2.2.1
  obtain ⟨H,witness⟩ := result
  exact ⟨⟨H,witness⟩,installedQuarticSeries Fout H.state e μ,witness⟩


#print axioms exists_registered_quartic_return_using

theorem exists_registered_quartic_return
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    let spec := installedQuarticAmplitude_spec atlas chosen initial hp room positive
    let σ := (e:ℝ)*μ
    let β := fun k => (parAt k).β
    let cap := finiteExitCap atlas chosen caps room positive
    let clipped := fun k => min (caps k) h₀
    ∃ C ≥ (0:ℝ), InstalledReferenceRows atlas chosen.block centers e Fout h₀
      (fun _ _ => C) (fun _ _ => C) ∧
    ((∀ k (state : PhysicalIterationState (n:=n) (M:=M)),
       PhysicalIterationStandard atlas centers e small chosen.block g Fout σ k state →
       state.amplitude ≤ h₀ → state.amplitude ≤ cap k → ‖state.low atlas centers e‖ < room →
       IncomingReferenceRows atlas chosen.block centers e Fout (fun _ _ => C) (fun _ _ => C) k state →
       PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout σ k (β k) state) →
     FixedScaleQuarticResult atlas chosen.block g Fout centers e small μ β
       (finiteExitCap atlas chosen clipped room positive) room h₀ spec.1 spec.2.1 ∧
     ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) := by
  exact exists_registered_quartic_return_using (registeredOriginalExit n) g h₇ atlas cutoff cbPos dbPos
#print axioms exists_registered_quartic_return

/-- The incoming reference data, prices and cutoffs all belong to a single
state. Even the zeroth stage must enter through the actual installed cap. -/
structure RegisteredFailedStage
    (atlas : BufferedScalarAtlas L n M) (chosen : PhysicalTransferBlocks atlas)
    (centers : L → CriticalEmbedding.E n) (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
    (σ : ℝ) (β : ℕ → ℝ) (h₀ room : ℝ) (cap : ℕ → ℝ) where
  C : ℝ
  nonneg : 0 ≤ C
  reference : InstalledReferenceRows atlas chosen.block centers e Fout h₀
    (fun _ _ => C) (fun _ _ => C)
  stage : ℕ
  state : PhysicalIterationState (n:=n) (M:=M)
  standard : PhysicalIterationStandard atlas centers e small chosen.block g Fout σ stage state
  initial : state.amplitude ≤ h₀
  exit : state.amplitude ≤ cap stage
  low : ‖state.low atlas centers e‖ < room
  rows : IncomingReferenceRows atlas chosen.block centers e Fout
    (fun _ _ => C) (fun _ _ => C) stage state
  failure : ¬ PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout σ stage (β stage) state

theorem RegisteredFailedStage.payment
    {atlas : BufferedScalarAtlas L n M} {chosen : PhysicalTransferBlocks atlas}
    {centers : L → CriticalEmbedding.E n} {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fout : M → CriticalEmbedding.E (criticalDim n)}
    {σ : ℝ} {β : ℕ → ℝ} {h₀ room : ℝ} {cap : ℕ → ℝ}
    (failure : RegisteredFailedStage atlas chosen centers e small g Fout σ β h₀ room cap)
    {P : ℕ → ℝ → Prop}
    (paid : ∀ k : ℕ, let entry := if k = 0 then h₀ else cap k
      0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry → P k h) :
    P failure.stage failure.state.amplitude := by
  apply (paid failure.stage).2 _ failure.state.positive
  split
  · exact failure.initial
  · exact failure.exit

theorem exists_registered_obstruction_using (route : RegisteredExitRule n)
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    Nonempty (RegisteredFailedStage atlas chosen centers e small g Fout ((e:ℝ)*μ)
      (fun k => (route k (parAt k) : ℝ)) h₀ room (finiteExitCap atlas chosen caps room positive)) := by
  obtain ⟨price,hprice,reserve,hres,chord,value,run⟩ :=
    exists_registered_quartic_return_using route g h₇ atlas cutoff cbPos dbPos
  refine ⟨price,hprice,reserve,hres,chord,value,?_⟩
  intro comparison velocity chosen observed room positive fits initial hp parAt
    height₀ Fout e μ μpos μone installed centers small caps capsPos atZero table h₀
  obtain ⟨C,hC,rows,close⟩ := run comparison velocity chosen observed room positive fits
    initial hp parAt height₀ Fout e μ μpos μone installed centers small caps capsPos atZero table
  by_contra none
  apply absent
  refine (close ?_).2
  intro k state std entered exited low inc
  by_contra noSolve
  exact none ⟨⟨C,hC,rows,k,state,std,entered,exited,low,inc,noSolve⟩⟩

#print axioms RegisteredFailedStage.payment

#print axioms exists_registered_obstruction_using

theorem exists_registered_obstruction
    (g : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
    (atlas : BufferedScalarAtlas L n M) (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    {cb db : ℝ} (cbPos : 0 < cb) (dbPos : 0 < db)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    ∃ price > (0:ℝ), ∃ reserve > (0:ℝ),
    (‖criticalHeightReadout n h₇‖*price)*reserve < cb/2 ∧
    2*((‖criticalHeightReadout n h₇‖*price)*reserve) < db/2 ∧
    ∀ comparison velocity : ℕ → ℝ≥0, ∀ chosen : PhysicalTransferBlocks atlas,
    ObservedQuarticBlockPrices chosen comparison velocity →
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ reserve →
    ∀ initial : ℕ → ℝ, ∀ hp : (∀ k, 0 < initial k),
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k)
      (height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
      (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : {v : ℝ // 0 < v}) (μ : ℝ), 0 < μ → μ ≤ 1 →
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e μ →
    ∀ (centers : L → CriticalEmbedding.E n) (small : (e:ℝ) ≤ 1) (caps : ℕ → ℝ),
    (∀ k, 0 < caps k) → caps 0 = initial 0 →
    EndpointReferenceTable atlas chosen centers e Fout caps room positive →
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    Nonempty (RegisteredFailedStage atlas chosen centers e small g Fout ((e:ℝ)*μ)
      (fun k => (parAt k).β) h₀ room (finiteExitCap atlas chosen caps room positive)) := by
  exact exists_registered_obstruction_using (registeredOriginalExit n) g h₇ atlas cutoff cbPos dbPos absent
#print axioms exists_registered_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  PolynomialEndpoint
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 SignedPencils.P04
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {pos : 0 < n} {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds χ : RetainedSite n («D».beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
  {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) f}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {g₀ : Reference.Draft.Metric n M} {h₇ : 7 ≤ n}
  {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ} {dist : M → M → ℝ}
  {cb db : ℝ} {lim : M → ReferenceAmbient n}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {core : RetainedSite n («D».beforePulse+1) → Set M}
  {copies : ClosedCopyPrograms «D».name core d ds}
  {L : Type*} [Fintype L]

open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- The reader and the two-band moment comparison fit at every elected grade. -/
theorem registered_radial_order_bounds (n k grade : ℕ) :
    let depth := nativeGridFeedbackDepth n k
    let p := depth-520
    let N := quarticFeedbackBase grade depth (0:Fin 2).castSucc
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k grade)
      depth (0:Fin 2).castSucc+3
    N+p+5 ≤ J ∧ max 1 (J+513)+1 ≤ quarticFeedbackOrder grade depth := by
  intro depth p N J
  have orders := (PaidMaterialGrades.fixedFlight n).orders k grade
  have lower : 1 ≤ J := orders.1
  have upper : J+514 ≤ quarticFeedbackOrder grade depth := orders.2
  constructor
  · change grade+2*(depth+1)+p+5 ≤ grade+p+3+2*(depth+1)+3
    omega
  · omega

/-- Use the actual density width on both physical bands. The determinant
comparison can subsequently be used with any admissible row separation. -/
theorem OriginalChargedRowReturnAt.registered_width
    {n k : ℕ} {par : PhysicalFeedbackParameters n k} {C : {s:ℝ // 0<s}} {h : ℝ}
    (paid : OriginalChargedRowReturnAt par C h) :
    let e := blockExponent k
    let t := (1+32:ℝ)*h^(e/2-par.β-(e/640-par.β))
    let w := t/128
    w = (1+32:ℝ)*h^(e/2-e/640)/128 ∧
    0 < w ∧ w ≤ 1 ∧
    ∀ x : ℝ, (x=e ∨ x=e+2*par.β) →
      Real.sqrt (h^x) ≤ w ∧ ∀ Δ : ℝ, h^par.detLoss ≤ (C:ℝ)*Δ →
        Real.sqrt (h^x)/w ≤ Δ/2 := by
  intro e t w
  have scale : w = (1+32:ℝ)*h^(e/2-e/640)/128 := by
    dsimp only [w,t,e]
    rw [(physical_fixed_flight_loss par).2.2]
  refine ⟨scale,?_⟩
  rw [scale,show (1+32:ℝ)=33 by norm_num]
  have sep : h^par.detLoss ≤ (C:ℝ)*(h^par.detLoss/(C:ℝ)) := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ C.property.ne').symm.le
  have fixed := paid.2 _ e sep (.inl rfl)
  refine ⟨fixed.1,fixed.2.1,?_⟩
  intro x band
  exact ⟨(paid.2 _ x sep band).2.2.1,fun Δ enough => (paid.2 Δ x enough band).2.2.2⟩

#print axioms registered_radial_order_bounds
#print axioms OriginalChargedRowReturnAt.registered_width

/-- Use the same normalized row radius for the positive-width projection,
the masked Taylor correction and the determinant comparison. -/
theorem RegisteredFlightGain.observed_rows
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {C : {t : ℝ // 0 < t}} {h : ℝ}
    (gain : RegisteredFlightGain par h) (row : OriginalChargedRowReturnAt par C h)
    (m : ℕ) {x : ℝ} (band : x = blockExponent k ∨ x = blockExponent k + 2 * par.β) :
    let D := nativeGridFeedbackDepth n k
    let P := D-520+1
    let Q := m+3*P
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade k m) D (0:Fin 2).castSucc+3
    let t := (1+32:ℝ)*h^(blockExponent k/2-par.β-(blockExponent k/640-par.β))
    let b := t/128
    let d := Real.sqrt (h^x)
    0 < b ∧ b ≤ 1 ∧ 0 < d ∧ d ≤ b ∧ m+1 ≤ Q ∧ Q+1 ≤ quarticFeedbackOrder m D ∧
    Q+2 ≤ J ∧ d^2*(d/b)^(2*P) ≤ h^(2:ℝ) ∧ (d/b)^(Q+1) ≤ (d/b)^(2*P)*d^2 ∧
      ∀ Δ : ℝ, h^par.detLoss ≤ (C:ℝ)*Δ → d/b ≤ Δ/2 := by
  intro D P Q J t b d
  obtain ⟨scale,bp,b1,paid⟩ := row.registered_width
  have first := (paid x band).2
  obtain ⟨dp,db,source,_,orders⟩ := gain.2.2 x band
  obtain ⟨lo,hi,reader,taylor⟩ := orders m
  refine ⟨bp,b1,dp,(paid x band).1,lo,hi,reader,?_,?_,first⟩
  · rw [show b = _ from scale]
    exact source
  · rw [show b = _ from scale]
    exact taylor

#print axioms RegisteredFlightGain.observed_rows

/-- The constants may vary among the nodes. Only their weighted sum
must fit the price. Both mask-derivative terms belong in the model. -/
private theorem registered_sum_remainder
    {I : Type*} [Fintype I] (wt value model mask cost G : I → ℝ)
    {r h ε : ℝ} (hp : 0 < h) (hr : r ≤ h^(2:ℝ))
    (nonneg : ∀ i, 0 ≤ cost i) (decay : ∀ i, 0 ≤ G i)
    (localEstimate : ∀ i, ‖value i - model i‖ ≤ (mask i)^2 * (cost i * r * G i))
    (paid : (∑ i, ‖wt i‖ * (mask i)^2 * cost i * G i) * h^(7/8:ℝ) ≤ ε) :
    ‖(∑ i, wt i * value i) - ∑ i, wt i * model i‖ ≤ ε * h^(9/8:ℝ) := by
  let a := fun i => ‖wt i‖ * (mask i)^2 * cost i * G i
  have each (i : I) : ‖wt i * value i - wt i * model i‖ ≤ a i * h^(2:ℝ) := by
    rw [← mul_sub, norm_mul]
    have positive : 0 ≤ a i :=
      mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (nonneg i)) (decay i)
    calc
      _ ≤ ‖wt i‖ * ((mask i)^2 * (cost i * r * G i)) :=
        mul_le_mul_of_nonneg_left (localEstimate i) (norm_nonneg _)
      _ = a i * r := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr positive
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖wt i * value i - wt i * model i‖ := norm_sum_le _ _
    _ ≤ ∑ i, a i * h^(2:ℝ) := Finset.sum_le_sum fun i _ => each i
    _ = ((∑ i, a i) * h^(7/8:ℝ)) * h^(9/8:ℝ) := by
      rw [← Finset.sum_mul,mul_assoc,← Real.rpow_add hp,show (7/8:ℝ)+9/8=2 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_pos_of_pos hp _).le

/-- At the actual narrow reference width the Taylor tail costs the square
of the incoming amplitude. This statement applies separately to either band
and to any finite list of angular, radial and lattice nodes. -/
theorem RegisteredFlightGain.sum_masked_remainders
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {h : ℝ}
    (gain : RegisteredFlightGain par h) (hp : 0 < h) (m : ℕ)
    {x : ℝ} (band : x = blockExponent k ∨ x = blockExponent k + 2 * par.β)
    {I : Type*} [Fintype I] (wt value model mask cost G : I → ℝ)
    {eps : ℝ} (nonneg : ∀ i, 0 ≤ cost i) (decay : ∀ i, 0 ≤ G i) :
    let P := nativeGridFeedbackDepth n k-520+1
    let Q := m+3*P
    let b := 33*h^(blockExponent k/2-blockExponent k/640)/128
    let d := Real.sqrt (h^x)
    (∀ i, ‖value i - model i‖ ≤ (mask i)^2 * (cost i * (d/b)^(Q+1) * G i)) →
    (∑ i, ‖wt i‖ * (mask i)^2 * cost i * G i) * h^(7/8:ℝ) ≤ eps →
    ‖(∑ i, wt i * value i) - ∑ i, wt i * model i‖ ≤ eps * h^(9/8:ℝ) := by
  intro P Q b d localEstimate paid
  have bound : (d/b)^(Q+1) ≤ h^(2:ℝ) := by
    obtain ⟨_,_,a,_,p⟩ := gain.2.2 x band
    have hQ := (p m).2.2.2
    rw [show (1+32:ℝ) = 33 by norm_num] at a hQ
    exact hQ.trans ((mul_comm _ _).le.trans a)
  exact registered_sum_remainder wt value model mask cost G hp bound nonneg decay localEstimate paid

#print axioms RegisteredFlightGain.sum_masked_remainders

section RegisteredPlacedPrices
set_option backward.isDefEq.respectTransparency false
open PhysicalSiteSampling

local notation "V₀" => CriticalEmbedding.E n

/-- The annular exponent is fixed by the stage, before the amplitude,
the placement widths or the corrected angular rules are chosen. -/
def registeredExteriorDegree {k : ℕ} (par : PhysicalFeedbackParameters n k) : ℕ :=
  (exists_nat_gt ((2:ℝ)/par.β)).choose

theorem RegisteredFlightGain.placed_height
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {h : ℝ}
    (gain : RegisteredFlightGain par h) (hp : 0 < h) (hs : h ≤ 1) (m : ℕ)
    {x : ℝ} (band : x = blockExponent k ∨ x = blockExponent k+2*par.β) :
    let Q := m+3*(nativeGridFeedbackDepth n k-520+1)
    let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
    let d := Real.sqrt (h^x)
    let ρ := h^par.β
    ρ ∈ Ioc (0:ℝ) 1 ∧ (d/b)^(Q+1)+ρ^(registeredExteriorDegree par) ≤ 2*h^(2:ℝ) := by
  intro Q b d ρ
  obtain ⟨_,_,a,_,p⟩ := gain.2.2 x band
  have inner : (d/b)^(Q+1) ≤ h^(2:ℝ) := (p m).2.2.2.trans ((mul_comm _ _).le.trans a)
  have pay : 2 ≤ par.β * (registeredExteriorDegree par : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ par.beta_pos).mp (exists_nat_gt ((2:ℝ)/par.β)).choose_spec).le
  have outer : ρ^(registeredExteriorDegree par) ≤ h^(2:ℝ) := by
    unfold ρ
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hs pay
  rw [two_mul]
  exact ⟨⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one hp.le hs par.beta_pos.le⟩,add_le_add inner outer⟩

private theorem registered_node_sum
    {I : Type*} [Fintype I] (wt : I → ℝ) (nn : ∀ i, 0 ≤ wt i)
    (err : I → V₀ → ℝ) (m : ℕ) (δ : {s:ℝ // 0<s}) (fee : V₀ → ℝ)
    (point : ∀ i, ContDiff ℝ ∞ (err i) ∧ ∀ z, ∀ j ≤ m,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j (err i) z‖ ≤ fee z) :
    let total := fun z => ∑ i, wt i • err i z
    ContDiff ℝ ∞ total ∧ ∀ z, ∀ j ≤ m,
      (δ:ℝ)^j * ‖iteratedFDeriv ℝ j total z‖ ≤ (∑ i, wt i)*fee z := by
  intro total
  let piece := fun i z => wt i • err i z
  have reg (i) : ContDiff ℝ ∞ (piece i) := (point i).1.const_smul _
  refine ⟨ContDiff.sum (s:=Finset.univ) (fun i _ => reg i),?_⟩
  intro z j hj
  change _*‖iteratedFDeriv ℝ j (fun y => ∑ i, piece i y) z‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => (reg i).contDiffAt.of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold piece
  rw [iteratedFDeriv_const_smul_apply' ((point i).1.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_of_nonneg (nn i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((point i).2 z j hj) (nn i)

private theorem registered_grid_sum (count m : ℕ) (K : Set V₀) (ck : IsCompact K)
    (step d δ : {s:ℝ // 0<s}) (fine : (step:ℝ) ≤ d) (rate B : ℝ)
    (positive : 0 < rate) (nn : 0 ≤ B) :
    let sites := physicalLatticeSites K ck step
    let I := Fin count × ↥sites
    let enum := (Fintype.equivFin I).symm
    let center := fun l => physicalLatticeSite (step:ℝ) (enum l).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let lattice := (exists_original_physical_gaussian_lattice_mass n rate positive).choose
    ∀ row : Fin (Fintype.card I) → V₀ → ℝ,
    (∀ l, ContDiff ℝ ∞ (row l) ∧ ∀ z, ∀ j ≤ m, (δ:ℝ)^j*‖iteratedFDeriv ℝ j (row l) z‖ ≤
      jac*B*Real.exp (-rate*‖primaryOffset (center l) d z‖^2)) →
    let total := fun z => ∑ l, row l z
    ContDiff ℝ ∞ total ∧ WeightedJetBound m δ univ total ((count:ℝ)*B*lattice) := by
  intro sites I enum center jac lattice row point total
  have fee := (exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec
  refine ⟨ContDiff.sum (s:=Finset.univ) (fun l _ => (point l).1),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nn) fee.1.le,?_⟩
  intro j hj z _
  let φ := fun a : Fin n → ℤ => Real.exp (-rate*‖siteOffset d z (physicalLatticeSite (step:ℝ) a)‖^2)
  have mass : jac*(∑ a ∈ sites, φ a) ≤ lattice := fee.2 K ck step d z d.property fine
  let pay := fun a : I => jac*B*φ a.2.val
  have per (l) : (δ:ℝ)^j*‖iteratedFDeriv ℝ j (row l) z‖ ≤ pay (enum l) := (point l).2 z j hj
  unfold total
  rw [iteratedFDeriv_fun_sum_apply (fun l _ => (point l).1.contDiffAt.of_le (by simp))]
  calc
    _ ≤ (δ:ℝ)^j*∑ l, ‖iteratedFDeriv ℝ j (row l) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)
    _ ≤ ∑ l, pay (enum l) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ => per l
    _ = ∑ a : I, pay a := enum.sum_comp _
    _ = (count:ℝ)*B*(jac*∑ a ∈ sites, φ a) := by
      change (∑ a : Fin count × ↥sites, jac*B*φ a.2.val) = _
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_coe_sort,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (mul_nonneg (Nat.cast_nonneg _) nn)

private theorem registered_placed_strength
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare V₀} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : L → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (order p J : ℕ) (scalar : ℝ) (a : Fin (R i.val).packet.count)
    (d w : {s:ℝ // 0<s}) (small : (d:ℝ) ≤ w) (c : V₀) (hc : c ∈ (E₀.equation R i).domain)
    (fees : ℕ → ℝ × ℝ)
    (source : ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a z) (fees j).2) :
    max 0 (E₀.actualStrength R order p scalar i a d c) ≤ physicalDensityPolynomialFee p 0 fees := by
  let coef:=fun j:ℕ=>(E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a c
  have one : (d:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  have point (j : Fin (p+1)) : (d:ℝ)^j.val*coef j.val≤|(fees j.val).2| := by
    have h := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) c hc
    have weight : |(w:ℝ)^j.val*coef j.val| ≤ (fees j.val).2 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coef] using h
    calc
      _ ≤ |(d:ℝ)^j.val*coef j.val| := le_abs_self _
      _ = ((d:ℝ)/(w:ℝ))^j.val*|(w:ℝ)^j.val*coef j.val| := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos w.property,div_pow]
        field_simp [pow_ne_zero j.val w.property.ne'] <;> ring
      _ ≤ |(w:ℝ)^j.val*coef j.val| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le w.property.le) one)
      _ ≤ _ := weight.trans (le_abs_self _)
  have strength : E₀.actualStrength R order p scalar i a d c≤physicalDensityPolynomialFee p 0 fees := by
    simpa only [ReachedGaussianPartition.actualStrength,physicalDensityPolynomialFee,coef,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>point j)
  have nonneg : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  exact max_le nonneg strength

/-- The same spatial Jacobian, sheet density, positive strength and angular
weights as in the charged primary. The Gaussian lattice estimate pays every
center without charging the number of grid sites or angular nodes. -/
theorem RegisteredFlightGain.placed_room_jets
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {own : M → L}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare V₀} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : L → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body₁ : ∀ i, host i → ∀ k, Set (NativeMarkSource 96 k)} {r₀ : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h₀) (Hh:=host (own x))
      base (own x) j₁ met₁ (law₁ (own x)) (body₁ (own x)) r₀ x)
    (E₀ : ReachedGaussianPartition R) (i : ↥E₀.labels)
    (order p J m : ℕ) (scalar : ℝ) {k : ℕ} {par : PhysicalFeedbackParameters n k}
    {h : ℝ} (gain : RegisteredFlightGain par h) (hp : 0 < h) (hs : h ≤ 1)
    {x : ℝ} (band : x=blockExponent k ∨ x=blockExponent k+2*par.β)
    (w : {s:ℝ // 0<s}) (small : Real.sqrt (h^x) ≤ (w:ℝ)) (fees : ℕ → ℝ × ℝ)
    (source : ∀ a, ∀ j ≤ p, WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^j • (E₀.sharedTargets R order scalar j).densityRead R E₀ order j scalar i a z) (fees j).2)
    (mass : ℝ≥0) (lawMass : (E₀.gaussian R order i).law₀.real univ ≤ (mass:ℝ))
    (sheetMass : ∀ a, ((R i.val).packet.density a:ℝ) ≤ (mass:ℝ))
    (rate A : ℝ) (positive : 0 < rate) (ha : 0 ≤ A) :
    let Q := m+3*(nativeGridFeedbackDepth n k-520+1)
    let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
    let d := Real.sqrt (h^x)
    let ρ := h^par.β
    let step : {s:ℝ // 0<s} := ⟨d*ρ,mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x))
      (Real.rpow_pos_of_pos hp _)⟩
    let δ : {s:ℝ // 0<s} := ⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let I := E₀.chargedGridIndex R i step
    let key := (Fintype.equivFin I).symm
    let c := fun l => physicalLatticeSite (step:ℝ) (key l).2.val
    let coeff := fun l => ((step:ℝ)/d)^n*((R i.val).packet.density (key l).1:ℝ)*
      max 0 (E₀.actualStrength R order p scalar i (key l).1 d (c l))
    let lattice := (exists_original_physical_gaussian_lattice_mass n rate positive).choose
    let cost := ((R i.val).packet.count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*
      (A*(2*h^(2:ℝ))))*lattice
    ∀ atoms : Fin (Fintype.card I) → OriginalAngularAtoms (E₀.gaussian R order i).law₀,
    ∀ err : ∀ l, Fin (atoms l).count → V₀ → ℝ,
    (∀ l a, ContDiff ℝ ∞ (err l a) ∧ ∀ z, ∀ j ≤ m,
      (d^2)^j * ‖iteratedFDeriv ℝ j (err l a) z‖ ≤
        A*((d/b)^(Q+1)+ρ^(registeredExteriorDegree par))*Real.exp (-rate*‖primaryOffset (c l) d z‖^2)) →
    let total := fun z => ∑ l, ∑ a, ((atoms l).weight a * coeff l) • err l a z
    ContDiff ℝ ∞ total ∧ WeightedJetBound m δ univ total cost := by
  intro Q b d ρ step δ I key c coeff lattice cost atoms err point total
  obtain ⟨hr,flight⟩ := gain.placed_height hp hs m band
  have dp : 0 < d := Real.sqrt_pos.mpr δ.property
  have sq : d^2 = (δ:ℝ) := Real.sq_sqrt δ.property.le
  let width : {s:ℝ // 0<s} := ⟨d,dp⟩
  have fine : (step:ℝ) ≤ d := mul_le_of_le_one_right dp.le hr.2
  let jac := ((step:ℝ)/d)^n
  have jn : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le dp.le) _
  let price := physicalDensityPolynomialFee p 0 fees
  have pn : 0 ≤ price := by
    unfold price physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  let F₀ := A*(2*h^(2:ℝ))
  let B := (mass:ℝ)*mass*price*F₀
  have fn : 0 ≤ F₀ := mul_nonneg ha (by positivity)
  have bn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg mass.property mass.property) pn) fn
  let row := fun l z => ∑ a, ((atoms l).weight a*coeff l) • err l a z
  refine registered_grid_sum (R i.val).packet.count m
    (Metric.closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _)
    step width δ fine rate B positive bn row ?_
  intro l
  let a := (key l).1
  let D₀ := ((R i.val).packet.density a:ℝ)
  let strength := max 0 (E₀.actualStrength R order p scalar i a d (c l))
  have dn : 0 ≤ D₀ := ((R i.val).packet.density a).property
  have sn : 0 ≤ strength := le_max_left .. 
  have cn : 0 ≤ coeff l := mul_nonneg (mul_nonneg jn dn) sn
  have hc : c l ∈ (E₀.equation R i).domain := (E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (key l).2.property)
  have priceBound : strength ≤ price :=
    registered_placed_strength R E₀ i order p J scalar a width w small (c l) hc fees (source a)
  let weight := fun r => (atoms l).weight r*coeff l
  have wn (r) : 0 ≤ weight r := mul_nonneg ((atoms l).positive r).le cn
  have sum : (∑ r, weight r) ≤ (mass:ℝ)*(jac*mass*price) := by
    dsimp only [weight]
    rw [← Finset.sum_mul]
    exact mul_le_mul ((atoms l).mass.le.trans lawMass)
      (mul_le_mul (mul_le_mul_of_nonneg_left (sheetMass a) jn) priceBound sn
        (mul_nonneg jn mass.property)) cn mass.property
  let G := fun z => Real.exp (-rate*‖primaryOffset (c l) d z‖^2)
  have each (r) : ContDiff ℝ ∞ (err l r) ∧ ∀ z, ∀ j ≤ m,
      (δ:ℝ)^j*‖iteratedFDeriv ℝ j (err l r) z‖ ≤ F₀*G z := by
    refine ⟨(point l r).1,?_⟩
    intro z j hj
    rw [← sq]
    exact ((point l r).2 z j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left flight ha) (Real.exp_pos _).le)
  obtain ⟨reg,all⟩ := registered_node_sum weight wn (err l) m δ (fun z => F₀*G z) each
  refine ⟨reg,?_⟩
  intro z j hj
  apply (all z j hj).trans
  apply (mul_le_mul_of_nonneg_right sum (mul_nonneg fn (Real.exp_pos _).le)).trans
  change (mass:ℝ)*(jac*mass*price)*(F₀*G z) ≤ jac*B*G z
  unfold B
  exact le_of_eq (by ring)

#print axioms RegisteredFlightGain.placed_room_jets

end RegisteredPlacedPrices


section RegisteredMeasuredTensorPackets
set_option backward.isDefEq.respectTransparency false
open PhysicalSiteSampling CriticalEmbedding.Coefficients.Continuation
local notation "V₁" => CriticalEmbedding.E n

/-- A single room, at its own corrected atoms. The returned fields and
the retained Taylor terms come from the same selected history. Neither
the observer nor the grid index occurs in the Gaussian constants. -/
theorem ReachedGaussianPartition.registered_placed_tensor_sum
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare V₁} {met : S ≃L[ℝ] StrongDual ℝ S}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {q : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r δ₁ : ℝ} {hδ : 0 < δ₁} {small : δ₁ ≤ r}
    {book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=q) (fields:=fields) j₀ basis₀ chart
      met (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r}
    {bank : book.Anchors δ₁ hδ small}
    {qFrame : ℕ} {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L} {radius : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=qFrame)
      (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
        B' q (fun i x => (fields.2.1 i x).2) (chart (owner xm)) j₀
        g (originalCutoffBody atlas chart (owner xm)))
      site (owner xm) j₀ met
      (nativeRadialLaws (fun _ k => (volume:Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius xm)
    (E₀ : ReachedGaussianPartition R) (kept : E₀.width = fun x => (R x).radius/2)
    (i : ↥E₀.labels) (trace : OriginalRadialRoomTrace (δ₁:=δ₁) bank (R i.val) true)
    (imm : ∀ z ∈ (R i.val).normal.domain, Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : V₁ → M)) z))
    {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
    {k : ℕ} (par : PhysicalFeedbackParameters n k) (order s N : ℕ)
    (ε₀ : ℝ) (pos₀ : 0 < ε₀) :
    let P := (R i.val).packet
    let basis := chargedKernelBasis P
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let p := nativeGridFeedbackDepth n k-520
    let Q := N+3*(p+1)
    let depth := registeredExteriorDegree par
    ∃ (rate : ℝ) (positive : 0 < rate), ∃ A ≥ (0:ℝ), ∀ (h : ℝ) (hp : 0 < h), h ≤ 1 →
    RegisteredFlightGain par h → ∀ det : {v:ℝ // 0<v}, OriginalChargedRowReturnAt par det h →
    ∀ x : ℝ, (x=blockExponent k ∨ x=blockExponent k+2*par.β) →
    (∀ j, E₀.admitsBand R order par x h i j) →
    let b := (1+32:ℝ)*h^(blockExponent k/2-blockExponent k/640)/128
    let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp x)⟩
    let ρ₀ := h^par.β
    let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*ρ₀,mul_pos d₀.property (Real.rpow_pos_of_pos hp _)⟩
    let δ₀ : {s:ℝ // 0<s} := ⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let I := E₀.chargedGridIndex R i step
    let key := (Fintype.equivFin I).symm
    let c := fun g => physicalLatticeSite (step:ℝ) (key g).2.val
    ∀ w : {s:ℝ // 0<s}, (w:ℝ) = b → E₀.PhysicalBumps R w → (site.scale:ℝ) ≤ 1 →
    ∀ (J : ℕ) (scalar : ℝ) (fees : ℕ → ℝ × ℝ),
    (∀ j, ∀ r ≤ p, WeightedJetBound (J-r) w (E₀.equation R i).domain
      (fun z => (w:ℝ)^r • (E₀.sharedTargets R order scalar r).densityRead R E₀ order r scalar i j z) (fees r).2) →
    ∀ mass : ℝ≥0, (E₀.gaussian R order i).law₀.real univ ≤ (mass:ℝ) →
    (∀ j, (P.density j:ℝ) ≤ (mass:ℝ)) →
    let coeff := fun g => ((step:ℝ)/(d₀:ℝ))^n*(P.density (key g).1:ℝ)*
      max 0 (E₀.actualStrength R order p scalar i (key g).1 d₀ (c g))
    let lattice := (exists_original_physical_gaussian_lattice_mass n rate positive).choose
    let cost := (P.count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*
      (A*(2*h^(2:ℝ))))*lattice
    ∀ atoms : Fin (Fintype.card I) → OriginalAngularAtoms (E₀.gaussian R order i).law₀,
    (∀ g r, let j := (key g).1
      Endpoint.SpectralSeparated (P.fieldRatio j (c g) (P.key j ((atoms g).point r))) ε₀) →
    let certified := fun (g : Fin (Fintype.card I)) (r : Fin (atoms g).count)
        (U : FixedGaussianMaterial site) (model : Fin n → Fin n → V₁ → ℝ) =>
      let j := (key g).1
      let θ₀ := (atoms g).point r
      let D := chargedRadialKeys (P.sheet j) (P.arity j)
      let T := chargedJointMaterial P j D (trace.basis_eq (anchors:=bank) (q:=q))
        (fun y hy t => trace.sheet_kernel_dimension (anchors:=bank) (q:=q) j y hy t)
      let q₀ := (c g,D.lift (P.key j θ₀).val)
      U.source = owner i.val ∧ U.center = c g ∧ U.width = d₀ ∧
      U.frequency = (((E₀.gaussian R order i).menu j).mark θ₀ ((d₀:ℝ),c g)).frequency ∧
      ∃ (rank : ℕ) (probe : Matrix (Fin rank) (Fin n) ℂ)
        (cols : Matrix (Fin n) (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
      q₀ ∈ W.parameters ∧
      ∃ (η : V₁ → ℝ) (dom : q₀ ∈ T.domain)
        (B : PositiveForwardMaterial site (owner i.val) (R i.val).normal.stress site.σ
          (site.reference ∘ ((site.chart (owner i.val)).symm : V₁ → M)) (R i.val).normal.frame
          (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (T.hessian q₀)
          (T.sample q₀ dom).2.2.1 (T.sample q₀ dom).2.2.2.2.1 (T.frequency q₀)
          (T.history basis probe cols s q₀ dom) (R i.val).ground.cut η ρ₀ (c g) d₀),
      B.placed = U ∧
      ∀ a l : Fin n,
      let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
      model a l = fun y : V₁ => frechetTaylor (iteratedFDeriv ℝ 0 E₁) Q
        ((((0,(q₀,b)),c g) : (ℝ × ((V₁ × NativeMarkSource 96 (P.arity j)) × ℝ)) × V₁),y)
        (((d₀:ℝ)/b) • (((1,0),b • y),0)) 0
    let error := fun g (U : FixedGaussianMaterial site) (model : Fin n → Fin n → V₁ → ℝ) (a l : Fin n) (y : V₁) =>
      let u := EuclideanSpace.basisFun (Fin n) ℝ a
      let v := EuclideanSpace.basisFun (Fin n) ℝ l
      let w := primaryOffset (c g) d₀ y
      chargedMaskedGram U mask w u v -
        chargedMaskedModel U mask w u v (((R i.val).ground.cut (ρ₀ • w))^2*model a l w)
    ∃ (placed : ∀ g, Fin (atoms g).count → FixedGaussianMaterial site)
      (model : ∀ g, Fin (atoms g).count → Fin n → Fin n → V₁ → ℝ),
    (∀ g r, certified g r (placed g r) (model g r)) ∧
    ∀ a l : Fin n,
    let total := fun y => ∑ g, ∑ r, ((atoms g).weight r*coeff g) •
      error g (placed g r) (model g r) a l y
    ContDiff ℝ ∞ total ∧ WeightedJetBound N δ₀ univ total cost := by
  intro P basis mask p Q depth
  obtain ⟨rate,positive,A,ha,buy⟩ :=
    ReachedGaussianPartition.charged_registered_angles_tensor_jets
      (parameter:=q) (book₀:=book) (anchors₀:=bank) R E₀ kept i trace imm tensorBasis
      order s N Q depth ε₀ pos₀
  refine ⟨rate,positive,A,ha,?_⟩
  intro h hp hs gain det row x band admission b d₀ ρ₀ step δ₀ I key c w eq bumps one
    J scalar fees source mass lawMass sheetMass coeff lattice cost atoms separated certified error
  have each (g : Fin (Fintype.card I)) (r : Fin (atoms g).count) :
      ∃ (U : FixedGaussianMaterial site) (model : Fin n → Fin n → V₁ → ℝ),
      certified g r U model ∧ ∀ a l : Fin n, ContDiff ℝ ∞ (error g U model a l) ∧
      ∀ y, ∀ j ≤ N, ((d₀:ℝ)^2)^j*‖iteratedFDeriv ℝ j (error g U model a l) y‖ ≤
        A*(((d₀:ℝ)/b)^(Q+1)+ρ₀^depth)*Real.exp (-rate*‖primaryOffset (c g) d₀ y‖^2) := by
    let j := (key g).1
    let θ₀ := (atoms g).point r
    let D := chargedRadialKeys (P.sheet j) (P.arity j)
    let T := chargedJointMaterial P j D (trace.basis_eq (anchors:=bank) (q:=q))
      (fun y hy t => trace.sheet_kernel_dimension (anchors:=bank) (q:=q) j y hy t)
    let q₀ := (c g,D.lift (P.key j θ₀).val)
    obtain ⟨_,_,_,_,_,rank,probe,cols,W,hit,η,dom,B,src,center,width,freq,paid⟩ :=
      buy j k par h hp hs x band (admission j) det row (key g) θ₀ (separated g r)
    let model := fun (a l : Fin n) (y : V₁) => frechetTaylor (iteratedFDeriv ℝ 0
      (chargedReceiver tensorBasis T basis probe cols s a l)) Q
      ((((0,(q₀,b)),c g) : (ℝ × ((V₁ × NativeMarkSource 96 (P.arity j)) × ℝ)) × V₁),y)
      (((d₀:ℝ)/b) • (((1,0),b • y),0)) 0
    exact ⟨B.placed,model,⟨src,center,width,freq,rank,probe,cols,W,hit,η,dom,B,rfl,fun _ _ => rfl⟩,
      paid w eq bumps one⟩
  choose placed model declared good using each
  refine ⟨placed,model,declared,?_⟩
  intro a l
  have fits : Real.sqrt (h^x) ≤ (w:ℝ) := by
    rw [eq]
    exact (gain.2.2 x band).2.1
  exact RegisteredFlightGain.placed_room_jets R E₀ i order p J N scalar gain hp hs band
    w fits fees source mass lawMass sheetMass rate A positive ha atoms
    (fun g r => error g (placed g r) (model g r) a l) (fun g r => good g r a l)

#print axioms ReachedGaussianPartition.registered_placed_tensor_sum


/-- Read the source-chart bound with the numerical reserve supplied by the
registered stage. The expenditure remains explicit even if the Gaussian
rate and the history coefficients vary with the room. -/
theorem registered_placed_tensor_payment
    {h x ε loss W : ℝ} (hp : 0 < h)
    (reserve : ∀ U weight : ℝ, 0 ≤ U → U*ε ≤ 1 → weight ≤ U*h^(-loss) →
      weight*h^(7/8:ℝ) ≤ ε)
    (wn : 0 ≤ W) (budget : W*ε ≤ 1)
    (count N p : ℕ) (mass : ℝ≥0) (fees : ℕ → ℝ × ℝ) (A lattice : ℝ)
    (total : V₁ → ℝ) :
    let δ₀ : {s:ℝ // 0<s} := ⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let cost := (count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*
      (A*(2*h^(2:ℝ))))*lattice
    let factor := 2*(count:ℝ)*((mass:ℝ)*mass*physicalDensityPolynomialFee p 0 fees*A)*lattice
    WeightedJetBound N δ₀ univ total cost → factor ≤ W*h^(-loss) →
    WeightedJetBound N δ₀ univ total (ε*h^(9/8:ℝ)) := by
  intro δ₀ cost factor localJet bound
  have small : cost ≤ ε*h^(9/8:ℝ) := calc
    _ = factor*h^(2:ℝ) := by dsimp only [factor,cost]; ring
    _ = (factor*h^(7/8:ℝ))*h^(9/8:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hp,show (7/8:ℝ)+9/8=2 by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_right (reserve W factor wn budget bound) (Real.rpow_pos_of_pos hp _).le
  exact ⟨localJet.1.trans small,fun j hj z hz => (localJet.2 j hj z hz).trans small⟩

#print axioms registered_placed_tensor_payment

end RegisteredMeasuredTensorPackets



private theorem registered_first_eq {h k : ℝ}
    {hp : 0 < h} {hs : h < 1} {kp : 0 < k} {ks : k < 1} (same : h = k) :
    PhysicalIterationState.first (n:=n) (M:=M) h hp hs =
      PhysicalIterationState.first (n:=n) (M:=M) k kp ks := by
  subst k
  rfl

/-- All centers keep their entrance after spending the positive-stage
budgets. The terminal map, slope and finite installation are unchanged. -/
theorem EmbeddedMetricStart.registered_actual_caps
    {atlas : BufferedScalarAtlas L n M} {chosen : PhysicalTransferBlocks atlas}
    {initial : ℕ → ℝ} {hp : ∀ j, 0 < initial j} {room : ℝ} {positive : 0 < room}
    {height₀ : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
    {Fout : M → CriticalEmbedding.E (criticalDim n)}
    {e : Installation.FiniteInstallationFamily.Scale} {slope : ℝ}
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=hp) (guard:=room) (hg:=positive) height₀ cb db Fout e slope)
    (caps : ℕ → ℝ) (capsPos : ∀ j, 0 < caps j) (atZero : caps 0 = initial 0)
    (same : installedQuarticAmplitude atlas chosen caps room positive =
      installedQuarticAmplitude atlas chosen initial room positive) :
    EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=caps)
      (hα:=capsPos) (guard:=room) (hg:=positive) height₀ cb db Fout e slope := by
  obtain ⟨smooth,closed,margin,finite,enter⟩ := installed
  refine ⟨smooth,closed,margin,finite,?_⟩
  intro centers
  obtain ⟨small,table,entered,elliptic,zero,low⟩ := enter centers
  refine ⟨small,?_,?_⟩
  · intro i y hy j hj
    exact (table i y hy j hj).trans_eq same.symm
  · have old := installedQuarticAmplitude_spec atlas chosen initial hp room positive
    have fresh := installedQuarticAmplitude_spec atlas chosen caps capsPos room positive
    rw [registered_first_eq (n:=n) (M:=M) (hp:=fresh.1) (hs:=fresh.2.1)
      (kp:=old.1) (ks:=old.2.1) same]
    have paid : installedQuarticAmplitude atlas chosen initial room positive ≤
        finiteExitCap atlas chosen caps room positive 0 := by
      rw [finiteExitCap_congr_at atlas chosen caps initial room positive 0 atZero]
      exact entered.2.2.2.1
    exact ⟨⟨entered.1,entered.2.1,entered.2.2.1,paid,entered.2.2.2.2⟩,elliptic,zero,low⟩

#print axioms EmbeddedMetricStart.registered_actual_caps

private theorem registered_degree_schedule (parAt : ∀ k, PhysicalFeedbackParameters n k)
    (required : ℕ → ℝ) :
    ∃ degrees : ℕ → ℕ, ∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β := by
  choose d large using fun k : ℕ => exists_nat_gt (max (required k) (9/8:ℝ) / (parAt k).β)
  refine ⟨fun k => d k + 1,?_⟩
  intro k
  have more : (d k:ℝ) < ((d k+1+1:ℕ):ℝ) := by exact_mod_cast (show d k < d k+1+1 by omega)
  have gap := (div_lt_iff₀ (parAt k).beta_pos).mp ((large k).trans more)
  exact ⟨Nat.succ_pos _,(le_max_left _ _).trans_lt gap,(le_max_right _ _).trans_lt gap⟩

private theorem registered_charge_at {P : RegisteredRadialCharges → Prop}
    (paid : radialChargeRequest true P) (charges : RegisteredRadialCharges) : P charges := by
  change ∀ c, P c at paid
  exact paid charges

private theorem registered_row_at {entry h : ℝ} {P : Prop}
    (paid : registeredReturnAt true entry h P) : h ≤ entry ∧ P := paid

/-- Pass the installed immersion through a chart of this atlas. -/
private theorem registered_chart_derivative
    (F : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (inj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) F x))
    (ob : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (valid : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M) :
    ∀ z ∈ ob.target, Function.Injective
      (fderiv ℝ (F ∘ (ob.symm : CriticalEmbedding.E n → M)) z) := by
  intro z hz
  have charts : ob.MDifferentiable 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas valid).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas valid).mdifferentiableOn (by simp)⟩
  have inv : Function.Injective (inverseChartTangent ob z) :=
    (charts.symm.mfderiv_injective hz).comp (tangentSpaceCastModel 𝓘(ℝ,CriticalEmbedding.E n) z).symm.injective
  intro u v eq
  rw [fderiv_chart_repr_apply F ob valid hz ((smooth _).mdifferentiableAt (by simp)) u,
      fderiv_chart_repr_apply F ob valid hz ((smooth _).mdifferentiableAt (by simp)) v] at eq
  exact inv ((inj (ob.symm z))
    ((tangentSpaceCastModel 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) (F (ob.symm z))).injective eq))

/-- The measured source uses the smoothed reference of the same site. Its
immersion applies on the entire target of each physical chart. -/
theorem registered_sheet_immersion
    {atlas : BufferedScalarAtlas L n M} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {blocks : ℕ → TransferBlock}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {slope L₀ α₀ guard : ℝ}
    {stage order : ℕ} {state : PhysicalIterationState (n:=n) (M:=M)}
    (source : PhysicalCorrectionOrderAt atlas centers e blocks g Fout slope L₀ α₀ guard stage order state)
    (geometry : MixedPriceGeometry atlas) (small : (e:ℝ) ≤ 1)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (slopePos : 0 < slope) (slopeOne : slope ≤ 1) (par : PhysicalFeedbackParameters n stage)
    (phase : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave : L → (ℕ ⊕ ℕ) → ℝ) :
    let site := physicalMixedSite atlas geometry centers e small (blocks stage) g Fout smooth
      slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
    ∀ i z, z ∈ (site.chart i).target → Function.Injective
      (fderiv ℝ (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M)) z) := by
  intro site i
  exact registered_chart_derivative site.reference site.smooth (source.native_source small).2.1
    (site.chart i) (nativeChart_mem_maximalAtlas (atlas.smoothChart i) (centers i) e)

#print axioms registered_sheet_immersion

/-- Intersect the elected state budgets with the feedback budgets of the
same installation. The zeroth entry, reference table and both bands are
retained, along with the measured order for the smoothed reference. -/
theorem OriginalRadialPrimaryInstallationAt.registered_stage_receipts_with_source_at
    {keepPivot : Bool}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationAt keepPivot true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true keepPivot ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ held τ : ℝ, ∃ t : Fin («D».beforePulse+1) → ℝ,
    ∃ A price η : ℝ, ∃ u : M → ReferenceAmbient n,
    let rat := fun k : Fin «D».beforePulse => prefixRatio t k.castSucc
    let rp₀ := prefixRatio t (Fin.last «D».beforePulse)
    let rt₀ := totalRatio τ t
    let debit := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun _ _ => 1) rat rp₀ rt₀ held
    ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (debit.family (n:=n) A) A price η u,
    let slope := A*rt₀
    ∃ slopePos : 0 < slope, ∃ slopeOne : slope ≤ 1,
    ∃ (widths : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (pulse e : Installation.FiniteInstallationFamily.Scale),
    ∃ widthSmall : (e:ℝ) ≤ 1,
    let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s
      pl.immersive pl.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
    let trajectory := realize (n:=n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
      widths (fun k => A*rat k) pulse (A*rp₀)
    ∃ doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
    let Fout := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=chosen) (analytic:=initial) (hα:=weightInitialAllowance_pos req hmc)
      (guard:=room) (hg:=positive) ∧
    ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
    (∀ (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)),
     EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope) ∧
    (∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K) ∧
    OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (chosen.block 1).grade (chosen.block 0).ε h₀ ∧
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    (let spec := installedQuarticAmplitude_spec atlas chosen initial
        (weightInitialAllowance_pos req hmc) room positive
     let start := PhysicalIterationState.first (n:=n) (M:=M) h₀ spec.1 spec.2.1
     PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) 0 start ∧
       h₀ ≤ finiteExitCap atlas chosen caps room positive 0 ∧
       CurrentPhysicalEllipticity g Fout ∧ start.low atlas centers e = 0 ∧
       ‖start.low atlas centers e‖ < room) ∧
    (∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k) ∧
    (∀ k : ℕ, let entry := if k = 0 then h₀ else finiteExitCap atlas chosen caps room positive k
    0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀(stage:ℕ) (state:PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) stage state →
      state.amplitude≤h₀ →
      state.amplitude≤finiteExitCap atlas chosen caps room positive stage →
      ‖state.low atlas centers e‖≤room →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        installedHeight.1 slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,law,depthPaid,readerPaid,
    early,hEarly,entries⟩ := select room positive within comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap⟩ := registered_degree_schedule parAt required
  obtain ⟨slots,reserve,speeds,layout,coord,angular,inventory,ask⟩ := entries parAt degrees
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨refined,back⟩ : ∃ refined : RegisteredRadialCharges,
      ∀ (k : ℕ) (slow joint eps h : ℝ), 0 < h →
        h ≤ (refined.cap atlas geometry (parAt k) slow joint eps : ℝ) →
        h ≤ (charges.cap atlas geometry (parAt k) slow joint eps : ℝ) ∧ RegisteredFlightGain (parAt k) h := by
    exact (charges.with_flight_gain parAt).imp fun _ parts => parts.2.2 atlas geometry
  have order := registered_charge_at (ask K tolerance hK ht costs) refined
  obtain ⟨taylor,hT,belowT,mesh,grid,ratio,budget,Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,
    mc,hmc,mcGeo,mcPDE,metric,respond⟩ := order upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨⟨numeric,firstRows,firstBudget⟩,minHeld,heldOne,chooseHeld⟩ := respond request req
  have firstSmall : h₀ ≤ taylor :=
    numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have spec := installedQuarticAmplitude_spec atlas chosen initial
    (weightInitialAllowance_pos req hmc) room positive
  refine ⟨numeric.1,spec.2.1,numeric.2.1,firstSmall.trans (belowT.trans (min_le_right _ _)),?_⟩
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,
    bill,hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩ := chooseHeld minHeld le_rfl
  obtain ⟨τ,hτ,tauCap,t,htime,maxA,hA,byAmp,fee,hfee,pick⟩ :=
    chooseRatio 1 zero_lt_one 1 zero_lt_one
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩ := pick (maxA/2) ⟨half_pos hA,half_lt_self hA⟩
  obtain ⟨seeds,last,hlast,narrow⟩ := windows
  obtain ⟨base,_,baseOne,_,horizontal,widths,pulse,e,_,pulseBase,ePulse,_,_,measured,run⟩ := narrow 1 zero_lt_one
  obtain ⟨doors,correction,installedHeight,firstTable,savedCap,_,starts,_,_,
    rowCost,inverseCost,rowZero,inverseZero,density⟩ := run
  obtain ⟨slow,joint,feesAtZero,schedule⟩ := density
  refine ⟨minHeld,τ,t,maxA/2,fee,η,u,?_⟩
  intro rat rp₀ rt₀ debit
  refine ⟨pl,?_⟩
  intro slope
  refine ⟨μpos,μone,widths,pulse,e,ePulse.trans (pulseBase.trans baseOne),?_⟩
  intro data₀ cols₀ trajectory
  refine ⟨doors,?_⟩
  intro Fout
  have finite : ∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K := by
    obtain ⟨I,len,_,_⟩ := installedHeight.2.1
    have projected : criticalHeightReadout n h₇ ∘
        (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) = (fun x => s • height x) :=
      funext (criticalHeightReadout_graph h₇ u height s)
    rw [← projected]
    exact ⟨I,len,(show 2 ≤ «D».beforePulse+2 by omega).trans_eq len.symm⟩
  obtain ⟨I,lengthI,many⟩ := finite
  have embedded (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)) : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope := by
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨margin,closed⟩ := installedHeight.2.2 hdist
    exact ⟨installedHeight.1,closed,margin,⟨I,many⟩,correction⟩
  refine ⟨correction,installedHeight,embedded,⟨I,lengthI,many⟩,firstTable,
    rowCost,inverseCost,rowZero,inverseZero,
    slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨widthSmall,old,oldBounds,oldZero,_,successor,reference,states⟩ := atCenters centers
  obtain ⟨_,feedback⟩ := measured.2
  obtain ⟨_,extra,extraBounds,extraZero,_,_,read⟩ := feedback.2 centers
  let caps := fun k => min (old k) (extra k)
  have left (k : ℕ) : caps k ≤ old k := min_le_left _ _
  have right (k : ℕ) : caps k ≤ extra k := min_le_right _ _
  have capBounds (k : ℕ) : 0 < caps k ∧ caps k ≤ initial k :=
    ⟨lt_min (oldBounds k).1 (extraBounds k).1,(left k).trans (oldBounds k).2⟩
  have atZero : caps 0 = initial 0 := by simp only [caps,oldZero,extraZero,min_self]
  have same := installedQuarticAmplitude_initial_congr atlas chosen caps initial room positive atZero
  have oldExit := finiteExitCap_mono atlas chosen caps old room positive left
  have extraExit := finiteExitCap_mono atlas chosen caps extra room positive right
  have table : EndpointReferenceTable atlas chosen centers e Fout caps room positive := by
    intro stage amp w pos paid wp wone i k hk high y hy
    exact reference stage amp w pos (paid.trans (oldExit (stage+1))) wp wone i k hk high y hy
  obtain ⟨_,_,entered,elliptic,lowZero,lowSmall⟩ := correction centers
  have startPaid : h₀ ≤ finiteExitCap atlas chosen caps room positive 0 := by
    rw [finiteExitCap_congr_at atlas chosen caps initial room positive 0 atZero]
    exact entered.2.2.2.1
  have exits : ∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k :=
    fun k => (finiteExitCap_le_uniform atlas chosen caps room positive k).trans
      ((min_le_left _ _).trans (capBounds k).2)
  refine ⟨caps,capBounds,atZero,same,fun k hk => (left k).trans (successor k hk).1,
    table,⟨entered.1,startPaid,elliptic,lowZero,lowSmall⟩,exits,?_,?_⟩
  · intro k entry
    by_cases hk : k = 0
    · subst k
      have eq : entry = h₀ := if_pos rfl
      refine ⟨numeric.1.trans_eq eq.symm,?_⟩
      intro h hp hle
      have smallH : h ≤ h₀ := hle.trans_eq eq
      have paid := registered_row_at (firstRows h hp smallH)
      rw [feesAtZero.1,feesAtZero.2,zero]
      have actual := back 0 quote.initialSlowFee quote.initialJointFee tolerance h hp paid.1
      exact ⟨actual.1,actual.2,paid.2,firstBudget (gap 0).2.2 h hp smallH⟩
    · have eq : entry = finiteExitCap atlas chosen caps room positive k := if_neg hk
      have pos := (finiteExitCap_spec atlas chosen (fun _ => 0) ⟨1,zero_lt_one⟩ le_rfl
        caps (fun j => (capBounds j).1) room positive k).1
      refine ⟨pos.trans_eq eq.symm,?_⟩
      intro h hp hle
      have spend := (successor k hk).2 h hp ((hle.trans_eq eq).trans (oldExit k))
      have paid := registered_row_at spend.1
      have actual := back k (slow k) (joint k) (ceiling k) h hp paid.1
      exact ⟨actual.1,actual.2,paid.2,spend.2 (gap k).2.2⟩
  · intro stage state std initialPaid exit low
    have high := read stage state std initialPaid (exit.trans (extraExit stage)) low
    refine ⟨?_,states stage state std initialPaid (exit.trans (oldExit stage)) low⟩
    exact (grade stage) ▸ high

#print axioms OriginalRadialPrimaryInstallationAt.registered_stage_receipts_with_source_at

/-- If a prescribed embedding were missing, every sufficiently small
admissible room would contain a specific unsuccessful state. It comes with
the actual cap, both frequency bands, the paid sampling inventory and all
the local Gaussian estimates on that very state. -/
theorem OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using (route : RegisteredExitRule n)
    {keepPivot : Bool}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationAt keepPivot true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r)
    (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (cbPos : 0 < cb) (dbPos : 0 < db)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨g.toRiemannianMetric⟩
     dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (loss : ℕ → ℝ) (gapLoss : ∀ k, loss k < 7/8) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true keepPivot ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*slope) (fun k => (route k (parAt k) : ℝ)) h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      (∀ W mass : ℝ, 0 ≤ W → W * ceiling k ≤ 1 → mass ≤ W*h^(-loss k) →
        mass*h^(7/8:ℝ) ≤ ceiling k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  obtain ⟨_,_,guardBound,guardPos,_,_,run⟩ :=
    exists_registered_obstruction_using route g h₇ atlas cutoff cbPos dbPos absent
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed.registered_stage_receipts_with_source_at
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,min radius guardBound,hL,hα,lt_min hr guardPos,
    (min_le_left _ _).trans one,(min_le_left _ _).trans below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨mc,hmc,metric,respond⟩ := ask K tolerance hK ht costs (charges.reserve_mass loss) upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,first,upper,held,τ,t,A,price,η,u,rawPlan⟩ := respond request req
  obtain ⟨pl,slopePos,slopeOne,widths,pulse,e,widthSmall,doors,correction,installedHeight,
    embedded,_,_,rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ :=
      rawPlan
  have start := embedded hdist
  refine ⟨hp,h1,first,upper,_,e,widthSmall,A * totalRatio τ t,slopePos,slopeOne,start.1,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,_,_,paid,states⟩ := atCenters centers
  obtain ⟨failed⟩ := run comparison velocity chosen prices room positive
    (within.trans (min_le_right _ _)) initial (weightInitialAllowance_pos req hmc) parAt
    (fun x => s • height x) _ e (A * totalRatio τ t) slopePos slopeOne start centers widthSmall caps
    (fun k => (capBounds k).1) atZero reference
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  have narrow := states stage state failed.standard failed.initial failed.exit failed.low.le
  have consumed := failed.payment paid
  obtain ⟨original,weighted⟩ := charges.read_reserved_mass loss atlas geometry (parAt k)
    (slow k) (joint k) (ceiling k) h (ceilingPos k) state.positive (gapLoss k) consumed.1
  refine ⟨⟨original,consumed.2⟩,weighted,narrow.1,?_⟩
  intro phase wave par J fee site t₀ own
  obtain ⟨R,partition⟩ := narrow.2 phase wave
  refine ⟨R,?_,partition⟩
  intro xm z hz
  exact registered_sheet_immersion narrow.1 geometry widthSmall start.1 slopePos slopeOne
    par phase wave (own xm) z ((R xm).normal.inside hz)


#print axioms OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using

theorem OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at
    {keepPivot : Bool}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationAt keepPivot true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r)
    (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (cbPos : 0 < cb) (dbPos : 0 < db)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨g.toRiemannianMetric⟩
     dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (loss : ℕ → ℝ) (gapLoss : ∀ k, loss k < 7/8) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true keepPivot ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*slope) (fun k => (parAt k).β) h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      (∀ W mass : ℝ, 0 ≤ W → W * ceiling k ≤ 1 → mass ≤ W*h^(-loss k) →
        mass*h^(7/8:ℝ) ≤ ceiling k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using (registeredOriginalExit n) (keepPivot:=keepPivot) installed cutoff cbPos dbPos hdist absent loss gapLoss
#print axioms OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at

/-- Intersect the elected state budgets with the feedback budgets of the
same installation. The zeroth entry, reference table and both bands are
retained, along with the measured order for the smoothed reference. -/
theorem OriginalRadialPrimaryInstallationFor.registered_stage_receipts_with_source
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ held τ : ℝ, ∃ t : Fin («D».beforePulse+1) → ℝ,
    ∃ A price η : ℝ, ∃ u : M → ReferenceAmbient n,
    let rat := fun k : Fin «D».beforePulse => prefixRatio t k.castSucc
    let rp₀ := prefixRatio t (Fin.last «D».beforePulse)
    let rt₀ := totalRatio τ t
    let debit := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun _ _ => 1) rat rp₀ rt₀ held
    ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (debit.family (n:=n) A) A price η u,
    let slope := A*rt₀
    ∃ slopePos : 0 < slope, ∃ slopeOne : slope ≤ 1,
    ∃ (widths : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (pulse e : Installation.FiniteInstallationFamily.Scale),
    ∃ widthSmall : (e:ℝ) ≤ 1,
    let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s
      pl.immersive pl.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
    let trajectory := realize (n:=n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
      widths (fun k => A*rat k) pulse (A*rp₀)
    ∃ doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
    let Fout := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=chosen) (analytic:=initial) (hα:=weightInitialAllowance_pos req hmc)
      (guard:=room) (hg:=positive) ∧
    ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
    (∀ (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)),
     EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope) ∧
    (∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K) ∧
    OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (chosen.block 1).grade (chosen.block 0).ε h₀ ∧
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    (let spec := installedQuarticAmplitude_spec atlas chosen initial
        (weightInitialAllowance_pos req hmc) room positive
     let start := PhysicalIterationState.first (n:=n) (M:=M) h₀ spec.1 spec.2.1
     PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) 0 start ∧
       h₀ ≤ finiteExitCap atlas chosen caps room positive 0 ∧
       CurrentPhysicalEllipticity g Fout ∧ start.low atlas centers e = 0 ∧
       ‖start.low atlas centers e‖ < room) ∧
    (∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k) ∧
    (∀ k : ℕ, let entry := if k = 0 then h₀ else finiteExitCap atlas chosen caps room positive k
    0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀(stage:ℕ) (state:PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) stage state →
      state.amplitude≤h₀ →
      state.amplitude≤finiteExitCap atlas chosen caps room positive stage →
      ‖state.low atlas centers e‖≤room →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        installedHeight.1 slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact OriginalRadialPrimaryInstallationAt.registered_stage_receipts_with_source_at
    (keepPivot:=false) installed

#print axioms OriginalRadialPrimaryInstallationFor.registered_stage_receipts_with_source

/-- If a prescribed embedding were missing, every sufficiently small
admissible room would contain a specific unsuccessful state. It comes with
the actual cap, both frequency bands, the paid sampling inventory and all
the local Gaussian estimates on that very state. -/
theorem OriginalRadialPrimaryInstallationFor.registered_paid_obstruction_with_immersion
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r)
    (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (cbPos : 0 < cb) (dbPos : 0 < db)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨g.toRiemannianMetric⟩
     dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (loss : ℕ → ℝ) (gapLoss : ∀ k, loss k < 7/8) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*slope) (fun k => (parAt k).β) h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      (∀ W mass : ℝ, 0 ≤ W → W * ceiling k ≤ 1 → mass ≤ W*h^(-loss k) →
        mass*h^(7/8:ℝ) ≤ ceiling k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at
    (keepPivot:=false) installed cutoff cbPos dbPos hdist absent loss gapLoss

#print axioms OriginalRadialPrimaryInstallationFor.registered_paid_obstruction_with_immersion



/-- One registered book supplies the quadratic windows, the degree and
angular prices and the actual initial and successor caps. The charged returns and
budgets use the same two fees. The selected terminal map, entry, height,
registered windows and density estimates survive this projection. The finite
installation and the metric start share its original terminal map. At the
actual successor budget the first state keeps its zero low part and exit cap. -/
theorem OriginalRadialPrimaryInstallationFor.registered_stage_receipts
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ held τ : ℝ, ∃ t : Fin («D».beforePulse+1) → ℝ,
    ∃ A price η : ℝ, ∃ u : M → ReferenceAmbient n,
    let rat := fun k : Fin «D».beforePulse => prefixRatio t k.castSucc
    let rp₀ := prefixRatio t (Fin.last «D».beforePulse)
    let rt₀ := totalRatio τ t
    let debit := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun _ _ => 1) rat rp₀ rt₀ held
    ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (debit.family (n:=n) A) A price η u,
    let slope := A*rt₀
    ∃ slopePos : 0 < slope, ∃ slopeOne : slope ≤ 1,
    ∃ (widths : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (pulse e : Installation.FiniteInstallationFamily.Scale),
    ∃ widthSmall : (e:ℝ) ≤ 1,
    let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s
      pl.immersive pl.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
    let trajectory := realize (n:=n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
      widths (fun k => A*rat k) pulse (A*rp₀)
    ∃ doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
    let Fout := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=chosen) (analytic:=initial) (hα:=weightInitialAllowance_pos req hmc)
      (guard:=room) (hg:=positive) ∧
    ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
    (∀ (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)),
     EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope) ∧
    (∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K) ∧
    OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (chosen.block 1).grade (chosen.block 0).ε h₀ ∧
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    (let spec := installedQuarticAmplitude_spec atlas chosen initial
        (weightInitialAllowance_pos req hmc) room positive
     let start := PhysicalIterationState.first (n:=n) (M:=M) h₀ spec.1 spec.2.1
     PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) 0 start ∧
       h₀ ≤ finiteExitCap atlas chosen caps room positive 0 ∧
       CurrentPhysicalEllipticity g Fout ∧ start.low atlas centers e = 0 ∧
       ‖start.low atlas centers e‖ < room) ∧
    (∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k) ∧
    (∀ k : ℕ, let entry := if k = 0 then h₀ else finiteExitCap atlas chosen caps room positive k
    0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀(stage:ℕ) (state:PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) stage state →
      state.amplitude≤h₀ →
      state.amplitude≤finiteExitCap atlas chosen caps room positive stage →
      ‖state.low atlas centers e‖≤room →
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        installedHeight.1 slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed.registered_stage_receipts_with_source
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive within comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨mc,hmc,metric,respond⟩ := ask K tolerance hK ht costs charges upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,first,upper,held,τ,t,A,price,η,u,rawPlan⟩ := respond request req
  obtain ⟨pl,slopePos,slopeOne,widths,pulse,e,widthSmall,doors,correction,installedHeight,
    embedded,finite,firstTable,rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ :=
      rawPlan
  refine ⟨hp,h1,first,upper,held,τ,t,A,price,η,u,?_⟩
  intro rat rp₀ rt₀ debit
  refine ⟨pl,?_⟩
  intro slope
  refine ⟨slopePos,slopeOne,widths,pulse,e,widthSmall,?_⟩
  intro data₀ cols₀ trajectory
  refine ⟨doors,?_⟩
  intro Fout
  refine ⟨correction,installedHeight,embedded,finite,firstTable,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,firstState,exits,paid,states⟩ :=
    atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,firstState,exits,paid,?_⟩
  intro stage state std initialPaid exit low
  exact (states stage state std initialPaid exit low).2

#print axioms OriginalRadialPrimaryInstallationFor.registered_stage_receipts

/-- If a prescribed embedding were missing, every sufficiently small
admissible room would contain a specific unsuccessful state. It comes with
the actual cap, both frequency bands, the paid sampling inventory and all
the local Gaussian estimates on that very state. -/
theorem OriginalRadialPrimaryInstallationFor.registered_paid_obstruction
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r)
    (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (cbPos : 0 < cb) (dbPos : 0 < db)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨g.toRiemannianMetric⟩
     dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*slope) (fun k => (parAt k).β) h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed.registered_paid_obstruction_with_immersion cutoff cbPos dbPos hdist absent
      (fun _ => 0) (fun _ => by norm_num)
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive within comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨mc,hmc,metric,respond⟩ := ask K tolerance hK ht costs charges upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,first,upper,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ := respond request req
  refine ⟨hp,h1,first,upper,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,receipt⟩ := atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  refine ⟨receipt.1,?_⟩
  intro phase wave
  obtain ⟨R,_,partition⟩ := receipt.2.2.2 phase wave
  exact ⟨R,partition⟩

#print axioms OriginalRadialPrimaryInstallationFor.registered_paid_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  PolynomialEndpoint
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 SignedPencils.P04
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {pos : 0 < n} {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds χ : RetainedSite n («D».beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
  {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) f}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {g₀ : Reference.Draft.Metric n M} {h₇ : 7 ≤ n}
  {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ} {dist : M → M → ℝ}
  {cb db : ℝ} {lim : M → ReferenceAmbient n}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {core : RetainedSite n («D».beforePulse+1) → Set M}
  {copies : ClosedCopyPrograms «D».name core d ds}
  {L : Type*} [Fintype L]

open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- Read the registered stage at its incoming amplitude.  The packets are
indexed by the same sheet and spatial lattice points as the two-band tests.
The two jets concern the frozen Gaussian positions at the chosen band. -/
theorem registered_frozen_primary_return
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {q : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r δ₁ tol physicalFee γ scalar : ℝ} {hδ : 0 < δ₁} {small : δ₁ ≤ r}
    {book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=q) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r}
    {bank : book.Anchors δ₁ hδ small}
    {geometry : MixedPriceGeometry atlas} {chosen : PhysicalTransferBlocks atlas}
    (quote : bank.WeakMaterialQuote tol physicalFee γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade))
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i))
    (cover : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    {degrees : ℕ → ℕ} {coord : ℝ} {angular : ℕ → ℝ}
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (slots : ℕ)
    {charges : RegisteredRadialCharges} {costs : NativeGridSeedCosts}
    {slow joint eps : ℝ}
    {centers : L → CriticalEmbedding.E n} {e : Installation.FiniteInstallationFamily.Scale}
    (widthSmall : (e:ℝ) ≤ 1) {Fout : M → CriticalEmbedding.E (criticalDim n)}
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    {slope : ℝ} (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (phase : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave : L → (ℕ ⊕ ℕ) → ℝ)
    (own : M → L) :
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let grade := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let p := depth-520
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
      depth (0:Fin 2).castSucc+3
    let fee := quote.radialStageSourceFees geometry stage J slow joint
    let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout smooth
      slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
    let h := state.amplitude
    let t := (1+32:ℝ)*h^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
    ∀ (inventory : bank.RadialAngularInventory degrees observer coord angular)
      (receipt : h ≤ (charges.cap atlas geometry par slow joint eps : ℝ) ∧
          RegisteredFlightGain par h ∧
          OriginalChargedRowReturnAt par (commonMaterialDeterminantPrice costs.determinant) h ∧
          quote.RadialPrimaryBudget geometry par p (observer stage) J (degrees stage)
            slow joint (angular stage) coord eps h)
      (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
          B' q (fun i x => (fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k => (volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) (r*h^par.β) xm)
      (E₀ : ReachedGaussianPartition R)
      (bumps : E₀.PhysicalBumps R (t/128))
      (admits : ∀ order x, (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        ∀ i a, E₀.admitsBand R order par x h i a)
      (counted : ∀ xm : M, (R xm).packet.count ≤ ∑ o : L, Fintype.card (bank.Label o true))
      (trace : ∀ xm : M, OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true)
      (hw : 0 < t/128),
    let w : {s:ℝ // 0<s} := ⟨t/128,hw⟩
    ∀ (rooms : ∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*h^par.β) quote.λ
            (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ ≤ bank.productMassFee ∧
            ∀ a, ((R xm).packet.density a:ℝ) ≤ bank.productMassFee) ∧
          ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
            (radialMaterialJointFee n J r quote.gaussianValue joint))
      (targets : ∀ order : ℕ, let target := E₀.sharedTargets R order scalar
        let G := E₀.gaussian R order
        (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z => (w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀ a, WeightedJetBound (J-k) w O (fun z => (w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀ j ≤ J, ∀ x : ℝ, (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀ b ∈ Icc (0:ℝ) (Real.sqrt (h^x)), ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
          (1/2:ℝ) ≤ ∑ k : Fin (j+1), b^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2)
      (order : ℕ) (x : ℝ) (band : x=blockExponent stage ∨ x=blockExponent stage+2*par.β),
    let b := Real.sqrt (h^x)
    let step : {s:ℝ // 0<s} := ⟨b*h^par.β,
      mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
        (Real.rpow_pos_of_pos state.positive _)⟩
    ∀ (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j+1)
      (packets : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step),
        RadialFixedMomentPacket (arity v.1) (degrees stage) slots),
    let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    let prim := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p scalar par band i b step
    let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets ⟨i,index i l⟩)
    (let cells := Σ a : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin slots
     ∀ ℓ : Fin (Fintype.card cells),
       let a := (Fintype.equivFin cells).symm ℓ
       let i := a.1.1
       let key := index i a.1.2
       let packet := packets ⟨i,key⟩
       let P := (R i.val).packet
       let node : radialMomentBody (arity i) := packet.rule.node a.2.2
       let θ := radialMomentCommonRead P.sheet P.arity (arity i) (layout i) node
       let c := physicalLatticeSite (step:ℝ) key.2.val
       E₀.chargedGridPhaseData R order step b atoms ℓ =
         (own i.val,c,(((E₀.gaussian R order i).menu key.1).mark θ (b,c)).frequency) ∧
       (atoms i a.1.2).weight a.2.2 =
         (radialMomentHaar (arity i)).real univ * packet.rule.weight a.2.2) ∧
    ∀ o : L, let ob := site.chart o
      let physical := fun z => ∑ i : ↥E₀.labels,
        chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i b).val z
      let sampled := fun z => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar b).field)
      ∀ z ∈ site.obs o, ∀ k ≤ observer stage, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y => (physical y-sampled y) u v) z k (h^x)
          ((2*eps*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y => (leading y-physical y) u v) z k (h^x)
          ((eps*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  intro observer grade depth p J fee site h t inventory receipt R E₀ bumps admits counted trace
    hw w rooms targets order x band b step arity layout packets index prim atoms
  constructor
  · intro cells ℓ a i key packet P node θ₀ c
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,row,budget⟩ := receipt
  have scale : (w:ℝ) = (1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128 :=
    row.registered_width.1
  have one : (w:ℝ) ≤ 1 := row.registered_width.2.2.1
  have within : b ≤ (w:ℝ) := (row.registered_width.2.2.2 x band).1
  have spatial : quote.radialSpatialSourcePrice geometry par p (observer stage) J slow joint *
      (b/(w:ℝ))^(p+1) ≤ eps*h^(9/8:ℝ) := by
    rw [scale]
    exact (budget.2 x band).1
  have shape : observer stage+p+5 ≤ J := (registered_radial_order_bounds n stage grade).1
  have fits : p ≤ J := (Nat.le_add_left p (observer stage)).trans
    ((Nat.le_add_right _ 5).trans shape)
  obtain ⟨read,floor⟩ := targets order
  exact inventory.primary_return_on_registered_atoms (q:=q) (canonicalBook:=book) (bank:=bank)
    (own:=own) (site:=site) (R:=R) par state.positive E₀ order p J slots shape scalar
    quote.λ (radialMaterialValueFee n r quote.gaussianValue) bank.productMassFee
    quote.numbers.2.2.2.2.2.2.2.2.1 eps fee counted
    (fun xm => (trace xm).to_unregistered (anchors:=bank) (q:=q))
    (fun xm => ⟨(rooms xm).1,(rooms xm).2.1,(rooms xm).2.2.1⟩)
    w bumps widthSmall one (fun k hk i => (read k hk i).2) x band (admits order x band)
    (floor p fits x band b ⟨Real.sqrt_nonneg _,le_rfl⟩)
    within step rfl arity layout (fun i l => packets ⟨i,index i l⟩) budget.1
    (radialMaterialJointFee n J r quote.gaussianValue joint)
    (fun i => (rooms i.val).2.2.2) bank.productMassFee_one state.small.le scale charted cover spatial

#print axioms registered_frozen_primary_return

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- A charged radial mesh supplies the locality inequalities at each selected
cell. The carrier need only be built for a live cell whose solving ball lies
in the observed chart. The middle stage uses this statement without mean data. -/
theorem selected_words_of_charged_radial_mesh
    {ι J S F M : Type*} {n q : ℕ} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) :
    let L := site.withMaterialPhases phase wave
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let rates := fun t : Fin 3 => MaterialGridKernelCosts.rates basis (inverse t)
    let P := pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas geometry r m rates cost
    let spectral := commonMaterialSpectralFraction (fun t => (kernel t).spectralFraction j dual basis (inverse t))
    let b : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    OriginalChargedRadialMeshAt site.atlas geometry P spectral
      (commonMaterialDeterminantPrice cost.determinant) site.amplitude site.positive →
    ∀ (o : ι → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ)),
    (∀ a z, z ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box) →
    let cells := (Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))
    let body := fun c : ↥cells => physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2
    let center := fun c : ↥cells => nativeGridCenter (o c.val.1) b c.val.2
    let palette := fun c : ↥cells => fourierCellPrimaryPalette L U cover c.val.1
      (nativeGridPaletteWindow L o b c.val.1 c.val.2)
    let labels := fun c : ↥cells => selectedReturnWordSet (palette c) (i.val+2)
      (body c) (L.forcing U V Z i c.val.1)
    ∀ x Δ : ↥cells → ((ℕ ⊕ ℕ) →₀ ℤ) → ℝ,
    (∀ c (l : ↥(labels c)), x c l = blockExponent r ∨ x c l = blockExponent r + 2*P.β) →
    (∀ c (l : ↥(labels c)), Δ c l ≤ 1 ∧ site.amplitude^P.detLoss ≤ (cost.det i:ℝ)*Δ c l) →
    (∀ c (l : ↥(labels c)), (body c).Nonempty →
      Metric.closedBall (center c) (materialGridRadius n b) ⊆ L.obs c.val.1 →
      Nonempty (MaterialGridCarrierSource (q:=q) L j dual basis (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) i) c.val.1 l
        (center c) (materialGridRadius n b) (x c l) (Δ c l))) →
    SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m rates cost o b box U cover V Z i := by
  intro L geometry rates P spectral b paid o box stencil cells body center palette labels x Δ kinds floors carrier
  obtain ⟨_,_,_,collar,_,size⟩ := paid
  refine selectedGridInputs_of_material (q:=q) j dual basis site phase wave r m rates cost
    o b box stencil U cover V Z i (inverse i) (kernel i) rfl x Δ collar ?_ kinds
    (fun c l => (floors c l).2) ?_
  · intro c l
    have positive : 0 < Δ c l := pos_of_mul_pos_right
      ((Real.rpow_pos_of_pos site.positive _).trans_le (floors c l).2) (cost.det i).2
    have threshold : site.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*Δ c l :=
      (floors c l).2.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice cost.determinant i) positive.le)
    exact ⟨positive,(floors c l).1,((size _ threshold).2).trans (mul_le_mul_of_nonneg_right
      (commonMaterialSpectralFraction_le (fun t => (kernel t).spectralFraction j dual basis (inverse t)) i) positive.le)⟩
  · intro c l seen
    have live : (body c).Nonempty := by
      obtain ⟨_,_,_,z,hz,_⟩ := Convergence.selectedReturnWordSet_spec l.property
      exact ⟨z,hz⟩
    exact (carrier c l live seen).some

#print axioms selected_words_of_charged_radial_mesh

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- At the actual two returns, combine the selected words with a placement
approximating the fourth tensor in the same observed charts. -/
theorem selected_fourth_forcing_of_tensor_sampling
    {ι J S F M : Type*} {n q : ℕ} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (o : ι → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) {count : ℕ} (means : Fin count → QuarticMeanField n M) :
    let L := site.withMaterialPhases phase wave
    let rates := fun t : Fin 3 => MaterialGridKernelCosts.rates basis (inverse t)
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m rates cost o b box U cover V Z 2 →
    (∀ a z, z ∈ L.obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ ((L.chart a).symm : E n → M))
        z grade L.δ ≤ (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ)) →
    (∀ a z, z ∈ L.obs a → ∃ (O : Set (E n)) (read : Fin count → E n → E n → E n → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading L.G (L.chart a) L.slope (means l) O (read l)) →
    (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧
      ForcingJet grade ⟨L.δ,Real.rpow_pos_of_pos site.positive _⟩ O {z}
        (chartTensorField (L.chart a) (mixedFourthZeroTensor L U V Z).val -
          chartTensorField (L.chart a) (linearStrain (I:=𝓘(ℝ,E n)) L.slope L.G
            (finiteNormalMean Finset.univ means).field))
        ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))) →
    Nonempty (SelectedMaterialGridForcing (q:=q) j dual basis site phase wave r m rates
      cost o b box U cover V Z 2) := by
  intro L rates grade words movement reading sampled
  let normal : CommonGridFourthNormalMeans cost site phase wave r m U V Z :=
    { count := count, means := means, movement := movement, reading := reading, strainError := by
        intro a z hz k hk v w
        obtain ⟨O,opened,hit,tensor⟩ := sampled a z hz
        have component := ForcingJet.bilinear_component opened (singleton_subset_iff.mpr hit) tensor v w
        refine ⟨⟨O,opened,hit,?_,?_⟩⟩
        · exact (component.smooth z hit).of_le (by simp)
        · rw [iteratedFDerivWithin_of_isOpen k opened hit]
          exact component.budget.2.2 k hk z (mem_singleton _) }
  exact ⟨⟨words,normal.materialMean (q:=q) j dual basis inverse cost site phase wave r m U V Z⟩⟩

#print axioms selected_fourth_forcing_of_tensor_sampling

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

/-- The covector left on the real row kernel, evaluated on the two
transported tangent slots of a physical observer. -/
def normalKernelRead {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M X}
    {σ : ℝ} (N : NormalMeanChart S h F e σ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (ob : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  let back := (e : M → X) ∘ (ob.symm : X → M)
  let J := fderiv ℝ back z
  let q := N.stress.symm (symmetricSquareProduct X (J u) (J v))
  N.readGlobalMeanTensor T (back z) (N.kernelPart (back z) q)

/-- The actual normal field at one registered row. The mask is evaluated
on the manifold, including points outside its chart. -/
def normalTensorPosition {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M X}
    {σ : ℝ} (N : NormalMeanChart S h F e σ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (mask : M → ℝ) (x : M) : CriticalEmbedding.E (criticalDim n) :=
  N.frame (e x) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
    ((-1/2 : ℝ) • metricRowCoefficient (N.metric (e x)) (N.row (e x))
      (mask x • N.readGlobalMeanTensor T (e x))))

private theorem place_normal_tensor_on_partition {cnt : ℕ}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)
    (own : Fin cnt → L) (N : ∀ i, NormalMeanChart S h site.G (site.chart (own i)) site.slope)
    (mask : Fin cnt → M → ℝ) (total : ∀ x, ∑ i, mask i x = 1)
    (src : ∀ i, tsupport (mask i) ⊆ (site.chart (own i)).source)
    (cut : Fin cnt → X → ℝ) (reg : ∀ i, ContDiff ℝ ∞ (cut i))
    (support : ∀ i, tsupport (cut i) = (N i).support)
    (mapped : ∀ i, (N i).support = (site.chart (own i)) '' tsupport (mask i))
    (same : ∀ i, EqOn (cut i) (mask i ∘ ((site.chart (own i)).symm : X → M))
      (site.chart (own i)).target) :
    ∃ means : Fin cnt → QuarticMeanField n M,
      (∀ i, tsupport (means i).field ⊆ tsupport (mask i)) ∧
      (∀ i, (means i).field = normalTensorPosition (N i) T (mask i)) ∧
      (∀ a z, z ∈ (site.chart a).target → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (means i) O (read i)) ∧
      ∀ a z, z ∈ (site.chart a).target → ∀ u v : X,
        quarticPacketComponent (site.chart a) u v T.val z -
        quarticPacketComponent (site.chart a) u v
          (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
        ∑ i, mask i ((site.chart a).symm z) * normalKernelRead (N i) T (site.chart a) z u v := by
  classical
  have maximal (a : L) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have smoothG : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : CriticalEmbedding.E (criticalDim n) ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have native (i : Fin cnt) : ContDiffOn ℝ ∞ ((N i).readGlobalMeanTensor T) (N i).domain := by
    rw [(N i).readGlobalMeanTensor_eq_fixedStressRead T]
    exact (integerFeedbackStressRead (N i).stress).contDiff.comp_contDiffOn
      ((smooth _ (maximal (own i))).mono (N i).inside)
  let actual (i : Fin cnt) : NormalMeanChart S h site.G (site.chart (own i)) site.slope :=
    { N i with
      forcing := fun y ↦ cut i y • (N i).readGlobalMeanTensor T y
      forcingSmooth := (reg i).contDiffOn.smul (native i)
      vanishes := by
        intro y _ outside
        have away : y ∉ tsupport (cut i) := by rw [support i]; exact outside
        rw [image_eq_zero_of_notMem_tsupport away, zero_smul] }
  choose means bounded germs using fun i : Fin cnt ↦ (actual i).exists_placed (maximal (own i))
  have supports (i : Fin cnt) : tsupport (means i).field ⊆ tsupport (mask i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := bounded i hx
    change y ∈ (N i).support at hy
    rw [mapped i] at hy
    obtain ⟨p,hp,rfl⟩ := hy
    rw [(site.chart (own i)).left_inv (src i hp)]
    exact hp
  refine ⟨means,supports,?_,?_,?_⟩
  · intro i
    funext x
    let e := site.chart (own i)
    by_cases hit : x ∈ tsupport (mask i)
    · have inside : e x ∈ (N i).domain :=
        (N i).buffered (by rw [mapped i]; exact ⟨x,hit,rfl⟩)
      have maskAt : cut i (e x) = mask i x :=
        (same i (e.map_source (src i hit))).trans (congrArg (mask i) (e.left_inv (src i hit)))
      have value : (means i).field (e.symm (e x)) = (actual i).position (e x) :=
        (germs i (e x) inside).eq_of_nhds
      rw [e.left_inv (src i hit)] at value
      rw [value]
      change (N i).frame (e x) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        ((-1/2 : ℝ) • metricRowCoefficient ((N i).metric (e x)) ((N i).row (e x))
          (cut i (e x) • (N i).readGlobalMeanTensor T (e x)))) = _
      rw [maskAt]
      all_goals rfl
    · have outside : x ∉ tsupport (means i).field := fun hx ↦ hit (supports i hx)
      rw [image_eq_zero_of_notMem_tsupport outside]
      simp [normalTensorPosition,image_eq_zero_of_notMem_tsupport hit,metricRowCoefficient]
  · intro a z hz
    let projected := fun i ↦ RealizedNormalMean.rowPartChart (actual i)
    have placed (i : Fin cnt) (y : X) (hy : y ∈ (actual i).domain) :
        (means i).field ∘ ((site.chart (own i)).symm : X → M) =ᶠ[𝓝 y] (projected i).position :=
      (germs i y hy).trans (by
        filter_upwards [(actual i).openDomain.mem_nhds hy] with x hx
        exact (RealizedNormalMean.rowPartChart_position (actual i) x hx).symm)
    obtain ⟨O,read,opened,mem,_,readings⟩ := exists_observer_normal_readings_of_placed
      (smoothG.of_le (by simp)) (fun i ↦ site.chart (own i)) (fun i ↦ maximal (own i))
      (fun _ ↦ h) projected means bounded placed
      (fun i y _ q hq ↦ RealizedNormalMean.rowPartChart_annihilates (actual i) (z:=y) q hq)
      (site.chart a) (maximal a) z hz
    exact ⟨O,read,opened,mem,readings⟩
  · intro a z hz u v
    let ob := site.chart a
    let x := ob.symm z
    let strain := fun i ↦ linearStrain (I:=IM) site.slope site.G (means i).field
    have piece (i : Fin cnt) :
        quarticPacketComponent ob u v (strain i) z =
        mask i x * (quarticPacketComponent ob u v T.val z - normalKernelRead (N i) T ob z u v) := by
      by_cases hit : x ∈ tsupport (mask i)
      · let e := site.chart (own i)
        let back := (e : M → X) ∘ (ob.symm : X → M)
        let J := fderiv ℝ back z
        let q := (N i).stress.symm (symmetricSquareProduct X (J u) (J v))
        have inside : e x ∈ (N i).domain :=
          (N i).buffered (by rw [mapped i]; exact ⟨x,hit,rfl⟩)
        have maskAt : cut i (e x) = mask i x :=
          (same i (e.map_source (src i hit))).trans (congrArg (mask i) (e.left_inv (src i hit)))
        have target : (N i).readGlobalMeanTensor T (e x) q = quarticPacketComponent ob u v T.val z :=
          ((N i).readGlobalMeanTensor_slot T (e x) (J u) (J v)).trans
            (quarticPacketComponent_chart_transition e ob (maximal (own i)) (maximal a) T.val z u v hz (src i hit)).symm
        have eq := (actual i).strain (P:=means i) (maximal (own i)) smoothG site.slope_ne
          inside (germs i (e x) inside) (J u) (J v)
        refine (quarticPacketComponent_chart_transition e ob (maximal (own i)) (maximal a)
          (strain i) z u v hz (src i hit)).trans (eq.trans ?_)
        change cut i (e x) * (N i).readGlobalMeanTensor T (e x) q -
          cut i (e x) * normalKernelRead (N i) T ob z u v = _
        rw [maskAt,target,mul_sub]
      · have off : x ∉ tsupport (means i).field := fun hx ↦ hit (supports i hx)
        have curve := quarticMetricPath_off_support site.G (means i).field x off
          (inverseChartTangent ob z u) (inverseChartTangent ob z v)
        rw [deriv_actual_metric_path site.G (means i).field smoothG (means i).smooth] at curve
        change site.slope⁻¹ * metricCrossTerm (I:=IM) site.G (means i).field x
          (inverseChartTangent ob z u) (inverseChartTangent ob z v) = _
        rw [curve,mul_zero,image_eq_zero_of_notMem_tsupport hit,zero_mul]
    have sumAt : quarticPacketComponent ob u v
        (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
        ∑ i, quarticPacketComponent ob u v (strain i) z :=
      (finite_normal_mean_strain Finset.univ means site.G site.slope).2 x
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)
    change quarticPacketComponent ob u v T.val z - quarticPacketComponent ob u v
      (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
      ∑ i, mask i x * normalKernelRead (N i) T ob z u v
    rw [sumAt]
    simp_rw [piece]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total x, one_mul, sub_sub_cancel]

open GlobalEmbedding.Upgrade NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers
  Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical

/-- Use the partition and divided equations from the registered rooms.
The omitted term is exactly the weighted row-kernel reading. -/
theorem ReachedGaussianPartition.sample_normalized_fourth_with_positions
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage : ℕ) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    let A₀ := (site.amplitude^(blockExponent stage))^(-3:ℝ)*site.amplitude^(-(blockExponent stage/32))
    let cnt := Fintype.card ↥E₀.labels
    let name : Fin cnt ≃ ↥E₀.labels := (Fintype.equivFin ↥E₀.labels).symm
    let own := fun i : Fin cnt ↦ owner (name i).val
    let mask := fun i : Fin cnt ↦ (E₀.part (name i) : M → ℝ)
    let cut := fun i : Fin cnt ↦ materialChartPart (site.chart (own i)) (E₀.part (name i))
    let N := fun i : Fin cnt ↦ (R (name i).val).dividedEquation (cut i)
      (E₀.charts (name i)).1 (E₀.charts (name i)).2.1 (E₀.charts (name i)).2.2.1
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    ∃ means : Fin cnt → QuarticMeanField n M,
      (∀ i, tsupport (means i).field ⊆ tsupport (mask i)) ∧
      (∀ i, (means i).field = normalTensorPosition (N i) T (mask i)) ∧
      (∀ a z, z ∈ (site.chart a).target → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (means i) O (read i)) ∧
      ∀ a z, z ∈ (site.chart a).target → ∀ u v : X,
        quarticPacketComponent (site.chart a) u v T.val z -
        quarticPacketComponent (site.chart a) u v
          (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
        ∑ i, mask i ((site.chart a).symm z) * normalKernelRead (N i) T (site.chart a) z u v := by
  intro T A₀ cnt name own mask cut N normalized
  have positive : 0 < A₀ := mul_pos
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive _) _)
    (Real.rpow_pos_of_pos site.positive _)
  have smooth (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target := by
    have reg : ContDiffOn ℝ ∞ (A₀ • (A₀⁻¹ • chartTensorField ob T.val)) ob.target :=
      (normalized ob ho).const_smul A₀
    rwa [smul_smul,mul_inv_cancel₀ positive.ne',one_smul] at reg
  have total (x : M) : ∑ i, mask i x = 1 :=
    (name.sum_comp (fun i : ↥E₀.labels ↦ E₀.part i x)).trans (E₀.sum x)
  have src (i : Fin cnt) : tsupport (mask i) ⊆ (site.chart (own i)).source :=
    (E₀.subordinate (name i)).trans inter_subset_left
  exact place_normal_tensor_on_partition site T smooth own N mask total src cut
    (fun i ↦ (E₀.charts (name i)).1) (fun _ ↦ rfl)
    (fun i ↦ materialChartPart_tsupport (site.chart (own i)) (E₀.part (name i)) (src i))
    (fun i ↦ (E₀.charts (name i)).2.2.2.1)

/-- The two remaining prices concern explicit functions on the purchased
partition. Neither bound quantifies over a separately selected family. -/
theorem ReachedGaussianPartition.fourth_mean_of_registered_kernel
    [DecidableEq L] {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    let A₀ := (site.amplitude^(blockExponent stage))^(-3:ℝ)*site.amplitude^(-(blockExponent stage/32))
    let cnt := Fintype.card ↥E₀.labels
    let name : Fin cnt ≃ ↥E₀.labels := (Fintype.equivFin ↥E₀.labels).symm
    let own := fun i : Fin cnt ↦ owner (name i).val
    let mask := fun i : Fin cnt ↦ (E₀.part (name i) : M → ℝ)
    let cut := fun i : Fin cnt ↦ materialChartPart (site.chart (own i)) (E₀.part (name i))
    let N := fun i : Fin cnt ↦ (R (name i).val).dividedEquation (cut i)
      (E₀.charts (name i)).1 (E₀.charts (name i)).2.1 (E₀.charts (name i)).2.2.1
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let field := ∑ i, normalTensorPosition (N i) T (mask i)
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ a z, z ∈ site.obs a →
      meanObservationPrice (field ∘ ((site.chart a).symm : X → M)) z grade site.δ ≤
        (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)) →
    (∀ a z, z ∈ site.obs a → ∀ k ≤ grade, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ ∑ i, mask i ((site.chart a).symm y) *
          normalKernelRead (N i) T (site.chart a) y u v) z k site.δ
        (((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖)))) →
    Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m U V Z) := by
  intro T A₀ cnt name own mask cut N grade field normalized move error
  obtain ⟨means,_,positions,readings,equality⟩ :=
    E₀.sample_normalized_fourth_with_positions R phase wave stage U V Z normalized
  have same : (finiteNormalMean Finset.univ means).field = field :=
    Finset.sum_congr rfl (fun i _ ↦ positions i)
  have target (a : L) {z : X} (hz : z ∈ site.obs a) : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  refine ⟨⟨cnt,means,?_,fun a z hz ↦ readings a z (target a hz),?_⟩⟩
  · intro a z hz
    rw [same]
    exact move a z hz
  · intro a z hz k hk u v
    obtain ⟨jet⟩ := error a z hz k hk u v
    let O := jet.window ∩ (site.chart a).target
    have opened : IsOpen O := jet.isOpen.inter (site.chart a).open_target
    have mem : z ∈ O := ⟨jet.mem,target a hz⟩
    have eq : EqOn (fun y ↦ chartBilinCoefficient (site.chart a) T.val u v y -
        quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
          (finiteNormalMean Finset.univ means).field) y)
        (fun y ↦ ∑ i, mask i ((site.chart a).symm y) *
          normalKernelRead (N i) T (site.chart a) y u v) O :=
      fun y hy ↦ equality a y hy.2 u v
    refine ⟨⟨O,opened,mem,?_,?_⟩⟩
    · exact (jet.reg.mono (show O ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
        (fun _ hy ↦ eq hy) mem
    · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k mem]
      exact jet.restrict_bound opened mem

#print axioms ReachedGaussianPartition.fourth_mean_of_registered_kernel

#print axioms normalKernelRead
#print axioms ReachedGaussianPartition.sample_normalized_fourth_with_positions

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
open Installation.PolarGap

private theorem normal_mean_reading_value {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} {P : QuarticMeanField n M}
    {O : Set X} {read : X → X → X → ℝ}
    (reading : NormalMeanReading F e σ P O read) {y : X} (hy : y ∈ O) :
    P.field (e.symm y) ∈ firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y) := by
  cases reading with
  | active «D» inside same _ =>
    have value : P.field (e.symm y) = «D».position y := same hy
    rw [value]
    exact «D».normal y (inside hy) ((InnerProductSpace.toDual ℝ _).symm («D».coefficient y))
  | inactive outside =>
    rw [image_eq_zero_of_notMem_tsupport (outside y hy)]
    exact Submodule.zero_mem _

/-- At a full normal frame the residual of every genuine finite placement
agrees with the target on the row kernel. This bounds each kernel reading
by the norm of the actual residual, independently of the placement. -/
theorem normal_mean_residual_on_kernel {cnt : ℕ} {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} (N : NormalMeanChart S h F e σ)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (means : Fin cnt → QuarticMeanField n M)
    (chart : e ∈ maximalAtlas IM ∞ M) (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    {z : X} (hz : z ∈ N.domain)
    (imm : Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) z))
    (dim : Module.finrank ℝ (CriticalEmbedding.E (criticalDim n)) =
      Module.finrank ℝ X + Module.finrank ℝ (CriticalEmbedding.E h))
    (reads : ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading F e σ (means i) O (read i)) :
    let err := chartTensorField e T.val z -
      chartTensorField e (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ means).field) z
    ∀ q ∈ (N.row z).ker, integerFeedbackStressRead N.stress err q = N.readGlobalMeanTensor T z q ∧
      ‖N.readGlobalMeanTensor T z q‖ ≤ ‖integerFeedbackStressRead N.stress‖ * ‖err‖ * ‖q‖ := by
  intro err q hq
  obtain ⟨O,read,opened,here,seen⟩ := reads
  have normal : ∀ᶠ y in 𝓝 z, (finiteNormalMean Finset.univ means).field (e.symm y) ∈
      firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y) := by
    filter_upwards [opened.mem_nhds here] with y hy
    change (∑ i, (means i).field) (e.symm y) ∈ _
    rw [Finset.sum_apply]
    exact Submodule.sum_mem _ (fun i _ ↦ normal_mean_reading_value (seen i) hy)
  have kill := N.normal_strain_kills_row_kernel (finiteNormalMean Finset.univ means)
    chart smooth hz imm dim normal q hq
  have eq : integerFeedbackStressRead N.stress err q = N.readGlobalMeanTensor T z q := by
    dsimp only [err]
    rw [map_sub,ContinuousLinearMap.sub_apply,kill,sub_zero]
    exact (congrArg (fun f : X → StrongDual ℝ S ↦ f z q)
      (N.readGlobalMeanTensor_eq_fixedStressRead T)).symm
  refine ⟨eq,?_⟩
  rw [← eq]
  exact ((integerFeedbackStressRead N.stress err).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right ((integerFeedbackStressRead N.stress).le_opNorm err) (norm_nonneg _))

/-- It suffices to kill the row kernel on the nonzero set of the actual mask.
Terms outside that set cancel by the scalar weight. -/
theorem masked_normalKernelRead_zero {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} (N : NormalMeanChart S h F e σ)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (mask : M → ℝ)
    (active : ∀ x, mask x ≠ 0 → e x ∈ N.domain ∧
      ∀ q ∈ (N.row (e x)).ker, N.readGlobalMeanTensor T (e x) q = 0)
    (ob : OpenPartialHomeomorph M X) (z u v : X) :
    mask (ob.symm z) * normalKernelRead N T ob z u v = 0 := by
  by_cases hit : mask (ob.symm z) = 0
  · rw [hit,zero_mul]
  obtain ⟨inside,kill⟩ := active _ hit
  refine mul_eq_zero.mpr (Or.inr ?_)
  exact kill _ (N.kernelPart_mem inside _)

/-- A necessary price on each original row kernel, independent of which
finite family was used to meet the fourth mean budget. -/
theorem registered_fourth_kernel_threshold [DecidableEq L]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (receipt : CommonGridFourthNormalMeans cost site phase wave stage m U V Z)
    (a : L) (z : X) (atObs : z ∈ site.obs a)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (hz : z ∈ N.domain) (imm : Injective (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z))
    (dim : Module.finrank ℝ (CriticalEmbedding.E (criticalDim n)) =
      Module.finrank ℝ X + Module.finrank ℝ (CriticalEmbedding.E h)) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    ∀ q ∈ (N.row z).ker, ‖N.readGlobalMeanTensor T z q‖ ≤ ‖integerFeedbackStressRead N.stress‖ *
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*‖q‖ := by
  intro T q hq
  let price := (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ)
  let err := chartTensorField (site.chart a) T.val z -
    chartTensorField (site.chart a) (linearStrain (I:=IM) site.slope site.G
      (finiteNormalMean Finset.univ receipt.means).field) z
  have positive : 0 ≤ price :=
    mul_nonneg (cost.meanError 2).property (Real.rpow_nonneg site.positive.le _)
  have paid : ‖err‖ ≤ price := by
    apply ContinuousLinearMap.opNorm_le_bound _ positive
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg positive (norm_nonneg _))
    intro v
    obtain ⟨jet⟩ := receipt.strainError a z atObs 0 (Nat.zero_le _) u v
    have point := jet.restrict_bound jet.isOpen jet.mem
    rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero] at point
    exact point.trans_eq (mul_assoc price ‖u‖ ‖v‖).symm
  have smoothG : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : CriticalEmbedding.E (criticalDim n) ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have maximal := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  exact (normal_mean_residual_on_kernel N T receipt.means maximal smoothG hz imm dim
    (receipt.reading a z atObs) q hq).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left paid (norm_nonneg _)) (norm_nonneg _))

#print axioms registered_fourth_kernel_threshold

/-- A finite stress combination reads the two ordered primary/cubic Gram
terms and the quadratic self term of the actual selected modes. -/
theorem registered_fourth_stress_gram {I : Type*} [Fintype I]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : L) (z : X) (hz : z ∈ (site.chart a).target)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (weight : I → ℝ) (u v : I → X) :
    let installed := site.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor installed U V Z
    let q := ∑ i, weight i • N.stress.symm (symmetricSquareProduct X (u i) (v i))
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let gram := fun P Q i ↦ formalTrigMean
      (physicalGramCoefficients (k P) (k Q) (site.chart a) z (u i) (v i))
    N.readGlobalMeanTensor T z q =
      -(∑ i, weight i * (gram U Z i + gram Z U i + gram V V i)) := by
  intro installed T q k gram
  have slot (i : I) : N.readGlobalMeanTensor T z (N.stress.symm (symmetricSquareProduct X (u i) (v i))) =
      -(gram U Z i + gram Z U i + gram V V i) := by
    exact (N.readGlobalMeanTensor_slot T z (u i) (v i)).trans
      (mixed_fourth_zero_tensor_mean site phase wave U V Z a z (u i) (v i) hz)
  dsimp only [q]
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,smul_eq_mul,slot,mul_neg]

#print axioms registered_fourth_stress_gram

open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
  GlobalEmbedding.Paper.SymmetricSquareNorms

/-- Exact finite test on the purchased shape row. The same n-by-n table
of ordered Gram values determines the target covector and its projection
through the row. No enumeration of the row kernel is needed. -/
theorem registered_fourth_row_test
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : L) (z : X)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope) (hz : z ∈ N.domain) :
    let installed := site.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor installed U V Z
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let b := nativeSlotBasis n
    let gram := fun P Q (i : Fin n × Fin n) ↦ formalTrigMean
      (physicalGramCoefficients (k P) (k Q) (site.chart a) z (b i.1) (b i.2))
    let g := fun i ↦ -(gram U Z i + gram Z U i + gram V V i)
    let read := N.ofNativeSlots g
    let coeff := metricRowCoefficient (N.metric z) (N.row z) read
    N.readGlobalMeanTensor T z = read ∧
      ((∀ q ∈ (N.row z).ker, N.readGlobalMeanTensor T z q = 0) ↔
        ∀ i : Fin n × Fin n, coeff (N.row z
          (N.stress.symm (symmetricSquareProduct X (b i.1) (b i.2)))) = g i) := by
  intro installed T k b gram g read coeff
  have slots : N.nativeSlotMap (N.readGlobalMeanTensor T z) = g := by
    funext i
    exact (N.readGlobalMeanTensor_slot T z (b i.1) (b i.2)).trans
      (mixed_fourth_zero_tensor_mean site phase wave U V Z a z (b i.1) (b i.2) (N.inside hz))
  have same : N.readGlobalMeanTensor T z = read := by
    change _ = N.ofNativeSlots g
    rw [← slots, N.ofNativeSlots_read]
  refine ⟨same, ?_⟩
  have fixed : N.nativeSlotMap read = g := by rw [← same, slots]
  rw [same]
  constructor
  · intro ann i
    have eq : coeff.comp (N.row z) = read :=
      metricRowCoefficient_comp (N.metric z) (N.positive z hz) (N.row z) (N.onto z hz) read ann
    exact congrFun ((congrArg N.nativeSlotMap eq).trans fixed) i
  · intro test q hq
    have eq : coeff.comp (N.row z) = read := by
      apply N.nativeSlotMap_injective
      rw [fixed]
      exact funext test
    have zero : N.row z q = 0 := hq
    rw [← eq, ContinuousLinearMap.comp_apply, zero, map_zero]

#print axioms registered_fourth_row_test
/-- The stress reader already symmetrizes the two ordered tangent slots.
The entire fourth covector uses twice the single ordered primary/cubic
zero mode and once the quadratic self mode. -/
theorem registered_fourth_stress_projection
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : L) (z : X)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (hz : z ∈ (site.chart a).target) :
    let installed := site.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor installed U V Z
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let read := fun P Q ↦ integerFeedbackStressRead N.stress
      (integerGramBinary (k P) (k Q) (site.chart a) z 0).1
    N.readGlobalMeanTensor T z = -((2 : ℝ) • read U Z + read V V) := by
  intro installed T k read
  let gram := fun P Q u v ↦ formalTrigMean
    (physicalGramCoefficients (k P) (k Q) (site.chart a) z u v)
  have flip (P Q) (u v : X) : gram P Q u v = gram Q P v u :=
    physicalGram_zero_transpose (k P) (k Q) (site.chart a) z u v
  have slot (P Q) (u v : X) :
      read P Q (N.stress.symm (symmetricSquareProduct X u v)) =
        (gram P Q u v + gram Q P u v)/2 := by
    dsimp only [read]
    rw [integerFeedbackStressRead_product,
      (integerGramBinary_apply (k P) (k Q) (site.chart a) z u v 0).1,
      (integerGramBinary_apply (k P) (k Q) (site.chart a) z v u 0).1]
    exact congrArg (fun t : ℝ ↦ (gram P Q u v + t)/2) (flip P Q v u)
  apply N.nativeSlotMap_injective
  funext i
  let u := nativeSlotBasis n i.1
  let v := nativeSlotBasis n i.2
  let s := N.stress.symm (symmetricSquareProduct X u v)
  change N.readGlobalMeanTensor T z s = (-((2:ℝ) • read U Z + read V V)) s
  have full : N.readGlobalMeanTensor T z s =
      -(gram U Z u v + gram Z U u v + gram V V u v) :=
    (N.readGlobalMeanTensor_slot T z u v).trans
      (mixed_fourth_zero_tensor_mean site phase wave U V Z a z u v hz)
  rw [full]
  change _ = -((2 : ℝ) • read U Z s + read V V s)
  rw [smul_eq_mul]
  dsimp only [s]
  rw [slot U Z u v,slot V V u v]
  ring

#print axioms registered_fourth_stress_projection

/-- A necessary fourth-order bound directly on the two original projected
Gram blocks. The same inequality holds at each observed shape row, before
any choice of a normal placement is used in the test. -/
theorem registered_fourth_projected_threshold [DecidableEq L]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (receipt : CommonGridFourthNormalMeans cost site phase wave stage m U V Z)
    (a : L) (z : X) (atObs : z ∈ site.obs a)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (hz : z ∈ N.domain) (imm : Injective (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z))
    (dim : Module.finrank ℝ (CriticalEmbedding.E (criticalDim n)) =
      Module.finrank ℝ X + Module.finrank ℝ (CriticalEmbedding.E h)) :
    let installed := site.withMaterialPhases phase wave
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let read := fun P Q ↦ integerFeedbackStressRead N.stress
      (integerGramBinary (k P) (k Q) (site.chart a) z 0).1
    ‖((2 : ℝ) • read U Z + read V V).comp (N.row z).ker.subtypeL‖ ≤
      ‖integerFeedbackStressRead N.stress‖ * ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ)) := by
  intro installed k read
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _)
    (mul_nonneg (cost.meanError 2).property (Real.rpow_nonneg site.positive.le _)))
  intro q
  have bound := registered_fourth_kernel_threshold site phase wave stage m cost U V Z
    receipt a z atObs N hz imm dim q.val q.property
  rw [registered_fourth_stress_projection site phase wave U V Z a z N (N.inside hz)] at bound
  change ‖-(((2 : ℝ) • read U Z + read V V) q.val)‖ ≤ _ at bound
  rw [norm_neg] at bound
  exact bound

#print axioms registered_fourth_projected_threshold

/-- Exact price of a projected error in the normalization of the fourth
mode jet. Both the target and the normalization use the same amplitude. -/
theorem registered_fourth_normalized_threshold {amp : ℝ} (positive : 0 < amp)
    (e cost error : ℝ) :
    let A₀ := (amp^e)^(-3:ℝ)*amp^(-(e/32))
    (error ≤ cost*amp^(1/8:ℝ) ↔
      A₀⁻¹*error ≤ cost*amp^(1/8+3*e+e/32)) := by
  intro A₀
  have pos : 0 < A₀ := mul_pos
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos positive _) _)
    (Real.rpow_pos_of_pos positive _)
  have exponent : A₀ = amp^(-(3*e+e/32)) := by
    dsimp only [A₀]
    rw [← Real.rpow_mul positive.le,← Real.rpow_add positive]
    congr 1
    ring
  rw [inv_mul_le_iff₀ pos,exponent,
    mul_left_comm (amp^(-(3*e+e/32))) cost,
    ← Real.rpow_add positive,show -(3*e+e/32)+(1/8+3*e+e/32) = (1/8:ℝ) by ring]

#print axioms registered_fourth_normalized_threshold


#print axioms normal_mean_residual_on_kernel
#print axioms masked_normalKernelRead_zero

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_first_mean_sum {p : ℕ} (q : Fin (p+1) → ℝ)
    (K T : ℝ) {G : ℝ} {w d : ℝ} (wp : 0 < w) (w1 : w ≤ 1)
    (hd : 0 ≤ d) (dw : d ≤ w) {O V m : ℝ} (o : 0 ≤ O) (v : 0 ≤ V) (mc : 0 ≤ m)
    {price : ℝ}
    (paid : price ≤ max (O * ∑ j : Fin (p+1), (d/w)^j.val * |K*q j|)
      (m * ((O*V/w) * ∑ j : Fin (p+1), (d/w)^j.val * |G*(T*q j)|))) :
    price ≤ max (O * ∑ j, |K*q j|) (m * ((O*V) * ∑ j, |G*T*q j|)) / w := by
  have shrink (P : Fin (p+1) → ℝ) :
      (∑ j : Fin (p+1), (d/w)^j.val * |P j|) ≤ ∑ j, |P j| :=
    Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (div_nonneg hd wp.le) ((div_le_one wp).mpr dw))
  apply paid.trans
  apply max_le
  · apply (le_div_iff₀ wp).mpr
    apply le_trans _ (le_max_left _ _)
    have reduced := mul_le_mul_of_nonneg_left (shrink (fun j ↦ K*q j)) o
    exact (mul_le_mul_of_nonneg_right reduced wp.le).trans
      (mul_le_of_le_one_right (mul_nonneg o (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) w1)
  · apply (le_div_iff₀ wp).mpr
    apply le_trans _ (le_max_right _ _)
    simp_rw [← mul_assoc G T]
    have reduced := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shrink (fun j ↦ G*T*q j)) (div_nonneg (mul_nonneg o v) wp.le)) mc
    apply (mul_le_mul_of_nonneg_right reduced wp.le).trans_eq
    rw [mul_assoc m, mul_right_comm _ _ w, div_mul_cancel₀ _ wp.ne']

/-- At the first mean the exact admissible width still appears on the
right of the scalar test. This lets a small observation radius buy the
movement even when the nominal fee exceeds the unit-width quote. -/
theorem registered_first_mean_paid_exact {h δ w C : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (wp : 0 < w) (A₀ : ℝ)
    (gate : C*h^(1/40:ℝ)*δ^(3/2:ℝ) ≤ A₀*w) :
    (Real.sqrt h)^2 * (C/w) ≤ A₀ * (h^((1+1:ℝ)/2-1/40) * δ^(-3*(1:ℝ)/2)) := by
  have reduce : C*h^(1/40:ℝ) ≤ A₀*w*δ^(-(3/2:ℝ)) := by
    rw [Real.rpow_neg dp.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos dp _)).mpr gate
  rw [Real.sq_sqrt hp.le, ← mul_div_assoc]
  apply (div_le_iff₀ wp).mpr
  have split : h^(1/40:ℝ)*h^((1+1:ℝ)/2-1/40) = h := by
    rw [← Real.rpow_add hp, show (1/40:ℝ)+((1+1:ℝ)/2-1/40)=1 by norm_num, Real.rpow_one]
  calc
    h*C = C*h^(1/40:ℝ)*h^((1+1:ℝ)/2-1/40) := by rw [mul_assoc,split,mul_comm]
    _ ≤ (A₀*w*δ^(-(3/2:ℝ)))*h^((1+1:ℝ)/2-1/40) :=
      mul_le_mul_of_nonneg_right reduce (Real.rpow_pos_of_pos hp _).le
    _ = _ := by rw [show (-3*(1:ℝ)/2) = -(3/2:ℝ) by norm_num]; ring

theorem registered_first_mean_paid {h δ w C : ℝ}
    (hp : 0 < h) (dp : 0 < δ) (dw : δ ≤ w) (one : w ≤ 1)
    (A₀ : ℝ≥0) (gate : C*h^(1/40:ℝ) ≤ (A₀:ℝ)) :
    (Real.sqrt h)^2 * (C/w) ≤ (A₀:ℝ) * (h^((1+1:ℝ)/2-1/40) * δ^(-3*(1:ℝ)/2)) := by
  have small : δ^(3/2:ℝ) ≤ w :=
    (Real.rpow_le_rpow_of_exponent_ge dp (dw.trans one)
      (show (1:ℝ) ≤ 3/2 by norm_num)).trans ((Real.rpow_one δ).le.trans dw)
  exact registered_first_mean_paid_exact hp dp (dp.trans_le dw) A₀
    ((mul_le_mul_of_nonneg_right gate (Real.rpow_pos_of_pos dp _).le).trans
      (mul_le_mul_of_nonneg_left small A₀.property))

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

/-- This price depends only on the original atlas, windows, observation
grade and the purchased material constants. It precedes the state,
the partition, the Gaussian order and the choice of physical band. -/
def registeredFirstMeanPrice (h : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (p N count : ℕ) (rate value mass joint : ℝ) (positive : 0 < rate)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ) : ℝ :=
  let J := N+2
  let A := materialNativeAmplitudePrice atlas geometry (J+1+1)
  let V := nativeMaterialCoefficientPrice n count (J+1) 0 A mass joint rate value positive
  let q := fun j : Fin (p+1) ↦ (2:ℝ)^(J+1)*(2^(J+1)*A*A)*(fee j.val).1 +
    ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
  let O : ℝ := physicalMaterialOverlap (n:=n) M L
  let trans : ℝ := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J) J
  let geom := originalMeanGeometryFee (h:=h) tensor J B 2 K
  max (O * ∑ j, |K*q j|) (((N+3:ℕ):ℝ) * ((O*trans) * ∑ j, |geom*q j|))

/-- The purchased inverse, row and frame all concern the same rooms.
The field being estimated is the actual triangular mean on this partition. -/
theorem ReachedGaussianPartition.registered_first_mean_bound
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (order p N J : ℕ) (enough : N+p+5 ≤ J)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K) :
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstMeanPrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    Real.sqrt site.δ ≤ (w:ℝ) → ∀ d : ℝ, 0 ≤ d → d ≤ (w:ℝ) →
    ∀ a z, z ∈ site.obs a →
      meanObservationPrice ((E₀.triangleMean R order p scalar d).field ∘
        ((site.chart a).symm : CriticalEmbedding.E n → M)) z N site.δ ≤ C / (w:ℝ) := by
  intro w C rooms targets fine d hd dw a z hz
  have one : (w:ℝ) ≤ 1 := bumps.choose_spec.1
  have w2 : (w:ℝ) ≤ 2*t := by
    change t/128 ≤ 2*t
    linarith only [hw]
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have δw : site.δ ≤ (w:ℝ) := by
    calc
      site.δ = (Real.sqrt site.δ)^2 := (Real.sq_sqrt dp.le).symm
      _ ≤ (w:ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) fine _
      _ ≤ (w:ℝ) := by rw [pow_two]; exact mul_le_of_le_one_right w.property.le one
  let x₀ := (site.chart a).symm z
  have hK : 0 ≤ K := (norm_nonneg _).trans ((rows x₀).section_at
    ((R x₀).subset (Metric.mem_ball_self (R x₀).positive))).2
  have rank : N+2+1 ≤ J := by omega
  have shape (i : ↥E₀.labels) :
      WeightedJetBound (N+2+1) w (R i.val).active (R i.val).normal.row B ∧
      WeightedJetBound (N+2+1) w (R i.val).active (R i.val).normal.frame 2 ∧
      (∀ y ∈ (R i.val).active, FullMetricRowJetPrice metric 0 K ((R i.val).normal.row y)) := by
    obtain ⟨row,_,frame⟩ := (rows i.val).2 w w2 (R i.val).active (R i.val).subset
    refine ⟨⟨row.1,fun k hk ↦ row.2 k (hk.trans rank)⟩,
      ⟨frame.1,fun k hk ↦ frame.2 k (hk.trans rank)⟩,?_⟩
    intro y hy
    obtain ⟨onto,right,bound,jets⟩ := (rows i.val).1 y ((R i.val).subset hy)
    exact ⟨onto,right,bound,fun k hk ↦ jets k (hk.trans (Nat.zero_le _))⟩
  have obs := E₀.triangleMean_observation_from_paid_sources R order p (N+2) J
    (by omega) scalar w one bumps site.smallScale count (fun i ↦ counts i.val)
    (fun i ↦ (rooms i.val).1) rate value mass joint positive (fun i ↦ (rooms i.val).2.1)
    mpos B K hK fee shape (fun i ↦ (rooms i.val).2.2.1.1) (fun i ↦ (rooms i.val).2.2.1.2)
    (fun i ↦ (rooms i.val).2.2.2) targets d hd a z hz
  let A := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+2+1+1)
  let V := nativeMaterialCoefficientPrice n count (N+2+1) 0 A mass joint rate value positive
  let q := fun j : Fin (p+1) ↦ (2:ℝ)^(N+2+1)*(2^(N+2+1)*A*A)*(fee j.val).1 +
    ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
  have result := registered_first_mean_sum (p:=p) q K ‖normalMeanStressReader tensor‖
    w.property one hd dw (Nat.cast_nonneg (physicalMaterialOverlap (n:=n) M L))
    (normalMeanChartPrice site (N+2)).property (Nat.cast_nonneg (N+3))
    (obs.2 N le_rfl site.δ dp.le δw)
  exact result

/-- This is the exact first paid-position inequality on the installed
chart. The same constant rate can be used for every observation point. -/
theorem OriginalChargedRowReturnAt.registered_first_paidPosition
    {k : ℕ} {par : PhysicalFeedbackParameters n k} {det : {t:ℝ // 0<t}}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    (row : OriginalChargedRowReturnAt par det site.amplitude)
    (exponent : site.exponent = blockExponent k + 2*par.β)
    (raw : NativeGridSeedCosts) (C : ℝ)
    (gate : C * site.amplitude^(1/40:ℝ) ≤ (raw.meanMovement (0:Fin 2).castSucc:ℝ)) :
    let i := (0:Fin 2).castSucc
    let t := (1+32:ℝ)*site.amplitude^(blockExponent k/2-par.β-(blockExponent k/640-par.β))
    (Real.sqrt site.amplitude)^(i.succ.val+1) * (C/(t/128)) ≤
      (raw.meanMovement i:ℝ) *
        (site.amplitude^(((i.succ.val:ℝ)+1)/2-1/40) * site.δ^(-3*(i.succ.val:ℝ)/2)) := by
  intro i t
  have one : t/128 ≤ 1 := row.registered_width.2.2.1
  have fine : Real.sqrt site.δ ≤ t/128 := (row.registered_width.2.2.2 site.exponent (.inr exponent)).1
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have fit : site.δ ≤ t/128 := by
    rw [← Real.sq_sqrt dp.le, pow_two]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (fine.trans one)).trans fine
  rw [show i.succ.val = 1 by rfl, Nat.cast_one]
  exact registered_first_mean_paid site.positive dp fit one (raw.meanMovement i) gate

/-- Any larger early movement quote covers the first mean at every
positive stage amplitude at most one. -/
theorem registered_first_mean_gate {C h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    {price : ℝ≥0} (cover : C.toNNReal ≤ price) : C*h^(1/40:ℝ) ≤ (price:ℝ) := by
  have bound : C ≤ (price:ℝ) := (Real.le_coe_toNNReal C).trans (show (C.toNNReal:ℝ) ≤ price from cover)
  exact (mul_le_mul_of_nonneg_right bound (Real.rpow_pos_of_pos hp _).le).trans
    (mul_le_of_le_one_right price.property (Real.rpow_le_one hp.le small (by norm_num)))

#print axioms OriginalChargedRowReturnAt.registered_first_paidPosition
#print axioms registered_first_mean_gate

#print axioms registered_first_mean_paid_exact
#print axioms registered_first_mean_paid
#print axioms ReachedGaussianPartition.registered_first_mean_bound

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_first_weighted_shrink {n J D : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set (CriticalEmbedding.E n)}
    {v w : {s : ℝ // 0 < s}} (width : (v:ℝ) ≤ w) (rank : J ≤ D)
    (j : ℕ) (f : CriticalEmbedding.E n → V) (smooth : ContDiff ℝ ∞ f)
    {P : ℝ} (paid : WeightedJetBound D w O (fun z ↦ (w:ℝ)^j • f z) P) :
    WeightedJetBound J v O (fun z ↦ (v:ℝ)^j • f z) P ∧
    WeightedJetBound J v O f (P/(v:ℝ)^j) := by
  have wp := pow_pos w.property j
  have vp := pow_pos v.property j
  have shrink : WeightedJetBound J v O (fun z ↦ (v:ℝ)^j • f z) P := by
    refine ⟨paid.1,?_⟩
    intro k hk z hz
    have original := paid.2 k (hk.trans rank) z hz
    have reg : ContDiffAt ℝ k f z := smooth.contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_pos wp] at original
    rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_pos vp]
    exact (mul_le_mul (pow_le_pow_left₀ v.property.le width k)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le width j) (norm_nonneg _))
      (mul_nonneg vp.le (norm_nonneg _)) (pow_nonneg w.property.le k)).trans original
  refine ⟨shrink,div_nonneg paid.1 vp.le,?_⟩
  intro k hk z hz
  have scaled := shrink.2 k hk z hz
  rw [iteratedFDeriv_const_smul_apply' (smooth.contDiffAt.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos vp] at scaled
  apply (le_div_iff₀ vp).mpr
  simpa only [mul_comm,mul_left_comm,mul_assoc] using scaled

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

/-- The coefficient of the first mean that the later receivers read.
The observation amplitude and the selected partition do not enter. -/
def registeredFirstSourcePrice (h : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas)
    (p N count : ℕ) (rate value mass joint : ℝ) (positive : 0 < rate)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ) : ℝ :=
  let J := N+2
  let A := materialNativeAmplitudePrice atlas geometry (J+2)
  let V := nativeMaterialCoefficientPrice n count (J+1) 0 A mass joint rate value positive
  let Q := fun j : Fin (p+1) ↦ (2:ℝ)^(J+1)*(2^(J+1)*A*A)*(fee j.val).1 +
    ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
  let O : ℝ := physicalMaterialOverlap (n:=n) M L
  let trans : ℝ := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J) J
  let geom := originalMeanGeometryFee (h:=h) tensor J B 2 |K|
  O * trans * ∑ j, |geom * Q j|

/-- Rebuild all the normal summands at the coarse radius using the
row estimates and the very same fine-band target and density tables. -/
theorem ReachedGaussianPartition.registered_first_mean_sources
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (exp : blockExponent stage ≤ site.exponent) (loss : (raw.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    N+p+5 ≤ J → C ≤ ((raw.mean 0).coefficient:ℝ) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    let d := Real.sqrt site.δ
    let I₁ := Fin (p+1) × ↥E₀.labels
    let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
    let means := fun a : Fin (Fintype.card I₁) ↦
      let P := E₀.triangleFields R order p scalar (enum a).1 (enum a).2
      let gain := d^(enum a).1.val
      (⟨gain • P.field,P.smooth.const_smul gain⟩ : QuarticMeanField n M)
    Nonempty (SpatialNormalMeanSources (q:=q) tensor dual basis site phase wave stage m rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0) := by
  intro N w C enough bought rooms targets d I₁ enum means
  let v : {s : ℝ // 0 < s} := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have vw : (v:ℝ) ≤ w := coarse
  have v1 : (v:ℝ) ≤ 1 := vw.trans bumps.choose_spec.1
  have fit : d ≤ v := Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small exp)
  have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have v2 : (v:ℝ) ≤ 2*t := vw.trans (show t/128 ≤ 2*t by linarith only [hw])
  let D₀ := N+2
  let A := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (D₀+2)
  let V := nativeMaterialCoefficientPrice n count (D₀+1) 0 A mass joint rate value positive
  let TF := fun j : Fin (p+1) ↦ (fee j.val).1
  let PF := fun j : Fin (p+1) ↦ (1+mass*|(fee j.val).2|)*V
  let cost := fun j : Fin (p+1) ↦ |originalMeanGeometryFee (h:=h) tensor D₀ B 2 (abs K) *
    ((2:ℝ)^(D₀+1)*(2^(D₀+1)*A*A)*TF j + ‖integerFeedbackStressRead tensor‖*PF j)|
  have rank : D₀+1 ≤ J := by dsimp only [D₀]; omega
  have high (j : Fin (p+1)) : D₀+1 ≤ J-j.val := by
    have hj := j.isLt
    dsimp only [D₀]
    omega
  have geometry (i : ↥E₀.labels) := (rows i.val).2 v v2 (R i.val).active (R i.val).subset
  refine E₀.triangle_normal_sources_of_material_prices (q:=q) R dual basis phase wave
    stage m order p 0 scalar rates raw w bumps site.smallScale B 2 |K| (abs_nonneg _)
    TF PF cost (fun _ ↦ abs_nonneg _) vw fit small loss ?_ ?_ ?_ ?_ ?_ ?_ bought
  · intro i
    exact ⟨(geometry i).1.1,fun k hk ↦ (geometry i).1.2 k (hk.trans rank)⟩
  · intro i
    exact ⟨(geometry i).2.2.1,fun k hk ↦ (geometry i).2.2.2 k (hk.trans rank)⟩
  · intro i z hz
    have met : (E₀.equation R i).metric z = metric := congrFun (R i.val).metric_eq z
    rw [met]
    obtain ⟨onto,right,bound,jets⟩ := (rows i.val).1 z ((R i.val).subset hz)
    exact ⟨onto,right,bound.trans (le_abs_self _),fun k hk ↦
      (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩
  · intro j i
    have hj : j.val ≤ J := by have hj := j.isLt; omega
    let T := E₀.sharedTargets R order scalar j.val
    exact (registered_first_weighted_shrink vw (high j) j.val (T.chartRead i) (T.smooth i)
      (targets j.val hj i).1).1
  · intro j i
    have hj : j.val ≤ J := by have hj := j.isLt; omega
    let T := E₀.sharedTargets R order scalar j.val
    have density (a : Fin (R i.val).packet.count) :
        WeightedJetBound (D₀+1) v (E₀.equation R i).domain
          (T.densityRead R E₀ order j.val scalar i a) (|(fee j.val).2|/(v:ℝ)^j.val) := by
      have paid := (targets j.val hj i).2 a
      have unscaled := (registered_first_weighted_shrink vw (high j) j.val
        (T.densityRead R E₀ order j.val scalar i a)
        (T.densityRead_spec R E₀ order j.val scalar i a).1 paid).2
      exact ⟨div_nonneg (abs_nonneg _) (pow_nonneg v.property.le _),fun k hk y hy ↦
        (unscaled.2 k hk y hy).trans (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg v.property.le _))⟩
    have jointPrice : ∀ Z ⊆ (R i.val).packet.window,
        (R i.val).packet.JointCoefficientPrice (D₀+1+0) v Z joint := by
      intro Z hZ a count₀ field same ix
      have old := (rooms i.val).2.2.2 Z hZ a count₀ field same ix
      exact ⟨old.1,fun k hk y hy ↦
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le vw k) (norm_nonneg _)).trans
          (old.2 k (hk.trans rank) y hy)⟩
    exact T.normalized_native_tensor R E₀ order j.val 0 scalar i count (counts i.val)
      (rooms i.val).1 rate value positive (rooms i.val).2.1 (D₀+1) w v vw v1 bumps site.smallScale
      mass |(fee j.val).2| joint mpos (abs_nonneg _) (rooms i.val).2.2.1.1 (rooms i.val).2.2.1.2
      density jointPrice
  · intro A₀ j i
    have stress : (E₀.equation R i).stress = tensor := (R i.val).tensor_eq
    rw [stress]
    exact le_abs_self _

#print axioms registeredFirstSourcePrice
#print axioms ReachedGaussianPartition.registered_first_mean_sources

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- The frozen fine-band comparison supplies the two error terms on
these same atoms. The normal summands and their later receiver jets
are obtained from the purchased room and coefficient tables. -/
theorem ReachedGaussianPartition.registered_first_mean_data
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (exp : blockExponent stage ≤ site.exponent) (loss : (raw.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    N+p+5 ≤ J → C ≤ ((raw.mean 0).coefficient:ℝ) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    ∀ (par : PhysicalFeedbackParameters n stage)
      (fine : site.exponent = blockExponent stage + 2*par.β)
      (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀) (eps : ℝ),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas win stage m rates raw
    site.exponent = blockExponent stage + 2*params.β →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    2*eps+eps ≤ (raw.meanError 0:ℝ) →
    let band : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage+2*par.β :=
      Or.inr fine
    let d := Real.sqrt site.δ
    let prim := fun i ↦ E₀.chargedGridPrimary R order p scalar par band i d step
    (∀ o : L, let ob := site.chart o
      let physical := fun z ↦ ∑ i : ↥E₀.labels,
        chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference
          (E₀.triangleMean R order p scalar d).field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y ↦ (physical y-sampled y) u v) z k site.δ
          ((2*eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (leading y-physical y) u v) z k site.δ
          ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates raw
      U U U (0:Fin 2).castSucc) := by
  intro N w C enough bought rooms targets chart charted cover par fine step atoms eps win params
    width movement budget band d prim components waves U
  have inside (o : L) : site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charted cover o
  obtain ⟨source⟩ := E₀.registered_first_mean_sources (q:=q) R dual basis phase wave
    stage m order p J rates raw scalar t hw bumps count counts rate value mass joint positive mpos
    B K fee rows coarse exp loss enough bought rooms targets
  refine E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=q) R dual basis phase wave
    stage m order p N scalar rates raw par band step atoms (2*eps) eps width loss movement
    le_rfl budget inside source ?_ waves
  intro o ob physical sampled leading z hz _ k hk u v
  exact components o z hz k hk u v

#print axioms ReachedGaussianPartition.registered_first_mean_data

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- The same angular table supplies the registered carrier, the full
first-mean data and both bands of later observations. The grid parameters
agree with the early calibrated choice before any late price is read. -/
theorem ReachedGaussianPartition.registered_first_receivers
    {Test : Type*} [Fintype Test]
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (stage m order p J angles : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0<s})
    (meanPosition meanVelocity : ℝ≥0)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value capMass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ capMass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (loss : (costs.mean 0).loss = 0) (eps : ℝ) (budget : 2*eps+eps ≤ (costs.meanError 0:ℝ)) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let pre := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value capMass joint positive B K fee
    N+p+5 ≤ J →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ capMass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ capMass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    let μcap : ℝ≥0 := ⟨capMass,zero_le_one.trans mpos⟩
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((μcap:ℝ)*physicalDensityPolynomialFee p 0 fee),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let meanSource := pre.toNNReal
    let purchased := originalFirstMeanSeedCosts costs N meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*count) angles dimension exponent mass intensity tariff.toNNReal value.toNNReal
    let start := calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ i a, E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p scalar fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p scalar fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar d).field)
        ∀z∈site.obs o,∀k≤N,∀u v:CriticalEmbedding.E n,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((2*eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=((n:ℝ≥0)*2)*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro N w pre enough rooms targets chart charted carries μcap depth H₀ geometry mass intensity tariff
    meanSource purchased raw start actual fixed book
  have fitOrder : p ≤ J := by omega
  obtain ⟨eqn,select⟩ := E₀.charged_grid_priced_primary_receivers_calibrated (codim₁:=q) R
    dual basis stage m order p J count angles scalar rates costs dimension exponent meanSource
    meanPosition meanVelocity rate value positive μcap μcap fee w bumps site.smallScale
    (fun i ↦ counts i.val) (fun i ↦ (rooms i.val).1) (fun i ↦ (rooms i.val).2.1)
    (fun i ↦ (rooms i.val).2.2.1.1) (fun i ↦ (rooms i.val).2.2.1.2)
    (fun i a j hj ↦ (targets j (hj.trans fitOrder) i).2 a)
  refine ⟨eqn,?_⟩
  intro fine band d admitted step spacing atoms slots prim components other later U wave
  have meanReceipt := originalFirstMeanSeedCosts_paid costs N meanSource meanPosition meanVelocity
  have bought : pre ≤ ((raw.mean 0).coefficient:ℝ) :=
    (Real.le_coe_toNNReal pre).trans (show (meanSource:ℝ) ≤ ((raw.mean 0).coefficient:ℝ) from meanReceipt.1)
  have movement : ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 := meanReceipt.2.2.2.1
  have expLe : blockExponent stage ≤ site.exponent :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) fixed.beta_pos.le)).trans_eq fine.symm
  have fit : (d:ℝ) ≤ Real.sqrt (site.amplitude^(blockExponent stage)) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small expLe)
  obtain ⟨src,cover,hc,hl,counted,layout,vel⟩ :=
    select site.exponent band (fit.trans coarse) admitted step spacing atoms slots other later
  let phase := chargedPhaseRegister src other
  have realFine : site.exponent = blockExponent stage+2*actual.β := by rw [eqn]; exact fine
  have data := E₀.registered_first_mean_data (q:=q) R dual basis phase wave stage m order p J
    rates raw scalar t hw bumps count counts rate value capMass joint positive mpos B K fee
    rows coarse expLe loss enough bought rooms targets chart charted carries fixed fine step atoms eps
    realFine movement budget components (fun _ ↦ (d:ℝ)^2)
  exact ⟨src,cover,hc,hl,counted,layout,data,vel⟩

#print axioms ReachedGaussianPartition.registered_first_receivers

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Row" => κ →₀ ℤ

/-- Only equal or opposite formal characters contribute. The formula
retains duplicate positions carrying the same formal label. -/
theorem fourth_gram_resonant_slots {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients ka kb e z u v) =
      ∑ i, ∑ j,
        let x := realVelocityCoefficients pa e z u i
        let y := realVelocityCoefficients pb e z v j
        (if ka.slotLabel i = kb.slotLabel j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0)+
        (if ka.slotLabel i+kb.slotLabel j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0) := by
  classical
  rw [physicalGramCoefficients_mean]
  simp [Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity] <;>
    congr! 24 <;> first | exact Subsingleton.elim _ _ | rfl

/-- The ordered primary/cubic contribution contains only the exact signed
primary characters. The two mean slots have disappeared. -/
theorem fourth_primary_cubic_slots
    (L : MixedPhysicalSite κ «ι» n M) (A C : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover L A) (primaryMean : A.weight.mean = 0)
    (a : «ι») (z u v : X) (hz : z ∈ (L.chart a).target) :
    let p := fun W : MixedPhysicalWeight κ n M ↦
      WeightCarrierTable.integer W.weight W.label (L.phase a) (L.wavelength a)
    let k := fun W : MixedPhysicalWeight κ n M ↦ W.carriers (L.phase a) (L.wavelength a)
    formalTrigMean (physicalGramCoefficients (k A) (k C) (L.chart a) z u v) =
      ∑ i : Fin A.weight.count, ∑ j : Fin C.weight.count,
        let x := realVelocityCoefficients (p A) (L.chart a) z u (some i)
        let y := realVelocityCoefficients (p C) (L.chart a) z v (some j)
        (if A.label i = C.label j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0)+
        (if A.label i+C.label j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0) := by
  classical
  intro p k
  have nonzero (i : Fin A.weight.count) : (k A).label i ≠ 0 := by
    change A.label i ≠ 0
    intro zero
    have read := DFunLike.congr_fun zero (cover.primary i)
    rcases cover.label i with plus | minus
    · simpa only [plus,Finsupp.single_eq_same,Finsupp.zero_apply,one_ne_zero] using read
    · simpa [minus] using read
  have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
  have primaryZero : realVelocityCoefficients (p A) (L.chart a) z u none = (0,0) := by
    have deriv := fderiv_chart_repr_apply (0 : M → Y) (L.chart a) he hz
      (mdifferentiableAt_const : MDifferentiableAt IM 𝓘(ℝ,Y) (0 : M → Y) ((L.chart a).symm z)) u
    change fderiv ℝ (fun _ : X ↦ (0 : Y)) z u = weightChartVelocity (L.chart a) (0 : M → Y) z u at deriv
    have vanishes : weightChartVelocity (L.chart a) (0 : M → Y) z u = 0 := by
      simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply] using deriv.symm
    apply Prod.ext <;> ext j <;>
      simp [realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
        primaryMean,vanishes,demodulatedVelocity]
  let G (i : Option (Fin A.weight.count)) (j : Option (Fin C.weight.count)) :=
    let x := realVelocityCoefficients (p A) (L.chart a) z u i
    let y := realVelocityCoefficients (p C) (L.chart a) z v j
    (if (k A).slotLabel i = (k C).slotLabel j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0)+
    (if (k A).slotLabel i+(k C).slotLabel j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0)
  have row (j) : G none j = 0 := by simp [G,primaryZero]
  have col (i) : G (some i) none = 0 := by
    have h : (k A).slotLabel (some i) ≠ (k C).slotLabel none := nonzero i
    have h' : (k A).slotLabel (some i)+(k C).slotLabel none ≠ 0 := by
      change (k A).label i + 0 ≠ 0
      rw [add_zero]
      exact nonzero i
    simp only [G,if_neg h,if_neg h',zero_add]
  rw [fourth_gram_resonant_slots]
  change (∑ i, ∑ j, G i j) = ∑ i, ∑ j, G (some i) (some j)
  simp only [Fintype.sum_option,row,col,Finset.sum_const_zero,zero_add,add_zero]

#print axioms fourth_primary_cubic_slots

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» J S F M : Type*} {n q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype J] [DecidableEq J]
  {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
  {basis : Module.Basis J ℝ F} {«D» : MixedIntegerWord κ «ι» S F n q}
  {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
  {μ h : ℝ} {rates : MixedInverseRates} {N : ℕ}

/-- The determinant paid on the current word controls the actual mixed
inverse throughout its solving domain. -/
theorem MixedIntegerWord.purchased_mixed_bijective
    (raw : rates.words j β basis «D» e G μ h N)
    (positive : 0 < «D».determinant) (z : E n) (hz : z ∈ «D».domain) :
    Bijective ((«D».geometry j e G μ h).mixed z) := by
  let ξ := «D».xi (h^«D».exponent) z
  let A := normedMixedStressPencil j («D».B z) ξ
  let c := «D».kernel
  have here : z ∈ c.domain := raw.inKernel hz
  apply integerFeedback_bijective_of_reading β basis (c.fiberEquiv z here) A
  have same : (fun i l ↦ A (β l) (c.fiberEquiv z here (basis i)) : Matrix J J ℝ) =
      fun i l ↦ coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)
        (β l) (c.inclusion z (basis i)) := by
    funext i l
    change mixedStressCovector j ξ (β l) (c.fiberEquiv z here (basis i) : S) =
      mixedStressCovector j ξ (β l) (c.inclusion z (basis i))
    rw [c.inclusion_eq z here (basis i)]
  rw [same]
  exact abs_pos.mp (positive.trans_le (raw.det z hz))

/-- The purchased finite inverse sends a homogeneous principal on its
whole solving chart to the zero pair of physical fields. This includes
every lower transport and both zero extensions. -/
theorem MixedIntegerWord.purchased_homogeneous_mode_zero
    (raw : rates.words j β basis «D» e G μ h N)
    (positive : 0 < «D».determinant) {m depth : ℕ} {C K : ℝ}
    (paid : «D».sourcePlaced j e G m depth μ h C K)
    (homogeneous : ∀ z ∈ «D».domain, ∀ u v, integerReturnPrincipal j «D».forcing u v z = 0) :
    paid.some.mode.realField = 0 ∧ paid.some.mode.imagField = 0 := by
  classical
  let geo := «D».geometry j e G μ h
  let pos := geo.positions «D».forcing «D».carrier
  have inj (z) (hz : z ∈ «D».domain) : Injective (geo.mixed z) :=
    (MixedIntegerWord.purchased_mixed_bijective raw positive z hz).injective
  have zero (z) (hz : z ∈ «D».domain) : «D».forcing.1 z = 0 ∧ «D».forcing.2 z = 0 :=
    integerReturnPrincipal_zero_at j «D».forcing z (homogeneous z hz)
  have vanish (d : ℕ) (z) (hz : z ∈ «D».domain) : (pos d).1 z = 0 ∧ (pos d).2 z = 0 :=
    geo.positions_zero_on «D».forcing «D».carrier «D».domain raw.openDomain inj zero d z hz
  have placed (P : Fin (depth+1) → E n → E (criticalDim n))
      (off : ∀ i z, z ∈ «D».domain → P i z = 0) :
      integerReturnPlace e «D».domain (∑ i, P i) = 0 := by
    funext x
    rw [integerReturnPlace_apply]
    split_ifs with hx
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ off i _ hx.2
    · rfl
  constructor
  · rw [paid.some.realPlacement]
    exact placed (fun i ↦ (pos i.val).1) (fun i z hz ↦ (vanish i.val z hz).1)
  · rw [paid.some.imagPlacement]
    exact placed (fun i ↦ (pos i.val).2) (fun i z hz ↦ (vanish i.val z hz).2)

#print axioms MixedIntegerWord.purchased_mixed_bijective
#print axioms MixedIntegerWord.purchased_homogeneous_mode_zero

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

/-- The first source is bought at loss zero. Its actual coefficient is
read from the row prices below. The second mean and all three determinant
prices are left unchanged. -/
def registeredCalibratedSeed (base : NativeGridSeedCosts) : NativeGridSeedCosts :=
  { base with
    mean := fun i => if i = 0 then {base.mean i with loss := 0} else base.mean i
    meanError := fun i => if i = 0 then max (base.meanError i) ⟨3, by norm_num⟩ else base.meanError i }

theorem registered_calibrated_seed_paid (base : NativeGridSeedCosts) :
    let cost := registeredCalibratedSeed base
    (cost.mean 0).loss = 0 ∧ cost.mean 1 = base.mean 1 ∧
    cost.determinant = base.determinant ∧
    ∀ eps : ℝ, eps ≤ 1 → 2*eps+eps ≤ (cost.meanError 0 : ℝ) := by
  intro cost
  refine ⟨?_,?_,rfl,?_⟩
  · simp only [cost,registeredCalibratedSeed,if_pos rfl]
  · simp only [cost,registeredCalibratedSeed,if_neg (by decide : (1 : Fin 2) ≠ 0)]
  · intro eps small
    have fee : (⟨3,by norm_num⟩ : ℝ≥0) ≤ cost.meanError 0 := by
      simp only [cost,registeredCalibratedSeed,if_pos rfl]
      exact le_max_right _ _
    have price : (3:ℝ) ≤ (cost.meanError 0 : ℝ) := fee
    exact (show 2*eps+eps ≤ (3:ℝ) by linarith only [small]).trans price

/-- The first ceiling uses only the four prices at zero. Later ceilings
may use the actual returned prices. A positive amplitude cap and a mass
coefficient can both be accommodated without changing the first ceiling. -/
theorem registered_calibrated_ceilings
    (cap : ℕ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v})
    (weight : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (A₀ B₀ u₀ v₀ : ℝ) :
    ∃ tolerance : ℝ, 0 < tolerance ∧ tolerance ≤ (cap 0 A₀ B₀ u₀ v₀ : ℝ) ∧
      ∀ A B u v : ℕ → ℝ, A 0 = A₀ → B 0 = B₀ → u 0 = u₀ → v 0 = v₀ →
        ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) ∧ ceiling 0 = tolerance ∧
          ∀ k, ceiling k ≤ 1 ∧ ceiling k ≤ (cap k (A k) (B k) (u k) (v k) : ℝ) ∧
            |weight k (A k) (B k) (u k) (v k)| * ceiling k ≤ 1 := by
  let bound (k : ℕ) (a b s t : ℝ) :=
    min 1 (min (cap k a b s t : ℝ) (1+|weight k a b s t|)⁻¹)
  have pos (k : ℕ) (a b s t : ℝ) : 0 < bound k a b s t :=
    lt_min zero_lt_one (lt_min (cap k a b s t).property
      (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))))
  have fits (k : ℕ) (a b s t : ℝ) : bound k a b s t ≤ (cap k a b s t : ℝ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨_,pos 0 A₀ B₀ u₀ v₀,fits 0 A₀ B₀ u₀ v₀,?_⟩
  intro A B u v hA hB hu hv
  refine ⟨fun k => bound k (A k) (B k) (u k) (v k),fun k => pos k _ _ _ _,?_,?_⟩
  · rw [hA,hB,hu,hv]
  · intro k
    let W := |weight k (A k) (B k) (u k) (v k)|
    have hW : 0 ≤ W := abs_nonneg _
    have hD : 0 < 1+W := add_pos_of_pos_of_nonneg zero_lt_one hW
    have room : bound k (A k) (B k) (u k) (v k) ≤ (1+W)⁻¹ :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min_le_left _ _,fits k _ _ _ _,?_⟩
    exact (mul_le_mul_of_nonneg_left room hW).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : W ≤ 1+W)
        (inv_pos.mpr hD).le).trans_eq (mul_inv_cancel₀ hD.ne'))

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

/-- This parameter is available immediately after choosing the grade,
before reserving the degree, angular slots and their positive masses. -/
def registeredCalibratedStart
    (k m : ℕ) (early : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s}) : PhysicalFeedbackParameters n k :=
  pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m early
    (calibratedSpatialMomentGaussianSeedCosts (registeredCalibratedSeed base) atlas geometry k m
      1 1 (fun _ : Unit => d) (fun _ : Unit => power) 1 1 1 1)

/-- Real inverse prices may arrive after the degree. The same calibrated
spatial loss and the same two mean losses give the entire selected parameter. -/
theorem registered_calibrated_start_eq
    (k m : ℕ) (early rates : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s}) :
    let cost := registeredCalibratedSeed base
    let fixed := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early base d power
    ∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
      pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates
        (calibratedSpatialMomentGaussianSeedCosts cost atlas geometry k m N nodes
          (fun _ : Unit => d) (fun _ : Unit => power) mass intensity shape frequency) = fixed := by
  intro cost fixed N nodes mass intensity shape frequency
  dsimp only [fixed,registeredCalibratedStart,pricedGridParameters]
  apply original_native_grid_parameters_of_losses
    (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) tensor dual basis k m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- The actual source and both movement quotes are read before choosing
the amplitude cap. The determinant prices agree with the row return. -/
theorem registered_calibrated_first_purchase
    (k m : ℕ) (early rates : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s})
    (grade mult nodes : ℕ) (source position speed mass intensity shape frequency : ℝ≥0)
    (fraction : {s : ℝ // 0 < s}) :
    let cost := registeredCalibratedSeed base
    let fixed := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early base d power
    let purchased := originalFirstMeanSeedCosts cost grade source position speed
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased atlas geometry k m mult nodes
      (fun _ : Unit => d) (fun _ : Unit => power) mass intensity shape frequency
    pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates raw = fixed ∧
    raw.determinant = cost.determinant ∧ (raw.mean 0).loss = 0 ∧
    source ≤ (raw.mean 0).coefficient ∧ position ≤ (raw.mean 0).coefficient ∧
    speed ≤ (raw.mean 0).coefficient ∧
    ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 ∧
    (∀ eps : ℝ, eps ≤ 1 → 2*eps+eps ≤ (raw.meanError 0:ℝ)) ∧
    0 < pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates raw fraction := by
  intro cost fixed purchased raw
  have seed := registered_calibrated_seed_paid base
  have buy := originalFirstMeanSeedCosts_paid cost grade source position speed
  have late := registered_calibrated_start_eq (q:=q) tensor dual basis geometry k m early rates
    base d power mult nodes mass intensity shape frequency
  refine ⟨?_,rfl,seed.1,buy.1,buy.2.1,buy.2.2.1,buy.2.2.2.1,seed.2.2.2,?_⟩
  · exact (original_calibrated_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=q)
      tensor dual basis atlas geometry k m rates purchased cost (fun _ : Unit => d)
      (fun _ : Unit => power) (fun _ => rfl) mult nodes mult nodes
      mass intensity shape frequency mass intensity shape frequency).trans late
  · exact (pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry
      k m rates raw fraction).1

/-- Specialize the grid cap to the very same row price, fine and
coarse density tables, source order and slot count as the receiver.
Neither the amplitude nor the selected Gaussian partition is an input. -/
def registeredFirstReceiverCap
    (h k m count slots : ℕ) (rates : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s}) (meanPosition meanVelocity : ℝ≥0)
    (rate value capMass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ capMass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ) (fraction : {s : ℝ // 0 < s}) : {v : ℝ // 0 < v} :=
  let depth := nativeGridFeedbackDepth n k
  let p := depth-520
  let N := quarticFeedbackBase m depth (0:Fin 2).castSucc
  let H₀ := quarticFeedbackOrder m depth
  let μcap : ℝ≥0 := ⟨capMass,zero_le_one.trans mpos⟩
  let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
  let intensity : ℝ≥0 := ⟨Real.sqrt ((μcap:ℝ)*physicalDensityPolynomialFee p 0 fee),Real.sqrt_nonneg _⟩
  let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice atlas geometry (H₀+1)*
    ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
  let pre := registeredFirstSourcePrice h tensor atlas geometry p N count
    rate value capMass joint positive B K fee
  let purchased := originalFirstMeanSeedCosts (registeredCalibratedSeed base) N
    pre.toNNReal meanPosition meanVelocity
  let raw := calibratedSpatialMomentGaussianSeedCosts purchased atlas geometry k m
    (physicalMaterialOverlap (n:=n) M L*count) slots (fun _ : Unit => d) (fun _ : Unit => power)
    mass intensity tariff.toNNReal value.toNNReal
  ⟨_,(pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry
    k m rates raw fraction).1⟩

/-- Use the chosen tolerance also as the initial upper bound. The
actual exit then enters the same ceiling at every positive stage. -/
theorem RegisteredFailedStage.entered_registered_ceiling
    {chosen : PhysicalTransferBlocks atlas}
    {centers : L → CriticalEmbedding.E n} {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fout : M → CriticalEmbedding.E (criticalDim n)}
    {σ : ℝ} {β : ℕ → ℝ} {h₀ room tolerance : ℝ} {positive : 0 < room}
    {caps ceiling : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout σ β h₀ room
      (finiteExitCap atlas chosen caps room positive))
    (upper : h₀ ≤ tolerance) (zero : ceiling 0 = tolerance)
    (successor : ∀ k, k ≠ 0 → caps k ≤ ceiling k) :
    failed.state.amplitude ≤ ceiling failed.stage := by
  by_cases atZero : failed.stage = 0
  · rw [atZero,zero]
    exact failed.initial.trans upper
  · exact failed.exit.trans ((finiteExitCap_le_uniform atlas chosen caps room positive failed.stage).trans
      ((min_le_left _ _).trans (successor failed.stage atZero)))

#print axioms registeredFirstReceiverCap
#print axioms RegisteredFailedStage.entered_registered_ceiling
#print axioms registered_calibrated_seed_paid
#print axioms registered_calibrated_ceilings
#print axioms registered_calibrated_start_eq
#print axioms registered_calibrated_first_purchase

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  PolynomialEndpoint
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 SignedPencils.P04
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- Use a single reserved exponent for all later estimates. An arbitrary
finite quote, including the sum of several fees, is paid at the failed
stage whenever its remaining power is at least one fortieth. -/
theorem registered_power_reserve {h u D : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (big : 1 ≤ D) (price : D*u ≤ 1)
    (weighted : ∀ W mass : ℝ, 0 ≤ W → W * u ≤ 1 → mass ≤ W*h^(-(17/20:ℝ)) →
      mass*h^(7/8:ℝ) ≤ u) :
    ∀ cost gain : ℝ, cost ≤ D → 1/40 ≤ gain → cost*h^gain ≤ u := by
  have nn : 0 ≤ D := zero_le_one.trans big
  have paid := weighted D (D*h^(-(17/20:ℝ))) nn price le_rfl
  rw [mul_assoc,← Real.rpow_add hp,show -(17/20:ℝ)+7/8=1/40 by norm_num] at paid
  intro cost gain under margin
  exact (mul_le_mul_of_nonneg_right under (Real.rpow_pos_of_pos hp _).le).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small margin) nn).trans paid)

#print axioms registered_power_reserve

/-- If no embedding exists, the registered selection fails even after
booking any desired finite function of the actual four prices. The
first tolerance is fixed before the choice of initial allowance.
Every later tolerance is determined before selecting the centers. -/
def RegisteredRadialData.FailureAtPricesUsing (route : RegisteredExitRule n)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames data.inventory) (atlas:=atlas)
      (g:=metric) (spray:=data.live) (q:=data.p) (fields:=data.fields) (registeredMaterialTensor n) data.b chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : (↥data.indices), Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K : ℝ, 0 ≤ K →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges)
      (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance metric atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k)| * ceiling k ≤ 1) ∧
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : (↥data.indices) → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall metric Fout
        ((e:ℝ)*slope) (fun k => (route k (parAt k) : ℝ)) h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw' data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code data.weight (fun _ _=>1)
          data.B' data.p (fun i x=>(data.fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          metric (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:(↥data.indices),Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.λ (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2
abbrev RegisteredRadialData.FailureAtEveryPrice {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) : Prop :=
  RegisteredRadialData.FailureAtPricesUsing (registeredOriginalExit n) data


/-- Choose the initial tolerance using only the first quote, then allow
each successor tolerance to read the prices of its own installed chart. -/
theorem RegisteredRadialData.failure_at_every_price_using (route : RegisteredExitRule n)
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.PivotInstallation)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    RegisteredRadialData.FailureAtPricesUsing route data := by
  classical
  have old := OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using route
    (keepPivot:=true) (r:=data.radius) (tol:=data.tolerance)
    (chart:=fun i : ↥data.indices => i.val) (basis₀:=data.b) (g:=target) (dist:=distance)
    (hh:=data.hh) (seed:=data.seed) (core:=data.core) (copies:=data.copies)
    (live:=data.live) (p:=data.p) (rawSmooth:=data.smoothRaw)
    (atlas:=data.preferredAtlas) (fields:=data.fields) pivot data.unitCut data.bounds.1 data.bounds.2.1
    hdist absent (fun _ => (17/20:ℝ)) (fun _ => by norm_num)
  unfold RegisteredRadialData.FailureAtPricesUsing
  intro atlas chart r tol
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := old
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive within comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K hK costs charges W limit upperBound hUpper
  obtain ⟨first,positive₀,_,cut⟩ := registered_calibrated_ceilings limit W
    (max 1 (tol+quote.Kfast+quote.η)) quote.K quote.initialSlowFee quote.initialJointFee
  obtain ⟨mc,hmc,metric,respond⟩ := ask K first hK positive₀ costs charges upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,requested,upper,Fout,e,widthSmall,slope,sp,so,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ := respond request req
  refine ⟨hp,h1,requested,upper,Fout,e,widthSmall,slope,sp,so,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  obtain ⟨ceiling,ceilingPos,zero,bound⟩ :=
    cut rowCost inverseCost slow joint rowZero inverseZero feesAtZero.2 feesAtZero.1
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨ceiling,fun k => ⟨ceilingPos k,bound k⟩,slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,atStage⟩ := atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  let debit := |W k (rowCost k) (inverseCost k) (slow k) (joint k)|
  have fit : max 1 debit * ceiling k ≤ 1 := by
    rcases le_total 1 debit with bigger | smaller
    · rw [max_eq_right bigger]
      exact (bound k).2.2
    · rw [max_eq_left smaller,one_mul]
      exact (bound k).1
  have spend := registered_power_reserve state.positive state.small.le (le_max_left 1 debit)
    fit atStage.2.1
  have entered : h ≤ ceiling k := by
    simpa only [Real.rpow_one,one_mul] using
      spend 1 1 (le_max_left _ _) (by norm_num)
  exact ⟨atStage.1,entered,spend,atStage.2.2⟩

#print axioms RegisteredRadialData.failure_at_every_price_using

theorem RegisteredRadialData.failure_at_every_price
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.PivotInstallation)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    data.FailureAtEveryPrice := by
  exact RegisteredRadialData.failure_at_every_price_using (registeredOriginalExit n) data pivot hdist absent

#print axioms RegisteredRadialData.failure_at_every_price

/-- A counterexample supplies one registered book at
every finite stage price, including its enlarged pivot radius. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_obstruction_for_original_metric
    (target : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) := ⟨target.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal
    ∃ data : RegisteredRadialData target distance, data.PivotInstallation ∧ data.FailureAtEveryPrice := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) := ⟨target.toRiemannianMetric⟩
  obtain ⟨data,pivot⟩ := Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot target dimension
  exact ⟨data,pivot,data.failure_at_every_price pivot rfl absent⟩

#print axioms CriticalEmbedding.Endpoint.registered_obstruction_for_original_metric

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

/-- Keep the observed mesh entry beside the actual first receiver cap. -/
def registeredGridAndMeshCap {k : ℕ} (par : PhysicalFeedbackParameters n k)
    (spectral determinant gridCap : {s : ℝ // 0 < s}) : {s : ℝ // 0 < s} :=
  let entry := exists_original_charged_radial_mesh_entry atlas geometry par spectral determinant
  ⟨min (gridCap:ℝ) entry.choose,lt_min gridCap.property entry.choose_spec.1⟩

theorem registered_grid_and_mesh_paid {k : ℕ} (par : PhysicalFeedbackParameters n k)
    (spectral determinant gridCap : {s : ℝ // 0 < s}) {h : ℝ} (hp : 0 < h)
    (small : h ≤ (registeredGridAndMeshCap geometry par spectral determinant gridCap : ℝ)) :
    h ≤ (gridCap:ℝ) ∧ OriginalChargedRadialMeshAt atlas geometry par spectral determinant h hp := by
  let entry := exists_original_charged_radial_mesh_entry atlas geometry par spectral determinant
  have both : h ≤ min (gridCap:ℝ) entry.choose := small
  exact ⟨both.trans (min_le_left _ _),entry.choose_spec.2.2 h hp (both.trans (min_le_right _ _))⟩

/-- The two fees are those of the full-radius packet choice. The
reserved mass and counts are the ones returned by the installation. -/
theorem registered_calibrated_mixed_charges
    (grade : ℕ → ℕ) (early : ℕ → Fin 3 → MixedInverseRates) (base : ℕ → NativeGridSeedCosts)
    (dᵥ : ℕ) (exponent : {v : ℝ // 0 < v}) (ε₀ : ℝ) (thin : 0 < ε₀) (sheets : ℕ)
    (slots : ℕ → ℕ) (reserve : ℕ → ℝ) (positive : ∀ k, 0 < reserve k)
    (single pair : ℝ≥0)
    (transfer : ℕ → ℝ → ℝ → ℝ → ℝ≥0) (tolerance : ℕ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}) :
    let chart:=original_charged_chart_displacement_near atlas geometry
    let A:=chart.choose_spec.2.choose
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let par := fun k => registeredCalibratedStart (q:=q) tensor dual basis geometry k (grade k)
      (early k) (base k) dᵥ exponent
    ∃charge:RegisteredRadialCharges,charge.transferFee=transfer ∧ charge.tolerance=tolerance ∧
      ∀ k, ∀ slow joint eps h : ℝ, 0 < h → h ≤ (charge.cap atlas geometry (par k) slow joint eps : ℝ) →
          let e:=blockExponent k
          let δ:=chart.choose
          let μ:=tolerance k slow joint eps
          let fee:=transfer k slow joint eps
          let halo:=span*h^(e/2-(par k).β)
          let w:=33*h^(e/2-e/640)/128
          let x:=fun t:Fin 2=>if t=0 then e else e+2*(par k).β
          let step:=fun t=>Real.sqrt (h^(x t))*h^(par k).β
          let c:=⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots k:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
          let one:=(single:ℝ)*h^((par k).η-(par k).β)
          let two:=(pair:ℝ)*h^((exponent:ℝ)*(par k).η-2*(dᵥ:ℝ)*(par k).β)
          h≤(exists_charged_lattice_reference_entry_with_span (par k) A δ fee μ
            chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property μ.property).choose ∧
          h^((par k).η/2)<ε₀ ∧ 0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧
            Real.exp 1*(one/(reserve k)+two/(reserve k)^2)*
              ((4*(Fintype.card (Option (Fin 4→Fin 3))*c^4):ℕ)+1:ℝ)<1 := by
  let held (k : ℕ) : {v : ℝ≥0 // 0 < v} :=
    ⟨⟨reserve k,(positive k).le⟩,show (0:ℝ) < reserve k from positive k⟩
  intro chart A span par
  obtain ⟨charge,fee,allowed,paid⟩ :=
    exists_calibrated_radial_charges (j₀:=tensor) (codim₁:=q) dual basis geometry grade early
      (fun k => registeredCalibratedSeed (base k)) dᵥ exponent ε₀ thin sheets slots held
      (fun _ _ _ _ => single) (fun _ _ _ _ => pair) transfer tolerance
  exact ⟨charge,fee,allowed,fun k => (paid k).2⟩

#print axioms registered_grid_and_mesh_paid
#print axioms registered_calibrated_mixed_charges

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ M «ι» : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

section
variable {J S V : Type*} {q : ℕ} [Fintype J] [DecidableEq J] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Word" => MixedIntegerWord κ «ι» S V n q

/-- A later source order can be tested on the same placed fields. The
transport depth stays fixed. At the word's own width the new numerical
coefficient has no grade-dependent loss in the amplitude exponent. -/
theorem exists_late_native_velocity_on_installed_word
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ V) (R : MixedInverseRates) (N depth : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ coefficient : ℝ≥0, 1 ≤ gain ∧
    ∀ («D» : Word) (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
    ∀ G : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ G →
    ∀ (μ h δ : ℝ), |μ| ≤ 1 → ∀ hh : 0 < h, 0 < δ →
    let w := h^«D».exponent
    δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
    gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
    ∀ seed : ℝ, R.words j basisX basis ({«D» with seed := seed} : Word) e G μ h (N+3+depth) →
    ∀ (m : ℕ) (C K : ℝ) (paid : «D».sourcePlaced j e G m depth μ h C K),
    ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
    W.realField i = paid.some.mode.realField → W.imagField i = paid.some.mode.imagField →
    tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
    ∃ fee : ℝ, let ell : {r : ℝ // 0 < r} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ForcingJet (N+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
      ForcingJet (N+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee ∧
      ∀ (old : ForcingSeedRate) (τ : ℝ) (degree : ℕ), old.Pays h δ τ degree seed →
        (old.times (ForcingSeedRate.fixed coefficient)).Pays h δ τ (degree+1) fee := by
  obtain ⟨gain,slot,hgain,_,buy⟩ := exists_rawWord_native_velocity_price_of_germ
    (κ:=κ) (M:=M) («ι»:=«ι») (q:=q) j basisX basis R N depth det
  refine ⟨gain,slot.coefficient,hgain,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small seed raw m C K paid W tab i hr hi same
  let next : Word := {«D» with seed := seed}
  let piece := «D».purchasedPiece j e G m depth μ h C K raw.openDomain raw.inChart paid
  obtain ⟨fee,fee0,bound,read⟩ := buy next e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
  have jets := read W tab i same (by
    intro y hy c
    rw [hr,hi,same]
    exact piece.position_germ y hy c)
  refine ⟨fee,jets.1,jets.2,?_⟩
  intro old τ degree bought
  apply bought.mul_slot hh hδ fee0
  change fee ≤ (slot.coefficient:ℝ)*δ^(-3/2:ℝ)*seed at bound
  rw [mul_comm] at bound
  simpa [ForcingSeedRate.fixed,ForcingSeedRate.value] using bound

#print axioms exists_late_native_velocity_on_installed_word

end

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ M «ι» J S V : Type*} {n q : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [T2Space M]
  [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n

/-- Re-test the original fourth field at any late order on the coarse
observation width. The coefficients may depend on this order. The losses
are those of the original book chosen before the exponents. -/
theorem late_coarse_fourth_tensor_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ V) (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (A B C : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) A)
    (primaryMean : A.weight.mean = 0)
    (o : «ι») (N : ℕ) (O Z : Set X) (opened : IsOpen O) (inside : Z ⊆ O)
    (target : O ⊆ (site.chart o).target)
    (a : Option (Fin A.weight.count) → ℝ) (b : Option (Fin B.weight.count) → ℝ)
    (c : Fin C.weight.count → ℝ) (prices : Fin 3 → ℝ≥0) :
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let book := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j basisX basis m d R K count
    let P := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j basisX basis r m R K count
    let coarse := blockExponent r
    let fine := coarse + 2 * P.β
    let w : {t : ℝ // 0 < t} :=
      ⟨Real.sqrt (site.amplitude^coarse),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let δ := site.amplitude^fine
    let τ := P.β + P.η
    let src := fun i : Fin 3 ↦ (⟨prices i,(book.2 i).loss⟩ : ForcingSeedRate)
    let rate := quarticGramSeedRate N (src 0) (src 1) (src 2) 2
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let tab := fun W : MixedPhysicalWeight κ n M ↦
      WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o)
    FullVelocityJetTable (tab A) (L.chart o) N w O Z a →
    FullVelocityJetTable (tab B) (L.chart o) N w O Z b →
    (∀ i, ForcingJet N w O Z (fun z ↦ (fullIntegerVelocityOperators (tab C) (L.chart o) z (some i)).1) (c i) ∧
      ForcingJet N w O Z (fun z ↦ (fullIntegerVelocityOperators (tab C) (L.chart o) z (some i)).2) (c i)) →
    (src 0).Pays site.amplitude δ τ 0 (∑ i,a i) →
    (src 1).Pays site.amplitude δ τ 1 (∑ i,b i) →
    (src 2).Pays site.amplitude δ τ 2 (∑ i,c i) →
    ForcingJet N w O Z (A₀⁻¹ • chartTensorField (L.chart o) (mixedFourthZeroTensor L A B C).val)
      ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) := by
  intro L d book P coarse fine w δ τ src rate A₀ tab ja jb jc ma mb mc
  have jet := normalized_fourth_seed_fee_of_modes L A B C o cover N w O Z opened inside target
    primaryMean a b c (src 0) (src 1) (src 2) (e:=coarse) (x:=fine)
    site.positive site.small (add_nonneg P.beta_pos.le P.eta_pos.le) ja jb jc ma mb mc
  have reserve := nativeGridFeedbackParameters_fourth_reserve (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j basisX basis r m R K count N
  change (rate.loss:ℝ)*τ+6*P.β < coarse/64 at reserve
  have exponent : coarse/64 ≤ coarse/32-(rate.loss:ℝ)*τ-3*(fine-coarse) := by
    dsimp only [fine]
    linarith only [reserve]
  have bound := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small exponent) rate.coefficient.property
  apply ForcingJet.congr opened inside (jet.increase bound)
  intro y hy
  change A₀⁻¹ • chartTensorField (L.chart o) (mixedFourthZeroTensor L A B C).val y =
    A₀⁻¹ • mixedFourthZeroForm L A B C o y
  exact congrArg (A₀⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave A B C o y (target hy))

#print axioms late_coarse_fourth_tensor_price

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Retain the original mean and concatenate both quadratures of the
oscillatory lists. No multiplier is applied to the installed fields. -/
def MixedPhysicalWeight.appendModes (A B : Weight) : Weight :=
  let J := Fin A.weight.count ⊕ Fin B.weight.count
  let pick := (Fintype.equivFin J).symm
  { weight := {
      count := Fintype.card J
      mean := A.weight.mean
      meanSmooth := A.weight.meanSmooth
      realField := fun j => Sum.elim A.weight.realField B.weight.realField (pick j)
      imagField := fun j => Sum.elim A.weight.imagField B.weight.imagField (pick j)
      wavelength := fun j => Sum.elim A.weight.wavelength B.weight.wavelength (pick j)
      realSmooth := by
        intro j
        cases pick j with
        | inl i => exact A.weight.realSmooth i
        | inr i => exact B.weight.realSmooth i }
    label := fun j => Sum.elim A.label B.label (pick j) }

theorem MixedPhysicalWeight.appendModes_field (A B : Weight) (zero : B.weight.mean = 0) :
    (A.appendModes B).weight.field = A.weight.field + B.weight.field := by
  let J := Fin A.weight.count ⊕ Fin B.weight.count
  let f := Sum.elim A.weight.realField B.weight.realField
  change A.weight.mean + (∑ j, f ((Fintype.equivFin J).symm j)) =
    (A.weight.mean + ∑ j, A.weight.realField j) + (B.weight.mean + ∑ j, B.weight.realField j)
  rw [(Fintype.equivFin J).symm.sum_comp f,zero,zero_add,add_assoc]
  exact congrArg (A.weight.mean + ·) (Fintype.sum_sum_type f)

private theorem slot_sum_append {a b : ℕ}
    (P : Option (Fin (Fintype.card (Fin a ⊕ Fin b))) → ℝ)
    (A : Option (Fin a) → ℝ) (B : Option (Fin b) → ℝ)
    (base : P none = A none) (zero : B none = 0)
    (left : ∀ i, P (some (Fintype.equivFin (Fin a ⊕ Fin b) (.inl i))) = A (some i))
    (right : ∀ i, P (some (Fintype.equivFin (Fin a ⊕ Fin b) (.inr i))) = B (some i)) :
    ∑ j, P j = (∑ j, A j) + ∑ j, B j := by
  simp only [Fintype.sum_option,base,zero,add_zero,zero_add]
  have partition := (Fintype.equivFin (Fin a ⊕ Fin b)).sum_comp (fun j => P (some j))
  rw [← partition,Fintype.sum_sum_type]
  simp only [left,right] <;> ac_rfl

private def registeredGramSlot (l : Row) (x : Y × Y) (r : Row) (y : Y × Y) : ℝ :=
  (if l = r then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0) +
  (if l+r = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0)

def MixedPhysicalWeight.observedGram (A B : Weight) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  formalTrigMean (physicalGramCoefficients (A.carriers φ wave) (B.carriers φ wave) e z u v)

private def registeredSlotValue (A : Weight) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z v : X) (G : Row → Y × Y → ℝ)
    (i : Option (Fin A.weight.count)) : ℝ :=
  G ((A.carriers φ wave).slotLabel i)
    (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v i)

private theorem registeredSlotValue_append (A B : Weight) (zero : B.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z v : X)
    (G : Row → Y × Y → ℝ) (vanish : G 0 0 = 0) :
    (∑ j, registeredSlotValue (A.appendModes B) φ wave e z v G j) =
      (∑ j, registeredSlotValue A φ wave e z v G j) + ∑ j, registeredSlotValue B φ wave e z v G j := by
  refine slot_sum_append (a:=A.weight.count) (b:=B.weight.count)
    (registeredSlotValue (A.appendModes B) φ wave e z v G)
    (registeredSlotValue A φ wave e z v G) (registeredSlotValue B φ wave e z v G) rfl ?_ ?_ ?_
  · unfold registeredSlotValue
    rw [realVelocityCoefficients_none_of_zero_mean _ zero]
    exact vanish
  · intro i
    simp only [registeredSlotValue,MixedPhysicalWeight.appendModes,MixedPhysicalWeight.carriers,
      LiftedWeightCarriers.slotLabel,LiftedWeightCarriers.integer,WeightCarrierTable.integer,
      realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
      Equiv.symm_apply_apply,Sum.elim_inl]
  · intro i
    simp only [registeredSlotValue,MixedPhysicalWeight.appendModes,MixedPhysicalWeight.carriers,
      LiftedWeightCarriers.slotLabel,LiftedWeightCarriers.integer,WeightCarrierTable.integer,
      realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
      Equiv.symm_apply_apply,Sum.elim_inr]

theorem MixedPhysicalWeight.observedGram_append_right (A B C : Weight)
    (zero : C.weight.mean = 0) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    A.observedGram (B.appendModes C) φ wave e z u v =
      A.observedGram B φ wave e z u v + A.observedGram C φ wave e z u v := by
  unfold observedGram
  rw [fourth_gram_resonant_slots,fourth_gram_resonant_slots,fourth_gram_resonant_slots,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let x := realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i
  let l := (A.carriers φ wave).slotLabel i
  exact registeredSlotValue_append B C zero φ wave e z v (registeredGramSlot l x) (by
    simp [registeredGramSlot])

theorem MixedPhysicalWeight.observedGram_append_left (A B C : Weight)
    (zero : B.weight.mean = 0) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    (A.appendModes B).observedGram C φ wave e z u v =
      A.observedGram C φ wave e z u v + B.observedGram C φ wave e z u v := by
  have flip (D : Weight) :
      D.observedGram C φ wave e z u v = C.observedGram D φ wave e z v u :=
    physicalGram_zero_transpose _ _ _ _ _ _
  rw [flip,flip A,flip B]
  exact C.observedGram_append_right A B zero φ wave e z v u

/-- Test separation with a homomorphism of the free abelian group of labels.
The old modes have charge zero. New modes may have either sign and
may repeat. The extra mean must vanish in the actual field. -/
theorem MixedPhysicalWeight.observedGram_separated (A B : Weight) (zero : B.weight.mean = 0)
    (charge : Row →+ ℤ)
    (old : ∀ i, charge (A.label i) = 0) (fresh : ∀ i, charge (B.label i) ≠ 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    A.observedGram B φ wave e z u v = 0 := by
  refine (physicalGram_zero_of_no_resonance (A.carriers φ wave) (B.carriers φ wave)
    e z u v 0 ?_).1
  intro i j _ active
  have a : charge ((A.carriers φ wave).slotLabel i) = 0 := by
    cases i with
    | none => exact map_zero charge
    | some k => exact old k
  have b : charge ((B.carriers φ wave).slotLabel j) ≠ 0 := by
    cases j with
    | none => exact (active (realVelocityCoefficients_none_of_zero_mean _ zero e z v)).elim
    | some k => exact fresh k
  constructor
  · intro same
    have eq := congrArg charge same
    rw [map_zero,map_sub,a,zero_sub] at eq
    exact b (neg_eq_zero.mp eq.symm)
  · intro same
    have eq := congrArg charge same
    rw [map_zero,map_add,a,zero_add] at eq
    exact b eq.symm

#print axioms MixedPhysicalWeight.appendModes_field
#print axioms MixedPhysicalWeight.observedGram_append_right
#print axioms MixedPhysicalWeight.observedGram_append_left
#print axioms MixedPhysicalWeight.observedGram_separated

theorem MixedPhysicalWeight.observedGram_separated_reverse (A B : Weight) (zero : B.weight.mean = 0)
    (charge : Row →+ ℤ)
    (old : ∀ i, charge (A.label i) = 0) (fresh : ∀ i, charge (B.label i) ≠ 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    B.observedGram A φ wave e z u v = 0 :=
  (physicalGram_zero_transpose (B.carriers φ wave) (A.carriers φ wave) e z u v).trans
    (A.observedGram_separated B zero charge old fresh φ wave e z v u)

/-- An independent list in the second weight, accompanied by the mixed
list in the third weight. The cubic mean is unchanged. The fourth mean
loses precisely the diagonal Gram of the independent list. No restriction
is made on the original third weight, even at old single characters. -/
theorem appended_secondary_means (L : MixedPhysicalSite κ «ι» n M) (U V Z W H : Weight)
    (w0 : W.weight.mean = 0) (h0 : H.weight.mean = 0)
    (charge : Row →+ ℤ)
    (uOld : ∀ i, charge (U.label i) = 0) (vOld : ∀ i, charge (V.label i) = 0)
    (wNew : ∀ i, charge (W.label i) ≠ 0) (hNew : ∀ i, charge (H.label i) ≠ 0)
    (a : «ι») (z u v : X) :
    let V' := V.appendModes W
    let Z' := Z.appendModes H
    (mixedChartLift L U V' Z' 1).formalMean a (L.chart a) u v z =
      (mixedChartLift L U V Z 1).formalMean a (L.chart a) u v z ∧
    (mixedChartLift L U V' Z' 2).formalMean a (L.chart a) u v z =
      (mixedChartLift L U V Z 2).formalMean a (L.chart a) u v z -
        W.observedGram W (L.phase a) (L.wavelength a) (L.chart a) z u v := by
  intro V' Z'
  let G := fun P Q : Weight => P.observedGram Q (L.phase a) (L.wavelength a) (L.chart a) z u v
  have right (A B C : Weight) (zero : C.weight.mean = 0) :
      G A (B.appendModes C) = G A B + G A C :=
    A.observedGram_append_right B C zero _ _ _ _ _ _
  have left (A B C : Weight) (zero : B.weight.mean = 0) :
      G (A.appendModes B) C = G A C + G B C :=
    A.observedGram_append_left B C zero _ _ _ _ _ _
  have cross (A B : Weight) (zero : B.weight.mean = 0)
      (old : ∀ i, charge (A.label i) = 0) (fresh : ∀ i, charge (B.label i) ≠ 0) :
      G A B = 0 ∧ G B A = 0 :=
    ⟨A.observedGram_separated B zero charge old fresh _ _ _ _ _ _,
     A.observedGram_separated_reverse B zero charge old fresh _ _ _ _ _ _⟩
  obtain ⟨uw,wu⟩ := cross U W w0 uOld wNew
  obtain ⟨uh,hu⟩ := cross U H h0 uOld hNew
  obtain ⟨vw,wv⟩ := cross V W w0 vOld wNew
  constructor
  · change -(G U (V.appendModes W) + G (V.appendModes W) U) = -(G U V + G V U)
    rw [right U V W w0,left V W U w0,uw,wu,add_zero,add_zero]
  · change -(G U (Z.appendModes H) + G (Z.appendModes H) U +
        G (V.appendModes W) (V.appendModes W)) =
      -(G U Z + G Z U + G V V) - G W W
    rw [right U Z H h0,left Z H U h0,uh,hu,left V W (V.appendModes W) w0,
      right V V W w0,right W V W w0,vw,wv]
    ring

theorem secondary_fourth_tensor_read (site : MixedPhysicalSite κ «ι» n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (U V Z W H : Weight)
    (w0 : W.weight.mean = 0) (h0 : H.weight.mean = 0)
    (charge : Row →+ ℤ)
    (uOld : ∀ i, charge (U.label i) = 0) (vOld : ∀ i, charge (V.label i) = 0)
    (wNew : ∀ i, charge (W.label i) ≠ 0) (hNew : ∀ i, charge (H.label i) ≠ 0)
    (a : «ι») (z u v : X) (hz : z ∈ (site.chart a).target) :
    let L := site.withMaterialPhases phase wave
    chartBilinCoefficient (L.chart a)
      (mixedFourthZeroTensor L U (V.appendModes W) (Z.appendModes H)).val u v z =
      chartBilinCoefficient (L.chart a) (mixedFourthZeroTensor L U V Z).val u v z -
        W.observedGram W (L.phase a) (L.wavelength a) (L.chart a) z u v := by
  intro L
  rw [mixed_fourth_zero_tensor_mean site phase wave U (V.appendModes W) (Z.appendModes H) a z u v hz,
    mixed_fourth_zero_tensor_mean site phase wave U V Z a z u v hz]
  exact (appended_secondary_means L U V Z W H w0 h0 charge uOld vOld wNew hNew a z u v).2

#print axioms appended_secondary_means
#print axioms secondary_fourth_tensor_read

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M


local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- The coefficients depend on the sample, never on the point at which
the field is differentiated. Negative coefficients are allowed. -/
def MixedPhysicalWeight.rescaledModes (A : Weight) (b : Fin A.weight.count → ℝ) : Weight :=
  { weight := {
      count := A.weight.count
      mean := 0
      meanSmooth := contMDiff_const
      realField := fun i x => b i • A.weight.realField i x
      imagField := fun i x => b i • A.weight.imagField i x
      realSmooth := fun i => contMDiff_const_rescale _ (A.weight.realSmooth i) (b i)
      wavelength := A.weight.wavelength }
    label := A.label }

private theorem registeredVelocity_const (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (b : ℝ) (e : OpenPartialHomeomorph M X) (z u : X) :
    weightChartVelocity e (fun x => b • F x) z u = b • weightChartVelocity e F z u := by
  have vel : actualVelocity (I:=IM) (fun x => b • F x) (e.symm z) =
      b • actualVelocity (I:=IM) F (e.symm z) :=
    const_smul_mfderiv (smooth.mdifferentiable (by simp) (e.symm z)) b
  exact congrArg (fun d => d (inverseChartTangent e z u)) vel

private theorem registeredDemodulation_const (a : ℂ) (r s : Y) (b : ℝ)
    (j : Fin (criticalDim n)) :
    demodulatedVelocity a (b • r) (b • s) j =
      (b : ℂ) * demodulatedVelocity a r s j := by
  simp only [demodulatedVelocity,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

def MixedPhysicalWeight.observedSlot (A : Weight) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) (i : Fin A.weight.count) : Y × Y :=
  realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u (some i)

theorem MixedPhysicalWeight.rescaledModes_slot (A : Weight) (b : Fin A.weight.count → ℝ)
    (smooth : ∀ i, ContMDiff IM IY ∞ (A.weight.imagField i))
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u : X)
    (i : Fin A.weight.count) :
    (A.rescaledModes b).observedSlot φ wave e z u i = b i • A.observedSlot φ wave e z u i := by
  apply Prod.ext <;> ext j <;>
    simp [observedSlot,rescaledModes,realVelocityCoefficients,weightFourierVelocity,
      weightPhaseSlot,weightRealSlot,weightImagSlot,WeightCarrierTable.integer,
      registeredVelocity_const _ (A.weight.realSmooth i),
      registeredVelocity_const _ (smooth i),registeredDemodulation_const,Complex.mul_re,
      Complex.mul_im,PiLp.smul_apply,smul_eq_mul]

/-- Only the old single slot with the same index survives. A signed
multiple of that installed slot is read with exactly its scalar multiplier. -/
theorem rescaled_gram_diagonal (L : MixedPhysicalSite κ «ι» n M) (U : Weight)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM IY ∞ (U.weight.imagField i))
    (distinct : Injective U.label) (oriented : ∀ i, primaryIntegerCharacter (U.label i) = 1)
    (b : Fin U.weight.count → ℝ) (a : «ι») (z u v : X) (hz : z ∈ (L.chart a).target) :
    let slot := U.observedSlot (L.phase a) (L.wavelength a) (L.chart a) z
    U.observedGram (U.rescaledModes b) (L.phase a) (L.wavelength a) (L.chart a) z u v =
      ∑ i, b i * (inner ℝ (slot u i).1 (slot v i).1 + inner ℝ (slot u i).2 (slot v i).2) / 2 := by
  classical
  intro slot
  have signed (i j : Fin U.weight.count) : U.label i + U.label j ≠ 0 := by
    intro h
    have eq := congrArg primaryIntegerCharacter h
    rw [map_add,oriented i,oriented j,map_zero] at eq
    norm_num at eq
  have old := fourth_primary_cubic_slots L U (U.rescaledModes b) cover zero a z u v hz
  apply old.trans
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · let y := (U.rescaledModes b).observedSlot (L.phase a) (L.wavelength a) (L.chart a) z v i
    change ((if U.label i = U.label i then
      (inner ℝ (slot u i).1 y.1 + inner ℝ (slot u i).2 y.2)/2 else 0) +
      (if U.label i + U.label i = 0 then
      (inner ℝ (slot u i).1 y.1 - inner ℝ (slot u i).2 y.2)/2 else 0)) = _
    have eq : y = b i • slot v i := U.rescaledModes_slot b smooth _ _ _ _ _ i
    rw [if_pos rfl,if_neg (signed i i),add_zero,eq]
    change (inner ℝ (slot u i).1 (b i • (slot v i).1) +
      inner ℝ (slot u i).2 (b i • (slot v i).2))/2 = _
    rw [real_inner_smul_right,real_inner_smul_right,mul_add]
  · intro j _ ne
    have miss : U.label i ≠ (U.rescaledModes b).label j := fun eq => ne (distinct eq).symm
    have opposite : U.label i + (U.rescaledModes b).label j ≠ 0 := signed i j
    simp only [if_neg miss,if_neg opposite,zero_add]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Appending the signed copy to the third weight changes the fourth
formal mean by a prescribed linear combination of the old diagonal
energies. The first and second weights have not moved. -/
theorem rescaled_fourth_mean (L : MixedPhysicalSite κ «ι» n M) (U V Z : Weight)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM IY ∞ (U.weight.imagField i))
    (distinct : Injective U.label) (oriented : ∀ i, primaryIntegerCharacter (U.label i) = 1)
    (b : Fin U.weight.count → ℝ) (a : «ι») (z u v : X) (hz : z ∈ (L.chart a).target) :
    let slot := U.observedSlot (L.phase a) (L.wavelength a) (L.chart a) z
    (mixedChartLift L U V (Z.appendModes (U.rescaledModes b)) 2).formalMean a (L.chart a) u v z =
      (mixedChartLift L U V Z 2).formalMean a (L.chart a) u v z -
        ∑ i, b i * (inner ℝ (slot u i).1 (slot v i).1 + inner ℝ (slot u i).2 (slot v i).2) := by
  intro slot
  let R := U.rescaledModes b
  let G := fun A B : Weight => A.observedGram B (L.phase a) (L.wavelength a) (L.chart a) z u v
  have rev : G R U = G U R := by
    have flip : G R U = U.observedGram R (L.phase a) (L.wavelength a) (L.chart a) z v u :=
      physicalGram_zero_transpose _ _ _ _ _ _
    exact flip.trans ((rescaled_gram_diagonal L U cover zero smooth distinct oriented b a z v u hz).trans
      (by
        apply Eq.trans _ (rescaled_gram_diagonal L U cover zero smooth distinct oriented b a z u v hz).symm
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (slot v i).1,real_inner_comm (slot v i).2]))
  have split₁ : G U (Z.appendModes R) = G U Z + G U R :=
    U.observedGram_append_right Z R rfl _ _ _ _ _ _
  have split₂ : G (Z.appendModes R) U = G Z U + G R U :=
    Z.observedGram_append_left R U rfl _ _ _ _ _ _
  have value : G U R = ∑ i, b i *
      (inner ℝ (slot u i).1 (slot v i).1 + inner ℝ (slot u i).2 (slot v i).2) / 2 :=
    rescaled_gram_diagonal L U cover zero smooth distinct oriented b a z u v hz
  change -(G U (Z.appendModes R) + G (Z.appendModes R) U + G V V) =
    -(G U Z + G Z U + G V V) - _
  rw [split₁,split₂,rev,value,← Finset.sum_div]
  ring

#print axioms MixedPhysicalWeight.rescaledModes_slot
#print axioms rescaled_gram_diagonal
#print axioms rescaled_fourth_mean

end CriticalEmbedding.Convergence

end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The receiving grade is known from the index before any price is read. -/
def registeredBlockComparison (r : ℕ) : ℝ≥0 :=
  ⟨4*4 + (2:ℝ)^(Checks.outputGrade (blockExponent (r+1))) * (10*4^2),by positivity⟩

def registeredBlockVelocity (_ : ℕ) : ℝ≥0 := ⟨4*4,by norm_num⟩

theorem registered_block_budgets {n : ℕ} {M ι : Type*} [Fintype ι] [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    {A : BufferedScalarAtlas ι n M} {B : PhysicalTransferBlocks A}
    (prices : QuarticBlockPrices B registeredBlockComparison registeredBlockVelocity) (r : ℕ) :
    4*(4:ℝ) ≤ (B.block r).velocityPrice ∧
    4*4 + (2:ℝ)^(B.block (r+1)).grade * (10*4^2) ≤ (B.block r).comparisonPrice := by
  rw [(prices r).2.2.2,(prices r).2.2.1,(prices (r+1)).1]
  exact ⟨le_rfl,le_rfl⟩

/-- A finite quote for all the nonzero mixed modes. -/
def registeredMixedSquares (book : Fin 3 → ℝ × ℝ) : ℝ :=
  ∑ i, ((book i).1^2 + (book i).2^2)

/-- Squaring the coefficient pays a gain of 3/80, which exceeds the
1/40 gain available from the installed schedule. -/
theorem registered_mixed_discount {D h u : ℝ} (hp : 0 < h) (hu : u ≤ 1)
    (paid : ∀ cost gain : ℝ, cost ≤ D → 1/40 ≤ gain → cost*h^gain ≤ u)
    (book : Fin 3 → ℝ × ℝ) (fits : registeredMixedSquares book ≤ D) (i : Fin 3) :
    (book i).1*h^(3/160:ℝ) ≤ 1 ∧ (book i).2*h^(3/160:ℝ) ≤ 1 := by
  have one (c : ℝ) (hc : c^2 ≤ D) : c*h^(3/160:ℝ) ≤ 1 := by
    have sq := (paid (c^2) (3/160+3/160) hc (by norm_num)).trans hu
    rw [Real.rpow_add hp,← pow_two,← mul_pow] at sq
    nlinarith only [sq,sq_nonneg (c*h^(3/160:ℝ)-1)]
  have both : (book i).1^2 + (book i).2^2 ≤ D :=
    (Finset.single_le_sum (f:=fun j => (book j).1^2 + (book j).2^2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)).trans fits
  exact ⟨one _ ((le_add_of_nonneg_right (sq_nonneg _)).trans both),
    one _ ((le_add_of_nonneg_left (sq_nonneg _)).trans both)⟩

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- Preserve the exact exponent from the grid selector. -/
theorem registered_grid_loss (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) (i : Fin 3) :
    let d := nativeGridFeedbackDepth n r
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K count P
    ∀ loss : ℝ, loss ≤ (K.primaryCount.loss:ℝ)*(P.β+P.η) →
      (rates i).cutLoss+((i.val+2:ℕ):ℝ)*loss+(rates i).seedLoss ≤ 1/160 := by
  intro d P rates loss hl
  let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count
  let inventory := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
  have p := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ i)
  change (((i.val+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ)+((book.1 i).loss:ℝ))*(P.β+P.η) ≤ 1/160 at p
  have cap : 0+((i.val+2:ℕ):ℝ)*((K.primaryCount.loss:ℝ)*(P.β+P.η))+
      ((book.1 i).loss:ℝ)*(P.β+P.η) ≤ 1/160 := by nlinarith only [p]
  exact (add_le_add (add_le_add (le_refl (0:ℝ))
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((i.val+2:ℕ):ℝ))))
    (le_refl (((book.1 i).loss:ℝ)*(P.β+P.η)))).trans cap

/-- Spend the unused part of the loss allowance directly in the active
source sum. Neither the source nor either returned mode is changed. -/
private theorem registered_mode_sums {h A g B K E₀ S₀ velocity error loss : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1/100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss ≤ 1/160) (depth : 3 ≤ g*((L+1 : ℕ) : ℝ))
    (move : K*B*h^(3/160:ℝ) ≤ 1) (last : E₀*B*h^(3/160:ℝ) ≤ 1) :
    let v := h^A
    let i := r+1
    S₀ ≤ B*h^(-loss)*v^(-3*(r : ℝ)/2) →
    velocity ≤ K*v^(-3/2 : ℝ)*S₀ →
    error ≤ E₀*h^(g*((L+1 : ℕ) : ℝ))*S₀ →
    (Real.sqrt h)^(i+1)*velocity ≤ 1 * (h^(((i : ℝ)+1)/2-1/40)*v^(-3*(i : ℝ)/2)) ∧
    (Real.sqrt h)^(i+1)*error ≤ 1*h^(2+1/8 : ℝ) := by
  intro v i active movement residual
  have charged : S₀ ≤ (B*h^(3/160:ℝ))*h^(-(loss+3/160))*v^(-3*(r : ℝ)/2) := by
    rw [mul_assoc B,←Real.rpow_add hh,show (3:ℝ)/160 + -(loss+3/160) = -loss by ring]
    exact active
  have entered : loss+3/160 ≤ 1/40 := by linarith only [reserve]
  have paid := integerReturn_quartic_purchase (r:=r) (L:=L) hh h1 hA smallA hr
    (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE entered depth charged movement residual
  rw [mul_assoc] at move last
  have vv : 0 < v := Real.rpow_pos_of_pos hh _
  exact ⟨paid.1.trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg vv.le _))),
    paid.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

namespace MixedStageInput
variable {L : MixedPhysicalSite κ «ι» n M} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ}
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} {cover : MixedPrimaryCover L U}
  (S₀ : MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U V Z i cover)
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth

/-- Only the zero mode remains to be paid at the fixed block price. -/
def RegisteredMeanBounds : Prop :=
  (∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude)^(i.succ.val+1)*S₀.meanValue b z ≤
    3*(L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2))) ∧
  (∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*S₀.meanError b z k ≤
    3*L.amplitude^(2+1/8:ℝ))

theorem registered_mean_of_prices (move : (c.meanMovement:ℝ) ≤ 3) (last : (c.meanError:ℝ) ≤ 3) :
    S₀.RegisteredMeanBounds j β basis := by
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  exact ⟨fun b z hz => (S₀.meanMovement b z hz).trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg L.positive.le _) (Real.rpow_nonneg hv.le _))),
    fun b z hz k hk => (S₀.meanLast b z hz k hk).trans
      (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg L.positive.le _))⟩

/-- Reuse the actual word pieces, their quadratures, summands, masks
and supports, with the previous output unchanged at each stage. -/
def registeredPaidStage
    (tight : c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss ≤ 1/160)
    (discount : let bill := mixedChainPrices (q:=q) j β basis L R c m depth (i.val+2) cover.countRate
      bill.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ bill.2*L.amplitude^(3/160:ℝ) ≤ 1)
    (mean : S₀.RegisteredMeanBounds j β basis) : PaidQuarticStage L m U V Z i (4,4) := by
  classical
  let «D» := S₀.data j β basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j β basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H L.scale L.reference
    L.smooth L.slope L.δ m P (S₀.paidMean j β basis)
  refine PaidQuarticStage.ofComponents (L := L) (U := U) (V := V) (Z := Z) (i := i)
    «D» P modes (fun a ↦ (S₀.words a).label) physicalMean
    (fun a ↦ (S₀.paidModes j β basis a).1) (fun a b z hz ↦ ((S₀.paidModes j β basis a).2 b z hz).2)
    (S₀.uses_source j β basis) ?_
  intro priorB priorC b z hz
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have C₀ : 0 ≤ fees.1 := zero_le_one.trans E.1
  have K₀ : 0 ≤ fees.2 := E.2.1
  have hT : 0 ≤ L.transition m := zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice,packetTransitionPrice]; positivity
  have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice,packetTransportPrice]; positivity
  have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv E.1 K₀
    c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
  let B := (c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed
  have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a+x)*L.amplitude^(3/160:ℝ) ≤ 1) :
      x*L.amplitude^(3/160:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
      (Real.rpow_nonneg L.positive.le _)).trans hf
  have pay (k : ℕ) (hk : k ≤ m) := registered_mode_sums (r := i.val) (L := depth) L.positive L.small
    L.exponent_nonneg L.exponent_small (by omega)
    (show 0 ≤ B by dsimp only [B]; positivity)
    nonnegM nonnegE tight S₀.depthGain
    (discounted _ _ c.meanMovement.property discount.1)
    (discounted _ _ c.meanError.property discount.2)
    (S₀.seedSum j β basis b z hz priorB priorC) bound.1 (bound.2 k hk)
  constructor
  · rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mean.1 b z hz) (pay 0 (Nat.zero_le m)).1).trans_eq
      (by rw [←add_mul,show (3:ℝ)+1 = 4 by norm_num] <;> rfl)
  · intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mean.2 b z hz k hk) (pay k hk).2).trans_eq
      (by rw [←add_mul,show (3:ℝ)+1 = 4 by norm_num] <;> rfl)

end MixedStageInput

#print axioms registered_block_budgets
#print axioms registered_mixed_discount
#print axioms registered_grid_loss
#print axioms MixedStageInput.registeredPaidStage

end CriticalEmbedding.Convergence

end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- All occupied nonzero modes of these exact three outputs are paid
from the late square sum. The fixed mean prices can be checked directly
on the source before it is converted into a mixed stage. -/
theorem registered_quartic_packet_of_history
    {ι J S F M : Type*} {n q : ℕ} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (box : Finset (Fin n → ℤ)) (block : TransferBlock)
    (budget : 4*(4:ℝ) ≤ block.velocityPrice ∧ 4*4 + (2:ℝ)^m * (10*4^2) ≤ block.comparisonPrice)
    {K₀ E₀ : ℝ} (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀ E₀)
    (first : K₀ ≤ 4) (remainder : E₀ ≤ 4)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (history : SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box
      primary.selected cover)
    (move : ∀ i, (cost.meanMovement i:ℝ) ≤ 3) (error : ∀ i, (cost.meanError i:ℝ) ≤ 3)
    {D u : ℝ} (unit : u ≤ 1)
    (paid : ∀ a gain : ℝ, a ≤ D → 1/40 ≤ gain → a*site.amplitude^gain ≤ u) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j dual basis site.atlas win r m raw cost
    let book := spatialFeedbackPrices (q:=q) j dual basis site.atlas win r m inverse cost
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    registeredMixedSquares book ≤ D →
    ∃ Q : QuarticPacketFamily n M, ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticPacketPrices Q L.demand L.reference (L.chart b) z block m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  intro L win raw P book loss fits
  let d := nativeGridFeedbackDepth n r
  let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
  let R := fun i : Fin 3 => (raw i).buffered
  let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M)
    j dual basis r m d R Q (nativeGridCountRate ι n) P
  have tight (i : Fin 3) :=
    registered_grid_loss (κ:=ℕ⊕ℕ) («ι»:=ι) (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate ι n) i cover.loss loss
  have discount (i : Fin 3) :
      let amount := mixedChainPrices (q:=q) j dual basis L (R i) (rates i)
        (quarticFeedbackBase m d i) d (i.val+2) cover.countRate
      amount.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ amount.2*L.amplitude^(3/160:ℝ) ≤ 1 := by
    intro amount
    have cap : amount.1 ≤ (book i).1 ∧ amount.2 ≤ (book i).2 := by
      dsimp only [amount,book,spatialFeedbackPrices,earlyMixedWeightPrices]
      rw [mixedChainPrices_eq_early j dual basis site.atlas win L rfl rfl]
      exact earlyMixedPrice_monotone (κ:=ℕ⊕ℕ) (q:=q) j dual basis site.atlas win
        (R i) (rates i) (quarticFeedbackBase m d i) d (i.val+2) many
    have rate := registered_mixed_discount site.positive unit paid book fits i
    have pos : 0 ≤ L.amplitude^(3/160:ℝ) := Real.rpow_nonneg L.positive.le _
    exact ⟨(mul_le_mul_of_nonneg_right cap.1 pos).trans rate.1,
      (mul_le_mul_of_nonneg_right cap.2 pos).trans rate.2⟩
  let second := history.second.registeredPaidStage j dual basis (tight 0) (discount 0)
    (history.second.registered_mean_of_prices j dual basis (move 0) (error 0))
  let third := history.third.registeredPaidStage j dual basis (tight 1) (discount 1)
    (history.third.registered_mean_of_prices j dual basis (move 1) (error 1))
  let fourth := history.fourth.registeredPaidStage j dual basis (tight 2) (discount 2)
    (history.fourth.registered_mean_of_prices j dual basis (move 2) (error 2))
  obtain ⟨W,selected,firstPrice⟩ := primary.componentSolve.exists_weight
  have same : W = primary.selected.weight := selected
  rw [same] at firstPrice
  refine ⟨QuarticPacketFamily.ofWeights
    ![primary.selected.weight,second.output.weight,third.output.weight,fourth.output.weight],?_⟩
  exact quarticPacketPrices_of_paidStages L m d block primary.selected (fun _ => (4,4))
    second third fourth K₀ E₀ firstPrice 4 4 (by norm_num) first remainder budget
    (fun _ => ⟨le_rfl,le_rfl⟩)

#print axioms registered_quartic_packet_of_history

end CriticalEmbedding.Convergence

end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Put all late charges into the allowance of the same stage. -/
def registeredBlockWeight (book : Fin 3 → ℝ × ℝ) (first K E : ℝ) : ℝ :=
  max (registeredMixedSquares book) (max first (max (K^2) (E^2)))

theorem registered_block_gate {D h u : ℝ} (hp : 0 < h) (hu : u ≤ 1)
    (paid : ∀ cost gain : ℝ, cost ≤ D → 1/40 ≤ gain → cost*h^gain ≤ u)
    (book : Fin 3 → ℝ × ℝ) (first K E : ℝ)
    (fits : registeredBlockWeight book first K E ≤ D) :
    registeredMixedSquares book ≤ D ∧ first*h^(1/40:ℝ) ≤ 3 ∧
    K*h^(3/160:ℝ) ≤ 1 ∧ E*h^(3/160:ℝ) ≤ 1 := by
  have one (c : ℝ) (hc : c^2 ≤ D) : c*h^(3/160:ℝ) ≤ 1 := by
    have sq := (paid (c^2) (3/160+3/160) hc (by norm_num)).trans hu
    rw [Real.rpow_add hp,← pow_two,← mul_pow] at sq
    nlinarith only [sq,sq_nonneg (c*h^(3/160:ℝ)-1)]
  have a := max_le_iff.mp fits
  have b := max_le_iff.mp a.2
  have c := max_le_iff.mp b.2
  exact ⟨a.1, (paid first (1/40) b.1 le_rfl).trans (hu.trans (by norm_num)),
    one K c.1, one E c.2⟩

section RegisteredLoss

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)

/-- The primary rate also has the full 3/160 margin. -/
theorem registered_primary_loss (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0) (spatial : 2 * (n : ℝ) ≤ K.primaryCount.loss) :
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    spatialPrimaryLoss n P.β P.β ≤ 1 / 160 := by
  intro P
  have fee := nativeGridFeedbackParameters_primary_fee (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m R K count
  have counted := mul_le_mul_of_nonneg_right spatial (add_nonneg P.beta_pos.le P.eta_pos.le)
  have exactLoss : spatialPrimaryLoss n P.β P.β ≤ 2 * (n : ℝ) * (P.β + P.η) := by
    unfold spatialPrimaryLoss
    nlinarith only [mul_nonneg (Nat.cast_nonneg n) P.beta_pos.le,
      mul_nonneg (Nat.cast_nonneg n) P.eta_pos.le]
  exact (exactLoss.trans counted).trans fee

end RegisteredLoss

/-- Close the physical packet at the originally fixed block prices
from the selected history on that very site's windows. -/
theorem registered_fixed_packet_of_history
    {ι J S F M : Type*} {n q : ℕ} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas ι n M)
    (geometry : MixedPriceGeometry atlas) (inverse : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts)
    (chosen : PhysicalTransferBlocks atlas) (centers : ι → E n)
    (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
    (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (phase₀ : ι → (ℕ ⊕ ℕ) → E n → ℝ) (wave₀ : ι → (ℕ ⊕ ℕ) → ℝ)
    (prices : QuarticBlockPrices chosen registeredBlockComparison registeredBlockVelocity)
    (move : ∀ i, (cost.meanMovement i:ℝ) ≤ 3) (error : ∀ i, (cost.meanError i:ℝ) ≤ 3)
    {D u : ℝ} (unit : u ≤ 1)
    (paid : ∀ a gain : ℝ, a ≤ D → 1/40 ≤ gain → a*state.amplitude^gain ≤ u) :
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ μpos μone r sampling.β sampling.beta_pos.le sampling.fine_width state phase₀ wave₀
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) j dual basis atlas geometry r m raw cost
    let book := spatialFeedbackPrices (q:=q) j dual basis atlas geometry r m inverse cost
    registeredMixedSquares book ≤ D →
    ∀ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (box : Finset (Fin n → ℤ))
      (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
      (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
      cover.countRate ≤ cost.primaryCount.coefficient →
      (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
      SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box primary.selected cover →
    PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ) r sampling.β state := by
  intro m site raw P book fits phase wave box primary cover many loss history
  exact registered_quartic_packet_of_history (q:=q) j dual basis site phase wave r m inverse cost box
    (chosen.block r) (registered_block_budgets prices r) primary (by norm_num) (by norm_num)
    cover many history move error unit paid loss fits

#print axioms registered_block_gate
#print axioms registered_primary_loss
#print axioms registered_fixed_packet_of_history

end CriticalEmbedding.Convergence

end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

local notation "Pos" => {s : ℝ // 0 < s}

section RegisteredCountedAtoms
open scoped Classical
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance registeredDiscountedChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance registeredDiscountedChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance registeredDiscountedFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

private theorem registered_primary_sums {h loss A P E v e : ℝ} (hh : 0 < h) (small : h ≤ 1)
    (ha : 0 ≤ A) (hp : 0 ≤ P) (he : 0 ≤ E) (reserve : loss ≤ 1/160)
    (move : A*P*h^(3/160:ℝ) ≤ 1) (last : A*E*h^(3/160:ℝ) ≤ 1)
    (value : v ≤ A*P*h^(-loss)) (residual : e ≤ A*(E*h^(2:ℝ))*h^(-loss)) :
    |Real.sqrt h| * v ≤ 1*h^(1/2-1/40:ℝ) ∧
      |Real.sqrt h| * e ≤ 1*h^(2+1/8:ℝ) := by
  have same (a : ℝ) : A*a*h^(-loss) = (A*h^(3/160:ℝ))*a*h^(-(loss+3/160)) := by
    calc
      _ = A*a*(h^(3/160:ℝ)*h^(-(loss+3/160))) := by
        rw [←Real.rpow_add hh,show (3:ℝ)/160 + -(loss+3/160) = -loss by ring]
      _ = _ := by ring
  have accepted := spatialPrimary_two_charges hh small
    (mul_nonneg ha (Real.rpow_nonneg hh.le (3/160:ℝ))) hp he
    (show loss+3/160 ≤ 1/40 by linarith only [reserve]) (value.trans_eq (same P))
    (residual.trans_eq (same (E*h^(2:ℝ))))
  rw [mul_right_comm A P] at move
  rw [mul_right_comm A E] at last
  exact ⟨accepted.1.trans (mul_le_mul_of_nonneg_right move (Real.rpow_nonneg hh.le _)),
    accepted.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

variable {«ι» M : Type*} [Fintype «ι»] {N : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (B : Fin N → FixedGaussianMaterial L)
  (t : Fin N → ℝ) (law : Measure (Fin N)) [IsFiniteMeasure law]
  (G : GlobalSamplingPrimary (Fin N) n M)
local notation "waveAt" => (fun a : Fin N ↦ ((B a).width:ℝ)^2)
local notation "activeAt" => (fun b z ↦ activeIntegerPacketModes L.chart
  (fun a : Fin N ↦ (B a).source) (fun a ↦ (B a).body) b z)
local notation "readings" => (fixedLabelCells N).positions law id G

/-- The same counted atoms and homogeneous rows fit fixed primary prices. -/
def registeredPrimaryCosts (m depth S : ℕ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/160)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin N, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ L.obs b →
      ((activeAt b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*L.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin N, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (waveAt a) (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin N, ((B a).width:ℝ) ≤ 1) (band : ∀ a, L.δ ≤ waveAt a)
    (buffer : Pos)
    (sourceGain : ∀ a : Fin N, (waveAt a)*(((B a).width:ℝ)/buffer)^S ≤ L.amplitude^(2:ℝ))
    (row : Fin N → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      L.reference L.σ u v =ᶠ[𝓝 x] ((waveAt a)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin N, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      L.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (realEq : ∀ a, (readings).realPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (imagEq : ∀ a, (readings).imagPosition a = Real.sqrt (L.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)) :
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m depth
    let P := packetTransitionPrice (L.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor L.atlas L.window L.closed L.inside m*E
    A*P*L.amplitude^(3/160:ℝ) ≤ 1 → A*Q*L.amplitude^(3/160:ℝ) ≤ 1 →
    SampledPrimaryCosts (fixedLabelCells N) law id G waveAt L m depth 1 1 := by
  intro A g P Q move last
  let original := spatialPrimaryCosts_of_counted_atoms_direct L B t law G m depth S
    δ ν hδ hν (reserve.trans (by norm_num)) tags halo radius freq shape E intensity count
    raw profile frequency small band buffer sourceGain row reconstructed regular jet realEq imagEq
  let coef (a : Fin N) := Real.sqrt (L.amplitude^((n:ℝ)*δ))*Real.sqrt (t a)
  let h := L.amplitude
  let charge (b : «ι») (z : X) (C₀ : ℝ) (a : Fin N) := coef a * (if a ∈ activeAt b z then C₀ else 0)
  have c0 (a : Fin N) : 0 ≤ coef a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpos := L.positive
  have TR := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside g
  have tr0 : 0 ≤ packetTransitionPrice (L.transition g) g := by
    have hT : 0 ≤ L.transition g := zero_le_one.trans TR.1
    unfold packetTransitionPrice
    positivity
  have ep0 := (gaussianProjectionFactor_spec L.atlas L.window L.closed L.inside m).2.1
  have Q0 : 0 ≤ Q := mul_nonneg ep0 E.2
  have P0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  have A0 : 0 ≤ A := by dsimp [A,spatialPrimaryTotalPrice]; positivity
  have paid (b : «ι») (z : X) (hz : z ∈ L.obs b) (v : ℝ) (vn : 0 ≤ v) :
      ∑ a, charge b z v a ≤ A*v*h^(-spatialPrimaryLoss n δ ν) := by
    have grid := direct_counted_root_sum (n := n) (activeAt b z) tags h δ ν hpos L.small hδ hν
      halo radius t v vn intensity (count b z hz)
    have equal : (∑ a, charge b z v a) = ∑ a ∈ activeAt b z, coef a*v := by
      simp only [charge,mul_ite,mul_zero,activeIntegerPacketModes,Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    exact equal.trans_le grid
  have realFee0 : 0 ≤ Q*h^(2:ℝ) := mul_nonneg Q0 (Real.rpow_nonneg hpos.le _)
  have totals (b : «ι») (z : X) (hz : z ∈ L.obs b) :=
    registered_primary_sums hpos L.small A0 P0 Q0 reserve move last
      (paid b z hz P P0) (paid b z hz (Q*h^(2:ℝ)) realFee0)
  refine { original with movement := ?_, comparison := ?_ }
  · intro b z hz
    simp only [pow_one,zero_add,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact (totals b z hz).1
  · intro b z hz k hk
    simp only [pow_one]
    exact (totals b z hz).2

#print axioms registeredPrimaryCosts
end RegisteredCountedAtoms
end CriticalEmbedding.Convergence
end

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
open Module MeasureTheory Metric Filter IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
  CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.IntegerCarriers Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open scoped BigOperators Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

/-- The first projected weight uses the installed fields and their
original labels. Only the two finite bounds are replaced. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_charged_site_primary
    {ι I₁ : Type*} [Fintype ι] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key ι n M) (m d S : ℕ) :
    let layout := Σ j : (Σ i : I₁, Fin (points i)), Fin 1 × Fin (atoms j.1 j.2).count
    let num := Fintype.card layout
    let enum : Fin num ≃ layout := (Fintype.equivFin layout).symm
    let chosen := fun a : layout ↦ (atoms a.1.1 a.1.2).positions (prim a.1.1 a.1.2)
    let flat : GlobalSamplingPrimary (Fin num) n M :=
      ⟨fun j ↦ (chosen (enum j)).realPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagPosition (enum j).2.2,
       fun j ↦ (chosen (enum j)).realSmooth (enum j).2.2,
       fun j ↦ (chosen (enum j)).imagSmooth (enum j).2.2⟩
    let wave := fun j : Fin num ↦ waves ⟨(enum j).1,(enum j).2.2⟩
    let cells := fixedLabelCells num
    let law := primaryAtomicLaw (fun _ : Fin num ↦ (1:ℝ))
    let U : MixedPhysicalWeight Key n M :=
      ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    ∀ (B : Fin num → FixedGaussianMaterial site) (t : Fin num → ℝ)
    (δ ν : ℝ) (hδ : 0 ≤ δ) (hν : 0 ≤ ν) (reserve : spatialPrimaryLoss n δ ν ≤ 1/160)
    (tags : ℕ) (halo radius freq shape E : ℝ≥0)
    (intensity : ∀ a : Fin num, t a ≤ (radius:ℝ)^2)
    (count : ∀ b z, z ∈ site.obs b →
      ((activeIntegerPacketModes site.chart (fun a : Fin num ↦ (B a).source) (fun a ↦ (B a).body) b z).card:ℝ) ≤ (tags:ℝ)*(2*(halo:ℝ)*site.amplitude^(-(δ+ν))+5)^n)
    (raw : ∀ a : Fin num, SampledGaussianMaterial (B a).chart (B a).body
      ((B a).onManifold (B a).nativeReal) ((B a).onManifold (B a).nativeImag)
      ((B a).extension.phase ∘ ((B a).chart.symm : X → M)) (((B a).width:ℝ)^2) (quarticFeedbackOrder m d))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (small : ∀ a : Fin num, ((B a).width:ℝ) ≤ 1) (band : ∀ a, site.δ ≤ ((B a).width:ℝ)^2)
    (buffer : {v : ℝ // 0 < v}) (sourceGain : ∀ a : Fin num,
      ((B a).width:ℝ)^2*(((B a).width:ℝ)/buffer)^S ≤ site.amplitude^(2:ℝ))
    (row : Fin num → X → X → X → ℝ)
    (reconstructed : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, (B a).spatialSite.sourceProjection
      site.reference site.σ u v =ᶠ[𝓝 x] ((((B a).width:ℝ)^2)*(((B a).width:ℝ)/buffer)^S) • row a u v)
    (regular : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ u v, ContDiffAt ℝ m (row a u v) x)
    (jet : ∀ a : Fin num, ∀ x ∈ (B a).body, ∀ k ≤ m, ∀ u v,
      site.δ^k*‖iteratedFDeriv ℝ k (row a u v) x‖ ≤ (E:ℝ)*‖u‖*‖v‖)
    (hw : ∀ a, wave a = ((B a).width:ℝ)^2)
    (re : ∀ a, flat.realPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeReal))
    (im : ∀ a, flat.imagPosition a = Real.sqrt (site.amplitude^((n:ℝ)*δ)) •
      (Real.sqrt (t a) • (B a).onManifold (B a).nativeImag)),
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let g := quarticFeedbackOrder m d
    let K := A*(packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape)
    let fee := A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E)
    K*site.amplitude^(3/160:ℝ) ≤ 1 → fee*site.amplitude^(3/160:ℝ) ≤ 1 →
    ∃ P : PrimaryFeedbackComponents site m 1 1, P.selected = U := by
  intro layout num enum chosen flat wave cells law U B t δ ν hδ hν reserve tags halo radius freq shape E
    intensity count raw profile frequency small band buffer sourceGain row reconstructed regular jet hw re im A g K fee move last
  have unitMass : cells.weight law = (fun _ ↦ 1) :=
    funext fun j ↦ primaryAtomicLaw_cell_weight (fun _ : Fin num ↦ (1:ℝ)) (fun _ ↦ zero_le_one) j
  have identity (P : GlobalSamplingPrimary (Fin num) n M) : cells.positions law id P = P := by
    cases P with
    | mk r₀ i₀ sr si =>
      simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,
        GlobalSamplingPrimary.reweight,unitMass,id_eq,Real.sqrt_one,one_smul]
  let paid : SampledPrimaryCosts cells law id flat wave site m d 1 1 := by
    rw [show wave = (fun a ↦ ((B a).width:ℝ)^2) from funext hw]
    exact registeredPrimaryCosts site B t law flat m d S δ ν hδ hν reserve
      tags halo radius freq shape E intensity count raw profile frequency small band buffer sourceGain row
      reconstructed regular jet (fun a ↦ (congrArg (fun P : GlobalSamplingPrimary (Fin num) n M ↦ P.realPosition a) (identity flat)).trans (re a))
      (fun a ↦ (congrArg (fun P : GlobalSamplingPrimary (Fin num) n M ↦ P.imagPosition a) (identity flat)).trans (im a)) move last
  exact ⟨paid.components cells law id flat wave,
    (Endpoint.charged_site_primary_selected atoms prim waves site m d 1 1 paid).1.symm⟩

#print axioms CriticalEmbedding.Endpoint.registered_charged_site_primary

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

/-- The first source tariff remains in the rate book. Only the
movement allowance is replaced in the block price. -/
def registeredFirstMovement (raw : NativeGridSeedCosts) : NativeGridSeedCosts :=
  {raw with meanMovement := fun i => if i = 0 then ⟨3,by norm_num⟩ else raw.meanMovement i}

private theorem registered_fixed_movement {h δ C : ℝ} (hp : 0 < h) (dp : 0 < δ)
    (gate : C*h^(1/40:ℝ) ≤ 3) :
    (Real.sqrt h)^2 * (C*δ^(-3/2:ℝ)) ≤ 3*(h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by
  rw [Real.sq_sqrt hp.le]
  calc
    _ = C * (h^(1/40:ℝ)*h^(1-1/40:ℝ)) * δ^(-3/2:ℝ) := by
      rw [←Real.rpow_add hp,show (1:ℝ)/40+(1-1/40)=1 by norm_num,Real.rpow_one]
      ring
    _ = C*h^(1/40:ℝ) * (h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right gate
      (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg dp.le _))

private theorem registered_reprice_first_mean
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (U : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (old : MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates raw
      U U U (0:Fin 2).castSucc)
    (C : ℝ) (price : ∀ a z, old.value a z = C * site.δ^(-3/2:ℝ))
    (gate : C*site.amplitude^(1/40:ℝ) ≤ 3) :
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates
      (registeredFirstMovement raw) U U U (0:Fin 2).castSucc) := by
  let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
  let P := fun cost => pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis
    site.atlas win stage m rates cost
  have fixed : P (registeredFirstMovement raw) = P raw := by
    dsimp only [P,pricedGridParameters]
    apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) tensor dual basis stage m
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      rfl
  refine ⟨⟨old.count,old.summands,old.value,old.error,old.movement,old.remaining,?_,old.paidError,?_⟩⟩
  · intro a z hz
    rw [price a z]
    change (Real.sqrt site.amplitude)^2 * (C*site.δ^(-3/2:ℝ)) ≤
      3 * (site.amplitude^((((1:ℕ):ℝ)+1)/2-1/40) * site.δ^(-3*((1:ℕ):ℝ)/2:ℝ))
    rw [Nat.cast_one,show ((1:ℝ)+1)/2 = 1 by norm_num,mul_one]
    exact registered_fixed_movement site.positive (Real.rpow_pos_of_pos site.positive _) gate
  · intro l hl a z hz
    obtain ⟨fee,bought,regular⟩ := old.jets l hl a z hz
    refine ⟨fee,?_,regular⟩
    change (raw.mean l).Pays site.amplitude site.δ
      ((P (registeredFirstMovement raw)).β+(P (registeredFirstMovement raw)).η) (l.val+1) (∑ i,fee i)
    rw [fixed]
    exact bought

/-- At the installed amplitude this is the lower-priced form of the
same first mean. The finite summands keep their exact individual jets. -/
theorem ReachedGaussianPartition.registered_fixed_first_mean_data
    {q : ℕ} {Idx F : Type*} [DecidableEq L] [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (stage m order p J : ℕ)
    (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (scalar t : ℝ) (hw : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (count : ℕ) (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rate value mass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ mass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (coarse : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (exp : blockExponent stage ≤ site.exponent) (loss : (raw.mean 0).loss = 0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let w : {s : ℝ // 0 < s} := ⟨t/128,hw⟩
    let C := registeredFirstSourcePrice h tensor site.atlas ⟨site.window,site.closed,site.inside⟩
      p N count rate value mass joint positive B K fee
    N+p+5 ≤ J → C ≤ ((raw.mean 0).coefficient:ℝ) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ a, ((R x).packet.density a:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
      let target := E₀.sharedTargets R order scalar k
      WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • target.chartRead i z) (fee k).1 ∧
      ∀ a, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k •
        target.densityRead R E₀ order k scalar i a z) (fee k).2) →
    ∀ (chart : L → M),
    (∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i)) →
    (∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i)) →
    ∀ (par : PhysicalFeedbackParameters n stage)
      (fine : site.exponent = blockExponent stage + 2*par.β)
      (step : {s : ℝ // 0 < s})
      (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
        OriginalAngularAtoms (E₀.gaussian R order i).law₀) (eps : ℝ),
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let params := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis site.atlas win stage m rates raw
    site.exponent = blockExponent stage + 2*params.β →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    2*eps+eps ≤ (raw.meanError 0:ℝ) →
    let band : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage+2*par.β :=
      Or.inr fine
    let d := Real.sqrt site.δ
    let prim := fun i ↦ E₀.chargedGridPrimary R order p scalar par band i d step
    (∀ o : L, let ob := site.chart o
      let physical := fun z ↦ ∑ i : ↥E₀.labels,
        chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i d).val z
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference
          (E₀.triangleMean R order p scalar d).field)
      ∀ z ∈ site.obs o, ∀ k ≤ N, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y ↦ (physical y-sampled y) u v) z k site.δ
          ((2*eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y ↦ (leading y-physical y) u v) z k site.δ
          ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀ waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms j.1 j.2).count) → ℝ,
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates (registeredFirstMovement raw)
      U U U (0:Fin 2).castSucc) := by
  intro N w C enough bought rooms targets chart charted cover par fine step atoms eps win params
    width movement gate budget band d prim components waves U
  have inside (o : L) : site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
    observed_inside_physical_source site chart charted cover o
  obtain ⟨source⟩ := E₀.registered_first_mean_sources (q:=q) R dual basis phase wave
    stage m order p J rates raw scalar t hw bumps count counts rate value mass joint positive mpos
    B K fee rows coarse exp loss enough bought rooms targets
  let I₁ := Fin (p+1) × ↥E₀.labels
  let enum : Fin (Fintype.card I₁) ≃ I₁ := (Fintype.equivFin I₁).symm
  let means := fun a : Fin (Fintype.card I₁) ↦
    let P := E₀.triangleFields R order p scalar (enum a).1 (enum a).2
    let gain := d^(enum a).1.val
    (⟨gain • P.field,P.smooth.const_smul gain⟩ : QuarticMeanField n M)
  let price : ℝ≥0 := ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
  have paid : (price:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 :=
    (mul_le_mul_of_nonneg_right (show (price:ℝ) ≤ (raw.meanMovement 0:ℝ) from movement)
      (Real.rpow_nonneg site.positive.le _)).trans gate
  have assembled : (finiteNormalMean Finset.univ means).field =
      (E₀.triangleMean R order p scalar d).field := by
    funext x
    let f:=fun a:I₁=> d^a.1.val • (E₀.triangleFields R order p scalar a.1 a.2).field x
    change (∑a,f (enum a)) = _
    rw [enum.sum_comp]
    change (∑a:Fin (p+1) × ↥E₀.labels,f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f,ReachedGaussianPartition.triangleMean,finiteNormalMean,means,
      Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  let continuum:=fun o:L=>fun z:CriticalEmbedding.E n=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p scalar par band i d).val z
  refine registered_reprice_first_mean (q:=q) tensor dual basis site phase wave stage m rates raw U
    (originalSiteLatticeWeight_grid_mean (q:=q) tensor dual basis site phase wave
      stage m rates raw means source atoms prim waves continuum width loss movement ?_)
    price (fun _ _ => rfl) paid
  intro o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩ := components o z hz k hk u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨(2*eps)*hpow*size,eps*hpow*size,?_,?_,?_⟩
  · change (2*eps)*hpow*size+eps*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (inside o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p scalar d) e
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) hy.2
      have val : quarticPacketComponent e u v (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y =
        (chartTensorField e (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar d).field) y) u v := by
        rw [assembled]
        exact congrArg (fun A:ChartForm (CriticalEmbedding.E n)=>A u v) strain
      dsimp only [expected,supplied,ContinuousLinearMap.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

#print axioms ReachedGaussianPartition.registered_fixed_first_mean_data

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- Keep the exact supplied cover, including its attained loss bound. -/
theorem registered_selected_history
    {ι J S F M : Type*} {n q : ℕ} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite (ℕ ⊕ ℕ) ι n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (o : ι → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (stencil : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (zero : U.weight.mean = 0)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a) :
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let R := fun i : Fin 3 => (raw i).buffered
    let P := nativeGridFeedbackParameters (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate ι n)
    let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M)
      j dual basis m d R Q (nativeGridCountRate ι n)
    let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M)
      j dual basis r m d R Q (nativeGridCountRate ι n) P
    let order := quarticFeedbackSourceOrder m d
    let stage := fun (i : Fin 3) (V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) =>
      MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset (ι × (Fin n → ℤ)))) (q:=q)
        j dual basis L (R i) (rates i) (quarticFeedbackBase m d i) d U V U i cover
    let source := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) =>
      SelectedMaterialGridForcing (q:=q) j dual basis site phase wave r m raw cost o b box U cover V Z i
    (b:ℝ) ≤ 1 →
    (∀ y, y = blockExponent r ∨ y = blockExponent r + 2*P.β → Real.sqrt (site.amplitude^y) ≤ b) →
    site.exponent = blockExponent r + 2*P.β →
    site.amplitude ≤ prepaidGridCap (κ:=ℕ ⊕ ℕ) («ι»:=ι) (q:=q) (M:=M) j dual basis r m d R Q →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), (y = blockExponent r ∨ y = blockExponent r + 2*P.β) →
      ∀ a z, z ∈ L.obs a →
        let w : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        L.observedVelocityWindow U a (order i) w (book.2 0) (P.β+P.η) 0 z) →
    source U U 0 →
    (∀ s : stage 0 U, MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m raw cost o b box U cover
        (s.output j dual basis) U 1) →
    (∀ (s : stage 0 U) (t : stage 1 (s.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t →
      (t.output j dual basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor L U (s.output j dual basis) (t.output j dual basis)
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let w : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
        Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let rate := quarticGramSeedRate (order 2) (book.2 0) (book.2 1) (book.2 2) 2
      (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M (E n), ob ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (source (s.output j dual basis) (t.output j dual basis) 2)) →
    Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box U cover) := by
  intro L d Q raw R P book rates order stage source small fits width cap loss velocity
    firstData secondWords fourthData
  obtain ⟨s,hs,t,ht,_,v,hv⟩ := exists_selected_history_with_zero_cubic_mean (q:=q)
    j dual basis site phase wave r m raw cost o b box stencil U cover small fits width cap
    many loss carry velocity firstData zero secondWords
    (fun s t hs ht cubic => fourthData s t hs ht cubic
      (MaterialGridReturn.normalized_fourth_tensor_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2))
      (MaterialGridReturn.normalized_fourth_tensor_regular_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2)))
  exact ⟨⟨s,hs,t,ht,v,hv⟩⟩

#print axioms registered_selected_history

end CriticalEmbedding.Convergence

end


noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_mean_of_forcing {n m : ℕ} {δ D : ℝ} (hp : 0 < δ) (small : δ ≤ 1)
    {w : {t : ℝ // 0 < t}} (fits : δ ≤ w) {z : E n} {O : Set (E n)}
    {f : E n → E (criticalDim n)}
    (paid : ForcingJet (m+3) w O {z} f D) :
    meanObservationPrice f z m δ ≤ ((m+3:ℕ):ℝ)*D*δ^(-1:ℝ) := by
  have one : 1 ≤ ((m+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ m+3)
  have d : 1 ≤ δ^(-1:ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small
      (by norm_num : (-1:ℝ) ≤ 0)
  have nn := paid.budget.2.1
  apply max_le
  · have raw : ‖f z‖ ≤ D := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        paid.budget.2.2 0 (Nat.zero_le _) z (mem_singleton z)
    exact raw.trans ((le_mul_of_one_le_left nn one).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans one) nn) d))
  · have each (i : Fin (m+3)) :
        δ^i.val * ‖iteratedFDeriv ℝ i.val (fderiv ℝ f) z‖ ≤ D*δ^(-1:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,Real.rpow_neg hp.le,Real.rpow_one,← div_eq_mul_inv]
      apply (le_div_iff₀ hp).mpr
      rw [mul_right_comm,←pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le fits _) (norm_nonneg _)).trans
        (paid.budget.2.2 (i.val+1) i.isLt z (mem_singleton z))
    calc
      _ ≤ ∑ _i : Fin (m+3), D*δ^(-1:ℝ) := Finset.sum_le_sum fun i _ => each i
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_assoc]

private theorem registered_fourth_scale {h e d : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (pos : 0 ≤ e) (fine : e ≤ d) :
    ((h^e)^(-3:ℝ)*h^(-(e/32))) * (h^d)^(-1:ℝ) ≤ (h^d)^(-9/2:ℝ) := by
  rw [←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,
    ←Real.rpow_add hp,←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [pos,fine])

/-- A bound on the normalized actual field, at any width covering the
observation scale, suffices to pay the fourth movement. -/
theorem registered_fourth_movement_of_forcing {n m : ℕ} {h e d C J : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (pos : 0 ≤ e) (fine : e ≤ d)
    (gate : ((m+3:ℕ):ℝ)*C*h^(1/40:ℝ) ≤ J)
    {w : {t : ℝ // 0 < t}} (fits : h^d ≤ w)
    {z : E n} {O : Set (E n)} (op : IsOpen O) (hit : z ∈ O)
    (f : E n → E (criticalDim n)) :
    let A₀ := (h^e)^(-3:ℝ)*h^(-(e/32))
    ForcingJet (m+3) w O {z} (A₀⁻¹ • f) C →
    meanObservationPrice f z m (h^d) ≤ J*h^(-(1/40:ℝ))*(h^d)^(-9/2:ℝ) := by
  intro A₀ normalized
  have positive : 0 < A₀ := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _)
    (Real.rpow_pos_of_pos hp _)
  have original : ForcingJet (m+3) w O {z} f (A₀*C) := by
    have jet := ForcingJet.scale op (singleton_subset_iff.mpr hit) A₀ normalized
    change ForcingJet (m+3) w O {z} (A₀ • (A₀⁻¹ • f)) (|A₀| * C) at jet
    rwa [smul_smul,mul_inv_cancel₀ positive.ne',one_smul,abs_of_pos positive] at jet
  have δp := Real.rpow_pos_of_pos hp d
  have δ1 := Real.rpow_le_one hp.le small (pos.trans fine)
  have raw := registered_mean_of_forcing δp δ1 fits original
  have bill : ((m+3:ℕ):ℝ)*C ≤ J*h^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg hp.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr gate
  refine raw.trans ?_
  calc
    _ = ((m+3:ℕ):ℝ)*C*(A₀*(h^d)^(-1:ℝ)) := by ring
    _ ≤ ((m+3:ℕ):ℝ)*C*(h^d)^(-9/2:ℝ) :=
      mul_le_mul_of_nonneg_left (registered_fourth_scale hp small pos fine)
        (mul_nonneg (Nat.cast_nonneg _) normalized.budget.2.1)
    _ ≤ _ := mul_le_mul_of_nonneg_right bill (Real.rpow_nonneg δp.le _)

#print axioms registered_fourth_movement_of_forcing

end CriticalEmbedding.Convergence

end

