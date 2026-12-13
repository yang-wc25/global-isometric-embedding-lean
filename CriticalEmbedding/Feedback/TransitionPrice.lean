import CriticalEmbedding.Feedback.FailedRadialRoom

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
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀

section TransitionPrice

def registeredTransitionShape {site : Site} (T : FixedGaussianMaterial site) (N : ℕ) : ℝ :=
  let Z := GaussianPrimary.offset T.center T.width '' T.body
  max (registeredWindowCost (N+1) ⟨1,one_pos⟩ Z (fun y => GaussianPrimary.envelope y • T.realShape y))
    (registeredWindowCost (N+1) ⟨1,one_pos⟩ Z (fun y => GaussianPrimary.envelope y • T.imagShape y))

/-- Both normalized profiles, including the actual demodulation at the
old positive frequency, are measured on the original normalized body. -/
theorem registered_transition_material {site : Site} (T : FixedGaussianMaterial site) (N : ℕ) :
    ∃ data : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal)
        (T.onManifold T.nativeImag) (T.extension.phase ∘ (T.chart.symm : X → M)) ((T.width:ℝ)^2) N,
      data.frequency = T.frequency ∧ (data.profile:ℝ) = registeredTransitionShape T N := by
  let Z := GaussianPrimary.offset T.center T.width '' T.body
  have offset : ContDiff ℝ ∞ (GaussianPrimary.offset T.center T.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact T.cutoff T.compact T.center T.width).image offset.continuous
  let p := fun y => GaussianPrimary.envelope y • T.realShape y
  let q := fun y => GaussianPrimary.envelope y • T.imagShape y
  have sp : ContDiff ℝ ∞ p :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.cosine_regular)
  have sq : ContDiff ℝ ∞ q :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.sine_regular)
  have left := (registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ p compact isOpen_univ
    (subset_univ _) sp.contDiffOn).1
  have right := (registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ q compact isOpen_univ
    (subset_univ _) sq.contDiffOn).1
  have nn : 0 ≤ registeredTransitionShape T N := left.budget.2.1.trans (le_max_left _ _)
  let data : SampledGaussianMaterial T.chart T.body (T.onManifold T.nativeReal) (T.onManifold T.nativeImag)
      (T.extension.phase ∘ (T.chart.symm : X → M)) ((T.width:ℝ)^2) N :=
    ⟨T.center,T.frequency,T.width,rfl,T.realShape,T.imagShape,T.extension.buffer,univ,
      T.extension.openBuffer,isOpen_univ,T.extension.bodyIn,T.extension.domainIn,
      (fun _ _ => mem_univ _),T.extension.agrees,
      (fun y hy => (T.real_spec.2.2 y (T.extension.domainIn hy)).eq_of_nhds),
      (fun y hy => (T.imag_spec.2.2 y (T.extension.domainIn hy)).eq_of_nhds),
      ⟨registeredTransitionShape T N,nn⟩,
      left.increase (le_max_left _ _),right.increase (le_max_right _ _)⟩
  exact ⟨data,rfl,rfl⟩

#print axioms registered_transition_material

/-- Form the joint tensor before taking any norm. This retains every
cancellation between the two derivatives of the cutoff. -/
def registeredTransitionForm (F U : X → Y) (χ : X → ℝ) (σ : ℝ) (y : X) : ChartForm X :=
  let a := fderiv ℝ χ y
  let b := innerSL ℝ (primaryLowered F U y)
  σ⁻¹ • (a.smulRight b + (a.smulRight b).flip)

theorem registered_transition_form (F U : X → Y) (χ : X → ℝ) (σ : ℝ) (O : Set X)
    (op : IsOpen O) (sf : ContDiffOn ℝ ∞ F O) (su : ContDiffOn ℝ ∞ U O)
    (sc : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (registeredTransitionForm F U χ σ) O := by
  have df := sf.fderiv_of_isOpen op (m:=∞) (by simp)
  have dc : ContDiffOn ℝ ∞ (fderiv ℝ χ) O := (sc.fderiv_right (m:=∞) (by simp)).contDiffOn
  have along (u : X) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ χ y u) O :=
    dc.clm_apply contDiffOn_const
  have pair (v : X) : ContDiffOn ℝ ∞ (fun y => inner ℝ (primaryLowered F U y) v) O := by
    have read : (fun y => inner ℝ (primaryLowered F U y) v) =
        (fun y => inner ℝ (U y) (fderiv ℝ F y v)) :=
      funext fun y => (fderiv ℝ F y).adjoint_inner_left v (U y)
    rw [read]
    exact su.inner ℝ (df.clm_apply contDiffOn_const)
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact (((along u).mul (pair v)).add ((along v).mul (pair u))).const_smul σ⁻¹

/-- One estimate for the full symmetric form on the observation set. -/
theorem registered_transition_form_jet {F U : X → Y} {χ : X → ℝ} {σ : ℝ}
    {m : ℕ} {δ : Pos} {O Z : Set X} {A B : ℝ} (op : IsOpen O) (sub : Z ⊆ O)
    (cut : ForcingJet m δ O Z (fderiv ℝ χ) A)
    (lower : ForcingJet m δ O Z (σ⁻¹ • primaryLowered F U) B) :
    ForcingJet m δ O Z (registeredTransitionForm F U χ σ) (2*((2:ℝ)^m*A*B)) := by
  have pair := ForcingJet.bilinear op sub cutoffSymmetricProduct cutoffSymmetricProduct_norm cut lower
  have both := ForcingJet.scale op sub (2:ℝ) pair
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at both
  refine ForcingJet.congr op sub both ?_
  intro z _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change σ⁻¹ * (fderiv ℝ χ z u * inner ℝ (primaryLowered F U z) v +
      fderiv ℝ χ z v * inner ℝ (primaryLowered F U z) u) =
    2 * ((1/2:ℝ) * (fderiv ℝ χ z u * inner ℝ (σ⁻¹ • primaryLowered F U z) v +
      inner ℝ (σ⁻¹ • primaryLowered F U z) u * fderiv ℝ χ z v))
  rw [real_inner_smul_left,real_inner_smul_left]
  ring

/-- Only one derivative is charged at the cutoff width. All other
derivatives of the product are observed at the requested width. -/
theorem registered_transition_window_cost {F U : X → Y} {χ : X → ℝ} {σ : ℝ}
    {m : ℕ} {δ b : Pos} {O Z : Set X} {A B : ℝ}
    (compact : IsCompact Z) (op : IsOpen O) (sub : Z ⊆ O) (fine : (δ:ℝ) ≤ (b:ℝ))
    (mask : ForcingJet (m+1) b O Z χ A)
    (lower : ForcingJet m δ O Z (σ⁻¹ • primaryLowered F U) B) :
    registeredWindowCost m δ Z (registeredTransitionForm F U χ σ) ≤
      2*((2:ℝ)^m*(A/(b:ℝ))*B) := by
  have cut : ForcingJet m δ O Z (fderiv ℝ χ) (A/(b:ℝ)) := by
    apply ForcingJet.derivative op mask.smooth (div_nonneg mask.budget.2.1 b.property.le)
    intro k hk z hz
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le fine k)
      (norm_nonneg _)).trans ?_
    rw [le_div_iff₀ b.property]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      mask.budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  have paid := registered_transition_form_jet (F := F) (U := U) (χ := χ) (σ := σ) op sub cut lower
  exact (registered_window_jet m δ Z O _ compact op sub paid.smooth).2 _ paid

/-- The central rotation has normal velocity. Charge the variation of
the tangent map and the Taylor remainder separately, keeping the exact
central tangential value. -/
theorem registered_transition_lowered {F : X → Y} {z : X} {b : Y}
    {K : Y →L[ℝ] Y} {O Z : Set X} (op : IsOpen O) (sub : Z ⊆ O)
    {m : ℕ} {δ : Pos} {osc size rem : ℝ} :
    let J := fderiv ℝ F z
    let U := fun y => b + K (F y - F z)
    (∀ u v, inner ℝ (J u) (K (J v)) = 0) →
    ForcingJet m δ O Z (fun y => fderiv ℝ F y - J) osc →
    ForcingJet m δ O Z U size →
    ForcingJet m δ O Z (fun y => F y - F z - J (y-z)) rem →
    ForcingJet m δ O Z (primaryLowered F U)
      (‖J.adjoint b‖ + (2:ℝ)^m*osc*size + ‖J.adjoint.comp K‖*rem) := by
  intro J U normal tangent motion remainder
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  let read := adj.toContinuousLinearEquiv.toContinuousLinearMap
  have short : ‖read‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖adj T‖ ≤ 1*‖T‖
    rw [adj.norm_map,one_mul]
  have varying := ForcingJet.bilinear op sub read short tangent motion
  have residual := ForcingJet.linear op sub (J.adjoint.comp K) remainder
  apply ForcingJet.congr op sub (ForcingJet.add op sub
    (ForcingJet.add op sub (ForcingJet.const (J.adjoint b)) varying) residual)
  intro y _
  have vanish (v : X) : J.adjoint (K (J v)) = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [J.adjoint_inner_left,real_inner_comm]
    exact normal _ _
  have cut : (fderiv ℝ F y - J).adjoint (U y) =
      (fderiv ℝ F y).adjoint (U y) - J.adjoint (U y) := by
    rw [map_sub,ContinuousLinearMap.sub_apply]
  have tail : J.adjoint (K (F y - F z - J (y-z))) = J.adjoint (U y) - J.adjoint b := by
    rw [map_sub K,map_sub J.adjoint,vanish,sub_zero]
    dsimp only [U]
    rw [map_add J.adjoint]
    abel
  change (fderiv ℝ F y).adjoint (U y) =
    J.adjoint b + (fderiv ℝ F y - J).adjoint (U y) +
      J.adjoint (K (F y - F z - J (y-z)))
  rw [cut,tail]
  abel

#print axioms registered_transition_lowered

/-- Keep the projected rigid displacement in the first bound. The second
bound computes its price using the derivative of the chart reference,
the central value and the displacement from that same center. -/
theorem registered_rigid_transition_cost (F : X → Y) (v : Y) (K : Y →L[ℝ] Y)
    (z : X) (χ : X → ℝ) (σ : ℝ) (m : ℕ) (δ : Pos) {O Z : Set X}
    (compact : IsCompact Z) (op : IsOpen O) (sub : Z ⊆ O)
    (sf : ContDiffOn ℝ ∞ F O) (sc : ContDiff ℝ ∞ χ)
    (normal : ∀ u w, inner ℝ (fderiv ℝ F z u) (K (fderiv ℝ F z w)) = 0) :
    let U := fun x => v + K (F x - F z)
    let low := registeredWindowCost m δ Z (σ⁻¹ • primaryLowered F U)
    let slope := registeredWindowCost m δ Z (fderiv ℝ F)
    let travel := registeredWindowCost m δ Z (fun x => F x - F z)
    let J := fderiv ℝ F z
    let osc := registeredWindowCost m δ Z (fun y => fderiv ℝ F y - J)
    let rem := registeredWindowCost m δ Z (fun y => F y - F z - J (y-z))
    low ≤ |σ⁻¹|*((2:ℝ)^m*slope*(‖v‖ + ‖K‖*travel)) ∧
    low ≤ |σ⁻¹|*(‖J.adjoint v‖ + (2:ℝ)^m*osc*(‖v‖ + ‖K‖*travel) + ‖J.adjoint.comp K‖*rem) ∧
    ∀ b : Pos, (δ:ℝ) ≤ (b:ℝ) →
      registeredWindowCost m δ Z (registeredTransitionForm F U χ σ) ≤
        2*((2:ℝ)^m*(registeredWindowCost (m+1) b Z χ/(b:ℝ))*low) := by
  intro U low slope travel J osc rem
  have df : ForcingJet m δ O Z (fderiv ℝ F) slope :=
    (registered_window_jet m δ Z O _ compact op sub
      (sf.fderiv_of_isOpen op (m := ∞) (by simp))).1
  have shift : ForcingJet m δ O Z (fun x => F x - F z) travel :=
    (registered_window_jet m δ Z O _ compact op sub (sf.sub contDiffOn_const)).1
  have vel : ForcingJet m δ O Z U (‖v‖ + ‖K‖*travel) :=
    ForcingJet.add op sub (ForcingJet.const v) (ForcingJet.linear op sub K shift)
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  let read := adj.toContinuousLinearEquiv.toContinuousLinearMap
  have short : ‖read‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    change ‖adj T‖ ≤ 1*‖T‖
    rw [adj.norm_map,one_mul]
  have cov : ForcingJet m δ O Z (primaryLowered F U) ((2:ℝ)^m*slope*(‖v‖ + ‖K‖*travel)) :=
    ForcingJet.bilinear op sub read short df vel
  have paid := ForcingJet.scale op sub σ⁻¹ cov
  have actual := registered_window_jet m δ Z O (σ⁻¹ • primaryLowered F U) compact op sub paid.smooth
  have variation : ForcingJet m δ O Z (fun y => fderiv ℝ F y - J) osc :=
    (registered_window_jet m δ Z O _ compact op sub (df.smooth.sub contDiffOn_const)).1
  have affine : ContDiffOn ℝ ∞ (fun y => J (y-z)) O :=
    J.contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const)
  have tail : ForcingJet m δ O Z (fun y => F y - F z - J (y-z)) rem :=
    (registered_window_jet m δ Z O _ compact op sub (shift.smooth.sub affine)).1
  have centered := registered_transition_lowered (F := F) (z := z) (b := v) (K := K)
    op sub normal variation vel tail
  refine ⟨actual.2 _ paid,actual.2 _ (ForcingJet.scale op sub σ⁻¹ centered),?_⟩
  intro b fine
  exact registered_transition_window_cost (F := F) (U := U) (χ := χ) (σ := σ)
    compact op sub fine (registered_window_jet (m+1) b Z O χ compact op sub sc.contDiffOn).1 actual.1

#print axioms registered_transition_form_jet
#print axioms registered_transition_window_cost
#print axioms registered_rigid_transition_cost

/-- The old projection receipt is free outside the derivative support.
The norm in the price only ranges over the actual collar. -/
theorem registered_transition_projection {site : Site} (T : FixedGaussianMaterial site)
    (U : X → Y) (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (su : ContDiffOn ℝ ∞ U T.chart.target)
    (m : ℕ) (δ : Pos) :
    let F := site.reference ∘ (T.chart.symm : X → M)
    let Z := T.body ∩ tsupport (fderiv ℝ χ)
    let cost := registeredWindowCost m δ Z (registeredTransitionForm F U χ site.σ)
    (∀ (u v : X) (O : Set X) (x : X), IsOpen O → x ∈ O → O ⊆ T.chart.target → ∀ price : ℝ,
      ForcingJet m δ O {x} (fun y => site.σ⁻¹ * (
        fderiv ℝ χ y u * inner ℝ (primaryLowered F U y) v +
        fderiv ℝ χ y v * inner ℝ (primaryLowered F U y) u)) price →
      ForcingJet m δ O {x} (T.spatialSite.sourceProjection site.reference site.σ u v) price) →
    0 ≤ cost ∧ ∀ x ∈ T.body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ForcingJet m δ O {x} (T.spatialSite.sourceProjection site.reference site.σ u v)
        (cost*(‖u‖*‖v‖)) := by
  intro F Z cost read
  let A := registeredTransitionForm F U χ site.σ
  have sf : ContDiffOn ℝ ∞ F T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  have sa := registered_transition_form F U χ site.σ _ T.chart.open_target sf su sc
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact T.cutoff T.compact T.center T.width).inter_right (isClosed_tsupport _)
  have jet : ForcingJet m δ T.chart.target Z A cost :=
    (registered_window_jet m δ Z _ A compact T.chart.open_target
      (inter_subset_left.trans T.target) sa).1
  refine ⟨jet.budget.2.1,?_⟩
  intro x hx u v
  have mem := T.target hx
  have sub := singleton_subset_iff.mpr mem
  refine ⟨T.chart.target,T.chart.open_target,mem,read u v _ x T.chart.open_target mem Subset.rfl _ ?_⟩
  have atX : ForcingJet m δ T.chart.target {x} A cost := by
    refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    by_cases h : x ∈ tsupport (fderiv ℝ χ)
    · exact jet.budget.2.2 k hk x ⟨hx,h⟩
    have off : A =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      simp [A,registeredTransitionForm,hz,ContinuousLinearMap.zero_smulRight]
    rw [(off.iteratedFDeriv ℝ k).eq_of_nhds]
    have zero : ForcingJet m δ T.chart.target {x} (0 : X → ChartForm X) 0 := ForcingJet.zero
    exact (zero.budget.2.2 k hk x (mem_singleton _)).trans jet.budget.2.1
  exact ForcingJet.bilinear_component T.chart.open_target sub atX u v

#print axioms registered_transition_projection
set_option maxHeartbeats 9000000 in
/-- Repeated angles have the same rigid map and cutoff. Choose the whole
placement before specifying the observation orders and widths. Keep both
the projected cost and its estimate in the original chart. -/
theorem registered_transition_atoms_with_receipts {site : Site} {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} (Q : OriginalAngularAtoms ν) (jac strength : ℝ)
    (jp : 0 ≤ jac) (sp : 0 ≤ strength) (B : Θ → FixedGaussianMaterial site)
    (ready : ∀ θ ∈ range Q.point,
      let A := B θ
      let J := fderiv ℝ (site.reference ∘ (A.chart.symm : X → M)) A.center
      A.cutoff 0 ≠ 0 ∧ Function.Injective J ∧
      ∀ u v, inner ℝ (J u) (fderiv ℝ A.nativeReal A.center v) = 0) :
    ∃ (T : Fin Q.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary Θ n M)
      (rots : ↥(range Q.point) → Y →L[ℝ] Y) (masks : ↥(range Q.point) → X → ℝ)
      (radii : ↥(range Q.point) → ℝ),
      (∀ j k, Q.point j = Q.point k → T j = T k) ∧
      ∀ (m N : ℕ) (δ : Pos) (j : Fin Q.count), let A := B (Q.point j)
        let amp := Real.sqrt jac * Real.sqrt (Q.weight j * strength)
        (Q.positions P).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
        (Q.positions P).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
        (∀ y ∈ (T j).chart.target, ∀ u v : X, (Q.positions P).chartMean (T j).chart j y u v =
          (Q.weight j*(jac*strength))*chargedMaskedGram (T j) (fun _ => 1)
            (primaryOffset (T j).center (T j).width y) u v) ∧
        (T j).source = A.source ∧ (T j).center = A.center ∧
        (T j).width = A.width ∧ (T j).frequency = A.frequency ∧ (T j).body = A.body ∧
        (T j).nativeReal A.center = A.nativeReal A.center ∧
        fderiv ℝ (T j).nativeReal A.center = fderiv ℝ A.nativeReal A.center ∧
        (T j).nativeImag =ᶠ[𝓝 A.center] A.nativeImag ∧
        let K := rots ⟨Q.point j,mem_range_self j⟩
        let χ := masks ⟨Q.point j,mem_range_self j⟩
        let r := radii ⟨Q.point j,mem_range_self j⟩
        let F := site.reference ∘ (A.chart.symm : X → M)
        let U := fun x => A.nativeReal A.center + K (F x - F A.center)
        let Z := A.body ∩ tsupport (fderiv ℝ χ)
        let cost := registeredWindowCost m δ Z (registeredTransitionForm F U χ site.σ)
        let low := registeredWindowCost m δ Z (site.σ⁻¹ • primaryLowered F U)
        let slope := registeredWindowCost m δ Z (fderiv ℝ F)
        let travel := registeredWindowCost m δ Z (fun x => F x - F A.center)
        let J := fderiv ℝ F A.center
        let osc := registeredWindowCost m δ Z (fun x => fderiv ℝ F x - J)
        let rem := registeredWindowCost m δ Z (fun x => F x - F A.center - J (x-A.center))
        (T j).nativeReal = (fun x => χ x • U x) ∧
        (T j).nativeImag = (fun x => χ x • A.nativeImag x) ∧
        ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ A.body ∧
        0 < r ∧ (∀ y ∈ Metric.closedBall A.center r, χ =ᶠ[𝓝 y] fun _ => 1) ∧
        ‖K‖ ≤ 2*‖fderiv ℝ A.nativeReal A.center‖*‖freeGramRightInverse J‖ ∧
        ‖J.adjoint.comp K‖ = ‖fderiv ℝ A.nativeReal A.center‖ ∧
        low ≤ |site.σ⁻¹|*((2:ℝ)^m*slope*(‖A.nativeReal A.center‖ + ‖K‖*travel)) ∧
        low ≤ |site.σ⁻¹|*(‖J.adjoint (A.nativeReal A.center)‖ +
          (2:ℝ)^m*osc*(‖A.nativeReal A.center‖ + ‖K‖*travel) + ‖J.adjoint.comp K‖*rem) ∧
        (∀ b : Pos, (δ:ℝ) ≤ (b:ℝ) →
          cost ≤ 2*((2:ℝ)^m*(registeredWindowCost (m+1) b Z χ/(b:ℝ))*low)) ∧
        (∀ x ∈ (T j).body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m δ O {x} ((T j).spatialSite.sourceProjection site.reference site.σ u v)
            (cost*(‖u‖*‖v‖))) ∧
        ∀ (shape freq err : ℝ≥0), registeredTransitionShape (T j) N ≤ (shape:ℝ) →
        ‖A.frequency‖ ≤ (freq:ℝ) → cost ≤ site.amplitude^(2:ℝ)*(err:ℝ) →
        (∃ data : SampledGaussianMaterial (T j).chart (T j).body
          ((T j).onManifold (T j).nativeReal) ((T j).onManifold (T j).nativeImag)
          ((T j).extension.phase ∘ ((T j).chart.symm : X → M)) (((T j).width:ℝ)^2) N,
          data.profile ≤ shape ∧ ‖data.frequency‖ ≤ (freq:ℝ)) ∧
        ∀ x ∈ (T j).body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m δ O {x} ((T j).spatialSite.sourceProjection site.reference site.σ u v)
            (site.amplitude^(2:ℝ)*((err:ℝ)*‖u‖*‖v‖)) := by
  classical
  choose pick rots masks radii spec using fun θ : ↥(range Q.point) =>
    registered_joint_rigid_cell_priced (B θ.val) (ready _ θ.property).1
      (ready _ θ.property).2.1 (ready _ θ.property).2.2
  let one : X → ℝ := fun _ => 1
  have sm : ContDiff ℝ ∞ one := contDiff_const
  have id (A : FixedGaussianMaterial site) : A.masked one sm = A := by
    have unit : (fun y : X => one (A.center + (A.width:ℝ) • y)) * A.cutoff = A.cutoff := by
      funext y
      exact one_mul _
    cases A
    unfold FixedGaussianMaterial.masked
    congr 1
    exact unit
  let relation := fun θ (A : FixedGaussianMaterial site) =>
    ∃ h : θ ∈ range Q.point, A = pick ⟨θ,h⟩
  obtain ⟨T,P,used,same,read⟩ := registered_primary_marked_cell Q one sm jac strength jp sp
    relation (fun θ h => ⟨_,h,rfl⟩)
  refine ⟨T,P,rots,masks,radii,same,?_⟩
  intro m N δ j A amp
  have place := read j
  try dsimp only at place
  rw [id] at place
  obtain ⟨h,eq⟩ := used j
  have selected := spec ⟨Q.point j,h⟩
  rw [←eq] at selected
  let K := rots ⟨Q.point j,h⟩
  let χ := masks ⟨Q.point j,h⟩
  obtain ⟨cap,bill,home,center,width,frequency,_,body,sc,supp,rp,flat,re,im,valR,velocity,germ,buy⟩ := selected
  let F := site.reference ∘ (A.chart.symm : X → M)
  let U := fun x => A.nativeReal A.center + K (F x - F A.center)
  let Z := A.body ∩ tsupport (fderiv ℝ χ)
  have sf : ContDiffOn ℝ ∞ F A.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas A.spatialSite.maximal)).contDiffOn
  have cp : IsCompact Z :=
    (primaryCutoffBody_compact A.cutoff A.compact A.center A.width).inter_right (isClosed_tsupport _)
  have sub : Z ⊆ A.chart.target := inter_subset_left.trans A.target
  have hit : A.center ∈ A.chart.target := by
    apply A.target
    refine ⟨0,subset_tsupport _ (ready _ h).1,?_⟩
    change A.center + (A.width:ℝ) • (0 : X) = A.center
    rw [smul_zero,add_zero]
  have sameU : (T j).nativeReal =ᶠ[𝓝 A.center] U := by
    rw [re]
    filter_upwards [flat A.center (Metric.mem_closedBall_self rp.le)] with y hy
    exact (congrArg (fun t : ℝ => t • U y) hy).trans (one_smul _ _)
  have du : fderiv ℝ U A.center = K.comp (fderiv ℝ F A.center) := by
    have df := (sf.contDiffAt (A.chart.open_target.mem_nhds hit)).differentiableAt (by simp)
    exact ((K.hasFDerivAt.comp A.center (df.hasFDerivAt.sub_const (F A.center))).const_add _).fderiv
  have recover : K.comp (fderiv ℝ F A.center) = fderiv ℝ A.nativeReal A.center :=
    du.symm.trans (sameU.fderiv_eq.symm.trans velocity)
  have normal (u w : X) : inner ℝ (fderiv ℝ F A.center u) (K (fderiv ℝ F A.center w)) = 0 := by
    rw [show K (fderiv ℝ F A.center w) = fderiv ℝ A.nativeReal A.center w from
      DFunLike.congr_fun recover w]
    exact (ready _ h).2.2 u w
  have bounds := registered_rigid_transition_cost F (A.nativeReal A.center) K A.center χ site.σ
    m δ cp A.chart.open_target sub sf sc normal
  try dsimp only at bounds
  have chart : (T j).chart = A.chart := by rw [FixedGaussianMaterial.chart,home]; rfl
  have su : ContDiffOn ℝ ∞ U (T j).chart.target := by
    rw [chart]
    exact contDiffOn_const.add (K.contDiff.comp_contDiffOn (sf.sub contDiffOn_const))
  have price := registered_transition_projection (T j) U χ sc su m δ
  dsimp only at price
  rw [chart,body] at price
  have all := (price (fun u v => (buy u v m δ).2)).2
  refine ⟨place.1,place.2.1,place.2.2,home,center,width,frequency,body,valR,velocity,germ,
    re,im,sc,supp,rp,flat,cap,bill,bounds.1,bounds.2.1,bounds.2.2,?_,?_⟩
  · intro x hx u v
    exact all x (body ▸ hx) u v
  intro shape freq err tariff fast budget
  obtain ⟨raw,label,paid⟩ := registered_transition_material (T j) N
  refine ⟨⟨raw,?_,by rw [label,frequency]; exact fast⟩,?_⟩
  · change (raw.profile:ℝ) ≤ (shape:ℝ)
    exact paid.le.trans tariff
  intro x hx u v
  obtain ⟨O,op,mem,jet⟩ := all x (body ▸ hx) u v
  refine ⟨O,op,mem,jet.increase ?_⟩
  exact (mul_le_mul_of_nonneg_right budget (mul_nonneg (norm_nonneg u) (norm_nonneg v))).trans_eq
    (by ring)

#print axioms registered_transition_atoms_with_receipts

set_option maxHeartbeats 9000000 in
/-- Repeated angles have the same rigid map and cutoff. Choose the whole
placement before specifying the observation orders and widths. Keep both
the projected cost and its estimate in the original chart. -/
theorem registered_transition_atoms_with_prices {site : Site} {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} (Q : OriginalAngularAtoms ν) (jac strength : ℝ)
    (jp : 0 ≤ jac) (sp : 0 ≤ strength) (B : Θ → FixedGaussianMaterial site)
    (ready : ∀ θ ∈ range Q.point,
      let A := B θ
      let J := fderiv ℝ (site.reference ∘ (A.chart.symm : X → M)) A.center
      A.cutoff 0 ≠ 0 ∧ Function.Injective J ∧
      ∀ u v, inner ℝ (J u) (fderiv ℝ A.nativeReal A.center v) = 0) :
    ∃ (T : Fin Q.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary Θ n M)
      (rots : ↥(range Q.point) → Y →L[ℝ] Y) (masks : ↥(range Q.point) → X → ℝ)
      (radii : ↥(range Q.point) → ℝ),
      (∀ j k, Q.point j = Q.point k → T j = T k) ∧
      ∀ (m N : ℕ) (δ : Pos) (j : Fin Q.count), let A := B (Q.point j)
        let amp := Real.sqrt jac * Real.sqrt (Q.weight j * strength)
        (Q.positions P).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
        (Q.positions P).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
        (∀ y ∈ (T j).chart.target, ∀ u v : X, (Q.positions P).chartMean (T j).chart j y u v =
          (Q.weight j*(jac*strength))*chargedMaskedGram (T j) (fun _ => 1)
            (primaryOffset (T j).center (T j).width y) u v) ∧
        (T j).source = A.source ∧ (T j).center = A.center ∧
        (T j).width = A.width ∧ (T j).frequency = A.frequency ∧ (T j).body = A.body ∧
        (T j).nativeReal A.center = A.nativeReal A.center ∧
        fderiv ℝ (T j).nativeReal A.center = fderiv ℝ A.nativeReal A.center ∧
        (T j).nativeImag =ᶠ[𝓝 A.center] A.nativeImag ∧
        let K := rots ⟨Q.point j,mem_range_self j⟩
        let χ := masks ⟨Q.point j,mem_range_self j⟩
        let r := radii ⟨Q.point j,mem_range_self j⟩
        let F := site.reference ∘ (A.chart.symm : X → M)
        let U := fun x => A.nativeReal A.center + K (F x - F A.center)
        let Z := A.body ∩ tsupport (fderiv ℝ χ)
        let cost := registeredWindowCost m δ Z (registeredTransitionForm F U χ site.σ)
        let low := registeredWindowCost m δ Z (site.σ⁻¹ • primaryLowered F U)
        let slope := registeredWindowCost m δ Z (fderiv ℝ F)
        let travel := registeredWindowCost m δ Z (fun x => F x - F A.center)
        let J := fderiv ℝ F A.center
        let osc := registeredWindowCost m δ Z (fun x => fderiv ℝ F x - J)
        let rem := registeredWindowCost m δ Z (fun x => F x - F A.center - J (x-A.center))
        (T j).nativeReal = (fun x => χ x • U x) ∧
        (T j).nativeImag = (fun x => χ x • A.nativeImag x) ∧
        ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ A.body ∧
        0 < r ∧ (∀ y ∈ Metric.closedBall A.center r, χ =ᶠ[𝓝 y] fun _ => 1) ∧
        low ≤ |site.σ⁻¹|*((2:ℝ)^m*slope*(‖A.nativeReal A.center‖ + ‖K‖*travel)) ∧
        low ≤ |site.σ⁻¹|*(‖J.adjoint (A.nativeReal A.center)‖ +
          (2:ℝ)^m*osc*(‖A.nativeReal A.center‖ + ‖K‖*travel) + ‖J.adjoint.comp K‖*rem) ∧
        (∀ b : Pos, (δ:ℝ) ≤ (b:ℝ) →
          cost ≤ 2*((2:ℝ)^m*(registeredWindowCost (m+1) b Z χ/(b:ℝ))*low)) ∧
        ∀ (shape freq err : ℝ≥0), registeredTransitionShape (T j) N ≤ (shape:ℝ) →
        ‖A.frequency‖ ≤ (freq:ℝ) → cost ≤ site.amplitude^(2:ℝ)*(err:ℝ) →
        (∃ data : SampledGaussianMaterial (T j).chart (T j).body
          ((T j).onManifold (T j).nativeReal) ((T j).onManifold (T j).nativeImag)
          ((T j).extension.phase ∘ ((T j).chart.symm : X → M)) (((T j).width:ℝ)^2) N,
          data.profile ≤ shape ∧ ‖data.frequency‖ ≤ (freq:ℝ)) ∧
        ∀ x ∈ (T j).body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet m δ O {x} ((T j).spatialSite.sourceProjection site.reference site.σ u v)
            (site.amplitude^(2:ℝ)*((err:ℝ)*‖u‖*‖v‖)) := by
  obtain ⟨T,P,rots,masks,radii,same,read⟩ :=
    registered_transition_atoms_with_receipts Q jac strength jp sp B ready
  refine ⟨T,P,rots,masks,radii,same,?_⟩
  intro m N δ j
  obtain ⟨pr,pi₀,mean,home,center,width,frequency,body,valR,velocity,germ,re,im,sc,supp,rp,flat,
    _,_,slope,centered,outer,_,buy⟩ := read m N δ j
  exact ⟨pr,pi₀,mean,home,center,width,frequency,body,valR,velocity,germ,
    re,im,sc,supp,rp,flat,slope,centered,outer,buy⟩

#print axioms registered_transition_atoms_with_prices

set_option maxHeartbeats 9000000 in
/-- One placement per angle, shared by repeated atoms with the original
weights. The two numerical comparisons are made after the placement has
been chosen. There is no selection depending on an observer or a jet. -/
theorem registered_transition_atoms {site : Site} {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} (Q : OriginalAngularAtoms ν) (jac strength : ℝ)
    (jp : 0 ≤ jac) (sp : 0 ≤ strength) (B : Θ → FixedGaussianMaterial site)
    (m N : ℕ) (δ : Pos)
    (ready : ∀ θ ∈ range Q.point,
      let A := B θ
      let J := fderiv ℝ (site.reference ∘ (A.chart.symm : X → M)) A.center
      A.cutoff 0 ≠ 0 ∧ Function.Injective J ∧
      ∀ u v, inner ℝ (J u) (fderiv ℝ A.nativeReal A.center v) = 0) :
    ∃ (T : Fin Q.count → FixedGaussianMaterial site) (P : GlobalSamplingPrimary Θ n M),
      (∀ j k, Q.point j = Q.point k → T j = T k) ∧
      ∀ j, let A := B (Q.point j)
        let amp := Real.sqrt jac * Real.sqrt (Q.weight j * strength)
        (Q.positions P).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
        (Q.positions P).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
        (∀ y ∈ (T j).chart.target, ∀ u v : X, (Q.positions P).chartMean (T j).chart j y u v =
          (Q.weight j*(jac*strength))*chargedMaskedGram (T j) (fun _ => 1)
            (primaryOffset (T j).center (T j).width y) u v) ∧
        (T j).source = A.source ∧ (T j).center = A.center ∧
        (T j).width = A.width ∧ (T j).frequency = A.frequency ∧ (T j).body = A.body ∧
        (T j).nativeReal A.center = A.nativeReal A.center ∧
        fderiv ℝ (T j).nativeReal A.center = fderiv ℝ A.nativeReal A.center ∧
        (T j).nativeImag =ᶠ[𝓝 A.center] A.nativeImag ∧
        ∃ (K : Y →L[ℝ] Y) (χ : X → ℝ),
          let F := site.reference ∘ (A.chart.symm : X → M)
          let U := fun x => A.nativeReal A.center + K (F x - F A.center)
          let cost := registeredWindowCost m δ (A.body ∩ tsupport (fderiv ℝ χ))
            (registeredTransitionForm F U χ site.σ)
          (T j).nativeReal = (fun x => χ x • U x) ∧
          (T j).nativeImag = (fun x => χ x • A.nativeImag x) ∧
          ∀ (shape freq err : ℝ≥0), registeredTransitionShape (T j) N ≤ (shape:ℝ) →
          ‖A.frequency‖ ≤ (freq:ℝ) → cost ≤ site.amplitude^(2:ℝ)*(err:ℝ) →
          (∃ data : SampledGaussianMaterial (T j).chart (T j).body
            ((T j).onManifold (T j).nativeReal) ((T j).onManifold (T j).nativeImag)
            ((T j).extension.phase ∘ ((T j).chart.symm : X → M)) (((T j).width:ℝ)^2) N,
            data.profile ≤ shape ∧ ‖data.frequency‖ ≤ (freq:ℝ)) ∧
          ∀ x ∈ (T j).body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
            ForcingJet m δ O {x} ((T j).spatialSite.sourceProjection site.reference site.σ u v)
              (site.amplitude^(2:ℝ)*((err:ℝ)*‖u‖*‖v‖)) := by
  obtain ⟨T,P,rots,masks,radii,same,read⟩ :=
    registered_transition_atoms_with_prices Q jac strength jp sp B ready
  refine ⟨T,P,same,?_⟩
  intro j A amp
  obtain ⟨pr,pi₀,mean,home,center,width,freq,body,valR,velocity,germ,re,im,_,_,_,_,_,_,_,buy⟩ :=
    read m N δ j
  exact ⟨pr,pi₀,mean,home,center,width,freq,body,valR,velocity,germ,
    rots ⟨Q.point j,mem_range_self j⟩,masks ⟨Q.point j,mem_range_self j⟩,re,im,buy⟩

#print axioms registered_transition_atoms

section RegisteredCoreCost
open GlobalEmbedding.Upgrade

theorem registered_core_smul (a : X → ℝ) (b : X → Y) (z u v : X)
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) :
    fderiv ℝ (fderiv ℝ (fun x => a x • b x)) z v u =
      a z • (fderiv ℝ (fderiv ℝ b) z v u) +
      fderiv ℝ a z v • fderiv ℝ b z u +
      fderiv ℝ a z u • fderiv ℝ b z v +
      fderiv ℝ (fderiv ℝ a) z v u • b z := by
  let f := fun x => a x • b x
  have read : (fun x => fderiv ℝ f x u) = fun x =>
      a x • fderiv ℝ b x u + fderiv ℝ a x u • b x := by
    funext x
    unfold f
    rw [fderiv_fun_smul (sa.differentiable (by simp) x) (sb.differentiable (by simp) x)]
    simp [add_comm]
  have df := ((sa.smul sb).fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have da := (sa.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have db := (sb.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have d := (((sa.differentiable (by simp) z).hasFDerivAt.smul
    (db.clm_apply (differentiableAt_const u)).hasFDerivAt).add
    ((da.clm_apply (differentiableAt_const u)).hasFDerivAt.smul
      (sb.differentiable (by simp) z).hasFDerivAt))
  have ev : fderiv ℝ (fun x => fderiv ℝ f x u) z v = fderiv ℝ (fderiv ℝ f) z v u := by
    rw [fderiv_clm_apply df (differentiableAt_const u)]
    simp
  change fderiv ℝ (fderiv ℝ f) z v u = _
  rw [← ev,read,d.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [fderiv_clm_apply db (differentiableAt_const u),fderiv_clm_apply da (differentiableAt_const u)]
  simp [add_assoc,add_comm,add_left_comm]

private theorem registered_core_scale (f : X → Y) (smooth : ContDiff ℝ ∞ f)
    (z u v : X) (d : Pos) :
    let V := fun x => (d:ℝ)^2 • f (GaussianPrimary.offset z d x)
    V z = (d:ℝ)^2 • f 0 ∧
    fderiv ℝ V z u = (d:ℝ) • fderiv ℝ f 0 u ∧
    fderiv ℝ (fderiv ℝ V) z v u = fderiv ℝ (fderiv ℝ f) 0 v u := by
  intro V
  let y := GaussianPrimary.offset z d
  let L := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  have dy (x : X) : HasFDerivAt y L x := ((hasFDerivAt_id x).sub_const z).const_smul _
  have yz : y z = 0 := by simp [y,GaussianPrimary.offset]
  have read : fderiv ℝ V = fun x => (d:ℝ) • fderiv ℝ f (y x) := by
    funext x
    have h : HasFDerivAt V ((d:ℝ)^2 • (fderiv ℝ f (y x)).comp L) x :=
      (((smooth.differentiable (by simp) (y x)).hasFDerivAt.comp x (dy x)).const_smul _)
    rw [h.fderiv]
    ext w : 1
    simp only [L,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,map_smul,smul_smul,pow_two,mul_assoc,
      mul_inv_cancel₀ d.property.ne',mul_one]
  have dr := (smooth.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (y z)
  refine ⟨by change (d:ℝ)^2 • f (y z) = _; rw [yz],by rw [read,yz] <;> rfl,?_⟩
  have extra : HasFDerivAt (fun x => (d:ℝ) • fderiv ℝ f (y x))
      ((d:ℝ) • (fderiv ℝ (fderiv ℝ f) (y z)).comp L) z :=
    (dr.hasFDerivAt.comp z (dy z)).const_smul (d:ℝ)
  rw [read,extra.fderiv]
  simp only [L,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,Function.comp_apply,yz,map_smul,smul_smul,
    mul_inv_cancel₀ d.property.ne',one_smul]

private theorem registered_core_trig (t : StrongDual ℝ X) (P Q : X → Y)
    (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) (u v : X) :
    let f := fun y => Real.cos (t y) • P y - Real.sin (t y) • Q y
    fderiv ℝ (fderiv ℝ f) 0 v u = fderiv ℝ (fderiv ℝ P) 0 v u -
      (t v * t u) • P 0 - (t v • fderiv ℝ Q 0 u + t u • fderiv ℝ Q 0 v) := by
  intro f
  let c := fun y => Real.cos (t y)
  let s := fun y => Real.sin (t y)
  have dc : fderiv ℝ c = fun y => -s y • t := funext fun y => t.hasFDerivAt.cos.fderiv
  have ds : fderiv ℝ s = fun y => c y • t := funext fun y => t.hasFDerivAt.sin.fderiv
  have cz : c 0 = 1 := by simp [c]
  have sz : s 0 = 0 := by simp [s]
  have cc : fderiv ℝ (fderiv ℝ c) 0 v u = -(t v * t u) := by
    have h : HasFDerivAt s t 0 := by
      simpa [s] using (t.hasFDerivAt (x:=0)).sin
    rw [dc,(h.neg.smul_const t).fderiv]
    simp
  have ss : fderiv ℝ (fderiv ℝ s) 0 v u = 0 := by
    have h : HasFDerivAt c 0 0 := by
      simpa [c] using (t.hasFDerivAt (x:=0)).cos
    rw [ds,(h.smul_const t).fderiv]
    simp
  let a := fun y => c y • P y
  let b := fun y => s y • Q y
  have sa : ContDiff ℝ ∞ a := t.contDiff.cos.smul sp
  have sb : ContDiff ℝ ∞ b := t.contDiff.sin.smul sq
  have read : fderiv ℝ f = fderiv ℝ a - fderiv ℝ b :=
    funext fun x => fderiv_sub (sa.differentiable (by simp) x) (sb.differentiable (by simp) x)
  rw [read,fderiv_sub ((sa.fderiv_right (m:=∞) (by simp)).differentiable (by simp) 0)
    ((sb.fderiv_right (m:=∞) (by simp)).differentiable (by simp) 0),
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
  unfold a b
  rw [registered_core_smul c P 0 u v t.contDiff.cos sp,
    registered_core_smul s Q 0 u v t.contDiff.sin sq,cc,ss,dc,ds,cz,sz]
  simp [sub_eq_add_neg]

def registeredCoreProfile {site : Site} (T : FixedGaussianMaterial site) (im : Bool) (y : X) : Y :=
  GaussianPrimary.envelope y • (if im then T.imagShape y else T.realShape y)

theorem registered_core_acceleration {site : Site} (T : FixedGaussianMaterial site) (u v : X) :
    let P := registeredCoreProfile T false
    let Q := registeredCoreProfile T true
    let z := T.center
    let t := (T.width:ℝ)⁻¹ • T.frequency
    fderiv ℝ (fderiv ℝ T.nativeReal) z v u = fderiv ℝ (fderiv ℝ P) 0 v u -
      (t v * t u) • P 0 - (t v • fderiv ℝ Q 0 u + t u • fderiv ℝ Q 0 v) := by
  intro P Q z t
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.cosine_regular)
  have sq : ContDiff ℝ ∞ Q :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.sine_regular)
  let f := fun y => Real.cos (t y) • P y - Real.sin (t y) • Q y
  have sf : ContDiff ℝ ∞ f := (t.contDiff.cos.smul sp).sub (t.contDiff.sin.smul sq)
  have read : T.nativeReal = fun x => (T.width:ℝ)^2 • f (GaussianPrimary.offset z T.width x) := by
    funext x
    have eq : t (GaussianPrimary.offset z T.width x) =
        GaussianPrimary.phase T.frequency z x / (T.width:ℝ)^2 := by
      simp only [t,GaussianPrimary.offset,GaussianPrimary.phase,ContinuousLinearMap.smul_apply,
        map_smul,smul_eq_mul]
      field_simp [T.width.property.ne'] <;> ring
    rw [show T.nativeReal x = _ from (GaussianPrimary.position_rotation T.frequency T.realShape
      T.imagShape z T.width x).1]
    simp only [f,eq,P,Q,registeredCoreProfile,GaussianPrimary.positionAmplitude,
      Bool.false_eq_true,if_true,if_false]
    module
  rw [read]
  exact (registered_core_scale f sf z u v T.width).2.2.trans (registered_core_trig t P Q sp sq u v)

#print axioms registered_core_acceleration

/-- The core radius is absent from this obstruction. Even a rigid motion
on an arbitrarily small neighborhood must pay the second profile jet. -/
theorem registered_rigid_shape_test {site : Site} (T : FixedGaussianMaterial site)
    (N : ℕ) (grade : 1 ≤ N) (live : T.cutoff 0 ≠ 0) (K : Y →L[ℝ] Y) (u : X) :
    let F := site.reference ∘ (T.chart.symm : X → M)
    let z := T.center
    let d := (T.width:ℝ)
    let S := registeredTransitionShape T N
    let k := T.frequency u
    let P := registeredCoreProfile T false
    T.nativeReal =ᶠ[𝓝 z] (fun y => T.nativeReal z + K (F y - F z)) →
    k^2 * ‖P 0‖ ≤ d^2 * (S*‖u‖*‖u‖ + ‖K (fderiv ℝ (fderiv ℝ F) z u u)‖) +
      2*d*|k| * (S*‖u‖) := by
  intro F z d S k P germ
  let Q := registeredCoreProfile T true
  let Z := GaussianPrimary.offset z d '' T.body
  have center : z ∈ T.body := ⟨0,subset_tsupport _ live,by simp [z]⟩
  have zero : (0:X) ∈ Z := ⟨z,center,by simp [GaussianPrimary.offset]⟩
  have offset : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact T.cutoff T.compact T.center T.width).image offset.continuous
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.cosine_regular)
  have sq : ContDiff ℝ ∞ Q :=
    GaussianPrimary.envelope_smooth.smul (T.regular.smul T.sine_regular)
  let one : Pos := ⟨1,one_pos⟩
  have lp : ForcingJet (N+1) one univ Z P S :=
    (registered_window_jet (N+1) one Z univ P compact isOpen_univ
      (subset_univ _) sp.contDiffOn).1.increase (le_max_left _ _)
  have lq : ForcingJet (N+1) one univ Z Q S :=
    (registered_window_jet (N+1) one Z univ Q compact isOpen_univ
      (subset_univ _) sq.contDiffOn).1.increase (le_max_right _ _)
  have dp : ‖fderiv ℝ (fderiv ℝ P) 0‖ ≤ S := by
    have h := lp.budget.2.2 2 (by omega) 0 zero
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    simpa [one] using h
  have dq : ‖fderiv ℝ Q 0‖ ≤ S := by
    simpa [one,norm_iteratedFDeriv_one] using
      lq.budget.2.2 1 (by omega) 0 zero
  have sf : ContDiffOn ℝ ∞ F T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  have nh := T.chart.open_target.mem_nhds (T.target center)
  have first : fderiv ℝ T.nativeReal =ᶠ[𝓝 z] (fun y => K.comp (fderiv ℝ F y)) := by
    filter_upwards [germ.fderiv (𝕜:=ℝ),nh] with y hy mem
    have df := (sf.contDiffAt (T.chart.open_target.mem_nhds mem)).differentiableAt (by simp)
    exact hy.trans ((K.hasFDerivAt.comp y (df.hasFDerivAt.sub_const (F z))).const_add _).fderiv
  let H := K (fderiv ℝ (fderiv ℝ F) z u u)
  have second : fderiv ℝ (fderiv ℝ T.nativeReal) z u u = H := by
    have dr := ((sf.fderiv_of_isOpen T.chart.open_target (m:=∞) (by simp)).contDiffAt
      nh).differentiableAt (by simp)
    let post := (ContinuousLinearMap.compL ℝ X Y Y) K
    rw [first.fderiv_eq]
    change fderiv ℝ (post ∘ fderiv ℝ F) z u u = H
    rw [(post.hasFDerivAt.comp z dr.hasFDerivAt).fderiv]
    rfl
  let A := fderiv ℝ (fderiv ℝ P) 0 u u
  let B := fderiv ℝ Q 0 u
  have ha : ‖A‖ ≤ S*‖u‖*‖u‖ := by
    let J := fderiv ℝ (fderiv ℝ P) 0
    exact ((J u).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      ((J.le_opNorm u).trans (mul_le_mul_of_nonneg_right dp (norm_nonneg _))) (norm_nonneg _))
  have hb : ‖B‖ ≤ S*‖u‖ := ((fderiv ℝ Q 0).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right dq (norm_nonneg _))
  have row : H = A - (d⁻¹*k * (d⁻¹*k)) • P 0 - ((d⁻¹*k) • B + (d⁻¹*k) • B) :=
    second.symm.trans (registered_core_acceleration T u u)
  have dn : d ≠ 0 := T.width.property.ne'
  have eq : k^2 • P 0 = d^2 • (A - H) - (2*d*k) • B := by
    rw [row]
    have h : d^2 * (d⁻¹*k * (d⁻¹*k)) = k^2 := by field_simp [dn] <;> ring
    have g : d^2 * (d⁻¹*k) = d*k := by field_simp [dn] <;> ring
    simp only [smul_sub,smul_add,smul_smul,h,g]
    module
  calc
    _ = ‖k^2 • P 0‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖d^2 • (A-H)‖ + ‖(2*d*k) • B‖ := by rw [eq]; exact norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) T.width.property)]
      exact add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ha le_rfl))
        (sq_nonneg _)) (mul_le_mul_of_nonneg_left hb
          (mul_nonneg (mul_nonneg (by norm_num) T.width.property.le) (abs_nonneg _)))

#print axioms registered_rigid_shape_test

/-- Correct only the tangential part of the acceleration. The original
normal acceleration, including the rapid carrier term, survives. -/
def registeredCoreBend (J «D» : X →L[ℝ] Y) (H E : X →L[ℝ] X →L[ℝ] Y) : X →L[ℝ] X →L[ℝ] Y :=
  let R := freeGramRightInverse J
  ((ContinuousLinearMap.compL ℝ X Y Y) (R.comp «D».adjoint)).comp H +
    ((ContinuousLinearMap.compL ℝ X Y Y) (R.comp J.adjoint)).comp E

theorem registered_core_bend (J «D» : X →L[ℝ] Y) (H E : X →L[ℝ] X →L[ℝ] Y)
    (inj : Function.Injective J) (u v w : X) :
    let C := registeredCoreBend J «D» H E
    inner ℝ (H v u) («D» w) + inner ℝ (J w) (E v u - C v u) = 0 := by
  intro C
  let R := freeGramRightInverse J
  have recover (x : X) : J.adjoint (R x) = x :=
    DFunLike.congr_fun (freeGramRightInverse_spec J inj) x
  have read : C v u = R («D».adjoint (H v u)) + R (J.adjoint (E v u)) := rfl
  have pair (x : X) : inner ℝ (J w) (R x) = inner ℝ x w := by
    rw [real_inner_comm,← J.adjoint_inner_left,recover]
  rw [read,inner_sub_right,inner_add_right,pair,pair,«D».adjoint_inner_left,
    J.adjoint_inner_left,real_inner_comm (J w) (E v u)]
  ring

theorem registered_core_quadratic (C : X →L[ℝ] X →L[ℝ] Y)
    (sym : ∀ u v, C u v = C v u) :
    let f := fun y => (-1/2:ℝ) • C y y
    ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
    ∀ u v, fderiv ℝ (fderiv ℝ f) 0 v u = -C v u := by
  intro f
  have reg : ContDiff ℝ ∞ f := (C.contDiff.clm_apply contDiff_id).const_smul _
  have row (x u : X) : fderiv ℝ f x u = -C x u := by
    have dc := (C.hasFDerivAt (x:=x)).differentiableAt
    have h : DifferentiableAt ℝ (fun y => C y y) x := dc.clm_apply differentiableAt_id
    unfold f
    rw [(h.hasFDerivAt.const_smul (-1/2:ℝ)).fderiv,ContinuousLinearMap.smul_apply,
      fderiv_clm_apply dc differentiableAt_id]
    simp [C.hasFDerivAt.fderiv,sym u x] <;> module
  refine ⟨reg,by simp [f],?_,?_⟩
  · ext u : 1
    simp [row]
  intro u v
  have read : fderiv ℝ f = fun y => -C y := funext fun x => ContinuousLinearMap.ext (row x)
  rw [read,((C.hasFDerivAt (x:=0)).neg).fderiv] <;> rfl

set_option maxHeartbeats 5800000 in
theorem registered_core_material {site : Site} (B : FixedGaussianMaterial site)
    (live : B.cutoff 0 ≠ 0) (C : X →L[ℝ] X →L[ℝ] Y)
    (sym : ∀ u v, C u v = C v u) :
    let f := fun y => (-1/2:ℝ) • C y y
    let g := fun y => GaussianPrimary.envelope y * B.cutoff y * (B.cutoff 0)⁻¹
    let Z := GaussianPrimary.offset B.center B.width '' B.body
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      registeredCoreProfile T false = registeredCoreProfile B false + (fun y => g y • f y) ∧
      registeredCoreProfile T true = registeredCoreProfile B true ∧
      T.nativeReal B.center = B.nativeReal B.center ∧ T.nativeImag B.center = B.nativeImag B.center ∧
      fderiv ℝ T.nativeReal B.center = fderiv ℝ B.nativeReal B.center ∧
      fderiv ℝ T.nativeImag B.center = fderiv ℝ B.nativeImag B.center ∧
      (∀ u v, fderiv ℝ (fderiv ℝ T.nativeReal) B.center v u =
        fderiv ℝ (fderiv ℝ B.nativeReal) B.center v u - C v u) ∧
      ∀ N : ℕ, registeredTransitionShape T N ≤ registeredTransitionShape B N +
        registeredWindowCost (N+1) ⟨1,one_pos⟩ Z (fun y => g y • f y) := by
  intro f g Z
  obtain ⟨sf,fz,df,dd⟩ := registered_core_quadratic C sym
  let T : FixedGaussianMaterial site := {B with
    cosine := B.cosine + (B.cutoff 0)⁻¹ • f
    cosine_regular := B.cosine_regular.add (sf.const_smul _)}
  have sg : ContDiff ℝ ∞ g :=
    (GaussianPrimary.envelope_smooth.mul B.regular).mul contDiff_const
  have gz : g 0 = 1 := by simp [g,GaussianPrimary.envelope,live]
  let P := registeredCoreProfile B false
  let A := fun y => g y • f y
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (B.regular.smul B.cosine_regular)
  have sa : ContDiff ℝ ∞ A := sg.smul sf
  have re : registeredCoreProfile T false = P + A := by
    funext y
    simp only [P,A,T,g,registeredCoreProfile,FixedGaussianMaterial.realShape,
      Bool.false_eq_true,if_false,Pi.add_apply,Pi.smul_apply,smul_add,smul_smul,mul_assoc]
  have im : registeredCoreProfile T true = registeredCoreProfile B true := rfl
  have fv : f 0 = 0 := fz
  have fd : fderiv ℝ f 0 = 0 := df
  have val : T.realShape 0 = B.realShape 0 := by
    change B.cutoff 0 • (B.cosine 0 + (B.cutoff 0)⁻¹ • f 0) = _
    rw [fv,smul_zero,add_zero] <;> rfl
  have der : fderiv ℝ T.realShape 0 = fderiv ℝ B.realShape 0 := by
    have cp := B.cosine_regular.differentiable (by simp) (0:X)
    have cf := sf.differentiable (by simp) (0:X)
    have cut := B.regular.differentiable (by simp) (0:X)
    change fderiv ℝ (fun y => B.cutoff y • (B.cosine y + (B.cutoff 0)⁻¹ • f y)) 0 =
      fderiv ℝ (fun y => B.cutoff y • B.cosine y) 0
    rw [fderiv_fun_smul cut (cp.add (cf.const_smul _)),fderiv_fun_smul cut cp,
      (cp.hasFDerivAt.add (cf.hasFDerivAt.const_smul (B.cutoff 0)⁻¹)).fderiv,fv,fd]
    simp
  have vel (u : X) :
      fderiv ℝ T.nativeReal B.center u = fderiv ℝ B.nativeReal B.center u ∧
      fderiv ℝ T.nativeImag B.center u = fderiv ℝ B.nativeImag B.center u := by
    have pos (U : FixedGaussianMaterial site) :=
      GaussianPrimary.position_derivatives U.frequency U.realShape U.imagShape U.width.property.ne'
        U.center 0 u ((U.regular.smul U.cosine_regular).differentiable (by simp) 0)
        ((U.regular.smul U.sine_regular).differentiable (by simp) 0)
    have a := pos T
    have b := pos B
    simp only [smul_zero,add_zero,GaussianPrimary.realRow,GaussianPrimary.imagRow,
      GaussianPrimary.envelopeRow] at a b
    rw [der,val] at a
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  refine ⟨T,rfl,rfl,rfl,rfl,rfl,rfl,re,im,?_,?_,ContinuousLinearMap.ext (fun u => (vel u).1),
    ContinuousLinearMap.ext (fun u => (vel u).2),?_,?_⟩
  · change GaussianPrimary.realPosition B.frequency T.realShape B.imagShape B.center B.width B.center = _
    unfold FixedGaussianMaterial.nativeReal
    simp only [GaussianPrimary.realPosition,GaussianPrimary.positionAmplitude,
      GaussianPrimary.offset,sub_self,smul_zero,val]
  · change GaussianPrimary.imagPosition B.frequency T.realShape B.imagShape B.center B.width B.center = _
    unfold FixedGaussianMaterial.nativeImag
    simp only [GaussianPrimary.imagPosition,GaussianPrimary.positionAmplitude,
      GaussianPrimary.offset,sub_self,smul_zero,val]
  · intro u v
    have acc : fderiv ℝ (fderiv ℝ A) 0 v u = -C v u := by
      rw [show fderiv ℝ (fderiv ℝ A) 0 v u = _ from registered_core_smul g f 0 u v sg sf,
        gz,one_smul,fv,fd]
      simpa using dd u v
    have sum : fderiv ℝ (P + A) = fderiv ℝ P + fderiv ℝ A := funext fun y =>
      fderiv_add (sp.differentiable (by simp) y) (sa.differentiable (by simp) y)
    have h := registered_core_acceleration T u v
    have j := registered_core_acceleration B u v
    dsimp only at h j
    rw [re,im,sum,fderiv_add ((sp.fderiv_right (m:=∞) (by simp)).differentiable (by simp) 0)
      ((sa.fderiv_right (m:=∞) (by simp)).differentiable (by simp) 0),
      ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,acc,Pi.add_apply,
      show A 0 = 0 by simp [A,fv],add_zero] at h
    change fderiv ℝ (fderiv ℝ T.nativeReal) T.center v u = _
    rw [h,j]
    change _ = (fderiv ℝ (fderiv ℝ P) 0 v u - _ - _) - _
    dsimp only [T,P] <;> abel
  intro N
  let ell : Pos := ⟨1,one_pos⟩
  have so : ContDiff ℝ ∞ (GaussianPrimary.offset B.center B.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact B.cutoff B.compact B.center B.width).image so.continuous
  have base := (registered_window_jet (N+1) ell Z univ P compact isOpen_univ
    (subset_univ _) sp.contDiffOn).1
  have extra := (registered_window_jet (N+1) ell Z univ A compact isOpen_univ
    (subset_univ _) sa.contDiffOn).1
  have plus := ForcingJet.add isOpen_univ (subset_univ Z) base extra
  have cap := (registered_window_jet (N+1) ell Z univ (P+A) compact isOpen_univ
    (subset_univ _) (sp.add sa).contDiffOn).2 _ plus
  change max (registeredWindowCost (N+1) ell Z (registeredCoreProfile T false))
    (registeredWindowCost (N+1) ell Z (registeredCoreProfile T true)) ≤ _
  rw [re,im]
  exact max_le (cap.trans (add_le_add (le_max_left _ _) le_rfl))
    ((le_max_right _ _).trans (le_add_of_nonneg_right extra.budget.2.1))

#print axioms registered_core_material

theorem registered_core_projection {site : Site} (T : FixedGaussianMaterial site)
    (live : T.cutoff 0 ≠ 0) :
    let F := site.reference ∘ (T.chart.symm : X → M)
    let z := T.center
    let J := fderiv ℝ F z
    let V := T.nativeReal
    (∀ u v, inner ℝ (J u) (fderiv ℝ V z v) = 0) →
    (∀ u v w, inner ℝ (fderiv ℝ (fderiv ℝ F) z v u) (fderiv ℝ V z w) +
      inner ℝ (J w) (fderiv ℝ (fderiv ℝ V) z v u) = 0) →
    ∀ (δ : Pos) (u w : X), ForcingJet 1 δ T.chart.target {z}
      (T.spatialSite.sourceProjection site.reference site.σ u w) 0 := by
  intro F z J V norm₀ norm₁ δ u w
  have inside : z ∈ T.body := ⟨0,subset_tsupport _ live,by simp [z]⟩
  have mem : z ∈ T.chart.target := T.target inside
  have op := T.chart.open_target
  have reg : ContDiffOn ℝ ∞ F T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  have sv : ContDiff ℝ ∞ V := T.spatialSite.local_smooth.1
  have sr := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have sd := sv.fderiv_right (m:=∞) (by simp)
  let pair := fun (a b y : X) => inner ℝ (fderiv ℝ F y a) (fderiv ℝ V y b)
  have good (a b) : ContDiffOn ℝ ∞ (pair a b) T.chart.target :=
    (sr.clm_apply contDiffOn_const).inner ℝ (sd.contDiffOn.clm_apply contDiffOn_const)
  have diff (a b v : X) : fderiv ℝ (pair a b) z v =
      inner ℝ (fderiv ℝ (fderiv ℝ F) z v a) (fderiv ℝ V z b) +
      inner ℝ (J a) (fderiv ℝ (fderiv ℝ V) z v b) := by
    have dr := (sr.contDiffAt (op.mem_nhds mem)).differentiableAt (by simp)
    have dv := sd.differentiable (by simp) z
    unfold pair
    rw [fderiv_inner_apply ℝ (dr.clm_apply (differentiableAt_const a))
        (dv.clm_apply (differentiableAt_const b)),
      fderiv_clm_apply dr (differentiableAt_const a),fderiv_clm_apply dv (differentiableAt_const b)]
    simp [J,add_comm]
  have sub := singleton_subset_iff.mpr mem
  have paired : ForcingJet 1 δ T.chart.target {z} (pair u w + pair w u) 0 := by
    have sm := (good u w).add (good w u)
    refine ⟨sm,sm.of_le (by simp),le_rfl,?_⟩
    intro k hk x hx
    rw [mem_singleton_iff.mp hx]
    have atZero (a b : X) : pair a b z = 0 := norm₀ a b
    have first : fderiv ℝ (pair u w + pair w u) z = 0 := by
      ext v : 1
      rw [fderiv_add (((good u w).contDiffAt (op.mem_nhds mem)).differentiableAt (by simp))
        (((good w u).contDiffAt (op.mem_nhds mem)).differentiableAt (by simp)),
        ContinuousLinearMap.add_apply,diff,diff,ContinuousLinearMap.zero_apply]
      linear_combination norm₁ u v w + norm₁ w v u
    interval_cases k
    · simp [norm_iteratedFDeriv_zero,atZero]
    · simp [norm_iteratedFDeriv_one,first]
  have bill := ForcingJet.scale op sub site.σ⁻¹ paired
  rw [mul_zero] at bill
  apply ForcingJet.congr op sub bill
  intro y hy
  rw [primaryGaussianProjection_metric T.spatialSite site.reference site.smooth site.σ y u w hy]
  have df := (reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  have eq := (increments_inducedMetric_hasDerivAt F V y u w df (sv.differentiable (by simp) y)).deriv
  change incrementsCoordinateMetricVariation F V y u w = _ at eq
  change site.σ⁻¹ * incrementsCoordinateMetricVariation F V y u w = _
  rw [eq,real_inner_comm (fderiv ℝ V y u) (fderiv ℝ F y w)] <;> rfl

set_option maxHeartbeats 5800000 in
/-- A correction in a single positive carrier. The price is measured on
the original normalized body. The zero forcing bill is at the center. -/
theorem registered_core_repair {site : Site} (B : FixedGaussianMaterial site)
    (live : B.cutoff 0 ≠ 0) :
    let z := B.center
    let F := site.reference ∘ (B.chart.symm : X → M)
    let J := fderiv ℝ F z
    let «D» := fderiv ℝ B.nativeReal z
    let H := fderiv ℝ (fderiv ℝ F) z
    let E := fderiv ℝ (fderiv ℝ B.nativeReal) z
    let C := registeredCoreBend J «D» H E
    let g := fun y => GaussianPrimary.envelope y * B.cutoff y * (B.cutoff 0)⁻¹
    let Z := GaussianPrimary.offset z B.width '' B.body
    Function.Injective J → (∀ u v, inner ℝ (J u) («D» v) = 0) →
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = z ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      T.nativeReal z = B.nativeReal z ∧ T.nativeImag z = B.nativeImag z ∧
      fderiv ℝ T.nativeReal z = «D» ∧ fderiv ℝ T.nativeImag z = fderiv ℝ B.nativeImag z ∧
      (∀ N : ℕ, registeredTransitionShape T N ≤ registeredTransitionShape B N +
        registeredWindowCost (N+1) ⟨1,one_pos⟩ Z (fun y => g y • ((-1/2:ℝ) • C y y))) ∧
      ∀ (δ : Pos) (u w : X), ForcingJet 1 δ T.chart.target {z}
        (T.spatialSite.sourceProjection site.reference site.σ u w) 0 := by
  intro z F J «D» H E C g Z inj normal
  have mem : z ∈ B.body := ⟨0,subset_tsupport _ live,by simp [z]⟩
  have sf : ContDiffOn ℝ ∞ F B.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas B.spatialSite.maximal)).contDiffOn
  have h : ∀ u v, H u v = H v u :=
    ((sf.contDiffAt (B.chart.open_target.mem_nhds (B.target mem))).isSymmSndFDerivAt (by simp)).eq
  have sv : ContDiff ℝ ∞ B.nativeReal := B.spatialSite.local_smooth.1
  have e : ∀ u v, E u v = E v u :=
    ((sv.contDiffAt (x:=z)).isSymmSndFDerivAt (by simp)).eq
  have sym : ∀ u v, C u v = C v u := by
    intro u v
    let R := freeGramRightInverse J
    change R («D».adjoint (H u v)) + R (J.adjoint (E u v)) =
      R («D».adjoint (H v u)) + R (J.adjoint (E v u))
    rw [h u v,e u v]
  obtain ⟨T,home,center,width,frequency,cut,body,_,_,vr,vi,dr,di,dd,price⟩ :=
    registered_core_material B live C sym
  refine ⟨T,home,center,width,frequency,cut,body,vr,vi,dr,di,price,?_⟩
  have chart : T.chart = B.chart := by rw [FixedGaussianMaterial.chart,home] <;> rfl
  have ready := registered_core_projection T (by rw [cut]; exact live)
  dsimp only at ready
  rw [chart,center,dr] at ready
  intro δ u w
  rw [chart]
  refine ready normal ?_ δ u w
  intro a b c
  rw [dd a b]
  exact registered_core_bend J «D» H E inj a b c

#print axioms registered_core_repair

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 12000000 in
/-- The old masked atom takes the correction with no rapid carrier Hessian
in its normalized profile surcharge. -/
theorem ReachedGaussianPartition.registered_core_atom
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α) :
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let θ := atoms.point j
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let B := plan.selected (d:ℝ) good z active θ
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F z
    let «D» := fderiv ℝ T.nativeReal z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    let g := fun y => GaussianPrimary.envelope y * T.cutoff y * (mask z)⁻¹
    let Z := GaussianPrimary.offset z d '' T.body
    mask z ≠ 0 →
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      (∀ N : ℕ, registeredTransitionShape U N ≤ registeredTransitionShape T N +
        registeredWindowCost (N+1) ⟨1,one_pos⟩ Z (fun y =>
          g y • ((-1/2:ℝ) • freeGramRightInverse J («D».adjoint (H₀ y y))))) ∧
      ∀ (δ : Pos) (u w : X), ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u w) 0 := by
  intro G d Q plan θ good active B mask sm T F J «D» H₀ g Z nonzero
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let N := fun k => field.angular.realGround k pt
  let mark := (G.menu a).mark θ ((d:ℝ),z)
  let χ := A.ground.cut
  let ρ := Q.radius a d
  have cut : B.cutoff = (fun y => χ (ρ • y)) := rfl
  have atCenter : T.cutoff 0 = mask z := by
    change mask (z+(d:ℝ) • (0:X)) * B.cutoff 0 = mask z
    simp only [cut,smul_zero,add_zero,show χ 0 = 1 from A.ground.unitCut _ (by simp),mul_one]
  have liveCut : T.cutoff 0 ≠ 0 := by rw [atCenter]; exact nonzero
  have live : pt ∈ field.angular.guard := A.packet.phasePoint_mem a θ z (A.subset hz)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rc : mark.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : mark.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  let c := registeredGroundCarrier mark χ ρ d z false
  let s := registeredGroundCarrier mark χ ρ d z true
  have real : B.nativeReal = registeredMovingPosition c (-s) z (mark.realCoeff 0) (mark.imagCoeff 0) 0 := by
    unfold FixedGaussianMaterial.nativeReal FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
    rw [cut]
    exact (registered_moving_frozen mark χ (G.menu a).coordinate ρ d z).1
  have pos : T.spatialSite.localReal = (fun y => mask y • (c y • N 0 + (-s y) • N 1)) := by
    funext y
    change T.nativeReal y = _
    rw [show T.nativeReal y = _ from (B.masked_positions mask sm y).1,real,rc,ic]
    simp [registeredMovingPosition]
  have inj : Function.Injective J := by
    intro u v eq
    have bound : α * ‖u-v‖ ≤ ‖((site.scale:ℝ)⁻¹ • J) (u-v)‖ := floor.2 _
    rw [ContinuousLinearMap.smul_apply,map_sub,eq,sub_self,smul_zero,norm_zero] at bound
    by_contra ne
    exact (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge bound
  have sv : ContDiff ℝ ∞ T.nativeReal := T.spatialSite.local_smooth.1
  have orthogonal (l k y : X) : inner ℝ (J l) (fderiv ℝ T.nativeReal y k) = 0 := by
    let L := J l
    have orth (m : Fin 2) : inner ℝ L (N m) = 0 :=
      (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape m live).2 _ ⟨l,rfl⟩
    have off : (fun y => inner ℝ L (T.nativeReal y)) = (fun _ => (0:ℝ)) := by
      funext y
      change inner ℝ L (T.spatialSite.localReal y) = 0
      rw [pos]
      simp [real_inner_smul_right,inner_add_right,orth]
    have diff := sv.differentiable (by simp) y
    have null : fderiv ℝ (fun t => inner ℝ L (T.nativeReal t)) y k = 0 := by rw [off]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const L) diff] at null
    simpa [L] using null
  let E := fderiv ℝ (fderiv ℝ T.nativeReal) z
  have acc (y : X) : J.adjoint (E y y) = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [J.adjoint_inner_left,real_inner_comm]
    let l := J.adjoint (E y y)
    have off : (fun t => inner ℝ (J l) (fderiv ℝ T.nativeReal t y)) =
        (fun _ => (0:ℝ)) := funext (orthogonal l y)
    have dr := (sv.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
    have null : fderiv ℝ (fun t => inner ℝ (J l) (fderiv ℝ T.nativeReal t y)) z y = 0 := by
      rw [off]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J l)) (dr.clm_apply (differentiableAt_const y)),
      fderiv_clm_apply dr (differentiableAt_const y)] at null
    simpa [l,E] using null
  obtain ⟨U,home,center,width,frequency,cutoff,body,vr,vi,dr,di,price,bill⟩ :=
    registered_core_repair T liveCut inj (fun u v => orthogonal u v z)
  refine ⟨U,home,center,width,frequency,cutoff,body,vr,vi,dr,di,?_,bill⟩
  intro N
  have correction : (fun y => (GaussianPrimary.envelope y * T.cutoff y * (T.cutoff 0)⁻¹) •
      ((-1/2:ℝ) • registeredCoreBend J «D» H₀ E y y)) =
      (fun y => g y • ((-1/2:ℝ) • freeGramRightInverse J («D».adjoint (H₀ y y)))) := by
    funext y
    have eq : registeredCoreBend J «D» H₀ E y y = freeGramRightInverse J («D».adjoint (H₀ y y)) := by
      change freeGramRightInverse J («D».adjoint (H₀ y y)) + freeGramRightInverse J (J.adjoint (E y y)) = _
      rw [acc,map_zero,add_zero]
    rw [eq,atCenter] <;> rfl
  rw [← correction]
  exact price N

#print axioms ReachedGaussianPartition.registered_core_atom

end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
