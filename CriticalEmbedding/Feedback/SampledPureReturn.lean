import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature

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
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M}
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
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M}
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
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {m d N N' : ℕ} {K fee : ℝ}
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
    {«ι» C Θ V : Type*} [Fintype «ι»] [Fintype C] [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {site : MixedPhysicalSite Key «ι» n M} {m d N : ℕ} {K fee : ℝ}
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
    {«ι» : Type*} [Fintype «ι»] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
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
    {«ι» : Type*} [Fintype «ι»] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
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
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M}
    {U V : MixedPhysicalWeight Key n M} (eq : U = V) (C : MixedPrimaryCover site U) :
    ∃ C' : MixedPrimaryCover site V, HEq C' C ∧ C'.countRate = C.countRate ∧ C'.loss = C.loss := by
  cases eq
  exact ⟨C,HEq.rfl,rfl,rfl⟩

/-- Index the charged sites in their original order. The site singleton in
the register is retained. Reading the already weighted atoms against unit
masses gives exactly the selected labelled weight, so the original covering
and its two prices are still available for the primary return. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_site_primary_selected
    {«ι» I₁ : Type*} [Fintype «ι»] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key «ι» n M) (m d : ℕ) (K fee : ℝ) :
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
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M}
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
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {num : ℕ}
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
    {«ι» I₁ : Type*} [Fintype «ι»] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key «ι» n M) (m d S : ℕ) :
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
    {«ι» I₁ : Type*} [Fintype «ι»] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key «ι» n M) (m d r S : ℕ) :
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
    {«ι» I₁ : Type*} [Fintype «ι»] [Fintype I₁] {angle : I₁ → Type*}
    [∀ i, MeasurableSpace (angle i)] {law₁ : ∀ i, Measure (angle i)} {points : I₁ → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law₁ i))
    (G : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (space : ∀ i, Fin (points i) → ℝ) (nn : ∀ i l, 0 ≤ space i l)
    (waves : (Σ j : (Σ i : I₁, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)
    (site : MixedPhysicalSite Key «ι» n M) (m d : ℕ) (K fee : ℝ) :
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
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite Key «ι» n M} {owner : M → «ι»}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {H : «ι» → Type*}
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

end SampledPureReturn
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
