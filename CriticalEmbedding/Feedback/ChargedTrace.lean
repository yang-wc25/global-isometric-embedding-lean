import CriticalEmbedding.Feedback.ChargedPlacedReturn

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
  obtain ⟨y,hy,«near»⟩ := mem_iUnion₂.mp (hit hz)
  exact data y z (Metric.ball_subset_closedBall «near») u (paid y hy).1 U (paid y hy).2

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
    obtain ⟨s₀,pos,«near»⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
    let K := Metric.closedBall y (s₀/2)
    have small : K ⊆ W.parameters := (Metric.closedBall_subset_ball (half_lt_self pos)).trans «near»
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
    {«ι» : Type*} [Fintype «ι»] (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»)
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
  obtain ⟨d₀,dp,«near»⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
  let K₁ := Metric.closedBall p (d₀/2)
  have inside : K₁ ⊆ W.parameters := (Metric.closedBall_subset_ball (half_lt_self dp)).trans «near»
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

def chargedRadialKeys {H : Type*} (label : H) (k : ℕ) :
    ChargedSmoothKeys (nativeRadialBodies (fun (_ : H) a => nativeSamplingUnitBall a) label k) := by
  cases k with
  | zero => exact chargedKeys_unit 0
  | succ a =>
    exact chargedKeys_preimage (nativeRadialSourceSplit a)
      (chargedKeys_prod (chargedKeys_unit a) chargedKeys_interval)

/-- Pull back one sheet to an open product in the original center
and an auxiliary angular parameter. Even at the boundary the key maps
back into the original compact body, where the trace gives corank two. -/
def chargedJointMaterial (j : Fin P.count)
    («D» : ChargedSmoothKeys (body (P.sheet j) (P.arity j)))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window, ∀ t : body (P.sheet j) (P.arity j),
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2) :
    OrdinaryRecursionMaterial N (chargedKernelGraph P) (X × NativeMarkSource 96 (P.arity j)) := by
  let Z := NativeMarkSource 96 (P.arity j)
  let fresh := P.original j
  let Ω := P.window ×ˢ (univ : Set Z)
  let Φ := fun p : X × Z => (p.1,fresh.offset p.1 + P.samplingRadius • «D».key p.2)
  have centers : MapsTo Prod.fst Ω P.window := fun _ hp => hp.1
  have off : ContDiffOn ℝ ∞ (fun p : X × Z => fresh.offset p.1) Ω :=
    fresh.offsetSmooth.comp contDiffOn_fst centers
  have keys : ContDiffOn ℝ ∞ (fun p : X × Z => «D».key p.2) Ω :=
    («D».smooth.comp contDiff_snd).contDiffOn
  have smooth : ContDiffOn ℝ ∞ Φ Ω :=
    contDiffOn_fst.prodMk (off.add (keys.const_smul P.samplingRadius))
  have inside : MapsTo Φ Ω fresh.angular.guard := fun p hp =>
    fresh.inside p.1 hp.1 ⟨«D».key p.2,«D».inside p.2⟩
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
    ordinary := fun p hp => ordinary p.1 hp.1 ⟨«D».key p.2,«D».inside p.2⟩ }

/-- Reading the compact lift gives the same four entries as the
single-angle material on the original sheet. -/
private theorem chargedJointMaterial_read (j : Fin P.count)
    («D» : ChargedSmoothKeys (body (P.sheet j) (P.arity j)))
    (standard : P.basis = stdX)
    (ordinary : ∀ z ∈ P.window, ∀ t : body (P.sheet j) (P.arity j),
      let fresh := P.original j
      let p := (z,fresh.offset z + P.samplingRadius • t.val)
      finrank ℝ (mixedStressPencil N.stress (N.row z) (fresh.frequency p)).ker = 2)
    (z : X) (t : body (P.sheet j) (P.arity j)) :
    let T := chargedJointMaterial P j «D» standard ordinary
    let S₀ := chargedAngularMaterial P j t standard (fun y hy => ordinary y hy t)
    let p := (z,«D».lift t.val)
    T.frequency p = S₀.frequency z ∧ T.hessian p = S₀.hessian z ∧
      T.rightMark p = S₀.rightMark z ∧ T.leftMark p = S₀.leftMark z ∧
      T.originalRate p = P.fieldRatio j z t := by
  intro T S₀ p
  let fresh := P.original j
  have eq : (z,fresh.offset z + P.samplingRadius • «D».key («D».lift t.val)) =
      (z,fresh.offset z + P.samplingRadius • t.val) := by rw [«D».read t.val t.property]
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
    let «D» := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
    let T := chargedJointMaterial P₀ j «D» (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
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
      let p := (z,«D».lift t.val)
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
  intro D₀ P₀ N₀ basis mask u v «D» T
  let supports := nativeRadialBodies (ordinaryBody (owner i.val)) (P₀.sheet j) (P₀.arity j)
  have cp : IsCompact supports := D₀.compact j
  let K := Metric.closedBall D₀.center (D₀.radius/2) ×ˢ («D».lift '' supports)
  have ck : IsCompact K := (isCompact_closedBall _ _).prod (cp.image «D».continuous)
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
    chargedJointMaterial_read P₀ j «D» (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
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
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {own : M → «ι»}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : «ι» → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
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
    let «D» := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
    let T := chargedJointMaterial P₀ j «D» (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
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
      let p := (z,«D».lift t.val)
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
  intro D₀ P₀ N₀ basis mask feeA u v «D» T
  let supports := nativeRadialBodies (ordinaryBody (owner i.val)) (P₀.sheet j) (P₀.arity j)
  have cp : IsCompact supports := D₀.compact j
  let K := Metric.closedBall D₀.center (D₀.radius/2) ×ˢ («D».lift '' supports)
  have ck : IsCompact K := (isCompact_closedBall _ _).prod (cp.image «D».continuous)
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
    chargedJointMaterial_read P₀ j «D» (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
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
    {«ι» : Type*} [Fintype «ι»] {base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {own : M → «ι»}
    {h₀ : ℕ} {j₁ : S ≃ₗ[ℝ] SymmetricSquare X} {met₁ : S ≃L[ℝ] StrongDual ℝ S}
    {host : «ι» → Type*} {law₁ : ∀ i, host i → ∀ k, Measure (NativeMarkSource 96 k)}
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
      let «D» := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
      let T := chargedJointMaterial P₀ j «D» (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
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
        let p := (z,«D».lift t.val)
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
  let «D» := chargedRadialKeys (P₀.sheet j) (P₀.arity j)
  let T := chargedJointMaterial P₀ j «D» (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
    (fun z hz t => trace.sheet_kernel_dimension (anchors:=anchors₀) (q:=parameter) j z hz t)
  let supports := nativeRadialBodies (ordinaryBody (owner i.val)) (P₀.sheet j) (P₀.arity j)
  have cp : IsCompact supports := D₀.compact j
  let K := Metric.closedBall D₀.center (D₀.radius/2) ×ˢ («D».lift '' supports)
  have ck : IsCompact K := (isCompact_closedBall _ _).prod (cp.image «D».continuous)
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
  intro c₁ h₁ fee₁ hf₁ «D'» T' stage par h hp hs x band admission det row d ρ₀ b step k z θ₀ t S₀ p separated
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
    chargedJointMaterial_read P₀ j «D» (trace.basis_eq (anchors:=anchors₀) (q:=parameter))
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

end OriginalMixedMomentCost
end RegisteredMixedCenterPlacement
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
