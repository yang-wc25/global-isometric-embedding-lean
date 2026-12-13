import CriticalEmbedding.Feedback.JoinedSlots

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
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000
open GaussianPrimary Metric
open scoped MeasureTheory
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
section RegisteredJoinedSlot
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option maxHeartbeats 42000000
set_option maxRecDepth 18000

section RegisteredGramGrade

open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate

/-- On the very same compact set of centers and original marked sheet
all three matrix prices are uniform. No continuity of a chosen square
root is needed, since its Gram is the weighted physical contraction. -/
theorem OriginalSpatialSiteRoom.registered_selected_gram_prices
    {site : Site} {o : L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {Host : Type*}
    {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor met law body rad x)
    (j : Fin R.packet.count) {K : Set X} (compact : IsCompact K) (inside : K ⊆ R.packet.window) :
    ∃ floor price : ℝ, 0 < floor ∧ 1 ≤ price ∧ ∀ c ∈ K,
      ∀ t : body (R.packet.sheet j) (R.packet.arity j),
      let field := R.packet.original j
      let addr := (c,field.offset c + R.packet.samplingRadius • t.val)
      let pair := nativePhysicalPair R.normal.stress (R.normal.metric c) R.packet.basis
        (R.normal.row c) (fderiv ℝ R.normal.row c)
        (field.frequency addr) (field.angular.right addr) (field.angular.left addr)
      let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      floor ≤ |spectralMinus (gramCross U) (gramDet U)| ∧
        ordinaryPrimitiveGramPrice 2 U ≤ (1+price)/Real.sqrt (2*2) ∧
        ordinaryPhysicalRowPrice 2 U ≤ Real.sqrt (2*2)*price := by
  classical
  let field := R.packet.original j
  let B := body (R.packet.sheet j) (R.packet.arity j)
  let addr := fun p : X × NativeMarkSource 96 (R.packet.arity j) =>
    (p.1,field.offset p.1 + R.packet.samplingRadius • p.2)
  let D₁ := addr '' (K ×ˢ B)
  have ca : ContinuousOn addr (K ×ˢ B) := continuousOn_fst.prodMk
    ((field.offsetSmooth.continuousOn.comp continuousOn_fst (fun _ hz => inside hz.1)).add
      (continuousOn_const.smul continuousOn_snd))
  have comp : IsCompact D₁ := (compact.prod (R.compact j)).image_of_continuousOn ca
  have good : D₁ ⊆ field.angular.guard := by
    rintro _ ⟨⟨c,t⟩,⟨hc,ht⟩,rfl⟩
    exact field.inside c (inside hc) ⟨t,ht⟩
  let pair := fun p : X × NativeMarkSource 96 (R.packet.arity j) =>
    nativePhysicalPair R.normal.stress (R.normal.metric p.1) R.packet.basis
      (R.normal.row p.1) (fderiv ℝ R.normal.row p.1)
      (field.frequency p) (field.angular.right p) (field.angular.left p)
  let C := fun p => (pair p).1
  let H := field.angular.hessian
  let U := fun p => sqrtWeightedColumns (phaseImaginaryWeight (H p)) (C p)
  let G := fun p => (C p)ᴴ * phaseImaginaryWeight (H p) * C p
  have continuous : ContinuousOn G D₁ := by
    intro z hz
    have «near» := field.angular.isOpen_guard.mem_nhds (good hz)
    have entry (i : Fin n) (k : Fin 2) :
        ContDiffAt ℝ ∞ (fun p => C p i k) z := by
      let component := fun (r : Fin 2) (p : X × NativeMarkSource 96 (R.packet.arity j)) =>
        (R.packet.basis.coord i) (contractionKernelCovectorOperator R.normal.stress.toLinearMap
          (field.angular.right p r) (field.angular.left p k))
      have smooth (r : Fin 2) : ContDiffAt ℝ ∞ (component r) z :=
        (R.packet.basis.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z
          (((contractionKernelCovectorOperator R.normal.stress.toLinearMap).contDiff.contDiffAt.comp z
            ((field.angular.smoothRight r).contDiffAt «near»)).clm_apply
              ((field.angular.smoothLeft k).contDiffAt «near»))
      have read : (fun p => C p i k) = fun p =>
          (component 0 p : ℂ) + (component 1 p : ℂ)*Complex.I := by
        funext p
        simp only [C,pair,nativePhysicalPair,openedRightTable,physicalRightColumns,
          Fintype.linearCombination_apply_single,one_smul,fullShapeJetTable,fullShapeJetTableFor]
        exact (Complex.re_add_im _).symm
      rw [read]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (smooth 0)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (smooth 1)).mul contDiffAt_const)
    have sh : ContDiffAt ℝ ∞ H z := field.angular.smoothHessian.contDiffAt «near»
    have smooth : ContDiffAt ℝ ∞ G z := by
      apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro k
      simp only [G,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
      apply ContDiffAt.sum
      intro l _
      refine ContDiffAt.mul ?_ (entry l k)
      apply ContDiffAt.sum
      intro b _
      exact (Complex.conjCLE.contDiff.contDiffAt.comp z (entry b i)).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z
          (Complex.imCLM.contDiff.contDiffAt.comp z (contDiffAt_pi.mp (contDiffAt_pi.mp sh b) l)))
    exact smooth.continuousAt.continuousWithinAt
  have same (p) (hp : p ∈ D₁) : twoColumnGram (U p) = G p := by
    have data := field.angular.physical p (good hp)
    exact sqrtWeightedColumns_gram _ data.2.2.2.2.1.posSemidef (C p)
  have positive (p) (hp : p ∈ D₁) : (G p).PosDef := by
    have data := field.angular.physical p (good hp)
    have eq : phaseRowGram (pair p).1 (pair p).2 = G p :=
      phaseRowGram_eq_weighted (H p) (pair p).1 (pair p).2 data.2.2.1 data.2.2.2.1
    rw [← eq]
    exact data.2.2.2.2.2.2.1
  obtain ⟨floor,price,fp,p1,all⟩ :=
    compact_physical_gram_prices D₁ comp U G continuous same positive
  refine ⟨floor,price,fp,p1,?_⟩
  intro c hc t f point columns W
  obtain ⟨lower,upper,dual⟩ := all (addr (c,t.val)) ⟨(c,t.val),⟨hc,t.property⟩,rfl⟩
  exact ⟨lower,div_le_div_of_nonneg_right (add_le_add le_rfl dual) (Real.sqrt_nonneg _),
    mul_le_mul_of_nonneg_left upper (Real.sqrt_nonneg _)⟩


theorem registered_gram_gap_bound (W : Matrix (Fin n) (Fin 2) ℂ)
    {floor price a β η : ℝ} (fp : 0 < floor) (p1 : 1 ≤ price)
    (lower : floor ≤ |spectralMinus (gramCross W) (gramDet W)|)
    (primitive : ordinaryPrimitiveGramPrice 2 W ≤ (1+price)/Real.sqrt (2*2))
    (row : ordinaryPhysicalRowPrice 2 W ≤ Real.sqrt (2*2)*price)
    (hp : 0 < a) (small : a ≤ 1) (bp : 0 ≤ β) (ep : 0 ≤ η) :
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
    (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
      ((1+(1+price)/Real.sqrt (2*2))*(1+Real.sqrt (2*2)*price)^2*(1+(2*floor)⁻¹)) *
        a^(-(1:ℝ)*(β+η)) := by
  intro gap
  have ap := Real.rpow_pos_of_pos hp η
  have np : 0 ≤ price := zero_le_one.trans p1
  have low : 2*floor*a^η ≤ gap := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lower ap.le) (by norm_num)
  have gp : 0 < gap := lt_of_lt_of_le (by positivity) low
  have inv := inv_anti₀ (show 0 < 2*floor*a^η by positivity) low
  have amp : (a^η)⁻¹ ≤ a^(-(1:ℝ)*(β+η)) := by
    rw [← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith)
  have unit : 1 ≤ a^(-(1:ℝ)*(β+η)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small
      (show -(1:ℝ)*(β+η) ≤ 0 by linarith)
  have factor : 1+gap⁻¹ ≤ (1+(2*floor)⁻¹)*a^(-(1:ℝ)*(β+η)) := by
    rw [add_mul,one_mul]
    apply add_le_add unit
    apply inv.trans
    rw [mul_inv_rev,mul_comm ((a^η)⁻¹)]
    exact mul_le_mul_of_nonneg_left amp (by positivity)
  have nn : 0 ≤ 1+ordinaryPhysicalRowPrice 2 W := by
    unfold ordinaryPhysicalRowPrice
    positivity
  rw [mul_assoc ((1+(1+price)/Real.sqrt (2*2))*(1+Real.sqrt (2*2)*price)^2)]
  exact mul_le_mul (mul_le_mul (add_le_add le_rfl primitive)
      (pow_le_pow_left₀ nn (add_le_add le_rfl row) 2) (sq_nonneg _) (by positivity))
    factor (by positivity) (by positivity)

/-- A single coefficient for every active sheet, lattice point and
radial draw in the partition. The spectral cost is one loss unit,
not a new loss for each derivative requested from the solver. -/
theorem ReachedGaussianPartition.registered_leading_gap_price
    {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ↥part.labels, ∀ j : Fin (rooms i.val).packet.count,
      ∀ c ∈ closedBall (rooms i.val).center (part.width i.val),
      ∀ t : body (owner i.val) ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
        ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      ∀ (a b η : ℝ), 0 < a → a ≤ 1 → 0 ≤ b → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
        C*a^(-(1:ℝ)*(b+η)) := by
  classical
  have select (i : ↥part.labels) (j : Fin (rooms i.val).packet.count) :=
    (rooms i.val).registered_selected_gram_prices j
      (isCompact_closedBall (rooms i.val).center (part.width i.val))
      (fun _ hz => (rooms i.val).subset ((part.buffer i.val).2 hz).1)
  choose floor price fp p1 bound using select
  let bill := fun (i : ↥part.labels) (j : Fin (rooms i.val).packet.count) =>
    (1+(1+price i j)/Real.sqrt (2*2))*(1+Real.sqrt (2*2)*price i j)^2*(1+(2*floor i j)⁻¹)
  have nn (i : ↥part.labels) (j : Fin (rooms i.val).packet.count) : 0 ≤ bill i j := by
    have p := zero_le_one.trans (p1 i j)
    have f := fp i j
    dsimp only [bill]
    positivity
  have total (i : ↥part.labels) : 0 ≤ ∑ j, bill i j :=
    Finset.sum_nonneg fun j _ => nn i j
  refine ⟨∑ i, ∑ j, bill i j, Finset.sum_nonneg fun i _ => total i,?_⟩
  intro i j c hc t P N₁ field addr ξ β pair W a b η hp small bp ep gap
  obtain ⟨lower,primitive,row⟩ := bound i j c hc t
  have part₁ : bill i j ≤ ∑ k, bill i k :=
    Finset.single_le_sum (fun k _ => nn i k) (Finset.mem_univ j)
  have part₂ : (∑ k, bill i k) ≤ ∑ l, ∑ k, bill l k :=
    Finset.single_le_sum (fun l _ => total l) (Finset.mem_univ i)
  exact (registered_gram_gap_bound W (fp i j) (p1 i j) lower primitive row hp small bp ep).trans
    (mul_le_mul_of_nonneg_right (part₁.trans part₂) (Real.rpow_nonneg hp.le _))

#print axioms OriginalSpatialSiteRoom.registered_selected_gram_prices
#print axioms ReachedGaussianPartition.registered_leading_gap_price


/-- Read the already chosen mask, plateau and material chart at any
requested lower order on the owner ball. No new radial node or window
enters the source. The incoming width is the unsquared packet width. -/
theorem registered_cross_chart_owner_grade
    {site : Site} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
    {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
    (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
    (preferred : L → M) (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (preferred a))
    (covering : ∀ a, originalCutoffBody site.atlas preferred a ⊆ interior (site.window a))
    (phase : Key → M → ℝ) (wave : Key → ℝ) (W : Weight)
    (J₀ : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {exponent : ℝ} (band : exponent = blockExponent stage ∨ exponent = blockExponent stage + 2*par.β)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (width : 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128) ≤ part.width i.val)
    (anchor : M) (live : anchor ∈ tsupport (part.amplitude rooms i))
    (source χ : X → ℝ) (K : ℝ) (rate : ForcingSeedRate)
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨Real.sqrt (site.amplitude^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let actual := site.withMaterialPhases phase wave
    let τ := par.β+par.η
    let o := owner i.val
    let chart := site.chart o
    let P := (rooms i.val).packet
    let N₁ := (rooms i.val).normal
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let center₀ := chart anchor
    let radius := 2*(cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ)))
    let ball₀ := ball center₀ radius
    let Ω := P.window ∩ chart.target
    let G := site.reference ∘ (chart.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    PhysicalSourceRowGeometry N₁.stress site.σ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ball₀ ⊆ Z → J₀ ≤ ord → 0 < ℓ →
    ForcingJet J₀ mesh univ univ source K → ForcingJet J₀ mesh univ univ χ K →
    (∀ a, ∀ z ∈ site.obs a, actual.observedVelocityWindow W a J₀ d rate τ 0 z) →
    ∀ N ≤ J₀,
    let geom := (max 1 ((d:ℝ)/ℓ))^N
    let tab := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let unitFee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N:ℝ) *
      rate.value site.amplitude site.δ τ 0
    let Q := (2*(2:ℝ)^N)*unitFee*unitFee
    let rowFee := (2:ℝ)^N*K*(‖integerFeedbackStressRead N₁.stress‖*(Q+Q))
    ball₀ ⊆ closedBall (rooms i.val).center (part.width i.val) ∧ ball₀ ⊆ Ω ∧
    PhysicalSourceRowGeometry N₁.stress site.σ G N₁.frame str ball₀ ball₀ d d N
      cG (geom*|G₀|) (geom*|R₀*Δ| / ℓ) |R_B| (geom*|F₀|) (geom*|E₀|) ∧
    ForcingJet N d ball₀ ball₀ source K ∧ ForcingJet N d ball₀ ball₀ χ K ∧
    FullVelocityJetTable tab chart N d ball₀ ball₀ (fun _ => unitFee) ∧
    ∀ label : Key →₀ ℤ,
      let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
      ForcingJet N d ball₀ ball₀ rows.1 rowFee ∧ ForcingJet N d ball₀ ball₀ rows.2 rowFee := by
  intro mesh d actual τ o chart P N₁ cmp center₀ radius ball₀ Ω G str geo sample order pell
    src gate observed N le geom tab ka unitFee Q rowFee
  have initial : anchor ∈ tsupport (part.part i : M → ℝ) := by
    rw [← ((part.amplitude_data rooms).1 i).2.2.1]
    exact live
  have «near» : dist center₀ (rooms i.val).center < part.width i.val/2 :=
    mem_ball.mp (part.subordinate i initial).2
  let rad₀ := (2*((n:ℝ)+1))*(mesh:ℝ)
  let L₀ := cmp.choose_spec.2.choose
  have fitRoom : ball₀ ⊆ closedBall (rooms i.val).center (part.width i.val) := by
    have cost : L₀*rad₀ ≤ 4*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128) :=
      funded.2.2.1
    intro z hz
    have nearZ : dist z center₀ < 2*(L₀*rad₀) := mem_ball.mp hz
    exact mem_closedBall.mpr ((dist_triangle _ center₀ _).trans
      (by linarith only [nearZ,«near»,cost,width]))
  have roomIn : ball₀ ⊆ P.window := fun _ hz =>
    (rooms i.val).subset ((part.buffer i.val).2 (fitRoom hz)).1
  have target : ball₀ ⊆ chart.target := fun _ hz => ((part.buffer i.val).2 (fitRoom hz)).2
  have contained : ball₀ ⊆ Ω := subset_inter roomIn target
  have carry (o : L) : tsupport (site.atlas.part o) ⊆ site.window o :=
    (registered_part_carried site.atlas preferred charted o).trans ((covering o).trans interior_subset)
  have inside : ball₀ ⊆ CenteredGaussianMenu.sourceInterior site o :=
    fun _ hz => (rooms i.val).source (subset_closure ((part.buffer i.val).2 (fitRoom hz)).1)
  have he : 0 ≤ exponent := by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have small : (d:ℝ) ≤ 1 := by
    simpa only [d,Real.sqrt_one] using Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small he)
  have narrow : (d:ℝ) ≤ mesh := funded.2.2.2.2.1 exponent band
  have ratio : max 1 ((d:ℝ)/(mesh:ℝ)) = 1 := max_eq_left ((div_le_one mesh.2).mpr narrow)
  have lower {f : X → ℝ} (paid : ForcingJet J₀ mesh univ univ f K) : ForcingJet N d ball₀ ball₀ f K := by
    simpa only [ratio,one_pow,one_mul] using
      paid.change_width (v:=d) le (subset_univ ball₀) (subset_univ ball₀)
  have rows := registered_owner_folded_velocity (rate:=rate) (τ:=τ) site phase wave W carry o inside
    le (le_refl (d:ℝ)) small N₁.stress source le src observed
  simp only [ratio,one_pow,one_mul] at rows
  exact ⟨fitRoom,contained,registered_slot_geometry geo contained sample (le.trans order) pell d,
    lower src,lower gate,rows⟩

#print axioms registered_cross_chart_owner_grade

set_option maxHeartbeats 7200000 in
/-- The entire original grid ball in the owner chart lies in the
closed half-radius ball. The open ball twice that size is available
for the projection, regardless of which side contains the center. -/
theorem registered_old_projection_window :
    ∀ {site : Site} {owner : M → L}
      {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S} {Host : L → Type*}
      {law : ∀ i, Host i → ∀ k, Measure (NativeMarkSource 96 k)}
      {body : ∀ i, Host i → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ}
      (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) site (owner y) tensor met (law (owner y)) (body (owner y)) rad y)
      (part : ReachedGaussianPartition rooms) (i : ↥part.labels)
      {stage : ℕ} (par : PhysicalFeedbackParameters n stage),
    ∀ {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128) ≤ part.width i.val →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    ∀ (origins : L → X) (gridChart : L) (idx : Fin n → ℤ),
    let a := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (a^(blockExponent stage)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨Real.sqrt (a^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let w := 33*a^(blockExponent stage/2-blockExponent stage/640)/128
    let mask := physicalGridMask site.atlas site.center site.scale origins mesh gridChart idx
    let o := owner i.val
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let A := cmp.choose_spec.2.choose
    let r := A*((2*((n:ℝ)+1))*(mesh:ℝ))
    ∀ anchor ∈ tsupport mask ∩ tsupport (part.amplitude rooms i),
    let z := chart anchor
    let B := ball (nativeGridCenter (origins gridChart) mesh idx) (materialGridRadius n mesh)
    let V₀ := (site.chart gridChart).symm '' B
    let U := ball z (2*r)
    (d:ℝ) ≤ mesh ∧ (mesh:ℝ) ≤ r ∧ r ≤ 4*w ∧ 0 < r ∧
    chart '' V₀ ⊆ closedBall z r ∧ tsupport source ⊆ closedBall z r ∧
    closedBall z r ⊆ U ∧
    U ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
    U ⊆ (rooms i.val).packet.window ∩ chart.target ∧
    U ⊆ CenteredGaussianMenu.sourceInterior site o ∧
    ∀ χ : X → ℝ, tsupport χ ⊆ chart '' V₀ →
      tsupport χ ⊆ closedBall z r ∧ tsupport χ ⊆ U ∧
      ∀ c : X, c ∉ U → a^(-par.β) ≤ r/(d:ℝ) ∧
      ∀ θ : X → ℝ, tsupport θ ⊆ tsupport χ →
        ∀ y : X, c+(d:ℝ) • y ∈ tsupport θ → r/(d:ℝ) ≤ ‖y‖ := by
  classical
  intro site owner tensor met Host law body rad rooms part i stage par spectral detPrice
    funded wide carry origins gridChart idx a mesh d w mask o chart source cmp A r anchor atCell z B V₀ U
  have contact : (tsupport mask ∩ tsupport (part.amplitude rooms i)).Nonempty := ⟨anchor,atCell⟩
  obtain ⟨win,src,_,_⟩ :=
    part.registered_owner_grid_window rooms par funded carry origins gridChart idx i wide contact
  have gridHeld : tsupport mask ⊆ V₀ := by
    unfold mask
    rw [← physicalGridSourceBody_inverse_image site origins mesh gridChart idx]
    exact image_mono (physicalGridSourceBody_ball site origins mesh gridChart idx)
  have maskCell : tsupport source ⊆ chart '' tsupport mask := by
    have compact : IsCompact (chart '' tsupport mask) :=
      (isClosed_tsupport mask).isCompact.image_of_continuousOn
        (chart.continuousOn.mono (gridHeld.trans src))
    apply closure_minimal _ compact.isClosed
    intro y hy
    change source y ≠ 0 at hy
    by_cases inside : y ∈ chart.target
    · refine ⟨chart.symm y,subset_tsupport mask ?_,chart.right_inv inside⟩
      simpa only [source,Set.indicator_of_mem inside,Function.comp_apply] using hy
    exact (hy (Set.indicator_of_notMem inside (mask ∘ (chart.symm : X → M)))).elim
  have initial : anchor ∈ tsupport (part.part i : M → ℝ) := by
    rw [← ((part.amplitude_data rooms).1 i).2.2.1]
    exact atCell.2
  have nearZ : dist z (rooms i.val).center < part.width i.val/2 :=
    mem_ball.mp (part.subordinate i initial).2
  let rad₀ := (2*((n:ℝ)+1))*(mesh:ℝ)
  have one : 1 ≤ A := cmp.choose_spec.2.choose_spec.1
  have rp : 0 < r := by
    have lo := zero_lt_one.trans one
    have hi := mesh.2
    unfold r
    positivity
  have limited {s : ℝ} (hs : s ≤ rad₀) : (site.scale:ℝ)*s ≤ cmp.choose :=
    (mul_le_mul_of_nonneg_left hs site.scale.2.le).trans
      ((mul_le_of_le_one_left (show 0 ≤ rad₀ by have hm := mesh.2; unfold rad₀; positivity)
        site.smallScale).trans funded.2.1)
  have oldGrid : chart '' V₀ ⊆ closedBall z r := by
    rintro _ ⟨y,hy,rfl⟩
    have leg : RegisteredMeshLeg site rad₀ anchor y :=
      registered_harmonic_grid_leg site carry origins mesh gridChart idx funded.2.2.2.1
        ⟨anchor,atCell.1⟩ anchor
        ((image_mono (ball_subset_closedBall.trans subset_union_right)) (gridHeld atCell.1)) y
        ((image_mono (ball_subset_closedBall.trans subset_union_right)) hy)
    apply mem_closedBall.mpr
    change dist (chart y) (chart anchor) ≤ r
    rcases leg with eq | ⟨q,x,hx,ys,ps,dx,dy⟩
    · rw [eq,dist_self]; exact rp.le
    have shift := (cmp.choose_spec.2.choose_spec.2 site.center site.scale q o anchor x y
      (win (gridHeld atCell.1)) hx ys ps (limited dx) (limited dy)).2
    exact shift.trans (mul_le_mul_of_nonneg_left dy (zero_le_one.trans one))
  have allHeld : chart '' tsupport mask ⊆ closedBall z r := (image_mono gridHeld).trans oldGrid
  have held : tsupport source ⊆ closedBall z r := maskCell.trans allHeld
  have narrow : (d:ℝ) ≤ mesh := funded.2.2.2.2.1 _ (Or.inr rfl)
  have reach : (mesh:ℝ) ≤ r := by
    have lower : 1 ≤ 2*((n:ℝ)+1) := by linarith only [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact (le_mul_of_one_le_left mesh.property.le lower).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans lower) mesh.property.le) one)
  have cap : r ≤ 4*w := funded.2.2.1
  have openRoom : closedBall z r ⊆ U := closedBall_subset_ball (by linarith only [rp])
  have fits : U ⊆ closedBall (rooms i.val).center (part.width i.val) := by
    intro y hy
    have small : dist y z < 2*r := mem_ball.mp hy
    have ample : 16*w ≤ part.width i.val := wide
    exact mem_closedBall.mpr ((dist_triangle _ z _).trans
      (by linarith only [small,nearZ,ample,cap]))
  refine ⟨narrow,reach,cap,rp,oldGrid,held,openRoom,fits,
    fun _ hy => ⟨(rooms i.val).subset ((part.buffer i.val).2 (fits hy)).1,
      ((part.buffer i.val).2 (fits hy)).2⟩,
    fun _ hy => (rooms i.val).source (subset_closure ((part.buffer i.val).2 (fits hy)).1),?_⟩
  intro χ gateOpen
  have core : tsupport χ ⊆ closedBall z r := gateOpen.trans oldGrid
  refine ⟨core,core.trans openRoom,?_⟩
  intro c outside
  have ratio : (d:ℝ) = (mesh:ℝ)*a^par.β := by
    change Real.sqrt (a^(blockExponent stage+2*par.β)) =
      Real.sqrt (a^(blockExponent stage))*a^par.β
    have hp : 0 < a := site.positive
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    congr 1
    ring
  have away := registered_old_cell_far_offsets core outside site.positive reach ratio.le
  exact ⟨away.1,fun θ sub y hy => away.2 y (sub hy)⟩

#print axioms registered_old_projection_window

end RegisteredGramGrade
end RegisteredJoinedSlot
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
