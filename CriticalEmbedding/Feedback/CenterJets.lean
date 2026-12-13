import CriticalEmbedding.Feedback.QuarterGauge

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
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section GaugeCubatureResolve
section GaugeFeedbackRows
open GlobalEmbedding.Paper.SymmetricSquareNorms
section GaugeNodeBudget

section RegisteredCenterJets
open Installation.FirstJetClass

/-- A fixed test vector dual to the first coordinate of the angular
chart recovers the slope-weighted right column, without division by
the installed slope. -/
def registeredRightJetPrice (n J : ℕ) (B H A : ℝ) : ℝ :=
  let P := (2:ℝ)^J*(‖(innerSL ℝ : CriticalEmbedding.E (criticalDim n) →L[ℝ]
    StrongDual ℝ (CriticalEmbedding.E (criticalDim n)))‖*A)*(B*H)
  |(2:ℝ)| * P + (2:ℝ)^J*(B*P)*A

private theorem registered_jet_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {w : Pos} {O : Set X} (op : IsOpen O)
    {f : X → X →L[ℝ] V} {H B : ℝ} (paid : ForcingJet J w O O f H)
    (q : X) (bound : ‖q‖ ≤ B) :
    ForcingJet J w O O (fun z => f z q) (B*H) := by
  let ev : (X →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V q
  have cap : ‖ev‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg q).trans bound)
    intro T
    rw [mul_comm]
    exact (T.le_opNorm q).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  exact (ForcingJet.linear op Subset.rfl ev paid).increase
    (mul_le_mul_of_nonneg_right cap paid.budget.2.1)

theorem registered_weighted_right_jet
    {J : ℕ} {w : Pos} {O : Set X} (op : IsOpen O)
    {H : X → X →L[ℝ] X →L[ℝ] Y} {N : X → Y} {ξ b : X → StrongDual ℝ X}
    {B L A : ℝ} (hess : ForcingJet J w O O H L)
    (ground : ForcingJet J w O O N A) (freq : ForcingJet J w O O ξ A)
    (q : X) (bound : ‖q‖ ≤ B) (test : ∀ z ∈ O, ξ z q = 1)
    (pair : ∀ z ∈ O, ∀ u v : X, inner ℝ (H z u v) (N z) =
      (1/2:ℝ)*(ξ z u*b z v + ξ z v*b z u)) :
    ForcingJet J w O O b (registeredRightJetPrice n J B L A) := by
  let dual : Y →L[ℝ] StrongDual ℝ Y := innerSL ℝ
  have price := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.compL ℝ X Y ℝ)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) (ForcingJet.linear op Subset.rfl dual ground)
    (registered_jet_apply op hess q bound)
  have twice := ForcingJet.scale op Subset.rfl 2 price
  have extra := ForcingJet.product op Subset.rfl (registered_jet_apply op price q bound) freq
  apply ForcingJet.congr op Subset.rfl (ForcingJet.sub op Subset.rfl twice extra)
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  change b z v = 2*inner ℝ (N z) (H z q v) - inner ℝ (N z) (H z q q)*ξ z v
  have swap (x : Y) : inner ℝ (N z) x = inner ℝ x (N z) := real_inner_comm _ _
  rw [swap,swap,pair z hz,pair z hz,test z hz]
  ring

/-- Choose a single constant before seeing any site, sheet or width. -/
theorem registered_center_lift_price (n J : ℕ) (weight α A : ℝ) (ha : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (O : Set (CriticalEmbedding.E n)), IsOpen O →
      ∀ (w : Pos) (T : CriticalEmbedding.E n → CriticalEmbedding.E n →L[ℝ]
        CriticalEmbedding.E (criticalDim n)) (b : CriticalEmbedding.E n → StrongDual ℝ (CriticalEmbedding.E n)),
      (∀ z ∈ O, T z ∈ firstJets weight α) →
      ForcingJet J w O O T (max 1 weight) → ForcingJet J w O O b A →
      ForcingJet J w O O (fun z => dualTangentLift (T z) (b z)) C := by
  obtain ⟨C,nn,buy⟩ := exists_dualTangentLift_field_jet_bound
    («D»:=CriticalEmbedding.E n) («X»:=CriticalEmbedding.E n) («Y»:=CriticalEmbedding.E (criticalDim n))
    weight α (max 1 weight) (max 0 A) ha (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _) J
  refine ⟨C,nn,?_⟩
  intro O op w T b floor ht hb
  obtain ⟨smooth,price⟩ := buy O op T b ht.smooth hb.smooth floor w w.property
    ht.budget.2.2 (hb.increase (le_max_right 0 A)).budget.2.2
  exact ⟨smooth,smooth.of_le (by simp),nn,price⟩

#print axioms registered_weighted_right_jet
#print axioms registered_center_lift_price

section
open Installation.PolarGap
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

set_option maxHeartbeats 8000000 in
theorem RegisteredFailedStage.registered_center_jets_with_prices
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (J : ℕ) (order : J+1 ≤ orderCap) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ i (O : Set X), IsOpen O → O ⊆ (site.chart i).target → O ⊆ site.obs i →
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
    (∀ z ∈ O, T z ∈ firstJets weightL α) ∧
      ForcingJet J w O O T (max 1 weightL) ∧
      ForcingJet J w O O ((site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F) (max 1 weightL) := by
  intro site w i O op sub seen F T
  let G := (site.scale:ℝ)⁻¹ • F
  have targets : (site.chart i) ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have reg : ContDiffOn ℝ ∞ F O :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas targets)).contDiffOn.mono sub
  have regular : ContDiffOn ℝ ∞ G O := reg.const_smul _
  have dr := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have windows := failed.standard.feedback_windows exp P (C:=1) (x:=blockExponent failed.stage)
    (Δ:=failed.state.amplitude^P.detLoss) one_pos (by rw [one_mul]) (Or.inl rfl)
  have equal : EqOn T (fderiv ℝ G) O := by
    intro z hz
    exact (((reg.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul
      (site.scale:ℝ)⁻¹).fderiv.symm
  have equal₂ : EqOn ((site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F) (ShapeResponse.rawHessian G) O := by
    intro z hz
    have eq : fderiv ℝ T z = fderiv ℝ (fderiv ℝ G) z :=
      (equal.eventuallyEq_of_mem (op.mem_nhds hz)).fderiv_eq
    exact (((dr.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul
      (site.scale:ℝ)⁻¹).fderiv.symm.trans eq
  have one : (w:ℝ) ≤ 1 := windows.2.2.1.trans windows.2.2.2.1
  have atPoint (z : X) (hz : z ∈ O) :=
    registered_radial_reference_jets G O op regular z hz J _ order weightL _ w one windows.2.2.1
      (source.global_comparison_jets small i z (seen hz)).2.1
      (source.global_comparison_jets small i z (seen hz)).2.2
  have rg := regular.fderiv_of_isOpen op (m:=∞) (by simp)
  have rh := rg.fderiv_of_isOpen op (m:=∞) (by simp)
  have nn : 0 ≤ max 1 weightL := zero_le_one.trans (le_max_left _ _)
  refine ⟨fun z hz => RegisteredFailedStage.radial_slow_floor_with_prices (aux:=aux) failed smooth hμ hμ₁ P geometry
    phase₀ wave₀ source i z (seen hz),ForcingJet.congr op Subset.rfl ?_ equal,
    ForcingJet.congr op Subset.rfl ?_ equal₂⟩
  · exact ⟨rg,rg.of_le (by simp),nn,fun k hk z hz =>
      (atPoint z hz).1.budget.2.2 k (Nat.le_succ_of_le hk) z (mem_singleton z)⟩
  · exact ⟨rh,rh.of_le (by simp),nn,fun k hk z hz =>
      (atPoint z hz).2.budget.2.2 k hk z (mem_singleton z)⟩

set_option maxHeartbeats 8000000 in
theorem RegisteredFailedStage.registered_center_jets_at_order
    {weightL α : ℝ} {orderCap : ℕ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (J : ℕ) (order : J+1 ≤ orderCap) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ i (O : Set X), IsOpen O → O ⊆ (site.chart i).target → O ⊆ site.obs i →
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
    (∀ z ∈ O, T z ∈ firstJets weightL α) ∧
      ForcingJet J w O O T (max 1 weightL) ∧
      ForcingJet J w O O ((site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F) (max 1 weightL) := by
  exact RegisteredFailedStage.registered_center_jets_with_prices (aux:=chosen.block) failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source J order

set_option maxHeartbeats 8000000 in
theorem RegisteredFailedStage.registered_center_jets
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    (J : ℕ) (order : J+1 ≤ quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
      (nativeGridFeedbackDepth n failed.stage)) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ i (O : Set X), IsOpen O → O ⊆ (site.chart i).target → O ⊆ site.obs i →
    let F := site.reference ∘ ((site.chart i).symm : X → M)
    let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
    (∀ z ∈ O, T z ∈ firstJets weightL α) ∧
      ForcingJet J w O O T (max 1 weightL) ∧
      ForcingJet J w O O ((site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F) (max 1 weightL) := by
  exact RegisteredFailedStage.registered_center_jets_at_order failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source J order

#print axioms RegisteredFailedStage.registered_center_jets
end

private theorem registered_fixed_key_jet {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : A × (ℝ × X) → V) (reg : ContDiff ℝ ∞ f) (a : A) (z : X) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun t : X => f (a,(0,t))) z‖ ≤ ‖iteratedFDeriv ℝ k f (a,(0,z))‖ := by
  let L := (ContinuousLinearMap.inr ℝ A (ℝ × X)).comp (ContinuousLinearMap.inr ℝ ℝ X)
  let g := fun p : A × (ℝ × X) => f ((a,(0,(0:X)))+p)
  have sm : ContDiff ℝ ∞ g := reg.comp (contDiff_const.add contDiff_id)
  have eq : (fun t : X => f (a,(0,t))) = g ∘ L := by funext t; simp [g,L]
  have tr : iteratedFDeriv ℝ k g (L z) = iteratedFDeriv ℝ k f (a,(0,z)) := by
    simpa [g,L] using iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) k (a,(0,(0:X))) (L z)
  rw [eq,L.iteratedFDeriv_comp_right sm z (by simp : (k:ℕ∞ω)≤∞),tr]
  apply ((iteratedFDeriv ℝ k f (a,(0,z))).norm_compContinuousLinearMap_le (fun _ : Fin k => L)).trans
  have normL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => by simp [L])
  have prodL : (∏ _i : Fin k, ‖L‖) ≤ 1 := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (show ‖L‖^k ≤ 1 from pow_le_one₀ (norm_nonneg L) normL)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left prodL (norm_nonneg (iteratedFDeriv ℝ k f (a,(0,z))))

private theorem registered_center_pair_jet {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : ℕ} {d : Pos} {O : Set X} {fee : ℝ} {f : X → V × W}
    (op : IsOpen O) (paid : ForcingJet J d O O f fee) :
    ForcingJet J d O O (fun z => (f z).1) fee ∧ ForcingJet J d O O (fun z => (f z).2) fee := by
  have a : ‖ContinuousLinearMap.fst ℝ V W‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _
  have b : ‖ContinuousLinearMap.snd ℝ V W‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _
  exact ⟨(ForcingJet.linear op Subset.rfl (ContinuousLinearMap.fst ℝ V W) paid).increase (mul_le_of_le_one_left paid.budget.2.1 a),
    (ForcingJet.linear op Subset.rfl (ContinuousLinearMap.snd ℝ V W) paid).increase (mul_le_of_le_one_left paid.budget.2.1 b)⟩

set_option maxHeartbeats 8000000 in
theorem ReachedGaussianPartition.registered_center_tuple_jet
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (θ : (R i.val).packet.commonBody)
    {J N : ℕ} {w v : Pos} {fee : ℝ} (grade : J ≤ N) (small : (w:ℝ) ≤ v)
    (joint : ∀ K ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice N v K fee) :
    let P := (R i.val).packet
    let O := (E₀.equation R i).domain
    let field := P.original a
    ForcingJet J w O O (fun z => field.gaussianParameters z (P.samplingRadius • (P.key a θ).val)) fee := by
  classical
  intro P O field
  let Θ := (l:Fin P.count) → NativeMarkSource 96 (P.arity l)
  let B : Set Θ := P.commonBody
  let π₀ : Θ →L[ℝ] NativeMarkSource 96 (P.arity a) := ContinuousLinearMap.proj a
  have compact : IsCompact B := materialProductBody_compact P.arity
    (fun l => body (owner i.val) (P.sheet l) (P.arity l)) (R i.val).compact
  let V := fun z => field.gaussianParameters z (P.samplingRadius • (P.key a θ).val)
  have atPoint (z : X) (hz : z ∈ O) :
      ContDiffAt ℝ ∞ V z ∧ ∀ k ≤ J, (w:ℝ)^k * ‖iteratedFDeriv ℝ k V z‖ ≤ fee := by
    have sub : {z} ⊆ P.window := singleton_subset_iff.mpr ((R i.val).subset hz)
    obtain ⟨raw,smooth,germ,_⟩ := P.joint_polynomial_mark a π₀ B compact
      (fun l hl => hl a (mem_univ a)) {z} isCompact_singleton sub
    let coeff := fun u : Θ × (ℝ × X) => repeatGroundCoefficient 1 (raw u)
    let values := fun u : Θ × (ℝ × X) => let m := coeff u
      (m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))
    have reg : ContDiff ℝ ∞ values := smooth.frequency.prodMk (smooth.damping.prodMk
      (smooth.chirp.prodMk ((smooth.realCoeff 0).prodMk (smooth.imagCoeff 0))))
    have price := joint {z} sub a 1 coeff (fun t ht y hy d => by
      filter_upwards [germ t ht y hy d] with u hu
      exact congrArg (repeatGroundCoefficient 1) hu) 0
    let incl := fun y : X => (θ.val,((0:ℝ),y))
    have si : ContDiff ℝ ∞ incl := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    have eq : V =ᶠ[𝓝 z] values ∘ incl := by
      filter_upwards [((si.continuous.continuousAt (x:=z)).eventually (germ θ.val θ.property z (mem_singleton _) 0))] with y hy
      dsimp only [values,Function.comp_apply,coeff]
      rw [hy]
      exact (P.sheetPolynomial_parameters a y (P.samplingRadius • (P.key a θ).val) 0).symm
    refine ⟨(reg.comp si).contDiffAt.congr_of_eventuallyEq eq,?_⟩
    intro k hk
    rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (mul_le_mul (pow_le_pow_left₀ w.property.le small k)
      (registered_fixed_key_jet values reg θ.val z k) (norm_nonneg _) (pow_nonneg v.property.le _)).trans
        (price.2 k (hk.trans grade) (incl z) ⟨θ.property,mem_singleton z⟩)
  have op := (E₀.equation R i).openDomain
  have nn : 0 ≤ fee := by
    let raw := fun u : Θ × (ℝ × X) => repeatGroundCoefficient 1
      (P.sheetPolynomial a 1 (u.2.2,field.offset u.2.2+P.samplingRadius • u.1 a) u.2.1)
    exact (joint ∅ (empty_subset _) a 1 raw (fun _ _ _ _ _ => Filter.EventuallyEq.rfl) 0).1
  have sm : ContDiffOn ℝ ∞ V O := fun z hz => (atPoint z hz).1.contDiffWithinAt
  have paid : ForcingJet J w O O V fee := ⟨sm,sm.of_le (by simp),nn,fun k hk z hz => (atPoint z hz).2 k hk⟩
  exact paid

set_option maxHeartbeats 8000000 in
theorem ReachedGaussianPartition.registered_center_ground_jets
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (θ : (R i.val).packet.commonBody)
    {J N : ℕ} {w v : Pos} {fee : ℝ} (grade : J ≤ N) (small : (w:ℝ) ≤ v)
    (joint : ∀ K ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice N v K fee) :
    let P := (R i.val).packet
    let O := (E₀.equation R i).domain
    let field := P.original a
    let p := fun z => (z,field.offset z + P.samplingRadius • (P.key a θ).val)
    ForcingJet J w O O (fun z => field.frequency (p z)) fee ∧
    ∀ k, ForcingJet J w O O (fun z => field.angular.realGround k (p z)) fee := by
  intro P O field p
  have op := (E₀.equation R i).openDomain
  have paid := E₀.registered_center_tuple_jet R i a θ grade small joint
  obtain ⟨freq,tail⟩ := registered_center_pair_jet op paid
  have pair := registered_center_pair_jet op
    (registered_center_pair_jet op (registered_center_pair_jet op tail).2).2
  refine ⟨freq,?_⟩
  intro k
  fin_cases k
  · exact pair.1
  · exact pair.2

#print axioms ReachedGaussianPartition.registered_center_ground_jets

set_option maxHeartbeats 16000000 in
/-- Both tangent lifts use the same normalized reference differential.
The slope on the right column cancels before any differentiations. -/
theorem registered_center_columns (J : ℕ) (weightL α B fee : ℝ) (ha : 0 < α) :
    let W := max 1 weightL
    let C := registeredRightJetPrice n J B W fee
    ∃ D₀ D₁ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
    ∀ {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {rad : ℝ}
      {hosts : L → Type*} {law : ∀ i, hosts i → ∀ k, Measure (NativeMarkSource 96 k)}
      {bodies : ∀ i, hosts i → ∀ k, Set (NativeMarkSource 96 k)}
      (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=hosts (owner x)) site (owner x) tensor metric
        (law (owner x)) (bodies (owner x)) rad x) (E₀ : ReachedGaussianPartition R)
      (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (θ : (R i.val).packet.commonBody)
      (N : ℕ) (v w : Pos), J ≤ N → (w:ℝ) ≤ v →
      (∀ K ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice N v K fee) →
      let P := (R i.val).packet
      let O := (E₀.equation R i).domain
      let field := P.original a
      let p := fun z => (z,field.offset z + P.samplingRadius • (P.key a θ).val)
      let ξ := fun z => field.frequency (p z)
      let b := fun k z => field.angular.right (p z) k
      let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
      let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
      (∃ q : X, ‖q‖ ≤ B ∧ ∀ z ∈ O, ξ z q = 1) →
      (∀ z ∈ O, T z ∈ firstJets weightL α) →
      ForcingJet J w O O T W →
      ForcingJet J w O O ((site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F) W →
      ForcingJet J w O O ξ fee ∧
      ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) D₀ ∧
      ∀ k, ForcingJet J w O O (site.slope • b k) C ∧
        ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) D₁ := by
  intro W C
  obtain ⟨D₀,h₀,freq⟩ := registered_center_lift_price n J weightL α fee ha
  obtain ⟨D₁,h₁,lift⟩ := registered_center_lift_price n J weightL α C ha
  refine ⟨D₀,D₁,h₀,h₁,?_⟩
  intro site owner rad hosts law bodies R E₀ i a θ N v w grade within joint P O field p ξ b F T normal floor tangent hess
  obtain ⟨q,bound,test⟩ := normal
  have op := (E₀.equation R i).openDomain
  obtain ⟨phase,ground⟩ := E₀.registered_center_ground_jets R i a θ grade within joint
  refine ⟨phase,freq O op w T ξ floor tangent phase,?_⟩
  intro k
  have paid : ForcingJet J w O O (site.slope • b k) C := by
    refine registered_weighted_right_jet op hess (ground k) phase q bound test ?_
    intro z hz u t
    let G := field.angular.realGround k (p z)
    have pair := field.angular.realGround_hessian_pairing k
      (field.inside z ((R i.val).subset hz) (P.key a θ)) u t
    change ((site.scale:ℝ)*site.slope)⁻¹ * inner ℝ (ShapeResponse.rawHessian F z u t) G =
      (1/2:ℝ)*(ξ z u*b k z t + ξ z t*b k z u) at pair
    change inner ℝ ((site.scale:ℝ)⁻¹ • ShapeResponse.rawHessian F z u t) G =
      (1/2:ℝ)*(ξ z u*(site.slope*b k z t)+ξ z t*(site.slope*b k z u))
    rw [real_inner_smul_left]
    calc
      _ = site.slope * (((site.scale:ℝ)*site.slope)⁻¹ * inner ℝ (ShapeResponse.rawHessian F z u t) G) :=
        by field_simp [site.slope_ne,site.scale.property.ne']
      _ = _ := by rw [pair]; ring
  refine ⟨paid,ForcingJet.congr op Subset.rfl (lift O op w T _ floor tangent paid) ?_⟩
  intro z _
  change site.slope • dualTangentLift (T z) (b k z) = dualTangentLift (T z) (site.slope • b k z)
  unfold dualTangentLift
  rw [map_smul,map_smul]

#print axioms registered_center_columns
/-- Move the physical slope into the covector before differentiation. -/
theorem registered_gauge_slope_rebalance (ξ b : StrongDual ℝ X) (C U : Y) (μ : ℝ) :
    registeredGaugeSlope ξ b C (μ • U) = registeredGaugeSlope ξ (μ • b) C U := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [registeredGaugeSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul,smul_smul,mul_comm (b v) μ]

def registeredGaugeSlopePrice (J : ℕ) (fee right lift₀ lift₁ : ℝ) : ℝ :=
  |(1/2:ℝ)| * ((2:ℝ)^J*fee*lift₁+(2:ℝ)^J*right*lift₀)

theorem registered_center_slope_jet {J : ℕ} {w : Pos} {O : Set X} (op : IsOpen O)
    {ξ b : X → StrongDual ℝ X} {C U : X → Y} {μ fee right lift₀ lift₁ : ℝ}
    (freq : ForcingJet J w O O ξ fee) (col : ForcingJet J w O O (μ • b) right)
    (tangent : ForcingJet J w O O U lift₀) (corr : ForcingJet J w O O C lift₁) :
    ForcingJet J w O O (fun z => registeredGaugeSlope (ξ z) (b z) (C z) (μ • U z))
      (registeredGaugeSlopePrice J fee right lift₀ lift₁) := by
  let prod := ContinuousLinearMap.smulRightL ℝ X Y
  have short : ‖prod‖ ≤ 1 := ContinuousLinearMap.norm_smulRightL_le
  have fstRow := ForcingJet.bilinear op Subset.rfl prod short freq corr
  have sndRow := ForcingJet.bilinear op Subset.rfl prod short col tangent
  refine ForcingJet.congr op Subset.rfl (ForcingJet.scale op Subset.rfl (1/2:ℝ)
    (ForcingJet.add op Subset.rfl fstRow sndRow)) ?_
  intro z _
  exact registered_gauge_slope_rebalance _ _ _ _ _

private theorem registered_center_pack {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : ℕ} {w : Pos} {O : Set X} {f : X → V} {g : X → W} {A B : ℝ}
    (op : IsOpen O) (hf : ForcingJet J w O O f A) (hg : ForcingJet J w O O g B) :
    ForcingJet J w O O (fun z => (f z,g z)) (max A B) := by
  have smooth := hf.smooth.prodMk hg.smooth
  exact ⟨smooth,smooth.of_le (by simp),weighted_jet_pair f g op hf.smooth hg.smooth Subset.rfl w J
    hf.budget.2 hg.budget.2⟩

abbrev RegisteredCenterParameters (n : ℕ) :=
  ℝ × StrongDual ℝ (CriticalEmbedding.E n) × ChartForm (CriticalEmbedding.E n) ×
    ChartForm (CriticalEmbedding.E n) × CriticalEmbedding.E (criticalDim n) ×
    CriticalEmbedding.E (criticalDim n) × (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E (criticalDim n)) ×
    (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E (criticalDim n))

def ReachedGaussianPartition.registeredCenterParameters
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (θ : (R i.val).packet.commonBody)
    (d : ℝ) (z : X) : RegisteredCenterParameters n :=
  let P := (R i.val).packet
  let field := P.original a
  let shift := P.samplingRadius • (P.key a θ).val
  let pt := (z,field.offset z + shift)
  let g := field.gaussianParameters z shift
  let ξ := field.frequency pt
  let b := field.angular.right pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let C := fun k => lift (b k)
  let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
  let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
  (d, ξ, g.2.1, g.2.2.1, C 0, C 1, L₀, L₁)

def registeredCenterParameterPrice (J : ℕ) (fee right lift₀ lift₁ : ℝ) : ℝ :=
  let slope := registeredGaugeSlopePrice J fee right lift₀ lift₁
  max 1 (max fee (max fee (max fee (max lift₁ (max lift₁ (max slope slope))))))

set_option maxHeartbeats 14000000 in
theorem ReachedGaussianPartition.registered_center_parameters
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (θ : (R i.val).packet.commonBody)
    {J N : ℕ} {w v : Pos} {fee right lift₀ lift₁ : ℝ}
    (grade : J ≤ N) (small : (w:ℝ) ≤ v)
    (joint : ∀ K ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice N v K fee) :
    let P := (R i.val).packet
    let O := (E₀.equation R i).domain
    let field := P.original a
    let p := fun z => (z,field.offset z + P.samplingRadius • (P.key a θ).val)
    let ξ := fun z => field.frequency (p z)
    let b := fun k z => field.angular.right (p z) k
    let F := site.reference ∘ ((site.chart (owner i.val)).symm : X → M)
    let T := (site.scale:ℝ)⁻¹ • fderiv ℝ F
    (ForcingJet J w O O ξ fee ∧
      ForcingJet J w O O (fun z => dualTangentLift (T z) (ξ z)) lift₀ ∧
      ∀ k, ForcingJet J w O O (site.slope • b k) right ∧
        ForcingJet J w O O (fun z => registeredSlowColumn (site:=site) (owner i.val) z (b k z)) lift₁) →
    ∀ d : ℝ, |d| ≤ 1 →
      ForcingJet J w O O (E₀.registeredCenterParameters R i a θ d)
        (registeredCenterParameterPrice J fee right lift₀ lift₁) := by
  intro P O field p ξ b F T input d hd
  obtain ⟨freq,tangent,columns⟩ := input
  have op := (E₀.equation R i).openDomain
  have data := E₀.registered_center_tuple_jet R i a θ grade small joint
  have innerPair := (registered_center_pair_jet op data).2
  obtain ⟨damping,other⟩ := registered_center_pair_jet op innerPair
  have chirp := (registered_center_pair_jet op other).1
  have slope (k : Fin 2) := registered_center_slope_jet op freq (columns k).1 tangent (columns k).2
  have width : ForcingJet J w O O (fun _ : X => d) 1 := (ForcingJet.const d).increase hd
  exact registered_center_pack op width (registered_center_pack op freq
    (registered_center_pack op damping (registered_center_pack op chirp
      (registered_center_pack op (columns 0).2 (registered_center_pack op (columns 1).2
        (registered_center_pack op (slope 0) (slope 1)))))))

#print axioms registered_center_slope_jet
#print axioms ReachedGaussianPartition.registered_center_parameters

section RegisteredScaledKernel
open Installation.NativeAccelerationJets

theorem registered_physical_cut_bound (n J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ≤ J, ∀ x, ‖iteratedFDeriv ℝ k (physicalGroundCutoff n) x‖ ≤ K := by
  let c : ContDiffBump (0 : CriticalEmbedding.E n) := ⟨1,2,one_pos,by norm_num⟩
  have bounded (k : Fin (J+1)) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ x, ‖iteratedFDeriv ℝ k.val (physicalGroundCutoff n) x‖ ≤ K := by
    let f := iteratedFDeriv ℝ k.val (physicalGroundCutoff n)
    have smooth : Continuous f := c.contDiff.continuous_iteratedFDeriv (by simp)
    have compact : HasCompactSupport f := c.hasCompactSupport.iteratedFDeriv (𝕜:=ℝ) k.val
    obtain ⟨K,price⟩ := (compact.isCompact_range smooth).bddAbove_image continuous_norm.continuousOn
    exact ⟨max K 0,le_max_right _ _,fun x => (price ⟨f x,⟨x,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩
  choose K nn paid using bounded
  refine ⟨∑ k, K k,Finset.sum_nonneg (fun k _ => nn k),?_⟩
  intro k hk x
  let l : Fin (J+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact (paid l x).trans (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ l))

def ReachedGaussianPartition.registeredKernelMask
    (i : ↥E₀.labels) (d : Pos) (τ : ℝ) (z y : X) : ℝ :=
  materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i) (z+(d:ℝ) • y) *
    (R i.val).ground.cut (τ • y)

private theorem registered_affine_budget {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {A : ℝ} {f : X → V} (reg : ContDiff ℝ ∞ f)
    (p : X) (T : X × X →L[ℝ] X) (bound : ‖T‖ ≤ 2)
    (nn : 0 ≤ A) (cap : ∀ j ≤ J, ‖iteratedFDeriv ℝ j f p‖ ≤ A) :
    JetBudget J ⟨1,one_pos⟩ univ {0} (fun t => f (p+T t)) (A*2^J) := by
  have sm : ContDiff ℝ ∞ (fun t => f (p+T t)) := reg.comp (contDiff_const.add T.contDiff)
  refine ⟨sm.contDiffOn.of_le (by simp),by positivity,?_⟩
  intro k hk t ht
  obtain rfl := mem_singleton_iff.mp ht
  have hit := charged_affine_jet_le (f:=f) p T 0 k reg.contDiffAt
  rw [map_zero,add_zero] at hit
  change (1:ℝ)^k * _ ≤ _
  rw [one_pow,one_mul]
  exact hit.trans (mul_le_mul (cap k hk) ((pow_le_pow_left₀ (norm_nonneg _) bound k).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)) (by positivity) nn)

def registeredKernelMaskPrice (J : ℕ) (A K : ℝ) : ℝ :=
  (2:ℝ)^J*(A*2^J)*(K*2^J)

set_option maxHeartbeats 6000000 in
theorem ReachedGaussianPartition.registered_scaled_mask
    (i : ↥E₀.labels) (J : ℕ) (d w v : Pos) (fine : (d:ℝ) ≤ w) (coarse : (w:ℝ) ≤ v)
    (bumps : E₀.PhysicalBumps R v) (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    {K τ : ℝ} (nn : 0 ≤ K) (price : ∀ k ≤ J, ∀ x, ‖iteratedFDeriv ℝ k (physicalGroundCutoff n) x‖ ≤ K)
    (width : τ ∈ Icc (0:ℝ) 1) (z y : X) :
    let f := fun t : X × X => E₀.registeredKernelMask R i d τ (z+(w:ℝ) • t.1) (y+t.2)
    let A := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ J
    ContDiff ℝ ∞ f ∧ JetBudget J ⟨1,one_pos⟩ univ {0} f (registeredKernelMaskPrice J A K) := by
  intro f A
  let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
  let base := z+(d:ℝ) • y
  let M₀ := fun x : X => mask (base+(v:ℝ) • x)
  let T := ((w:ℝ)/(v:ℝ)) • ContinuousLinearMap.fst ℝ X X +
    ((d:ℝ)/(v:ℝ)) • ContinuousLinearMap.snd ℝ X X
  let U := τ • ContinuousLinearMap.snd ℝ X X
  have small (x : X × X) : ‖x.1‖ ≤ ‖x‖ ∧ ‖x.2‖ ≤ ‖x‖ := by
    rw [Prod.norm_def]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have scale (u : Pos) (hu : (u:ℝ) ≤ v) (x : X) : ‖((u:ℝ)/(v:ℝ)) • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos u.property v.property)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one v.property).mpr hu)
  have tBound : ‖T‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add ((scale w coarse x.1).trans (small x).1)
      ((scale d (fine.trans coarse) x.2).trans (small x).2))
  have uBound : ‖U‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖τ • x.2‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg width.1]
    exact mul_le_mul (width.2.trans (by norm_num)) (small x).2 (norm_nonneg _) (by norm_num)
  have paid : ForcingJet J ⟨1,one_pos⟩ univ univ M₀ A :=
    E₀.charged_offset_mask_price R i J v v le_rfl bumps site.smallScale base univ
  have sm : ContDiff ℝ ∞ M₀ := contDiffOn_univ.mp paid.smooth
  have sg : ContDiff ℝ ∞ (physicalGroundCutoff n) :=
    (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:X)).contDiff
  have left := registered_affine_budget (J:=J) sm 0 T tBound paid.budget.2.1
    (fun k hk => by
      have cap := paid.budget.2.2 k hk 0 (mem_univ _)
      change (1:ℝ)^k * _ ≤ _ at cap
      rwa [one_pow,one_mul] at cap)
  have right := registered_affine_budget (J:=J) sg (τ • y) U uBound nn (fun k hk => price k hk _)
  have eq : f = fun t => M₀ (0+T t) * physicalGroundCutoff n (τ • y+U t) := by
    funext t
    change mask (z+(w:ℝ) • t.1+(d:ℝ) • (y+t.2)) * (R i.val).ground.cut (τ • (y+t.2)) =
      mask (base+(v:ℝ) • (0+(((w:ℝ)/(v:ℝ)) • t.1+((d:ℝ)/(v:ℝ)) • t.2))) *
        physicalGroundCutoff n (τ • y+τ • t.2)
    rw [cut,zero_add,smul_add (v:ℝ),smul_smul (v:ℝ),smul_smul (v:ℝ),
      mul_div_cancel₀ _ v.property.ne',mul_div_cancel₀ _ v.property.ne',smul_add,smul_add]
    congr 2
    dsimp only [base]
    abel
  rw [eq]
  exact ⟨(sm.comp (contDiff_const.add T.contDiff)).mul (sg.comp (contDiff_const.add U.contDiff)),
    JetBudget.smul isOpen_univ (subset_univ _) left right⟩

#print axioms ReachedGaussianPartition.registered_scaled_mask

def RegisteredKernelJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (f : X × X → V) (A : ℝ) : Prop :=
  ContDiffAt ℝ ∞ f 0 ∧ ∀ k ≤ J, ‖iteratedFDeriv ℝ k f 0‖ ≤ A

theorem RegisteredKernelJet.pair {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : ℕ} {A B : ℝ} {f : X × X → V} {g : X × X → W}
    (hf : RegisteredKernelJet J f A) (hg : RegisteredKernelJet J g B) :
    RegisteredKernelJet J (fun t => (f t,g t)) (max A B) := by
  refine ⟨hf.1.prodMk hg.1,?_⟩
  intro k hk
  rw [iteratedFDeriv_prodMk hf.1 hg.1 (by simp : (k:ℕ∞ω)≤∞),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hf.2 k hk) (hg.2 k hk)

theorem registered_scaled_partial {χ : X → X → ℝ} (z y : X) (w : Pos) {J : ℕ} {A : ℝ} :
    let f := fun t : X × X => χ (z+(w:ℝ) • t.1) (y+t.2)
    ContDiff ℝ ∞ f → JetBudget (J+1) ⟨1,one_pos⟩ univ {0} f A →
    RegisteredKernelJet J (fun t : X × X => (f t,fderiv ℝ (χ (z+(w:ℝ) • t.1)) (y+t.2))) (max A A) := by
  intro f sm paid
  let incl := ContinuousLinearMap.inr ℝ X X
  let read : StrongDual ℝ (X × X) →L[ℝ] StrongDual ℝ X :=
    (ContinuousLinearMap.compL ℝ X (X × X) ℝ).flip incl
  have short : ‖read‖ ≤ 1 := by
    have cap : ‖incl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp [incl])
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro l
    change ‖l.comp incl‖ ≤ _
    rw [one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) cap)
  have eq : (fun t : X × X => fderiv ℝ (χ (z+(w:ℝ) • t.1)) (y+t.2)) = read ∘ (fderiv ℝ f) := by
    funext t
    let shift := fun x : X => t + incl (x-(y+t.2))
    have ha : HasFDerivAt shift incl (y+t.2) := by
      have move : shift = (fun x => (t - incl (y+t.2)) + incl x) := by
        funext x
        dsimp only [shift]
        rw [map_sub]
        abel
      rw [move]
      exact incl.hasFDerivAt.const_add _
    have at0 : shift (y+t.2) = t := by simp [shift]
    have same : χ (z+(w:ℝ) • t.1) = f ∘ shift := by
      funext x
      change χ (z+(w:ℝ) • t.1) x = χ (z+(w:ℝ) • (t.1+0)) (y+(t.2+(x-(y+t.2))))
      rw [add_zero,show y+(t.2+(x-(y+t.2))) = x by abel]
    rw [same,((sm.differentiable (by simp) (shift (y+t.2))).hasFDerivAt.comp _ ha).fderiv,at0] <;> rfl
  have one (k : ℕ) (hk : k ≤ J+1) : ‖iteratedFDeriv ℝ k f 0‖ ≤ A := by
    have p := paid.2.2 k hk 0 (mem_singleton _)
    change (1:ℝ)^k * _ ≤ _ at p
    rwa [one_pow,one_mul] at p
  have sd := sm.fderiv_right (m:=∞) (by simp)
  have first : RegisteredKernelJet J f A := ⟨sm.contDiffAt,fun k hk => one k (Nat.le_succ_of_le hk)⟩
  have second : RegisteredKernelJet J (read ∘ (fderiv ℝ f)) A := by
    refine ⟨(read.contDiff.comp sd).contDiffAt,?_⟩
    intro k hk
    have bound := read.norm_iteratedFDeriv_comp_left (sd.contDiffAt (x:=0)) (by simp : (k:ℕ∞ω)≤∞)
    exact bound.trans ((mul_le_of_le_one_left (norm_nonneg _) short).trans
      (by rw [norm_iteratedFDeriv_fderiv]; exact one _ (Nat.succ_le_succ hk)))
  rw [←eq] at second
  exact first.pair second

theorem registered_scaled_center {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {A : ℝ} {f : X → V} {w : Pos} {O : Set X} {z : X}
    (op : IsOpen O) (hz : z ∈ O) (hf : ForcingJet J w O O f A) :
    RegisteredKernelJet J (fun t : X × X => f (z+(w:ℝ) • t.1)) A := by
  let T := (w:ℝ) • ContinuousLinearMap.fst ℝ X X
  have cap : ‖T‖ ≤ (w:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ w.property.le
    intro x
    change ‖(w:ℝ) • x.1‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos w.property,Prod.norm_def]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) w.property.le
  have reg : ContDiffAt ℝ ∞ f (z+T 0) := by
    rw [map_zero,add_zero]
    exact hf.smooth.contDiffAt (op.mem_nhds hz)
  refine ⟨reg.comp 0 (show ContDiffAt ℝ ∞ (fun t => z+T t) 0 from
    (contDiff_const.add T.contDiff).contDiffAt),?_⟩
  intro k hk
  have hit := charged_affine_jet_le (f:=f) z T 0 k reg
  rw [map_zero,add_zero] at hit
  apply hit.trans
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) cap k)
    (norm_nonneg _)).trans (hf.budget.2.2 k hk z hz)

theorem RegisteredKernelJet.offset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X × X → V} {J : ℕ} {A : ℝ} (hf : RegisteredKernelJet J f A) (y : X) :
    let g := fun t : X × X => (f t,y+t.2)
    ContDiffAt ℝ ∞ g 0 ∧ ∀ k ≤ J, 1 ≤ k → ‖iteratedFDeriv ℝ k g 0‖ ≤ max A 1 := by
  intro g
  let L₀ := ContinuousLinearMap.snd ℝ X X
  let h := fun t : X × X => y+t.2
  have sh : ContDiff ℝ ∞ h := contDiff_const.add L₀.contDiff
  have hd : fderiv ℝ h = fun _ => L₀ := by
    funext t
    exact (L₀.hasFDerivAt.const_add y).fderiv
  refine ⟨hf.1.prodMk sh.contDiffAt,?_⟩
  intro k hk pos
  dsimp only [g]
  rw [iteratedFDeriv_prodMk hf.1 sh.contDiffAt (by simp : (k:ℕ∞ω)≤∞),
    ContinuousMultilinearMap.opNorm_prod]
  apply max_le_max (hf.2 k hk)
  cases k with
  | zero => omega
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,hd]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul,Prod.norm_def]
      exact le_max_right _ _
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) L₀,Pi.zero_apply,norm_zero]
      exact zero_le_one

set_option maxHeartbeats 12000000 in
theorem ReachedGaussianPartition.registered_scaled_parameters
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (θ : (R i.val).packet.commonBody)
    (J : ℕ) (d w v : Pos) (fine : (d:ℝ) ≤ w) (coarse : (w:ℝ) ≤ v)
    (bumps : E₀.PhysicalBumps R v) (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    {K τ A : ℝ} (nn : 0 ≤ K) (price : ∀ k ≤ J+1, ∀ x, ‖iteratedFDeriv ℝ k (physicalGroundCutoff n) x‖ ≤ K)
    (width : τ ∈ Icc (0:ℝ) 1) (z y : X) (hz : z ∈ (E₀.equation R i).domain)
    (paid : ForcingJet J w (E₀.equation R i).domain (E₀.equation R i).domain
      (E₀.registeredCenterParameters R i a θ d) A) :
    let P := E₀.registeredCenterParameters R i a θ d
    let χ := E₀.registeredKernelMask R i d τ
    let input := fun t : X × X =>
      let x := z+(w:ℝ) • t.1
      let r := y+t.2
      (P x,χ x r,fderiv ℝ (χ x) r)
    let B := registeredKernelMaskPrice (J+1)
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)) K
    RegisteredKernelJet J input (max A (max B B)) ∧
      ContDiffAt ℝ ∞ (fun t => (input t,y+t.2)) 0 ∧
      ∀ k ≤ J, 1 ≤ k → ‖iteratedFDeriv ℝ k (fun t => (input t,y+t.2)) 0‖ ≤ max (max A (max B B)) 1 := by
  intro P χ input B
  obtain ⟨reg,budget⟩ := E₀.registered_scaled_mask R i (J+1) d w v fine coarse bumps cut nn price width z y
  have partials := registered_scaled_partial (χ:=χ) z y w (J:=J) reg budget
  have full := (registered_scaled_center (E₀.equation R i).openDomain hz paid).pair partials
  exact ⟨full,full.offset y⟩

#print axioms registered_physical_cut_bound
#print axioms ReachedGaussianPartition.registered_scaled_parameters
/-- Composition with the physical profile uses only the positive order
jets of the translation. The displacement need not be bounded. -/
theorem RegisteredKernelJet.profile {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : X × X → V} {J : ℕ} {A : ℝ} (hp : RegisteredKernelJet J p A)
    (y : X) (g : V × X → ℝ) (reg : ContDiff ℝ ∞ g) {fee rate : ℝ} (nn : 0 ≤ fee)
    (tail : ‖p 0‖ ≤ A → ∀ j ≤ J, ‖iteratedFDeriv ℝ j g (p 0,y)‖ ≤
      fee * Real.exp (-(rate/2)*‖y‖^2)) :
    RegisteredKernelJet J (fun t => g (p t,y+t.2))
      ((J.factorial:ℝ)*fee*(max A 1)^J * Real.exp (-(rate/2)*‖y‖^2)) := by
  let q := fun t : X × X => (p t,y+t.2)
  let C := fee * Real.exp (-(rate/2)*‖y‖^2)
  have hn : 0 ≤ C := mul_nonneg nn (Real.exp_pos _).le
  have ha : 1 ≤ max A 1 := le_max_right _ _
  have pos : 0 ≤ max A 1 := zero_le_one.trans ha
  obtain ⟨sq,price⟩ := hp.offset y
  have bound : ‖p 0‖ ≤ A := by simpa only [norm_iteratedFDeriv_zero] using hp.2 0 (Nat.zero_le _)
  refine ⟨(reg.contDiffAt (x:=q 0)).comp 0 sq,?_⟩
  intro k hk
  obtain ⟨W,nh,sm⟩ := sq.contDiffOn (m:=(k:ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,inside,op,hit⟩ := mem_nhds_iff.mp nh
  have sg : ContDiffOn ℝ (k:ℕ∞ω) g univ := reg.contDiffOn.of_le (by simp)
  have chain := norm_iteratedFDerivWithin_comp_le (f:=q) sg (sm.mono inside) (n:=k) le_rfl
    uniqueDiffOn_univ op.uniqueDiffOn (fun _ _ => mem_univ _) hit (C:=C) («D»:=max A 1)
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen j isOpen_univ (mem_univ _)]
      change ‖iteratedFDeriv ℝ j g (p 0,y+0)‖ ≤ C
      rw [add_zero]
      exact tail bound j (hj.trans hk))
    (fun j hj hjk => by
      rw [iteratedFDerivWithin_of_isOpen j op hit]
      exact (price j (hjk.trans hk) hj).trans (le_self_pow₀ ha (by omega)))
  rw [iteratedFDerivWithin_of_isOpen k op hit] at chain
  refine chain.trans ?_
  calc
    _ ≤ (J.factorial:ℝ)*C*(max A 1)^J :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hn)
        (pow_le_pow_right₀ ha hk) (pow_nonneg pos _) (by positivity)
    _ = _ := by unfold C; ring

#print axioms RegisteredKernelJet.profile
end RegisteredScaledKernel

end RegisteredCenterJets

end GaugeNodeBudget

end GaugeFeedbackRows

end GaugeCubatureResolve

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
