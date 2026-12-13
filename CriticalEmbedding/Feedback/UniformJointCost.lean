import CriticalEmbedding.Feedback.TransitionPrice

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

/-- Iterating the mean value theorem in a ball at a dead point gains one
radius per derivative. No estimate on a reciprocal cutoff occurs. -/
theorem registered_dead_gain (m : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) (a : X) (off : f =ᶠ[𝓝 a] 0)
    (r : ℝ) (hr : 0 ≤ r) (P : ℝ) (hp : 0 ≤ P)
    (top : ∀ y ∈ Metric.closedBall a r, ‖iteratedFDeriv ℝ m f y‖ ≤ P) :
    ∀ x ∈ Metric.closedBall a r, ‖f x‖ ≤ r^m*P := by
  induction m generalizing V with
  | zero =>
    intro x hx
    simpa [norm_iteratedFDeriv_zero] using top x hx
  | succ k ih =>
    have gone : fderiv ℝ f =ᶠ[𝓝 a] 0 := by
      filter_upwards [off.fderiv (𝕜:=ℝ)] with y hy
      simpa using hy
    have bound := ih (fderiv ℝ f) (sm.fderiv_right (m:=∞) (by simp)) gone
      (fun y hy => by rw [norm_iteratedFDeriv_fderiv]; exact top y hy)
    intro x hx
    have e := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => sm.differentiable (by simp) y) bound (Metric.mem_closedBall_self hr) hx
    rw [show f a = 0 from off.eq_of_nhds,sub_zero,← dist_eq_norm] at e
    exact e.trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx)
      (mul_nonneg (pow_nonneg hr k) hp)).trans (by rw [pow_succ]; exact le_of_eq (by ring)))

#print axioms registered_dead_gain

set_option maxHeartbeats 4800000 in
/-- A single template fee controls every positive localization radius.
The tensor can depend on the center and width. -/
theorem registered_local_quadratic_fee (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : Pos), (r:ℝ) ≤ 1 →
      ∀ (C : X →L[ℝ] X →L[ℝ] Y) (P : ℝ), ‖C‖ ≤ (r:ℝ)^m*P →
        ForcingJet m ⟨1,one_pos⟩ univ univ
          (fun y => materialScaledBump 0 r y • ((-1/2:ℝ) • C y y)) (K*P) := by
  let ell : Pos := ⟨1,one_pos⟩
  let Z := Metric.closedBall (0:X) 4
  let A := registeredWindowCost m ell Z (id : X → X)
  have base : ForcingJet m ell univ Z (id : X → X) A :=
    (registered_window_jet m ell Z univ id (isCompact_closedBall _ _) isOpen_univ
      (subset_univ _) contDiff_id.contDiffOn).1
  obtain ⟨B,pos,bump⟩ := materialScaledBump_prices (n:=n) m
  let K := (2:ℝ)^m*B*(|(-1/2:ℝ)| * ((2:ℝ)^m*A*A))
  have ap := base.budget.2.1
  have kp : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,kp,?_⟩
  intro r small C P low
  have pp : 0 ≤ P := by
    by_contra! neg
    exact (mul_neg_of_pos_of_neg (pow_pos r.property m) neg).not_ge ((norm_nonneg C).trans low)
  let χ := materialScaledBump (0:X) r
  let f := fun y => (-1/2:ℝ) • C y y
  have sc : ContDiff ℝ ∞ χ := materialScaledBump_contDiff _ _
  have sf : ContDiff ℝ ∞ f := (C.contDiff.clm_apply contDiff_id).const_smul _
  have scale := pow_pos r.property m
  have price : ForcingJet m ell univ Z χ (B/(r:ℝ)^m) := by
    refine ⟨sc.contDiffOn,sc.contDiffOn.of_le (by simp), (div_pos pos scale).le,?_⟩
    intro k hk x _
    change (1:ℝ)^k * ‖iteratedFDeriv ℝ k χ x‖ ≤ _
    rw [one_pow,one_mul]
    rw [le_div_iff₀ scale,mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r.property.le small hk)
      (norm_nonneg _)).trans ((bump 0 r).2 k hk _ (mem_univ x))
  have q := ForcingJet.bilinear isOpen_univ (subset_univ Z)
    (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)) ContinuousLinearMap.norm_id_le
    (ForcingJet.linear isOpen_univ (subset_univ Z) C base) base
  have inside : ForcingJet m ell univ Z (fun y => χ y • f y) (K*P) := by
    have bill := ForcingJet.product isOpen_univ (subset_univ Z) price
      (ForcingJet.scale isOpen_univ (subset_univ Z) (-1/2:ℝ) q)
    apply bill.increase
    calc
      _ = (K/(r:ℝ)^m)*‖C‖ := by dsimp [K]; ring
      _ ≤ (K/(r:ℝ)^m)*((r:ℝ)^m*P) := mul_le_mul_of_nonneg_left low (div_nonneg kp scale.le)
      _ = K*P := by field_simp [scale.ne']
  refine ⟨inside.smooth,inside.budget.1,mul_nonneg kp pp,?_⟩
  intro k hk x _
  by_cases h : x ∈ Z
  · exact inside.budget.2.2 k hk x h
  have out : x ∉ tsupport χ := by
    rw [show tsupport χ = _ from materialScaledBump_tsupport (0:X) r]
    exact fun hx => h (Metric.closedBall_subset_closedBall (by linarith : 4*(r:ℝ) ≤ 4) hx)
  have gone : (fun y => χ y • f y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with y hy
    simp [hy]
  change (ell:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => χ y • f y) x‖ ≤ _
  rw [(gone.iteratedFDeriv ℝ k).eq_of_nhds]
  exact ((show ForcingJet m ell univ univ (0 : X → Y) 0 from ForcingJet.zero).budget.2.2
    k hk x (mem_univ _)).trans (mul_nonneg kp pp)

#print axioms registered_local_quadratic_fee

set_option maxHeartbeats 5800000 in
theorem registered_local_material {site : Site} (B : FixedGaussianMaterial site)
    (r : Pos) (inside : Metric.closedBall (0:X) (4*(r:ℝ)) ⊆ Function.support B.cutoff) (C : X →L[ℝ] X →L[ℝ] Y)
    (sym : ∀ u v, C u v = C v u) :
    let f := fun y => (-1/2:ℝ) • C y y
    let g := materialScaledBump (0:X) r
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
  let Ω := Function.support B.cutoff
  have op : IsOpen Ω := isOpen_ne_fun B.regular.continuous continuous_const
  have sg : ContDiff ℝ ∞ g := materialScaledBump_contDiff _ _
  have gz : g 0 = 1 := materialScaledBump_one (0:X) r (by rw [dist_self]; exact mul_nonneg (by norm_num) r.property.le)
  have sub : tsupport g ⊆ Ω := by rw [show tsupport g = _ from materialScaledBump_tsupport _ _]; exact inside
  let h := fun y => GaussianPrimary.envelope y * B.cutoff y
  have hn (y : X) (hy : y ∈ Ω) : h y ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' hy
  have si : ContDiffOn ℝ ∞ (fun y => (h y)⁻¹) Ω :=
    (GaussianPrimary.envelope_smooth.mul B.regular).contDiffOn.inv hn
  let a := fun y => g y • (h y)⁻¹
  have smooth : ContDiff ℝ ∞ a := Endpoint.ground_cut_extension Ω op _ si g sg sub
  have undo (y : X) : h y * a y = g y := by
    by_cases hy : g y = 0
    · simp [a,hy]
    have nz := hn y (sub (subset_tsupport _ hy))
    change h y * (g y * (h y)⁻¹) = g y
    rw [mul_left_comm,mul_inv_cancel₀ nz,mul_one]
  let T : FixedGaussianMaterial site := {B with
    cosine := B.cosine + (fun y => a y • f y)
    cosine_regular := B.cosine_regular.add (smooth.smul sf)}
  let P := registeredCoreProfile B false
  let A := fun y => g y • f y
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (B.regular.smul B.cosine_regular)
  have sa : ContDiff ℝ ∞ A := sg.smul sf
  have re : registeredCoreProfile T false = P + A := by
    funext y
    change GaussianPrimary.envelope y • (B.cutoff y • (B.cosine y + a y • f y)) =
      GaussianPrimary.envelope y • (B.cutoff y • B.cosine y) + g y • f y
    rw [smul_add,smul_add,smul_smul (B.cutoff y) (a y),
      smul_smul (GaussianPrimary.envelope y) (B.cutoff y * a y),← mul_assoc]
    rw [show GaussianPrimary.envelope y * B.cutoff y = h y from rfl,undo]
  have im : registeredCoreProfile T true = registeredCoreProfile B true := rfl
  have fv : f 0 = 0 := fz
  have fd : fderiv ℝ f 0 = 0 := df
  have val : T.realShape 0 = B.realShape 0 := by
    change B.cutoff 0 • (B.cosine 0 + a 0 • f 0) = _
    rw [fv,smul_zero,add_zero] <;> rfl
  have der : fderiv ℝ T.realShape 0 = fderiv ℝ B.realShape 0 := by
    have cp := B.cosine_regular.differentiable (by simp) (0:X)
    have cf := sf.differentiable (by simp) (0:X)
    have cut := B.regular.differentiable (by simp) (0:X)
    change fderiv ℝ (fun y => B.cutoff y • (B.cosine y + a y • f y)) 0 =
      fderiv ℝ (fun y => B.cutoff y • B.cosine y) 0
    have da := smooth.differentiable (by simp) (0:X)
    have aa : HasFDerivAt (fun y => a y • f y) 0 0 := by
      simpa [fv,fd] using da.hasFDerivAt.smul cf.hasFDerivAt
    have joint : HasFDerivAt (fun y => B.cosine y + a y • f y) (fderiv ℝ B.cosine 0) 0 := by
      simpa using cp.hasFDerivAt.add aa
    rw [fderiv_fun_smul cut joint.differentiableAt,fderiv_fun_smul cut cp,joint.fderiv,fv]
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

#print axioms registered_local_material


theorem registered_profile_global {site : Site} (B : FixedGaussianMaterial site)
    (m : ℕ) (im : Bool) :
    let P := registeredCoreProfile B im
    let S := registeredTransitionShape B m
    (∀ x ∉ tsupport B.cutoff, P =ᶠ[𝓝 x] 0) ∧
      ForcingJet (m+1) ⟨1,one_pos⟩ univ univ P S := by
  intro P S
  have off (x : X) (hx : x ∉ tsupport B.cutoff) : P =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    cases im <;> simp [P,registeredCoreProfile,FixedGaussianMaterial.realShape,
      FixedGaussianMaterial.imagShape,hy]
  let Z := GaussianPrimary.offset B.center B.width '' B.body
  have so : ContDiff ℝ ∞ (GaussianPrimary.offset B.center B.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact B.cutoff B.compact B.center B.width).image so.continuous
  have sp : ContDiff ℝ ∞ P := by
    cases im
    · exact GaussianPrimary.envelope_smooth.smul (B.regular.smul B.cosine_regular)
    · exact GaussianPrimary.envelope_smooth.smul (B.regular.smul B.sine_regular)
  let ell : Pos := ⟨1,one_pos⟩
  have price : registeredWindowCost (m+1) ell Z P ≤ S := by
    cases im
    · exact le_max_left _ _
    · exact le_max_right _ _
  have old := (registered_window_jet (m+1) ell Z univ P compact isOpen_univ
    (subset_univ _) sp.contDiffOn).1.increase price
  refine ⟨off,old.smooth,old.budget.1,old.budget.2.1,?_⟩
  intro k hk x _
  by_cases h : x ∈ tsupport B.cutoff
  · exact old.budget.2.2 k hk x ⟨B.center + (B.width:ℝ) • x,⟨x,h,rfl⟩,
      GaussianPrimary.offset_centered B.width.property.ne' B.center x⟩
  rw [((off x h).iteratedFDeriv ℝ k).eq_of_nhds]
  exact ((show ForcingJet (m+1) ell univ univ (0 : X → Y) 0 from ForcingJet.zero).budget.2.2
    k hk x (mem_univ _)).trans old.budget.2.1

theorem registered_velocity_gain {site : Site} (B : FixedGaussianMaterial site)
    (m : ℕ) (r : Pos)
    («near» : 1 ≤ 8*(r:ℝ) ∨ ∃ a : X, ‖a‖ ≤ 8*(r:ℝ) ∧ a ∉ tsupport B.cutoff) :
    ‖fderiv ℝ B.nativeReal B.center‖ ≤ (r:ℝ)^m *
      (8^m * ((B.width:ℝ)+‖B.frequency‖) * registeredTransitionShape B m) := by
  let P := registeredCoreProfile B false
  let Q := registeredCoreProfile B true
  let S := registeredTransitionShape B m
  let d := (B.width:ℝ)
  have sp : ContDiff ℝ ∞ P :=
    GaussianPrimary.envelope_smooth.smul (B.regular.smul B.cosine_regular)
  have sq : ContDiff ℝ ∞ Q :=
    GaussianPrimary.envelope_smooth.smul (B.regular.smul B.sine_regular)
  obtain ⟨po,pj⟩ := registered_profile_global B m false
  obtain ⟨qo,qj⟩ := registered_profile_global B m true
  have sn : 0 ≤ S := pj.budget.2.1
  have rr : 0 < 8*(r:ℝ) := mul_pos (by norm_num) r.property
  let A := (8*(r:ℝ))^m*S
  have pay : ‖fderiv ℝ P 0‖ ≤ A ∧ ‖Q 0‖ ≤ A := by
    rcases «near» with far | ⟨a,ha,gone⟩
    · have big : S ≤ A := le_mul_of_one_le_left sn (one_le_pow₀ far)
      constructor
      · apply le_trans _ big
        simpa [norm_iteratedFDeriv_one] using pj.budget.2.2 1 (by omega) 0 (mem_univ _)
      · apply le_trans _ big
        simpa [norm_iteratedFDeriv_zero] using qj.budget.2.2 0 (by omega) 0 (mem_univ _)
    have inside : (0:X) ∈ Metric.closedBall a (8*(r:ℝ)) := by simpa [Metric.mem_closedBall] using ha
    have dp : fderiv ℝ P =ᶠ[𝓝 a] 0 := by
      filter_upwards [(po a gone).fderiv (𝕜:=ℝ)] with y hy
      simpa [P] using hy
    constructor
    · refine registered_dead_gain m _ (sp.fderiv_right (m:=∞) (by simp)) a dp _ rr.le S sn ?_ 0 inside
      intro y _
      rw [norm_iteratedFDeriv_fderiv]
      simpa using pj.budget.2.2 (m+1) le_rfl y (mem_univ _)
    · refine registered_dead_gain m Q sq a (qo a gone) _ rr.le S sn ?_ 0 inside
      intro y _
      simpa using qj.budget.2.2 m (by omega) y (mem_univ _)
  have read (u : X) : fderiv ℝ B.nativeReal B.center u =
      d • fderiv ℝ P 0 u - B.frequency u • Q 0 := by
    have cp : DifferentiableAt ℝ B.realShape 0 := (B.regular.smul B.cosine_regular).differentiable (by simp) (0:X)
    have cq : DifferentiableAt ℝ B.imagShape 0 := (B.regular.smul B.sine_regular).differentiable (by simp) (0:X)
    have h := (GaussianPrimary.position_derivatives B.frequency B.realShape B.imagShape
      B.width.property.ne' B.center 0 u cp cq).1
    have dp : fderiv ℝ P 0 = fderiv ℝ B.realShape 0 := by
      change fderiv ℝ (fun y => GaussianPrimary.envelope y • B.realShape y) 0 = _
      rw [fderiv_fun_smul (GaussianPrimary.envelope_smooth.differentiable (by simp) 0) cp]
      ext v : 1
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply,GaussianPrimary.envelope_derivative]
      simp [GaussianPrimary.envelope]
    rw [dp]
    simpa [d,Q,registeredCoreProfile,GaussianPrimary.phase,GaussianPrimary.realRow,
      GaussianPrimary.envelopeRow,GaussianPrimary.envelope] using h
  have dp : 0 < d := B.width.property
  have an : 0 ≤ A := (norm_nonneg _).trans pay.2
  change _ ≤ (r:ℝ)^m * (8^m * (d + ‖B.frequency‖) * S)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [read]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos dp]
  have a := ((fderiv ℝ P 0).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right pay.1 (norm_nonneg _))
  exact (add_le_add (mul_le_mul_of_nonneg_left a dp.le)
    (mul_le_mul (B.frequency.le_opNorm u) pay.2 (norm_nonneg _) (by positivity))).trans
    (by dsimp only [A]; rw [mul_pow]; exact le_of_eq (by ring))

#print axioms registered_velocity_gain

/-- Only the inner unit ball matters. Zeros in its interior must be
boundary points of the closed support, as for a physical round bump. -/
theorem registered_live_radius {site : Site} (B : FixedGaussianMaterial site)
    (live : B.cutoff 0 ≠ 0)
    (regular : interior (tsupport B.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support B.cutoff) :
    ∃ r : Pos, (r:ℝ) ≤ 1 ∧ Metric.closedBall (0:X) (4*(r:ℝ)) ⊆ Function.support B.cutoff ∧
      (1 ≤ 8*(r:ℝ) ∨ ∃ a : X, ‖a‖ ≤ 8*(r:ℝ) ∧ a ∉ tsupport B.cutoff) := by
  let S := {t : ℝ | t ≤ 1 ∧ Metric.closedBall (0:X) (4*t) ⊆ Function.support B.cutoff}
  have bd : BddAbove S := ⟨1,fun _ h => h.1⟩
  have op : IsOpen (Function.support B.cutoff) := isOpen_ne_fun B.regular.continuous continuous_const
  obtain ⟨t,tp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (show (0:X) ∈ Function.support B.cutoff from live))
  have hit : min 1 (t/8) ∈ S := by
    refine ⟨min_le_left _ _,(Metric.closedBall_subset_ball ?_).trans sub⟩
    linarith [min_le_right (1:ℝ) (t/8)]
  have pos : 0 < sSup S := (show 0 < min 1 (t/8) by positivity).trans_le (le_csSup bd hit)
  have take : ∃ r ∈ S, 2*sSup S < 3*r := by
    by_contra! h
    have low : sSup S ≤ 2*sSup S/3 := csSup_le ⟨_,hit⟩ (fun r hr => by linarith [h r hr])
    linarith
  obtain ⟨r,hr,good⟩ := take
  have rp : 0 < r := by linarith
  refine ⟨⟨r,rp⟩,hr.1,hr.2,?_⟩
  change 1 ≤ 8*r ∨ ∃ a : X, ‖a‖ ≤ 8*r ∧ a ∉ tsupport B.cutoff
  by_cases large : 1 ≤ 8*r
  · exact Or.inl large
  right
  by_contra! full
  have cover : Metric.ball (0:X) (8*r) ⊆ tsupport B.cutoff := by
    intro a ha
    exact full a (by simpa only [dist_zero_right] using (Metric.mem_ball.mp ha).le)
  have bigger : 3*r/2 ∈ S := by
    refine ⟨by linarith,fun a ha => regular ⟨?_,?_⟩⟩
    · exact interior_maximal cover Metric.isOpen_ball
        (Metric.closedBall_subset_ball (by linarith : 4*(3*r/2) < 8*r) ha)
    · exact Metric.closedBall_subset_ball (by linarith : 4*(3*r/2) < 1) ha
  linarith [le_csSup bd bigger]

#print axioms registered_live_radius

private theorem registered_bend_size (J «D» : X →L[ℝ] Y) (H E : X →L[ℝ] X →L[ℝ] Y)
    (off : ∀ u v, J.adjoint (E u v) = 0) :
    ‖registeredCoreBend J «D» H E‖ ≤ ‖freeGramRightInverse J‖*‖«D»‖*‖H‖ := by
  let R := freeGramRightInverse J
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖R («D».adjoint (H u v)) + R (J.adjoint (E u v))‖ ≤ _
  rw [off,map_zero,add_zero]
  have b := ((H u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg v))
  have g := («D».adjoint.le_opNorm (H u v)).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  rw [ContinuousLinearMap.adjoint.norm_map] at g
  exact (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_left g (norm_nonneg _)).trans
    (by dsimp only [R]; exact le_of_eq (by ring)))

/-- A change to the real profile alone gives the same amplitude in the two
quadratures. The offset and the phase use different powers of the width. -/
theorem registered_joint_profile_fields {site : Site} (B T : FixedGaussianMaterial site)
    (center : T.center = B.center) (width : T.width = B.width) (freq : T.frequency = B.frequency)
    (A : X → Y)
    (re : registeredCoreProfile T false = registeredCoreProfile B false + A)
    (im : registeredCoreProfile T true = registeredCoreProfile B true) :
    let t := fun y => GaussianPrimary.phase B.frequency B.center y / (B.width:ℝ)^2
    let f := fun y => (B.width:ℝ)^2 • A (GaussianPrimary.offset B.center B.width y)
    T.nativeReal - B.nativeReal = (fun y => Real.cos (t y) • f y) ∧
    T.nativeImag - B.nativeImag = (fun y => Real.sin (t y) • f y) := by
  intro t f
  have carrierPair (U : FixedGaussianMaterial site) (y : X) :
      let θ := GaussianPrimary.phase U.frequency U.center y / (U.width:ℝ)^2
      let w := GaussianPrimary.offset U.center U.width y
      U.nativeReal y = Real.cos θ • ((U.width:ℝ)^2 • registeredCoreProfile U false w) -
        Real.sin θ • ((U.width:ℝ)^2 • registeredCoreProfile U true w) ∧
      U.nativeImag y = Real.sin θ • ((U.width:ℝ)^2 • registeredCoreProfile U false w) +
        Real.cos θ • ((U.width:ℝ)^2 • registeredCoreProfile U true w) :=
    GaussianPrimary.position_rotation U.frequency U.realShape U.imagShape U.center U.width y
  constructor
  · funext y
    rw [Pi.sub_apply,(carrierPair T y).1,(carrierPair B y).1]
    simp only [center,width,freq,re,im,Pi.add_apply,smul_add,t,f] <;> abel
  · funext y
    rw [Pi.sub_apply,(carrierPair T y).2,(carrierPair B y).2]
    simp only [center,width,freq,re,im,Pi.add_apply,smul_add,t,f] <;> abel

set_option maxHeartbeats 12500000 in
/-- A uniform repair with no minimum positive mask value. The original
profile fee is used at one additional derivative, on the original body. -/
theorem registered_uniform_compact_repair (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {site : Site} (B : FixedGaussianMaterial site),
    B.cutoff 0 ≠ 0 →
    (interior (tsupport B.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support B.cutoff) →
    let z := B.center
    let F := site.reference ∘ (B.chart.symm : X → M)
    let J := fderiv ℝ F z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    Function.Injective J → (∀ x u, inner ℝ (J u) (B.nativeReal x) = 0) →
    ∃ T : FixedGaussianMaterial site,
      tsupport (registeredCoreProfile T false - registeredCoreProfile B false) ⊆
        Metric.closedBall (0:X) 4 ∧
      registeredCoreProfile T true = registeredCoreProfile B true ∧
      (∀ W : Y, (∀ l, inner ℝ (J l) W = 0) → ∀ y : X,
        inner ℝ W (T.nativeReal y - B.nativeReal y) = 0 ∧
        inner ℝ W (T.nativeImag y - B.nativeImag y) = 0) ∧
      T.source = B.source ∧ T.center = z ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      T.nativeReal z = B.nativeReal z ∧ T.nativeImag z = B.nativeImag z ∧
      fderiv ℝ T.nativeReal z = fderiv ℝ B.nativeReal z ∧
      fderiv ℝ T.nativeImag z = fderiv ℝ B.nativeImag z ∧
      registeredTransitionShape T N ≤ registeredTransitionShape B N +
        K*(‖freeGramRightInverse J‖ * ((B.width:ℝ)+‖B.frequency‖) *
          registeredTransitionShape B (N+1) * ‖H₀‖) ∧
      ∀ δ u w, ForcingJet 1 δ T.chart.target {z}
        (T.spatialSite.sourceProjection site.reference site.σ u w) 0 := by
  obtain ⟨K,kp,buy⟩ := registered_local_quadratic_fee (n:=n) (N+1)
  refine ⟨K*8^(N+1),by positivity,?_⟩
  intro site B live regular z F J H₀ inj ortho
  obtain ⟨r,small,inside,«near»⟩ := registered_live_radius B live regular
  let «D» := fderiv ℝ B.nativeReal z
  let E := fderiv ℝ (fderiv ℝ B.nativeReal) z
  let C := registeredCoreBend J «D» H₀ E
  have mem : z ∈ B.body := ⟨0,subset_tsupport _ live,by simp [z]⟩
  have sf : ContDiffOn ℝ ∞ F B.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas B.spatialSite.maximal)).contDiffOn
  have h : ∀ u v, H₀ u v = H₀ v u :=
    ((sf.contDiffAt (B.chart.open_target.mem_nhds (B.target mem))).isSymmSndFDerivAt (by simp)).eq
  have sv : ContDiff ℝ ∞ B.nativeReal := B.spatialSite.local_smooth.1
  have e : ∀ u v, E u v = E v u :=
    ((sv.contDiffAt (x:=z)).isSymmSndFDerivAt (by simp)).eq
  have sym : ∀ u v, C u v = C v u := by
    intro u v
    let L := freeGramRightInverse J
    change L («D».adjoint (H₀ u v)) + L (J.adjoint (E u v)) =
      L («D».adjoint (H₀ v u)) + L (J.adjoint (E v u))
    rw [h u v,e u v]
  have normal (u v x : X) : inner ℝ (J u) (fderiv ℝ B.nativeReal x v) = 0 := by
    have off : (fun y => inner ℝ (J u) (B.nativeReal y)) = (fun _ => (0:ℝ)) :=
      funext fun y => ortho y u
    have null : fderiv ℝ (fun y => inner ℝ (J u) (B.nativeReal y)) x v = 0 := by rw [off]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J u)) (sv.differentiable (by simp) x)] at null
    simpa using null
  have acc (u v : X) : J.adjoint (E u v) = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [J.adjoint_inner_left,real_inner_comm]
    let l := J.adjoint (E u v)
    have off : (fun t => inner ℝ (J l) (fderiv ℝ B.nativeReal t v)) =
        (fun _ => (0:ℝ)) := funext (normal l v)
    have dr := (sv.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
    have null : fderiv ℝ (fun t => inner ℝ (J l) (fderiv ℝ B.nativeReal t v)) z u = 0 := by
      rw [off]; simp
    rw [fderiv_inner_apply ℝ (differentiableAt_const (J l)) (dr.clm_apply (differentiableAt_const v)),
      fderiv_clm_apply dr (differentiableAt_const v)] at null
    simpa [l,E] using null
  let P := ‖freeGramRightInverse J‖ * ((B.width:ℝ)+‖B.frequency‖) *
    registeredTransitionShape B (N+1) * ‖H₀‖
  have size : ‖C‖ ≤ (r:ℝ)^(N+1)*(8^(N+1)*P) := by
    have vv := registered_velocity_gain B (N+1) r «near»
    exact (registered_bend_size J «D» H₀ E acc).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vv (norm_nonneg _))
        (norm_nonneg _)).trans (by dsimp only [P]; exact le_of_eq (by ring)))
  have fee := buy r small C _ size
  obtain ⟨T,home,center,width,frequency,cut,body,re,im,vr,vi,dr,di,dd,price⟩ :=
    registered_local_material B r inside C sym
  have localFour : tsupport (registeredCoreProfile T false - registeredCoreProfile B false) ⊆
      Metric.closedBall (0:X) 4 := by
    rw [re,add_sub_cancel_left]
    let g := materialScaledBump (0:X) r
    have sub : tsupport g ⊆ Metric.closedBall (0:X) 4 := by
      rw [show tsupport g = _ from materialScaledBump_tsupport (0:X) r]
      exact Metric.closedBall_subset_closedBall (by linarith only [small])
    refine Subset.trans ?_ sub
    apply closure_mono
    intro y hy
    change g y ≠ 0
    intro h
    apply hy
    change g y • ((-1/2:ℝ) • C y y) = 0
    rw [h,zero_smul]
  refine ⟨T,localFour,im,?_,home,center,width,frequency,cut,body,vr,vi,dr,di,?_,?_⟩
  · intro W normalW y
    let e := InnerProductSpace.toDual ℝ X
    have kill (x : X) : inner ℝ W (freeGramRightInverse J x) = 0 := by
      obtain ⟨u,hu⟩ := Installation.dualTangentLift_mem_range J (e x)
      change J u = freeGramRightInverse J (e.symm (e x)) at hu
      rw [e.symm_apply_apply] at hu
      rw [← hu,real_inner_comm,normalW]
    have zero (x : X) : inner ℝ W (C x x) = 0 := by
      change inner ℝ W (freeGramRightInverse J («D».adjoint (H₀ x x)) +
        freeGramRightInverse J (J.adjoint (E x x))) = 0
      rw [inner_add_right,kill,kill,add_zero]
    obtain ⟨driftR,driftI⟩ := registered_joint_profile_fields B T center width frequency _ re im
    change inner ℝ W ((T.nativeReal-B.nativeReal) y) = 0 ∧
      inner ℝ W ((T.nativeImag-B.nativeImag) y) = 0
    rw [driftR,driftI]
    simp only [real_inner_smul_right,zero,mul_zero,and_self]
  · apply (price N).trans
    apply add_le_add le_rfl
    let Z := GaussianPrimary.offset z B.width '' B.body
    have so : ContDiff ℝ ∞ (GaussianPrimary.offset z B.width) :=
      (contDiff_id.sub contDiff_const).const_smul _
    have compact : IsCompact Z :=
      (primaryCutoffBody_compact B.cutoff B.compact z B.width).image so.continuous
    have cap := (registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ _ compact isOpen_univ
      (subset_univ _) fee.smooth).2 _ ⟨fee.smooth,fee.budget.1,fee.budget.2.1,
      fun k hk y _ => fee.budget.2.2 k hk y (mem_univ _)⟩
    exact cap.trans (le_of_eq (mul_assoc K (8^(N+1)) P).symm)
  have chart : T.chart = B.chart := by rw [FixedGaussianMaterial.chart,home] <;> rfl
  have ready := registered_core_projection T (by rw [cut]; exact live)
  dsimp only at ready
  rw [chart,center,dr] at ready
  intro δ u w
  rw [chart]
  refine ready (fun l k => normal l k z) ?_ δ u w
  intro a b c
  rw [dd a b]
  exact registered_core_bend J «D» H₀ E inj a b c

#print axioms registered_uniform_compact_repair

set_option maxHeartbeats 3000000 in
theorem registered_uniform_tangent_repair (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {site : Site} (B : FixedGaussianMaterial site),
    B.cutoff 0 ≠ 0 →
    (interior (tsupport B.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support B.cutoff) →
    let z := B.center
    let F := site.reference ∘ (B.chart.symm : X → M)
    let J := fderiv ℝ F z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    Function.Injective J → (∀ x u, inner ℝ (J u) (B.nativeReal x) = 0) →
    ∃ T : FixedGaussianMaterial site,
      registeredCoreProfile T true = registeredCoreProfile B true ∧
      (∀ W : Y, (∀ l, inner ℝ (J l) W = 0) → ∀ y : X,
        inner ℝ W (T.nativeReal y - B.nativeReal y) = 0 ∧
        inner ℝ W (T.nativeImag y - B.nativeImag y) = 0) ∧
      T.source = B.source ∧ T.center = z ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      T.nativeReal z = B.nativeReal z ∧ T.nativeImag z = B.nativeImag z ∧
      fderiv ℝ T.nativeReal z = fderiv ℝ B.nativeReal z ∧
      fderiv ℝ T.nativeImag z = fderiv ℝ B.nativeImag z ∧
      registeredTransitionShape T N ≤ registeredTransitionShape B N +
        K*(‖freeGramRightInverse J‖ * ((B.width:ℝ)+‖B.frequency‖) *
          registeredTransitionShape B (N+1) * ‖H₀‖) ∧
      ∀ δ u w, ForcingJet 1 δ T.chart.target {z}
        (T.spatialSite.sourceProjection site.reference site.σ u w) 0 := by
  obtain ⟨K,kp,repair⟩ := registered_uniform_compact_repair (M:=M) (n:=n) (L:=L) N
  refine ⟨K,kp,?_⟩
  intro site B live regular z F J H₀ inj ortho
  obtain ⟨T,_,rest⟩ := repair B live regular inj ortho
  exact ⟨T,rest⟩

#print axioms registered_uniform_tangent_repair

set_option maxHeartbeats 12500000 in
/-- A uniform repair with no minimum positive mask value. The original
profile fee is used at one additional derivative, on the original body. -/
theorem registered_uniform_repair (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {site : Site} (B : FixedGaussianMaterial site),
    B.cutoff 0 ≠ 0 →
    (interior (tsupport B.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support B.cutoff) →
    let z := B.center
    let F := site.reference ∘ (B.chart.symm : X → M)
    let J := fderiv ℝ F z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    Function.Injective J → (∀ x u, inner ℝ (J u) (B.nativeReal x) = 0) →
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = z ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.cutoff = B.cutoff ∧ T.body = B.body ∧
      T.nativeReal z = B.nativeReal z ∧ T.nativeImag z = B.nativeImag z ∧
      fderiv ℝ T.nativeReal z = fderiv ℝ B.nativeReal z ∧
      fderiv ℝ T.nativeImag z = fderiv ℝ B.nativeImag z ∧
      registeredTransitionShape T N ≤ registeredTransitionShape B N +
        K*(‖freeGramRightInverse J‖ * ((B.width:ℝ)+‖B.frequency‖) *
          registeredTransitionShape B (N+1) * ‖H₀‖) ∧
      ∀ δ u w, ForcingJet 1 δ T.chart.target {z}
        (T.spatialSite.sourceProjection site.reference site.σ u w) 0 := by

  obtain ⟨K,hK,repair⟩ := registered_uniform_tangent_repair (M:=M) (n:=n) (L:=L) N
  refine ⟨K,hK,?_⟩
  intro site B live regular z F J H₀ inj ortho
  obtain ⟨T,_,_,ht⟩ := repair B live regular inj ortho
  exact ⟨T,ht⟩

#print axioms registered_uniform_repair

private theorem registered_round_live (a b : X → ℝ) (p z : X) (w d : Pos)
    (round : Function.support a = Metric.ball p (4*(w:ℝ)))
    (unit : ∀ y : X, ‖y‖ < 1 → b y = 1) :
    let f := fun y => a (z+(d:ℝ) • y)*b y
    interior (tsupport f) ∩ Metric.ball 0 1 ⊆ Function.support f := by
  intro f
  let c := (d:ℝ)⁻¹ • (p-z)
  let r := 4*(w:ℝ)/(d:ℝ)
  have same (x : X) : dist (z+(d:ℝ) • x) p = dist x c * (d:ℝ) := by
    have rel : z+(d:ℝ) • x-p = (d:ℝ) • (x-c) := by
      rw [smul_sub,show (d:ℝ) • c = p-z from smul_inv_smul₀ d.property.ne' _]
      abel
    rw [dist_eq_norm,rel,norm_smul,Real.norm_eq_abs,abs_of_pos d.property,dist_eq_norm,mul_comm]
  have hit (x : X) : a (z+(d:ℝ) • x) ≠ 0 ↔ x ∈ Metric.ball c r := by
    change z+(d:ℝ) • x ∈ Function.support a ↔ _
    rw [round,Metric.mem_ball,same,Metric.mem_ball]
    exact (lt_div_iff₀ d.property).symm
  have sub : tsupport f ⊆ Metric.closedBall c r := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    change a (z+(d:ℝ) • x)*b x ≠ 0 at hx
    exact Metric.ball_subset_closedBall ((hit x).mp (left_ne_zero_of_mul hx))
  intro x hx
  have h := interior_mono sub hx.1
  have rp : 0 < r := div_pos (mul_pos (by norm_num) w.property) d.property
  rw [interior_closedBall c rp.ne'] at h
  change a (z+(d:ℝ) • x)*b x ≠ 0
  exact mul_ne_zero ((hit x).mpr h) (by rw [unit x (by simpa [Metric.mem_ball] using hx.2)]; norm_num)

theorem ReachedGaussianPartition.registered_round_mask (i : ↥E₀.labels) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    Function.support (materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)) =
      Metric.ball (R i.val).center (4*(w:ℝ)) := by
  obtain ⟨hw,_,buffer,cover,_,_,law⟩ := bumps
  let e := site.chart (owner i.val)
  let q := fun j : ↥E₀.labels => materialPhysicalBump (site.chart (owner j.val)) (R j.val).center w
  have buf : Metric.closedBall (R i.val).center (4*(w:ℝ)) ⊆ e.target :=
    (buffer i).trans inter_subset_right
  have eq : materialChartPart e (q i) = materialScaledBump (R i.val).center w :=
    materialPhysicalBump_chart e _ w buf
  rw [← materialScaledBump_support (R i.val).center w,← eq]
  ext x : 1
  change materialChartPart e (E₀.amplitude R i) x ≠ 0 ↔ materialChartPart e (q i) x ≠ 0
  by_cases hx : x ∈ e.target
  · rw [materialChartPart_on_target e _ hx,materialChartPart_on_target e _ hx]
    have pos : 0 < ∑ j, (q j (e.symm x))^2 := by
      obtain ⟨j,hj⟩ := cover (e.symm x)
      have one : q j (e.symm x) = 1 := hj
      exact lt_of_lt_of_le (by rw [one];norm_num : 0 < (q j (e.symm x))^2)
        (Finset.single_le_sum (f:=fun k => (q k (e.symm x))^2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j))
    change E₀.amplitude R i (e.symm x) ≠ 0 ↔ q i (e.symm x) ≠ 0
    have read : E₀.amplitude R i (e.symm x) =
        q i (e.symm x)*(Real.sqrt (∑ j, (q j (e.symm x))^2))⁻¹ := law i _
    rw [read]
    exact ⟨left_ne_zero_of_mul,fun nz => mul_ne_zero nz (inv_ne_zero (Real.sqrt_pos.mpr pos).ne')⟩
  simp [materialChartPart,hx]

#print axioms ReachedGaussianPartition.registered_round_mask


/-- The constant is selected before the amplitude, partition and packet. -/
def registeredJointConstant (N : ℕ) : ℝ :=
  Classical.choose (registered_uniform_compact_repair (M:=M) (n:=n) (L:=L) N)

/-- The original fields are normal to the whole correction, even at
different source points. This is stronger than a center jet identity. -/
def RegisteredJointCross {site : Site} (B T : FixedGaussianMaterial site) : Prop :=
  ∀ x y : X, inner ℝ (B.nativeReal x) (T.nativeReal y - B.nativeReal y) = 0 ∧
    inner ℝ (B.nativeImag x) (T.nativeImag y - B.nativeImag y) = 0

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_uniform_compact_at_price (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    (small : h₀ ≤ 1) {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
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
    mask z ≠ 0 →
    ∃ U : FixedGaussianMaterial site,
      ((registeredCoreProfile U true = registeredCoreProfile T true ∧ RegisteredJointCross T U) ∧
        tsupport (registeredCoreProfile U false - registeredCoreProfile T false) ⊆
          Metric.closedBall (0:X) 4) ∧
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
      ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u v) 0 := by
  intro K
  obtain ⟨kp,buy⟩ := Classical.choose_spec
    (registered_uniform_compact_repair (M:=M) (n:=n) (L:=L) N₀)
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms j small weight α ha floor
  intro G d Q plan θ good active B mask sm T F J «D» H₀ nonzero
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
  have rho : ρ = h₀^par.β := ((physical_band_radius par band).2.2 h₀ hp).1
  have unit (y : X) (hy : ‖y‖ < 1) : B.cutoff y = 1 := by
    rw [cut]
    apply A.ground.unitCut
    rw [norm_smul,Real.norm_eq_abs,rho,abs_of_pos (Real.rpow_pos_of_pos hp _)]
    exact (mul_le_of_le_one_left (norm_nonneg y)
      (Real.rpow_le_one hp.le small par.beta_pos.le)).trans_lt hy
  have regular : interior (tsupport T.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support T.cutoff :=
    registered_round_live mask B.cutoff A.center z w d (E₀.registered_round_mask R i w bumps) unit
  have normal (l : X) (m : Fin 2) : inner ℝ (J l) (N m) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape m live).2 _ ⟨l,rfl⟩
  have realOrth (y l : X) : inner ℝ (J l) (T.nativeReal y) = 0 := by
    change inner ℝ (J l) (T.spatialSite.localReal y) = 0
    rw [pos]
    simp [real_inner_smul_right,inner_add_right,normal]
  have imagOrth (y l : X) : inner ℝ (J l) (T.nativeImag y) = 0 := by
    have imag : B.nativeImag = registeredMovingPosition c s z (mark.imagCoeff 0) (mark.realCoeff 0) 0 := by
      unfold FixedGaussianMaterial.nativeImag FixedGaussianMaterial.realShape FixedGaussianMaterial.imagShape
      rw [cut]
      exact (registered_moving_frozen mark χ (G.menu a).coordinate ρ d z).2
    rw [show T.nativeImag y = _ from (B.masked_positions mask sm y).2,imag,rc,ic]
    simp [registeredMovingPosition,real_inner_smul_right,inner_add_right,normal]
  obtain ⟨U,localFour,im,split,rest⟩ := buy T liveCut regular inj realOrth
  refine ⟨U,⟨⟨im,?_⟩,localFour⟩,rest⟩
  intro x y
  exact ⟨(split _ (realOrth x) y).1,(split _ (imagOrth x) y).2⟩

#print axioms ReachedGaussianPartition.registered_uniform_compact_at_price

set_option maxHeartbeats 4500000 in
theorem ReachedGaussianPartition.registered_uniform_orthogonal_at_price (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    (small : h₀ ≤ 1) {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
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
    mask z ≠ 0 →
    ∃ U : FixedGaussianMaterial site,
      (registeredCoreProfile U true = registeredCoreProfile T true ∧ RegisteredJointCross T U) ∧
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
      ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u v) 0 := by
  intro K
  obtain ⟨kp,buy⟩ := E₀.registered_uniform_compact_at_price R N₀ w bumps
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms j small weight α ha floor
  intro G d Q plan θ good active B mask sm T F J «D» H₀ nonzero
  obtain ⟨U,pair,rest⟩ := buy order i a par band hp admitted z hz atoms j small ha floor nonzero
  exact ⟨U,pair.1,rest⟩

#print axioms ReachedGaussianPartition.registered_uniform_orthogonal_at_price

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_uniform_atom_at_price (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    (small : h₀ ≤ 1) {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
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
    mask z ≠ 0 →
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
      ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u v) 0 := by

  intro K
  obtain ⟨kp,buy⟩ := E₀.registered_uniform_orthogonal_at_price R N₀ w bumps
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms j small weight α ha floor
  intro G d Q plan θ good active B mask sm T F J «D» H₀ nonzero
  obtain ⟨U,_,rest⟩ := buy order i a par band hp admitted z hz atoms j small ha floor nonzero
  exact ⟨U,rest⟩

#print axioms ReachedGaussianPartition.registered_uniform_atom_at_price

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_uniform_atom (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count)
    (small : h₀ ≤ 1) {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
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
    mask z ≠ 0 →
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
      ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u v) 0 := by
  exact ⟨registeredJointConstant (M:=M) (n:=n) (L:=L) N₀,E₀.registered_uniform_atom_at_price R N₀ w bumps⟩

#print axioms ReachedGaussianPartition.registered_uniform_atom

/-- The full joint projection before taking any operator norm, extended
by zero where the true position has vanished. -/
def registeredJointForm {site : Site} (T : FixedGaussianMaterial site) (y : X) : ChartForm X :=
  let F := site.reference ∘ (T.chart.symm : X → M)
  let L := ((ContinuousLinearMap.compL ℝ X Y ℝ).flip (fderiv ℝ T.nativeReal y)).comp
    ((innerSL ℝ).comp (fderiv ℝ F y))
  site.σ⁻¹ • (L + L.flip)

theorem registered_joint_form_data {site : Site} (T : FixedGaussianMaterial site) :
    let A := registeredJointForm T
    ContDiff ℝ ∞ A ∧ (∀ x ∉ T.body, A =ᶠ[𝓝 x] 0) ∧
    ∀ u v, EqOn (T.spatialSite.sourceProjection site.reference site.σ u v)
      (fun y => A y u v) T.chart.target := by
  intro A
  let F := site.reference ∘ (T.chart.symm : X → M)
  let V := T.nativeReal
  have sf : ContDiffOn ℝ ∞ F T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  have sv : ContDiff ℝ ∞ V := T.spatialSite.local_smooth.1
  have eq (u v y : X) : A y u v = site.σ⁻¹ *
      (inner ℝ (fderiv ℝ F y u) (fderiv ℝ V y v) +
       inner ℝ (fderiv ℝ F y v) (fderiv ℝ V y u)) := rfl
  have off (x : X) (hx : x ∉ T.body) : A =ᶠ[𝓝 x] 0 := by
    have gone : V =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hx (T.spatialSite.local_support.1 h))
    filter_upwards [gone.fderiv (𝕜:=ℝ)] with y hy
    have zero : fderiv ℝ V y = 0 := by simpa using hy
    ext u v : 2
    simp [eq,zero]
  have sa : ContDiffOn ℝ ∞ A T.chart.target := by
    have sr := sf.fderiv_of_isOpen T.chart.open_target (m:=∞) (by simp)
    have sd : ContDiffOn ℝ ∞ (fderiv ℝ V) T.chart.target :=
      (sv.fderiv_right (m:=∞) (by simp)).contDiffOn
    have pair (u v : X) : ContDiffOn ℝ ∞
        (fun y => inner ℝ (fderiv ℝ F y u) (fderiv ℝ V y v)) T.chart.target :=
      (sr.clm_apply contDiffOn_const).inner ℝ (sd.clm_apply contDiffOn_const)
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    exact ((pair u v).add (pair v u)).const_smul site.σ⁻¹
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,off,?_⟩
  · intro y
    by_cases hy : y ∈ T.body
    · exact sa.contDiffAt (T.chart.open_target.mem_nhds (T.target hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (off y hy)
  intro u v y hy
  rw [primaryGaussianProjection_metric T.spatialSite site.reference site.smooth site.σ y u v hy]
  have df := (sf.contDiffAt (T.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
  have read := (increments_inducedMetric_hasDerivAt F V y u v df (sv.differentiable (by simp) y)).deriv
  change incrementsCoordinateMetricVariation F V y u v = _ at read
  change site.σ⁻¹ * incrementsCoordinateMetricVariation F V y u v = A y u v
  rw [read,real_inner_comm (fderiv ℝ V y u) (fderiv ℝ F y v),eq] <;> rfl

private theorem registered_joint_zero {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (inside : z ∈ T.body)
    (core : ∀ δ u v, ForcingJet 1 δ T.chart.target {z}
      (T.spatialSite.sourceProjection site.reference site.σ u v) 0) :
    registeredJointForm T z = 0 ∧ fderiv ℝ (registeredJointForm T) z = 0 := by
  let A := registeredJointForm T
  obtain ⟨sa,_,read⟩ := registered_joint_form_data T
  have pair (u v : X) : ForcingJet 1 ⟨1,one_pos⟩ T.chart.target {z} (fun y => A y u v) 0 :=
    ForcingJet.congr T.chart.open_target (singleton_subset_iff.mpr (T.target inside))
      (core _ u v) (read u v).symm
  constructor
  · ext u v : 2
    have h := (pair u v).budget.2.2 0 (by decide) z (mem_singleton z)
    simpa [norm_iteratedFDeriv_zero] using h
  ext w u v : 3
  have h := (pair u v).budget.2.2 1 le_rfl z (mem_singleton z)
  have zero : fderiv ℝ (fun y => A y u v) z = 0 := by
    simpa [norm_iteratedFDeriv_one] using h
  have da : DifferentiableAt ℝ A z := sa.differentiable (by simp) z
  have atW := DFunLike.congr_fun zero w
  rw [fderiv_clm_apply (da.clm_apply (differentiableAt_const u)) (differentiableAt_const v),
    fderiv_clm_apply da (differentiableAt_const u)] at atW
  simpa [A] using atW

/-- A true all-orders, off-center estimate. Both missing low orders
are paid by the same joint second derivative on the original body. -/
def registeredJointCurvature {site : Site} (T : FixedGaussianMaterial site)
    (m : ℕ) (δ : Pos) : ℝ :=
  registeredWindowCost (m-2) δ T.body (fderiv ℝ (fderiv ℝ (registeredJointForm T)))

set_option maxHeartbeats 5800000 in
theorem registered_joint_off_center_of_zero {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (zero : registeredJointForm T z = 0 ∧ fderiv ℝ (registeredJointForm T) z = 0)
    (m : ℕ) (δ : Pos) :
    let K := registeredJointCurvature T m δ
    0 ≤ K ∧ ∀ x ∈ T.body, ∀ u v : X, ForcingJet m δ T.chart.target {x}
      (T.spatialSite.sourceProjection site.reference site.σ u v)
      ((max (dist x z) (δ:ℝ))^2 * K * (‖u‖*‖v‖)) := by
  intro K
  let A := registeredJointForm T
  obtain ⟨sa,off,read⟩ := registered_joint_form_data T
  obtain ⟨a₀,a₁⟩ := zero
  have sd : ContDiff ℝ ∞ (fderiv ℝ A) := sa.fderiv_right (m:=∞) (by simp)
  have se := sd.fderiv_right (m:=∞) (by simp)
  have compact : IsCompact T.body := primaryCutoffBody_compact T.cutoff T.compact T.center T.width
  have jet : ForcingJet (m-2) δ univ T.body (fderiv ℝ (fderiv ℝ A)) K :=
    (registered_window_jet (m-2) δ _ _ _ compact isOpen_univ (subset_univ _) se.contDiffOn).1
  have kp := jet.budget.2.1
  have bound (y : X) : ‖fderiv ℝ (fderiv ℝ A) y‖ ≤ K := by
    by_cases hy : y ∈ T.body
    · simpa [norm_iteratedFDeriv_zero] using jet.budget.2.2 0 (by omega) y hy
    have e : fderiv ℝ A =ᶠ[𝓝 y] 0 := by
      filter_upwards [(off y hy).fderiv (𝕜:=ℝ)] with t ht
      simpa [A] using ht
    rw [e.fderiv_eq]
    simpa using kp
  refine ⟨kp,?_⟩
  intro x hx u v
  let r := max (dist x z) (δ:ℝ)
  have rp : 0 < r := δ.property.trans_le (le_max_right _ _)
  have hit : x ∈ Metric.closedBall z r := Metric.mem_closedBall.mpr (le_max_left _ _)
  have low (y : X) (hy : y ∈ Metric.closedBall z r) : ‖fderiv ℝ A y‖ ≤ K*r := by
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => sd.differentiable (by simp) t) (fun t _ => bound t)
      (Metric.mem_closedBall_self rp.le) hy
    rw [show fderiv ℝ A z = 0 from a₁,sub_zero,← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) kp)
  have base : ‖A x‖ ≤ r^2*K := by
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => sa.differentiable (by simp) t) low (Metric.mem_closedBall_self rp.le) hit
    rw [show A z = 0 from a₀,sub_zero,← dist_eq_norm] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hit)
      (mul_nonneg kp rp.le)).trans (le_of_eq (by ring)))
  have sub := singleton_subset_iff.mpr (T.target hx)
  have paid : ForcingJet m δ T.chart.target {x} A (r^2*K) := by
    refine ⟨sa.contDiffOn,sa.contDiffOn.of_le (by simp),by positivity,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    have small : (δ:ℝ) ≤ r := le_max_right _ _
    match k, hk with
    | 0, _ => simpa [norm_iteratedFDeriv_zero] using base
    | 1, _ =>
      rw [norm_iteratedFDeriv_one,pow_one]
      exact (mul_le_mul small (low x hit) (norm_nonneg _) rp.le).trans (le_of_eq (by ring))
    | k+2, hk =>
      rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,pow_add]
      have cap := jet.budget.2.2 k (by omega) x hx
      rw [mul_comm ((δ:ℝ)^k) ((δ:ℝ)^2),mul_assoc]
      exact (mul_le_mul (pow_le_pow_left₀ δ.property.le small 2) cap
          (mul_nonneg (pow_nonneg δ.property.le _) (norm_nonneg _)) (sq_nonneg _))
  exact ForcingJet.congr T.chart.open_target sub
    (ForcingJet.bilinear_component T.chart.open_target sub paid u v) (read u v)

#print axioms registered_joint_off_center_of_zero

set_option maxHeartbeats 5800000 in
theorem registered_joint_off_center {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (inside : z ∈ T.body)
    (core : ∀ δ u v, ForcingJet 1 δ T.chart.target {z}
      (T.spatialSite.sourceProjection site.reference site.σ u v) 0)
    (m : ℕ) (δ : Pos) :
    let K := registeredJointCurvature T m δ
    0 ≤ K ∧ ∀ x ∈ T.body, ∀ u v : X, ForcingJet m δ T.chart.target {x}
      (T.spatialSite.sourceProjection site.reference site.σ u v)
      ((max (dist x z) (δ:ℝ))^2 * K * (‖u‖*‖v‖)) := by
  exact registered_joint_off_center_of_zero T z (registered_joint_zero T z inside core) m δ

#print axioms registered_joint_off_center

/-- Every order of the joint form vanishes on the closure of the
complement of the body, including its boundary in the chart. -/
theorem registered_joint_boundary {site : Site} (T : FixedGaussianMaterial site)
    (z : X) (hz : z ∈ T.chart.target) (edge : z ∉ interior T.body) :
    ∀ (m : ℕ) (δ : Pos) (u v : X), ForcingJet m δ T.chart.target {z}
      (T.spatialSite.sourceProjection site.reference site.σ u v) 0 := by
  let A := registeredJointForm T
  obtain ⟨sa,off,read⟩ := registered_joint_form_data T
  have adherent : z ∈ closure ((T.body)ᶜ) := by rw [closure_compl]; exact edge
  have sub := singleton_subset_iff.mpr hz
  intro m δ u v
  have jet : ForcingJet m δ T.chart.target {z} A 0 := by
    refine ⟨sa.contDiffOn,sa.contDiffOn.of_le (by simp),le_rfl,?_⟩
    intro k _ x hx
    rw [mem_singleton_iff.mp hx]
    have outside : EqOn (iteratedFDeriv ℝ k A) (fun _ => 0) ((T.body)ᶜ) := by
      intro y hy
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
        ((off y hy).iteratedFDeriv ℝ k).eq_of_nhds
    have gone : iteratedFDeriv ℝ k A z = 0 :=
      outside.closure (sa.continuous_iteratedFDeriv (m:=k) (by simp)) continuous_const adherent
    rw [gone,norm_zero,mul_zero] <;> exact le_rfl
  have pair := ForcingJet.bilinear_component T.chart.open_target sub jet u v
  rw [zero_mul] at pair
  exact ForcingJet.congr T.chart.open_target sub pair (read u v)

#print axioms registered_joint_boundary

/-- Equality of the two actual velocities preserves the original charged
mean at the center, even when that center is on the edge of a mask. -/
theorem registered_joint_center_gram {site : Site} (B U : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (home : U.center = B.center)
    (dr : fderiv ℝ U.nativeReal B.center = fderiv ℝ (B.masked mask sm).nativeReal B.center)
    (di : fderiv ℝ U.nativeImag B.center = fderiv ℝ (B.masked mask sm).nativeImag B.center)
    (u v : X) :
    chargedMaskedGram U (fun _ => 1) 0 u v = chargedMaskedGram B mask 0 u v := by
  let gram := fun (A : FixedGaussianMaterial site) (y : X) =>
    (1/2:ℝ)*(inner ℝ (fderiv ℝ A.nativeReal y u) (fderiv ℝ A.nativeReal y v) +
      inner ℝ (fderiv ℝ A.nativeImag y u) (fderiv ℝ A.nativeImag y v))
  have evalAt (A : FixedGaussianMaterial site) (g : X → ℝ) (sg : ContDiff ℝ ∞ g) :
      gram (A.masked g sg) A.center = chargedMaskedGram A g 0 u v := by
    have hit : gram (A.masked g sg) (A.center + (A.width:ℝ) • (0:X)) =
        chargedMaskedGram A g 0 u v := (Endpoint.charged_masked_native_estimate A g sg 0 u v).1
    rwa [smul_zero,add_zero] at hit
  let one : X → ℝ := fun _ => 1
  have sone : ContDiff ℝ ∞ one := contDiff_const
  have id (A : FixedGaussianMaterial site) : A.masked one sone = A := by
    have unit : (fun y : X => one (A.center + (A.width:ℝ) • y)) * A.cutoff = A.cutoff := by
      funext y
      exact one_mul _
    cases A
    unfold FixedGaussianMaterial.masked
    congr 1
    exact unit
  change chargedMaskedGram U one 0 u v = _
  rw [←evalAt U one sone,←evalAt B mask sm,id U,home]
  unfold gram
  rw [dr,di]

#print axioms registered_joint_center_gram

/-- Uniform material receipt for the masked packet before and after the
core correction. A zero value of the mask retains the complete old field. -/
def RegisteredJointReceipt {site : Site} (B : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (N₀ : ℕ) (K : ℝ)
    (U : FixedGaussianMaterial site) : Prop :=
  let z := B.center
  let d := B.width
  let T := B.masked mask sm
  let F := site.reference ∘ (T.chart.symm : X → M)
  let J := fderiv ℝ F z
  let «D» := fderiv ℝ T.nativeReal z
  let H₀ := fderiv ℝ (fderiv ℝ F) z
  (mask z = 0 → U = T ∧ ∀ (m : ℕ) (δ : Pos) (u v : X), ForcingJet m δ U.chart.target {z}
    (U.spatialSite.sourceProjection site.reference site.σ u v) 0) ∧
  U.source = T.source ∧ U.center = z ∧ U.width = d ∧
  U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
  U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
  fderiv ℝ U.nativeReal z = «D» ∧ fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
  registeredTransitionShape U N₀ ≤ registeredTransitionShape T N₀ +
    K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
      registeredTransitionShape T (N₀+1) * ‖H₀‖) ∧
  ∀ (δ : Pos) (u v : X), ForcingJet 1 δ U.chart.target {z}
    (U.spatialSite.sourceProjection site.reference site.σ u v) 0

set_option maxHeartbeats 19000000 in
/-- Choose the repair constant before any active packet, and one field
per repeated angle before evaluating any derivative. The original mean
is preserved at the center. On the whole body we retain the actual
curvature cost of that same field. -/
theorem ReachedGaussianPartition.registered_uniform_joint_packet_compact (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    ∃ (U : Fin atoms.count → FixedGaussianMaterial site)
        (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        ((registeredCoreProfile A true = registeredCoreProfile (B.masked mask sm) true ∧
          RegisteredJointCross (B.masked mask sm) A) ∧
          tsupport (registeredCoreProfile A false - registeredCoreProfile (B.masked mask sm) false) ⊆
            Metric.closedBall (0:X) 4) ∧
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        ∀ (m : ℕ) (δ : Pos), let C := registeredJointCurvature A m δ
          0 ≤ C ∧ ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
            (A.spatialSite.sourceProjection site.reference site.σ u v)
            ((max (dist y z) (δ:ℝ))^2 * C * (‖u‖*‖v‖)) := by
  classical
  intro K
  obtain ⟨kp,repair⟩ := E₀.registered_uniform_compact_at_price R N₀ w bumps
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms jac strength jp sp weight α ha floor
  intro G d Q plan good active pick mask sm
  have small : h₀ ≤ 1 := by
    have dx : 0 < x := by
      rcases band with h | h <;> rw [h] <;> linarith only [par.beta_pos,blockExponent_pos stage]
    exact le_of_not_gt fun h =>
      (Real.one_lt_rpow h dx).not_ge (Real.sqrt_le_one.mp admitted.1)
  let receipt := fun θ (A : FixedGaussianMaterial site) =>
    let T := (pick θ).masked mask sm
    ((registeredCoreProfile A true = registeredCoreProfile T true ∧ RegisteredJointCross T A) ∧
      tsupport (registeredCoreProfile A false - registeredCoreProfile T false) ⊆
        Metric.closedBall (0:X) 4) ∧
      RegisteredJointReceipt (pick θ) mask sm N₀ K A
  have available (θ : (R i.val).packet.commonBody) (hit : θ ∈ range atoms.point) :
      ∃ U, receipt θ U := by
    obtain ⟨j,rfl⟩ := hit
    by_cases live : mask z ≠ 0
    · obtain ⟨U,split,price⟩ := repair order i a par band hp admitted z hz atoms j small ha floor live
      exact ⟨U,split,fun dead => (live dead).elim,price⟩
    have dead := not_not.mp live
    let B := pick (atoms.point j)
    let T := B.masked mask sm
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ F z
    let «D» := fderiv ℝ T.nativeReal z
    let H₀ := fderiv ℝ (fderiv ℝ F) z
    have boundary : z ∉ interior T.body := by
      have round : Function.support mask = Metric.ball (R i.val).center (4*(w:ℝ)) :=
        E₀.registered_round_mask R i w bumps
      have held : T.body ⊆ tsupport mask := fun _ hy => (B.masked_body_subset mask sm hy).2
      have sub : T.body ⊆ Metric.closedBall (R i.val).center (4*(w:ℝ)) := by
        refine held.trans (closure_minimal ?_ Metric.isClosed_closedBall)
        rw [round]
        exact Metric.ball_subset_closedBall
      intro hi
      have hit := interior_mono sub hi
      have rp : 0 < 4*(w:ℝ) := mul_pos (by norm_num) w.property
      rw [interior_closedBall _ rp.ne',←round] at hit
      exact (show mask z ≠ 0 from hit) dead
    have mem : z ∈ T.chart.target := (E₀.equation R i).inside hz
    have samePrice : registeredTransitionShape T N₀ ≤ registeredTransitionShape T N₀ +
        K*(‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
          registeredTransitionShape T (N₀+1) * ‖H₀‖) := by
      obtain ⟨data,_,profile⟩ := registered_transition_material T (N₀+1)
      have nextPrice : 0 ≤ registeredTransitionShape T (N₀+1) := data.profile.2.trans_eq profile
      exact le_add_of_nonneg_right (mul_nonneg kp (mul_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg d.property.le (norm_nonneg _)))
          nextPrice) (norm_nonneg _)))
    have zero := registered_joint_boundary T z mem boundary
    have cross : RegisteredJointCross T T := by intro x y; simp
    have empty : tsupport (registeredCoreProfile T false - registeredCoreProfile T false) ⊆
        Metric.closedBall (0:X) 4 := by
      rw [sub_self]
      intro x hx
      have off : (0 : X → Y) =ᶠ[𝓝 x] 0 := Eventually.of_forall fun _ => rfl
      exact (notMem_tsupport_iff_eventuallyEq.mpr off hx).elim
    exact ⟨T,⟨⟨rfl,cross⟩,empty⟩,fun _ => ⟨rfl,zero⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,samePrice,zero 1⟩
  let one : X → ℝ := fun _ => 1
  have sone : ContDiff ℝ ∞ one := contDiff_const
  have id (A : FixedGaussianMaterial site) : A.masked one sone = A := by
    have unit : (fun y : X => one (A.center + (A.width:ℝ) • y)) * A.cutoff = A.cutoff := by
      funext y
      exact one_mul _
    cases A
    unfold FixedGaussianMaterial.masked
    congr 1
    exact unit
  obtain ⟨U,P,paid,same,read⟩ := registered_primary_marked_cell (site:=site) atoms one sone
    jac strength jp sp receipt available
  refine ⟨U,P,same,?_⟩
  intro j B A amp
  have place := read j
  try dsimp only at place
  rw [id] at place
  have got : RegisteredJointReceipt B mask sm N₀ K A := (paid j).2
  refine ⟨(paid j).1,got,place.1,place.2.1,?_,place.2.2,?_⟩
  · obtain ⟨_,home,center,_,_,_,_,_,_,dr,di,_,_⟩ := got
    have mem : z ∈ A.chart.target := by
      rw [FixedGaussianMaterial.chart,home]
      exact (E₀.equation R i).inside hz
    have align : A.center = z := center
    have equal := registered_joint_center_gram B A mask sm center dr di
    intro u v
    have loc : primaryOffset A.center A.width z = 0 := by simp [primaryOffset,align]
    exact (place.2.2 z mem u v).trans (congrArg
      (fun t : ℝ => atoms.weight j*(jac*strength)*t)
      ((congrArg (fun y => chargedMaskedGram A one y u v) loc).trans (equal u v)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,core⟩ := got
  have zeros : registeredJointForm A z = 0 ∧ fderiv ℝ (registeredJointForm A) z = 0 := by
    by_cases inside : z ∈ A.body
    · exact registered_joint_zero A z inside core
    have off := (registered_joint_form_data A).2.1 z inside
    exact ⟨off.eq_of_nhds,by rw [off.fderiv_eq]; simp⟩
  exact registered_joint_off_center_of_zero A z zeros

#print axioms ReachedGaussianPartition.registered_uniform_joint_packet_compact

set_option maxHeartbeats 7500000 in
theorem ReachedGaussianPartition.registered_uniform_joint_packet_diagonal (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    ∃ (U : Fin atoms.count → FixedGaussianMaterial site)
        (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        (registeredCoreProfile A true = registeredCoreProfile (B.masked mask sm) true ∧
          RegisteredJointCross (B.masked mask sm) A) ∧
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        ∀ (m : ℕ) (δ : Pos), let C := registeredJointCurvature A m δ
          0 ≤ C ∧ ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
            (A.spatialSite.sourceProjection site.reference site.σ u v)
            ((max (dist y z) (δ:ℝ))^2 * C * (‖u‖*‖v‖)) := by
  intro K
  obtain ⟨kp,buy⟩ := E₀.registered_uniform_joint_packet_compact R N₀ w bumps
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms jac strength jp sp weight α ha floor
  intro G d Q plan good active pick mask sm
  obtain ⟨U,P,same,paid⟩ := buy order i a par band hp admitted z hz atoms jac strength jp sp ha floor
  exact ⟨U,P,same,fun j => ⟨(paid j).1.1,(paid j).2⟩⟩

#print axioms ReachedGaussianPartition.registered_uniform_joint_packet_diagonal

set_option maxHeartbeats 19000000 in
/-- Choose the repair constant before any active packet, and one field
per repeated angle before evaluating any derivative. The original mean
is preserved at the center. On the whole body we retain the actual
curvature cost of that same field. -/
theorem ReachedGaussianPartition.registered_uniform_joint_packet_at_price (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    let K := registeredJointConstant (M:=M) (n:=n) (L:=L) N₀
    0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    ∃ (U : Fin atoms.count → FixedGaussianMaterial site)
        (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        ∀ (m : ℕ) (δ : Pos), let C := registeredJointCurvature A m δ
          0 ≤ C ∧ ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
            (A.spatialSite.sourceProjection site.reference site.σ u v)
            ((max (dist y z) (δ:ℝ))^2 * C * (‖u‖*‖v‖)) := by

  intro K
  obtain ⟨kp,buy⟩ := E₀.registered_uniform_joint_packet_diagonal R N₀ w bumps
  refine ⟨kp,?_⟩
  intro order i a stage par x h₀ band hp admitted z hz atoms jac strength jp sp weight α ha floor
  intro G d Q plan good active pick mask sm
  obtain ⟨U,P,same,paid⟩ := buy order i a par band hp admitted z hz atoms jac strength jp sp ha floor
  exact ⟨U,P,same,fun j => (paid j).2⟩

#print axioms ReachedGaussianPartition.registered_uniform_joint_packet_at_price

set_option maxHeartbeats 19000000 in
/-- Choose the repair constant before any active packet, and one field
per repeated angle before evaluating any derivative. The original mean
is preserved at the center. On the whole body we retain the actual
curvature cost of that same field. -/
theorem ReachedGaussianPartition.registered_uniform_joint_packet (N₀ : ℕ) (w : Pos)
    (bumps : E₀.PhysicalBumps R w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (hp : 0 < h₀) (admitted : E₀.admitsBand R order par x h₀ i a)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    {weight α : ℝ} (ha : 0 < α)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α),
    let G := E₀.gaussian R order i
    let d : Pos := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let plan := Q.plan a
    let good : (d:ℝ) ∈ Ioc 0 plan.cap :=
      ⟨d.property,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
    let active : z ∈ plan.tube.centerWindow := plan.tube.centers (subset_closure hz)
    let pick := plan.selected (d:ℝ) good z active
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let sm : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
    ∃ (U : Fin atoms.count → FixedGaussianMaterial site)
        (P : GlobalSamplingPrimary ((R i.val).packet.commonBody) n M),
      (∀ j k, atoms.point j = atoms.point k → U j = U k) ∧
      ∀ j, let B := pick (atoms.point j)
        let A := U j
        let amp := Real.sqrt jac * Real.sqrt (atoms.weight j * strength)
        RegisteredJointReceipt B mask sm N₀ K A ∧
        (atoms.positions P).realPosition j = amp • A.onManifold A.nativeReal ∧
        (atoms.positions P).imagPosition j = amp • A.onManifold A.nativeImag ∧
        (∀ u v : X, (atoms.positions P).chartMean A.chart j z u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram B mask 0 u v) ∧
        (∀ y ∈ A.chart.target, ∀ u v : X, (atoms.positions P).chartMean A.chart j y u v =
          (atoms.weight j*(jac*strength))*chargedMaskedGram A (fun _ => 1)
            (primaryOffset A.center A.width y) u v) ∧
        ∀ (m : ℕ) (δ : Pos), let C := registeredJointCurvature A m δ
          0 ≤ C ∧ ∀ y ∈ A.body, ∀ u v : X, ForcingJet m δ A.chart.target {y}
            (A.spatialSite.sourceProjection site.reference site.σ u v)
            ((max (dist y z) (δ:ℝ))^2 * C * (‖u‖*‖v‖)) := by
  exact ⟨registeredJointConstant (M:=M) (n:=n) (L:=L) N₀,E₀.registered_uniform_joint_packet_at_price R N₀ w bumps⟩

#print axioms ReachedGaussianPartition.registered_uniform_joint_packet

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
