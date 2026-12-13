import CriticalEmbedding.Feedback.UniformCore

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

section QuarterGauge

private theorem registered_quarter_first {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (sm : ContDiff ℝ ∞ f) {S : ℝ} (nn : 0 ≤ S)
    (top : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ S) (x : X) :
    ‖f x - f 0 - fderiv ℝ f 0 x‖ ≤ S*‖x‖^2 := by
  let L := fderiv ℝ f 0
  let g := f - (L : X → V)
  have reg := sm.fderiv_right (m:=∞) (by simp)
  have dg (y : X) : HasFDerivAt g (fderiv ℝ f y - L) y :=
    (sm.differentiable (by simp) y).hasFDerivAt.sub L.hasFDerivAt
  have bound (y : X) (hy : y ∈ Metric.closedBall (0:X) ‖x‖) : ‖fderiv ℝ g y‖ ≤ S*‖x‖ := by
    rw [(dg y).fderiv]
    have h := (convex_closedBall (0:X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => reg.differentiable (by simp) t) (fun t _ => top t)
      (Metric.mem_closedBall_self (norm_nonneg x)) hy
    rw [← dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) nn)
  have h := (convex_closedBall (0:X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (dg t).differentiableAt) bound (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0:X) ‖x‖ by simp)
  simpa only [g,L,Pi.sub_apply,map_zero,sub_zero,sub_right_comm (f x) (fderiv ℝ f 0 x),
    mul_assoc,pow_two] using h

private theorem registered_quarter_second (f : X → Y) (sm : ContDiff ℝ ∞ f) {S : ℝ} (nn : 0 ≤ S)
    (top : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ S) (x : X) :
    let H := fderiv ℝ (fderiv ℝ f) 0
    ‖f x - f 0 - fderiv ℝ f 0 x - (1/2:ℝ) • H x x‖ ≤ S*‖x‖^3 := by
  intro H
  let L := fderiv ℝ f 0
  let q := fun t => (1/2:ℝ) • H t t
  have sym (u v : X) : H u v = H v u := ((sm.contDiffAt (x:=0)).isSymmSndFDerivAt (by simp)).eq u v
  have dq (t : X) : HasFDerivAt q (H t) t := by
    have dh := (H.hasFDerivAt (x:=t)).differentiableAt
    have pair : DifferentiableAt ℝ (fun x => H x x) t := dh.clm_apply differentiableAt_id
    have d : DifferentiableAt ℝ q t := pair.const_smul _
    have eq : fderiv ℝ q t = H t := by
      ext u : 1
      unfold q
      rw [(pair.hasFDerivAt.const_smul (1/2:ℝ)).fderiv,ContinuousLinearMap.smul_apply,
        fderiv_clm_apply dh differentiableAt_id]
      simp [H.hasFDerivAt.fderiv,sym u t] <;> module
    exact eq ▸ d.hasFDerivAt
  let g := (f - (L : X → Y)) - q
  have dg (t : X) : HasFDerivAt g (fderiv ℝ f t - L - H t) t :=
    ((sm.differentiable (by simp) t).hasFDerivAt.sub L.hasFDerivAt).sub (dq t)
  have bound (t : X) (ht : t ∈ Metric.closedBall (0:X) ‖x‖) : ‖fderiv ℝ g t‖ ≤ S*‖x‖^2 := by
    rw [(dg t).fderiv]
    have h : ‖t‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall] using ht
    exact (registered_quarter_first _ (sm.fderiv_right (m:=∞) (by simp)) nn top t).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) nn)
  have h := (convex_closedBall (0:X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (dg t).differentiableAt) bound (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0:X) ‖x‖ by simp)
  rw [show g x - g 0 = f x - f 0 - fderiv ℝ f 0 x - (1/2:ℝ) • H x x by
    simp only [g,L,q,Pi.sub_apply,map_zero,ContinuousLinearMap.zero_apply,smul_zero]; abel,
    sub_zero,mul_assoc,← pow_succ] at h
  exact h

private theorem registered_quarter_even (P Q : X → Y) (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    {S : ℝ} (nn : 0 ≤ S)
    (tp : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ P)) y‖ ≤ S)
    (tq : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) y‖ ≤ S)
    (d : Pos) (u x : X) :
    let B := fun y => P y + (d:ℝ) • fderiv ℝ Q y u
    let H := fderiv ℝ (fderiv ℝ P) 0
    ‖B x+B (-x)-(2:ℝ) • B 0-H x x‖ ≤
      2*S*‖x‖^2*(‖x‖+(d:ℝ)*‖u‖) := by
  intro B H
  let A := fun y => P y - P 0 - fderiv ℝ P 0 y - (1/2:ℝ) • H y y
  let L := fderiv ℝ Q
  let R := fun y => L y - L 0 - fderiv ℝ L 0 y
  have ap (y : X) : ‖A y‖ ≤ S*‖y‖^3 := registered_quarter_second P sp nn tp y
  have ar (y : X) : ‖R y‖ ≤ S*‖y‖^2 :=
    registered_quarter_first L (sq.fderiv_right (m:=∞) (by simp)) nn tq y
  have eq : B x+B (-x)-(2:ℝ) • B 0-H x x =
      (A x+A (-x))+(d:ℝ) • ((R x+R (-x)) u) := by
    simp only [A,B,R,L,map_neg,ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,neg_neg]
    module
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (ap x) (ap (-x))))
    (mul_le_mul_of_nonneg_left (((R x+R (-x)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (ar x) (ar (-x))))
        (norm_nonneg u))) d.property.le)).trans_eq (by rw [norm_neg]; ring)

def registeredQuarterColumn {site : Site} (T : FixedGaussianMaterial site) (u y : X) : Y :=
  registeredCoreProfile T false y + (T.width:ℝ) • fderiv ℝ (registeredCoreProfile T true) y u

private theorem registered_quarter_row {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) (y : X) :
    let x := T.center+(T.width:ℝ) • y
    let t := GaussianPrimary.phase T.frequency T.center x/(T.width:ℝ)^2
    let B := registeredQuarterColumn T u y
    (Real.cos t = 0 → fderiv ℝ T.nativeReal x u = -(Real.sin t) • B) ∧
    (t = 0 → fderiv ℝ T.nativeImag x u = B) := by
  intro x t B
  have dp : DifferentiableAt ℝ T.realShape y := (T.regular.smul T.cosine_regular).differentiable (by simp) y
  have dq : DifferentiableAt ℝ T.imagShape y := (T.regular.smul T.sine_regular).differentiable (by simp) y
  have col : fderiv ℝ (registeredCoreProfile T true) y u =
      GaussianPrimary.envelope y • GaussianPrimary.envelopeRow T.imagShape y u := by
    change fderiv ℝ (fun a => GaussianPrimary.envelope a • T.imagShape a) y u = _
    rw [fderiv_fun_smul (GaussianPrimary.envelope_smooth.differentiable (by simp) y) dq]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply,GaussianPrimary.envelope_derivative]
    unfold GaussianPrimary.envelopeRow
    module
  have eq : B = GaussianPrimary.envelope y • GaussianPrimary.imagRow T.frequency T.realShape
      T.imagShape T.width y u := by
    unfold B registeredQuarterColumn
    rw [col]
    change GaussianPrimary.envelope y • T.realShape y + _ = _
    rw [GaussianPrimary.imagRow,axis,one_smul,smul_add,smul_comm (T.width:ℝ)]
    exact add_comm _ _
  have h := GaussianPrimary.position_derivatives T.frequency T.realShape T.imagShape
    T.width.property.ne' T.center y u dp dq
  let R := GaussianPrimary.realRow T.frequency T.realShape T.imagShape T.width y u
  let I := GaussianPrimary.imagRow T.frequency T.realShape T.imagShape T.width y u
  have left : fderiv ℝ T.nativeReal x u =
      GaussianPrimary.envelope y • (Real.cos t • R - Real.sin t • I) := h.1
  have right : fderiv ℝ T.nativeImag x u =
      GaussianPrimary.envelope y • (Real.sin t • R + Real.cos t • I) := h.2
  constructor
  · intro zero
    rw [left,zero,zero_smul,zero_sub,smul_neg,smul_comm (GaussianPrimary.envelope y),neg_smul,eq] <;> rfl
  intro zero
  rw [right,zero,Real.sin_zero,Real.cos_zero,zero_smul,one_smul,zero_add,eq] <;> rfl

set_option maxHeartbeats 6600000 in
/-- Both quadratures are allowed to vary. At the two quarter points
all affine terms in the imaginary derivative cancel identically. -/
theorem registered_quarter_difference {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) :
    let z := T.center
    let d := (T.width:ℝ)
    let a := d*(Real.pi/2)
    let y := a • u
    let «D» := fun x => fderiv ℝ T.nativeReal x u
    let I := fderiv ℝ T.nativeImag z u
    let H := fderiv ℝ (fderiv ℝ (registeredCoreProfile T false)) 0
    let S := registeredTransitionShape T 2
    ‖«D» (z+d • y) - «D» (z+d • (-y)) + (2:ℝ) • I + a^2 • H u u‖ ≤
      2*S*‖y‖^2*(‖y‖+d*‖u‖) := by
  intro z d a y «D» I H S
  let B := registeredQuarterColumn T u
  let t := fun v => GaussianPrimary.phase T.frequency z (z+d • v)/d^2
  have pos : 0 < d := T.width.property
  have tp : t y = Real.pi/2 := by
    simp only [t,y,a,GaussianPrimary.phase,add_sub_cancel_left,map_smul,axis,smul_eq_mul]
    field_simp [pos.ne'] <;> ring
  have tq : t (-y) = -(Real.pi/2) := by
    rw [← tp]
    simp [t,GaussianPrimary.phase]
  have once (v : X) (zero : Real.cos (t v) = 0) :
      «D» (z+d • v) = -(Real.sin (t v)) • B v := (registered_quarter_row T u axis v).1 zero
  have plus : «D» (z+d • y) = -B y := by
    rw [once y (by rw [tp,Real.cos_pi_div_two]),tp,Real.sin_pi_div_two,neg_one_smul]
  have minus : «D» (z+d • (-y)) = B (-y) := by
    rw [once (-y) (by rw [tq,Real.cos_neg,Real.cos_pi_div_two]),tq,Real.sin_neg,Real.sin_pi_div_two,
      neg_neg,one_smul]
  have center : I = B 0 := by
    have h := (registered_quarter_row T u axis 0).2 (by simp [GaussianPrimary.phase])
    simpa only [smul_zero,add_zero] using h
  have left := (registered_profile_global T 2 false).2
  have right := (registered_profile_global T 2 true).2
  have top (im : Bool) (x : X) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (registeredCoreProfile T im))) x‖ ≤ S := by
    have h := (registered_profile_global T 2 im).2.budget.2.2 3 le_rfl x (mem_univ _)
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
    simpa using h
  have bill := registered_quarter_even (registeredCoreProfile T false) (registeredCoreProfile T true)
    (contDiffOn_univ.mp left.smooth) (contDiffOn_univ.mp right.smooth)
    left.budget.2.1 (top false) (top true) T.width u y
  have yy : H y y = a^2 • H u u := by simp only [y,map_smul,ContinuousLinearMap.smul_apply,smul_smul,pow_two]
  rw [plus,minus,center,← yy,show -B y - B (-y) + (2:ℝ) • B 0 + H y y =
      -(B y + B (-y) - (2:ℝ) • B 0 - H y y) by abel,norm_neg]
  exact bill

#print axioms registered_quarter_difference

private theorem registered_quarter_acc {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) :
    let z := T.center
    let d := (T.width:ℝ)
    let I := fderiv ℝ T.nativeImag z u
    let H := fderiv ℝ (fderiv ℝ (registeredCoreProfile T false)) 0
    let E := fderiv ℝ (fderiv ℝ T.nativeReal) z
    H u u = E u u + (d^2)⁻¹ • ((2:ℝ) • I - registeredCoreProfile T false 0) := by
  intro z d I H E
  have center : I = registeredQuarterColumn T u 0 := by
    have h := (registered_quarter_row T u axis 0).2 (by simp [GaussianPrimary.phase])
    simpa only [smul_zero,add_zero] using h
  have acc := registered_core_acceleration T u u
  dsimp only at acc
  rw [ContinuousLinearMap.smul_apply,axis,smul_eq_mul,mul_one] at acc
  have pos : d ≠ 0 := T.width.property.ne'
  let P := registeredCoreProfile T false 0
  let B := fderiv ℝ (registeredCoreProfile T true) 0 u
  have exactE : E u u = H u u - (d⁻¹*d⁻¹) • P - (d⁻¹ • B + d⁻¹ • B) := acc
  change H u u = E u u + (d^2)⁻¹ • ((2:ℝ) • I - P)
  rw [exactE,show I = P + d • B from center]
  have cancel : (d^2)⁻¹*d = d⁻¹ := by field_simp [pos]
  have square : (d^2)⁻¹ = d⁻¹*d⁻¹ := by rw [pow_two,mul_inv_rev]
  rw [smul_sub,smul_comm _ (2:ℝ),smul_add,smul_smul _ d,cancel,square]
  module


/-- The obstruction is a scalar of the original value and the two
central velocities. Every same-carrier perturbation fixing those three
pieces of data has exactly the same obstruction. -/
def registeredQuarterLoad {site : Site} (T : FixedGaussianMaterial site) (u : X) : ℝ :=
  let z := T.center
  let d := (T.width:ℝ)
  let a := d*(Real.pi/2)
  let F := site.reference ∘ (T.chart.symm : X → M)
  let J := fderiv ℝ F z u
  let H := fderiv ℝ (fderiv ℝ F) z u u
  let «D» := fderiv ℝ T.nativeReal z u
  let I := fderiv ℝ T.nativeImag z u
  let V := (d^2)⁻¹ • T.nativeReal z
  site.σ⁻¹ * (a^2*inner ℝ H «D» - 2*inner ℝ J I -
    a^2*(d^2)⁻¹*inner ℝ J ((2:ℝ) • I - V))

theorem registered_quarter_invariant {site : Site} (B T : FixedGaussianMaterial site)
    (src : T.source = B.source) (cen : T.center = B.center) (wid : T.width = B.width)
    (val : T.nativeReal B.center = B.nativeReal B.center)
    (dr : fderiv ℝ T.nativeReal B.center = fderiv ℝ B.nativeReal B.center)
    (di : fderiv ℝ T.nativeImag B.center = fderiv ℝ B.nativeImag B.center) :
    registeredQuarterLoad T = registeredQuarterLoad B := by
  have chart : T.chart = B.chart := by rw [FixedGaussianMaterial.chart,src] <;> rfl
  funext u
  simp only [registeredQuarterLoad,chart,cen,wid,val,dr,di]

#print axioms registered_quarter_invariant

def registeredQuarterLoss {site : Site} (T : FixedGaussianMaterial site) (u : X) : ℝ :=
  let z := T.center
  let d := (T.width:ℝ)
  let y := (d*(Real.pi/2)) • u
  let p := z+d • y
  let q := z+d • (-y)
  let J := fun x => fderiv ℝ (site.reference ∘ (T.chart.symm : X → M)) x u
  let «D» := fun x => fderiv ℝ T.nativeReal x u
  let S := registeredTransitionShape T 2
  |site.σ⁻¹| * (‖J p + J q - (2:ℝ) • J z‖*‖«D» p‖ +
    ‖J q - J z‖*‖«D» p + «D» q‖ + ‖J z‖*(2*S*‖y‖^2*(‖y‖+d*‖u‖)))

private theorem registered_quarter_balance {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) :
    let z := T.center
    let d := (T.width:ℝ)
    let a := d*(Real.pi/2)
    let y := a • u
    let p := z+d • y
    let q := z+d • (-y)
    let F := site.reference ∘ (T.chart.symm : X → M)
    let J := fun x => fderiv ℝ F x u
    let «D» := fun x => fderiv ℝ T.nativeReal x u
    let H := fderiv ℝ (fderiv ℝ F) z u u
    let E := fderiv ℝ (fderiv ℝ T.nativeReal) z u u
    |registeredQuarterLoad T u| ≤ a^2*|site.σ⁻¹*(inner ℝ H («D» z)+inner ℝ (J z) E)| +
      |site.σ⁻¹*inner ℝ (J z) («D» p - «D» q)| +
      |site.σ⁻¹| * (‖J z‖*(2*registeredTransitionShape T 2*‖y‖^2*(‖y‖+d*‖u‖))) := by
  intro z d a y p q F J «D» H E
  let I := fderiv ℝ T.nativeImag z u
  let V := registeredCoreProfile T false 0
  let W := fderiv ℝ (fderiv ℝ (registeredCoreProfile T false)) 0 u u
  let R := «D» p - «D» q + (2:ℝ) • I + a^2 • W
  have origin : T.nativeReal z = d^2 • V := by
    rw [registered_K_rotation T]
    simp [z,d,V,GaussianPrimary.phase,GaussianPrimary.offset]
  have val : (d^2)⁻¹ • T.nativeReal z = V := by
    rw [origin,inv_smul_smul₀ (pow_ne_zero 2 T.width.property.ne')]
  have acc : W = E + (d^2)⁻¹ • ((2:ℝ) • I - V) := registered_quarter_acc T u axis
  have eq : registeredQuarterLoad T u =
      a^2*(site.σ⁻¹*(inner ℝ H («D» z)+inner ℝ (J z) E)) +
      site.σ⁻¹*inner ℝ (J z) («D» p-«D» q) - site.σ⁻¹*inner ℝ (J z) R := by
    change site.σ⁻¹*(a^2*inner ℝ H («D» z)-2*inner ℝ (J z) I -
      a^2*(d^2)⁻¹*inner ℝ (J z) ((2:ℝ) • I - (d^2)⁻¹ • T.nativeReal z)) = _
    rw [val]
    simp only [R,acc,inner_add_right,real_inner_smul_right]
    ring
  have triangle (x y : ℝ) : |x-y| ≤ |x| + |y| := by simpa only [Real.norm_eq_abs] using norm_sub_le x y
  rw [eq]
  apply (triangle _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (registered_quarter_difference T u axis) (norm_nonneg _))) (abs_nonneg _)

/-- A numerical certificate excluding the *full* target estimate for a
specified mark. It charges measured second differences, with no lower
bound on the aperture, amplitude, or frequency. -/
theorem registered_quarter_exclusion {site : Site} (T : FixedGaussianMaterial site)
    (u : X) (axis : T.frequency u = 1) (m : ℕ) (grade : 1 ≤ m) (δ : Pos) (err : ℝ≥0) :
    let a := (T.width:ℝ)*(Real.pi/2)
    let price := site.amplitude^(2:ℝ)*((err:ℝ)*‖u‖*‖u‖)
    price + a^2*(price*‖u‖/(2*(δ:ℝ))) + registeredQuarterLoss T u < |registeredQuarterLoad T u| →
    ¬ (∀ x ∈ T.body, ∀ l v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ForcingJet m δ O {x}
      (T.spatialSite.sourceProjection site.reference site.σ l v)
      (site.amplitude^(2:ℝ)*((err:ℝ)*‖l‖*‖v‖))) := by
  intro a price gap paid
  let z := T.center
  let d := (T.width:ℝ)
  let y := a • u
  let p := z+d • y
  let q := z+d • (-y)
  let F := site.reference ∘ (T.chart.symm : X → M)
  let J := fun x => fderiv ℝ F x u
  let «D» := fun x => fderiv ℝ T.nativeReal x u
  let H := fderiv ℝ (fderiv ℝ F) z u u
  let E := fderiv ℝ (fderiv ℝ T.nativeReal) z u u
  have bound : |site.σ⁻¹*(inner ℝ H («D» z)+inner ℝ (J z) E)| ≤ price*‖u‖/(2*(δ:ℝ)) := by
    by_cases hit : z ∈ T.body
    · obtain ⟨O,_,_,bill⟩ := paid z hit u u
      have b := registered_radial_frozen_test T u u z (T.target hit) m grade δ O _ bill
      change (δ:ℝ)*|site.σ⁻¹*(2*(inner ℝ H («D» z)+inner ℝ (J z) E))| ≤ price*‖u‖ at b
      rw [mul_left_comm site.σ⁻¹,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
      rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) δ.property)]
      exact le_trans (le_of_eq (by ring)) b
    have off : T.nativeReal =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hit (T.spatialSite.local_support.1 h))
    have first : fderiv ℝ T.nativeReal =ᶠ[𝓝 z] 0 := by
      filter_upwards [off.fderiv (𝕜:=ℝ)] with t ht
      simpa using ht
    have dp : «D» z = 0 := by simp [«D»,first.eq_of_nhds]
    have ep : E = 0 := by simp [E,first.fderiv_eq]
    rw [dp,ep,inner_zero_right,inner_zero_right,add_zero,mul_zero,abs_zero]
    have nn : 0 ≤ price := mul_nonneg (Real.rpow_nonneg site.positive.le _) (by positivity)
    exact div_nonneg (mul_nonneg nn (norm_nonneg _)) (mul_nonneg (by norm_num) δ.property.le)
  have pair := registered_K_pair_test T m δ err u z p q (fun x hx => paid x hx u u)
  let S := registeredTransitionShape T 2
  let A := ‖J p + J q - (2:ℝ) • J z‖*‖«D» p‖ + ‖J q - J z‖*‖«D» p + «D» q‖
  let B := ‖J z‖*(2*S*‖y‖^2*(‖y‖+d*‖u‖))
  change |site.σ⁻¹ * inner ℝ (J z) («D» p-«D» q)| ≤ price + |site.σ⁻¹| * A at pair
  apply (not_le.mpr gap)
  apply (registered_quarter_balance T u axis).trans
  change _ ≤ price + a^2*(price*‖u‖/(2*(δ:ℝ))) + |site.σ⁻¹| * (A+B)
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left bound (sq_nonneg a)) pair)
    (le_refl (|site.σ⁻¹| * B))).trans_eq (by ring)

#print axioms registered_quarter_exclusion

/-- The value and both first jets must move together to remove the
quarter-wave term. The slopes are linear in physical displacement. -/
def registeredGaugeSlope (ξ b : StrongDual ℝ X) (C G : Y) : X →L[ℝ] Y :=
  (1/2:ℝ) • (ξ.smulRight C + b.smulRight G)

def registeredGaugeField (c s : X → ℝ) (z : X) (δ : ℝ)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (x : X) : Y :=
  c x • (A + δ • C₁ - L₀ (x-z)) - s x • (B - δ • C₀ - L₁ (x-z))

def registeredGaugeChange (δ c s dc ds : ℝ) (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (h u : X) : Y :=
  dc • (δ • C₁ - L₀ h) - ds • ((-δ) • C₀ - L₁ h) - c • L₀ u + s • L₁ u

theorem registered_gauge_derivative (c s : X → ℝ) (z : X) (δ : ℝ)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (x u : X)
    (dc : DifferentiableAt ℝ c x) (ds : DifferentiableAt ℝ s x) :
    fderiv ℝ (registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁) x u =
      (fderiv ℝ c x u • A - fderiv ℝ s x u • B) +
      registeredGaugeChange δ (c x) (s x) (fderiv ℝ c x u) (fderiv ℝ s x u) C₀ C₁ L₀ L₁ (x-z) u := by
  have col (a : Y) (L : X →L[ℝ] Y) : HasFDerivAt (fun t => a - L (t-z)) (-L) x := by
    simpa [Function.comp_def] using
      (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_sub a
  have diff := (dc.hasFDerivAt.smul (col (A + δ • C₁) L₀)).sub
    (ds.hasFDerivAt.smul (col (B - δ • C₀) L₁))
  rw [show fderiv ℝ (registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁) x = _ from diff.fderiv]
  simp only [registeredGaugeChange,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.neg_apply]
  module

set_option maxHeartbeats 7500000 in
/-- Insertion in the original single carrier, with the original chirp,
damping, radius, support, and two global fields. -/
theorem registered_gauge_material {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) :
    let z := T.center
    let d := T.width
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let V := fun a b => registeredGaugeField a b z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    ∃ U : FixedGaussianMaterial site, U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal = V c s ∧ U.nativeImag = V s (-c) := by
  intro z d c s V
  let A := m.realCoeff 0
  let B := m.imagCoeff 0
  let P := fun y : X => A + (d:ℝ)^2 • C₁ - L₀ ((d:ℝ) • y)
  let Q := fun y : X => B - (d:ℝ)^2 • C₀ - L₁ ((d:ℝ) • y)
  let t := fun y : X => m.chirp y y / 2
  let g := fun y : X => (GaussianPrimary.envelope y)⁻¹ * Real.exp (-(m.damping y y)/2)
  have sp : ContDiff ℝ ∞ P := contDiff_const.sub (L₀.contDiff.comp (contDiff_id.const_smul _))
  have sq : ContDiff ℝ ∞ Q := contDiff_const.sub (L₁.contDiff.comp (contDiff_id.const_smul _))
  have st : ContDiff ℝ ∞ t := (m.chirp.contDiff.clm_apply contDiff_id).div_const _
  have inv : ContDiff ℝ ∞ (fun y : X => (GaussianPrimary.envelope y)⁻¹) :=
    contDiffOn_univ.mp (GaussianPrimary.envelope_smooth.contDiffOn.inv
      (fun _ _ => (Real.exp_pos _).ne'))
  have sg : ContDiff ℝ ∞ g := inv.mul (((m.damping.contDiff.clm_apply contDiff_id).neg.div_const 2).exp)
  let R := fun y => Real.cos (t y) • P y - Real.sin (t y) • Q y
  let I := fun y => Real.sin (t y) • P y + Real.cos (t y) • Q y
  let U : FixedGaussianMaterial site := {T with
    cosine := fun y => g y • R y
    sine := fun y => g y • I y
    cosine_regular := sg.smul ((st.cos.smul sp).sub (st.sin.smul sq))
    sine_regular := sg.smul ((st.sin.smul sp).add (st.cos.smul sq))}
  let y := GaussianPrimary.offset z d
  let k := fun x => (d:ℝ)^2 * T.cutoff (y x) * Real.exp (-(m.damping (y x) (y x))/2)
  have read (f : X → Y) (x : X) :
      GaussianPrimary.positionAmplitude (fun v => T.cutoff v • (g v • f v)) z d x =
        k x • f (y x) := by
    have nz : GaussianPrimary.envelope (y x) ≠ 0 := (Real.exp_pos _).ne'
    change (d:ℝ)^2 • (GaussianPrimary.envelope (y x) • (T.cutoff (y x) •
      (g (y x) • f (y x)))) = _
    simp only [smul_smul,g,k]
    congr 1
    field_simp [nz] <;> ring
  have readR (x : X) : GaussianPrimary.positionAmplitude U.realShape z d x = k x • R (y x) :=
    read R x
  have readI (x : X) : GaussianPrimary.positionAmplitude U.imagShape z d x = k x • I (y x) :=
    read I x
  have back (x : X) : (d:ℝ) • y x = x-z := smul_inv_smul₀ d.property.ne' _
  let θ := fun x => GaussianPrimary.phase m.frequency z x/(d:ℝ)^2
  have hc (x : X) : c x = k x*Real.cos (θ x + t (y x)) := by
    simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false] <;> rfl
  have hs (x : X) : s x = k x*Real.sin (θ x + t (y x)) := by
    simp only [s,registeredGroundCarrier,one_smul,if_true] <;> rfl
  refine ⟨U,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · funext x
    change GaussianPrimary.realPosition T.frequency U.realShape U.imagShape z d x = _
    rw [freq,(GaussianPrimary.position_rotation m.frequency U.realShape U.imagShape z d x).1,
      readR,readI]
    simp only [V,registeredGaugeField,hc,hs,Real.cos_add,Real.sin_add,R,I,P,Q,back,A,B,θ]
    module
  funext x
  change GaussianPrimary.imagPosition T.frequency U.realShape U.imagShape z d x = _
  rw [freq,(GaussianPrimary.position_rotation m.frequency U.realShape U.imagShape z d x).2,
    readR,readI]
  simp only [V,registeredGaugeField,Pi.neg_apply,hc,hs,Real.cos_add,Real.sin_add,R,I,P,Q,back,A,B,θ]
  module

#print axioms registered_gauge_material

def registeredGaugeTail (F J H : X →L[ℝ] Y) (A B : Y)
    (c s : StrongDual ℝ X) (change : X → Y) (u v : X) : ℝ :=
  inner ℝ (F v - J v - H v) (c u • A - s u • B) + inner ℝ (F v - J v) (change u)

set_option maxHeartbeats 7000000 in
/-- Both orders of the symmetric product are needed. The two carrier
derivatives occur only through the slow combinations, even on the collar. -/
theorem registered_gauge_strain
    (F J H : X →L[ℝ] Y) (A B C₀ C₁ G : Y)
    (ξ b₀ b₁ : StrongDual ℝ X) (z x u v : X) (δ σ : ℝ)
    (c s : X → ℝ) (sc : DifferentiableAt ℝ c x) (ss : DifferentiableAt ℝ s x)
    (normal : ∀ w, inner ℝ (J w) A = 0 ∧ inner ℝ (J w) B = 0)
    (lift : ∀ w, σ⁻¹ * inner ℝ (J w) C₀ = b₀ w ∧
      σ⁻¹ * inner ℝ (J w) C₁ = b₁ w ∧ σ⁻¹ * inner ℝ (J w) G = ξ w)
    (pair : ∀ w, σ⁻¹ * inner ℝ (H w) A = (1/2:ℝ)*(ξ (x-z)*b₀ w + ξ w*b₀ (x-z)) ∧
      σ⁻¹ * inner ℝ (H w) B = (1/2:ℝ)*(ξ (x-z)*b₁ w + ξ w*b₁ (x-z))) :
    let L₀ := registeredGaugeSlope ξ b₀ C₀ G
    let L₁ := registeredGaugeSlope ξ b₁ C₁ G
    let V := registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁
    let dc := fderiv ℝ c x
    let ds := fderiv ℝ s x
    let change := fun w => registeredGaugeChange δ (c x) (s x) (dc w) (ds w) C₀ C₁ L₀ L₁ (x-z) w
    let tail := registeredGaugeTail F J H A B dc ds change
    let slow := fun w t => (δ*dc w+s x*ξ w)*b₁ t + (δ*ds w-c x*ξ w)*b₀ t
    σ⁻¹*(inner ℝ (F v) (fderiv ℝ V x u) + inner ℝ (F u) (fderiv ℝ V x v)) =
      σ⁻¹*(tail u v+tail v u) + slow u v+slow v u := by
  intro L₀ L₁ V dc ds change tail slow
  have row (w t : X) :
      σ⁻¹ * (inner ℝ (F t) (fderiv ℝ V x w) - tail w t) =
        δ*dc w*b₁ t + δ*ds w*b₀ t -
        c x*((1/2:ℝ)*(ξ w*b₀ t+ξ t*b₀ w)) + s x*((1/2:ℝ)*(ξ w*b₁ t+ξ t*b₁ w)) := by
    have exactV : fderiv ℝ V x w = dc w • A - ds w • B + change w :=
      registered_gauge_derivative c s z δ A B C₀ C₁ L₀ L₁ x w sc ss
    have read : inner ℝ (F t) (fderiv ℝ V x w) - tail w t =
        inner ℝ (H t) (dc w • A - ds w • B) + inner ℝ (J t) (change w) := by
      rw [exactV]
      simp only [tail,registeredGaugeTail,inner_sub_left,inner_add_right,inner_sub_right,
        real_inner_smul_right,(normal t).1,(normal t).2]
      ring
    rw [read]
    simp only [change,registeredGaugeChange,L₀,L₁,registeredGaugeSlope,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
      inner_sub_right,inner_add_right,real_inner_smul_right]
    linear_combination dc w * (pair t).1 - ds w * (pair t).2 +
      (δ*ds w - 1/2*dc w*ξ (x-z) - 1/2*c x*ξ w) * (lift t).1 +
      (δ*dc w + 1/2*ds w*ξ (x-z) + 1/2*s x*ξ w) * (lift t).2.1 +
      (-1/2*dc w*b₀ (x-z) + 1/2*ds w*b₁ (x-z) - 1/2*c x*b₀ w + 1/2*s x*b₁ w) * (lift t).2.2
  unfold slow
  linear_combination row u v + row v u

#print axioms registered_gauge_strain

set_option maxHeartbeats 15000000 in
/-- The exact source projection for the original selected atom. This works
also for a dead center. In particular the price no longer divides by any
value of the angular mask. -/
theorem ReachedGaussianPartition.registered_gauge_atom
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
    let A := R i.val
    let field := A.packet.original a
    let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
    let N := fun k => field.angular.realGround k pt
    let m := (G.menu a).mark θ ((d:ℝ),z)
    let ξ := m.frequency
    let b := field.angular.right pt
    let lift := registeredSlowColumn (site:=site) (owner i.val) z
    let C := fun k => lift (b k)
    let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
    let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let δ := (d:ℝ)^2
    let V := fun g f => registeredGaugeField g f z δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    ∃ U : FixedGaussianMaterial site,
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧ U.frequency = T.frequency ∧
      U.cutoff = T.cutoff ∧ U.body = T.body ∧ U.nativeReal = V c s ∧ U.nativeImag = V s (-c) ∧
      (∀ β, ‖lift β‖ ≤ |site.slope| * (‖β‖/α)) ∧
      ∀ y ∈ U.chart.target, ∀ u v : X,
        let dc := fderiv ℝ c y
        let ds := fderiv ℝ s y
        let change := fun w => registeredGaugeChange δ (c y) (s y) (dc w) (ds w) (C 0) (C 1) L₀ L₁ (y-z) w
        let tail := registeredGaugeTail (fderiv ℝ F y) J (fderiv ℝ (fderiv ℝ F) z (y-z))
          (N 0) (N 1) dc ds change
        let slow := fun w t => (δ*dc w+s y*ξ w)*b 1 t + (δ*ds w-c y*ξ w)*b 0 t
        U.spatialSite.sourceProjection site.reference site.σ u v y =
          site.σ⁻¹*(tail u v+tail v u) + slow u v+slow v u := by
  intro G d Q plan θ good active B mask sm T F J A field pt N m ξ b lift C L₀ L₁ c s δ V
  have live : pt ∈ field.angular.guard := A.packet.phasePoint_mem a θ z (A.subset hz)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rf : ξ = field.frequency pt := by
    change A.ground.gate z • field.frequency pt = _
    rw [gate,one_smul]
  have rc : m.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : m.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  obtain ⟨U,home,center,width,freq,cut,body,vr,vi⟩ := registered_gauge_material T m rfl
    (C 0) (C 1) L₀ L₁
  try dsimp only at vr vi
  rw [rc,ic] at vr vi
  have real : U.nativeReal = V c s := vr
  refine ⟨U,home,center,width,freq,cut,body,real,vi,?_,?_⟩
  · exact fun β => (registered_slow_column (site:=site) (owner i.val) z β ha floor).1
  intro y hy u v
  let off := GaussianPrimary.offset z d
  let t := fun x => m.frequency (x-z)/δ + m.chirp (off x) (off x)/2
  let amp := fun x => δ*T.cutoff (off x)*Real.exp (-(m.damping (off x) (off x))/2)
  have so : ContDiff ℝ ∞ off := (contDiff_id.sub contDiff_const).const_smul _
  have st : ContDiff ℝ ∞ t :=
    ((m.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _).add
      (((m.chirp.contDiff.comp so).clm_apply so).div_const _)
  have sa : ContDiff ℝ ∞ amp := (contDiff_const.mul (T.regular.comp so)).mul
    ((((m.damping.contDiff.comp so).clm_apply so).neg.div_const 2).exp)
  have sc : ContDiff ℝ ∞ c := by
    have eq : c = fun x => amp x*Real.cos (t x) := by
      funext x
      simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false] <;> rfl
    rw [eq]
    exact sa.mul st.cos
  have ss : ContDiff ℝ ∞ s := by
    have eq : s = fun x => amp x*Real.sin (t x) := by
      funext x
      simp only [s,registeredGroundCarrier,one_smul,if_true] <;> rfl
    rw [eq]
    exact sa.mul st.sin
  have orth (k : Fin 2) (w : X) : inner ℝ (J w) (N k) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (field.angular.realGround_shape k live).2 _ ⟨w,rfl⟩
  have right (β : StrongDual ℝ X) (w : X) : site.σ⁻¹ * inner ℝ (J w) (lift β) = β w := by
    have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
    have eq : inner ℝ (J w) (lift β) = site.σ * β w :=
      (registered_slow_column (site:=site) (owner i.val) z β ha floor).2 w
    rw [eq,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have hess (k : Fin 2) (w : X) :
      site.σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ F) z (y-z) w) (N k) =
        (1/2:ℝ)*(ξ (y-z)*b k w+ξ w*b k (y-z)) := by
    rw [rf]
    exact field.angular.realGround_hessian_pairing k live (y-z) w
  have chart : U.chart = T.chart := by rw [FixedGaussianMaterial.chart,home] <;> rfl
  have read := (registered_joint_form_data U).2.2 u v hy
  rw [read]
  change site.σ⁻¹*(inner ℝ (fderiv ℝ (site.reference ∘ (U.chart.symm : X → M)) y u)
    (fderiv ℝ U.nativeReal y v) + inner ℝ (fderiv ℝ (site.reference ∘ (U.chart.symm : X → M)) y v)
    (fderiv ℝ U.nativeReal y u)) = _
  rw [chart,real,add_comm]
  exact registered_gauge_strain (fderiv ℝ F y) J (fderiv ℝ (fderiv ℝ F) z (y-z)) (N 0) (N 1)
    (C 0) (C 1) (lift ξ) ξ (b 0) (b 1) z y u v δ site.σ c s
    (sc.differentiable (by simp) y) (ss.differentiable (by simp) y)
    (fun w => ⟨orth 0 w,orth 1 w⟩) (fun w => ⟨right _ w,right _ w,right _ w⟩)
    (fun w => ⟨hess 0 w,hess 1 w⟩)

#print axioms ReachedGaussianPartition.registered_gauge_atom

/-- The two combinations in the preceding receipt differentiate only
the amplitude and chirp. No derivative of the affine phase survives. -/
theorem registered_gauge_channels (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (z x u : X) :
    let δ := (d:ℝ)^2
    let y := GaussianPrimary.offset z d
    let a := fun v => χ (y v) * Real.exp (-(m.damping (y v) (y v))/2)
    let b := fun v => m.chirp (y v) (y v)/2
    let t := fun v => m.frequency (v-z)/δ + b v
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    δ*fderiv ℝ c x u+s x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.cos (t x) - a x*Real.sin (t x)*fderiv ℝ b x u) ∧
    δ*fderiv ℝ s x u-c x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.sin (t x) + a x*Real.cos (t x)*fderiv ℝ b x u) := by
  intro δ y a b t c s
  have nz : δ ≠ 0 := pow_ne_zero 2 d.property.ne'
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sa : ContDiff ℝ ∞ a := (sc.comp sy).mul ((((m.damping.contDiff.comp sy).clm_apply sy).neg.div_const 2).exp)
  have sb : ContDiff ℝ ∞ b := ((m.chirp.contDiff.comp sy).clm_apply sy).div_const _
  have dt : HasFDerivAt t (δ⁻¹ • m.frequency + fderiv ℝ b x) x := by
    have affine : HasFDerivAt (fun v => m.frequency (v-z)/δ) (δ⁻¹ • m.frequency) x := by
      simpa [div_eq_inv_mul,Function.comp_def] using
        (m.frequency.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_mul δ⁻¹
    exact affine.add (sb.differentiable (by simp) x).hasFDerivAt
  have da := (sa.differentiable (by simp) x).hasFDerivAt.const_mul δ
  have rc : c = fun v => δ*a v*Real.cos (t v) := by
    funext v
    simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false,δ,a,y,t,b,mul_assoc]
  have rs : s = fun v => δ*a v*Real.sin (t v) := by
    funext v
    simp only [s,registeredGroundCarrier,one_smul,if_true,δ,a,y,t,b,mul_assoc]
  rw [rc,rs,(da.mul dt.cos).fderiv,(da.mul dt.sin).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  constructor <;> field_simp [nz] <;> ring

#print axioms registered_gauge_channels

set_option maxHeartbeats 5400000 in
/-- The chosen two-column perturbation changes the quarter-wave load
by exactly the term that the fixed value and velocity could not remove.
The displayed scale is δ = d². Both derivatives of the local mask are
retained via the actual directional number l. -/
theorem registered_gauge_center (ξ b₀ b₁ : StrongDual ℝ X) (z u : X) (axis : ξ u = 1)
    (δ σ k l a : ℝ) (nz : δ ≠ 0) (A B C₀ C₁ G J H : Y)
    (c s : X → ℝ) (sc : DifferentiableAt ℝ c z) (ss : DifferentiableAt ℝ s z)
    (cz : c z = δ*k) (sz : s z = 0) (dc : fderiv ℝ c z u = δ*l) (ds : fderiv ℝ s z u = k)
    (ja : inner ℝ J A = 0) (jb : inner ℝ J B = 0)
    (jc : σ⁻¹*inner ℝ J C₀ = b₀ u) (je : σ⁻¹*inner ℝ J C₁ = b₁ u)
    (jg : σ⁻¹*inner ℝ J G = 1)
    (ha : σ⁻¹*inner ℝ H A = b₀ u) (hb : σ⁻¹*inner ℝ H B = b₁ u) :
    let L₀ := registeredGaugeSlope ξ b₀ C₀ G
    let L₁ := registeredGaugeSlope ξ b₁ C₁ G
    let V := registeredGaugeField c s z δ A B C₀ C₁ L₀ L₁
    let W := registeredGaugeField s (-c) z δ A B C₀ C₁ L₀ L₁
    let «D» := fderiv ℝ V z u
    let I := fderiv ℝ W z u
    let change := k • (C₀-L₀ u) + (δ*l) • C₁
    «D» = (δ*l) • A - k • B + δ • change ∧
    I = k • A + (δ*l) • B + δ • (k • (C₁-L₁ u) - (δ*l) • C₀) ∧
    σ⁻¹ * (a^2*inner ℝ H «D» - 2*inner ℝ J I -
      a^2*δ⁻¹*inner ℝ J ((2:ℝ) • I - δ⁻¹ • V z)) =
      a^2*δ*(σ⁻¹*inner ℝ H change + 3*l*b₀ u) + 2*δ^2*l*b₀ u := by
  intro L₀ L₁ V W «D» I change
  have d : «D» = (δ*l) • A - k • B + δ • change := by
    unfold «D» V
    rw [registered_gauge_derivative c s z δ A B C₀ C₁ L₀ L₁ z u sc ss]
    simp only [registeredGaugeChange,cz,sz,dc,ds,sub_self,map_zero,change]
    module
  have i : I = k • A + (δ*l) • B + δ • (k • (C₁-L₁ u) - (δ*l) • C₀) := by
    unfold I W
    rw [registered_gauge_derivative s (-c) z δ A B C₀ C₁ L₀ L₁ z u ss sc.neg]
    rw [show fderiv ℝ (-c) z = -fderiv ℝ c z from sc.hasFDerivAt.neg.fderiv]
    simp only [registeredGaugeChange,Pi.neg_apply,ContinuousLinearMap.neg_apply,cz,sz,dc,ds,sub_self,map_zero]
    module
  refine ⟨d,i,?_⟩
  have norm : δ⁻¹ • V z = k • (A + δ • C₁) := by
    simp only [V,registeredGaugeField,cz,sz,sub_self,map_zero,sub_zero,zero_smul,
      smul_smul,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have flat : σ⁻¹*inner ℝ J (C₁-L₁ u) = 0 := by
    simp only [L₁,registeredGaugeSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply,axis,one_smul,inner_sub_right,inner_add_right,real_inner_smul_right]
    linear_combination 1/2*je - b₁ u/2*jg
  have HD : σ⁻¹ * inner ℝ H «D» =
      δ*l*b₀ u - k*b₁ u + δ*(σ⁻¹ * inner ℝ H change) := by
    rw [d]
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
    linear_combination δ*l*ha - k*hb
  have JI : σ⁻¹ * inner ℝ J I = -(δ^2*l*b₀ u) := by
    rw [i]
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right,ja,jb] at flat ⊢
    linear_combination δ*k*flat - δ^2*l*jc
  have JV : σ⁻¹ * inner ℝ J (δ⁻¹ • V z) = k*δ*b₁ u := by
    rw [norm]
    simp only [inner_add_right,real_inner_smul_right,ja]
    linear_combination k*δ*je
  rw [inner_sub_right,real_inner_smul_right]
  calc
    _ = a^2*(σ⁻¹ * inner ℝ H «D») - 2*(σ⁻¹ * inner ℝ J I) -
        a^2*δ⁻¹*(2*(σ⁻¹ * inner ℝ J I) - σ⁻¹ * inner ℝ J (δ⁻¹ • V z)) := by ring
    _ = _ := by rw [HD,JI,JV]; field_simp [nz] <;> ring

#print axioms registered_gauge_center

end QuarterGauge
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
