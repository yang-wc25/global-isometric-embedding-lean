import CriticalEmbedding.Feedback.JointHessian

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
section SupportPrice

/-- Rotate the slow frame and transport the small mask correction in its
tangent plane. The coefficient k is the old scalar envelope. -/
def registeredRollMix (a b h E : Y) (k d : ℝ) : ℝ :=
  let r := inner ℝ a a + inner ℝ b b
  (4*r*k - 2*d*inner ℝ h E) / (4*r + inner ℝ h h)

theorem registered_roll_mixed_energy (a b h E : Y) (k d : ℝ)
    (pos : 0 < inner ℝ a a + inner ℝ b b) (ah : inner ℝ a h = 0) (ae : inner ℝ a E = 0) :
    let c := registeredRollMix a b h E k d
    let A := (2*c-k) • a + (c • h + d • E)
    let B := (2*c-k) • b
    inner ℝ A A + inner ℝ B B = k^2*(inner ℝ a a + inner ℝ b b) + d^2*inner ℝ E E := by
  intro c A B
  let r := inner ℝ a a + inner ℝ b b
  have den : 4*r + inner ℝ h h ≠ 0 := by
    have nn : 0 ≤ inner ℝ h h := by rw [real_inner_self_eq_norm_sq]; positivity
    exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ)<4) pos) nn).ne'
  have eq : c * (4*r + inner ℝ h h) = 4*r*k - 2*d*inner ℝ h E := div_mul_cancel₀ _ den
  dsimp only [r] at eq
  simp only [A,B,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm h a,real_inner_comm E a,real_inner_comm E h,ah,ae]
  linear_combination c * eq

def registeredRollWave (P Q : X → Y) (t : X → ℝ) (z : X) (d : Pos) (x : X) : Y :=
  let y := GaussianPrimary.offset z d x
  (d:ℝ)^2 • (Real.cos (t x) • P y - Real.sin (t x) • Q y)

private theorem registered_roll_wave_derivative (P Q : X → Y) (t : X → ℝ)
    (z : X) (d : Pos) (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    (st : ContDiff ℝ ∞ t) (x u : X) :
    let w := GaussianPrimary.offset z d x
    let ξ := (d:ℝ)^2*fderiv ℝ t x u
    fderiv ℝ (registeredRollWave P Q t z d) x u =
      Real.cos (t x) • ((d:ℝ) • fderiv ℝ P w u - ξ • Q w) -
      Real.sin (t x) • ((d:ℝ) • fderiv ℝ Q w u + ξ • P w) := by
  intro w ξ
  let y := GaussianPrimary.offset z d
  have dy : HasFDerivAt y ((d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id x).sub_const z).const_smul _
  have dt := (st.differentiable (by simp) x).hasFDerivAt
  have dp := (sp.differentiable (by simp) (y x)).hasFDerivAt.comp x dy
  have dq := (sq.differentiable (by simp) (y x)).hasFDerivAt.comp x dy
  have diff := ((dt.cos.smul dp).sub (dt.sin.smul dq)).const_smul ((d:ℝ)^2)
  rw [show fderiv ℝ (registeredRollWave P Q t z d) x = _ from diff.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    Function.comp_apply,map_smul,smul_eq_mul]
  have one : (d:ℝ)^2*(d:ℝ)⁻¹ = (d:ℝ) := by field_simp [d.property.ne'] <;> ring
  calc
    _ = ((d:ℝ)^2*(d:ℝ)⁻¹) •
          (Real.cos (t x) • fderiv ℝ P w u - Real.sin (t x) • fderiv ℝ Q w u) -
        ξ • (Real.sin (t x) • P w + Real.cos (t x) • Q w) := by
          dsimp only [y,w,ξ]
          module
    _ = _ := by rw [one]; module

set_option maxHeartbeats 4500000 in
private theorem registered_roll_wave_gram (P Q : X → Y) (t : X → ℝ)
    (z : X) (d : Pos) (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    (st : ContDiff ℝ ∞ t)
    (zero : ∀ y j, inner ℝ (P y) (fderiv ℝ Q y j) = inner ℝ (Q y) (fderiv ℝ P y j))
    (x u v : X) :
    let w := GaussianPrimary.offset z d x
    let ξ := fun j => (d:ℝ)^2*fderiv ℝ t x j
    registeredJointPairGram (registeredRollWave P Q t z d) (registeredRollWave Q (-P) t z d) x u v =
      ((d:ℝ)^2 * (inner ℝ (fderiv ℝ P w u) (fderiv ℝ P w v) +
        inner ℝ (fderiv ℝ Q w u) (fderiv ℝ Q w v)) +
       ξ u*ξ v*(inner ℝ (P w) (P w) + inner ℝ (Q w) (Q w))) / 2 := by
  intro w ξ
  let f := fun j => (d:ℝ) • fderiv ℝ P w j - ξ j • Q w
  let g := fun j => (d:ℝ) • fderiv ℝ Q w j + ξ j • P w
  have re (j) : fderiv ℝ (registeredRollWave P Q t z d) x j =
      Real.cos (t x) • f j - Real.sin (t x) • g j :=
    registered_roll_wave_derivative P Q t z d sp sq st x j
  have im (j) : fderiv ℝ (registeredRollWave Q (-P) t z d) x j =
      Real.sin (t x) • f j + Real.cos (t x) • g j := by
    have neg : fderiv ℝ (-P) w = -fderiv ℝ P w :=
      ((sp.differentiable (by simp) w).hasFDerivAt.neg).fderiv
    have row := registered_roll_wave_derivative Q (-P) t z d sq sp.neg st x j
    dsimp only at row
    rw [row,show fderiv ℝ (-P) (GaussianPrimary.offset z d x) = _ from neg,
      ContinuousLinearMap.neg_apply,Pi.neg_apply]
    dsimp only [f,g,w,ξ]
    module
  have cancel (a b p q : Y) (θ : ℝ) :
      inner ℝ (Real.cos θ • a - Real.sin θ • b) (Real.cos θ • p - Real.sin θ • q) +
      inner ℝ (Real.sin θ • a + Real.cos θ • b) (Real.sin θ • p + Real.cos θ • q) =
      inner ℝ a p + inner ℝ b q := by
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    linear_combination (inner ℝ a p + inner ℝ b q) * Real.cos_sq_add_sin_sq θ
  unfold registeredJointPairGram
  rw [re,re,im,im,cancel]
  simp only [f,g,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (fderiv ℝ P w u) (Q w),
    real_inner_comm (fderiv ℝ Q w u) (P w),zero]
  ring

private theorem registered_roll_connection (a b : Y) (μ : X → ℝ) (T : X → Y)
    (sm : ContDiff ℝ ∞ μ) (st : ContDiff ℝ ∞ T) (off : ∀ y, inner ℝ b (T y) = 0) :
    let P := fun x => μ x • a + T x
    let Q := fun x => μ x • b
    ∀ y j, inner ℝ (P y) (fderiv ℝ Q y j) = inner ℝ (Q y) (fderiv ℝ P y j) := by
  intro P Q y j
  have dt := st.differentiable (by simp) y
  have dm := (sm.differentiable (by simp) y).hasFDerivAt
  have eq : (fun x => inner ℝ b (T x)) = fun _ => (0:ℝ) := funext off
  have z : fderiv ℝ (fun x => inner ℝ b (T x)) y j = 0 := by rw [eq]; simp
  rw [fderiv_inner_apply ℝ (differentiableAt_const b) dt] at z
  have null : inner ℝ b (fderiv ℝ T y j) = 0 := by simpa using z
  unfold P Q
  rw [(dm.smul (hasFDerivAt_const b y)).fderiv,
    ((dm.smul (hasFDerivAt_const a y)).add dt.hasFDerivAt).fderiv]
  simp [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (T y) b,real_inner_comm a b,off,null,mul_comm]

set_option maxHeartbeats 8000000 in
/-- The leading frequency and the spatial mask gradient are corrected in
one frame. No division by a mask value is used, even at a dead centre. -/
theorem registered_roll_mixed_gram (a b : Y) (k : X → ℝ) (h E : X → Y)
    (t : X → ℝ) (z : X) (d : Pos) (pos : 0 < inner ℝ a a + inner ℝ b b)
    (sk : ContDiff ℝ ∞ k) (sh : ContDiff ℝ ∞ h) (se : ContDiff ℝ ∞ E)
    (st : ContDiff ℝ ∞ t)
    (ah : ∀ y, inner ℝ a (h y) = 0) (bh : ∀ y, inner ℝ b (h y) = 0)
    (ae : ∀ y, inner ℝ a (E y) = 0) (be : ∀ y, inner ℝ b (E y) = 0)
    (x u v : X) :
    let c := fun y => registeredRollMix a b (h y) (E y) (k y) d
    let μ := fun y => 2*c y - k y
    let P := fun y => μ y • a + (c y • h y + (d:ℝ) • E y)
    let Q := fun y => μ y • b
    let P₀ := fun y => k y • a
    let Q₀ := fun y => k y • b
    let pair := fun R S => registeredJointPairGram
      (registeredRollWave R S t z d) (registeredRollWave S (-R) t z d) x u v
    let w := GaussianPrimary.offset z d x
    let ξ := fun j => (d:ℝ)^2*fderiv ℝ t x j
    let energy := fun A : X → Y => inner ℝ (fderiv ℝ A w u) (fderiv ℝ A w v)
    pair P Q - pair P₀ Q₀ =
      (d:ℝ)^2 * (energy P + energy Q - (energy P₀ + energy Q₀) +
        ξ u*ξ v*inner ℝ (E w) (E w)) / 2 := by
  intro c μ P Q P₀ Q₀ pair w ξ energy
  let r := inner ℝ a a + inner ℝ b b
  let den := fun y => 4*r + inner ℝ (h y) (h y)
  have dn (y) : den y ≠ 0 := by
    have nn : 0 ≤ inner ℝ (h y) (h y) := by rw [real_inner_self_eq_norm_sq]; positivity
    exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ)<4) pos) nn).ne'
  have sd : ContDiff ℝ ∞ den := contDiff_const.add (sh.inner ℝ sh)
  have sc : ContDiff ℝ ∞ c :=
    ((contDiff_const.mul sk).sub (contDiff_const.mul (sh.inner ℝ se))).div sd dn
  have sm : ContDiff ℝ ∞ μ := (contDiff_const.mul sc).sub sk
  let V := fun y => c y • h y + (d:ℝ) • E y
  have sv : ContDiff ℝ ∞ V := (sc.smul sh).add (se.const_smul _)
  have sp : ContDiff ℝ ∞ P := (sm.smul contDiff_const).add sv
  have sq : ContDiff ℝ ∞ Q := sm.smul contDiff_const
  have p₀ : ContDiff ℝ ∞ P₀ := sk.smul contDiff_const
  have q₀ : ContDiff ℝ ∞ Q₀ := sk.smul contDiff_const
  have off (y) : inner ℝ b (V y) = 0 := by
    simp [V,inner_add_right,real_inner_smul_right,bh,be]
  have new := registered_roll_wave_gram P Q t z d sp sq st (registered_roll_connection a b μ V sm sv off) x u v
  have flat : ∀ y j, inner ℝ (P₀ y) (fderiv ℝ Q₀ y j) =
      inner ℝ (Q₀ y) (fderiv ℝ P₀ y j) := by
    have aux := registered_roll_connection a b k (fun _ => 0) sk contDiff_const (fun _ => by simp)
    simpa only [P₀,Q₀,add_zero] using aux
  have old := registered_roll_wave_gram P₀ Q₀ t z d p₀ q₀ st flat x u v
  have conservation : inner ℝ (P w) (P w) + inner ℝ (Q w) (Q w) =
      (inner ℝ (P₀ w) (P₀ w) + inner ℝ (Q₀ w) (Q₀ w)) + (d:ℝ)^2*inner ℝ (E w) (E w) := by
    refine (registered_roll_mixed_energy a b (h w) (E w) (k w) d pos (ah w) (ae w)).trans ?_
    simp only [P₀,Q₀,real_inner_smul_left,real_inner_smul_right]
    ring
  change pair P Q = ((d:ℝ)^2 * (energy P + energy Q) +
    ξ u*ξ v*(inner ℝ (P w) (P w) + inner ℝ (Q w) (Q w))) / 2 at new
  change pair P₀ Q₀ = ((d:ℝ)^2 * (energy P₀ + energy Q₀) +
    ξ u*ξ v*(inner ℝ (P₀ w) (P₀ w) + inner ℝ (Q₀ w) (Q₀ w))) / 2 at old
  rw [new,old,conservation]
  ring

theorem registered_roll_phase (ξ : StrongDual ℝ X) (φ : X → ℝ)
    (sm : ContDiff ℝ ∞ φ) (z : X) (d : Pos) (x u : X) :
    let w := GaussianPrimary.offset z d
    let t := fun y => ξ (y-z)/(d:ℝ)^2 + φ (w y)
    (d:ℝ)^2 * fderiv ℝ t x u = ξ u + (d:ℝ)*fderiv ℝ φ (w x) u := by
  intro w t
  have dw : HasFDerivAt w ((d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id x).sub_const z).const_smul _
  have dt : HasFDerivAt (fun y => ξ (y-z)/(d:ℝ)^2) (((d:ℝ)^2)⁻¹ • ξ) x := by
    simpa [div_eq_inv_mul,Function.comp_def] using
      (ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).const_mul ((d:ℝ)^2)⁻¹
  have dp := (sm.differentiable (by simp) (w x)).hasFDerivAt.comp x dw
  rw [show fderiv ℝ t x = _ from (dt.add dp).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
  field_simp [d.property.ne'] <;> ring

#print axioms registered_roll_mixed_energy
#print axioms registered_roll_mixed_gram
#print axioms registered_roll_phase

set_option maxHeartbeats 8000000 in
/-- Use the original cutoff even when the correction is specified as a
compactly supported *physical* profile on its positive set. Only this
existence proof divides by the envelope. -/
theorem registered_roll_material {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (h E : X → Y) (sh : ContDiff ℝ ∞ h) (se : ContDiff ℝ ∞ E)
    (held : tsupport E ⊆ Function.support T.cutoff) :
    let z := T.center
    let d := T.width
    let a := m.realCoeff 0
    let b := m.imagCoeff 0
    let k := fun y => T.cutoff y * Real.exp (-(m.damping y y)/2)
    let c := fun y => registeredRollMix a b (h y) (E y) (k y) d
    let μ := fun y => 2*c y - k y
    let P := fun y => μ y • a + (c y • h y + (d:ℝ) • E y)
    let Q := fun y => μ y • b
    let t := fun x => m.frequency (x-z)/(d:ℝ)^2 +
      m.chirp (GaussianPrimary.offset z d x) (GaussianPrimary.offset z d x)/2
    0 < inner ℝ a a + inner ℝ b b →
    ∃ U : FixedGaussianMaterial site, U.source = T.source ∧ U.center = z ∧ U.width = d ∧
      U.frequency = T.frequency ∧ U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal = registeredRollWave P Q t z d ∧
      U.nativeImag = registeredRollWave Q (-P) t z d := by
  intro z d a b k c μ P Q t pos
  let Ω := Function.support T.cutoff
  have op : IsOpen Ω := isOpen_ne_fun T.regular.continuous continuous_const
  have sk : ContDiff ℝ ∞ k := T.regular.mul (((m.damping.contDiff.clm_apply contDiff_id).neg.div_const 2).exp)
  have kn (y) (hy : y ∈ Ω) : k y ≠ 0 := mul_ne_zero hy (Real.exp_pos _).ne'
  let e := fun y => (k y)⁻¹ • E y
  have es : ContDiff ℝ ∞ e := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hit : y ∈ Ω
    · have inside : ContDiffOn ℝ ∞ e Ω := (sk.contDiffOn.inv kn).smul se.contDiffOn
      exact inside.contDiffAt (op.mem_nhds hit)
    have gone : e =ᶠ[𝓝 y] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hE => hit (held hE))] with x hx
      change E x = 0 at hx
      simp [e,hx]
    exact (contDiffAt_const (c:=(0:Y))).congr_of_eventuallyEq gone
  have recover (y) : k y • e y = E y := by
    by_cases hit : y ∈ Ω
    · exact smul_inv_smul₀ (kn y hit) _
    have dead : E y = 0 := image_eq_zero_of_notMem_tsupport (fun hE => hit (held hE))
    simp [e,dead]
  let l := fun y => registeredRollMix a b (h y) (e y) 1 d
  have coeff (y) : k y * l y = c y := by
    dsimp only [l,c,registeredRollMix]
    conv_rhs => rw [← recover y,real_inner_smul_right]
    ring
  let r := inner ℝ a a + inner ℝ b b
  have dn (x) : 4*r + inner ℝ (h x) (h x) ≠ 0 := by
    have nn : 0 ≤ inner ℝ (h x) (h x) := by rw [real_inner_self_eq_norm_sq]; positivity
    exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ)<4) pos) nn).ne'
  have sl : ContDiff ℝ ∞ l :=
    (contDiff_const.sub (contDiff_const.mul (sh.inner ℝ es))).div
      (contDiff_const.add (sh.inner ℝ sh)) dn
  let n₀ := fun x => 2*l x-1
  let A := fun x => n₀ x • a + (l x • h x + (d:ℝ) • e x)
  let B := fun x => n₀ x • b
  have sn : ContDiff ℝ ∞ n₀ := (contDiff_const.mul sl).sub contDiff_const
  have sa : ContDiff ℝ ∞ A := (sn.smul contDiff_const).add ((sl.smul sh).add (es.const_smul _))
  have sb : ContDiff ℝ ∞ B := sn.smul contDiff_const
  have re (x) : k x • A x = P x := by
    have eq : k x*n₀ x = μ x := by dsimp only [n₀,μ]; rw [← coeff]; ring
    dsimp only [A,P]
    rw [smul_add,smul_smul,eq,smul_add,smul_smul,coeff,smul_comm (k x) (d:ℝ),recover]
  have im (x) : k x • B x = Q x := by
    have eq : k x*n₀ x = μ x := by dsimp only [n₀,μ]; rw [← coeff]; ring
    dsimp only [B,Q]
    rw [smul_smul,eq]
  let φ := fun y : X => m.chirp y y / 2
  let g := fun y : X => (GaussianPrimary.envelope y)⁻¹ * Real.exp (-(m.damping y y)/2)
  have st : ContDiff ℝ ∞ φ := (m.chirp.contDiff.clm_apply contDiff_id).div_const _
  have inv : ContDiff ℝ ∞ (fun y : X => (GaussianPrimary.envelope y)⁻¹) :=
    contDiffOn_univ.mp (GaussianPrimary.envelope_smooth.contDiffOn.inv
      (fun _ _ => (Real.exp_pos _).ne'))
  have sg : ContDiff ℝ ∞ g := inv.mul (((m.damping.contDiff.clm_apply contDiff_id).neg.div_const 2).exp)
  let R₀ := fun y => Real.cos (φ y) • A y - Real.sin (φ y) • B y
  let I₀ := fun y => Real.sin (φ y) • A y + Real.cos (φ y) • B y
  let U : FixedGaussianMaterial site := {T with
    cosine := fun y => g y • R₀ y
    sine := fun y => g y • I₀ y
    cosine_regular := sg.smul ((st.cos.smul sa).sub (st.sin.smul sb))
    sine_regular := sg.smul ((st.sin.smul sa).add (st.cos.smul sb))}
  let w := GaussianPrimary.offset z d
  have read (f : X → Y) (x : X) :
      GaussianPrimary.positionAmplitude (fun v => T.cutoff v • (g v • f v)) z d x =
        (d:ℝ)^2 • (k (w x) • f (w x)) := by
    have nz : GaussianPrimary.envelope (w x) ≠ 0 := (Real.exp_pos _).ne'
    change (d:ℝ)^2 • (GaussianPrimary.envelope (w x) • (T.cutoff (w x) •
      (g (w x) • f (w x)))) = _
    simp only [smul_smul,g,k]
    congr 1
    field_simp [nz] <;> ring
  have readR (x) : GaussianPrimary.positionAmplitude U.realShape z d x =
      (d:ℝ)^2 • (Real.cos (φ (w x)) • P (w x) - Real.sin (φ (w x)) • Q (w x)) := by
    rw [show GaussianPrimary.positionAmplitude U.realShape z d x = _ from read R₀ x]
    dsimp only [R₀]
    rw [smul_sub,smul_comm (k (w x)) (Real.cos _),smul_comm (k (w x)) (Real.sin _),re,im]
  have readI (x) : GaussianPrimary.positionAmplitude U.imagShape z d x =
      (d:ℝ)^2 • (Real.sin (φ (w x)) • P (w x) + Real.cos (φ (w x)) • Q (w x)) := by
    rw [show GaussianPrimary.positionAmplitude U.imagShape z d x = _ from read I₀ x]
    dsimp only [I₀]
    rw [smul_add,smul_comm (k (w x)) (Real.sin _),smul_comm (k (w x)) (Real.cos _),re,im]
  refine ⟨U,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · funext x
    change GaussianPrimary.realPosition T.frequency U.realShape U.imagShape z d x = _
    rw [freq,(GaussianPrimary.position_rotation m.frequency U.realShape U.imagShape z d x).1,
      readR,readI]
    simp only [registeredRollWave,t,GaussianPrimary.phase,Real.cos_add,Real.sin_add,φ,w]
    module
  funext x
  change GaussianPrimary.imagPosition T.frequency U.realShape U.imagShape z d x = _
  rw [freq,(GaussianPrimary.position_rotation m.frequency U.realShape U.imagShape z d x).2,
    readR,readI]
  simp only [registeredRollWave,t,GaussianPrimary.phase,Real.cos_add,Real.sin_add,φ,w,Pi.neg_apply]
  module

#print axioms registered_roll_material

set_option maxHeartbeats 6000000 in
private theorem registered_roll_bend (J V : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (a b : Y) (sym : ∀ x y, H x y = H y x) (inj : Function.Injective J)
    (na : ∀ x, inner ℝ (J x) a = 0) (nb : ∀ x, inner ℝ (J x) b = 0)
    (r : Pos) (rs : (r:ℝ) ≤ 1) (fee : ℕ → ℝ)
    (vn : ∀ m, ‖V‖ ≤ (r:ℝ)^m * fee m) :
    let C := registeredCoreBend J V H 0
    let h := fun y => materialScaledBump 0 r y • ((-1/2:ℝ) • C y y)
    ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
    (∀ y, inner ℝ a (h y) = 0) ∧ (∀ y, inner ℝ b (h y) = 0) ∧
    (∀ u v w, inner ℝ (H v u) (V w) + inner ℝ (J w) (fderiv ℝ (fderiv ℝ h) 0 v u) = 0) ∧
    (tsupport h ⊆ Metric.closedBall 0 (4*(r:ℝ))) ∧
    ∀ m : ℕ, ForcingJet m ⟨1,one_pos⟩ univ univ h
      ((registered_local_quadratic_fee (n:=n) m).choose *
        (‖freeGramRightInverse J‖ * fee m * ‖H‖)) := by
  intro C h
  let f := fun y => (-1/2:ℝ) • C y y
  let g := materialScaledBump (0:X) r
  let W := freeGramRightInverse J
  have read (x y : X) : C x y = W (V.adjoint (H x y)) := by
    change W (V.adjoint (H x y)) + W (J.adjoint ((0 : X →L[ℝ] X →L[ℝ] Y) x y)) = _
    simp
  have sy (x y : X) : C x y = C y x := by rw [read,read,sym]
  obtain ⟨sf,fz,fd,fdd⟩ := registered_core_quadratic C sy
  have sg : ContDiff ℝ ∞ g := materialScaledBump_contDiff _ _
  have gz : g 0 = 1 := materialScaledBump_one (0:X) r
    (by rw [dist_self]; exact mul_nonneg (by norm_num) r.property.le)
  have zero (u : Y) (nu : ∀ x, inner ℝ (J x) u = 0) (y : X) : inner ℝ u (h y) = 0 := by
    let e := InnerProductSpace.toDual ℝ X
    let z := V.adjoint (H y y)
    obtain ⟨x,hx⟩ := Installation.dualTangentLift_mem_range J (e z)
    change J x = W (e.symm (e z)) at hx
    rw [e.symm_apply_apply] at hx
    have eq : C y y = J x := (read y y).trans hx.symm
    dsimp only [h]
    rw [eq,real_inner_smul_right,real_inner_smul_right,real_inner_comm u (J x),nu,mul_zero,mul_zero]
  refine ⟨sg.smul sf,?_,?_,zero a na,zero b nb,?_,?_,?_⟩
  · change g 0 • f 0 = 0
    rw [show f 0 = 0 from fz,smul_zero]
  · change fderiv ℝ (fun y => g y • f y) 0 = 0
    rw [fderiv_fun_smul (sg.differentiable (by simp) 0) (sf.differentiable (by simp) 0)]
    simp [show f 0 = 0 from fz,show fderiv ℝ f 0 = 0 from fd]
  · intro u v w
    have hess : fderiv ℝ (fderiv ℝ h) 0 v u = -C v u := by
      rw [show fderiv ℝ (fderiv ℝ h) 0 v u = _ from registered_core_smul g f 0 u v sg sf]
      simp [gz,show f 0 = 0 from fz,show fderiv ℝ f 0 = 0 from fd,
        show fderiv ℝ (fderiv ℝ f) 0 v u = -C v u from fdd u v]
    rw [hess]
    simpa only [ContinuousLinearMap.zero_apply,zero_sub] using registered_core_bend J V H 0 inj u v w
  · rw [← show tsupport g = _ from materialScaledBump_tsupport (0:X) r]
    apply closure_mono
    intro y hy
    change g y ≠ 0
    intro kill
    apply hy
    change g y • f y = 0
    rw [kill,zero_smul]
  intro m
  apply (registered_local_quadratic_fee (n:=n) m).choose_spec.2 r rs C
  have nfee : 0 ≤ fee m := by
    by_contra! neg
    exact (mul_neg_of_pos_of_neg (pow_pos r.property m) neg).not_ge ((norm_nonneg _).trans (vn m))
  have rp := r.property
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [read]
  have bound := ((H u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg v))
  have cost := (V.adjoint.le_opNorm (H u v)).trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  rw [ContinuousLinearMap.adjoint.norm_map] at cost
  have cheap := cost.trans (mul_le_mul_of_nonneg_right (vn m) (by positivity))
  exact (W.le_opNorm _).trans ((mul_le_mul_of_nonneg_left cheap (norm_nonneg _)).trans
    (by dsimp only [W]; exact le_of_eq (by ring)))

private theorem registered_roll_velocity_split {site : Site} (B : FixedGaussianMaterial site)
    (m : ℕ) (r : Pos)
    («near» : 1 ≤ 8*(r:ℝ) ∨ ∃ a : X, ‖a‖ ≤ 8*(r:ℝ) ∧ a ∉ tsupport B.cutoff) :
    ‖fderiv ℝ (registeredCoreProfile B false) 0‖ ≤
      (r:ℝ)^m * (8^m * registeredTransitionShape B m) ∧
    ∀ u, fderiv ℝ B.nativeReal B.center u = (B.width:ℝ) •
      fderiv ℝ (registeredCoreProfile B false) 0 u - B.frequency u • registeredCoreProfile B true 0 := by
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
  refine ⟨pay.1.trans ?_,read⟩
  dsimp only [A,S]
  rw [mul_pow]
  exact le_of_eq (by ring)

set_option maxHeartbeats 8500000 in
/-- Construct both corrections on the old masked packet. Their second
jets repair the actual velocity, including its spatial mask derivative.
The ground and the mask terms have separate prices at every order. -/
theorem registered_roll_bends {site : Site} (B : FixedGaussianMaterial site)
    (live : B.cutoff 0 ≠ 0)
    (regular : interior (tsupport B.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support B.cutoff)
    (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (a b : Y) (k₀ : ℝ) (old : registeredCoreProfile B true 0 = k₀ • b)
    (sym : ∀ x y, H x y = H y x) (inj : Function.Injective J)
    (na : ∀ x, inner ℝ (J x) a = 0) (nb : ∀ x, inner ℝ (J x) b = 0) :
    let fee := fun m A => (registered_local_quadratic_fee (n:=n) m).choose *
      (‖freeGramRightInverse J‖ * A * ‖H‖)
    ∃ h E : X → Y, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ E ∧
      h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧ E 0 = 0 ∧ fderiv ℝ E 0 = 0 ∧
      (∀ y, inner ℝ a (h y) = 0) ∧ (∀ y, inner ℝ b (h y) = 0) ∧
      (∀ y, inner ℝ a (E y) = 0) ∧ (∀ y, inner ℝ b (E y) = 0) ∧
      tsupport h ⊆ Metric.closedBall (0:X) 4 ∧ tsupport E ⊆ Function.support B.cutoff ∧
      tsupport E ⊆ Metric.closedBall (0:X) 4 ∧
      (∀ u v w, inner ℝ (H v u) (fderiv ℝ B.nativeReal B.center w) +
        inner ℝ (J w) (k₀ • fderiv ℝ (fderiv ℝ h) 0 v u +
          (B.width:ℝ) • fderiv ℝ (fderiv ℝ E) 0 v u) = 0) ∧
      ∀ m : ℕ, ForcingJet m ⟨1,one_pos⟩ univ univ h (fee m (‖B.frequency‖*‖b‖)) ∧
        ForcingJet m ⟨1,one_pos⟩ univ univ E (fee m (8^m * registeredTransitionShape B m)) := by
  intro fee
  let V := -(B.frequency.smulRight b)
  let W := fderiv ℝ (registeredCoreProfile B false) 0
  have vn (m : ℕ) : ‖V‖ ≤ (1:ℝ)^m * (‖B.frequency‖*‖b‖) := by
    rw [one_pow,one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖-(B.frequency x • b)‖ ≤ _
    rw [norm_neg,norm_smul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (B.frequency.le_opNorm x) (norm_nonneg _)
  obtain ⟨r,rs,inside,nearby⟩ := registered_live_radius B live regular
  have buy₁ := registered_roll_bend J V H a b sym inj na nb ⟨1,one_pos⟩ le_rfl
    (fun _ => ‖B.frequency‖*‖b‖) vn
  have buy₂ := registered_roll_bend J W H a b sym inj na nb r rs
    (fun m => 8^m * registeredTransitionShape B m) (fun m => (registered_roll_velocity_split B m r nearby).1)
  let h := fun y => materialScaledBump 0 ⟨1,one_pos⟩ y •
    ((-1/2:ℝ) • registeredCoreBend J V H 0 y y)
  let E := fun y => materialScaledBump 0 r y • ((-1/2:ℝ) • registeredCoreBend J W H 0 y y)
  obtain ⟨sh,hz,hd,ah,bh,hh,hs,hp⟩ := buy₁
  obtain ⟨se,ez,ed,ae,be,ee,es,ep⟩ := buy₂
  refine ⟨h,E,sh,se,hz,hd,ez,ed,ah,bh,ae,be,?_,es.trans inside,
    es.trans (Metric.closedBall_subset_closedBall (by linarith only [rs])),?_,fun m => ⟨hp m,ep m⟩⟩
  · change tsupport h ⊆ Metric.closedBall (0:X) (4*(1:ℝ)) at hs
    simpa only [mul_one] using hs
  intro u v w
  have split : fderiv ℝ B.nativeReal B.center w = k₀ • V w + (B.width:ℝ) • W w := by
    rw [(registered_roll_velocity_split B 0 r nearby).2,old]
    change (B.width:ℝ) • W w - B.frequency w • (k₀ • b) =
      k₀ • (-(B.frequency w • b)) + (B.width:ℝ) • W w
    module
  rw [split,inner_add_right,inner_add_right]
  simp only [real_inner_smul_right]
  linear_combination k₀ * hh u v w + (B.width:ℝ) * ee u v w

#print axioms registered_roll_bends

private theorem registered_roll_cross (h g : X → Y)
    (sh : ContDiff ℝ ∞ h) (sg : ContDiff ℝ ∞ g)
    (hz : h 0 = 0) (hd : fderiv ℝ h 0 = 0)
    (gz : g 0 = 0) (gd : fderiv ℝ g 0 = 0) :
    let t := fun y => inner ℝ (h y) (g y)
    t 0 = 0 ∧ fderiv ℝ t 0 = 0 ∧ ∀ u v, fderiv ℝ (fderiv ℝ t) 0 v u = 0 := by
  intro t
  have row (u : X) : (fun x => fderiv ℝ t x u) =
      fun x => inner ℝ (fderiv ℝ h x u) (g x) + inner ℝ (h x) (fderiv ℝ g x u) := by
    funext x
    unfold t
    rw [fderiv_inner_apply ℝ (sh.differentiable (by simp) x) (sg.differentiable (by simp) x)]
    <;> simp [add_comm]
  refine ⟨by simp [t,hz],?_,?_⟩
  · ext u
    simpa [hz,gz] using congrFun (row u) 0
  intro u v
  have dt := ((sh.inner ℝ sg).fderiv_right (m:=∞) (by simp)).differentiable (by simp) (0:X)
  have ev : fderiv ℝ (fun x => fderiv ℝ t x u) 0 v = fderiv ℝ (fderiv ℝ t) 0 v u := by
    rw [fderiv_clm_apply (show DifferentiableAt ℝ (fderiv ℝ t) 0 from dt)
      (differentiableAt_const u)]
    simp
  have dh := sh.differentiable (by simp) (0:X)
  have dg := sg.differentiable (by simp) (0:X)
  have uh := ((sh.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (0:X)).clm_apply
    (differentiableAt_const u)
  have ug := ((sg.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (0:X)).clm_apply
    (differentiableAt_const u)
  rw [← ev,row,((uh.inner ℝ dg).hasFDerivAt.add (dh.inner ℝ ug).hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply,fderiv_inner_apply ℝ uh dg,fderiv_inner_apply ℝ dh ug]
  simp [hz,gz,hd,gd]

private theorem registered_roll_second_add (P Q : X → Y)
    (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) (z u v : X) :
    fderiv ℝ (fderiv ℝ (P + Q)) z v u =
      fderiv ℝ (fderiv ℝ P) z v u + fderiv ℝ (fderiv ℝ Q) z v u := by
  have eq : fderiv ℝ (P+Q) = fderiv ℝ P + fderiv ℝ Q := funext fun y =>
    fderiv_add (sp.differentiable (by simp) y) (sq.differentiable (by simp) y)
  rw [eq,fderiv_add ((sp.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
    ((sq.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]

set_option maxHeartbeats 8000000 in
/-- The rational coefficient agrees with the old envelope to second
order. The mask correction retains exactly one width factor. -/
theorem registered_roll_mixed_center (a b : Y) (k : X → ℝ) (h E : X → Y)
    (d : ℝ) (pos : 0 < inner ℝ a a + inner ℝ b b)
    (sk : ContDiff ℝ ∞ k) (sh : ContDiff ℝ ∞ h) (se : ContDiff ℝ ∞ E)
    (hz : h 0 = 0) (hd : fderiv ℝ h 0 = 0)
    (ez : E 0 = 0) (ed : fderiv ℝ E 0 = 0) :
    let c := fun y => registeredRollMix a b (h y) (E y) (k y) d
    let μ := fun y => 2*c y - k y
    let P := fun y => μ y • a + (c y • h y + d • E y)
    let Q := fun y => μ y • b
    let P₀ := fun y => k y • a
    let Q₀ := fun y => k y • b
    let A := P - P₀
    let B := Q - Q₀
    ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ A 0 = 0 ∧ B 0 = 0 ∧
      fderiv ℝ A 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
      (∀ u v, fderiv ℝ (fderiv ℝ A) 0 v u =
        k 0 • fderiv ℝ (fderiv ℝ h) 0 v u + d • fderiv ℝ (fderiv ℝ E) 0 v u) ∧
      (∀ u v, fderiv ℝ (fderiv ℝ B) 0 v u = 0) := by
  intro c μ P Q P₀ Q₀ A B
  let r := inner ℝ a a + inner ℝ b b
  let den := fun y => 4*r + inner ℝ (h y) (h y)
  have dn (y) : den y ≠ 0 := by
    have nn : 0 ≤ inner ℝ (h y) (h y) := by rw [real_inner_self_eq_norm_sq]; positivity
    exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0:ℝ)<4) pos) nn).ne'
  have sd : ContDiff ℝ ∞ den := contDiff_const.add (sh.inner ℝ sh)
  have sc : ContDiff ℝ ∞ c :=
    ((contDiff_const.mul sk).sub (contDiff_const.mul (sh.inner ℝ se))).div sd dn
  let g := fun y => k y • h y + (2*d) • E y
  have sg : ContDiff ℝ ∞ g := (sk.smul sh).add (se.const_smul _)
  have gz : g 0 = 0 := by simp [g,hz,ez]
  have gd : fderiv ℝ g 0 = 0 := by
    unfold g
    rw [(((sk.differentiable (by simp) 0).hasFDerivAt.smul
      (sh.differentiable (by simp) 0).hasFDerivAt).add
      ((se.differentiable (by simp) 0).hasFDerivAt.const_smul (2*d))).fderiv]
    simp [hd,hz,ed]
  let t := fun y => inner ℝ (h y) (g y)
  have st : ContDiff ℝ ∞ t := sh.inner ℝ sg
  obtain ⟨tz,td,tdd⟩ := registered_roll_cross h g sh sg hz hd gz gd
  have t₀ : t 0 = 0 := tz
  have d₀ : fderiv ℝ t 0 = 0 := td
  have repr (y) : c y = k y - t y / den y := by
    change (4*r*k y - 2*d*inner ℝ (h y) (E y))/den y = _
    rw [eq_sub_iff_add_eq,← add_div,div_eq_iff (dn y)]
    simp only [t,g,inner_add_right,real_inner_smul_right,den]
    ring
  have cz : c 0 = k 0 := by rw [repr,t₀,zero_div,sub_zero]
  let L := fun (p : Y) y => (-2 / den y) • p
  let U := fun p y => t y • L p y
  have sl (p) : ContDiff ℝ ∞ (L p) := (contDiff_const.div sd dn).smul contDiff_const
  have su (p) : ContDiff ℝ ∞ (U p) := st.smul (sl p)
  have first (p) : fderiv ℝ (U p) 0 = 0 := by
    unfold U
    rw [fderiv_fun_smul (st.differentiable (by simp) 0) ((sl p).differentiable (by simp) 0)]
    simp [t₀,d₀]
  have second (p u v) : fderiv ℝ (fderiv ℝ (U p)) 0 v u = 0 := by
    rw [show fderiv ℝ (fderiv ℝ (U p)) 0 v u = _ from registered_core_smul t (L p) 0 u v st (sl p)]
    simp [t₀,d₀,show fderiv ℝ (fderiv ℝ t) 0 v u = 0 from tdd u v]
  have same (p y) : μ y • p - k y • p = U p y := by
    dsimp only [μ,U,L]
    rw [← sub_smul,smul_smul,repr]
    exact congrArg (fun r : ℝ => r • p) (by ring)
  let H := fun y => c y • h y
  let Z := fun y => d • E y
  have aeq : A = U a + (H+Z) := by
    funext y
    dsimp only [A,P,P₀,Pi.sub_apply,Pi.add_apply,H,Z]
    rw [← same]
    abel
  have beq : B = U b := funext (same b)
  have sH : ContDiff ℝ ∞ H := sc.smul sh
  have sZ : ContDiff ℝ ∞ Z := se.const_smul _
  rw [aeq,beq]
  refine ⟨(su a).add (sH.add sZ),su b,?_,?_,?_,first b,?_,second b⟩
  · simp [U,H,Z,hz,ez,t₀]
  · simp [U,t₀]
  · rw [fderiv_add ((su a).differentiable (by simp) 0) ((sH.add sZ).differentiable (by simp) 0),
      fderiv_add (sH.differentiable (by simp) 0) (sZ.differentiable (by simp) 0),first]
    unfold H Z
    rw [fderiv_fun_smul (sc.differentiable (by simp) 0) (sh.differentiable (by simp) 0),
      ((se.differentiable (by simp) 0).hasFDerivAt.const_smul d).fderiv]
    simp [hd,hz,ed]
  intro u v
  rw [registered_roll_second_add _ _ (su a) (sH.add sZ),registered_roll_second_add _ _ sH sZ,second,
    show fderiv ℝ (fderiv ℝ H) 0 v u = _ from registered_core_smul c h 0 u v sc sh,
    show fderiv ℝ (fderiv ℝ Z) 0 v u = _ from registered_core_smul (fun _ => d) E 0 u v contDiff_const se]
  simp [cz,hz,hd,ez,ed]

#print axioms registered_roll_mixed_center

set_option maxHeartbeats 6400000 in
/-- Transfer the real second jet to physical coordinates. All derivatives
of the carrier phase drop out because both increments vanish to first order. -/
theorem registered_roll_wave_center (A B : X → Y)
    (sA : ContDiff ℝ ∞ A) (sB : ContDiff ℝ ∞ B)
    (az : A 0 = 0) (ad : fderiv ℝ A 0 = 0) (bz : B 0 = 0) (bd : fderiv ℝ B 0 = 0)
    (t : X → ℝ) (st : ContDiff ℝ ∞ t) (z : X) (tz : t z = 0) (d : Pos) :
    let V := registeredRollWave A B t z d
    V z = 0 ∧ fderiv ℝ V z = 0 ∧
    ∀ u v, fderiv ℝ (fderiv ℝ V) z v u = fderiv ℝ (fderiv ℝ A) 0 v u := by
  intro V
  let w := GaussianPrimary.offset z d
  have wz : w z = 0 := by simp [w,GaussianPrimary.offset]
  have sw : ContDiff ℝ ∞ w := (contDiff_id.sub contDiff_const).const_smul _
  let L := (d:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X
  have dw (y) : HasFDerivAt w L y := ((hasFDerivAt_id y).sub_const z).const_smul _
  let f := fun y => (d:ℝ)^2 * Real.cos (t y)
  let g := fun y => -((d:ℝ)^2 * Real.sin (t y))
  have sf : ContDiff ℝ ∞ f := contDiff_const.mul st.cos
  have sg : ContDiff ℝ ∞ g := (contDiff_const.mul st.sin).neg
  let R := fun y => f y • (A ∘ w) y
  let S₁ := fun y => g y • (B ∘ w) y
  have eq : V = R+S₁ := by
    funext y
    simp only [V,registeredRollWave,R,S₁,f,g,Pi.add_apply,Function.comp_apply,w]
    module
  have aux (P : X → Y) (sP : ContDiff ℝ ∞ P) (pz : P 0 = 0) (pd : fderiv ℝ P 0 = 0)
      (a : X → ℝ) (sa : ContDiff ℝ ∞ a) :
      let W := fun y => a y • (P ∘ w) y
      fderiv ℝ W z = 0 ∧ ∀ u v, fderiv ℝ (fderiv ℝ W) z v u =
        (a z * (d:ℝ)⁻¹ * (d:ℝ)⁻¹) • fderiv ℝ (fderiv ℝ P) 0 v u := by
    intro W
    have sp := sP.comp sw
    have vz : (P ∘ w) z = 0 := by rw [Function.comp_apply,wz,pz]
    have row (y u : X) : fderiv ℝ (P ∘ w) y u = fderiv ℝ P (w y) (L u) := by
      rw [((sP.differentiable (by simp) (w y)).hasFDerivAt.comp y (dw y)).fderiv]
      <;> rfl
    have vd : fderiv ℝ (P ∘ w) z = 0 := by
      ext u : 1
      rw [row,wz,pd,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply]
    refine ⟨?_,?_⟩
    · unfold W
      rw [fderiv_fun_smul (sa.differentiable (by simp) z) (sp.differentiable (by simp) z)]
      simp [vz,vd]
    intro u v
    have ev : fderiv ℝ (fun y => fderiv ℝ (P ∘ w) y u) z v =
        fderiv ℝ (fderiv ℝ (P ∘ w)) z v u := by
      rw [fderiv_clm_apply ((sp.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
        (differentiableAt_const u)]
      simp
    have later := ((sP.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (w z)).hasFDerivAt.comp z (dw z)
    have read : (fun y => fderiv ℝ (P ∘ w) y u) =
        fun y => (fderiv ℝ P ∘ w) y (L u) := funext fun y => row y u
    rw [show fderiv ℝ (fderiv ℝ W) z v u = _ from registered_core_smul a (P ∘ w) z u v sa sp,
      vd,vz,← ev,read,fderiv_clm_apply later.differentiableAt (differentiableAt_const (L u)),later.fderiv]
    simp [wz,L,smul_smul,mul_assoc]
  obtain ⟨fr,sr⟩ := aux A sA az ad f sf
  obtain ⟨fi,si⟩ := aux B sB bz bd g sg
  rw [eq]
  have regularR : ContDiff ℝ ∞ R := sf.smul (sA.comp sw)
  have regularI : ContDiff ℝ ∞ S₁ := sg.smul (sB.comp sw)
  refine ⟨by simp [R,S₁,wz,az,bz],?_,?_⟩
  · rw [fderiv_add (regularR.differentiable (by simp) z) (regularI.differentiable (by simp) z)]
    exact (congrArg₂ (· + ·) fr fi).trans (zero_add _)
  intro u v
  have cf : f z * (d:ℝ)⁻¹ * (d:ℝ)⁻¹ = 1 := by
    simp only [f,tz,Real.cos_zero,mul_one]
    field_simp [d.property.ne'] <;> ring
  have cg : g z = 0 := by simp [g,tz]
  rw [registered_roll_second_add _ _ regularR regularI,
    show fderiv ℝ (fderiv ℝ R) z v u = _ from sr u v,
    show fderiv ℝ (fderiv ℝ S₁) z v u = _ from si u v,cf,cg]
  simp

#print axioms registered_roll_wave_center

set_option maxHeartbeats 18000000 in
/-- Repair the literal masked ground carrier without changing either value
or velocity. The physical Gram difference has a width square on the full
body. No nonzero lower bound for the mask or either polarization is needed. -/
theorem registered_roll_actual {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (live : T.cutoff 0 ≠ 0)
    (regular : interior (tsupport T.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support T.cutoff) :
    let z := T.center
    let d := T.width
    let a := m.realCoeff 0
    let b := m.imagCoeff 0
    let G := site.reference ∘ (T.chart.symm : X → M)
    let J := fderiv ℝ G z
    let H := fderiv ℝ (fderiv ℝ G) z
    let k := fun y => T.cutoff y * Real.exp (-(m.damping y y)/2)
    let w := GaussianPrimary.offset z d
    let φ := fun y => m.chirp y y / 2
    let t := fun x => m.frequency (x-z)/(d:ℝ)^2 + φ (w x)
    let P₀ := fun y => k y • a
    let Q₀ := fun y => k y • b
    let fee := fun j A => (registered_local_quadratic_fee (n:=n) j).choose *
      (‖freeGramRightInverse J‖ * A * ‖H‖)
    0 < inner ℝ a a + inner ℝ b b → Function.Injective J →
    (∀ x, inner ℝ (J x) a = 0) → (∀ x, inner ℝ (J x) b = 0) →
    T.nativeReal = registeredRollWave P₀ Q₀ t z d →
    T.nativeImag = registeredRollWave Q₀ (-P₀) t z d →
    ∃ (U : FixedGaussianMaterial site) (h E : X → Y),
      U.source = T.source ∧ U.center = z ∧ U.width = d ∧ U.frequency = T.frequency ∧
      U.cutoff = T.cutoff ∧ U.body = T.body ∧
      U.nativeReal z = T.nativeReal z ∧ U.nativeImag z = T.nativeImag z ∧
      fderiv ℝ U.nativeReal z = fderiv ℝ T.nativeReal z ∧
      fderiv ℝ U.nativeImag z = fderiv ℝ T.nativeImag z ∧
      (∀ δ u v, ForcingJet 1 δ U.chart.target {z}
        (U.spatialSite.sourceProjection site.reference site.σ u v) 0) ∧
      tsupport h ⊆ Metric.closedBall (0:X) 4 ∧ tsupport E ⊆ Metric.closedBall (0:X) 4 ∧
      (∀ j : ℕ, ForcingJet j ⟨1,one_pos⟩ univ univ h (fee j (‖T.frequency‖*‖b‖)) ∧
        ForcingJet j ⟨1,one_pos⟩ univ univ E (fee j (8^j * registeredTransitionShape T j))) ∧
      let c := fun y => registeredRollMix a b (h y) (E y) (k y) d
      let μ := fun y => 2*c y - k y
      let P := fun y => μ y • a + (c y • h y + (d:ℝ) • E y)
      let Q := fun y => μ y • b
      U.nativeReal = registeredRollWave P Q t z d ∧ U.nativeImag = registeredRollWave Q (-P) t z d ∧
      ∀ x u v,
        let ξ := fun j => m.frequency j + (d:ℝ)*fderiv ℝ φ (w x) j
        let energy := fun A : X → Y => inner ℝ (fderiv ℝ A (w x) u) (fderiv ℝ A (w x) v)
        registeredJointPairGram U.nativeReal U.nativeImag x u v -
          registeredJointPairGram T.nativeReal T.nativeImag x u v =
        (d:ℝ)^2 * (energy P + energy Q - (energy P₀ + energy Q₀) +
          ξ u*ξ v*inner ℝ (E (w x)) (E (w x))) / 2 := by
  intro z d a b G J H k w φ t P₀ Q₀ fee pos inj na nb priorR priorI
  have wz : w z = 0 := by simp [w,GaussianPrimary.offset]
  have tz : t z = 0 := by simp [t,wz,φ]
  have sw : ContDiff ℝ ∞ w := (contDiff_id.sub contDiff_const).const_smul _
  have sk : ContDiff ℝ ∞ k := T.regular.mul (((m.damping.contDiff.clm_apply contDiff_id).neg.div_const 2).exp)
  have sφ : ContDiff ℝ ∞ φ := (m.chirp.contDiff.clm_apply contDiff_id).div_const _
  have st : ContDiff ℝ ∞ t :=
    ((m.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _).add (sφ.comp sw)
  have old : registeredCoreProfile T true 0 = k 0 • b := by
    have atZero : T.nativeImag z = (d:ℝ)^2 • registeredCoreProfile T true 0 := by
      have id₀ : T.nativeImag z =
          Real.sin (GaussianPrimary.phase T.frequency z z/(d:ℝ)^2) •
            ((d:ℝ)^2 • registeredCoreProfile T false (w z)) +
          Real.cos (GaussianPrimary.phase T.frequency z z/(d:ℝ)^2) •
            ((d:ℝ)^2 • registeredCoreProfile T true (w z)) :=
        (GaussianPrimary.position_rotation T.frequency T.realShape T.imagShape z d z).2
      simpa [GaussianPrimary.phase,wz] using id₀
    have eq : (d:ℝ)^2 • registeredCoreProfile T true 0 = (d:ℝ)^2 • (k 0 • b) := by
      rw [← atZero,priorI]
      change (d:ℝ)^2 • (Real.cos (t z) • Q₀ (w z) - Real.sin (t z) • (-P₀) (w z)) = _
      simp [tz,wz,Q₀]
    simpa only [inv_smul_smul₀ (pow_ne_zero 2 d.property.ne')] using
      congrArg (fun y : Y => ((d:ℝ)^2)⁻¹ • y) eq
  have mem : z ∈ T.body := ⟨0,subset_tsupport _ live,by simp [z]⟩
  have sf : ContDiffOn ℝ ∞ G T.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas T.spatialSite.maximal)).contDiffOn
  have sym : ∀ x y, H x y = H y x :=
    ((sf.contDiffAt (T.chart.open_target.mem_nhds (T.target mem))).isSymmSndFDerivAt (by simp)).eq
  obtain ⟨h,E,sh,se,hz,hd,ez,ed,ah,bh,ae,be,loc,held,within,hess,paid⟩ :=
    registered_roll_bends T live regular J H a b (k 0) old sym inj na nb
  obtain ⟨U,home,center,width,same,cut,body,re,im⟩ :=
    registered_roll_material T m freq h E sh se held pos
  let c := fun y => registeredRollMix a b (h y) (E y) (k y) d
  let μ := fun y => 2*c y - k y
  let P := fun y => μ y • a + (c y • h y + (d:ℝ) • E y)
  let Q := fun y => μ y • b
  have real : U.nativeReal = registeredRollWave P Q t z d := re
  have imag : U.nativeImag = registeredRollWave Q (-P) t z d := im
  let A := P - P₀
  let Z := Q - Q₀
  obtain ⟨sA,sZ,az,zz,ad,zd,acc,_⟩ := registered_roll_mixed_center a b k h E d pos sk sh se hz hd ez ed
  have re₁ : U.nativeReal - T.nativeReal = registeredRollWave A Z t z d := by
    funext x
    simp only [real,priorR,registeredRollWave,A,Z,Pi.sub_apply]
    module
  have im₁ : U.nativeImag - T.nativeImag = registeredRollWave Z (-A) t z d := by
    funext x
    simp only [imag,priorI,registeredRollWave,A,Z,Pi.sub_apply,Pi.neg_apply]
    module
  have neg : fderiv ℝ (-A) 0 = 0 := by
    rw [show fderiv ℝ (-A) 0 = _ from ((sA.differentiable (by simp) 0).hasFDerivAt.neg).fderiv,ad,neg_zero]
  obtain ⟨vr,dr,dd⟩ := registered_roll_wave_center A Z sA sZ az ad zz zd t st z tz d
  obtain ⟨vi,di,_⟩ := registered_roll_wave_center Z (-A) sZ sA.neg zz zd
    (by rw [Pi.neg_apply,show A 0 = 0 from az,neg_zero]) neg t st z tz d
  rw [← re₁] at vr dr dd
  rw [Pi.sub_apply] at vr
  rw [← im₁] at vi di
  rw [Pi.sub_apply] at vi
  have smooth : ContDiff ℝ ∞ T.nativeReal ∧ ContDiff ℝ ∞ T.nativeImag :=
    ⟨T.spatialSite.local_smooth.1,T.spatialSite.local_smooth.2⟩
  have fresh : ContDiff ℝ ∞ U.nativeReal ∧ ContDiff ℝ ∞ U.nativeImag :=
    ⟨U.spatialSite.local_smooth.1,U.spatialSite.local_smooth.2⟩
  have readR : fderiv ℝ (U.nativeReal-T.nativeReal) = fderiv ℝ U.nativeReal - fderiv ℝ T.nativeReal :=
    funext fun y => fderiv_sub (fresh.1.differentiable (by simp) y) (smooth.1.differentiable (by simp) y)
  rw [readR,Pi.sub_apply] at dr
  rw [fderiv_sub (fresh.2.differentiable (by simp) z) (smooth.2.differentiable (by simp) z)] at di
  have vel := sub_eq_zero.mp dr
  refine ⟨U,h,E,home,center,width,same,cut,body,sub_eq_zero.mp vr,sub_eq_zero.mp vi,vel,
    sub_eq_zero.mp di,?_,loc,within,paid,re,im,?_⟩
  · have chart : U.chart = T.chart := by rw [FixedGaussianMaterial.chart,home] <;> rfl
    have ready := registered_core_projection U (by rw [cut]; exact live)
    dsimp only at ready
    rw [chart,center,vel] at ready
    have normal (l p y : X) : inner ℝ (J l) (fderiv ℝ T.nativeReal y p) = 0 := by
      have off : (fun x => inner ℝ (J l) (T.nativeReal x)) = fun _ => (0:ℝ) := by
        funext x
        rw [priorR]
        simp [registeredRollWave,P₀,Q₀,inner_sub_right,real_inner_smul_right,na,nb]
      have null : fderiv ℝ (fun x => inner ℝ (J l) (T.nativeReal x)) y p = 0 := by rw [off]; simp
      rw [fderiv_inner_apply ℝ (differentiableAt_const (J l)) (smooth.1.differentiable (by simp) y)] at null
      simpa using null
    have orth (l p q : X) : inner ℝ (J l) (fderiv ℝ (fderiv ℝ T.nativeReal) z q p) = 0 := by
      have off : (fun y => inner ℝ (J l) (fderiv ℝ T.nativeReal y p)) = fun _ => (0:ℝ) :=
        funext (normal l p)
      have reg := (smooth.1.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
      have null : fderiv ℝ (fun y => inner ℝ (J l) (fderiv ℝ T.nativeReal y p)) z q = 0 := by rw [off]; simp
      rw [fderiv_inner_apply ℝ (differentiableAt_const (J l)) (reg.clm_apply (differentiableAt_const p)),
        fderiv_clm_apply reg (differentiableAt_const p)] at null
      simpa using null
    intro δ i j
    rw [chart]
    refine ready (fun l p => normal l p z) ?_ δ i j
    intro i' j' k'
    have change₂ := (dd i' j').trans (acc i' j')
    rw [readR,fderiv_sub ((fresh.1.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
      ((smooth.1.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z),
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply] at change₂
    have id₂ := hess i' j' k'
    rw [← change₂,inner_sub_right,orth,sub_zero] at id₂
    exact id₂
  intro x u v ξ energy
  rw [real,imag,priorR,priorI]
  have eq := registered_roll_mixed_gram a b k h E t z d pos sk sh se st ah bh ae be x u v
  dsimp only at eq
  have phase (j) : (d:ℝ)^2*fderiv ℝ t x j = ξ j :=
    registered_roll_phase m.frequency φ sφ z d x j
  rw [phase,phase] at eq
  exact eq

#print axioms registered_roll_actual

end SupportPrice
end QuarterGauge
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
