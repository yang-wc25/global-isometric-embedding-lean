import CriticalEmbedding.Feedback.RollWave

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

section RollCompact

/-- Polarization, two orthogonal bends, the old material profiles, and the
width, chirp and normalized coordinate. Only the polarization and first
bend have been divided by the length of the two polarizations. -/
abbrev RegisteredRollInput (n : ℕ) :=
  let V := CriticalEmbedding.E (criticalDim n)
  let W := CriticalEmbedding.E n
  ((V × V) × (V × V)) × ((V × V) × (ℝ × (W →L[ℝ] W →L[ℝ] ℝ) × W))

abbrev RegisteredRollOutput (n : ℕ) :=
  let V := CriticalEmbedding.E (criticalDim n)
  ((V × V) × (V × V)) × ((V × V) × ℝ)

def registeredRollDecode (x : RegisteredRollInput n) : RegisteredRollOutput n :=
  let a := x.1.1.1
  let b := x.1.1.2
  let h := x.1.2.1
  let e := x.1.2.2
  let p := x.2.1.1
  let q := x.2.1.2
  let d := x.2.2.1
  let y := x.2.2.2.2
  let t := x.2.2.2.1 y y / 2
  let A := Real.cos t • p + Real.sin t • q
  let B := Real.cos t • q - Real.sin t • p
  let k := inner ℝ a A + inner ℝ b B
  let c := (4*k-2*d*inner ℝ h e)/(4+inner ℝ h h)
  let P := (2*c-k) • a + (c • h + d • e)
  let Q := (2*c-k) • b
  (((A,B),(P,Q)),((Real.cos t • P - Real.sin t • Q, Real.sin t • P + Real.cos t • Q), t))

set_option maxHeartbeats 6000000 in
theorem registered_roll_decode_smooth :
    ContDiff ℝ ∞ (registeredRollDecode (n:=n)) := by
  let T := RegisteredRollInput n
  have a : ContDiff ℝ ∞ (fun x : T => x.1.1.1) := contDiff_fst.fst.fst
  have b : ContDiff ℝ ∞ (fun x : T => x.1.1.2) := contDiff_fst.fst.snd
  have h : ContDiff ℝ ∞ (fun x : T => x.1.2.1) := contDiff_fst.snd.fst
  have e : ContDiff ℝ ∞ (fun x : T => x.1.2.2) := contDiff_fst.snd.snd
  have p : ContDiff ℝ ∞ (fun x : T => x.2.1.1) := contDiff_snd.fst.fst
  have q : ContDiff ℝ ∞ (fun x : T => x.2.1.2) := contDiff_snd.fst.snd
  have d : ContDiff ℝ ∞ (fun x : T => x.2.2.1) := contDiff_snd.snd.fst
  have u : ContDiff ℝ ∞ (fun x : T => x.2.2.2.1) := contDiff_snd.snd.snd.fst
  have y : ContDiff ℝ ∞ (fun x : T => x.2.2.2.2) := contDiff_snd.snd.snd.snd
  have t := ((u.clm_apply y).clm_apply y).div_const (2:ℝ)
  have A := (t.cos.smul p).add (t.sin.smul q)
  have B := (t.cos.smul q).sub (t.sin.smul p)
  have k := (a.inner ℝ A).add (b.inner ℝ B)
  have nn (x : T) : 4 + inner ℝ x.1.2.1 x.1.2.1 ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have const (z : ℝ) : ContDiff ℝ ∞ (fun _ : T => z) := contDiff_const
  have c := (((const 4).mul k).sub
    (((const 2).mul d).mul (h.inner ℝ e))).div
      ((const 4).add (h.inner ℝ h)) nn
  have r := ((const 2).mul c).sub k
  have P := (r.smul a).add ((c.smul h).add (d.smul e))
  have Q := r.smul b
  exact ((A.prodMk B).prodMk (P.prodMk Q)).prodMk
    ((((t.cos.smul P).sub (t.sin.smul Q)).prodMk ((t.sin.smul P).add (t.cos.smul Q))).prodMk t)

private theorem registered_roll_pack {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {Z : Set X} {K : ℝ} {f : X → V} {g : X → W}
    (hf : ForcingJet N ⟨1,one_pos⟩ univ Z f K) (hg : ForcingJet N ⟨1,one_pos⟩ univ Z g K) :
    ForcingJet N ⟨1,one_pos⟩ univ Z (fun z => (f z,g z)) K := by
  have smooth := hf.smooth.prodMk hg.smooth
  refine ⟨smooth,smooth.of_le (by simp),hf.budget.2.1,?_⟩
  intro k hk z hz
  have sf := contDiffOn_univ.mp hf.smooth
  have sg := contDiffOn_univ.mp hg.smooth
  change (1:ℝ)^k * _ ≤ _
  rw [one_pow,one_mul,iteratedFDeriv_prodMk sf.contDiffAt sg.contDiffAt
    (by simp : (k : ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
  exact max_le (by simpa only [one_pow,one_mul] using hf.budget.2.2 k hk z hz)
    (by simpa only [one_pow,one_mul] using hg.budget.2.2 k hk z hz)

private theorem registered_roll_unpack {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {Z : Set X} {K : ℝ} {f : X → V × W}
    (hf : ForcingJet N ⟨1,one_pos⟩ univ Z f K) :
    ForcingJet N ⟨1,one_pos⟩ univ Z (fun z => (f z).1) K ∧
    ForcingJet N ⟨1,one_pos⟩ univ Z (fun z => (f z).2) K := by
  constructor
  · exact (ForcingJet.linear isOpen_univ (subset_univ Z) (ContinuousLinearMap.fst ℝ V W) hf).increase
      ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le _ _ _) hf.budget.2.1).trans_eq
        (one_mul _))
  exact (ForcingJet.linear isOpen_univ (subset_univ Z) (ContinuousLinearMap.snd ℝ V W) hf).increase
    ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le _ _ _) hf.budget.2.1).trans_eq
      (one_mul _))

set_option maxHeartbeats 6500000 in
/-- The fee depends only on dimension, order and an upper bound on the input
jets. In particular, it does not depend on a lower bound on the mask. -/
theorem registered_roll_compact (N : ℕ) (L₁ : ℝ) (one : 1 ≤ L₁) :
    ∃ K : ℝ, L₁ ≤ K ∧ ∀ (Z : Set X) (f : X → RegisteredRollInput n),
      ForcingJet N ⟨1,one_pos⟩ univ Z f L₁ →
      ForcingJet N ⟨1,one_pos⟩ univ Z (registeredRollDecode ∘ f) K := by
  let g := registeredRollDecode (n:=n)
  have sg : ContDiff ℝ ∞ g := registered_roll_decode_smooth
  let B := Metric.closedBall (0 : RegisteredRollInput n) L₁
  obtain ⟨A,na,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => B)
    (fun _ => isCompact_closedBall _ _) (fun _ => g) (fun _ _ _ => sg.contDiffAt) 0 N
  let fee := ∑ i ∈ Finset.range (N+1), (i.factorial:ℝ)*A*L₁^i
  have nl : 0 ≤ L₁ := zero_le_one.trans one
  refine ⟨max L₁ fee,le_max_left _ _,?_⟩
  intro Z f hf
  have sf := contDiffOn_univ.mp hf.smooth
  have smooth : ContDiffOn ℝ ∞ (g ∘ f) univ := (sg.comp sf).contDiffOn
  have outer : ContDiffOn ℝ ∞ g univ := sg.contDiffOn
  refine ⟨smooth,smooth.of_le (by simp),nl.trans (le_max_left _ _),?_⟩
  intro k hk z hz
  have atZ (i : ℕ) (hi : i ≤ N) : ‖iteratedFDeriv ℝ i f z‖ ≤ L₁ := by
    simpa only [one_pow,one_mul] using hf.budget.2.2 i hi z hz
  have mem : f z ∈ B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa only [norm_iteratedFDeriv_zero] using atZ 0 (Nat.zero_le _)
  have chain := norm_iteratedFDerivWithin_comp_le
    (outer.of_le (by simp : (k:ℕ∞ω) ≤ ∞))
    (hf.smooth.of_le (by simp : (k:ℕ∞ω) ≤ ∞)) (n:=k) le_rfl
    isOpen_univ.uniqueDiffOn isOpen_univ.uniqueDiffOn (fun _ _ => mem_univ _) (mem_univ z)
    (C:=A) («D»:=L₁)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_univ (mem_univ (f z))]
      exact cap () i (hi.trans hk) _ mem)
    (fun i hi hik => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_univ (mem_univ z)]
      exact (atZ i (hik.trans hk)).trans (le_self_pow₀ one (by omega)))
  rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)] at chain
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (g ∘ f) z‖ ≤ _
  rw [one_pow,one_mul]
  exact chain.trans ((Finset.single_le_sum
    (f:=fun i : ℕ => (i.factorial:ℝ)*A*L₁^i)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : k < N+1))).trans
      (le_max_right _ _))

#print axioms registered_roll_compact

end RollCompact

set_option maxHeartbeats 4800000 in
/-- Read the actual two slow profiles at the original width and center. -/
theorem registered_roll_read {site : Site} (T : FixedGaussianMaterial site)
    (P Q : X → Y) (φ : X → ℝ) :
    let z := T.center
    let d := T.width
    let t := fun x => T.frequency (x-z)/(d:ℝ)^2 + φ (GaussianPrimary.offset z d x)
    T.nativeReal = registeredRollWave P Q t z d →
    T.nativeImag = registeredRollWave Q (-P) t z d →
    ∀ y, registeredCoreProfile T false y = Real.cos (φ y) • P y - Real.sin (φ y) • Q y ∧
      registeredCoreProfile T true y = Real.sin (φ y) • P y + Real.cos (φ y) • Q y := by
  intro z d t re im y
  let x := z+(d:ℝ) • y
  let δ := (d:ℝ)^2
  let θ := GaussianPrimary.phase T.frequency z x/δ
  have yy : GaussianPrimary.offset z d x = y := GaussianPrimary.offset_centered d.property.ne' z y
  have r : T.nativeReal x = Real.cos θ • (δ • registeredCoreProfile T false y) -
      Real.sin θ • (δ • registeredCoreProfile T true y) := by
    rw [← yy]
    exact (GaussianPrimary.position_rotation T.frequency T.realShape T.imagShape z d x).1
  have i : T.nativeImag x = Real.sin θ • (δ • registeredCoreProfile T false y) +
      Real.cos θ • (δ • registeredCoreProfile T true y) := by
    rw [← yy]
    exact (GaussianPrimary.position_rotation T.frequency T.realShape T.imagShape z d x).2
  have undo (a : Y) : (Real.cos θ ^ 2 + Real.sin θ ^ 2) • (δ • a) = δ • a := by
    rw [Real.cos_sq_add_sin_sq,one_smul]
  have nz : δ ≠ 0 := pow_ne_zero _ d.property.ne'
  have cancel {a b : Y} (h : δ • a = δ • b) : a = b := by
    simpa only [inv_smul_smul₀ nz] using congrArg (fun w : Y => δ⁻¹ • w) h
  have angle : t x = θ + φ y := by dsimp only [t]; rw [yy] <;> rfl
  constructor
  · apply cancel
    calc
      _ = Real.cos θ • T.nativeReal x + Real.sin θ • T.nativeImag x := by
        rw [← undo (registeredCoreProfile T false y),r,i]
        module
      _ = _ := by
        rw [re,im,← undo (Real.cos (φ y) • P y - Real.sin (φ y) • Q y)]
        simp only [registeredRollWave,angle,yy,Real.cos_add,Real.sin_add,Pi.neg_apply,δ]
        module
  apply cancel
  calc
    _ = Real.cos θ • T.nativeImag x - Real.sin θ • T.nativeReal x := by
      rw [← undo (registeredCoreProfile T true y),r,i]
      module
    _ = _ := by
      rw [re,im,← undo (Real.sin (φ y) • P y + Real.cos (φ y) • Q y)]
      simp only [registeredRollWave,angle,yy,Real.cos_add,Real.sin_add,Pi.neg_apply,δ]
      module

private theorem registered_roll_normal_coefficient (a b h e : Y) (R k d : ℝ)
    (pos : 0 < R) (sq : inner ℝ a a + inner ℝ b b = R^2) :
    let A := R⁻¹ • a
    let B := R⁻¹ • b
    let H := R⁻¹ • h
    let c := registeredRollMix a b h e k d
    inner ℝ A (k • a) + inner ℝ B (k • b) = R*k ∧
    (4*(R*k)-2*d*inner ℝ H e)/(4+inner ℝ H H) = R*c := by
  intro A B H c
  have rr : 0 < inner ℝ a a + inner ℝ b b := by rw [sq]; positivity
  have nn : 0 ≤ inner ℝ h h := by rw [real_inner_self_eq_norm_sq]; positivity
  have den : 4*(inner ℝ a a + inner ℝ b b) + inner ℝ h h ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) rr) nn).ne'
  have den' : 4+inner ℝ H H ≠ 0 := by rw [real_inner_self_eq_norm_sq]; positivity
  constructor
  · dsimp only [A,B]
    rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
    calc
      _ = R⁻¹ * ((inner ℝ a a + inner ℝ b b) * k) := by ring
      _ = R*k := by rw [sq]; field_simp [pos.ne'] <;> ring
  have eq : c*(4*(inner ℝ a a + inner ℝ b b)+inner ℝ h h) =
      4*(inner ℝ a a + inner ℝ b b)*k-2*d*inner ℝ h e := div_mul_cancel₀ _ den
  rw [sq] at eq
  rw [div_eq_iff den']
  dsimp only [H]
  simp only [real_inner_smul_left,real_inner_smul_right]
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = 4 * R^2 * k - 2*d*inner ℝ h e := by field_simp [pos.ne'] <;> ring
    _ = c*(4*R^2+inner ℝ h h) := eq.symm
    _ = _ := by field_simp [pos.ne'] <;> ring

set_option maxHeartbeats 5000000 in
/-- The normalized map reproduces the old and new slow fields and the
actual output profiles, including the chirp on both branches. -/
theorem registered_roll_decode_exact (a b h e p q : Y) (R k d : ℝ)
    (chirp : X →L[ℝ] X →L[ℝ] ℝ) (y : X) (pos : 0 < R)
    (sq : inner ℝ a a + inner ℝ b b = R^2) :
    let t := chirp y y / 2
    let c := registeredRollMix a b h e k d
    let P := (2*c-k) • a + (c • h + d • e)
    let Q := (2*c-k) • b
    p = Real.cos t • (k • a) - Real.sin t • (k • b) →
    q = Real.sin t • (k • a) + Real.cos t • (k • b) →
    registeredRollDecode (n:=n) (((R⁻¹ • a,R⁻¹ • b),(R⁻¹ • h,e)),((p,q),(d,chirp,y))) =
      (((k • a,k • b),(P,Q)),((Real.cos t • P - Real.sin t • Q,
        Real.sin t • P + Real.cos t • Q),t)) := by
  intro t c P Q pr qr
  have undo (v : Y) : (Real.cos t ^ 2 + Real.sin t ^ 2) • v = v := by
    rw [Real.cos_sq_add_sin_sq,one_smul]
  have first : Real.cos t • p + Real.sin t • q = k • a := by
    rw [← undo (k • a),pr,qr]
    module
  have second : Real.cos t • q - Real.sin t • p = k • b := by
    rw [← undo (k • b),pr,qr]
    module
  obtain ⟨ka,ca⟩ := registered_roll_normal_coefficient (n:=n) a b h e R k d pos sq
  have r : (2*(R*c)-R*k) = R*(2*c-k) := by ring
  have move (v : Y) (s : ℝ) : (R*s) • (R⁻¹ • v) = s • v := by
    rw [mul_comm R s,mul_smul,smul_inv_smul₀ pos.ne']
  change (4*(R*k)-2*d*inner ℝ (R⁻¹ • h) e)/(4+inner ℝ (R⁻¹ • h) (R⁻¹ • h)) = R*c at ca
  dsimp only [registeredRollDecode]
  rw [first,second,ka,ca,r,move,move,move]

#print axioms registered_roll_decode_exact

section RollPrice

def registeredRollInputPrice (n N : ℕ) (V : ℝ) : ℝ :=
  let I := registeredWindowCost (N+1) ⟨1,one_pos⟩ (Metric.closedBall (0 : CriticalEmbedding.E n) 4) id
  let K := (registered_local_quadratic_fee (n:=n) (N+1)).choose
  max 1 (max I (max V (max (K*(V*V)) (K*(V*(8^(N+1)*V))))))

theorem registered_roll_input_one (n N : ℕ) (V : ℝ) : 1 ≤ registeredRollInputPrice n N V :=
  le_max_left _ _

def registeredRollProfilePrice (n N : ℕ) (V : ℝ) : ℝ :=
  (registered_roll_compact (n:=n) (N+1) _ (registered_roll_input_one n N V)).choose

theorem registered_roll_profile_ge (n N : ℕ) (V : ℝ) :
    V ≤ registeredRollProfilePrice n N V :=
  (show V ≤ registeredRollInputPrice n N V from
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
    (registered_roll_compact (n:=n) (N+1) _ (registered_roll_input_one n N V)).choose_spec.1

private theorem registered_roll_local {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} {Z : Set X} {K A : ℝ} {f : X → V}
    (hf : ForcingJet N ⟨1,one_pos⟩ univ univ f A) (ha : A ≤ K) :
    ForcingJet N ⟨1,one_pos⟩ univ Z f K :=
  ⟨hf.smooth,hf.budget.1,hf.budget.2.1.trans ha,
    fun k hk z _ => (hf.budget.2.2 k hk z (mem_univ _)).trans ha⟩

private theorem registered_roll_extend {N : ℕ} {Z : Set X} {K : ℝ} {f g : X → Y}
    (hf : ForcingJet N ⟨1,one_pos⟩ univ Z f K)
    (hg : ForcingJet N ⟨1,one_pos⟩ univ univ g K)
    (eq : ∀ x ∉ Z, f =ᶠ[𝓝 x] g) :
    ForcingJet N ⟨1,one_pos⟩ univ univ f K := by
  refine ⟨hf.smooth,hf.budget.1,hf.budget.2.1,?_⟩
  intro k hk x hx
  by_cases hit : x ∈ Z
  · exact hf.budget.2.2 k hk x hit
  rw [((eq x hit).iteratedFDeriv ℝ k).eq_of_nhds]
  exact hg.budget.2.2 k hk x hx

private theorem registered_roll_shape {site : Site} (T : FixedGaussianMaterial site)
    (N : ℕ) (K : ℝ)
    (f : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (registeredCoreProfile T false) K)
    (g : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (registeredCoreProfile T true) K) :
    registeredTransitionShape T N ≤ K := by
  let Z := GaussianPrimary.offset T.center T.width '' T.body
  have so : ContDiff ℝ ∞ (GaussianPrimary.offset T.center T.width) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact T.cutoff T.compact T.center T.width).image so.continuous
  exact max_le ((registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ _ compact isOpen_univ
      (subset_univ _) f.smooth).2 _ (registered_roll_local f le_rfl))
    ((registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ _ compact isOpen_univ
      (subset_univ _) g.smooth).2 _ (registered_roll_local g le_rfl))

set_option maxHeartbeats 8500000 in
private theorem registered_roll_input {site : Site} (T : FixedGaussianMaterial site)
    (N : ℕ) (V : ℝ) (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (a b : Y) (h e : X → Y) (chirp : X →L[ℝ] X →L[ℝ] ℝ)
    (r : ℝ) (pr : 0 < r) (sq : inner ℝ a a + inner ℝ b b = r^2)
    (jhv : ‖freeGramRightInverse J‖*‖H‖ ≤ V)
    (fv : ‖T.frequency‖ ≤ V) (cv : ‖chirp‖ ≤ V) (dv : (T.width:ℝ) ≤ V)
    (tv : registeredTransitionShape T N ≤ V) (sv : registeredTransitionShape T (N+1) ≤ V) :
    let fee := fun A => (registered_local_quadratic_fee (n:=n) (N+1)).choose *
      (‖freeGramRightInverse J‖ * A * ‖H‖)
    let Z := Metric.closedBall (0:X) 4
    let input : X → RegisteredRollInput n := fun y =>
      (((r⁻¹ • a,r⁻¹ • b),(r⁻¹ • h y,e y)),
        ((registeredCoreProfile T false y,registeredCoreProfile T true y),((T.width:ℝ),chirp,y)))
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ h (fee (‖T.frequency‖*‖b‖)) →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ e (fee (8^(N+1) * registeredTransitionShape T (N+1))) →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ Z input (registeredRollInputPrice n N V) := by
  intro fee Z input hp ep
  let L₁ := registeredRollInputPrice n N V
  let I := registeredWindowCost (N+1) ⟨1,one_pos⟩ Z id
  let K := (registered_local_quadratic_fee (n:=n) (N+1)).choose
  have nk : 0 ≤ K := (registered_local_quadratic_fee (n:=n) (N+1)).choose_spec.1
  have nv := (norm_nonneg _).trans fv
  have every : max 1 (max I (max V (max (K*(V*V)) (K*(V*(8^(N+1)*V)))))) ≤ L₁ := le_rfl
  simp only [max_le_iff] at every
  obtain ⟨one,ii,vl,hl,el⟩ := every
  have norms : ‖a‖^2 + ‖b‖^2 = r^2 := by simpa only [real_inner_self_eq_norm_sq] using sq
  have ra : ‖a‖ ≤ r := by nlinarith [sq_nonneg ‖b‖]
  have rb : ‖b‖ ≤ r := by nlinarith [sq_nonneg ‖a‖]
  have norm (v : Y) (small : ‖v‖ ≤ r) : ‖r⁻¹ • v‖ ≤ L₁ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr)]
    exact (mul_le_mul_of_nonneg_left small (inv_pos.mpr pr).le).trans
      ((inv_mul_cancel₀ pr.ne').le.trans one)
  have hd : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z (fun y => r⁻¹ • h y) L₁ := by
    apply registered_roll_local (ForcingJet.scale isOpen_univ Subset.rfl r⁻¹ hp)
    rw [abs_of_pos (inv_pos.mpr pr)]
    have bound : fee (‖T.frequency‖*‖b‖) ≤ K*(V*(V*r)) := by
      unfold fee
      rw [mul_right_comm ‖freeGramRightInverse J‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul jhv (mul_le_mul fv rb (norm_nonneg _) nv)
        (by positivity) nv) nk
    exact (mul_le_mul_of_nonneg_left bound (inv_pos.mpr pr).le).trans
      ((show r⁻¹ * (K*(V*(V*r))) = K*(V*V) by field_simp [pr.ne'] <;> ring).le.trans hl)
  have ed : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z e L₁ := by
    apply registered_roll_local ep
    have s0 := (registered_profile_global T (N+1) false).2.budget.2.1
    unfold fee
    rw [mul_right_comm ‖freeGramRightInverse J‖]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul jhv
      (mul_le_mul_of_nonneg_left sv (by positivity)) (by positivity) nv) nk).trans el
  have coord := (registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ id (isCompact_closedBall _ _)
    isOpen_univ (subset_univ _) contDiff_id.contDiffOn).1.increase ii
  have width : ‖(T.width:ℝ)‖ ≤ L₁ := by
    rw [Real.norm_eq_abs,abs_of_pos T.width.property]
    exact dv.trans vl
  have old (im : Bool) : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z (registeredCoreProfile T im) L₁ :=
    registered_roll_local (registered_profile_global T N im).2 (tv.trans vl)
  exact registered_roll_pack (registered_roll_pack
      (registered_roll_pack ((ForcingJet.const (r⁻¹ • a)).increase (norm a ra))
        ((ForcingJet.const (r⁻¹ • b)).increase (norm b rb))) (registered_roll_pack hd ed))
    (registered_roll_pack (registered_roll_pack (old false) (old true))
      (registered_roll_pack ((ForcingJet.const (T.width:ℝ)).increase width)
        (registered_roll_pack ((ForcingJet.const chirp).increase (cv.trans vl)) coord)))

set_option maxHeartbeats 17000000 in
/-- Charge the identical installation returned by registered_roll_actual.
The two old profile bounds are at consecutive orders. The higher one
controls the derivative of the mask. All slow profiles are charged where
the repairs can change the Gram, while the installed price is global. -/
theorem registered_roll_profile_price {site : Site} (T U : FixedGaussianMaterial site)
    (N : ℕ) (V : ℝ) (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (a b : Y) (h e : X → Y) (chirp : X →L[ℝ] X →L[ℝ] ℝ) (k : X → ℝ)
    (pos : 0 < inner ℝ a a + inner ℝ b b)
    (jhv : ‖freeGramRightInverse J‖*‖H‖ ≤ V)
    (fv : ‖T.frequency‖ ≤ V) (cv : ‖chirp‖ ≤ V) (dv : (T.width:ℝ) ≤ V)
    (tv : registeredTransitionShape T N ≤ V) (sv : registeredTransitionShape T (N+1) ≤ V)
    (center : U.center = T.center) (width : U.width = T.width)
    (same : U.frequency = T.frequency) :
    let z := T.center
    let d := T.width
    let φ := fun y => chirp y y / 2
    let t := fun x => T.frequency (x-z)/(d:ℝ)^2 + φ (GaussianPrimary.offset z d x)
    let A := fun y => k y • a
    let B := fun y => k y • b
    let c := fun y => registeredRollMix a b (h y) (e y) (k y) d
    let μ := fun y => 2*c y-k y
    let P := fun y => μ y • a + (c y • h y + (d:ℝ) • e y)
    let Q := fun y => μ y • b
    let Z := Metric.closedBall (0:X) 4
    let fee := fun C => (registered_local_quadratic_fee (n:=n) (N+1)).choose *
      (‖freeGramRightInverse J‖ * C * ‖H‖)
    let K := registeredRollProfilePrice n N V
    let jet := fun f : X → Y => ForcingJet (N+1) ⟨1,one_pos⟩ univ Z f K
    T.nativeReal = registeredRollWave A B t z d →
    T.nativeImag = registeredRollWave B (-A) t z d →
    U.nativeReal = registeredRollWave P Q t z d →
    U.nativeImag = registeredRollWave Q (-P) t z d →
    tsupport h ⊆ Z → tsupport e ⊆ Z →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ h (fee (‖T.frequency‖*‖b‖)) →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ e (fee (8^(N+1) * registeredTransitionShape T (N+1))) →
    registeredTransitionShape U N ≤ K ∧
      jet A ∧ jet B ∧ jet P ∧ jet Q ∧ jet e ∧
      ForcingJet (N+1) ⟨1,one_pos⟩ univ Z φ K ∧
      (∀ x ∉ Z, P =ᶠ[𝓝 x] A ∧ Q =ᶠ[𝓝 x] B) := by
  intro z d φ t A B c μ P Q Z fee K jet priorR priorI re im hs es hp ep
  let r := Real.sqrt (inner ℝ a a + inner ℝ b b)
  have pr : 0 < r := Real.sqrt_pos.mpr pos
  have sq : inner ℝ a a + inner ℝ b b = r^2 := (Real.sq_sqrt pos.le).symm
  let input : X → RegisteredRollInput n := fun y =>
    (((r⁻¹ • a,r⁻¹ • b),(r⁻¹ • h y,e y)),
      ((registeredCoreProfile T false y,registeredCoreProfile T true y),((T.width:ℝ),chirp,y)))
  have data : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z input (registeredRollInputPrice n N V) :=
    registered_roll_input T N V J H a b h e chirp r pr sq jhv fv cv dv tv sv hp ep
  have compact := (registered_roll_compact (n:=n) (N+1) _ (registered_roll_input_one n N V)).choose_spec
  have read := compact.2 Z input data
  have old := registered_roll_read T A B φ priorR priorI
  have fresh := registered_roll_read U P Q φ
  dsimp only at fresh
  rw [center,width,same] at fresh
  have actual := fresh re im
  have decode : registeredRollDecode ∘ input = fun y =>
      (((A y,B y),(P y,Q y)),((registeredCoreProfile U false y,registeredCoreProfile U true y),φ y)) := by
    funext y
    rw [(actual y).1,(actual y).2]
    exact registered_roll_decode_exact a b (h y) (e y) _ _ r (k y) d chirp y pr sq
      (old y).1 (old y).2
  rw [decode] at read
  obtain ⟨four,both⟩ := registered_roll_unpack read
  obtain ⟨ab,pq⟩ := registered_roll_unpack four
  obtain ⟨aj,bj⟩ := registered_roll_unpack ab
  obtain ⟨pj,qj⟩ := registered_roll_unpack pq
  obtain ⟨out,phase⟩ := registered_roll_unpack both
  obtain ⟨left,right⟩ := registered_roll_unpack out
  have jetE : jet e := (registered_roll_unpack
    (registered_roll_unpack (registered_roll_unpack data).1).2).2.increase compact.1
  have far (x : X) (hx : x ∉ Z) : P =ᶠ[𝓝 x] A ∧ Q =ᶠ[𝓝 x] B := by
    have absent : ∀ᶠ y in 𝓝 x, P y = A y ∧ Q y = B y := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun m => hx (hs m)),
        notMem_tsupport_iff_eventuallyEq.mp (fun m => hx (es m))] with y hy ey
      change h y = 0 at hy
      change e y = 0 at ey
      have eq : c y = k y := by
        have den : 4*(inner ℝ a a + inner ℝ b b) ≠ 0 := (mul_pos (by norm_num) pos).ne'
        simp only [c,registeredRollMix,hy,inner_zero_left,mul_zero,sub_zero,add_zero]
        field_simp [den]
      simp [P,Q,A,B,μ,eq,hy,ey,show 2*k y-k y = k y by ring]
    exact ⟨absent.mono fun _ h' => h'.1,absent.mono fun _ h' => h'.2⟩
  refine ⟨?_,aj,bj,pj,qj,jetE,phase,far⟩
  have oldJet (im : Bool) : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (registeredCoreProfile T im) K :=
    (registered_profile_global T N im).2.increase (tv.trans (registered_roll_profile_ge n N V))
  apply registered_roll_shape U N K
  · apply registered_roll_extend left (oldJet false)
    intro x hx
    filter_upwards [(far x hx).1,(far x hx).2] with y hy ey
    rw [(actual y).1,(old y).1,hy,ey]
  apply registered_roll_extend right (oldJet true)
  intro x hx
  filter_upwards [(far x hx).1,(far x hx).2] with y hy ey
  rw [(actual y).2,(old y).2,hy,ey]

#print axioms registered_roll_profile_price

end RollPrice

section RollChange

/-- A scaled difference. The slot formerly occupied by the width is γ,
the scale of the first bend. The old profiles are divided by S, and the
second bend already contains its width. -/
def registeredRollChange (x : RegisteredRollInput n) : Y × Y :=
  let a := x.1.1.1
  let b := x.1.1.2
  let h := x.1.2.1
  let e := x.1.2.2
  let p := x.2.1.1
  let q := x.2.1.2
  let γ := x.2.2.1
  let y := x.2.2.2.2
  let t := x.2.2.2.1 y y / 2
  let A := Real.cos t • p + Real.sin t • q
  let B := Real.cos t • q - Real.sin t • p
  let k := inner ℝ a A + inner ℝ b B
  let α := (-γ)*(k*inner ℝ h h+2*inner ℝ h e)/(4+inner ℝ (γ • h) (γ • h))
  let P := (2*α) • a + ((k+γ*α) • h + e)
  let Q := (2*α) • b
  (Real.cos t • P - Real.sin t • Q, Real.sin t • P + Real.cos t • Q)

set_option maxHeartbeats 6000000 in
theorem registered_roll_change_smooth :
    ContDiff ℝ ∞ (registeredRollChange (n:=n)) := by
  let T := RegisteredRollInput n
  have a : ContDiff ℝ ∞ (fun x : T => x.1.1.1) := contDiff_fst.fst.fst
  have b : ContDiff ℝ ∞ (fun x : T => x.1.1.2) := contDiff_fst.fst.snd
  have h : ContDiff ℝ ∞ (fun x : T => x.1.2.1) := contDiff_fst.snd.fst
  have e : ContDiff ℝ ∞ (fun x : T => x.1.2.2) := contDiff_fst.snd.snd
  have p : ContDiff ℝ ∞ (fun x : T => x.2.1.1) := contDiff_snd.fst.fst
  have q : ContDiff ℝ ∞ (fun x : T => x.2.1.2) := contDiff_snd.fst.snd
  have γ : ContDiff ℝ ∞ (fun x : T => x.2.2.1) := contDiff_snd.snd.fst
  have u : ContDiff ℝ ∞ (fun x : T => x.2.2.2.1) := contDiff_snd.snd.snd.fst
  have y : ContDiff ℝ ∞ (fun x : T => x.2.2.2.2) := contDiff_snd.snd.snd.snd
  have t := ((u.clm_apply y).clm_apply y).div_const (2:ℝ)
  have A := (t.cos.smul p).add (t.sin.smul q)
  have B := (t.cos.smul q).sub (t.sin.smul p)
  have k := (a.inner ℝ A).add (b.inner ℝ B)
  have nn (x : T) : 4 + inner ℝ (x.2.2.1 • x.1.2.1) (x.2.2.1 • x.1.2.1) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have const (z : ℝ) : ContDiff ℝ ∞ (fun _ : T => z) := contDiff_const
  have α := (γ.neg.mul ((k.mul (h.inner ℝ h)).add ((const 2).mul (h.inner ℝ e)))).div
    ((const 4).add ((γ.smul h).inner ℝ (γ.smul h))) nn
  have r := (const 2).mul α
  have P := (r.smul a).add (((k.add (γ.mul α)).smul h).add e)
  have Q := r.smul b
  exact ((t.cos.smul P).sub (t.sin.smul Q)).prodMk ((t.sin.smul P).add (t.cos.smul Q))

set_option maxHeartbeats 6500000 in
/-- The fee depends only on dimension, order and an upper bound on the input
jets. In particular, it does not depend on a lower bound on the mask. -/
theorem registered_roll_change_cap (N : ℕ) (L₁ : ℝ) (one : 1 ≤ L₁) :
    ∃ K : ℝ, L₁ ≤ K ∧ ∀ (Z : Set X) (f : X → RegisteredRollInput n),
      ForcingJet N ⟨1,one_pos⟩ univ Z f L₁ →
      ForcingJet N ⟨1,one_pos⟩ univ Z (registeredRollChange ∘ f) K := by
  let g := registeredRollChange (n:=n)
  have sg : ContDiff ℝ ∞ g := registered_roll_change_smooth
  let B := Metric.closedBall (0 : RegisteredRollInput n) L₁
  obtain ⟨A,na,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => B)
    (fun _ => isCompact_closedBall _ _) (fun _ => g) (fun _ _ _ => sg.contDiffAt) 0 N
  let fee := ∑ i ∈ Finset.range (N+1), (i.factorial:ℝ)*A*L₁^i
  have nl : 0 ≤ L₁ := zero_le_one.trans one
  refine ⟨max L₁ fee,le_max_left _ _,?_⟩
  intro Z f hf
  have sf := contDiffOn_univ.mp hf.smooth
  have smooth : ContDiffOn ℝ ∞ (g ∘ f) univ := (sg.comp sf).contDiffOn
  have outer : ContDiffOn ℝ ∞ g univ := sg.contDiffOn
  refine ⟨smooth,smooth.of_le (by simp),nl.trans (le_max_left _ _),?_⟩
  intro k hk z hz
  have atZ (i : ℕ) (hi : i ≤ N) : ‖iteratedFDeriv ℝ i f z‖ ≤ L₁ := by
    simpa only [one_pow,one_mul] using hf.budget.2.2 i hi z hz
  have mem : f z ∈ B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa only [norm_iteratedFDeriv_zero] using atZ 0 (Nat.zero_le _)
  have chain := norm_iteratedFDerivWithin_comp_le
    (outer.of_le (by simp : (k:ℕ∞ω) ≤ ∞))
    (hf.smooth.of_le (by simp : (k:ℕ∞ω) ≤ ∞)) (n:=k) le_rfl
    isOpen_univ.uniqueDiffOn isOpen_univ.uniqueDiffOn (fun _ _ => mem_univ _) (mem_univ z)
    (C:=A) («D»:=L₁)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_univ (mem_univ (f z))]
      exact cap () i (hi.trans hk) _ mem)
    (fun i hi hik => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_univ (mem_univ z)]
      exact (atZ i (hik.trans hk)).trans (le_self_pow₀ one (by omega)))
  rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)] at chain
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (g ∘ f) z‖ ≤ _
  rw [one_pow,one_mul]
  exact chain.trans ((Finset.single_le_sum
    (f:=fun i : ℕ => (i.factorial:ℝ)*A*L₁^i)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : k < N+1))).trans
      (le_max_right _ _))

set_option maxHeartbeats 6500000 in
private theorem registered_roll_change_scale (a b h e X₁ X₂ p q : Y)
    (r k d γ S t : ℝ) (pr : 0 < r)
    (sq : inner ℝ a a + inner ℝ b b = r^2)
    (ha : r⁻¹ • h = γ • X₁) (he : d • e = (γ*S) • X₂)
    (oldR : S • p = Real.cos t • (k • a) - Real.sin t • (k • b))
    (oldI : S • q = Real.sin t • (k • a) + Real.cos t • (k • b)) :
    let A := r⁻¹ • a
    let B := r⁻¹ • b
    let κ := inner ℝ A (Real.cos t • p + Real.sin t • q) +
      inner ℝ B (Real.cos t • q - Real.sin t • p)
    let α := (-γ)*(κ*inner ℝ X₁ X₁+2*inner ℝ X₁ X₂)/(4+inner ℝ (γ • X₁) (γ • X₁))
    let c := registeredRollMix a b h e k d
    r*k = S*κ ∧ r*c = S*(κ+γ*α) := by
  intro A B κ α c
  obtain ⟨ka,ca⟩ := registered_roll_normal_coefficient (n:=n) a b h e r k d pr sq
  have undo (v : Y) : (Real.cos t ^ 2 + Real.sin t ^ 2) • v = v := by
    rw [Real.cos_sq_add_sin_sq,one_smul]
  have first : S • (Real.cos t • p + Real.sin t • q) = k • a := by
    rw [smul_add,smul_comm S (Real.cos t),smul_comm S (Real.sin t),oldR,oldI]
    calc
      _ = (Real.cos t ^ 2 + Real.sin t ^ 2) • (k • a) := by module
      _ = _ := undo _
  have second : S • (Real.cos t • q - Real.sin t • p) = k • b := by
    rw [smul_sub,smul_comm S (Real.cos t),smul_comm S (Real.sin t),oldR,oldI]
    calc
      _ = (Real.cos t ^ 2 + Real.sin t ^ 2) • (k • b) := by module
      _ = _ := undo _
  have exactK : r*k = S*κ := by
    dsimp only [κ]
    rw [mul_add,← real_inner_smul_right,← real_inner_smul_right,first,second]
    exact ka.symm
  refine ⟨exactK,?_⟩
  have den : 4+inner ℝ (γ • X₁) (γ • X₁) ≠ 0 := by rw [real_inner_self_eq_norm_sq]; positivity
  have align : 2*d*inner ℝ (γ • X₁) e = 2*inner ℝ (γ • X₁) (d • e) := by
    rw [real_inner_smul_right]; ring
  change (4*(r*k)-2*d*inner ℝ (r⁻¹ • h) e)/(4+inner ℝ (r⁻¹ • h) (r⁻¹ • h)) = r*c at ca
  rw [← ca,exactK,ha,align,he]
  dsimp only [α]
  field_simp [den]
  simp only [real_inner_smul_left,real_inner_smul_right]
  ring

set_option maxHeartbeats 8000000 in
theorem registered_roll_change_exact (a b h e X₁ X₂ p q : Y)
    (r k d γ S : ℝ) (chirp : X →L[ℝ] X →L[ℝ] ℝ) (y : X)
    (pr : 0 < r) (sq : inner ℝ a a + inner ℝ b b = r^2)
    (ha : r⁻¹ • h = γ • X₁) (he : d • e = (γ*S) • X₂) :
    let t := chirp y y / 2
    let c := registeredRollMix a b h e k d
    let P := (2*c-k) • a + (c • h + d • e)
    let Q := (2*c-k) • b
    let diff := registeredRollChange (n:=n) (((r⁻¹ • a,r⁻¹ • b),(X₁,X₂)),((p,q),(γ,chirp,y)))
    S • p = Real.cos t • (k • a) - Real.sin t • (k • b) →
    S • q = Real.sin t • (k • a) + Real.cos t • (k • b) →
    Real.cos t • P - Real.sin t • Q = S • p + (γ*S) • diff.1 ∧
    Real.sin t • P + Real.cos t • Q = S • q + (γ*S) • diff.2 := by
  intro t c P Q diff oldR oldI
  let A := r⁻¹ • a
  let B := r⁻¹ • b
  let κ := inner ℝ A (Real.cos t • p + Real.sin t • q) +
    inner ℝ B (Real.cos t • q - Real.sin t • p)
  let α := (-γ)*(κ*inner ℝ X₁ X₁+2*inner ℝ X₁ X₂)/(4+inner ℝ (γ • X₁) (γ • X₁))
  let P' := (2*α) • A + ((κ+γ*α) • X₁ + X₂)
  let Q' := (2*α) • B
  have bound : r*k = S*κ ∧ r*c = S*(κ+γ*α) :=
    registered_roll_change_scale (n:=n) a b h e X₁ X₂ p q r k d γ S t pr sq ha he oldR oldI
  have move (v : Y) (s : ℝ) : (r*s) • (r⁻¹ • v) = s • v := by
    rw [mul_comm r s,mul_smul,smul_inv_smul₀ pr.ne']
  have pivot (v : Y) : (2*c-k) • v = k • v + (γ*S) • ((2*α) • (r⁻¹ • v)) := by
    rw [← move v (2*c-k),← move v k,show r*(2*c-k) = 2*(r*c)-r*k by ring,bound.1,bound.2]
    module
  have pp : P = k • a + (γ*S) • P' := by
    dsimp only [P,P',A]
    rw [pivot,← move h c,bound.2,ha,he]
    module
  have qq : Q = k • b + (γ*S) • Q' := pivot b
  change Real.cos t • P - Real.sin t • Q =
      S • p + (γ*S) • (Real.cos t • P' - Real.sin t • Q') ∧
    Real.sin t • P + Real.cos t • Q =
      S • q + (γ*S) • (Real.sin t • P' + Real.cos t • Q')
  rw [pp,qq,oldR,oldI]
  constructor <;> module

#print axioms registered_roll_change_exact

end RollChange

section RollReceipt

private theorem registered_roll_factor {N : ℕ} {f : X → Y} {t A : ℝ}
    (nt : 0 ≤ t) (na : 0 ≤ A)
    (jet : ForcingJet N ⟨1,one_pos⟩ univ univ f (t*A)) :
    ∃ g : X → Y, (∀ x, t • g x = f x) ∧ ForcingJet N ⟨1,one_pos⟩ univ univ g A := by
  rcases nt.eq_or_lt with h | h
  · subst t
    refine ⟨0,?_,ForcingJet.zero.increase na⟩
    intro x
    have cap : ‖f x‖ ≤ 0 := by
      simpa using jet.budget.2.2 0 (Nat.zero_le _) x (mem_univ _)
    rw [zero_smul]
    exact (norm_eq_zero.mp (le_antisymm cap (norm_nonneg _))).symm
  refine ⟨fun x => t⁻¹ • f x,fun x => smul_inv_smul₀ h.ne' _,?_⟩
  apply (ForcingJet.scale isOpen_univ Subset.rfl t⁻¹ jet).increase
  rw [abs_of_pos (inv_pos.mpr h),← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]

def registeredRollChangeInputPrice (n N : ℕ) (V : ℝ) : ℝ :=
  let I := registeredWindowCost (N+1) ⟨1,one_pos⟩ (Metric.closedBall (0 : CriticalEmbedding.E n) 4) id
  let K := (registered_local_quadratic_fee (n:=n) (N+1)).choose
  max 1 (max I (max V (max (V*(V+V)) (max K (K*8^(N+1))))))

theorem registered_roll_change_one (n N : ℕ) (V : ℝ) : 1 ≤ registeredRollChangeInputPrice n N V :=
  le_max_left _ _

def registeredRollReceiptPrice (n N : ℕ) (V : ℝ) : ℝ :=
  (registered_roll_change_cap (n:=n) (N+1) _ (registered_roll_change_one n N V)).choose

theorem registered_roll_receipt_nonneg (n N : ℕ) (V : ℝ) :
    0 ≤ registeredRollReceiptPrice n N V :=
  (zero_le_one.trans (registered_roll_change_one n N V)).trans
    (registered_roll_change_cap (n:=n) (N+1) _ (registered_roll_change_one n N V)).choose_spec.1

set_option maxHeartbeats 9250000 in
private theorem registered_roll_change_input {site : Site} (T : FixedGaussianMaterial site)
    (N : ℕ) (V : ℝ) (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (a b : Y) (h e : X → Y) (chirp : X →L[ℝ] X →L[ℝ] ℝ)
    (r : ℝ) (pr : 0 < r) (sq : inner ℝ a a + inner ℝ b b = r^2)
    (jhv : ‖freeGramRightInverse J‖*‖H‖ ≤ V)
    (fv : ‖T.frequency‖ ≤ V) (cv : ‖chirp‖ ≤ V) (dv : (T.width:ℝ) ≤ V) :
    let fee := fun A => (registered_local_quadratic_fee (n:=n) (N+1)).choose *
      (‖freeGramRightInverse J‖ * A * ‖H‖)
    let Z := Metric.closedBall (0:X) 4
    let γ := ‖freeGramRightInverse J‖*((T.width:ℝ)+‖T.frequency‖)*‖H‖
    let S := registeredTransitionShape T (N+1)
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ h (fee (‖T.frequency‖*‖b‖)) →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ e (fee (8^(N+1) * S)) →
    ∃ X₁ X₂ p q : X → Y, (∀ y, γ • X₁ y = r⁻¹ • h y) ∧
      (∀ y, (γ*S) • X₂ y = (T.width:ℝ) • e y) ∧
      (∀ y, S • p y = registeredCoreProfile T false y) ∧
      (∀ y, S • q y = registeredCoreProfile T true y) ∧
      ForcingJet (N+1) ⟨1,one_pos⟩ univ Z (fun y =>
        (((r⁻¹ • a,r⁻¹ • b),(X₁ y,X₂ y)),((p y,q y),(γ,chirp,y))))
        (registeredRollChangeInputPrice n N V) := by
  intro fee Z γ S hp ep
  let L₁ := registeredRollChangeInputPrice n N V
  let I := registeredWindowCost (N+1) ⟨1,one_pos⟩ Z id
  let K := (registered_local_quadratic_fee (n:=n) (N+1)).choose
  have nk : 0 ≤ K := (registered_local_quadratic_fee (n:=n) (N+1)).choose_spec.1
  have nv := (norm_nonneg _).trans fv
  have every : max 1 (max I (max V (max (V*(V+V)) (max K (K*8^(N+1)))))) ≤ L₁ := le_rfl
  simp only [max_le_iff] at every
  obtain ⟨one,ii,vl,gl,hl,el⟩ := every
  have norms : ‖a‖^2 + ‖b‖^2 = r^2 := by simpa only [real_inner_self_eq_norm_sq] using sq
  have ra : ‖a‖ ≤ r := by nlinarith [sq_nonneg ‖b‖]
  have rb : ‖b‖ ≤ r := by nlinarith [sq_nonneg ‖a‖]
  have norm (v : Y) (small : ‖v‖ ≤ r) : ‖r⁻¹ • v‖ ≤ L₁ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr)]
    exact (mul_le_mul_of_nonneg_left small (inv_pos.mpr pr).le).trans
      ((inv_mul_cancel₀ pr.ne').le.trans one)
  have dp := T.width.property
  have ng : 0 ≤ γ := by unfold γ; positivity
  have ns : 0 ≤ S := (registered_profile_global T (N+1) false).2.budget.2.1
  have gg : ‖γ‖ ≤ L₁ := by
    rw [Real.norm_eq_abs,abs_of_nonneg ng]
    unfold γ
    rw [mul_right_comm ‖freeGramRightInverse J‖]
    exact (mul_le_mul jhv (add_le_add dv fv) (by positivity) nv).trans gl
  have hd : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (fun y => r⁻¹ • h y) (γ*K) := by
    apply (ForcingJet.scale isOpen_univ Subset.rfl r⁻¹ hp).increase
    rw [abs_of_pos (inv_pos.mpr pr)]
    have bound : fee (‖T.frequency‖*‖b‖) ≤
        fee (((T.width:ℝ)+‖T.frequency‖)*r) := by
      unfold fee
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul (le_add_of_nonneg_left dp.le) rb (norm_nonneg _) (by positivity))
        (norm_nonneg _)) (norm_nonneg _)) nk
    exact (mul_le_mul_of_nonneg_left bound (inv_pos.mpr pr).le).trans_eq
      (by dsimp only [γ,fee,K]; field_simp [pr.ne'] <;> ring)
  have ed : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (fun y => (T.width:ℝ) • e y)
      ((γ*S)*(K*8^(N+1))) := by
    apply (ForcingJet.scale isOpen_univ Subset.rfl (T.width:ℝ) ep).increase
    rw [abs_of_pos dp]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg T.frequency) :
      (T.width:ℝ) ≤ (T.width:ℝ)+‖T.frequency‖)
      ep.budget.2.1).trans_eq (by dsimp only [γ,fee,K]; ring)
  have old (im : Bool) :
      ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (registeredCoreProfile T im) (S*1) := by
    rw [mul_one]
    have t := (registered_profile_global T (N+1) im).2
    exact ⟨t.smooth,t.smooth.of_le (by simp),ns,
      fun k hk => t.budget.2.2 k (hk.trans (Nat.le_succ _))⟩
  obtain ⟨X₁,h₁,j₁⟩ := registered_roll_factor ng nk hd
  obtain ⟨X₂,h₂,j₂⟩ := registered_roll_factor (mul_nonneg ng ns) (by positivity) ed
  obtain ⟨p,pr₀,pj⟩ := registered_roll_factor ns zero_le_one (old false)
  obtain ⟨q,qr₀,qj⟩ := registered_roll_factor ns zero_le_one (old true)
  have coord := (registered_window_jet (N+1) ⟨1,one_pos⟩ Z univ id (isCompact_closedBall _ _)
    isOpen_univ (subset_univ _) contDiff_id.contDiffOn).1.increase ii
  refine ⟨X₁,X₂,p,q,h₁,h₂,pr₀,qr₀,?_⟩
  exact registered_roll_pack (registered_roll_pack
      (registered_roll_pack ((ForcingJet.const (r⁻¹ • a)).increase (norm a ra))
        ((ForcingJet.const (r⁻¹ • b)).increase (norm b rb)))
      (registered_roll_pack (registered_roll_local j₁ hl) (registered_roll_local j₂ el)))
    (registered_roll_pack
      (registered_roll_pack (registered_roll_local pj one) (registered_roll_local qj one))
      (registered_roll_pack ((ForcingJet.const γ).increase gg)
        (registered_roll_pack ((ForcingJet.const chirp).increase (cv.trans vl)) coord)))


set_option maxHeartbeats 16000000 in
/-- The additive price uses exactly the measured scale of the existing
receipt. The constant is uniform under upper bounds on geometry and on
the frequency and chirp. No lower bound on either bend scale is used. -/
theorem registered_roll_receipt_shape {site : Site} (T U : FixedGaussianMaterial site)
    (N : ℕ) (V : ℝ) (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (a b : Y) (h e : X → Y) (chirp : X →L[ℝ] X →L[ℝ] ℝ) (k : X → ℝ)
    (pos : 0 < inner ℝ a a + inner ℝ b b)
    (jhv : ‖freeGramRightInverse J‖*‖H‖ ≤ V)
    (fv : ‖T.frequency‖ ≤ V) (cv : ‖chirp‖ ≤ V) (dv : (T.width:ℝ) ≤ V)
    (center : U.center = T.center) (width : U.width = T.width)
    (same : U.frequency = T.frequency) :
    let z := T.center
    let d := T.width
    let φ := fun y => chirp y y / 2
    let t := fun x => T.frequency (x-z)/(d:ℝ)^2 + φ (GaussianPrimary.offset z d x)
    let A := fun y => k y • a
    let B := fun y => k y • b
    let c := fun y => registeredRollMix a b (h y) (e y) (k y) d
    let μ := fun y => 2*c y-k y
    let P := fun y => μ y • a + (c y • h y + (d:ℝ) • e y)
    let Q := fun y => μ y • b
    let Z := Metric.closedBall (0:X) 4
    let fee := fun C => (registered_local_quadratic_fee (n:=n) (N+1)).choose *
      (‖freeGramRightInverse J‖ * C * ‖H‖)
    T.nativeReal = registeredRollWave A B t z d →
    T.nativeImag = registeredRollWave B (-A) t z d →
    U.nativeReal = registeredRollWave P Q t z d →
    U.nativeImag = registeredRollWave Q (-P) t z d →
    (∀ x ∉ Z, P =ᶠ[𝓝 x] A ∧ Q =ᶠ[𝓝 x] B) →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ h (fee (‖T.frequency‖*‖b‖)) →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ e (fee (8^(N+1) * registeredTransitionShape T (N+1))) →
    registeredTransitionShape U N ≤ registeredTransitionShape T N +
      registeredRollReceiptPrice n N V * (‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
        registeredTransitionShape T (N+1) * ‖H‖) := by
  intro z d φ t A B c μ P Q Z fee priorR priorI re im far hp ep
  let γ := ‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) * ‖H‖
  let S := registeredTransitionShape T (N+1)
  let K := registeredRollReceiptPrice n N V
  let r := Real.sqrt (inner ℝ a a + inner ℝ b b)
  have pr : 0 < r := Real.sqrt_pos.mpr pos
  have sq : inner ℝ a a + inner ℝ b b = r^2 := (Real.sq_sqrt pos.le).symm
  obtain ⟨X₁,X₂,p,q,h₁,h₂,pr₀,qr₀,data⟩ :=
    registered_roll_change_input T N V J H a b h e chirp r pr sq jhv fv cv dv hp ep
  let input : X → RegisteredRollInput n := fun y =>
    (((r⁻¹ • a,r⁻¹ • b),(X₁ y,X₂ y)),((p y,q y),(γ,chirp,y)))
  let diff := registeredRollChange ∘ input
  have both : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z diff K :=
    (registered_roll_change_cap (n:=n) (N+1) _ (registered_roll_change_one n N V)).choose_spec.2 Z input data
  have old := registered_roll_read T A B φ priorR priorI
  have fresh := registered_roll_read U P Q φ
  dsimp only at fresh
  rw [center,width,same] at fresh
  have actual := fresh re im
  have change (y : X) :
      registeredCoreProfile U false y = registeredCoreProfile T false y + (γ*S) • (diff y).1 ∧
      registeredCoreProfile U true y = registeredCoreProfile T true y + (γ*S) • (diff y).2 := by
    rw [(actual y).1,(actual y).2,← pr₀ y,← qr₀ y]
    exact registered_roll_change_exact a b (h y) (e y) (X₁ y) (X₂ y) (p y) (q y) r (k y)
      d γ S chirp y pr sq (h₁ y).symm (h₂ y).symm
      ((pr₀ y).trans (old y).1) ((qr₀ y).trans (old y).2)
  have dp := d.property
  have ng : 0 ≤ γ := by unfold γ; positivity
  have ns : 0 ≤ S := (registered_profile_global T (N+1) false).2.budget.2.1
  have nk : 0 ≤ K := registered_roll_receipt_nonneg n N V
  let total := registeredTransitionShape T N + |γ*S|*K
  have id₀ : registeredTransitionShape T N +
      registeredRollReceiptPrice n N V * (‖freeGramRightInverse J‖ * ((d:ℝ)+‖T.frequency‖) *
        registeredTransitionShape T (N+1) * ‖H‖) = total := by
    dsimp only [total]
    rw [abs_of_nonneg (mul_nonneg ng ns)]
    dsimp only [K,γ,S]
    ring
  rw [id₀]
  have early (i : Bool) : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (registeredCoreProfile T i) total :=
    (registered_profile_global T N i).2.increase
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) nk))
  have add (i : Bool) (f : X → Y)
      (fj : ForcingJet (N+1) ⟨1,one_pos⟩ univ Z f K)
      (law : ∀ y, registeredCoreProfile U i y = registeredCoreProfile T i y + (γ*S) • f y) :
      ForcingJet (N+1) ⟨1,one_pos⟩ univ Z (registeredCoreProfile U i) total := by
    have base := registered_roll_local (Z:=Z) (registered_profile_global T N i).2 le_rfl
    have cap := ForcingJet.add isOpen_univ (subset_univ Z) base
      (ForcingJet.scale isOpen_univ (subset_univ Z) (γ*S) fj)
    rw [show registeredCoreProfile U i = (fun y => registeredCoreProfile T i y + (γ*S) • f y)
      from funext law]
    exact cap
  obtain ⟨lj,rj⟩ := registered_roll_unpack both
  apply registered_roll_shape U N total
  · apply registered_roll_extend (add false _ lj (fun y => (change y).1)) (early false)
    intro x hx
    filter_upwards [(far x hx).1,(far x hx).2] with y hy ey
    rw [(actual y).1,(old y).1,hy,ey]
  apply registered_roll_extend (add true _ rj (fun y => (change y).2)) (early true)
  intro x hx
  filter_upwards [(far x hx).1,(far x hx).2] with y hy ey
  rw [(actual y).2,(old y).2,hy,ey]

#print axioms registered_roll_receipt_shape

end RollReceipt

set_option maxHeartbeats 20000000 in
/-- One installation before the order or upper envelope is chosen.
The global receipt and the support-local Gram estimate refer to the same
center, width, mask and fields. -/
theorem registered_roll_install {site : Site} (B : FixedGaussianMaterial site)
    (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) :
    let T := B.masked mask sm
    let z := B.center
    let d := B.width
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
    let Z := Metric.closedBall (0:X) 4
    T.frequency = m.frequency → T.cutoff 0 ≠ 0 →
    (interior (tsupport T.cutoff) ∩ Metric.ball 0 1 ⊆ Function.support T.cutoff) →
    0 < inner ℝ a a + inner ℝ b b → Function.Injective J →
    (∀ x, inner ℝ (J x) a = 0) → (∀ x, inner ℝ (J x) b = 0) →
    T.nativeReal = registeredRollWave P₀ Q₀ t z d →
    T.nativeImag = registeredRollWave Q₀ (-P₀) t z d →
    ∃ (U : FixedGaussianMaterial site) (P Q E : X → Y),
      tsupport E ⊆ Z ∧ (∀ x ∉ Z, P =ᶠ[𝓝 x] P₀ ∧ Q =ᶠ[𝓝 x] Q₀) ∧
      (∀ x u v,
        let ξ := fun j => m.frequency j + (d:ℝ)*fderiv ℝ φ (w x) j
        let energy := fun A : X → Y => inner ℝ (fderiv ℝ A (w x) u) (fderiv ℝ A (w x) v)
        registeredJointPairGram U.nativeReal U.nativeImag x u v -
          registeredJointPairGram T.nativeReal T.nativeImag x u v =
        (d:ℝ)^2 * (energy P + energy Q - (energy P₀ + energy Q₀) +
          ξ u*ξ v*inner ℝ (E (w x)) (E (w x))) / 2) ∧
      ∀ (N : ℕ) (V : ℝ), ‖freeGramRightInverse J‖*‖H‖ ≤ V →
        ‖T.frequency‖ ≤ V → ‖m.chirp‖ ≤ V → (d:ℝ) ≤ V →
        RegisteredJointReceipt B mask sm N (registeredRollReceiptPrice n N V) U ∧
        (registeredTransitionShape T N ≤ V → registeredTransitionShape T (N+1) ≤ V →
          let K := registeredRollProfilePrice n N V
          let jet := fun f : X → Y => ForcingJet (N+1) ⟨1,one_pos⟩ univ Z f K
          registeredTransitionShape U N ≤ K ∧ jet P₀ ∧ jet Q₀ ∧ jet P ∧ jet Q ∧ jet E ∧
            ForcingJet (N+1) ⟨1,one_pos⟩ univ Z φ K) := by
  intro T z d a b G J H k w φ t P₀ Q₀ Z freq live regular pos inj na nb priorR priorI
  obtain ⟨U,h,E,home,center,width,same,cut,body,vr,vi,dr,di,proj,hs,es,paid,real,imag,gram⟩ :=
    registered_roll_actual T m freq live regular pos inj na nb priorR priorI
  let c := fun y => registeredRollMix a b (h y) (E y) (k y) d
  let μ := fun y => 2*c y-k y
  let P := fun y => μ y • a + (c y • h y + (d:ℝ) • E y)
  let Q := fun y => μ y • b
  have nonzero : mask z ≠ 0 := by
    intro zero
    apply live
    change mask (z + (d:ℝ) • (0:X)) * B.cutoff 0 = 0
    rw [smul_zero,add_zero,zero,zero_mul]
  let t' := fun x => T.frequency (x-z)/(d:ℝ)^2 + φ (w x)
  have phase : t' = t := by dsimp only [t',t]; rw [freq]
  have pr : T.nativeReal = registeredRollWave P₀ Q₀ t' z d := by rw [phase]; exact priorR
  have pi₀ : T.nativeImag = registeredRollWave Q₀ (-P₀) t' z d := by rw [phase]; exact priorI
  have nr : U.nativeReal = registeredRollWave P Q t' z d := by rw [phase]; exact real
  have ni : U.nativeImag = registeredRollWave Q (-P) t' z d := by rw [phase]; exact imag
  have far (x : X) (hx : x ∉ Z) : P =ᶠ[𝓝 x] P₀ ∧ Q =ᶠ[𝓝 x] Q₀ := by
    have absent : ∀ᶠ y in 𝓝 x, P y = P₀ y ∧ Q y = Q₀ y := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun m => hx (hs m)),
        notMem_tsupport_iff_eventuallyEq.mp (fun m => hx (es m))] with y hy ey
      change h y = 0 at hy
      change E y = 0 at ey
      have eq : c y = k y := by
        have den : 4*(inner ℝ a a + inner ℝ b b) ≠ 0 := (mul_pos (by norm_num) pos).ne'
        simp only [c,registeredRollMix,hy,inner_zero_left,mul_zero,sub_zero,add_zero]
        field_simp [den]
      simp [P,Q,P₀,Q₀,μ,eq,hy,ey,show 2*k y-k y = k y by ring]
    exact ⟨absent.mono fun _ h' => h'.1,absent.mono fun _ h' => h'.2⟩
  refine ⟨U,P,Q,E,es,far,gram,?_⟩
  intro N V jhv fv cv dv
  have shape := registered_roll_receipt_shape T U N V J H a b h E m.chirp k pos jhv fv cv dv
    center width same pr pi₀ nr ni far (paid (N+1)).1 (paid (N+1)).2
  refine ⟨⟨fun dead => (nonzero dead).elim,home,center,width,same,cut,body,vr,vi,dr,di,
    shape,proj⟩,?_⟩
  intro tv sv K jet
  obtain ⟨price,left,right,newL,newR,small,phaseJet,_⟩ :=
    registered_roll_profile_price T U N V J H a b h E m.chirp k pos jhv fv cv dv tv sv
      center width same pr pi₀ nr ni hs es (paid (N+1)).1 (paid (N+1)).2
  exact ⟨price,left,right,newL,newR,small,phaseJet⟩

#print axioms registered_roll_install

end SupportPrice
end QuarterGauge
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
