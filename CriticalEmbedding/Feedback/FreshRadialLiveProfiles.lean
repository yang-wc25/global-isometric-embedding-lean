import CriticalEmbedding.Feedback.FreshRadialLiveReader

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4750000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "M₀" => CriticalEmbedding.E k
local notation "ColX" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

open scoped MatrixOrder Matrix.Norms.Elementwise ComplexConjugate NNReal
open PhysicalSiteSampling OrdinaryRecursionMaterial
namespace FreshRadialWindow
local notation "unitJet" => (⟨1,one_pos⟩ : Pos)

local notation "SX" => (X →L[ℝ] X)
local notation "JX" => (X × SX)
local notation "JY" => (JX →L[ℝ] Y)

private theorem promote {J : ℕ} {O : Set X} {C : ℝ} {f : X → Y} {y : X}
    (sf : ContDiff ℝ ∞ f) (fee : ForcingJet J unitJet O {y} f C) :
    ForcingJet J unitJet univ {y} f C :=
  ⟨sf.contDiffOn,sf.contDiffOn.of_le (by simp),fee.budget.2⟩

private theorem exterior {J : ℕ} {C : ℝ} {χ : X → ℝ} {y : X}
    (hc : 0 ≤ C) (out : y ∉ tsupport χ)
    (g : X → Y) (sg : ContDiff ℝ ∞ (χ • g)) :
    ForcingJet J unitJet univ {y} (fun u => GaussianPrimary.envelope u • (χ • g) u) C := by
  let a := fun u => GaussianPrimary.envelope u • (χ • g) u
  have smooth : ContDiff ℝ ∞ a := GaussianPrimary.envelope_smooth.smul sg
  have zero : a =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds out] with u hu
    change GaussianPrimary.envelope u • (χ u • g u) = 0
    rw [image_eq_zero_of_notMem_tsupport (show u ∉ tsupport χ from hu),zero_smul,smul_zero]
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),hc,?_⟩
  intro k _ u hu
  have e : u=y := mem_singleton_iff.mp hu
  subst u
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k a y‖ ≤ C
  rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact hc


/-- Uniqueness of both normalized amplitudes from their two physical fields.
In particular the bound is independent of how a finite sampler stored the pair. -/
private theorem profile_injective (ξ : StrongDual ℝ X) (z : X) (d : Pos)
    (A B P Q : X → Y)
    (hr : realPosition ξ A B z d = realPosition ξ P Q z d)
    (hi : imagPosition ξ A B z d = imagPosition ξ P Q z d) :
    A = P ∧ B = Q := by
  have eq (y : X) : A y = P y ∧ B y = Q y := by
    let x := z + (d:ℝ) • y
    let t := GaussianPrimary.phase ξ z x / (d:ℝ)^2
    let U := fun R : X → Y => positionAmplitude R z d x
    have R : Real.cos t • U A - Real.sin t • U B =
        Real.cos t • U P - Real.sin t • U Q :=
      (position_rotation ξ A B z d x).1.symm.trans ((congrFun hr x).trans
        (position_rotation ξ P Q z d x).1)
    have I : Real.sin t • U A + Real.cos t • U B =
        Real.sin t • U P + Real.cos t • U Q :=
      (position_rotation ξ A B z d x).2.symm.trans ((congrFun hi x).trans
        (position_rotation ξ P Q z d x).2)
    have back (V : X → Y) :
        U V = (d:ℝ)^2 • (GaussianPrimary.envelope y • V y) := by
      let r := GaussianPrimary.offset z d x
      change (d:ℝ)^2 • (GaussianPrimary.envelope r • V r) = _
      rw [show r = y from GaussianPrimary.offset_centered d.property.ne' z y]
    have unique (V W : X → Y) (h : U V = U W) : V y = W y := by
      rw [back,back] at h
      have a := congrArg (fun v : Y => ((d:ℝ)^2)⁻¹ • v) h
      simp only [inv_smul_smul₀ (pow_ne_zero 2 d.property.ne')] at a
      have b := congrArg (fun v : Y => (GaussianPrimary.envelope y)⁻¹ • v) a
      simpa only [inv_smul_smul₀ (show GaussianPrimary.envelope y ≠ 0 from
        (Real.exp_pos _).ne')] using b
    constructor
    · apply unique
      calc
        _ = (Real.sin t^2 + Real.cos t^2) • U A := by rw [Real.sin_sq_add_cos_sq,one_smul]
        _ = Real.cos t • (Real.cos t • U A - Real.sin t • U B) +
            Real.sin t • (Real.sin t • U A + Real.cos t • U B) := by module
        _ = (Real.sin t^2 + Real.cos t^2) • U P := by rw [R,I]; module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
    · apply unique
      calc
        _ = (Real.sin t^2 + Real.cos t^2) • U B := by rw [Real.sin_sq_add_cos_sq,one_smul]
        _ = Real.cos t • (Real.sin t • U A + Real.cos t • U B) -
            Real.sin t • (Real.cos t • U A - Real.sin t • U B) := by module
        _ = (Real.sin t^2 + Real.cos t^2) • U Q := by rw [R,I]; module
        _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
  exact ⟨funext fun y => (eq y).1, funext fun y => (eq y).2⟩

variable {F : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S k F chart σ} {o : CriticalEmbedding.E n}
  {c : KernelAtlasChart N.row (N.row o).ker o}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T : OrdinaryRecursionMaterial N c Z}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {basis : Module.Basis κ ℝ (N.row o).ker} {s : ℕ}
  {τ : Type*} [Fintype τ] [DecidableEq τ]
  {probe : Matrix τ κ ℂ} {cols : Matrix (Fin n) τ ℂ}
  (W : T.ImageWindow basis probe cols)

private theorem freshRadial_clm_norm {A V : Type*} [TopologicalSpace A]
    [NormedAddCommGroup V] {K : Set A} (compact : IsCompact K) (f : A → V)
    (cont : ContinuousOn f K) : ∃ C : ℝ, ∀ p ∈ K, ‖f p‖ ≤ C :=
  compact.exists_bound_of_continuousOn cont

private theorem freshRadial_nested_norm {A V : Type*} [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set A} (compact : IsCompact K)
    (f : A → V →L[ℝ] V →L[ℝ] V) (cont : ContinuousOn f K) :
    ∃ C : ℝ, ∀ p ∈ K, ‖f p‖ ≤ C := by
  letI : NormedAddCommGroup (V →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (V →L[ℝ] V) := inferInstance
  let outer : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
  exact @freshRadial_clm_norm A (V →L[ℝ] V →L[ℝ] V) _ outer K compact f cont

/-- Both normalized profiles, before the physical selection weight, of any
source realizing these two cut transports. These hypotheses are direct
equalities of the material returned by freshRadial_native_history. The
constant is common to the entire closed material tube, independent of
the number of sampled angles and of both positive width and aperture. -/
theorem outer_price (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n)
    {α : ℝ} (source : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) N.domain)
    (imm : ∀ y ∈ N.domain,Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) y))
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (avoid : ∀ q ∈ K, T.Divisors basis s q)
    (U : Set X) (cu : IsCompact U) (inside : U ⊆ N.domain) (J : ℕ) :
    let G := F ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ M₀
    ∃ rate > (0:ℝ), ∃ fee : ℝ≥0, ∀ q, ∀ hq : q ∈ K,
      ∀ d : Pos, (d:ℝ) ≤ 1 → ∀ ρ ∈ Icc (0:ℝ) 1,
      let p := T.sample q (W.inside (ki hq))
      let vs := T.history basis probe cols s q (W.inside (ki hq))
      let C := physicalCutChannel χ (T.hessian q) p.2.2.1 p.2.2.2.2.1
        (T.frequency q) (T.center q) d ρ vs
      let field := fun im => reconstructedPosition N.stress σ G (C im) N.frame str
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (B : FixedGaussianMaterial site),
      B.center = T.center q → B.width = d → B.frequency = T.frequency q →
      B.nativeReal = field false → B.nativeImag = field true → B.body ⊆ U →
      ∀ y : X,
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • B.realShape x)
        ((fee:ℝ)*Real.exp (-rate*‖y‖^2)) ∧
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • B.imagShape x)
        ((fee:ℝ)*Real.exp (-rate*‖y‖^2)) := by
  intro G str
  let R := affine_read N.stress σ G N.frame str
  have normal (x : X) (hx : x ∈ N.domain) (v : M₀) :
      N.frame x (str x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ := N.normal x hx v
  have sr : ContDiffOn ℝ ∞ R N.domain :=
    affine_read_smooth N.stress σ G N.frame str N.openDomain source imm N.frameSmooth
      contDiffOn_const normal
  obtain ⟨P,hP,cap⟩ := exists_compact_coefficient_jet_price (fun _ : Unit => U)
    (fun _ => cu) (fun _ => R) (fun _ y hy => sr.contDiffAt (N.openDomain.mem_nhds (inside hy))) 0 J
  have read : ForcingJet J unitJet N.domain U R P := by
    refine ⟨sr,sr.of_le (by simp),by positivity,?_⟩
    intro j hj x hx
    change (1:ℝ)^j * ‖iteratedFDeriv ℝ j R x‖ ≤ P
    rw [one_pow,one_mul]
    exact cap () j hj x hx
  have smooth : ContDiffOn ℝ ∞ G N.domain := fun y hy => (source.regular y hy).contDiffWithinAt
  obtain ⟨rate,hr,C₀,hC,raw⟩ := input_price W sub balance smooth imm χ supp reg K ck ki avoid (J+1)
  let Xr := ContinuousLinearMap.smulRightL ℝ X X
  have freq : ContinuousOn (fun q => Xr (T.frequency q)) K :=
    Xr.continuous.comp_continuousOn (T.frequency_smooth.continuousOn.mono (ki.trans W.inside))
  obtain ⟨price,reserve⟩ := freshRadial_nested_norm (V:=X) ck (fun q => Xr (T.frequency q)) freq
  let fee := (2:ℝ)^J * P * ((2+|price|)*C₀)
  have hfee : 0 ≤ fee := by dsimp [fee]; positivity
  refine ⟨rate,hr,⟨fee,hfee⟩,?_⟩
  intro q hq d d1 ρ hrho p vs C field site B center width frequency realPart imagPart body y
  let term := fee * Real.exp (-rate*‖y‖^2)
  have ht : 0 ≤ term := mul_nonneg hfee (Real.exp_pos _).le
  by_cases live : y ∈ tsupport B.cutoff
  · have atx : T.center q + (d:ℝ) • y ∈ U := by
      rw [← center,← width]
      exact body ⟨y,live,rfl⟩
    let H := T.hessian q
    let A := finitePrimaryCovectorAmplitudes H p.2.2.1 p.2.2.2.2.1 χ ρ d vs
    let V := primaryReconstructedAmplitudes N.stress σ G N.frame str (T.frequency q)
      A.1 A.2 (T.center q) d
    have ab := finitePrimaryCovectorAmplitudes_contDiff H p.2.2.1 p.2.2.2.2.1 χ reg ρ d vs
    have fields := finitePrimaryCovectorAmplitudes_positions H p.2.2.1 p.2.2.2.2.1
      (T.frequency q) χ (T.center q) ρ d vs
    have realField : C false = (fun x => (d:ℝ)^2 • realPosition (T.frequency q)
        A.1 A.2 (T.center q) d x) := fields.1
    have imagField : C true = (fun x => (d:ℝ)^2 • imagPosition (T.frequency q)
        A.1 A.2 (T.center q) d x) := fields.2
    have recov := primaryReconstructedAmplitudes_positions N.stress σ G N.frame str
      (T.frequency q) A.1 A.2 (T.center q) d.property.ne' ab.1 ab.2
    change realPosition B.frequency B.realShape B.imagShape B.center B.width =
      reconstructedPosition N.stress σ G (C false) N.frame str at realPart
    change imagPosition B.frequency B.realShape B.imagShape B.center B.width =
      reconstructedPosition N.stress σ G (C true) N.frame str at imagPart
    rw [frequency,center,width,realField] at realPart
    rw [frequency,center,width,imagField] at imagPart
    have same := profile_injective (T.frequency q) (T.center q) d B.realShape B.imagShape
      (fun u => (V u).1) (fun u => (V u).2) (realPart.trans recov.1.symm) (imagPart.trans recov.2.symm)
    have hd : (d:ℝ) ∈ Icc (0:ℝ) 1 := ⟨d.property.le,d1⟩
    have hz : ‖Xr (T.frequency q)‖ ≤ |price| :=
      (reserve q hq).trans (le_abs_self _)
    have read₀ := signed_read N.stress σ G N.frame str (T.frequency q) (T.center q) d
      A.1 A.2 ab.1 ab.2
    let O := (fun u : X => T.center q + (d:ℝ) • u) ⁻¹' N.domain
    have mapc : Continuous (fun u : X => T.center q + (d:ℝ) • u) := by fun_prop
    have op : IsOpen O := N.openDomain.preimage mapc
    have cover : ({y} : Set X) ⊆ O := singleton_subset_iff.mpr (inside atx)
    let I₀ := C₀ * Real.exp (-rate*‖y‖^2)
    have buy (a b : X → X) (t : ℝ) (ht : |t| ≤ 1)
        (ia : ForcingJet (J+1) unitJet univ {y} (damp a) I₀)
        (ib : ForcingJet (J+1) unitJet univ {y} (damp b) I₀)
        (g : X → Y) (sg : ContDiff ℝ ∞ g)
        (eq : ∀ u, GaussianPrimary.envelope u • g u =
          R (T.center q + (d:ℝ) • u) (signed_jet (T.frequency q) t d (damp a) (damp b) u)) :
        ForcingJet J unitJet univ {y} (fun u => GaussianPrimary.envelope u • g u) term := by
      have paid := signed_profile_price (ξ:=T.frequency q) N.openDomain inside read hd atx hz ia ib ht
      apply promote (O:=O) (GaussianPrimary.envelope_smooth.smul sg)
      refine (ForcingJet.congr op cover paid (fun u _ => eq u)).increase (le_of_eq ?_)
      change 2^J * P * ((2 + |price|) * I₀) = term
      unfold I₀ term fee
      ring
    have both := raw q hq d hd ρ hrho y
    constructor
    · apply buy A.1 A.2 (-1) (by norm_num) both.1 both.2 B.realShape B.smooth_shapes.1
      intro u
      rw [same.1]
      exact (read₀ u).1
    · apply buy A.2 A.1 1 (by norm_num) both.2 both.1 B.imagShape B.smooth_shapes.2
      intro u
      rw [same.2]
      exact (read₀ u).2
  · exact ⟨exterior ht live _ B.smooth_shapes.1,exterior ht live _ B.smooth_shapes.2⟩

private theorem outer_radius {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {r : ℝ} (hr : 0 < r) :
    ∃ threshold > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ 1 → a ≤ threshold →
      let b := blockExponent stage
      let d := Real.sqrt (a^(b + 2*fourthExitSlope stage))
      let ρ := 2 * Real.sqrt (a^par.β)
      a^par.β ≤ 1/36 ∧ d*(2/ρ) < r/4 := by
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos stage
  refine ⟨min ((1/36:ℝ)^(par.β⁻¹)) (((r/8)^2)^(e⁻¹)), by positivity, ?_⟩
  intro a ap small ready b d ρ
  have thin : a^par.β ≤ 1/36 := by
    have buy := Real.rpow_le_rpow ap.le (ready.trans (min_le_left _ _)) par.beta_pos.le
    rwa [Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 1/36) par.beta_pos.ne'] at buy
  refine ⟨thin,?_⟩
  let w := Real.sqrt (a^e)
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have paid : w ≤ r/8 := by
    have buy := Real.rpow_le_rpow ap.le (ready.trans (min_le_right _ _)) ep.le
    rw [Real.rpow_inv_rpow (sq_nonneg (r/8)) ep.ne'] at buy
    exact (Real.sqrt_le_sqrt buy).trans_eq (Real.sqrt_sq (by positivity))
  have ratio : d/w ≤ 1 := by
    apply (div_le_one wp).mpr
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge ap small
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)
  have narrow : (d*(2/ρ)/w)^2 ≤ 1 :=
    (freshRadialCenter_fourth_scale par ap small (thin.trans (by norm_num))).2.2.trans ratio
  have collar : d*(2/ρ) ≤ w := (div_le_one wp).mp (by nlinarith only [narrow])
  linarith only [collar,paid,hr]

end FreshRadialWindow
#print axioms FreshRadialWindow.outer_price
open MeasureTheory CriticalEmbedding.NewBatch01
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {F : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (N : NormalMeanChart S k F chart σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
theorem freshRadial_schwartz_history [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (sub : c.domain ⊆ N.domain) (basis : Module.Basis κ ℝ (N.row o).ker)
    (T : OrdinaryRecursionMaterial N c (X × P))
    {μ : Measure P} [μ.IsAddHaarMeasure] {support : Set P}
    (family : OrdinaryAngularSection T μ support) (ck : IsCompact support)
    (balance : Module.finrank ℝ S = Module.finrank ℝ M₀ + n)
    (α : ℝ) (nz : σ ≠ 0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ M₀) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) x))
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) (supp : tsupport χ ⊆ closedBall (0:X) 2)
    :
    let G := F ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ M₀
    let anchor := (o,family.point o)
    let rank := Module.finrank ℂ (T.symbol basis anchor).mulVecLin.range
    ∃ (probe : Matrix (Fin rank) κ ℂ) (cols : Matrix (Fin n) (Fin rank) ℂ)
      (W : T.ImageWindow basis probe cols), anchor ∈ W.parameters ∧
    ∃ ε > (0:ℝ), ∃ radius > (0:ℝ), ε ≤ radius/2 ∧
      (∀ x ∈ closedBall o ε, NativeFiberSampling μ T.originalRate x (family.point x)
        T.domain support family.scale family.constant family.cutoff) ∧
      let U := ball o radius
      let K₀ := closedBall o (radius/2)
      U ⊆ c.domain ∧ ∀ stage : ℕ,
      let b := blockExponent stage
      let s := nativeGridFeedbackDepth n stage - 520 + 1
      ∃ angle > (0:ℝ), angle ≤ family.scale ∧ ∃ body : Set (X × P), IsCompact body ∧
      ∃ bi : body ⊆ W.parameters,
      ∃ maps : (∀ z ∈ closedBall o ε, ∀ t ∈ Icc (0:ℝ) angle, ∀ θ ∈ support,
        (z,family.point z+t • θ) ∈ body),
      ∃ floor₀ > (0:ℝ),
      (∀ p ∈ body, ∀ i ≤ 3*s+n, ∀ j ≤ 3*s+n,
        floor₀ < |((i:ℝ)+1)*T.branchPlus basis p+((j:ℝ)+1)*T.branchMinus basis p|) ∧
      ∀ (J order profileOrder : ℕ) (par : PhysicalFeedbackParameters n stage),
      ∃ fee ≥ (0:ℝ), T.BufferCoefficientPrice basis probe cols s order body fee ∧
      ∃ threshold > (0:ℝ), ∃ rate > (0:ℝ), ∃ price > (0:ℝ),
      ∃ decay > (0:ℝ), ∃ bound : ℝ≥0,
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (B : FixedGaussianMaterial site),
      let z := B.center
      ∀ hz : z ∈ closedBall o (min ε (radius/4)), ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) angle)
          (θ : P) (hθ : θ ∈ support),
      let p := (z,family.point z+t • θ)
      let hd := W.inside (bi (maps z (closedBall_subset_closedBall (min_le_left _ _) hz) t ht θ hθ))
      let vs := T.history basis probe cols s p hd
      let a := site.amplitude
      let rad := a^par.β
      let ρ := 2*Real.sqrt rad
      let gain := (a^b)^(-3:ℝ) * a^(-(b/32))
      let d := B.width
      B.frequency = T.frequency p → a ≤ threshold →
      B.cutoff = (fun y => χ (rad • y)) → (d:ℝ) = Real.sqrt (a^(b+2*fourthExitSlope stage)) →
      let C := physicalCutChannel χ (T.hessian p) (T.sample p hd).2.2.1
        (T.sample p hd).2.2.2.2.1 (T.frequency p) z d (3*ρ) vs
      let R := fun im => reconstructedPosition N.stress σ G (C im) N.frame str
      ∃ Z : FixedGaussianMaterial site, Z.source = B.source ∧ Z.center = z ∧ Z.width = d ∧
        Z.frequency = T.frequency p ∧ Z.body ⊆ B.body ∧ Z.body ⊆ closedBall z ((d:ℝ)*(2/ρ)) ∧
        Z.nativeReal = R false ∧ Z.nativeImag = R true ∧
        (∀ y : X,
          ForcingJet profileOrder ⟨1,one_pos⟩ univ {y} (fun u => GaussianPrimary.envelope u • Z.realShape u)
            ((bound:ℝ)*Real.exp (-decay*‖y‖^2)) ∧
          ForcingJet profileOrder ⟨1,one_pos⟩ univ {y} (fun u => GaussianPrimary.envelope u • Z.imagShape u)
            ((bound:ℝ)*Real.exp (-decay*‖y‖^2))) ∧
        ∀ x ∈ K₀, ∀ v : Pos, (v:ℝ) ≤ (d:ℝ)^2 →
        ∀ (im : Bool) (u f : X),
          let V := if im then Z.nativeImag else Z.nativeReal
          ForcingJet J v U {x} (gain • primaryMetricVariation G V u f)
            (price * ‖N.stress.symm (symmetricSquareProduct X u f)‖ * (d:ℝ)^3 *
              a^(1/8+1/40:ℝ) * Real.exp (-rate*‖siteOffset d x z‖^2)) := by
  intro G str anchor rank
  obtain ⟨probe,cols,W,hit,ε,ep,r,hr,er,sampling,inside,read⟩ :=
    freshRadial_native_history (L:=L) N c sub basis T family ck balance α nz phys imm χ cχ sχ oneχ supp
  refine ⟨probe,cols,W,hit,ε,ep,r,hr,er,sampling,inside,?_⟩
  intro stage b s
  obtain ⟨angle,positive,small,K,compact,ki,maps,floor₀,hf,margin,nextFee⟩ := read stage
  have avoid : ∀ q ∈ K, T.Divisors basis s q := by
    intro q hq i hi j hj
    exact abs_pos.mp (hf.trans (margin q hq i hi j hj))
  refine ⟨angle,positive,small,K,compact,ki,maps,floor₀,hf,margin,?_⟩
  intro J order profileOrder par
  obtain ⟨fee,hfee,ctrl,threshold,ht₀,rate,hrate,price,hprice,buy⟩ := nextFee J order par
  let disk := closedBall o (r/2)
  have within : disk ⊆ N.domain :=
    (closedBall_subset_ball (half_lt_self hr)).trans (inside.trans sub)
  obtain ⟨decay,hdc,bound,cost⟩ := FreshRadialWindow.outer_price (L:=L) W sub balance
    phys imm χ cχ sχ K compact ki avoid disk (isCompact_closedBall _ _) within profileOrder
  obtain ⟨δ,hδ,budget⟩ := FreshRadialWindow.outer_radius par hr
  refine ⟨fee,hfee,ctrl,min threshold δ,lt_min ht₀ hδ,rate,hrate,price,hprice,decay,hdc,bound,?_⟩
  intro site B z hz t ht θ hθ p hd vs a rad ρ gain d freq ready cut dim C R
  have home : z ∈ closedBall o ε := closedBall_subset_closedBall (min_le_left _ _) hz
  have nearCenter : dist z o ≤ r/4 := mem_closedBall.mp (closedBall_subset_closedBall (min_le_right _ _) hz)
  obtain ⟨thin,fit⟩ := budget a site.positive site.small (ready.trans (min_le_right _ _))
  have widthGuard : (d:ℝ)*(2/ρ) < r/4 := by rw [dim]; exact fit
  obtain ⟨Z,src,ctr,width,same,bodySub,box,re,im,paid⟩ :=
    buy B home t ht θ hθ freq (ready.trans (min_le_left _ _)) cut dim
  refine ⟨Z,src,ctr,width,same,bodySub,box,re,im,?_,paid⟩
  have body : Z.body ⊆ disk := by
    intro x hx
    apply mem_closedBall.mpr
    have offset := (mem_closedBall.mp (box hx)).trans_lt widthGuard
    exact (dist_triangle x z o).trans (by linarith only [nearCenter,offset])
  have slow : (d:ℝ) ≤ 1 := by
    have positive : 0 ≤ b + 2 * fourthExitSlope stage :=
      add_nonneg (blockExponent_pos stage).le (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)
    rw [dim]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small positive)).trans_eq Real.sqrt_one
  obtain ⟨_,cutPrice⟩ := freshRadial_cut_pressure par
  have rho := cutPrice site.positive site.small thin
  have center : T.center p = z := family.center p
  let carry := fun (im : Bool) (x : X) => reconstructedPosition N.stress σ G
    (physicalCutChannel χ (T.hessian p) (T.sample p hd).2.2.1 (T.sample p hd).2.2.2.2.1
      (T.frequency p) x d (3*ρ) vs im) N.frame str
  exact cost p (maps z home t ht θ hθ) d slow (3*ρ) rho.1 Z (ctr.trans center.symm)
    width same (re.trans (congrArg (carry false) center.symm))
      (im.trans (congrArg (carry true) center.symm)) body

#print axioms freshRadial_schwartz_history

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
