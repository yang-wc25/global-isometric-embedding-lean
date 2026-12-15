import CriticalEmbedding.Feedback.FreshRadialSameChart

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
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

/-- An exact pre-installation cutoff for the uniform source strain. -/
theorem freshRadial_early_cap {price error : ℝ} (pn : 0 ≤ price) (ep : 0 < error) :
    ∃ cap > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) cap, price*a^(1/10:ℝ) ≤ error := by
  let x := error/(1+price)
  have xp : 0 < x := by dsimp only [x]; positivity
  refine ⟨x^10,by positivity,?_⟩
  rintro a ⟨ha,small⟩
  have upper : a^(1/10:ℝ) ≤ x := by
    calc
      _ ≤ (x^10)^(1/10:ℝ) := Real.rpow_le_rpow ha.le small (by norm_num)
      _ = x := by
        rw [←Real.rpow_natCast,←Real.rpow_mul xp.le]
        norm_num
  calc
    _ ≤ (1+price)*x := mul_le_mul (le_add_of_nonneg_left zero_le_one) upper
      (Real.rpow_nonneg ha.le _) (by positivity)
    _ = _ := by
      rw [mul_comm,show x = error/(1+price) from rfl]
      exact div_mul_cancel₀ _ (show 1+price ≠ 0 by positivity)

/-- Totalized zero slope is a separate zero identity. In the actual
installation below we exclusively use the nonzero-slope branch. -/
theorem freshRadial_zero_slope (B : FixedGaussianMaterial site)
    (reg : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ site.reference)
    (hz : site.σ = 0) (x : X) (hx : x ∈ B.body) (u w : X)
    (diff : DifferentiableAt ℝ (site.reference ∘ (B.chart.symm : X → M)) x) :
    B.spatialSite.sourceProjection site.reference site.σ u w x = 0 := by
  rw [freshRadial_forward_projection B site.reference reg site.σ u w x (B.target hx) diff,
    hz,inv_zero,zero_mul]

/-- Move from the same chart's raw real jet to the genuine W-slot
projection. The early price shows no inverse slope, because the gate
reinstates exactly the same nonzero physical slope as the installation. -/
theorem freshRadial_same_slope (B : FixedGaussianMaterial site)
    (reg : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ site.reference)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (nz : site.σ ≠ 0)
    {x : X} (hx : x ∈ B.body) (J : ℕ) (v b : Pos) (u w : X)
    (U : Set X) (op : IsOpen U) (hit : x ∈ U)
    (diff : ∀ y ∈ U, DifferentiableAt ℝ (site.reference ∘ (B.chart.symm : X → M)) y)
    {s l : ℕ} {price rate error gain gate bill : ℝ}
    (gp : 1 ≤ gain) (pp : 0 ≤ price) (rp : 0 ≤ rate) (bp : 0 ≤ bill)
    (cap : price*bill*‖freshRadial_pair j‖*site.amplitude^(1/10:ℝ) ≤ error)
    (width : (B.width:ℝ) ≤ 1)
    (spent : gain*((B.width:ℝ)^3*(((B.width:ℝ)/(b:ℝ))^s+gate^(l+1))) ≤
      bill*(B.width:ℝ)^3*site.amplitude^(21/10:ℝ))
    (paid : ForcingJet J v U {x} (primaryMetricVariation
      (site.reference ∘ (B.chart.symm : X → M)) B.nativeReal u w)
        (|site.σ| * price*‖j.symm (symmetricSquareProduct X u w)‖*
          ((B.width:ℝ)^3 * (((B.width:ℝ)/(b:ℝ))^s+gate^(l+1))) *
            Real.exp (-rate*‖siteOffset B.width x B.center‖^2))) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ForcingJet J v O {x} (B.spatialSite.sourceProjection site.reference site.σ u w)
        ((site.amplitude^(2:ℝ))*(error*‖u‖*‖w‖)) := by
  have useCap : |site.σ⁻¹| * (|site.σ| * price * bill) * ‖freshRadial_pair j‖ *
      site.amplitude^(1/10:ℝ) ≤ error := by
    rw [abs_inv,←mul_assoc,←mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr nz),one_mul]
    exact cap
  refine freshRadial_projection_paid B reg j hx J v u w U op hit diff gp
    (by positivity : 0 ≤ |site.σ| * price*bill) rp useCap width ?_
  have charge := ForcingJet.scale op (singleton_subset_iff.mpr hit) gain paid
  rw [abs_of_pos (zero_lt_one.trans_le gp)] at charge
  apply charge.increase
  have fee := mul_le_mul_of_nonneg_right spent
    (show 0 ≤ |site.σ| * price*‖j.symm (symmetricSquareProduct X u w)‖*
      Real.exp (-rate*‖siteOffset B.width x B.center‖^2) by positivity)
  convert fee using 1 <;> ring

open scoped MatrixOrder Matrix.Norms.Elementwise
local notation "Mark" => (Matrix (Fin n) (Fin n) ℂ × StrongDual ℝ X)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
local notation "Idx" => Fin n
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Wide" => Fin n → Matrix κ (Fin n) ℂ
open PhysicalSiteSampling OrdinaryRecursionMaterial

theorem freshRadial_widened_covectors
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ} (N : NormalMeanChart S k F e σ)
    {o : X} (c : KernelAtlasChart N.row (N.row o).ker o)
    (co : c.coordinates = (N.row o).ker.orthogonalProjectionOnto)
    (incl : ∀ y ∈ c.domain, ‖c.inclusion y‖ ≤ 2)
    (B : OrthonormalBasis κ ℝ (N.row o).ker) :
    let a := freshRadial_basis N c B
    ‖c.coordinates‖ ≤ 1 ∧
    (∀ i, ‖(a.coord i).toContinuousLinearMap‖ ≤ 2) ∧
    ∀ z ∈ c.domain, ∀ i, ‖c.inclusion z (a i)‖ ≤ 2 := by
  intro a
  have hc : ‖c.coordinates‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [co,one_mul]
    exact (N.row o).ker.norm_orthogonalProjectionOnto_apply_le _
  refine ⟨hc,freshRadial_basis_cost N c B (incl o c.center_mem),?_⟩
  intro z hz i
  have one : ‖a i‖ ≤ 1 := by
    change ‖(c.fiberEquiv o c.center_mem).symm (B i)‖ ≤ 1
    rw [←c.coordinates_eq o c.center_mem (B i),co]
    exact ((N.row o).ker.norm_orthogonalProjectionOnto_apply_le _).trans_eq
      (B.orthonormal.norm_eq_one i)
  exact ((c.inclusion z).le_opNorm (a i)).trans
    ((mul_le_mul (incl z hz) one (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))

private theorem freshRadial_slot_geometry
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {a radius : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^par.β ≤ 1/36)
    (hr : 0 < radius) (under : a ≤ (radius^2) ^ ((blockExponent stage)⁻¹))
    (o z : X) (w d : Pos)
    (ww : (w:ℝ) = Real.sqrt (a^(blockExponent stage)))
    (dd : (d:ℝ) = Real.sqrt (a^(blockExponent stage+2*fourthExitSlope stage)))
    (loc : z ∈ closedBall o w) :
    let gate := 2*Real.sqrt (a^par.β)
    closedBall z ((d:ℝ)*(2/gate)) ⊆ ball z (w:ℝ) ∧
      ball z (w:ℝ) ⊆ closedBall o (2*(w:ℝ)) ∧
      ∀ y ∈ ball z (w:ℝ), ‖y-z‖ ≤ radius := by
  intro gate
  have strict : a < 1 := lt_of_le_of_ne small (by
    intro bad
    rw [bad,Real.one_rpow] at thin
    norm_num at thin)
  have dw : (d:ℝ) < w := by
    rw [dd,ww]
    exact Real.sqrt_lt_sqrt (Real.rpow_nonneg ap.le _)
      (Real.rpow_lt_rpow_of_exponent_gt ap strict
        (lt_add_of_pos_right _ (mul_pos (by norm_num) (fourthExitSlope_spec stage).1)))
  have narrow : (d:ℝ)*(2/gate) < w := by
    have step : ((d:ℝ)*(2/gate)/(w:ℝ))^2 ≤ (d:ℝ)/(w:ℝ) := by
      rw [dd,ww]
      exact (freshRadialCenter_fourth_scale par ap small (thin.trans (by norm_num))).2.2
    have s := step.trans_lt ((div_lt_one w.property).mpr dw)
    exact (div_lt_one w.property).mp (by nlinarith only [s])
  have paid : (w:ℝ) ≤ radius := by
    have e := blockExponent_pos stage
    have h := Real.rpow_le_rpow ap.le under e.le
    rw [Real.rpow_inv_rpow (sq_nonneg _) e.ne'] at h
    rw [ww]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hr.le)
  refine ⟨closedBall_subset_ball narrow,?_,?_⟩
  · intro y hy
    exact mem_closedBall.mpr ((dist_triangle y z o).trans
      (by linarith only [(mem_ball.mp hy).le,mem_closedBall.mp loc]))
  · intro y hy
    rw [←dist_eq_norm]
    exact (mem_ball.mp hy).le.trans paid

/-- The same registered mark is used at placement, in the transport
history and in the measured chart. A radius and scalar cap are paid
before the site, slope and target immersion. There is no hypothesis on
the new (unmasked) strain or on the old projection. -/
theorem freshRadial_registered_slot
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (marks : Set Mark) (closed : IsCompact marks)
    (symmetric : ∀ y ∈ marks, y.1.transpose = y.1)
    (positive : ∀ y ∈ marks, (phaseImaginaryWeight y.1).PosDef)
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positiveMet : ∀ q:S, q≠0 → 0<met q q)
    (Mrow R_B L₁ ρ : ℝ) (rp : 0 < ρ)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    (error : ℝ) (ep : 0 < error)
    (unit : tsupport χ ⊆ closedBall (0:X) 2)
    (K : Set Z) (ck : IsCompact K)
    (H : Z → HN) (A V₀ : Z → Wide)
    (R : Z → Matrix Idx κ ℂ) (left₀ : Z → Matrix (Fin 2) κ ℂ)
    (B : Z → Idx → ℂ) (U : Z → Matrix Idx (Fin 2) ℂ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K)
    (hA : ∀ i a j,ContDiffOn ℝ ∞ (fun z => A z i a j) K)
    (hV : ∀ i a j,ContDiffOn ℝ ∞ (fun z => V₀ z i a j) K)
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K)
    (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => left₀ z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K)
    (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ u ≤ 3*(14*(nativeGridFeedbackDepth n stage - 520 + 1))+n,∀ v ≤ 3*(14*(nativeGridFeedbackDepth n stage - 520 + 1))+n,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∃ cap > (0:ℝ),
      ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M), site.amplitude ≤ cap →
      site.amplitude ^ par.β ≤ 1/36 → site.σ ≠ 0 →
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ site.reference →
      ∀ (base : FixedGaussianMaterial site),
      let a := site.amplitude
      let s := 14*(nativeGridFeedbackDepth n stage - 520 + 1)
      let d := base.width
      let rad := a^par.β
      let gate := 2*Real.sqrt rad
      let w : Pos := ⟨Real.sqrt (a^(blockExponent stage)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      base.cutoff = (fun y => χ (rad • y)) →
      (d:ℝ) = Real.sqrt (a^(blockExponent stage+2*fourthExitSlope stage)) →
      let G := site.reference ∘ (base.chart.symm : X → M)
      let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
      ∀ (N : NormalMeanChart S k site.reference base.chart site.σ),
        N.stress=j → N.metric = (fun _ => met) →
      ∀ {o : X} (c : KernelAtlasChart N.row (N.row o).ker o),
      c.domain ⊆ N.domain →
      c.coordinates = (N.row o).ker.orthogonalProjectionOnto →
      (∀ y ∈ c.domain, ‖c.inclusion y‖ ≤ 2) →
      closedBall o (2*(w:ℝ)) ⊆ c.domain →
      ∀ (coordinates : OrthonormalBasis κ ℝ (N.row o).ker) (α : ℝ),
      let basis := freshRadial_basis N c coordinates
      PhysicalShapeRowSource site.σ α G N.frame str N.domain →
      Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n →
      (∀ y ∈ N.domain, Injective (fderiv ℝ G y)) →
      ∀ (T : OrdinaryRecursionMaterial N c Z₀)
        {τ : Type*} [Fintype τ] [DecidableEq τ] (probe : Matrix τ κ ℂ)
        (cols : Matrix Idx τ ℂ) (p : Z₀) (hd : p ∈ T.domain),
      let vs := T.history basis probe cols s p hd
      let W := T.coframe p hd
      let z := T.center p
      let B₀ := nativeRoot (T.hessian p)
      let material := (T.arrays basis p).inCoframe W B₀
      (T.hessian p, T.frequency p) ∈ marks →
      (∀ y ∈ (T.symbol basis p).mulVecLin.range,
        T.symbol basis p *ᵥ (OrdinaryRecursionMaterial.sectionAt T basis probe cols p *ᵥ y) = y) →
      (∃ h ∈ K, whitenedHessian (T.hessian p) = H h ∧
        spatialEntries material.carrier (W z) = A h ∧
        (fun i => material.direction i (W z)) = V₀ h ∧
        OrdinaryRecursionMaterial.sectionAt T basis probe cols p = R h ∧
        T.left basis p = left₀ h ∧ nativeRightColumn (T.rightMark p) = B h ∧
        T.projected basis p = U h) →
      z = base.center → z ∈ closedBall o (w:ℝ) →
      let Ω₀ := closedBall o (2*(w:ℝ))
      WeightedJetBound (J+s) ⟨2*(w:ℝ),mul_pos (by norm_num) w.property⟩ Ω₀
        (fderiv ℝ N.row) Mrow →
      (∀ y ∈ Ω₀, ∃ R : Qn →L[ℝ] S, (N.row y).comp R = ContinuousLinearMap.id ℝ Qn ∧
        ‖R‖ ≤ R_B) →
      ∀ scale : ℝ, scale ≠ 0 →
      (∀ y ∈ Ω₀, ∀ v : X, ρ*‖v‖ ≤ ‖scale • fderiv ℝ G y v‖) →
      ForcingJet (J+s+1) w N.domain Ω₀ (scale • fderiv ℝ G) L₁ →
      ∃ R₀ : PositiveForwardMaterial site base.source N.stress site.σ G N.frame str
          (T.hessian p) (T.sample p hd).2.2.1 (T.sample p hd).2.2.2.2.1 (T.frequency p)
          vs χ (freshRadial_outer χ) (3*gate) z d,
      let field := R₀.placed
      field.body ⊆ base.body ∩ closedBall z ((d:ℝ)*(2/gate)) ∧
      ∀ fastScale : Pos, (fastScale:ℝ) ≤ (d:ℝ)^2 →
      ∀ x ∈ field.body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet J fastScale O {x}
          (field.spatialSite.sourceProjection site.reference site.σ u v)
          ((site.amplitude^(2:ℝ))*(error*‖u‖*‖v‖)) := by
  let s := 14*(nativeGridFeedbackDepth n stage - 520 + 1)
  obtain ⟨l,bill,hb,pressure⟩ := freshRadial_fourteenth_pressure par
  obtain ⟨radius,hr,rate,hγ,price,hp,applyChart⟩ :=
    freshRadial_same_chart (M:=M) (Z₀:=Z₀) j marks closed symmetric positive χ cχ sχ oneχ
      met positiveMet Mrow R_B 2 L₁ ρ (by norm_num) rp J s l K ck H A V₀ R left₀ B U
      hH hA hV hR hL hB hU pos reserve
  obtain ⟨cap,hc,tiny⟩ := freshRadial_early_cap
    (show 0 ≤ price*bill*‖freshRadial_pair j‖ by positivity) ep
  refine ⟨min cap ((radius^2)^((blockExponent stage)⁻¹)),by positivity,?_⟩
  intro site early thin nz reg base a order d rad gate w cut width G str N eq fixed o c sub
    coord includeBound whole coordinates α basis phys balance imm T τ _ _ probe cols p hd vs W z
    B₀ material hmark sec row same loc Ω₀ original right₀ scale sn lower₀ fj₀
  have under := early.trans (min_le_left _ _)
  have ap : 0 < a := site.positive
  have small : a ≤ 1 := site.small
  have step : 0 < rad := Real.rpow_pos_of_pos ap _
  have gap : 2*rad < gate :=
    (freshRadialCenter_fourth_scale par ap small (thin.trans (by norm_num))).1
  have dw : (d:ℝ) ≤ w := by
    rw [width]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge ap small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)))
  have w1 : (w:ℝ) ≤ 1 := (Real.sqrt_le_sqrt (Real.rpow_le_one ap.le small
    (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  obtain ⟨collar,smallBody,short⟩ := freshRadial_slot_geometry par ap small thin hr
    (early.trans (min_le_right _ _)) o z w d rfl width loc
  let Ω := ball z (w:ℝ)
  have op : IsOpen Ω := isOpen_ball
  have convex : Convex ℝ Ω := convex_ball z _
  have hz : z ∈ Ω := mem_ball_self w.property
  have inside : Ω ⊆ c.domain := smallBody.trans whole
  obtain ⟨co,lb,cost⟩ := freshRadial_widened_covectors N c coord includeBound coordinates
  have inc := includeBound z (inside hz)
  have ib := cost z (inside hz)
  have raw : WeightedJetBound (J+s) w Ω (fderiv ℝ N.row) Mrow := by
    refine ⟨original.1,?_⟩
    intro i hi y hy
    have le : (w:ℝ) ≤ 2*(w:ℝ) := by linarith only [w.property]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le le i)
      (norm_nonneg _)).trans (original.2 i hi y (smallBody hy))
  have right (y) (hy : y ∈ Ω) : ∃ R : Qn →L[ℝ] S,
      (N.row y).comp R = ContinuousLinearMap.id ℝ Qn ∧ ‖R‖ ≤ R_B := by
    exact right₀ y (smallBody hy)
  have lower := fun y (hy : y ∈ Ω) => lower₀ y (smallBody hy)
  have fj : ForcingJet (J+s+1) w N.domain Ω (scale • fderiv ℝ G) L₁ :=
    ⟨fj₀.smooth,fj₀.budget.1,fj₀.budget.2.1,fun i hi y hy =>
      fj₀.budget.2.2 i hi y (smallBody hy)⟩
  have domain : Ω ⊆ N.domain := inside.trans sub
  have old : base.body ∩ closedBall base.center ((base.width:ℝ)*(2/gate)) ⊆ N.domain := by
    rw [←same]
    exact inter_subset_right.trans (collar.trans domain)
  obtain ⟨R₀,subR⟩ := freshRadial_forward_material base N.stress site.σ α nz G N.frame str N.domain
    N.openDomain phys imm N.frameSmooth contDiffOn_const (fun y hy v => N.normal y hy v)
    χ sχ oneχ unit step gap cut (T.hessian p) (T.sample p hd).2.2.1 (T.sample p hd).2.2.2.2.1
    (T.frequency p) vs old
  have live : ∃ R₁ : PositiveForwardMaterial site base.source N.stress site.σ G N.frame str
      (T.hessian p) (T.sample p hd).2.2.1 (T.sample p hd).2.2.2.2.1 (T.frequency p)
      vs χ (freshRadial_outer χ) (3*gate) z d,
      R₁.placed.body ⊆ base.body ∩ closedBall z ((d:ℝ)*(2/gate)) := by
    rw [same]
    exact ⟨R₀,subR⟩
  obtain ⟨R₁,subR₁⟩ := live
  refine ⟨R₁,subR₁,?_⟩
  intro fastScale fast x hx u v
  have hit := collar (subR₁ hx).2
  have chartEq : R₁.placed.chart = base.chart := congrArg site.chart R₁.source
  obtain ⟨cutBound,spend⟩ := pressure ap small thin
  let gain := (a^(blockExponent stage))^(-3:ℝ) * a^(-(blockExponent stage/32))
  have gp : 1 ≤ gain := by
    have big : 0 < a^(blockExponent stage) := Real.rpow_pos_of_pos ap _
    have le : a^(blockExponent stage) ≤ 1 := Real.rpow_le_one ap.le small (blockExponent_pos stage).le
    exact one_le_mul_of_one_le_of_one_le
      ((Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge big le (by norm_num)))
      ((Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge ap small
        (neg_nonpos.mpr (div_nonneg (blockExponent_pos stage).le (by norm_num)))))
  refine freshRadial_same_slope R₁.placed reg j nz hx J fastScale w u v Ω op hit
    ?_ (s:=s) (l:=l) (gate:=3*gate) gp hp hγ.le hb.le (tiny a ⟨ap,under⟩) ?_ ?_ ?_
  · intro y hy
    rw [chartEq]
    exact (phys.regular y (domain hy)).differentiableAt (by simp)
  · rw [R₁.width]
    exact dw.trans w1
  · rw [R₁.width,width]
    exact spend
  · rw [chartEq,R₁.width,R₁.center,R₁.realField,←eq]
    exact applyChart N eq fixed c sub basis α nz phys balance imm T probe cols p hd
      hmark sec row co inc lb ib Ω op convex inside hz short fastScale d w w1 dw fast
      raw right scale sn lower fj (3*gate) cutBound x hit false u v

#print axioms freshRadial_early_cap
#print axioms freshRadial_zero_slope
#print axioms freshRadial_same_slope
#print axioms freshRadial_registered_slot
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
