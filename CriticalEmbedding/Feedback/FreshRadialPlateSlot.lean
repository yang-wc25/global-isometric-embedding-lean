import CriticalEmbedding.Feedback.FreshRadialSameSlope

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

open scoped MatrixOrder Matrix.Norms.Elementwise
local notation "Mark" => (Matrix (Fin n) (Fin n) ℂ × StrongDual ℝ X)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
local notation "Idx" => Fin n
local notation "HN" => Matrix (Fin n) (Fin n) ℂ
local notation "Wide" => Fin n → Matrix κ (Fin n) ℂ
open PhysicalSiteSampling OrdinaryRecursionMaterial

def freshRadialPlateRadius (stage : ℕ) (a : ℝ) :=
  Real.sqrt (a^(blockExponent stage-blockExponent stage/320))

theorem freshRadial_plate_spacing (stage : ℕ) :
    ∃ cap > (0:ℝ), ∀ a > (0:ℝ), a ≤ cap → a ≤ 1 →
      let v := freshRadialPlateRadius stage a
      let w := Real.sqrt (a ^ blockExponent stage)
      let u := 33/128*v
      0 < v ∧ w ≤ u/128 ∧ 6*u ≤ 2*v ∧ 13*u ≤ 4*v ∧
        16*u ≤ 64*u ∧ 64*u ≤ 66*v := by
  let E₀ := blockExponent stage
  have ep : 0 < E₀/640 := div_pos (blockExponent_pos stage) (by norm_num)
  refine ⟨((1:ℝ)/512)^((E₀/640)⁻¹),by positivity,?_⟩
  intro a ap price small v w u
  have pv : 0 < v := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have p := Real.rpow_le_rpow ap.le price ep.le
  rw [Real.rpow_inv_rpow (by norm_num : 0 ≤ (1:ℝ)/512) ep.ne'] at p
  have exactScale : w=v*a^(E₀/640) := by
    show Real.sqrt (a^E₀) = Real.sqrt (a^(E₀-E₀/320))*a^(E₀/640)
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul ap.le,
      ←Real.rpow_mul ap.le,← Real.rpow_add ap]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left p pv.le
  refine ⟨pv,?_,?_,?_,?_,?_⟩ <;> dsimp only [u] <;> linarith only [pv,h,exactScale]

theorem freshRadial_plate_observation
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {a radius : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^par.β ≤ 1/36)
    (hr : 0 < radius) (under : a ≤ (radius^2) ^ ((blockExponent stage)⁻¹))
    (o z : X) (w d : Pos)
    (ww : (w:ℝ) = Real.sqrt (a^(blockExponent stage)))
    (dd : (d:ℝ) = Real.sqrt (a^(blockExponent stage+2*fourthExitSlope stage)))
    (loc : z ∈ closedBall o (2*freshRadialPlateRadius stage a)) :
    let gate := 2*Real.sqrt (a^par.β)
    closedBall z ((d:ℝ)*(2/gate)) ⊆ ball z (w:ℝ) ∧
      ball z (w:ℝ) ⊆ closedBall o (4*freshRadialPlateRadius stage a) ∧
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
  · have hw : (w:ℝ) ≤ freshRadialPlateRadius stage a := by
      rw [ww]
      exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge ap small
        (sub_le_self _ (div_nonneg (blockExponent_pos stage).le (by norm_num))))
    intro y hy
    exact mem_closedBall.mpr ((dist_triangle y z o).trans
      (by linarith only [(mem_ball.mp hy).le,mem_closedBall.mp loc,hw,w.property]))
  · intro y hy
    rw [←dist_eq_norm]
    exact (mem_ball.mp hy).le.trans paid

/-- The same registered mark is used at placement, in the transport
history and in the measured chart. A radius and scalar cap are paid
before the site, slope and target immersion. There is no hypothesis on
the new (unmasked) strain or on the old projection. -/
theorem freshRadial_plate_slot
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
      closedBall o (4*freshRadialPlateRadius stage a) ⊆ c.domain →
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
      z = base.center → z ∈ closedBall o (2*freshRadialPlateRadius stage a) →
      let Ω₀ := closedBall o (4*freshRadialPlateRadius stage a)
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
  obtain ⟨collar,smallBody,short⟩ := freshRadial_plate_observation par ap small thin hr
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

#print axioms freshRadial_plate_observation
#print axioms freshRadial_plate_spacing
#print axioms freshRadial_plate_slot
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
