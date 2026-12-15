import CriticalEmbedding.Feedback.FreshRadialMarkedPhysical
import CriticalEmbedding.Feedback.FreshRadialKernelRoom
import CriticalEmbedding.Feedback.FreshRadialPlateSlot
import CriticalEmbedding.Feedback.FreshRadialChartProfiles
open scoped NNReal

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
local notation "RowData" => ((S →L[ℝ] Qn) × StrongDual ℝ X)
local notation "Block" => ((Fin n → Fin n → ℂ) × (Fin n → Fin 2 → ℂ))

open FreshTable OrdinaryRecursionMaterial

private theorem freshAnchor_outer (χ : X → ℝ) (supp : tsupport χ ⊆ closedBall (0:X) 2) :
    HasCompactSupport (freshRadial_outer χ) := by
  let η := freshRadial_outer χ
  have scale : ContDiff ℝ ∞ (fun y : X => (3:ℝ)⁻¹ • y) := contDiff_id.const_smul _
  have bound (y : X) (h : y ∈ tsupport χ) : ‖y‖ ≤ 2 := by
    simpa only [mem_closedBall,dist_zero_right] using supp h
  apply (isCompact_closedBall (0:X) 6).of_isClosed_subset (isClosed_tsupport η)
  intro y hy
  have trim := bound _ (tsupport_comp_subset_preimage χ scale.continuous hy)
  rw [mem_closedBall,dist_zero_right]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹)] at trim
  linarith only [trim]

private theorem freshAnchor_small (stage : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ cap > (0:ℝ), ∀ a > (0:ℝ), a ≤ cap → 4*freshRadialPlateRadius stage a ≤ r := by
  let e := blockExponent stage - blockExponent stage/320
  have ep : 0 < e := by unfold e; linarith [blockExponent_pos stage]
  refine ⟨((r/4)^2)^e⁻¹,by positivity,?_⟩
  intro a ap small
  have less := Real.rpow_le_rpow ap.le small ep.le
  rw [Real.rpow_inv_rpow (sq_nonneg _) ep.ne'] at less
  have hv : freshRadialPlateRadius stage a ≤ r/4 :=
    (Real.sqrt_le_sqrt less).trans_eq (Real.sqrt_sq (by positivity))
  linarith only [hv]

/-- One chart, one pivot and one history for every point in the plate.
The compact rank and divisor rooms, the order and the positive lower
immersion bound are all chosen before the failed installation. -/
theorem freshRadial_anchor_slot {ι₀ : Type*} [Fintype ι₀]
    (basis₀ : Module.Basis ι₀ ℝ S) (ambient : ℝ) (pa : 0 ≤ ambient)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (anchors : Set RowData) (closedA : IsCompact anchors)
    (dim : ∀ p ∈ anchors, Module.finrank ℝ p.1.ker = Fintype.card κ)
    (ordinary : ∀ p ∈ anchors, Module.finrank ℝ (mixedStressPencil j p.1 p.2).ker=2)
    (marks : Set Mark) (closed : IsCompact marks)
    (symmetric : ∀ y ∈ marks, y.1.transpose = y.1)
    (positive : ∀ y ∈ marks, (phaseImaginaryWeight y.1).PosDef)
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) (unit : tsupport χ ⊆ closedBall (0:X) 2)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positiveMet : ∀ q:S, q≠0 → 0<met q q)
    (Mrow R_B L₁ ρ : ℝ) (rp : 0 < ρ) (fee : ℝ) (fn : 0 ≤ fee)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (J : ℕ)
    (error : ℝ) (ep : 0 < error)
    (mat : Set Block) (cm : IsCompact mat)
    (safe : ∀ x∈mat, PoleSafe (14*(nativeGridFeedbackDepth n stage - 520 + 1)) (Matrix.of x.2)) :
    ∃ δ > (0:ℝ), ∃ cap > (0:ℝ), ∃ rate > (0:ℝ), ∃ price : ℝ≥0,
    ∃ sec : Set (Fin n → κ → ℂ), IsCompact sec ∧
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M), site.amplitude ≤ cap →
      site.amplitude ^ par.β ≤ 1/36 → site.σ ≠ 0 →
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ site.reference →
      let a := site.amplitude
      let s := 14*(nativeGridFeedbackDepth n stage - 520 + 1)
      let w : Pos := ⟨Real.sqrt (a^(blockExponent stage)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ (e : OpenPartialHomeomorph M X) (N : NormalMeanChart S k site.reference e site.σ),
      N.stress=j → N.metric = (fun _ => met) →
      Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n →
      ∀ (o : X), let V := closedBall o (4*freshRadialPlateRadius stage a)
      V ⊆ N.domain →
      WeightedJetBound (J+1+s) ⟨2*(w:ℝ),mul_pos (by norm_num) w.property⟩ V
        (fderiv ℝ N.row) Mrow →
      (∀ y ∈ V, ∃ R : Qn →L[ℝ] S, (N.row y).comp R = ContinuousLinearMap.id ℝ Qn ∧
        ‖R‖ ≤ R_B) →
      ∃ c : KernelAtlasChart N.row (N.row o).ker o,
        c.domain ⊆ N.domain ∧ c.coordinates=(N.row o).ker.orthogonalProjectionOnto ∧
        (∀ y ∈ c.domain, ‖c.inclusion y‖ ≤ 2) ∧ V ⊆ c.domain ∧
      (∀ z ∈ V, ‖graphMaterialProjection N z - graphMaterialProjection N o‖ ≤ 1/4) ∧
      ∀ (b : OrthonormalBasis κ ℝ (N.row o).ker) (ξ : StrongDual ℝ X), (N.row o,ξ) ∈ anchors →
      ∃ (probe : Matrix (Fin (n-2)) κ ℂ) (cols : Matrix (Fin n) (Fin (n-2)) ℂ),
      ∀ (T : OrdinaryRecursionMaterial N c Z₀) (p : Z₀) (hd : p ∈ T.domain),
      let basis := freshRadial_basis N c b
      let z := T.center p
      (T.hessian p, T.frequency p) ∈ marks →
      (fun i l => whitenedHessian (T.hessian p) i l,fun i l => T.projected basis p i l) ∈ mat →
      (∀ l, ‖T.leftMark p l‖ ≤ fee) → ‖nativeRightColumn (T.rightMark p)‖ ≤ fee →
      ‖T.frequency p - ξ‖ ≤ δ → z ∈ V →
      (probe*T.symbol basis p*cols).det ≠ 0 ∧
      (fun i a => sectionAt T basis probe cols p i a) ∈ sec ∧
      (∀ v ∈ (T.symbol basis p).mulVecLin.range, T.symbol basis p *ᵥ
        (sectionAt T basis probe cols p *ᵥ v) = v) ∧
      (z ∈ closedBall o (2*freshRadialPlateRadius stage a) →
      ∀ (base : FixedGaussianMaterial site), e = base.chart → z = base.center →
      let d := base.width
      let rad := a^par.β
      let gate := 2*Real.sqrt rad
      base.cutoff = (fun y => χ (rad • y)) →
      (d:ℝ) = Real.sqrt (a^(blockExponent stage+2*fourthExitSlope stage)) →
      let G := site.reference ∘ (e.symm : X → M)
      let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
      ∀ α : ℝ, PhysicalShapeRowSource site.σ α G N.frame str N.domain →
      (∀ y ∈ N.domain, Injective (fderiv ℝ G y)) →
      ∀ scale : ℝ, scale ≠ 0 →
      (∀ y ∈ V, ∀ u : X, ρ*‖u‖ ≤ ‖scale • fderiv ℝ G y u‖) →
      ForcingJet (J+1+s+1) w N.domain V (scale • fderiv ℝ G) L₁ →
      ∀ (O : Set X), IsOpen O → V ⊆ O →
      (∀ l, ForcingJet J w O V (fun x => nativeAmbientRows basis₀ N.stress site.σ G N.frame str x l) ambient) →
      (∀ l i, ForcingJet J w O V (fun x => (w:ℝ)^2 *
        (homogeneousStress N.stress G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x
          (nativeAmbientRows basis₀ N.stress site.σ G N.frame str x l) +
        tangentialReceiver site.σ G x l i)) ambient) →
      let vs := T.history basis probe cols s p hd
      ∃ R₀ : PositiveForwardMaterial site base.source N.stress site.σ G N.frame str
          (T.hessian p) (T.sample p hd).2.2.1 (T.sample p hd).2.2.2.2.1 (T.frequency p)
          vs χ (freshRadial_outer χ) (3*gate) z d,
      let field := R₀.placed
      field.body ⊆ base.body ∩ closedBall z ((d:ℝ)*(2/gate)) ∧ field.body ⊆ V ∧
      (∀ fastScale : Pos, (fastScale:ℝ) ≤ (d:ℝ)^2 →
        ∀ x ∈ field.body, ∀ u v : X, ∃ O' : Set X, IsOpen O' ∧ x ∈ O' ∧
        ForcingJet (J+1) fastScale O' {x}
          (field.spatialSite.sourceProjection site.reference site.σ u v)
          ((site.amplitude^(2:ℝ))*(error*‖u‖*‖v‖))) ∧
      (∀ y : X,
        ForcingJet J ⟨1,one_pos⟩ univ {y} (fun x => GaussianPrimary.envelope x • field.realShape x)
          ((price:ℝ)*Real.exp (-rate*‖y‖^2)) ∧
        ForcingJet J ⟨1,one_pos⟩ univ {y} (fun x => GaussianPrimary.envelope x • field.imagShape x)
          ((price:ℝ)*Real.exp (-rate*‖y‖^2)))) := by
  let s := 14*(nativeGridFeedbackDepth n stage - 520 + 1)
  obtain ⟨δ,dp,sec,cs,pivot⟩ :=
    freshRadial_common_section (M:=M) (Z:=Z₀) j anchors closedA dim ordinary
  obtain ⟨P,_,radius,hr,kernel⟩ :=
    freshRadial_uniform_kernel (M:=M) (n:=n) (k:=k) met positiveMet Mrow R_B (min δ (1/4)) (lt_min dp (by norm_num))
  obtain ⟨safety,hs,fit⟩ := freshAnchor_small stage hr
  obtain ⟨K,ck,hH,hA,hV,hR,hL,hB,hU,reserve,current⟩ := FreshRoom.native_room
    (M:=M) (k:=k) (Z:=Z₀) j marks closed symmetric positive s mat cm safe sec cs P fee fn
  obtain ⟨cap,hc,mount⟩ := freshRadial_plate_slot (M:=M) (L:=L) (k:=k) (Z₀:=Z₀)
    j marks closed symmetric positive χ cχ sχ oneχ met positiveMet Mrow R_B L₁ ρ rp par (J+1)
    error ep unit K ck FreshRoom.hessian (FreshRoom.carrier j) (FreshRoom.direction j)
    FreshRoom.selector FreshRoom.left FreshRoom.right FreshRoom.projection
    hH hA hV hR hL hB hU (fun q hq => (reserve q hq).1) (fun q hq => (reserve q hq).2)
  have smooth : ContDiff ℝ ∞ (freshRadial_outer χ) := sχ.comp (contDiff_id.const_smul _)
  obtain ⟨rate,rp₀,price,buy⟩ := freshRadial_chart_profiles (M:=M) (L:=L) (k:=k) (Z₀:=Z₀)
    basis₀ ambient pa j marks closed symmetric positive χ cχ sχ (freshRadial_outer χ)
    (freshAnchor_outer χ unit) smooth met positiveMet Mrow R_B 2 L₁ ρ (by norm_num) rp J s
    K ck FreshRoom.hessian (FreshRoom.carrier j) (FreshRoom.direction j)
    FreshRoom.selector FreshRoom.left FreshRoom.right FreshRoom.projection
    hH hA hV hR hL hB hU (fun q hq => (reserve q hq).1) (fun q hq => (reserve q hq).2)
  refine ⟨δ,dp,min safety cap,lt_min hs hc,rate,rp₀,price,sec,cs,?_⟩
  intro site early thin nz reg a order w e N same fixed balance o V inside row right
  have ap : 0 < a := site.positive
  have small : a ≤ 1 := site.small
  have pv : 0 < freshRadialPlateRadius stage a := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  let t : Pos := ⟨4*freshRadialPlateRadius stage a,by positivity⟩
  have raw (x : X) (hx : x ∈ V) : ‖fderiv ℝ N.row x‖ ≤ Mrow := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using row.2 0 (Nat.zero_le _) x hx
  obtain ⟨c,sub,coord,incl,whole,move⟩ := kernel N fixed o t
    (fit a ap (early.trans (min_le_left _ _))) inside raw right
  refine ⟨c,sub,coord,incl,whole,fun z hz => ((move z hz).2.2.le.trans (min_le_right _ _)),?_⟩
  intro b ξ anchor
  obtain ⟨co,_,inc⟩ := freshRadial_widened_covectors N c coord incl b
  obtain ⟨probe,cols,lift⟩ := pivot N c b ξ same sub co balance anchor
  refine ⟨probe,cols,?_⟩
  intro T p hd basis z hmark paid left₁ right₁ shift hz
  obtain ⟨det,pick,sec₀⟩ := lift T p hd (incl z (whole hz)) ((move z hz).2.2.le.trans (min_le_left _ _)) shift
  refine ⟨det,pick,sec₀,?_⟩
  intro loc base eq₀ exact₀ d rad gate cut width G str α phys imm scale sn floor₀ fj O op cover rows heads vs
  subst e
  have member := current N c b same sub coord incl T probe cols p hd hmark paid pick
    (move z hz).2.1 left₁ right₁
  obtain ⟨R₀,source,exit⟩ := mount site (early.trans (min_le_right _ _)) thin nz reg base cut width
    N same fixed c sub coord incl whole b α phys balance imm T probe cols p hd hmark sec₀ member
    exact₀ loc row right scale sn floor₀ fj
  have one : a ≤ ((1:ℝ)^2) ^ ((blockExponent stage)⁻¹) := by simpa using small
  obtain ⟨short,kept,_⟩ := freshRadial_plate_observation par ap small thin
    (show (0:ℝ)<1 from one_pos) one o z w d rfl width loc
  have body : R₀.placed.body ⊆ V := source.trans (inter_subset_right.trans (short.trans kept))
  refine ⟨R₀,source,body,exit,?_⟩
  have dw : (d:ℝ) ≤ w := by
    rw [width]
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge ap small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)))
  have w1 : (w:ℝ) ≤ 1 := (Real.sqrt_le_sqrt (Real.rpow_le_one ap.le small
    (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  have smallGate : 3*gate ∈ Icc (0:ℝ) 1 := by
    have g : Real.sqrt rad ≤ 1/6 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num,by exact thin.trans (by norm_num)⟩
    exact ⟨by dsimp only [gate]; positivity,by dsimp only [gate]; linarith only [g]⟩
  have thinRow : WeightedJetBound (J+1+s) w V (fderiv ℝ N.row) Mrow := by
    refine ⟨row.1,?_⟩
    intro i hi y hy
    have le : (w:ℝ) ≤ 2*(w:ℝ) := by linarith only [w.property]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.property.le le i)
      (norm_nonneg _)).trans (row.2 i hi y hy)
  exact buy N same fixed c sub basis balance imm T probe cols p hd hmark sec₀ member
    (inc z (whole hz)) V (convex_closedBall o _) whole hz d w w1 dw thinRow right scale sn
    floor₀ fj O op cover rows heads (3*gate) smallGate base.source R₀ body

#print axioms freshRadial_anchor_slot
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
