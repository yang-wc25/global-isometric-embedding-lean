import CriticalEmbedding.Endpoint.NativeOrdinaryRecursionFamily
import CriticalEmbedding.Feedback.FreshRadialNativeStress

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
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
variable (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

open scoped MatrixOrder
open OrdinaryRecursionMaterial

open MeasureTheory CriticalEmbedding.NewBatch01 PhysicalSiteSampling

/-- Fix the original graph and angular section before any finite order.
At each stage the same image pivot is valid on the *whole* translated
angular support, not just a finite draw. The central surd gives the
finite separation on that support. At each site the actual history
then buys the two reconstructed positions, without assuming lengths,
cancellation, row prices or differentiability of the shifted draws. -/
theorem freshRadial_native_history [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (sub : c.domain ⊆ N.domain) (basis : Module.Basis κ ℝ (N.row o).ker)
    (T : OrdinaryRecursionMaterial N c (X × P))
    {μ : Measure P} [μ.IsAddHaarMeasure] {support : Set P}
    (family : OrdinaryAngularSection T μ support) (ck : IsCompact support)
    (balance : Module.finrank ℝ S = Module.finrank ℝ Qn + n)
    (α : ℝ) (nz : σ ≠ 0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ Qn) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) (supp : tsupport χ ⊆ closedBall (0:X) 2)
    :
    let G := F ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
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
      ∀ (J order : ℕ) (par : PhysicalFeedbackParameters n stage),
      ∃ fee ≥ (0:ℝ), T.BufferCoefficientPrice basis probe cols s order body fee ∧
      ∃ threshold > (0:ℝ), ∃ rate > (0:ℝ), ∃ price > (0:ℝ),
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (B : FixedGaussianMaterial site),
      let z := B.center
      ∀ hz : z ∈ closedBall o ε, ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) angle)
          (θ : P) (hθ : θ ∈ support),
      let p := (z,family.point z+t • θ)
      let hd := W.inside (bi (maps z hz t ht θ hθ))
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
        ∀ x ∈ K₀, ∀ v : Pos, (v:ℝ) ≤ (d:ℝ)^2 →
        ∀ (im : Bool) (u f : X),
          let V := if im then Z.nativeImag else Z.nativeReal
          ForcingJet J v U {x} (gain • primaryMetricVariation G V u f)
            (price * ‖N.stress.symm (symmetricSquareProduct X u f)‖ * (d:ℝ)^3 *
              a^(1/8+1/40:ℝ) * Real.exp (-rate*‖siteOffset d x z‖^2)) := by
  intro G str anchor rank
  have atAnchor := family.purchased.self_of_nhds
  obtain ⟨probe,cols,W,hit⟩ := T.exists_imageWindow basis sub balance anchor atAnchor.2.1
  obtain ⟨R,hR,inside⟩ := Metric.mem_nhds_iff.mp (W.openParameters.mem_nhds hit)
  let inner := ball anchor (R/2)
  let base := closedBall anchor (R/2)
  have bi : base ⊆ W.parameters := (closedBall_subset_ball (half_lt_self hR)).trans inside
  have bd : base ⊆ T.domain := bi.trans W.inside
  obtain ⟨r,hr,domain,work⟩ := freshRadial_native_stress (M:=M) (L:=L) N c sub basis α nz phys imm
    T.domain base bd (isCompact_closedBall _ _) T.hessian T.frequency T.hessian_smooth
    (T.frequency_smooth.continuousOn.mono bd) (fun p h => (T.sample p h).2.2.1)
    (fun p h => (T.sample p h).2.2.2.2.1) χ cχ sχ oneχ supp
  let graph := fun x : X => (x,family.point x)
  have atGraph : ContinuousAt graph o := continuousAt_id.prodMk atAnchor.1
  have narrow := family.purchased.and (atGraph.eventually (ball_mem_nhds anchor (half_pos hR)))
  obtain ⟨δ,hδ,tube⟩ := Metric.mem_nhds_iff.mp narrow
  let ε := min (δ/2) (r/2)
  let Xb := closedBall o ε
  have ep : 0 < ε := lt_min (half_pos hδ) (half_pos hr)
  have er : ε ≤ r/2 := min_le_right _ _
  have small : Xb ⊆ ball o δ := closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))
  let core := graph '' Xb
  have graphReg : ContinuousOn graph Xb := fun x hx =>
    (continuousAt_id.prodMk (tube (small hx)).1.1).continuousWithinAt
  have compact : IsCompact core := (isCompact_closedBall _ _).image_of_continuousOn graphReg
  have ci : core ⊆ inner := by rintro _ ⟨x,hx,rfl⟩; exact (tube (small hx)).2
  have ratio : ∀ p ∈ core,T.originalRate p = quadraticSurd family.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (tube (small hx)).1.2.2.1
  obtain ⟨δ₀,pos₀,guard⟩ := compact.exists_cthickening_subset_open isOpen_ball ci
  have inD : core ⊆ T.domain := ci.trans (ball_subset_closedBall.trans bd)
  obtain ⟨_,_,_,spectral⟩ := T.exists_surd_tubes basis sub core compact inD family.target ratio
  refine ⟨probe,cols,W,hit,ε,ep,r,hr,er,fun x hx => (tube (small hx)).1.2.2.2,domain,?_⟩
  intro stage b s
  obtain ⟨δ₁,pos₁,floor₀,positive,margin⟩ := spectral s
  let d₀ := min δ₀ δ₁
  let body := cthickening d₀ core
  have within : body ⊆ base :=
    (cthickening_mono (min_le_left _ _) core).trans (guard.trans ball_subset_closedBall)
  have lower p (hp : p ∈ body) := margin p (cthickening_mono (min_le_right _ _) core hp)
  obtain ⟨a₁,ha,fiber⟩ := exists_affine_section_tube Xb support ck family.point d₀ (lt_min pos₀ pos₁)
  let angle := min a₁ family.scale
  have maps (x : X) (hx : x ∈ Xb) (t : ℝ) (ht : t ∈ Icc (0:ℝ) angle)
      (θ : P) (hθ : θ ∈ support) : (x,family.point x+t • θ) ∈ body :=
    fiber x hx t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ θ hθ
  refine ⟨angle,lt_min ha family.scale_pos,min_le_right _ _,body,compact.cthickening,
    within.trans bi,maps,floor₀,positive,fun p hp => (lower p hp).1,?_⟩
  intro J order par
  obtain ⟨A,hA,fee,hFee,coeff,rows⟩ := ImageWindow.exists_history_observer_price T basis W
    sub balance (fun x hx => (phys.regular x hx).contDiffWithinAt) imm s J order body
    compact.cthickening (within.trans bi) (fun p hp => (lower p hp).2)
  obtain ⟨threshold,ht₀,rate,hrate,price,hprice,buy⟩ := work J stage par A hA
  refine ⟨fee,hFee,coeff,threshold,ht₀,rate,hrate,price,hprice,?_⟩
  intro site B z hz t ht θ hθ p hd vs a rad ρ gain d freq ready cut dim C Recon
  have hp : p ∈ body := maps z hz t ht θ hθ
  have center : T.center p = z := family.center p
  obtain ⟨Z,src,ctr,width,same,bodySub,box,re,im,paid⟩ :=
    buy B p (within hp) (closedBall_subset_closedBall er hz) freq ready cut dim vs
  refine ⟨Z,src,ctr,width,same,bodySub,box,re,im,?_⟩
  intro x hx v fast
  refine paid x hx v fast ?_
  intro _
  have row := rows p hp hd
  have bw : Real.sqrt (a^b) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _,?_⟩
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  refine ⟨row.1,?_,row.2.2.1 _ bw _⟩
  have cleared := row.2.1
  unfold OrdinaryRecursionMaterial.operator OrdinaryRecursionMaterial.arrays at cleared
  rw [center] at cleared
  exact cleared

#print axioms freshRadial_native_history
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
