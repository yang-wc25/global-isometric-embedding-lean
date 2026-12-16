import CriticalEmbedding.Feedback.FreshBandObserver
import Mathlib.Analysis.Normed.Operator.Mul

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)



open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch08 CriticalEmbedding.NewBatch06

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ ord : ℕ}


variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY₀" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

/-- Removing the intermediate cutoff does not rely on an estimate.
The previous outgoing source is carried in the unit plateau of the
next visit, and there is no forced input at vertex zero. -/
theorem broad_signed_gate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ℓ : ℕ) (z : X₀) (d : Pos₀) (ρ : ℝ) (pos : 0 < ρ) (thin : ρ ≤ 1)
    (src : Fin (ℓ+1+1) → SchwartzMap X₀ (V →L[ℝ] ℂ)) (zero : src 0 = 0) :
    let d₀ := registeredPrimaryWidth d
    let χ := historyFineMask ℓ z d ρ
    (∀ p : Fin (ℓ+1), tsupport (src p.succ : X₀ → V →L[ℝ] ℂ) ⊆
        (fun y => z+(d₀:ℝ) • y) ⁻¹' tsupport (χ p.val)) →
    ∀ p : Fin (ℓ+1), ∀ x : X₀, ∀ q : V,
      let y := (d₀:ℝ)⁻¹ • (x-z)
      (χ p.val x:ℂ)*src p.castSucc y q = src p.castSucc y q := by
  intro d₀ χ keep p x q y
  have nest := ((history_fine_masks n ℓ 0).choose_spec.2
    (fun _ => 0) (fun _ => le_rfl) z d ρ pos thin).2.2.2.2.2.1
  have return_x : z+(d₀:ℝ) • y = x := by
    unfold y
    rw [smul_inv_smul₀ d₀.property.ne',add_comm,sub_add_cancel]
  by_cases hp : p.val = 0
  · have isZero : p.castSucc = 0 := Fin.ext hp
    rw [isZero,zero]
    change _ * (0:ℂ) = 0
    rw [mul_zero]
  let i : Fin (ℓ+1) := ⟨p.val-1,by omega⟩
  have same : p.castSucc = i.succ := Fin.ext (by dsimp [i];omega)
  rw [same]
  by_cases enter : y ∈ tsupport (src i.succ : X₀ → V →L[ℝ] ℂ)
  · have hit : z+(d₀:ℝ) • y ∈ tsupport (χ i.val) := keep i enter
    rw [return_x] at hit
    have one : χ p.val x = 1 := by
      have next : p.val = i.val+1 := by dsimp [i];omega
      rw [next]
      exact nest i.val (by dsimp [i];omega) x hit
    rw [one,Complex.ofReal_one,one_mul]
  · have off : src i.succ y = 0 := image_eq_zero_of_notMem_tsupport enter
    rw [off,ContinuousLinearMap.zero_apply,mul_zero]

/-- The owner and observer phases are not re-sampled. The output is
the comparison slot needed by `SampledPrimaryCosts` and carries no
additional primary density or layer weight. The only signed analytic
input is the actual path on the selected ordinary profile. -/
theorem broad_signed_packet_of_power (par : PhysicalFeedbackParameters n stage)
    (powerPaid : 2 ≤ (-par.η+7*(blockExponent stage/5120))*((ℓ+1:ℕ):ℝ))
    (fee : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p)
    (initial : ℝ) (start : 0 ≤ initial)
     (site : Site₀) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z center : X₀) (d : Pos₀) {ρ u : ℝ} (pos : 0 < ρ) (thin : ρ ≤ 1) (up : 0 < u)
    (nearby : z ∈ closedBall center (4*u)) (flight : (d:ℝ)*(2/ρ) ≤ u)
    (dom : ball center (8*u) ⊆ N.domain)
    (mk : PolynomialMark (Fin 1) n (criticalDim n)) (trace : BroadTrace n)
    (f f' : M → Y₀) (mass : ℝ)
    (freq : ℝ) (hf : ‖mk.frequency‖ ≤ freq)
    (pair : X₀ →L[ℝ] X₀ →L[ℝ] S)
    (same : ∀ y w, pair y w = N.stress.symm (symmetricSquareProduct X₀ y w))
    (body : Set M) (win : body ⊆ site.window i)
    (within : ∀ p ∈ body, site.chart i p ∈ ball center (8*u))
    (support : tsupport (Real.sqrt mass • f) ⊆ body)
    (smooth : ContMDiff IM₀ IY₀ ∞ (Real.sqrt mass • f))
    {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let e := site.chart i
    let O := ball center (8*u)
    let G := site.reference ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d₀ := registeredPrimaryWidth d
    let χ := historyFineMask ℓ z d ρ
    let carrier := doubleVisitPhase d₀ z mk.frequency
    let row := physicalMaterialShapeRow N.stress site.σ G N.frame str
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d₀ 1 ord
      cG G₀ R₀ R_B F₀ E₀ →
    PlacedReturn (site:=site) (i:=i) N ℓ ρ O z d mk trace f f' →
    ∀ (L : X₀ → S →L[ℝ] S)
      (lifts : ∀ x∈O,∀ t, L x t ∈ (N.row z).ker ∧
        metricKernelProjection (N.metric z) (N.row x) (L x t) =
          metricKernelProjection (N.metric z) (N.row x) t),
    d₀.val ≤ 1 → site.δ ≤ d₀.val^2 →
    ∀ (K : ℝ), ForcingJet m d₀ O O L K →
    let γ := 7*(blockExponent stage/5120)
    let base := registeredFineValues fee 1 par.η γ initial (ℓ+1)
    let tail := registeredFineValues fee site.amplitude par.η γ initial (ℓ+1)
    let bill := fun F : SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ) =>
      ForcingJet m d₀ univ univ (fun x => F ((d₀:ℝ)⁻¹ • (x-z))) tail
    (∀ β A B a b, trace β A B a b →
      let read := fun p =>
        ordinaryReturnCovectors z d₀ β carrier (A p) (B p) (a p) (b p)
      ∃ src : Fin (ℓ+1+1) → SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ),
        src 0 = 0 ∧ bill (src (Fin.last (ℓ+1))) ∧
        (∀ p : Fin (ℓ+1), tsupport (src p.succ : X₀ → (N.row z).ker →L[ℝ] ℂ) ⊆
          (fun y => z+(d₀:ℝ) • y) ⁻¹' tsupport (χ p.val)) ∧
        ∀ p : Fin (ℓ+1), ∀ y : X₀, ∀ q : (N.row z).ker,
          let x := z+(d₀:ℝ) • y
          let κ := metricKernelProjection (N.metric x) (N.row x) q.val
          (homogeneousStress N.stress G (fun v => χ p.val v • (read p.val v).1) x κ : ℂ) +
          Complex.I*(homogeneousStress N.stress G (fun v => χ p.val v • (read p.val v).2) x κ : ℂ) =
            carrier x*((χ p.val x:ℂ)*src p.castSucc y q-src p.succ y q)) →
    (∀ x∈O,N.metric x=N.metric z) →
    let power := (max 1 (2*freq))^m
    let carrierFee := ‖Complex.ofRealCLM‖*power+(2:ℝ)^m*power*‖Complex.I‖
    let atlasFee := gaussianProjectionFactor site.atlas site.window site.closed site.inside m
    let cost := atlasFee * (2*(‖Complex.reCLM‖ *
      ((2:ℝ)^m*carrierFee*((2:ℝ)^m*base*(‖pair‖*K)))))
    ∀ b x, x ∈ site.obs b → ∀ l ≤ m, ∀ y w : X₀,
      let error := if (site.chart b).symm x ∈ body then
        Real.sqrt mass*(cost*site.amplitude^2) else 0
      Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart b) y w
        (linearStrain (I:=IM₀) site.σ site.reference (Real.sqrt mass • f)))
        x l site.δ (error*(‖y‖*‖w‖))) := by
  classical
  intro e O G str d₀ χ carrier row geo placed L lifts narrow fine K jets γ base tail bill
    path fixed power carrierFee atlasFee cost
  have issue := broad_signed_terminal site i N z center d pos thin up nearby flight dom
    mk trace f f' mass geo placed L lifts bill
  have ready : ∀ β A B a b, trace β A B a b →
      ∃ src : Fin (ℓ+1+1) → SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ),
        src 0 = 0 ∧ bill (src (Fin.last (ℓ+1))) ∧
        ∀ p : Fin (ℓ+1), ∀ x∈O, ∀ q : (N.row z).ker,
          let y := (d₀:ℝ)⁻¹ • (x-z)
          homogeneousStress N.stress G (fun v => χ p.val v •
            (ordinaryReturnCovectors z d₀ β carrier (A p.val) (B p.val) (a p.val) (b p.val) v).1)
            x (metricKernelProjection (N.metric z) (N.row x) q.val) =
            (carrier x*(src p.castSucc y q-src p.succ y q)).re := by
    intro β A B a b live
    obtain ⟨src,zero,paid,keep,step⟩ := path β A B a b live
    refine ⟨src,zero,paid,?_⟩
    intro p x hx q y
    have edge := step p y q
    have back : z+(d₀:ℝ) • y = x := by
      unfold y
      rw [smul_inv_smul₀ d₀.property.ne',add_comm,sub_add_cancel]
    dsimp only at edge
    rw [back,fixed x hx,broad_signed_gate ℓ z d ρ pos thin src zero keep p x q] at edge
    simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] using congrArg Complex.re edge
  obtain ⟨dst,paid,slot⟩ := issue ready
  have last : ForcingJet m d₀ univ univ (fun x => dst ((d₀:ℝ)⁻¹ • (x-z))) tail := paid
  have endJet := last.increase (broad_visit_decay_of_power par powerPaid fee nf site.amplitude initial
    site.positive site.small start).2
  let C := Real.sqrt mass * (2*(‖Complex.reCLM‖ *
      ((2:ℝ)^m*carrierFee*((2:ℝ)^m*(base*site.amplitude^2)*(‖pair‖*K)))))
  have nn : 0 ≤ base := (broad_visit_decay_of_power par powerPaid fee nf _ initial site.positive site.small start).1
  have kn : 0 ≤ K := jets.budget.2.1
  have cp : 0 ≤ carrierFee := by unfold carrierFee power; positivity
  have cn : 0 ≤ C := by unfold C; positivity
  let δ₀ : Pos₀ := ⟨(d₀:ℝ)^2,sq_pos_of_pos d₀.property⟩
  have each (u v : X₀) : ForcingJet m δ₀ O O
      (quarticPacketComponent e u v
        (linearStrain (I:=IM₀) site.σ site.reference (Real.sqrt mass • f)))
      (C*(‖u‖*‖v‖)) := by
    let t := N.stress.symm (symmetricSquareProduct X₀ u v)
    have size : ‖t‖ ≤ ‖pair‖*(‖u‖*‖v‖) := by
      unfold t
      rw [←same,←mul_assoc]
      exact ((pair u).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (pair.le_opNorm u) (norm_nonneg _))
    have lifted := broad_terminal_lift (mass:=mass) (N.row z).ker isOpen_ball z d₀ narrow
      mk.frequency freq hf t L (fun x hx => (lifts x hx t).1) jets dst endJet
      (quarticPacketComponent e u v
        (linearStrain (I:=IM₀) site.σ site.reference (Real.sqrt mass • f)))
      (fun x hx => slot x hx u v)
    apply lifted.increase
    change Real.sqrt mass * (2*(‖Complex.reCLM‖ *
      ((2:ℝ)^m*carrierFee*((2:ℝ)^m*(base*site.amplitude^2)*(‖t‖*K))))) ≤ _
    calc
      _ ≤ Real.sqrt mass * (2*(‖Complex.reCLM‖ * ((2:ℝ)^m*carrierFee*
          ((2:ℝ)^m*(base*site.amplitude^2)*((‖pair‖*(‖u‖*‖v‖))*K))))) := by gcongr
      _ = _ := by unfold C;ring
  intro b x hx l hl y w error
  have result := broad_observed_strain site i _ smooth body support win O within m δ₀ fine C cn
    each b x hx l hl y w
  have eq : (if (site.chart b).symm x ∈ body then atlasFee*C else 0) = error := by
    unfold error
    split_ifs
    · unfold cost C
      ring
    · rfl
  rw [←eq]
  exact result

#print axioms broad_signed_packet_of_power

/-- The original visit-count interface is a sufficient specialization;
the native schedule can instead pay the exact exponent. -/
theorem broad_signed_packet (par : PhysicalFeedbackParameters n stage)
    (length : broadVisitOrder stage ≤ ℓ+1)
    (fee : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p)
    (initial : ℝ) (start : 0 ≤ initial)
     (site : Site₀) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z center : X₀) (d : Pos₀) {ρ u : ℝ} (pos : 0 < ρ) (thin : ρ ≤ 1) (up : 0 < u)
    (nearby : z ∈ closedBall center (4*u)) (flight : (d:ℝ)*(2/ρ) ≤ u)
    (dom : ball center (8*u) ⊆ N.domain)
    (mk : PolynomialMark (Fin 1) n (criticalDim n)) (trace : BroadTrace n)
    (f f' : M → Y₀) (mass : ℝ)
    (freq : ℝ) (hf : ‖mk.frequency‖ ≤ freq)
    (pair : X₀ →L[ℝ] X₀ →L[ℝ] S)
    (same : ∀ y w, pair y w = N.stress.symm (symmetricSquareProduct X₀ y w))
    (body : Set M) (win : body ⊆ site.window i)
    (within : ∀ p ∈ body, site.chart i p ∈ ball center (8*u))
    (support : tsupport (Real.sqrt mass • f) ⊆ body)
    (smooth : ContMDiff IM₀ IY₀ ∞ (Real.sqrt mass • f))
    {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let e := site.chart i
    let O := ball center (8*u)
    let G := site.reference ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d₀ := registeredPrimaryWidth d
    let χ := historyFineMask ℓ z d ρ
    let carrier := doubleVisitPhase d₀ z mk.frequency
    let row := physicalMaterialShapeRow N.stress site.σ G N.frame str
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d₀ 1 ord
      cG G₀ R₀ R_B F₀ E₀ →
    PlacedReturn (site:=site) (i:=i) N ℓ ρ O z d mk trace f f' →
    ∀ (L : X₀ → S →L[ℝ] S)
      (lifts : ∀ x∈O,∀ t, L x t ∈ (N.row z).ker ∧
        metricKernelProjection (N.metric z) (N.row x) (L x t) =
          metricKernelProjection (N.metric z) (N.row x) t),
    d₀.val ≤ 1 → site.δ ≤ d₀.val^2 →
    ∀ (K : ℝ), ForcingJet m d₀ O O L K →
    let γ := 7*(blockExponent stage/5120)
    let base := registeredFineValues fee 1 par.η γ initial (ℓ+1)
    let tail := registeredFineValues fee site.amplitude par.η γ initial (ℓ+1)
    let bill := fun F : SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ) =>
      ForcingJet m d₀ univ univ (fun x => F ((d₀:ℝ)⁻¹ • (x-z))) tail
    (∀ β A B a b, trace β A B a b →
      let read := fun p =>
        ordinaryReturnCovectors z d₀ β carrier (A p) (B p) (a p) (b p)
      ∃ src : Fin (ℓ+1+1) → SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ),
        src 0 = 0 ∧ bill (src (Fin.last (ℓ+1))) ∧
        (∀ p : Fin (ℓ+1), tsupport (src p.succ : X₀ → (N.row z).ker →L[ℝ] ℂ) ⊆
          (fun y => z+(d₀:ℝ) • y) ⁻¹' tsupport (χ p.val)) ∧
        ∀ p : Fin (ℓ+1), ∀ y : X₀, ∀ q : (N.row z).ker,
          let x := z+(d₀:ℝ) • y
          let κ := metricKernelProjection (N.metric x) (N.row x) q.val
          (homogeneousStress N.stress G (fun v => χ p.val v • (read p.val v).1) x κ : ℂ) +
          Complex.I*(homogeneousStress N.stress G (fun v => χ p.val v • (read p.val v).2) x κ : ℂ) =
            carrier x*((χ p.val x:ℂ)*src p.castSucc y q-src p.succ y q)) →
    (∀ x∈O,N.metric x=N.metric z) →
    let power := (max 1 (2*freq))^m
    let carrierFee := ‖Complex.ofRealCLM‖*power+(2:ℝ)^m*power*‖Complex.I‖
    let atlasFee := gaussianProjectionFactor site.atlas site.window site.closed site.inside m
    let cost := atlasFee * (2*(‖Complex.reCLM‖ *
      ((2:ℝ)^m*carrierFee*((2:ℝ)^m*base*(‖pair‖*K)))))
    ∀ b x, x ∈ site.obs b → ∀ l ≤ m, ∀ y w : X₀,
      let error := if (site.chart b).symm x ∈ body then
        Real.sqrt mass*(cost*site.amplitude^2) else 0
      Nonempty (QuarticComponentJet (quarticPacketComponent (site.chart b) y w
        (linearStrain (I:=IM₀) site.σ site.reference (Real.sqrt mass • f)))
        x l site.δ (error*(‖y‖*‖w‖))) :=
  broad_signed_packet_of_power (m:=m) (ord:=ord) par
    (broad_visit_order_power par length) fee nf initial start site i N z center d
    pos thin up nearby flight dom mk trace f f' mass freq hf pair same body win within support smooth

#print axioms broad_signed_packet

open CriticalEmbedding.SignedPencils.P04 in
private theorem broad_signed_covectors_smooth
    (z : X₀) (d₀ : Pos₀) (phase : X₀ → ℂ) (regPhase : ContDiff ℝ ∞ phase)
    (β : Fin 2 → StrongDual ℝ X₀)
    (A B : SchwartzMap X₀ ℂ) (a b : SchwartzMap X₀ (StrongDual ℝ X₀)) :
    let cov := ordinaryReturnCovectors z d₀ β phase A B a b
    ContDiff ℝ ∞ (fun x => (cov x).1) ∧ ContDiff ℝ ∞ (fun x => (cov x).2) := by
  intro cov
  let offset := fun x : X₀ => (d₀:ℝ)⁻¹ • (x-z)
  have off : ContDiff ℝ ∞ offset := (contDiff_id.sub contDiff_const).const_smul _
  have sA := A.smooth'.comp off
  have sB := B.smooth'.comp off
  have sa := a.smooth'.comp off
  have sb := b.smooth'.comp off
  have re := Complex.reCLM.contDiff.comp regPhase
  have im := Complex.imCLM.contDiff.comp regPhase
  have plus := regPhase.mul (sA.add sB)
  have minus := (regPhase.mul (contDiff_const (c := Complex.I))).mul (sA.sub sB)
  let sharp := (InnerProductSpace.toDual ℝ X₀).symm.toContinuousLinearEquiv.toContinuousLinearMap
  constructor
  · exact ((((Complex.reCLM.contDiff.comp plus).smul contDiff_const).add
      ((Complex.reCLM.contDiff.comp minus).smul contDiff_const)).const_smul (d₀:ℝ)).add
      ((sharp.contDiff.comp ((re.smul sa).sub (im.smul sb))).const_smul ((d₀:ℝ)^2))
  · exact ((((Complex.imCLM.contDiff.comp plus).smul contDiff_const).add
      ((Complex.imCLM.contDiff.comp minus).smul contDiff_const)).const_smul (d₀:ℝ)).add
      ((sharp.contDiff.comp ((re.smul sb).add (im.smul sa))).const_smul ((d₀:ℝ)^2))

private theorem broad_signed_compact_zoom {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (z : X₀) (d₀ : Pos₀) (f : X₀ → V) (smooth : ContDiff ℝ ∞ f)
    (compact : HasCompactSupport f) (K : Set X₀) (closed : IsClosed K) (supp : tsupport f ⊆ K) :
    ∃ g : SchwartzMap X₀ V, (∀ y, g y = f (z+(d₀:ℝ) • y)) ∧
      tsupport (g : X₀ → V) ⊆ (fun y : X₀ => z+(d₀:ℝ) • y) ⁻¹' K := by
  let zoom : X₀ ≃L[ℝ] X₀ :=
    { toLinearEquiv := {
        toFun := fun x => (d₀:ℝ) • x, invFun := fun x => (d₀:ℝ)⁻¹ • x
        left_inv := fun x => by simp [smul_smul,d₀.property.ne']
        right_inv := fun x => by simp [smul_smul,d₀.property.ne']
        map_add' := fun x y => smul_add _ _ _
        map_smul' := fun a x => smul_comm _ _ _ }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let next := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ zoom
    (SchwartzMap.compSubConstCLM ℝ (-z) (compact.toSchwartzMap smooth))
  have atNext (y : X₀) : next y = f (z+(d₀:ℝ) • y) := by
    change f ((d₀:ℝ) • y - -z) = _
    rw [sub_neg_eq_add,add_comm]
  refine ⟨next,atNext,closure_minimal ?_ (closed.preimage (by fun_prop))⟩
  intro y hy
  have mem : z+(d₀:ℝ) • y ∈ Function.support f := by
    intro zero
    exact hy ((atNext y).trans zero)
  exact supp (subset_closure mem)

/-- Compute the outgoing Schwartz source from the actual placed covectors at
one visit. The cutoff and carrier stay inside differentiation. No tail
bound, or equality between independently chosen sources, is used here. -/
theorem broad_signed_cut_step (site : Site₀) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z : X₀) (d₀ : Pos₀) (O : Set X₀) (op : IsOpen O) (inside : O ⊆ N.domain)
    (phase : X₀ → ℂ) (regPhase : ContDiff ℝ ∞ phase) (phaseNe : ∀ x, phase x ≠ 0)
    (β : Fin 2 → StrongDual ℝ X₀)
    (A B : SchwartzMap X₀ ℂ) (a b : SchwartzMap X₀ (StrongDual ℝ X₀))
    (χ : X₀ → ℝ) (regχ : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (cut : tsupport χ ⊆ O)
    (input : SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ)) :
    let G := site.reference ∘ ((site.chart i).symm : X₀ → M)
    let cov := ordinaryReturnCovectors z d₀ β phase A B a b
    ContDiffOn ℝ ∞ G O →
    (∀ x ∈ O, Function.Injective (fderiv ℝ G x)) →
    ∃ next : SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ),
      tsupport (next : X₀ → (N.row z).ker →L[ℝ] ℂ) ⊆
        (fun y : X₀ => z+(d₀:ℝ) • y) ⁻¹' tsupport χ ∧
      ∀ y (q : (N.row z).ker),
        let x := z+(d₀:ℝ) • y
        let κ := metricKernelProjection (N.metric x) (N.row x) q.val
        (homogeneousStress N.stress G (fun v => χ v • (cov v).1) x κ : ℂ) +
          Complex.I*(homogeneousStress N.stress G (fun v => χ v • (cov v).2) x κ : ℂ) =
            phase x*((χ x : ℂ)*input y q-next y q) := by
  intro G cov regular imm
  let K := (N.row z).ker
  let sections := fun x : X₀ =>
    (metricKernelProjection (N.metric x) (N.row x)).comp K.subtypeL
  let offset := fun x : X₀ => (d₀:ℝ)⁻¹ • (x-z)
  let U := fun x : X₀ => χ x • (cov x).1
  let V := fun x : X₀ => χ x • (cov x).2
  let read : (X₀ → X₀) → X₀ → K →L[ℝ] ℂ := fun F x =>
    (Complex.ofRealCLM.comp (homogeneousStress N.stress G F x)).comp (sections x)
  let times : ℂ → (K →L[ℝ] ℂ) → K →L[ℝ] ℂ :=
    fun c L => ((ContinuousLinearMap.mul ℝ ℂ) c).comp L
  let outgoing : X₀ → K →L[ℝ] ℂ := fun x => times (χ x : ℂ) (input (offset x)) -
    times (phase x)⁻¹ (read U x + times Complex.I (read V x))
  have off : ContDiff ℝ ∞ offset := (contDiff_id.sub contDiff_const).const_smul _
  have sc := broad_signed_covectors_smooth z d₀ phase regPhase β A B a b
  have project : ContDiffOn ℝ ∞ sections O := by
    exact ((contDiffOn_metricKernelProjection N.metric N.row N.metricSmooth N.rowSmooth
      N.positive N.onto).mono inside).clm_comp contDiffOn_const
  have readSmooth (F : X₀ → X₀) (sF : ContDiff ℝ ∞ F) :
      ContDiffOn ℝ ∞ (read F) O := by
    let coe := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
    exact (coe.contDiff.comp_contDiffOn
      (homogeneousStress_smooth N.stress G F op regular imm sF.contDiffOn)).clm_comp project
  have regU : ContDiff ℝ ∞ U := regχ.smul sc.1
  have regV : ContDiff ℝ ∞ V := regχ.smul sc.2
  have regInv : ContDiffOn ℝ ∞ (fun x => (phase x)⁻¹) O :=
    regPhase.contDiffOn.inv (fun x _ => phaseNe x)
  have mulSmooth (g : X₀ → ℂ) (L : X₀ → K →L[ℝ] ℂ)
      (cg : ContDiffOn ℝ ∞ g O) (cL : ContDiffOn ℝ ∞ L O) :
      ContDiffOn ℝ ∞ (fun x => times (g x) (L x)) O :=
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn cg).clm_comp cL
  have inp : ContDiffOn ℝ ∞ (fun x => times (χ x : ℂ) (input (offset x))) O :=
    mulSmooth _ _ (Complex.ofRealCLM.contDiff.comp regχ).contDiffOn
      (input.smooth'.comp off).contDiffOn
  have placed : ContDiffOn ℝ ∞
      (fun x => times (phase x)⁻¹ (read U x + times Complex.I (read V x))) O :=
    mulSmooth _ _ regInv ((readSmooth U regU).add
      (mulSmooth _ _ contDiffOn_const (readSmooth V regV)))
  have smooth : ContDiffOn ℝ ∞ outgoing O := inp.sub placed
  have vanishes {x : X₀} (hx : x ∉ tsupport χ) : outgoing x = 0 := by
    have nearχ := notMem_tsupport_iff_eventuallyEq.mp hx
    have kill (w : X₀ → X₀) :
        homogeneousStress N.stress G (fun v => χ v • w v) x = 0 := by
      let F := fun v => χ v • w v
      have germ : F =ᶠ[𝓝 x] fun _ => (0 : X₀) :=
        nearχ.mono (fun v hv => by change χ v = 0 at hv; simp [F,hv])
      have form : packetLeviCivitaForm G F x = 0 := by
        ext u v
        change inner ℝ (fderiv ℝ F x u) v + inner ℝ (fderiv ℝ F x v) u -
          2 * inner ℝ _ (F x) = 0
        rw [germ.fderiv_eq,germ.eq_of_nhds]
        simp
      change homogeneousStress N.stress G F x = 0
      simp [homogeneousStress,form]
    have hz : χ x = 0 := nearχ.eq_of_nhds
    have hU : homogeneousStress N.stress G U x = 0 := kill (fun v => (cov v).1)
    have hV : homogeneousStress N.stress G V x = 0 := kill (fun v => (cov v).2)
    apply ContinuousLinearMap.ext
    intro q
    simp only [outgoing,times,read,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply',
      Complex.ofRealCLM_apply,hz,hU,hV,Complex.ofReal_zero,ContinuousLinearMap.zero_apply,
      zero_mul,mul_zero,add_zero,sub_zero]
  have globally : ContDiff ℝ ∞ outgoing := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact smooth.contDiffAt (op.mem_nhds hx)
    · have hp : x ∉ tsupport χ := fun h => hx (cut h)
      have germ : outgoing =ᶠ[𝓝 x] fun _ => (0 : K →L[ℝ] ℂ) :=
        Filter.Eventually.mono
          (show ∀ᶠ y in 𝓝 x, y ∈ (tsupport χ)ᶜ from (isClosed_tsupport χ).isOpen_compl.mem_nhds hp)
          (fun _ hy => vanishes hy)
      exact contDiffAt_const.congr_of_eventuallyEq germ
  have supp : tsupport outgoing ⊆ tsupport χ :=
    closure_minimal (fun x hx => by by_contra offχ; exact hx (vanishes offχ)) (isClosed_tsupport χ)
  have finite : HasCompactSupport outgoing :=
    compact.of_isClosed_subset (isClosed_tsupport _) supp
  obtain ⟨next,atNext,insideNext⟩ :=
    broad_signed_compact_zoom z d₀ outgoing globally finite (tsupport χ) (isClosed_tsupport χ) supp
  refine ⟨next,insideNext,?_⟩
  intro y q x κ
  have restore : offset x = y := by simp [offset,x,smul_smul,d₀.property.ne']
  rw [atNext]
  let stress : ℂ := (homogeneousStress N.stress G U x κ : ℂ) +
    Complex.I*(homogeneousStress N.stress G V x κ : ℂ)
  let s : ℂ := (χ x : ℂ)*input y q
  have value : outgoing x q = s - (phase x)⁻¹ * stress := by
    simp only [outgoing,times,restore,read,sections,stress,s,κ,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply',Complex.ofRealCLM_apply] <;> rfl
  change stress = phase x*(s-outgoing x q)
  rw [value,show s-(s-(phase x)⁻¹*stress)=(phase x)⁻¹*stress by abel,
    ←mul_assoc,mul_inv_cancel₀ (phaseNe x),one_mul]

#print axioms broad_signed_cut_step

/-- The geometric part of the broad signed return, with exactly the mask,
curvature phase, and both quadratures of the supplied trajectory. The final
seminorm invoice is deliberately separate. -/
theorem broad_signed_cut_path (site : Site₀) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z : X₀) (d : Pos₀) {ρ : ℝ} (pos : 0 < ρ) (thin : ρ ≤ 1)
    (O : Set X₀) (op : IsOpen O) (inside : O ⊆ N.domain)
    (mk : PolynomialMark (Fin 1) n (criticalDim n))
    (β : Fin 2 → StrongDual ℝ X₀)
    (A B : ℕ → SchwartzMap X₀ ℂ) (a b : ℕ → SchwartzMap X₀ (StrongDual ℝ X₀)) :
    let G := site.reference ∘ ((site.chart i).symm : X₀ → M)
    let d₀ := registeredPrimaryWidth d
    let χ := historyFineMask ℓ z d ρ
    let phase := doubleVisitPhase d₀ z mk.frequency
    let read := fun p => ordinaryReturnCovectors z d₀ β phase (A p) (B p) (a p) (b p)
    ContDiffOn ℝ ∞ G O →
    (∀ x ∈ O, Function.Injective (fderiv ℝ G x)) →
    (∀ p, tsupport (χ p) ⊆ O) →
    ∃ src : Fin (ℓ+1+1) → SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ),
      src 0 = 0 ∧
      (∀ p : Fin (ℓ+1), tsupport (src p.succ : X₀ → (N.row z).ker →L[ℝ] ℂ) ⊆
        (fun y => z+(d₀:ℝ) • y) ⁻¹' tsupport (χ p.val)) ∧
      ∀ p : Fin (ℓ+1), ∀ y : X₀, ∀ q : (N.row z).ker,
        let x := z+(d₀:ℝ) • y
        let κ := metricKernelProjection (N.metric x) (N.row x) q.val
        (homogeneousStress N.stress G (fun v => χ p.val v • (read p.val v).1) x κ : ℂ) +
          Complex.I*(homogeneousStress N.stress G (fun v => χ p.val v • (read p.val v).2) x κ : ℂ) =
            phase x*((χ p.val x : ℂ)*src p.castSucc y q-src p.succ y q) := by
  classical
  intro G d₀ χ phase read reg imm held
  have phaseNe (x : X₀) : phase x ≠ 0 := by
    let w := Finsupp.single () (2:ℤ)
    let φ := fun _ : Unit => fun y => mk.frequency (y-z)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    have eq := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp w φ wave) x
    have q : phase x = Complex.exp (Complex.I*(((2:ℝ)*mk.frequency (x-z)/(d₀:ℝ)^2:ℝ):ℂ)) := by
      simpa [phase,doubleVisitPhase,w,φ,wave,materialIntegerPhase,Finsupp.prod] using eq
    rw [q]
    exact Complex.exp_ne_zero _
  have masks := (history_fine_masks n ℓ 0).choose_spec.2
    (fun _ => 0) (fun _ => le_rfl) z d ρ pos thin
  let Xs := SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ)
  have all (p : ℕ) (u : Xs) := broad_signed_cut_step site i N z d₀ O op inside phase
    (history_carrier_smooth d z mk.frequency) phaseNe β (A p) (B p) (a p) (b p) (χ p)
    (masks.2.2.2.1 p) (masks.1 p) (held p) u reg imm
  choose next keep edge using all
  let source : ℕ → Xs := Nat.rec (motive := fun _ => Xs) 0 next
  refine ⟨fun p => source p.val,rfl,?_,?_⟩
  · intro p
    exact keep p.val (source p.val)
  · intro p
    exact edge p.val (source p.val)

#print axioms broad_signed_cut_path

/-- Differentiating the actual visit cutoff spends a single previously
purchased moment of its original profile. The quantitative gain is absent
from the cutoff invoice: it comes from the zero derivative on the core
and the Schwartz bound on the annulus. -/
theorem broad_signed_cutoff_product (par : PhysicalFeedbackParameters n stage)
    (h : ℝ) (hp : 0 < h) (unit : h ≤ 1)
    (J moments : ℕ)
    (paid : 7*(blockExponent stage/5120) ≤ (moments:ℝ)*par.β)
    (z : X₀) (d : Pos₀) (p : ℕ)
    (A : SchwartzMap X₀ ℝ) (charge : ℝ)
    (low : ∀ k ≤ J, SchwartzMap.seminorm ℝ 0 k A ≤ charge)
    (moment : ∀ k ≤ J, SchwartzMap.seminorm ℝ moments k A ≤ charge) :
    let ρ := h^par.β
    let d₀ := registeredPrimaryWidth d
    let χ := historyFineMask ℓ z d ρ p
    let Cχ := (history_fine_masks n ℓ J).choose
    let γ := 7*(blockExponent stage/5120)
    ∀ x : X₀,
      ForcingJet J d₀ univ {x}
        (fun v => (d₀:ℝ) • (A ((d₀:ℝ)⁻¹ • (v-z)) • fderiv ℝ χ v))
        ((2:ℝ)^J*Cχ*(charge*((4:ℝ)^moments*h^γ))) := by
  intro ρ d₀ χ Cχ γ x
  have rp : 0 < ρ := Real.rpow_pos_of_pos hp _
  have ru : ρ ≤ 1 := Real.rpow_le_one hp.le unit par.beta_pos.le
  have invoice := (history_fine_masks n ℓ J).choose_spec
  have nonneg : 0 ≤ Cχ := zero_le_one.trans invoice.1
  have masks := invoice.2 (fun _ => J) (fun _ => le_rfl) z d ρ rp ru
  have base : ForcingJet (J+1) d₀ univ univ χ Cχ := masks.2.2.2.2.1 p univ
  let y := (d₀:ℝ)⁻¹ • (x-z)
  let R := (1/4:ℝ)*ρ⁻¹
  let f := fun v : X₀ => A ((d₀:ℝ)⁻¹ • (v-z))
  have back : z+(d₀:ℝ) • y = x := by
    unfold y
    rw [smul_inv_smul₀ d₀.property.ne',add_comm,sub_add_cancel]
  have cn : 0 ≤ charge := (apply_nonneg _ _).trans (low 0 (Nat.zero_le _))
  have multiply {K L : ℝ} (hf : ForcingJet J d₀ univ {x} f K)
      (hg : ForcingJet J d₀ univ {x} (fderiv ℝ χ) L) :
      ForcingJet J d₀ univ {x} (fun v => (d₀:ℝ) • (f v • fderiv ℝ χ v))
        (abs (d₀:ℝ) * ((2:ℝ)^J*K*L)) :=
    ForcingJet.scale isOpen_univ (subset_univ _) (d₀:ℝ)
      (ForcingJet.product isOpen_univ (subset_univ _) hf hg)
  by_cases hnear : ‖y‖ < R
  · have flat : χ =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      rw [←back]
      exact masks.2.2.2.2.2.2.2.1 p y hnear
    have gradient : ForcingJet J d₀ univ {x} (fderiv ℝ χ) 0 := by
      apply ForcingJet.derivative isOpen_univ base.smooth le_rfl
      intro k hk v hv
      have eq : v = x := Set.mem_singleton_iff.mp hv
      simp only [eq,(flat.iteratedFDeriv ℝ (k+1)).eq_of_nhds,iteratedFDeriv_succ_const,
        Pi.zero_apply,norm_zero,mul_zero,le_refl]
    have initial : ForcingJet J ⟨1,one_pos⟩ univ univ (A : X₀ → ℝ) charge := by
      refine ⟨A.smooth'.contDiffOn,A.smooth'.contDiffOn.of_le (by simp),cn,?_⟩
      intro k hk v hv
      simpa only [one_pow,pow_zero,one_mul] using
        (SchwartzMap.le_seminorm ℝ 0 k A v).trans (low k hk)
    have hA := registered_fine_terminal_shift initial z d₀
    have restricted : ForcingJet J d₀ univ {x} f charge :=
      ⟨hA.smooth,hA.budget.1,cn,fun k hk v _ => hA.budget.2.2 k hk v (mem_univ _)⟩
    apply (multiply restricted gradient).increase
    rw [mul_zero,mul_zero]
    positivity
  · have Rpos : 0 < R := by dsimp [R]; positivity
    have outside (v : X₀) (hv : v ∈ ({x}:Set X₀)) :
        R ≤ ‖(d₀:ℝ)⁻¹ • (v-z)‖ := by
      rw [Set.mem_singleton_iff.mp hv]
      exact le_of_not_gt hnear
    have hA := registered_fine_far_profile (J:=J) (p:=moments) (U:=univ) (Z:={x})
      z d₀ Rpos outside A moment
    have rEq : R⁻¹ = 4*ρ := by
      dsimp only [R]
      field_simp [rp.ne'] <;> ring
    have ratio : charge/R^moments ≤ charge*((4:ℝ)^moments*h^γ) := by
      rw [div_eq_mul_inv,←inv_pow,rEq,mul_pow]
      apply mul_le_mul_of_nonneg_left _ cn
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
      unfold ρ γ
      rw [← Real.rpow_mul_natCast hp.le, mul_comm par.β (moments:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge hp unit paid
    have gradient : ForcingJet J d₀ univ {x} (fderiv ℝ χ) (Cχ/(d₀:ℝ)) := by
      apply ForcingJet.derivative isOpen_univ base.smooth (div_nonneg nonneg d₀.property.le)
      intro k hk v _
      apply (le_div_iff₀ d₀.property).mpr
      have bound := base.budget.2.2 (k+1) (Nat.succ_le_succ hk) v (mem_univ _)
      rw [pow_succ] at bound
      calc
        _ = (d₀:ℝ)^k*(d₀:ℝ)*‖iteratedFDeriv ℝ (k+1) χ v‖ := by ring
        _ ≤ _ := bound
    apply (multiply (hA.increase ratio) gradient).increase
    rw [abs_of_pos d₀.property]
    field_simp [d₀.property.ne'] <;> ring_nf <;> exact le_rfl

#print axioms broad_signed_cutoff_product

end CriticalEmbedding.Feedback.PhysicalBand
end
