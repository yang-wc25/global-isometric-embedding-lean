import CriticalEmbedding.Convergence.PhysicalSelectedThermalVelocities

/-! The matching uncut observer at each fixed positive material width.
The angular draw, packet, signed site and column history are unchanged.
The receiver has weight one; the occurrence mass is applied once outside. -/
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
set_option Elab.async false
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


variable [FiniteDimensional ℝ Z] {ι₀ : Type*} [Fintype ι₀]

/-- This is the literal zero aperture of the actual history, not a second
sample. Smoothness at the fixed material buffer follows by restriction
of the same global list; the grading follows from the original recursion. -/
theorem buffered_zero_gate (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n)
    {α : ℝ} (source : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) N.domain)
    (imm : ∀ y ∈ N.domain,Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) y))
    (χ : X → ℝ) (unitχ : χ 0 = 1)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (avoid : ∀ q ∈ K, T.Divisors basis s q)
    (amb : Module.Basis ι₀ ℝ S)
    (q : Z) (hq : q ∈ K) (b d : Pos) (a l : Fin n) :
    let G := F ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ M₀
    let p := T.sample q (W.inside (ki hq))
    let vs := T.history basis probe cols s q (W.inside (ki hq))
    let R := fun im ↦ reconstructedPosition N.stress σ G
      (physicalCutChannel χ (T.hessian q) p.2.2.1 p.2.2.2.2.1 (T.frequency q)
        (T.center q) d 0 vs im) N.frame str
    let fs := (T.bufferedRows basis probe cols s).map (fun f z => f (z,(b:ℝ)))
    let E₁ := ratioReceiverEnergy amb N.stress σ G N.frame str T.hessian T.frequency fs
      (fun _ => (b:ℝ)) (fun _ => 1) (3*s) a l
    let unitVec := EuclideanSpace.basisFun (Fin n) ℝ
    ∀ x ∈ N.domain, E₁ ((((d:ℝ)/(b:ℝ),q),x),primaryOffset (T.center q) d x) =
      radialGram R (unitVec a) (unitVec l) x := by
  intro G str p vs R fs E₁ unitVec
  have hG : ContDiffOn ℝ ∞ G N.domain := fun y hy => (source.regular y hy).contDiffWithinAt
  have normal (x : X) (hx : x ∈ N.domain) (v : M₀) :
      N.frame x (str x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ := N.normal x hx v
  obtain ⟨O,margin,positive,op,ko,ow,collar⟩ := T.exists_divisor_collar basis sub W.parameters K
    W.openParameters W.inside ck ki s avoid
  have nonzero (v) (hv : v ∈ O) : T.Divisors basis s v := by
    intro i hi j hj
    exact abs_pos.mp (positive.trans (collar v hv i hi j hj))
  have sm := T.bufferedRows_smooth basis probe cols sub hG imm O W.observers op W.openObservers
    (ow.trans W.inside) (fun v hv => W.centers (ow hv)) (fun v hv => W.rays v (ow hv))
    (fun v hv => W.det v (ow hv)) s nonzero
  have sf (f) (hf : f ∈ fs) : SmoothColumnOn O f := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    intro i r
    exact (sm g hg i r).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun v hv => ⟨hv,mem_univ _⟩)
  have history := T.history_equations basis probe cols sub balance s q (W.inside (ki hq))
    (avoid q hq) (W.inverse_image q (ki hq))
  have graded : ∀ u : Fin vs.length, ∀ j, (vs.get u j).totalDegree ≤ 3*s :=
    receiver_transport_cap vs history.2.1 s history.1.le
  have same : fs.map (fun f => f q) = normalizeHistory ((b:ℝ):ℂ) vs := by
    dsimp only [fs]
    rw [List.map_map]
    exact T.bufferedRows_read basis probe cols s q (W.inside (ki hq)) b
  let v := pulledPrimary (T.hessian q) p.2.2.1 p.2.2.2.2.1 (T.frequency q) (T.center q) d vs
  let realField := fun im ↦ reconstructedPosition N.stress σ G (covectorChannel im v) N.frame str
  have sameField : R = realField := by
    have h (im : Bool) : physicalCutChannel χ (T.hessian q) p.2.2.1 p.2.2.2.2.1
        (T.frequency q) (T.center q) d 0 vs im = covectorChannel im v := by
      funext z
      change χ ((0:ℝ) • primaryOffset (T.center q) d z) • covectorChannel im v z = _
      rw [zero_smul,unitχ,one_smul]
    funext im
    dsimp only [R,realField]
    rw [h]
  intro x hx
  have exactGram := same_material_receiver_hermitian amb N.stress σ α G N.frame str T.hessian
    T.frequency fs (fun _ => (b:ℝ)) (fun _ => 1) (3*s) O N.domain op N.openDomain
    source imm N.frameSmooth contDiffOn_const normal
    (fun u v => (T.hessian_smooth u v).mono (ow.trans W.inside))
    (T.frequency_smooth.mono (ow.trans W.inside))
    (fun z hz => (T.sample z (W.inside (ow hz))).2.2.1)
    (fun z hz => (T.sample z (W.inside (ow hz))).2.2.2.2.1)
    contDiffOn_const sf q (ko hq) (T.center q) x hx ((d:ℝ)/(b:ℝ))
    (div_pos d.property b.property) b.property vs same graded a l
  dsimp only at exactGram
  rw [div_mul_cancel₀ _ b.property.ne',one_mul] at exactGram
  rw [sameField]
  exact exactGram

#print axioms buffered_zero_gate

/-- No profile is recharged: the observer amplitude is the fixed-buffer
restriction, the ratio is d/w, and the outer gain appears once. -/
theorem actual_receiver_tail (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n)
    {α : ℝ} (source : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) N.domain)
    (imm : ∀ y ∈ N.domain,Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) y))
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (avoid : ∀ q ∈ K, T.Divisors basis s q)
    (U : Set X) (cu : IsCompact U) (inside : U ⊆ N.domain) (m : ℕ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    let G := F ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ M₀
    ∃ rate > (0:ℝ), ∃ cost ≥ (0:ℝ), ∀ q, ∀ hq : q ∈ K,
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {Θ J : Type*}
      (menu : Θ → FixedGaussianMaterial site)
      (jac gate : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
      (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ i, 0 ≤ weight i)
      (i : J) (w : Pos) (x : X) (amb : Module.Basis ι₀ ℝ S) (a₁ a₂ : Fin n),
    let B := menu (pick i)
    let a := site.amplitude
    let e := blockExponent stage
    let d := B.width
    let ρ := 2*Real.sqrt (a^par.β)
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let p := T.sample q (W.inside (ki hq))
    let vs := T.history basis probe cols s q (W.inside (ki hq))
    let R := fun t im ↦ reconstructedPosition N.stress σ G
      (physicalCutChannel χ (T.hessian q) p.2.2.1 p.2.2.2.2.1 (T.frequency q)
        (T.center q) d t vs im) N.frame str
    let mass := weight i * (jac * (gate^2 * intensity (pick i)))
    let V := freshRadialSelected (freshRadialPhysical menu gate) jac gate intensity pick weight
    let O := N.domain ∩ B.chart.target
    let fs := (T.bufferedRows basis probe cols s).map (fun f z => f (z,(w:ℝ)))
    let E₁ := ratioReceiverEnergy amb N.stress σ G N.frame str T.hessian T.frequency fs
      (fun _ => (w:ℝ)) (fun _ => 1) (3*s) a₁ a₂
    let unitVec := EuclideanSpace.basisFun (Fin n) ℝ
    (w:ℝ) ≤ 1 → x ∈ U → x ∈ B.chart.target → a^par.β ≤ 1/36 →
    (d:ℝ) = Real.sqrt (a^(e+2*fourthExitSlope stage)) →
    B.center = T.center q → B.frequency = T.frequency q →
    B.nativeReal = R (3*ρ) false → B.nativeImag = R (3*ρ) true →
    ForcingJet m w O {x} (fun z ↦ gain *
      (V.chartMean B.chart i z (unitVec a₁) (unitVec a₂) -
        mass * E₁ ((((d:ℝ)/(w:ℝ),q),z),primaryOffset (T.center q) d z)))
      (|mass| *cost*a^(1/8+1/40:ℝ)*Real.exp (-rate*‖primaryOffset (T.center q) d x‖^2)) := by
  intro G str
  obtain ⟨rate,hr,cost,hc,paid⟩ := actual_thermal_tail W (L:=L) sub balance source imm χ supp reg K ck ki
    avoid U cu inside m oneχ par
  refine ⟨rate,hr,cost,hc,?_⟩
  intro q hq site Θ J menu jac gate intensity pick weight hj hi hw i w x amb a₁ a₂ B a e d ρ gain
    p vs R mass V O fs E₁ unitVec ws hx obs thin dim center freq re im
  have raw := paid q hq menu jac gate intensity pick weight hj hi hw i w x (unitVec a₁) (unitVec a₂)
    ws hx obs thin dim center freq re im
  have fixed := buffered_zero_gate W sub balance source imm χ (oneχ 0 (by simp))
    K ck ki avoid amb q hq w d a₁ a₂
  have op : IsOpen O := N.openDomain.inter B.chart.open_target
  have atx : x ∈ O := ⟨inside hx,obs⟩
  have h₁ : ‖unitVec a₁‖ = 1 := unitVec.orthonormal.1 a₁
  have h₂ : ‖unitVec a₂‖ = 1 := unitVec.orthonormal.1 a₂
  rw [h₁,h₂,mul_one,mul_one] at raw
  refine ForcingJet.congr op (singleton_subset_iff.mpr atx) raw ?_
  intro z hz
  change gain * (V.chartMean B.chart i z (unitVec a₁) (unitVec a₂) -
    mass * E₁ ((((d:ℝ)/(w:ℝ),q),z),primaryOffset (T.center q) d z)) =
      gain * (V.chartMean B.chart i z (unitVec a₁) (unitVec a₂) -
        mass * radialGram (R 0) (unitVec a₁) (unitVec a₂) z)
  have same : E₁ ((((d:ℝ)/(w:ℝ),q),z),primaryOffset (T.center q) d z) =
      radialGram (R 0) (unitVec a₁) (unitVec a₂) z := fixed z hz.1
  rw [same]
#print axioms actual_receiver_tail

end FreshRadialWindow
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
