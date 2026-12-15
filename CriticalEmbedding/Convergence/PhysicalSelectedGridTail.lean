import CriticalEmbedding.Convergence.PhysicalSelectedReceiverTail
import CriticalEmbedding.Coefficients.NativeOriginalAngularQuadrature
import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass

/-! Sum the acquired aperture error over the actual product labels.
No cardinality of the angular clouds or the physical mesh occurs. -/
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

open MeasureTheory

/-- The probability rule carries a *single* normalization.  Pulling its
nodes to the real angular space does not quotient equal addresses. -/
def meteredAtoms {Θ Ξ V : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : Measure Θ} {φ : Θ → V} {r : ℕ}
    (ν : Measure Ξ) (hm : 0 < ν.real univ) (address : Θ ≃ Ξ)
    (Q : PositiveMomentRule μ φ r) : OriginalAngularAtoms ν where
  count := r
  point := address ∘ Q.node
  weight := fun i ↦ ν.real univ * Q.weight i
  positive i := mul_pos hm (Q.positive i)
  mass := by rw [← Finset.mul_sum, Q.total, mul_one]

/-- The uncorrected angular sum is paid only once.  A joint half-gain
calibration, including arbitrary simultaneous motion of its entries, costs
at most three halves. Neither the gate nor the Jacobian is divided out. -/
theorem metered_angle_total {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {jac gate Λ I a loss : ℝ}
    (jp : 0 ≤ jac) (cap : gate^2 ≤ Λ)
    (intensity bill : Θ → ℝ) (nonneg : ∀ θ, 0 ≤ bill θ)
    (corr : ∀ θ, bill θ ≤ (3/2)*intensity θ)
    (paid : (∑ i, Q.weight i * intensity (Q.point i)) ≤ a^(-loss)*I) :
    (∑ i, |Q.weight i * (jac * (gate^2 * bill (Q.point i)))|) ≤
      jac * (a^(-loss) * ((3/2)*Λ*I)) := by
  have lp := (sq_nonneg gate).trans cap
  calc
    _ ≤ ∑ i, jac * Λ * (3/2) * (Q.weight i * intensity (Q.point i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (Q.positive i).le
        (mul_nonneg jp (mul_nonneg (sq_nonneg gate) (nonneg _))))]
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right cap (nonneg (Q.point i))).trans
           (mul_le_mul_of_nonneg_left (corr _) lp)) jp)
        (Q.positive i).le
      exact h.trans_eq (by ring)
    _ ≤ jac * Λ * (3/2) * (a^(-loss)*I) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left paid (by positivity)
    _ = _ := by ring
#print axioms metered_angle_total

/-- The scalar envelope case charges the true total angular mass, not
the number of selected points. -/
theorem metered_rule_total {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) {jac gate Λ I a loss : ℝ}
    (jp : 0 ≤ jac) (cap : gate^2 ≤ Λ)
    (intensity bill : Θ → ℝ) (nonneg : ∀ θ, 0 ≤ bill θ)
    (corr : ∀ θ, bill θ ≤ (3/2)*intensity θ)
    (price : ∀ θ, intensity θ ≤ a^(-loss)*I) :
    (∑ i, |Q.weight i * (jac * (gate^2 * bill (Q.point i)))|) ≤
      jac * (a^(-loss) * ((3/2)*Λ*(ν.real univ*I))) := by
  apply metered_angle_total Q jp cap intensity bill nonneg corr
  calc
    _ ≤ ∑ i, Q.weight i * (a^(-loss)*I) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (price _) (Q.positive i).le
    _ = _ := by rw [← Finset.sum_mul,Q.mass]; ring
#print axioms metered_rule_total

private theorem weighted_angle {J : Type*} [Fintype J] {O : Set X} (op : IsOpen O)
    {x : X} (hx : x ∈ O) {w : Pos} {m : ℕ} (read : J → X → ℝ) (mass : J → ℝ)
    {a loss jac C₀ P S₀ : ℝ} (pos : 0 < a) (small : a ≤ 1) (ls : loss ≤ 1/40)
    (jp : 0 ≤ jac) (cp : 0 ≤ C₀) (pp : 0 ≤ P) (sp : 0 ≤ S₀)
    (total : (∑ i, |mass i|) ≤ jac*(a^(-loss)*S₀))
    (part : ∀ i, ForcingJet m w O {x} (read i)
      (|mass i| * C₀ * a^(1/8+1/40:ℝ) * P)) :
    ForcingJet m w O {x} (fun z => ∑ i, read i z) (C₀*S₀*a^(1/8:ℝ)*(jac*P)) := by
  have power : a^(-loss)*a^(1/8+1/40:ℝ) ≤ a^(1/8:ℝ) := by
    rw [← Real.rpow_add pos]
    exact Real.rpow_le_rpow_of_exponent_ge pos small (by linarith)
  have all := ForcingJet.sum op (singleton_subset_iff.mpr hx) Finset.univ read
    (fun i => |mass i| * C₀ * a^(1/8+1/40:ℝ) * P) (fun i _ => part i)
  refine all.increase ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  calc
    _ ≤ jac*(a^(-loss)*S₀)*C₀*a^(1/8+1/40:ℝ)*P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right total cp) (Real.rpow_nonneg pos.le _)) pp
    _ = C₀*S₀*(a^(-loss)*a^(1/8+1/40:ℝ))*(jac*P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power
      (mul_nonneg cp sp)) (mul_nonneg jp pp)

/-- Both sums are over the actual register, including repeated angular nodes.
An empty cloud contributes zero. The loss is permitted at the *joint*
angular budget, not rebilled for every node. -/
theorem sampled_grid_cost {rate : ℝ} (hr : 0 < rate) (n : ℕ) :
    ∃ lattice > (0:ℝ),
    ∀ {I : Type*} [Fintype I] {O : Set (CriticalEmbedding.E n)} {m : ℕ}
      (A : Set (CriticalEmbedding.E n)) (ca : IsCompact A)
      (step d w : Pos) (fine : (step:ℝ) ≤ d)
      (r : ℕ) (e : I ≃ Fin r × ↥(physicalLatticeSites A ca step))
      (count : I → ℕ) (read : ∀ t, Fin (count t) → CriticalEmbedding.E n → ℝ)
      (mass : ∀ t, Fin (count t) → ℝ)
      (x : CriticalEmbedding.E n) (op : IsOpen O) (hx : x ∈ O)
      {a loss C₀ S₀ : ℝ}, 0 < a → a ≤ 1 → loss ≤ 1/40 → 0 ≤ C₀ → 0 ≤ S₀ →
    let jac := ((step:ℝ)/(d:ℝ))^n
    let c := fun t => physicalLatticeSite (step:ℝ) (e t).2.val
    (∀ t, (∑ i, |mass t i|) ≤ jac*(a^(-loss)*S₀)) →
    (∀ t i, ForcingJet m w O {x} (read t i)
      (|mass t i| * C₀ * a^(1/8+1/40:ℝ) * Real.exp (-rate*‖primaryOffset (c t) d x‖^2))) →
    ForcingJet m w O {x} (fun z => ∑ t, ∑ i, read t i z)
      ((r:ℝ)*S₀*(C₀*lattice)*a^(1/8:ℝ)) := by
  obtain ⟨lattice,positive,paid⟩ := exists_original_physical_gaussian_lattice_mass n rate hr
  refine ⟨lattice,positive,?_⟩
  intro I _ O m A ca step d w fine r e count read mass x op hx a loss C₀ S₀
    pos small ls cp sp jac c total part
  let sites := physicalLatticeSites A ca step
  let phi := fun j : Fin n → ℤ =>
    Real.exp (-rate*‖siteOffset d x (physicalLatticeSite (step:ℝ) j)‖^2)
  have jp : 0 ≤ jac := (pow_pos (div_pos step.property d.property) n).le
  let fee := C₀*S₀*a^(1/8:ℝ)
  have fp : 0 ≤ fee := mul_nonneg (mul_nonneg cp sp) (Real.rpow_nonneg pos.le _)
  let price := fun q : Fin r × ↥sites => fee*(jac*phi q.2.val)
  have per (t : I) : ForcingJet m w O {x} (fun z => ∑ i, read t i z) (price (e t)) :=
    weighted_angle op hx (read t) (mass t) pos small ls jp cp (Real.exp_pos _).le sp
      (total t) (part t)
  refine (ForcingJet.sum op (singleton_subset_iff.mpr hx) Finset.univ
    (fun t z => ∑ i, read t i z) (fun t => price (e t)) (fun t _ => per t)).increase ?_
  have spatial : jac*(∑ j ∈ sites, phi j) ≤ lattice := paid A ca step d x d.property fine
  calc
    _ = ∑ q, price q := e.sum_comp _
    _ = (r:ℝ)*fee*(jac*∑ j ∈ sites, phi j) := by
      rw [Fintype.sum_prod_type]
      simp only [price,Finset.sum_coe_sort,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ (r:ℝ)*fee*lattice := mul_le_mul_of_nonneg_left spatial
      (mul_nonneg (Nat.cast_nonneg _) fp)
    _ = _ := by dsimp only [fee]; ring
#print axioms sampled_grid_cost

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

/-- The literal original angular atoms on each spatial lattice point.
The grid Jacobian is counted exactly once inside the selected mass. We
retain both the charged physical mean and the matching uncut ratio
receiver, not merely a bound on a detached family of error columns. -/
theorem actual_grid_tail (sub : c.domain ⊆ N.domain)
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
    ∃ C₁ ≥ (0:ℝ), ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
      {Θ I : Type*} [MeasurableSpace Θ] [Fintype I] {ν : Measure Θ}
      (A : Set X) (ca : IsCompact A) (step d w : Pos)
      (r : ℕ) (idx : I ≃ Fin r × ↥(physicalLatticeSites A ca step))
      (owner : OpenPartialHomeomorph M X) (atoms : I → OriginalAngularAtoms ν)
      (menu : I → Θ → FixedGaussianMaterial site) (gate : I → ℝ) (intensity : I → Θ → ℝ)
      (q : I → Θ → Z)
      (inK : ∀ t y, q t y ∈ K) (hi : ∀ t y, 0 ≤ intensity t y)
      (x : X) (amb : Module.Basis ι₀ ℝ S) (a₁ a₂ : Fin n) (loss S₀ : ℝ),
    let a := site.amplitude
    let e := blockExponent stage
    let ρ := 2*Real.sqrt (a^par.β)
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let jac := ((step:ℝ)/(d:ℝ))^n
    let location := fun t => physicalLatticeSite (step:ℝ) (idx t).2.val
    let mass := fun t (i : Fin (atoms t).count) =>
      (atoms t).weight i * (jac * ((gate t)^2 * intensity t ((atoms t).point i)))
    let V := fun t => freshRadialSelected (freshRadialPhysical (menu t) (gate t))
      jac (gate t) (intensity t) (atoms t).point (atoms t).weight
    let O := N.domain ∩ owner.target
    let fs := (T.bufferedRows basis probe cols s).map (fun f z => f (z,(w:ℝ)))
    let E₁ := ratioReceiverEnergy amb N.stress σ G N.frame str T.hessian T.frequency fs
      (fun _ => (w:ℝ)) (fun _ => 1) (3*s) a₁ a₂
    let unitVec := EuclideanSpace.basisFun (Fin n) ℝ
    (step:ℝ) ≤ d → (w:ℝ) ≤ 1 → x ∈ U → x ∈ owner.target → a^par.β ≤ 1/36 →
    (d:ℝ) = Real.sqrt (a^(e+2*fourthExitSlope stage)) → loss ≤ 1/40 → 0 ≤ S₀ →
    (∀ t, (∑ i, |mass t i|) ≤ jac*(a^(-loss)*S₀)) →
    (∀ t y,
      let B := menu t y
      let mark := q t y
      let hd := W.inside (ki (inK t y))
      let p := T.sample mark hd
      let vs := T.history basis probe cols s mark hd
      let R := fun im ↦ reconstructedPosition N.stress σ G
        (physicalCutChannel χ (T.hessian mark) p.2.2.1 p.2.2.2.2.1 (T.frequency mark)
          (T.center mark) B.width (3*ρ) vs im) N.frame str
      B.chart = owner ∧ B.width = d ∧ B.center = location t ∧ T.center mark = location t ∧
      B.frequency = T.frequency mark ∧ B.nativeReal = R false ∧ B.nativeImag = R true) →
    ForcingJet m w O {x} (fun z => ∑ t, ∑ i,
      gain * ((V t).chartMean owner i z (unitVec a₁) (unitVec a₂) -
        mass t i * E₁ ((((d:ℝ)/(w:ℝ),q t ((atoms t).point i)),z),primaryOffset (location t) d z)))
      ((r:ℝ)*S₀*C₁*a^(1/8:ℝ)) := by
  intro G str
  obtain ⟨rate,hr,cost,hc,paid⟩ := actual_receiver_tail W (ι₀:=ι₀) (L:=L) sub balance source imm
    χ supp reg K ck ki avoid U cu inside m oneχ par
  obtain ⟨lattice,lp,total⟩ := sampled_grid_cost hr n
  refine ⟨cost*lattice,mul_nonneg hc lp.le,?_⟩
  intro site Θ I _ _ ν A ca step d w r idx owner atoms menu gate intensity q inK hi x amb a₁ a₂
    loss S₀ a e ρ gain jac location mass V O fs E₁ unitVec fine small hx obs thin dim ls sp joint names
  let read := fun t (i : Fin (atoms t).count) z =>
    gain * ((V t).chartMean owner i z (unitVec a₁) (unitVec a₂) -
      mass t i * E₁ ((((d:ℝ)/(w:ℝ),q t ((atoms t).point i)),z),primaryOffset (location t) d z))
  have op : IsOpen O := N.openDomain.inter owner.open_target
  have atx : x ∈ O := ⟨inside hx,obs⟩
  have nonneg : 0 ≤ jac := (pow_pos (div_pos step.property d.property) n).le
  refine total A ca step d w fine r idx (fun t => (atoms t).count) read mass x op atx
    site.positive site.small ls hc sp joint ?_
  intro t i
  let y := (atoms t).point i
  let B := menu t y
  obtain ⟨chartEq,width,center,loc,freq,re,im⟩ := names t y
  have hit : x ∈ B.chart.target := by rw [show B.chart = owner from chartEq]; exact obs
  have wide : (B.width:ℝ) = Real.sqrt (a^(e+2*fourthExitSlope stage)) :=
    (congrArg Subtype.val width).trans dim
  have original := paid (q t y) (inK t y) (menu t) jac (gate t) (intensity t)
    (atoms t).point (atoms t).weight nonneg (hi t) (fun u => ((atoms t).positive u).le)
    i w x amb a₁ a₂ small hx hit thin wide (center.trans loc.symm) freq re im
  change ForcingJet m w (N.domain ∩ B.chart.target) {x}
    (fun z => gain * ((V t).chartMean B.chart i z (unitVec a₁) (unitVec a₂) -
      mass t i * E₁ ((((B.width:ℝ)/(w:ℝ),q t y),z),primaryOffset (T.center (q t y)) B.width z)))
    (|mass t i| *cost*a^(1/8+1/40:ℝ)*Real.exp (-rate*‖primaryOffset (T.center (q t y)) B.width x‖^2)) at original
  rw [show B.chart = owner from chartEq,show B.width = d from width,loc] at original
  exact original
#print axioms actual_grid_tail

end FreshRadialWindow
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
