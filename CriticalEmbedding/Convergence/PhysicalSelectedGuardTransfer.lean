import CriticalEmbedding.Convergence.PhysicalSelectedGridTail
import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps
import CriticalEmbedding.Coefficients.NativeOriginalAngularQuadrature
import CriticalEmbedding.Convergence.Smoothing.PhysicalLatticeMass

/-! The gate correction on the same uncut receiver. The extra derivative
order is paid on the partition alone; the history order is unchanged. -/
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


open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation

/-- The order used only on the amplitude. -/
def guardDepth (n stage m : ℕ) : ℕ :=
  (nativeGridFeedbackDepth n stage - 520 + 1) + 8194*m

/-- The same original atlas, transition budget and overlap used to price
the amplitude also buy the global zero extension. This choice precedes
the grid, angles, widths, and centers. -/
theorem guard_mask_price [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,X) M]
    (stage m cap : ℕ) (A : ℝ) (oneA : 1 ≤ A) :
    let J := guardDepth n stage m
    ∃ C > (0:ℝ), ∀ {I : Type*} [Fintype I]
      (charts : I → OpenPartialHomeomorph M X),
      (∀ i, charts i ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) →
      ∀ (centers : I → X) (w : Pos), (w:ℝ) ≤ 1 →
      (∀ i, closedBall (centers i) (4*(w:ℝ)) ⊆ (charts i).target) →
      let bump := fun i => materialPhysicalBump (charts i) (centers i) w
      (∀ p : M, ∃ i, bump i p = 1) →
      (∀ p : M, (Finset.univ.filter (fun i : I => p ∈ tsupport (bump i))).card ≤ cap) →
      ∀ P : SmoothPartitionOfUnity I 𝓘(ℝ,X) M (univ : Set M),
      (∀ i p, materialSquareAmplitude P i p = bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹) →
      ∀ i : I, ∀ Z : Set X, Z ⊆ (charts i).target →
      tsupport (materialChartPart (charts i) (materialSquareAmplitude P i)) ⊆ Z →
      tsupport (materialSquareAmplitude P i) ⊆ (charts i).source →
      (∀ k y, y ∈ Z → (charts i).symm y ∈ tsupport (bump k) → ∀ l, 1 ≤ l → l ≤ J →
        ‖iteratedFDeriv ℝ l ((charts k : M → X) ∘ (charts i).symm) y‖ ≤ A^l) →
      ForcingJet J w univ univ (materialChartPart (charts i) (materialSquareAmplitude P i)) C := by
  intro J
  obtain ⟨C,hC,quote⟩ := quantitative_material_amplitude_observer_prices
    (n:=n) (M:=M) J cap A oneA
  refine ⟨C,hC,?_⟩
  intro I _ charts he centers w ws inner bump cover overlap P val i Z observed zone src changes
  have paid := quote charts he centers w ws inner cover overlap P val (charts i) (he i)
    Z observed changes i
  let e := charts i
  let f := materialSquareAmplitude P i
  let a := materialChartPart e f
  have regular : ContDiff ℝ ∞ a :=
    (materialChartPart_regular e (he i) f (materialSquareAmplitude_contMDiff P i) src).1
  refine ⟨regular.contDiffOn,regular.contDiffOn.of_le (by simp),hC.le,?_⟩
  intro k hk y _
  by_cases live : y ∈ tsupport a
  · have atChart : y ∈ e.target := observed (zone live)
    have same : a =ᶠ[𝓝 y] f ∘ (e.symm : X → M) :=
      Filter.mem_of_superset (e.open_target.mem_nhds atChart) (fun _ hz => materialChartPart_on_target e _ hz)
    rw [((same.iteratedFDeriv ℝ k).eq_of_nhds)]
    exact paid.2 k hk y (zone live)
  · have off : a =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp live
    rw [(off.iteratedFDeriv ℝ k).eq_of_nhds]
    have vanishes := (ForcingJet.zero (n:=n) (V:=ℝ) (N:=J) (ell:=w)
      (U:=(univ:Set X)) (Z:=univ)).budget.2.2 k hk y (mem_univ _)
    exact vanishes.trans hC.le
#print axioms guard_mask_price

/-- Exact cost conversion: 8194 additional derivatives per observer
order suffice because σ=e/8192, d/w=a^σ and d²=a^(e+2σ). -/
theorem guard_width_power {a : ℝ} (ap : 0 < a) (stage m : ℕ) :
    let e := blockExponent stage
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e+2*fourthExitSlope stage))
    (d/w)^(8194*m) = (d^2)^m := by
  intro e w d
  have ratio : d/w = a^(fourthExitSlope stage) := by
    dsimp only [d,w]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ap.le,← Real.rpow_mul ap.le,
      ← Real.rpow_sub ap]
    congr 1
    ring
  have clock : d^2 = a^(e+2*fourthExitSlope stage) := Real.sq_sqrt (Real.rpow_nonneg ap.le _)
  rw [pow_mul,ratio,clock,← Real.rpow_natCast (a^fourthExitSlope stage) 8194,← Real.rpow_mul ap.le]
  have ex : fourthExitSlope stage * ((8194:ℕ):ℝ) = e+2*fourthExitSlope stage := by
    dsimp only [e,fourthExitSlope]; norm_num <;> ring
  rw [ex]
#print axioms guard_width_power

theorem guard_shift {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {a : ℝ} (ap : 0 < a) (small : a ≤ 1) (thin : a^par.β ≤ 1/4)
    (m : ℕ) (mask : X → ℝ) (c : X) (A : ℝ) :
    let e := blockExponent stage
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)⟩
    let d := Real.sqrt (a^(e+2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^par.β)
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let guard₀ := freshRadialCenter mask c (d*(2/ρ))
    ForcingJet (guardDepth n stage m) w univ univ mask A →
      guard₀^2 ≤ A^2 ∧ 0 ≤ mask c ^ 2 - guard₀^2 ∧
      gain * (mask c ^ 2 - guard₀^2) ≤ (d^2)^m*(a^(1/8+1/40:ℝ)*A^2) := by
  intro e w d ρ gain guard₀ jets
  let N := nativeGridFeedbackDepth n stage - 520 + 1
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have rp : 0 < ρ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _))
  have gp : 0 ≤ gain := mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg ap.le _) _)
    (Real.rpow_nonneg ap.le _)
  have loss := freshRadialCenter_loss jets
    (show 0 ≤ d*(2/ρ) from mul_nonneg dp.le (div_nonneg (by norm_num) rp.le)) c
  have size : |mask c| ≤ A := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      jets.budget.2.2 0 (Nat.zero_le _) c (mem_univ _)
  have gate : guard₀^2 ≤ A^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (loss.1.trans size) _
  have cut : (d*(2/ρ)/(w:ℝ))^2 ≤ d/(w:ℝ) :=
    (freshRadialCenter_fourth_scale par ap small thin).2.2
  have paid : gain * (d/(w:ℝ))^N ≤ a^(1/8+1/40:ℝ) :=
    fourthExitSlope_zero_price n stage ap small
  have clock : (d/(w:ℝ))^(8194*m) = (d^2)^m := guard_width_power ap stage m
  refine ⟨gate,loss.2.1,?_⟩
  let j := guardDepth n stage m
  calc
    _ ≤ gain * (((d*(2/ρ)/(w:ℝ))^j * A)^2) := mul_le_mul_of_nonneg_left loss.2.2 gp
    _ = gain * ((d*(2/ρ)/(w:ℝ))^2)^j * A^2 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm j 2,pow_mul,← mul_assoc gain]
    _ ≤ gain * (d/(w:ℝ))^j * A^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) cut j) gp) (sq_nonneg _)
    _ = (d^2)^m*((gain*(d/(w:ℝ))^N)*A^2) := by
      rw [show j = N + 8194*m by rfl,pow_add,clock]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right paid (sq_nonneg _))
        (pow_nonneg (sq_nonneg _) _)
#print axioms guard_shift

private theorem guard_gram {m : ℕ} {ell : Pos} {O : Set X} {x : X}
    (op : IsOpen O) (hit : x ∈ O) {C : ℝ} {R : Bool → X → Y} {u v : X}
    (jets : ∀ im : Bool, ∀ w : X,
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (R im) z w) (C*‖w‖)) :
    ForcingJet m ell O {x} (radialGram R u v) (2^m*(C:ℝ)^2*‖u‖ * ‖v‖) := by
  have inside : {x} ⊆ O := singleton_subset_iff.mpr hit
  let dot : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have short : ‖dot‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun g => norm_inner_le_norm f g)
  have cost (im : Bool) := ForcingJet.bilinear op inside dot short (jets im u) (jets im v)
  have raw := ForcingJet.scale op inside (1/2:ℝ) (ForcingJet.add op inside (cost false) (cost true))
  exact raw.increase (le_of_eq (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring))


private theorem transfer_guard_one {m : ℕ} {w ell : Pos} (small : (w:ℝ) ≤ 1)
    (e1 : (ell:ℝ) ≤ 1) {O : Set X} {x : X} (op : IsOpen O) (hx : x ∈ O)
    (G : X → ℝ) (gain mass plain clipped fee factor : ℝ)
    (nonneg : 0 ≤ gain*(plain^2-clipped^2)) (fp : 0 ≤ factor)
    (prepaid : gain*(plain^2-clipped^2) ≤ (ell:ℝ)^m*factor)
    (priced : ForcingJet m ell O {x} G fee) :
    ForcingJet m w O {x} (fun y => gain * (mass*plain^2*G y - mass*clipped^2*G y))
      (|mass| * factor*fee) := by
  let coeff := mass * (gain*(plain^2-clipped^2))
  let f := fun y => gain * (mass*plain^2*G y - mass*clipped^2*G y)
  have sub := singleton_subset_iff.mpr hx
  have jet : ForcingJet m ell O {x} f (|coeff| * fee) := by
    apply ForcingJet.congr op sub (ForcingJet.scale op sub coeff priced)
    intro z _
    change gain*(mass*plain^2*G z - mass*clipped^2*G z) = coeff*G z
    dsimp only [coeff]; ring
  have feePos := priced.budget.2.1
  refine ⟨jet.smooth,jet.budget.1,by positivity,?_⟩
  intro i hi z hz
  apply le_of_mul_le_mul_left _ (pow_pos ell.property m)
  calc
    _ ≤ (ell:ℝ)^i*‖iteratedFDeriv ℝ i f z‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (pow_nonneg ell.property.le m)
        (pow_le_one₀ w.property.le small)).trans
        (pow_le_pow_of_le_one ell.property.le e1 hi)) (norm_nonneg _)
    _ ≤ |coeff| * fee := jet.budget.2.2 i hi z hz
    _ ≤ |mass| * ((ell:ℝ)^m*factor) * fee := by
      rw [show |coeff| = |mass| * (gain*(plain^2-clipped^2)) by
        dsimp only [coeff]; rw [abs_mul,abs_of_nonneg nonneg]]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prepaid (abs_nonneg _)) feePos
    _ = _ := by ring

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


/-- The complete two-slot, zero-aperture energy at the actual buffer.
The two occurrence weights are not incorporated here. -/
theorem actual_zero_price (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n)
    {α : ℝ} (source : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) N.domain)
    (imm : ∀ y ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) y))
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (avoid : ∀ q ∈ K, T.Divisors basis s q)
    (U : Set X) (cu : IsCompact U) (inside : U ⊆ N.domain) (m : ℕ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) :
    let G := F ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ M₀
    ∃ rate > (0:ℝ), ∃ cost ≥ (0:ℝ), ∀ q ∈ K,
      ∀ (d w ell : Pos) (amb : Module.Basis ι₀ ℝ S) (a₁ a₂ : Fin n),
      let fs := (T.bufferedRows basis probe cols s).map (fun f z => f (z,(w:ℝ)))
      let E₁ := ratioReceiverEnergy amb N.stress σ G N.frame str T.hessian T.frequency fs
        (fun _ => (w:ℝ)) (fun _ => 1) (3*s) a₁ a₂
      (d:ℝ) ≤ 1 → (ell:ℝ) = (d:ℝ)^2 → ∀ x ∈ U,
      ForcingJet m ell N.domain {x} (fun z ↦ E₁ ((((d:ℝ)/(w:ℝ),q),z),primaryOffset (T.center q) d z))
        (cost*Real.exp (-rate*‖primaryOffset (T.center q) d x‖^2)) := by
  intro G str
  obtain ⟨rate,hr,C,hC,valid⟩ := actual_velocity_price W sub balance source imm χ supp reg
    K ck ki avoid U cu inside m
  refine ⟨2*rate,by positivity,2^m*(C)^2,by positivity,?_⟩
  intro q hq d w ell amb a₁ a₂ fs E₁ small tick x hx
  let p := T.sample q (W.inside (ki hq))
  let vs := T.history basis probe cols s q (W.inside (ki hq))
  let R := fun im ↦ reconstructedPosition N.stress σ G
    (physicalCutChannel χ (T.hessian q) p.2.2.1 p.2.2.2.2.1 (T.frequency q)
      (T.center q) d 0 vs im) N.frame str
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have paid := guard_gram (R:=R) (u:=b a₁) (v:=b a₂) N.openDomain (inside hx)
    (valid q hq d small 0 ⟨le_rfl,zero_le_one⟩ ell tick x hx)
  have h₁ : ‖b a₁‖ = 1 := b.orthonormal.1 a₁
  have h₂ : ‖b a₂‖ = 1 := b.orthonormal.1 a₂
  rw [h₁,h₂,mul_one,mul_one] at paid
  have energy := buffered_zero_gate W sub balance source imm χ (oneχ 0 (by simp))
    K ck ki avoid amb q hq w d a₁ a₂
  refine ForcingJet.congr N.openDomain (singleton_subset_iff.mpr (inside hx))
    (paid.increase (le_of_eq ?_)) energy
  rw [mul_pow,pow_two (Real.exp _),←Real.exp_add,←mul_assoc]
  congr 2 <;> ring
#print axioms actual_zero_price

private theorem exchange_two_bills {I : Type*} [Fintype I] {J : I → Type*}
    [∀ t, Fintype (J t)] {m : ℕ} {w : Pos} {O : Set X} {x : X}
    (op : IsOpen O) (hx : x ∈ O) (gain : ℝ)
    (read G : ∀ t, J t → X → ℝ) (total old fresh : ∀ t, J t → ℝ)
    (clip plain : I → ℝ) (A B : ℝ)
    (ids : ∀ t i, old t i = total t i*(clip t)^2 ∧ fresh t i = total t i*(plain t)^2)
    (paid : ForcingJet m w O {x} (fun z => ∑ t, ∑ i,
      gain * (read t i z - old t i * G t i z)) A)
    (extra : ForcingJet m w O {x} (fun z => ∑ t, ∑ i,
      gain * (total t i*(plain t)^2 * G t i z - total t i*(clip t)^2 * G t i z)) B) :
    ForcingJet m w O {x} (fun z => ∑ t, ∑ i, gain * (read t i z - fresh t i * G t i z))
      (A+B) := by
  have sub := singleton_subset_iff.mpr hx
  apply ForcingJet.congr op sub (ForcingJet.sub op sub paid extra)
  intro z _
  simp only [Pi.sub_apply,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  rw [(ids t i).1,(ids t i).2]
  ring

/-- Full actual angular-weight comparison. The installed positions still
use the closed guard at each center, but the released zero-aperture
receiver now bears the unguarded squared amplitude of that same center. -/
theorem actual_grid_release (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n)
    {α : ℝ} (source : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) N.domain)
    (imm : ∀ y ∈ N.domain,Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) y))
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (avoid : ∀ q ∈ K, T.Divisors basis s q)
    (U : Set X) (cu : IsCompact U) (inside : U ⊆ N.domain) (m : ℕ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (budget : ℝ) :
    let G := F ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ M₀
    ∃ C₁ ≥ (0:ℝ), ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
      {Θ I : Type*} [MeasurableSpace Θ] [Fintype I] {ν : Measure Θ}
      (A : Set X) (ca : IsCompact A) (step d w : Pos)
      (r : ℕ) (idx : I ≃ Fin r × ↥(physicalLatticeSites A ca step))
      (owner : OpenPartialHomeomorph M X) (atoms : I → OriginalAngularAtoms ν)
      (menu : I → Θ → FixedGaussianMaterial site) (mask : X → ℝ) (intensity : I → Θ → ℝ)
      (q : I → Θ → Z)
      (inK : ∀ t y, q t y ∈ K) (hi : ∀ t y, 0 ≤ intensity t y)
      (x : X) (amb : Module.Basis ι₀ ℝ S) (a₁ a₂ : Fin n) (loss S₀ : ℝ),
    let a := site.amplitude
    let e := blockExponent stage
    let ρ := 2*Real.sqrt (a^par.β)
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let jac := ((step:ℝ)/(d:ℝ))^n
    let location := fun t => physicalLatticeSite (step:ℝ) (idx t).2.val
    let gate := fun t => freshRadialCenter mask (location t) ((d:ℝ)*(2/ρ))
    let total := fun t (i : Fin (atoms t).count) =>
      (atoms t).weight i * (jac * intensity t ((atoms t).point i))
    let mass := fun t (i : Fin (atoms t).count) =>
      (atoms t).weight i * (jac * ((mask (location t))^2 * intensity t ((atoms t).point i)))
    let V := fun t => freshRadialSelected (freshRadialPhysical (menu t) (gate t))
      jac (gate t) (intensity t) (atoms t).point (atoms t).weight
    let O := N.domain ∩ owner.target
    let fs := (T.bufferedRows basis probe cols s).map (fun f z => f (z,(w:ℝ)))
    let E₁ := ratioReceiverEnergy amb N.stress σ G N.frame str T.hessian T.frequency fs
      (fun _ => (w:ℝ)) (fun _ => 1) (3*s) a₁ a₂
    let unitVec := EuclideanSpace.basisFun (Fin n) ℝ
    (step:ℝ) ≤ d → (w:ℝ) ≤ 1 → x ∈ U → x ∈ owner.target → a^par.β ≤ 1/36 →
    (d:ℝ) = Real.sqrt (a^(e+2*fourthExitSlope stage)) → loss ≤ 1/40 → 0 ≤ S₀ →
    (w:ℝ) = Real.sqrt (a^e) → ForcingJet (guardDepth n stage m) w univ univ mask budget →
    (∀ t, (∑ i, |total t i|) ≤ jac*(a^(-loss)*S₀)) →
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
  obtain ⟨C₀,c₀,prior⟩ := actual_grid_tail W (ι₀:=ι₀) (L:=L) sub balance source imm χ supp reg
    K ck ki avoid U cu inside m oneχ par
  obtain ⟨rate,hr,C,hC,uncut⟩ := actual_zero_price W (ι₀:=ι₀) sub balance source imm χ supp reg
    K ck ki avoid U cu inside m oneχ
  obtain ⟨lattice,lp,totalPrice⟩ := sampled_grid_cost hr n
  refine ⟨budget^2*(C₀+C*lattice),by positivity,?_⟩
  intro site Θ I _ _ ν A ca step d w r idx owner atoms menu mask intensity q inK hi x amb a₁ a₂
    loss S₀ a e ρ gain jac location gate total mass V O fs E₁ unitVec fine ws hx obs thin dim
    ls sp base maskJet joint names
  let ell : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
  let old := fun t (i : Fin (atoms t).count) =>
    (atoms t).weight i * (jac * ((gate t)^2 * intensity t ((atoms t).point i)))
  let raw := fun t (i : Fin (atoms t).count) z =>
    E₁ ((((d:ℝ)/(w:ℝ),q t ((atoms t).point i)),z),primaryOffset (location t) d z)
  let chartVal := fun t i z => (V t).chartMean owner i z (unitVec a₁) (unitVec a₂)
  let plain := fun t => mask (location t)
  have ap : 0 < a := site.positive
  have small : a ≤ 1 := site.small
  have width : (d:ℝ) ≤ 1 := by
    rw [dim]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one ap.le small (add_nonneg (blockExponent_pos stage).le
      (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)))).trans_eq Real.sqrt_one
  have e1 : (ell:ℝ) ≤ 1 := pow_le_one₀ d.property.le width
  have op : IsOpen O := N.openDomain.inter owner.open_target
  have atx : x ∈ O := ⟨inside hx,obs⟩
  have ids (t : I) (i : Fin (atoms t).count) :
      old t i = total t i*(gate t)^2 ∧ mass t i = total t i*(plain t)^2 := by
    dsimp only [old,total,mass,plain]; constructor <;> ring
  have edge (t : I) : (gate t)^2 ≤ budget^2 ∧
      0 ≤ gain*((plain t)^2-(gate t)^2) ∧
      gain*((plain t)^2-(gate t)^2) ≤ (ell:ℝ)^m*(a^(1/8+1/40:ℝ)*budget^2) := by
    have derivative := guard_shift par ap small (thin.trans (by norm_num)) m mask (location t) budget
    let baseWidth : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)⟩
    have supplied : ForcingJet (guardDepth n stage m) baseWidth univ univ mask budget := by
      rw [show baseWidth = w from Subtype.ext base.symm]; exact maskJet
    have gp : 0 ≤ gain := mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg ap.le _) _)
      (Real.rpow_nonneg ap.le _)
    dsimp only [gate,plain,ell]
    rw [dim]
    obtain ⟨bound,nonneg,win⟩ := derivative supplied
    exact ⟨bound,mul_nonneg gp nonneg,win⟩
  have summed (t : I) : (∑ i, |old t i|) ≤ jac*(a^(-loss)*(S₀*budget^2)) := by
    calc
      _ ≤ ∑ i, |total t i| * budget^2 := Finset.sum_le_sum (fun i _ => by
        rw [(ids t i).1,abs_mul,abs_of_nonneg (sq_nonneg (gate t))]
        exact mul_le_mul_of_nonneg_left (edge t).1 (abs_nonneg _))
      _ = (∑ i, |total t i|)*budget^2 := (Finset.sum_mul _ _ _).symm
      _ ≤ jac*(a^(-loss)*S₀)*budget^2 := mul_le_mul_of_nonneg_right (joint t) (sq_nonneg _)
      _ = _ := by ring
  have charged := prior A ca step d w r idx owner atoms menu gate intensity q inK hi
    x amb a₁ a₂ loss (S₀*budget^2) fine ws hx obs thin dim ls (mul_nonneg sp (sq_nonneg _))
    summed names
  let piece := fun t i z => gain *
    (total t i*(plain t)^2*raw t i z - total t i*(gate t)^2*raw t i z)
  have correction : ForcingJet m w O {x} (fun z => ∑ t, ∑ i, piece t i z)
      ((r:ℝ)*S₀*((budget^2*C)*lattice)*a^(1/8:ℝ)) := by
    refine totalPrice A ca step d w fine r idx (fun t => (atoms t).count) piece total x op atx
      ap small ls (mul_nonneg (sq_nonneg _) hC) sp joint ?_
    intro t i
    let θ := (atoms t).point i
    have loc : T.center (q t θ) = location t := (names t θ).2.2.2.1
    let decay := Real.exp (-rate*‖primaryOffset (location t) d x‖^2)
    have energy : ForcingJet m ell O {x} (raw t i) (C*decay) := by
      have mono : O ⊆ N.domain := inter_subset_left
      have test := uncut (q t θ) (inK t θ) d w ell amb a₁ a₂ width rfl x hx
      rw [loc] at test
      exact ⟨test.smooth.mono mono,test.budget.1.mono mono,test.budget.2⟩
    have pay := transfer_guard_one ws e1 op atx (raw t i) gain (total t i)
      (plain t) (gate t) (C*decay) (a^(1/8+1/40:ℝ)*budget^2) (edge t).2.1
      (mul_nonneg (Real.rpow_nonneg ap.le _) (sq_nonneg _)) (edge t).2.2 energy
    exact pay.increase (le_of_eq (by dsimp only [decay,location]; ring))
  have combined := exchange_two_bills op atx gain chartVal raw total old mass gate plain
    _ _ ids charged correction
  exact combined.increase (le_of_eq (by ring))
#print axioms actual_grid_release
end FreshRadialWindow
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
