import CriticalEmbedding.Endpoint.NativeOrdinaryRecursionFamily
import CriticalEmbedding.Feedback.FreshRadialNativeHistory
import CriticalEmbedding.Endpoint.ReconstructedGaussianPlacement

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
/-- At unit width and zero frequency the transported field *is* the
enveloped input. Moving the original width into the reversed coefficient
list leaves the damping in its physical, unwhitened coordinates. -/
theorem envelope_input (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (χ : X → ℝ) (ρ d : ℝ) (vs : List ColX) :
    let AB := finitePrimaryCovectorAmplitudes H hs hp χ ρ d vs
    let f := pulledPrimary H hs hp 0 0 1 (normalizeHistory (d:ℂ) vs)
    (fun y => GaussianPrimary.envelope y • AB.1 y) = (fun y => χ (ρ • y) • covectorChannel false f y) ∧
      (fun y => GaussianPrimary.envelope y • AB.2 y) = (fun y => χ (ρ • y) • covectorChannel true f y) := by
  intro AB f
  have norm : finitePrimaryCovectorAmplitudes H hs hp χ ρ 1
      (normalizeHistory (d:ℂ) vs) = AB := by
    rw [finitePrimaryCovectorAmplitudes_normalizeHistory,one_mul]
  have read := finitePrimaryCovectorAmplitudes_positions H hs hp 0 χ 0 ρ 1
    (normalizeHistory (d:ℂ) vs)
  change (fun x => χ (ρ • primaryOffset 0 1 x) • primaryRealPart f x) =
      (fun x => (1:ℝ)^2 • GaussianPrimary.realPosition 0
        (finitePrimaryCovectorAmplitudes H hs hp χ ρ 1 (normalizeHistory (d:ℂ) vs)).1
        (finitePrimaryCovectorAmplitudes H hs hp χ ρ 1 (normalizeHistory (d:ℂ) vs)).2 0 1 x) ∧
    (fun x => χ (ρ • primaryOffset 0 1 x) • primaryImagPart f x) =
      (fun x => (1:ℝ)^2 • GaussianPrimary.imagPosition 0
        (finitePrimaryCovectorAmplitudes H hs hp χ ρ 1 (normalizeHistory (d:ℂ) vs)).1
        (finitePrimaryCovectorAmplitudes H hs hp χ ρ 1 (normalizeHistory (d:ℂ) vs)).2 0 1 x) at read
  rw [norm] at read
  constructor
  · funext y
    have r := congrFun read.1 y
    have zero : GaussianPrimary.realPosition 0 AB.1 AB.2 0 1 y =
        GaussianPrimary.positionAmplitude AB.1 0 1 y := by
      ext i
      change (Complex.exp (((GaussianPrimary.phase 0 0 y / (1:ℝ)^2:ℝ):ℂ) * Complex.I) *
        ((GaussianPrimary.positionAmplitude AB.1 0 1 y i:ℂ)+
          Complex.I*(GaussianPrimary.positionAmplitude AB.2 0 1 y i:ℂ))).re = _
      simp [GaussianPrimary.phase]
    rw [zero] at r
    simpa [GaussianPrimary.positionAmplitude,GaussianPrimary.offset,primaryOffset] using r.symm
  · funext y
    have r := congrFun read.2 y
    have zero : GaussianPrimary.imagPosition 0 AB.1 AB.2 0 1 y =
        GaussianPrimary.positionAmplitude AB.2 0 1 y := by
      ext i
      change (Complex.exp (((GaussianPrimary.phase 0 0 y / (1:ℝ)^2:ℝ):ℂ) * Complex.I) *
        ((GaussianPrimary.positionAmplitude AB.1 0 1 y i:ℂ)+
          Complex.I*(GaussianPrimary.positionAmplitude AB.2 0 1 y i:ℂ))).im = _
      simp [GaussianPrimary.phase]
    rw [zero] at r
    simpa [GaussianPrimary.positionAmplitude,GaussianPrimary.offset,primaryOffset] using r.symm

private theorem one_list (vs : List ColX) : normalizeHistory ((1:ℝ):ℂ) vs = vs := by
  induction vs with
  | nil => rfl
  | cons _ _ h => rw [normalizeHistory,h,Complex.ofReal_one,one_pow,one_smul]

private theorem fee_bound (V : X ≃L[ℝ] X) (J grade l : ℕ)
    (B A C c : ℝ) (hb : 0 ≤ B) (ha : 0 ≤ A) (vc : ‖V.toContinuousLinearMap‖ ≤ C) (y : X) :
    physicalAnnulusPrice V J 0 grade l 1 1 B c A (primaryOffset 0 1 y) ≤
      (2^J * B * ((max 1 C)^J * (l*((max 1 (Real.sqrt (2*(1:ℝ))))^J *
        (A * (max 1 (Real.sqrt 2 * C))^grade))))) * Real.exp (-c*‖y‖^2) := by
  have hc := (norm_nonneg _).trans vc
  unfold physicalAnnulusPrice coframeGrowth
  simp only [primaryOffset,sub_zero,inv_one,one_smul,one_pow,one_mul]
  calc
    _ ≤ (2:ℝ)^J*(B*Real.exp (-c*‖y‖^2)) *
        ((max 1 C)^J * (l*((max 1 (Real.sqrt (2*(1:ℝ))))^J *
          (A * (max 1 (Real.sqrt 2*C))^grade)))) := by
            gcongr <;> first | exact vc | positivity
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
/-- First derivative included on demand by choosing J+1. The same
compact fee works on the central disk, boundary annulus and exterior;
in particular there is no power of 1/d in the bound. -/
theorem input_price (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n)
    (hG : ContDiffOn ℝ ∞ (F ∘ (chart.symm : X → M)) N.domain)
    (imm : ∀ x ∈ N.domain,Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) x))
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (avoid : ∀ p ∈ K, T.Divisors basis s p) (J : ℕ) :
    ∃ rate > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ q, ∀ hq : q ∈ K,
      ∀ d ∈ Icc (0:ℝ) 1, ∀ ρ ∈ Icc (0:ℝ) 1, ∀ y : X,
      let p := T.sample q (W.inside (ki hq))
      let AB := finitePrimaryCovectorAmplitudes (T.hessian q) p.2.2.1 p.2.2.2.2.1
        χ ρ d (T.history basis probe cols s q (W.inside (ki hq)))
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • AB.1 x)
        (fee * Real.exp (-rate*‖y‖^2)) ∧
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • AB.2 x)
        (fee * Real.exp (-rate*‖y‖^2)) := by
  let dom := ki.trans W.inside
  have hs (q) (hq : q ∈ T.domain) := (T.sample q hq).2.2.1
  have hp (q) (hq : q ∈ T.domain) := (T.sample q hq).2.2.2.2.1
  obtain ⟨A,hA,_,_,_,columns⟩ := ImageWindow.exists_history_observer_price T basis W
    sub balance hG imm s J 0 K ck ki avoid
  obtain ⟨_,_,_,_,_,fore,_,_,paid⟩ := native_compact_coframe_prices T.domain K dom ck T.hessian
    T.frequency T.hessian_smooth T.frequency_smooth.continuousOn hs hp
  let grade := 3*s+1
  obtain ⟨rate,hr,B,hB,moment⟩ := exists_compact_primaryCarrier_moments K ck T.hessian
    (fun _ => 0) (fun i j => (T.hessian_smooth i j).continuousOn.mono dom)
    continuousOn_const (fun _ h => hs _ (dom h)) (fun _ h => hp _ (dom h)) J grade
  obtain ⟨cut,hcut,gate⟩ := exists_observation_cut_prices χ supp reg J
  let P := (2:ℝ)^J * B * ((max 1 fore)^J * (((s+1:ℕ):ℝ)*((max 1 (Real.sqrt (2*(1:ℝ))))^J *
    (A * (max 1 (Real.sqrt 2 * fore))^grade))))
  let F₀ := max (channelBasisPrice n false) (channelBasisPrice n true)
  have C₀ (i : Bool) : 0 ≤ channelBasisPrice n i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hF : 0 ≤ F₀ := (C₀ false).trans (le_max_left ..)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨rate,hr,2^J*cut*(F₀*P),by positivity,?_⟩
  intro q hq d hd ρ hρ y p AB
  let V := physicalCoframe (T.hessian q) p.2.2.1 p.2.2.2.2.1
  let vs := normalizeHistory (d:ℂ) (T.history basis probe cols s q (W.inside (ki hq)))
  let f := pulledPrimary (T.hessian q) p.2.2.1 p.2.2.2.2.1 0 0 1 vs
  let Y₀ := primaryOffset 0 1 y
  have price : ForcingJet J unitJet univ {y}
      (primaryCarrier (T.hessian q) 0 0 1) ((1:ℝ)^0*(B*Real.exp (-rate*‖Y₀‖^2))/(1+‖Y₀‖)^grade) := by
    have smooth : ContDiffOn ℝ ∞ (primaryCarrier (T.hessian q) 0 0 1) univ :=
      (primaryCarrier_smooth (T.hessian q) 0 0 1).contDiffOn
    refine ⟨smooth,smooth.of_le (by simp),by positivity,?_⟩
    intro a ha x hx
    obtain rfl := mem_singleton_iff.mp hx
    rw [pow_zero,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact moment q hq 0 _ 1 1 one_pos le_rfl one_pos (by norm_num) a ha
  have entries := pulledPrimary_annular_component (T.hessian q) p.2.2.1 p.2.2.2.2.1 0 0 y
    unitJet unitJet unitJet le_rfl le_rfl J 0 grade 1 B rate A zero_le_one hB.le hA vs
    (by
      intro f' hf' i
      change f' ∈ normalizeHistory ((1:ℝ):ℂ) vs at hf'
      rw [one_list] at hf'
      exact ((columns q hq (W.inside (ki hq))).2.2.1 d hd _ f' hf' i).1) price
  have len : vs.length = s+1 := (normalizeHistory_length ..).trans
    (columns q hq (W.inside (ki hq))).1
  have per (i : Fin n) : ForcingJet J unitJet univ {y} (fun x => f x i)
      (P * Real.exp (-rate*‖y‖^2)) := by
    apply (entries i).increase
    rw [len]
    exact fee_bound V J grade (s+1) B A fore rate hB.le hA (paid q hq).2.1 y
  have mask : ForcingJet J unitJet univ {y} (fun x => χ (ρ • x)) cut := by
    have g : ForcingJet J unitJet univ {y} (observationCut χ 0 1 ρ) cut :=
      (gate 0 y unitJet unitJet le_rfl ρ hρ).1
    have eq : observationCut χ 0 1 ρ = fun x : X => χ (ρ • x) := by
      funext x
      simp only [observationCut,primaryOffset,inv_one,sub_zero,one_smul]
    rwa [eq] at g
  have buy (i : Bool) (a : X → X)
      (eq : (fun x => GaussianPrimary.envelope x • a x) = (fun x => χ (ρ • x) • covectorChannel i f x))
      (m : channelBasisPrice n i ≤ F₀) :
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • a x)
        (2^J * cut * (F₀*P) * Real.exp (-rate*‖y‖^2)) := by
    have both := (covectorChannel_jet i f J unitJet univ isOpen_univ y (mem_univ _) _ per).increase
      (mul_le_mul_of_nonneg_right m (mul_nonneg hP (Real.exp_pos _).le))
    have purchase := ForcingJet.product isOpen_univ (subset_univ _) mask both
    refine ForcingJet.congr isOpen_univ (subset_univ _) (purchase.increase (le_of_eq ?_)) ?_
    · ring
    intro x _
    exact congrFun eq x
  have eq := envelope_input (T.hessian q) p.2.2.1 p.2.2.2.2.1 χ ρ d (T.history basis probe cols s q (W.inside (ki hq)))
  exact ⟨buy false AB.1 eq.1 (le_max_left ..),buy true AB.2 eq.2 (le_max_right ..)⟩

end FreshRadialWindow
#print axioms FreshRadialWindow.input_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
