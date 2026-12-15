import CriticalEmbedding.Feedback.FreshRadialLiveReader
import CriticalEmbedding.Convergence.PhysicalSelectedThermalTail
import CriticalEmbedding.Convergence.PhysicalPrimaryVelocityTables

/-! Oscillatory estimates at both physical gates, without a support
assumption on the uncut history. Both channels use the same material. -/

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
local notation "unitJet" => (⟨1,one_pos⟩ : Pos)

local notation "SX" => (X →L[ℝ] X)
local notation "JX" => (X × SX)
local notation "JY" => (JX →L[ℝ] Y)


private theorem turn_step {m : ℕ} {ell : Pos} {O : Set X} {x : X} (op : IsOpen O) (hx : x ∈ O)
    {F G : X → ℝ} {v : StrongDual ℝ X} {B : ℝ}
    (smooth : ContDiff ℝ ∞ F) (bounded : ∀ z, ‖F z‖ ≤ 1)
    (dF : ∀ z, fderiv ℝ F z = G z • v) (fast : (ell:ℝ)*‖v‖ ≤ B)
    (old : ForcingJet m ell O {x} G ((1+B)^m)) :
    ForcingJet (m+1) ell O {x} F ((1+B)^(m+1)) := by
  have hB : 0 ≤ B := le_trans (mul_nonneg ell.property.le (norm_nonneg _)) fast
  let R : ℝ →L[ℝ] StrongDual ℝ X := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have normR : ‖R‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound R (norm_nonneg _) fun t ↦ by
    change ‖t • v‖ ≤ _
    exact le_of_eq (by rw [norm_smul,mul_comm])
  have inside : {x} ⊆ O := singleton_subset_iff.mpr hx
  have dp : ForcingJet m ell O {x} (fderiv ℝ F) (‖v‖*(1+B)^m) :=
    ForcingJet.congr op inside ((ForcingJet.linear op inside R old).increase
      (mul_le_mul_of_nonneg_right normR old.budget.2.1)) (fun z _ ↦ dF z)
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),by positivity,?_⟩
  intro i hi z hz
  cases i with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact (bounded z).trans (one_le_pow₀ (n:=m+1) (le_add_of_nonneg_right hB))
  | succ j =>
    rw [←norm_iteratedFDeriv_fderiv,pow_succ',mul_assoc]
    calc
      _ ≤ (ell:ℝ)*(‖v‖*(1+B)^m) :=
        mul_le_mul_of_nonneg_left (dp.budget.2.2 j (by omega) z hz) ell.property.le
      _ ≤ _ := by
        rw [←mul_assoc,pow_succ' (1+B) m]
        exact mul_le_mul_of_nonneg_right (fast.trans (le_add_of_nonneg_left zero_le_one))
          (by positivity)

private theorem turns (m : ℕ) (ell : Pos) (O : Set X) (x : X) (op : IsOpen O) (hx : x ∈ O)
    (ξ : StrongDual ℝ X) (c : X) (B : ℝ) (bound : ‖ξ‖ ≤ B) :
    let t := fun z ↦ GaussianPrimary.phase ξ c z / (ell:ℝ)
    ForcingJet m ell O {x} (fun z ↦ Real.cos (t z)) ((1+B)^m) ∧
      ForcingJet m ell O {x} (fun z ↦ Real.sin (t z)) ((1+B)^m) := by
  intro t
  let C := fun z ↦ Real.cos (t z)
  let S₀ := fun z ↦ Real.sin (t z)
  have smooth : ContDiff ℝ ∞ t :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have sc : ContDiff ℝ ∞ C := Real.contDiff_cos.comp smooth
  have ss : ContDiff ℝ ∞ S₀ := Real.contDiff_sin.comp smooth
  have nc : ∀ z, ‖C z‖ ≤ 1 := fun z ↦ Real.abs_cos_le_one _
  have ns : ∀ z, ‖S₀ z‖ ≤ 1 := fun z ↦ Real.abs_sin_le_one _
  let v := (ell:ℝ)⁻¹ • ξ
  have dt (z : X) : HasFDerivAt t v z := by
    have dph : HasFDerivAt (GaussianPrimary.phase ξ c) (ξ.comp (ContinuousLinearMap.id ℝ X)) z :=
      ξ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
    rw [ContinuousLinearMap.comp_id] at dph
    have asFunction : t = (ell:ℝ)⁻¹ • (GaussianPrimary.phase ξ c) := by
      funext y
      change GaussianPrimary.phase ξ c y / (ell:ℝ) = (ell:ℝ)⁻¹ * GaussianPrimary.phase ξ c y
      rw [div_eq_inv_mul]
    rw [asFunction]
    exact dph.const_smul (ell:ℝ)⁻¹
  have dc (z : X) : fderiv ℝ C z = S₀ z • (-v) := by
    refine (dt z).cos.fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro u
    change (-Real.sin (t z)) * v u = Real.sin (t z) * (-(v u))
    rw [neg_mul,mul_neg]
  have ds (z : X) : fderiv ℝ S₀ z = C z • v := (dt z).sin.fderiv
  have speed : (ell:ℝ)*‖v‖ ≤ B := by
    dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ell.property),←mul_assoc,
      mul_inv_cancel₀ ell.property.ne',one_mul]
    exact bound
  induction m with
  | zero =>
    have init (f : X → ℝ) (sm : ContDiff ℝ ∞ f) (nf : ∀ z, ‖f z‖ ≤ 1) :
        ForcingJet 0 ell O {x} f ((1+B)^0) := by
      refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),by simp,?_⟩
      intro i hi z hz
      have : i = 0 := by omega
      rw [this,pow_zero,one_mul,norm_iteratedFDeriv_zero,pow_zero]
      exact nf z
    exact ⟨init C sc nc,init S₀ ss ns⟩
  | succ m prev =>
    exact ⟨turn_step op hx sc nc dc (by rw [norm_neg]; exact speed) prev.2,
      turn_step op hx ss ns ds speed prev.1⟩

private theorem thermal_rotation {l : ℕ} (ξ : X →L[ℝ] ℝ) (A B : X → E l)
    (z : X) (d : ℝ) (x : X) :
    let t := phase ξ z x / d^2
    let P := positionAmplitude A z d x
    let Q := positionAmplitude B z d x
    realPosition ξ A B z d x = Real.cos t • P - Real.sin t • Q ∧
      imagPosition ξ A B z d x = Real.sin t • P + Real.cos t • Q := by
  intro t P Q
  constructor
  · ext i
    change (Complex.exp ((t : ℂ)*Complex.I)*((P i : ℂ)+Complex.I*(Q i : ℂ))).re =
      Real.cos t * P i - Real.sin t * Q i
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · ext i
    change (Complex.exp ((t : ℂ)*Complex.I)*((P i : ℂ)+Complex.I*(Q i : ℂ))).im =
      Real.sin t * P i + Real.cos t * Q i
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring


private theorem pay_first {m : ℕ} {ell : Pos} {O : Set X} {x : X} (op : IsOpen O)
    (hx : x ∈ O) {F : X → Y} {B : ℝ} (hp : 0 ≤ B)
    (cost : ForcingJet (m+1) ell O {x} F ((ell:ℝ)*B)) (h : X) :
    ForcingJet m ell O {x} (fun z ↦ fderiv ℝ F z h) (B*‖h‖) := by
  have paid : ForcingJet m ell O {x} (fderiv ℝ F) B := by
    apply ForcingJet.derivative op cost.smooth hp
    intro k hk z hz
    apply le_of_mul_le_mul_left _ ell.property
    rw [←mul_assoc,←pow_succ']
    exact cost.budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y h
  have bound : ‖ev‖ ≤ ‖h‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun T ↦ (T.le_opNorm h).trans_eq (mul_comm _ _))
  exact (ForcingJet.linear op (singleton_subset_iff.mpr hx) ev paid).increase
    ((mul_le_mul_of_nonneg_right bound hp).trans_eq (mul_comm _ _))

/-- Price a pair of waves at the *actual square clock*. All domain
requirements are local to the common owner chart. -/
theorem signed_velocity_price {m : ℕ} {d ell : Pos} {O : Set X} {x : X}
    (op : IsOpen O) (hx : x ∈ O) (small : (d:ℝ) ≤ 1) (tick : (ell:ℝ) = (d:ℝ)^2)
    (ξ : StrongDual ℝ X) (c : X) (B : ℝ) (bound : ‖ξ‖ ≤ B)
    (a b : X → Y) (C : ℝ) :
    let U := (fun u : X ↦ c + (d:ℝ) • u) ⁻¹' O
    let y := primaryOffset c d x
    ForcingJet (m+1) unitJet U {y} (fun z ↦ GaussianPrimary.envelope z • a z) C →
    ForcingJet (m+1) unitJet U {y} (fun z ↦ GaussianPrimary.envelope z • b z) C →
    ∀ h : X,
      let price := (2 * 2^(m+1) * (1+B)^(m+1) * C) * ‖h‖
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (realPosition ξ a b c d) z h) price ∧
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (imagPosition ξ a b c d) z h) price := by
  intro U y pa pb h price
  have inside : {x} ⊆ O := singleton_subset_iff.mpr hx
  have mc : Continuous (fun u : X ↦ c + (d:ℝ) • u) := by fun_prop
  have ou : IsOpen U := op.preimage mc
  have maps : MapsTo (GaussianPrimary.offset c d) O U := by
    intro z hz
    change c + (d:ℝ) • ((d:ℝ)⁻¹ • (z-c)) ∈ O
    rwa [smul_smul,mul_inv_cancel₀ d.property.ne',one_smul,add_comm c,sub_add_cancel]
  have slim : (ell:ℝ) ≤ d := by
    rw [tick,sq]
    exact mul_le_of_le_one_right d.property.le small
  have amp (f : X → Y) (p : ForcingJet (m+1) unitJet U {y}
      (fun z ↦ GaussianPrimary.envelope z • f z) C) :
      ForcingJet (m+1) ell O {x} (positionAmplitude f c d) ((ell:ℝ)*C) := by
    have image : GaussianPrimary.offset c d '' ({x} : Set X) = {y} := by rw [image_singleton] <;> rfl
    rw [←image] at p
    have u := gaussianPrimary_positionAmplitude_slow (m+1) d c f O U {x} ou maps inside C p
    rw [←tick] at u
    refine ⟨u.smooth,u.budget.1,u.budget.2.1,?_⟩
    intro i hi z hz
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ell.property.le slim i) (norm_nonneg _))
      (u.budget.2.2 i hi z hz)
  obtain ⟨cosJet,sinJet⟩ := turns (m+1) ell O x op hx ξ c B bound
  rw [tick] at cosJet sinJet
  have real := ForcingJet.sub op inside
    (ForcingJet.product op inside cosJet (amp a pa))
    (ForcingJet.product op inside sinJet (amp b pb))
  have imag := ForcingJet.add op inside
    (ForcingJet.product op inside sinJet (amp a pa))
    (ForcingJet.product op inside cosJet (amp b pb))
  have cp := pa.budget.2.1
  have bp := (norm_nonneg _).trans bound
  have np : 0 ≤ 2 * 2^(m+1) * (1+B)^(m+1) * C := by positivity
  constructor
  · refine pay_first op hx np ?_ h
    refine (ForcingJet.congr op inside real ?_).increase (le_of_eq (by ring))
    intro z _
    exact (thermal_rotation ξ a b c d z).1
  · refine pay_first op hx np ?_ h
    refine (ForcingJet.congr op inside imag ?_).increase (le_of_eq (by ring))
    intro z _
    exact (thermal_rotation ξ a b c d z).2
#print axioms signed_velocity_price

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

/-- A single price on the whole compact normal window, including ρ=0.
The uncut field is evaluated directly; it need not be a compactly
supported installed material. No dimension or degree losses depend on
a later width, angle draw, or observer. -/
theorem actual_velocity_price (sub : c.domain ⊆ N.domain)
    (balance : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + n)
    {α : ℝ} (source : PhysicalShapeRowSource σ α (F ∘ (chart.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)) N.domain)
    (imm : ∀ y ∈ N.domain,Function.Injective (fderiv ℝ (F ∘ (chart.symm : X → M)) y))
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (avoid : ∀ q ∈ K, T.Divisors basis s q)
    (U : Set X) (cu : IsCompact U) (inside : U ⊆ N.domain) (m : ℕ) :
    let G := F ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ M₀
    ∃ rate > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ q, ∀ hq : q ∈ K,
      ∀ d : Pos, (d:ℝ) ≤ 1 → ∀ ρ ∈ Icc (0:ℝ) 1,
      let p := T.sample q (W.inside (ki hq))
      let vs := T.history basis probe cols s q (W.inside (ki hq))
      let C := physicalCutChannel χ (T.hessian q) p.2.2.1 p.2.2.2.2.1
        (T.frequency q) (T.center q) d ρ vs
      let field := fun im => reconstructedPosition N.stress σ G (C im) N.frame str
      ∀ ell : Pos, (ell:ℝ) = (d:ℝ)^2 → ∀ x ∈ U, ∀ im : Bool, ∀ h : X,
        ForcingJet m ell N.domain {x} (fun z ↦ fderiv ℝ (field im) z h)
          (fee * Real.exp (-rate*‖primaryOffset (T.center q) d x‖^2) * ‖h‖) := by
  intro G str
  let J := m+1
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
  obtain ⟨bound,hbound⟩ := ck.exists_bound_of_continuousOn
    (T.frequency_smooth.continuousOn.mono (ki.trans W.inside))
  let fee := (2:ℝ)^J * P * ((2+ |bound|)*C₀)
  have hfee : 0 ≤ fee := by dsimp [fee]; positivity
  let entire := 2 * 2^J * (1+ |bound|)^J * fee
  refine ⟨rate,hr,entire,by unfold entire; positivity,?_⟩
  intro q hq d d1 ρ hrho p vs C field ell tick x hx im h
  let y := primaryOffset (T.center q) d x
  have atx : T.center q + (d:ℝ) • y ∈ U := by
    change T.center q + (d:ℝ) • ((d:ℝ)⁻¹ • (x-T.center q)) ∈ U
    rwa [smul_smul,mul_inv_cancel₀ d.property.ne',one_smul,add_comm (T.center q),sub_add_cancel]
  let term := fee * Real.exp (-rate*‖y‖^2)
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
  have hd : (d:ℝ) ∈ Icc (0:ℝ) 1 := ⟨d.property.le,d1⟩
  have hz : ‖Xr (T.frequency q)‖ ≤ |bound| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro w
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    intro u
    change ‖T.frequency q u • w‖ ≤ _
    rw [norm_smul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (((T.frequency q).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hbound q hq).trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _)
  have read₀ := signed_read N.stress σ G N.frame str (T.frequency q) (T.center q) d
    A.1 A.2 ab.1 ab.2
  let O := (fun u : X => T.center q + (d:ℝ) • u) ⁻¹' N.domain
  have mc : Continuous (fun u : X ↦ T.center q + (d:ℝ) • u) := by fun_prop
  have op : IsOpen O := N.openDomain.preimage mc
  have cover : ({y} : Set X) ⊆ O := singleton_subset_iff.mpr (inside atx)
  let I₀ := C₀ * Real.exp (-rate*‖y‖^2)
  have buy (a b : X → X) (t : ℝ) (ht : |t| ≤ 1)
      (ia : ForcingJet (J+1) unitJet univ {y} (damp a) I₀)
      (ib : ForcingJet (J+1) unitJet univ {y} (damp b) I₀)
      (g : X → Y) (eq : ∀ u, GaussianPrimary.envelope u • g u =
        R (T.center q + (d:ℝ) • u) (signed_jet (T.frequency q) t d (damp a) (damp b) u)) :
      ForcingJet J unitJet O {y} (fun u => GaussianPrimary.envelope u • g u) term := by
    have paid := signed_profile_price (ξ:=T.frequency q) N.openDomain inside read hd atx hz ia ib ht
    refine (ForcingJet.congr op cover paid (fun u _ => eq u)).increase (le_of_eq ?_)
    change 2^J * P * ((2 + |bound|) * I₀) = term
    unfold I₀ term fee
    ring
  have both := raw q hq d hd ρ hrho y
  have re := buy A.1 A.2 (-1) (by norm_num) both.1 both.2 (fun u ↦ (V u).1) (fun u ↦ (read₀ u).1)
  have ii := buy A.2 A.1 1 (by norm_num) both.2 both.1 (fun u ↦ (V u).2) (fun u ↦ (read₀ u).2)
  have pq := signed_velocity_price (m:=m) N.openDomain (inside hx) d1 tick (T.frequency q)
    (T.center q) |bound| ((hbound q hq).trans (le_abs_self _)) (fun u ↦ (V u).1)
    (fun u ↦ (V u).2) term re ii h
  have exactRe : realPosition (T.frequency q) (fun u ↦ (V u).1) (fun u ↦ (V u).2)
      (T.center q) d = field false := by
    dsimp only [field]
    rw [realField]
    exact recov.1
  have exactIm : imagPosition (T.frequency q) (fun u ↦ (V u).1) (fun u ↦ (V u).2)
      (T.center q) d = field true := by
    dsimp only [field]
    rw [imagField]
    exact recov.2
  cases im with
  | false =>
    rw [←exactRe]
    exact pq.1.increase (le_of_eq (by dsimp only [term,entire,J,y]; ring))
  | true =>
    rw [←exactIm]
    exact pq.2.increase (le_of_eq (by dsimp only [term,entire,J,y]; ring))
#print axioms actual_velocity_price

/-- Same physical pair, same occurrence mass and same material coefficients.
Only the pre-reconstruction aperture changes. The two velocity prices are
constructed, not assumptions, even when the radius is zero. -/
theorem actual_thermal_tail (sub : c.domain ⊆ N.domain)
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
      (i : J) (w : Pos) (x u v : X),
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
    (w:ℝ) ≤ 1 → x ∈ U → x ∈ B.chart.target → a^par.β ≤ 1/36 →
    (d:ℝ) = Real.sqrt (a^(e+2*fourthExitSlope stage)) →
    B.center = T.center q → B.frequency = T.frequency q →
    B.nativeReal = R (3*ρ) false → B.nativeImag = R (3*ρ) true →
    ForcingJet m w O {x} (fun z ↦ gain *
      (V.chartMean B.chart i z u v - mass * radialGram (R 0) u v z))
      (|mass| *cost*‖u‖ * ‖v‖*a^(1/8+1/40:ℝ)*Real.exp (-rate*‖primaryOffset (T.center q) d x‖^2)) := by
  intro G str
  obtain ⟨rate,hr,C,hC,paid⟩ := actual_velocity_price W sub balance source imm χ supp reg K ck ki
    avoid U cu inside m
  obtain ⟨cap,hcap,delta⟩ := selected_history_tail par m hr
  refine ⟨rate,hr,cap*(C:ℝ)^2,by positivity,?_⟩
  intro q hq site Θ J menu jac gate intensity pick weight hj hi hw i w x u v B a e d ρ gain
    p vs R mass V O ws hx obs thin dim center freq re im
  have ap : 0 < a := site.positive
  have small : a ≤ 1 := site.small
  have low : 0 < a^par.β := Real.rpow_pos_of_pos ap _
  have rad : 3*ρ ∈ Icc (0:ℝ) 1 := by
    have sq := Real.sq_sqrt low.le
    dsimp only [ρ]
    constructor
    · positivity
    · nlinarith [Real.sqrt_nonneg (a^par.β)]
  have width : (d:ℝ) ≤ 1 := by
    rw [dim]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one ap.le small (add_nonneg (blockExponent_pos stage).le
      (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)))).trans_eq Real.sqrt_one
  let ell : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
  have event (t : ℝ) (ht : t ∈ ({3*ρ,0} : Set ℝ)) (part : Bool) (h : X) :
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (R t part) z h)
        (C * Real.exp (-rate*‖primaryOffset (T.center q) d x‖^2) * ‖h‖) := by
    have h₀ : t ∈ Icc (0:ℝ) 1 := by
      rcases mem_insert_iff.mp ht with h₁|h₁
      · exact h₁.symm ▸ rad
      · rw [mem_singleton_iff.mp h₁]
        exact ⟨le_rfl,zero_le_one⟩
    have v₀ := paid q hq d width t h₀ ell rfl x hx part h
    have subO : O ⊆ N.domain := inter_subset_left
    exact ⟨v₀.smooth.mono subO,v₀.budget.1.mono subO,v₀.budget.2⟩
  have op : IsOpen O := N.openDomain.inter B.chart.open_target
  have atx : x ∈ O := ⟨inside hx,obs⟩
  have target : O ⊆ B.chart.target := inter_subset_right
  have calc₀ := delta menu jac gate intensity pick weight hj hi hw i N.stress σ G N.frame str
    χ oneχ (T.hessian q) p.2.2.1 p.2.2.2.2.1 vs w ell O op x u v atx C ap small dim ws rfl target
  change (menu (pick i)).center = T.center q at center
  change (menu (pick i)).frequency = T.frequency q at freq
  rw [center,freq] at calc₀
  exact (calc₀ re im event).increase (le_of_eq (by dsimp only [mass]; ring))
#print axioms actual_thermal_tail
end FreshRadialWindow
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
