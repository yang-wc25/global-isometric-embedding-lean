import CriticalEmbedding.Convergence.PhysicalQuarticComponents
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Transfer the actual globally installed packet from its solving chart to the
other native charts that observe its carrier body. All native charts have the
same physical radius, and their centers may be chosen independently. -/

noncomputable section
open Function Manifold IsManifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) packetTransitionFormSeminorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- The position and first-derivative prices have different units. This is the
maximum appearing in the integer-carrier estimate on its solving chart. -/
def packetWidthPrice (A w v : ℝ) (g : ℕ) : ℝ :=
  max A (max 1 ((v/w)^g) * (A/w))

theorem packetWidthPrice_eq (A w v : ℝ) (g : ℕ) (hA : 0 ≤ A) :
    packetWidthPrice A w v g = A * max 1 (w⁻¹ * max 1 ((v/w)^g)) := by
  let L := max 1 ((v/w)^g)
  change max A (L * (A/w)) = A * max 1 (w⁻¹*L)
  rw [show L * (A/w) = A * (w⁻¹*L) by rw [div_eq_mul_inv]; ring]
  rcases le_total 1 (w⁻¹*L) with h | h
  · rw [max_eq_right h,max_eq_right (by simpa using mul_le_mul_of_nonneg_left h hA)]
  · rw [max_eq_left h,max_eq_left (by simpa using mul_le_mul_of_nonneg_left h hA),mul_one]

/-- A uniform majorant for the finite Faà di Bruno composition prices.
The term 1 also pays for the value at the center. -/
def packetTransitionPrice (T : ℝ) (g : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range (g+1), ((k+1).factorial : ℝ) * T^(k+1)

private theorem packetTransitionPrice_one {T : ℝ} (hT : 0 ≤ T) (g : ℕ) :
    1 ≤ packetTransitionPrice T g := by
  unfold packetTransitionPrice
  have hn : 0 ≤ ∑ k ∈ Finset.range (g+1), ((k+1).factorial : ℝ) * T^(k+1) :=
    Finset.sum_nonneg (fun _ _ ↦ by positivity)
  linarith

private theorem packetTransitionPrice_order {T : ℝ} (hT : 0 ≤ T) {k g : ℕ} (hk : k ≤ g) :
    ((k+1).factorial : ℝ) * T^(k+1) ≤ packetTransitionPrice T g := by
  have hs := Finset.single_le_sum (f := fun j : ℕ ↦ ((j+1).factorial : ℝ) * T^(j+1))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  unfold packetTransitionPrice
  linarith

/-- One position bound and all velocity bounds on the actual solving-chart
representative give all the observing-chart bounds through the true transition.
At zero observation width the first derivative still has its full cost. -/
theorem nativePacketBound_chart_transition (e d : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (f : M → Y) (hf : ContMDiff IM IY ∞ f) (z : X) (hz : z ∈ d.target)
    (hc : d.symm z ∈ e.source) (g : ℕ) (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (T P : ℝ) (hT : 1 ≤ T)
    (transition : ∀ p, 1 ≤ p → p ≤ g+1 → ‖iteratedFDeriv ℝ p ((e : M → X) ∘ d.symm) z‖ ≤ T^p)
    (source : NativePacketBound e (e (d.symm z)) g v f P) :
    NativePacketBound d z g v f (packetTransitionPrice T g * P) := by
  let R := (e : M → X) ∘ (d.symm : X → M)
  let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
  have ho : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have mem : z ∈ U := ⟨hz,hc⟩
  have maps : MapsTo R U e.target := fun _ hy ↦ e.map_source hy.2
  have reg := (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have agree : EqOn (f ∘ (d.symm : X → M)) ((f ∘ (e.symm : X → M)) ∘ R) U := by
    intro y hy
    simp only [comp_apply, R, e.left_inv hy.2]
  have val : ‖f (d.symm z)‖ ≤ P := by simpa only [e.left_inv hc] using source.1
  have hP := (norm_nonneg _).trans val
  have hT0 := (zero_le_one : (0 : ℝ) ≤ 1).trans hT
  have price := packetTransitionPrice_one hT0 g
  refine ⟨val.trans (by simpa using mul_le_mul_of_nonneg_right price hP), ?_⟩
  intro i hi
  by_cases hzero : v^i = 0
  · rw [hzero,zero_mul]
    exact mul_nonneg (zero_le_one.trans price) hP
  have pos : 0 < v^i := lt_of_le_of_ne (pow_nonneg hv i) (Ne.symm hzero)
  have outer (p : ℕ) (hp : p ≤ i+1) :
      ‖iteratedFDerivWithin ℝ p (f ∘ (e.symm : X → M)) e.target (R z)‖ ≤ P / v^i := by
    apply (le_div_iff₀ pos).2
    rw [mul_comm]
    cases p with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hv hv1) (norm_nonneg _)).trans
        (by simpa only [one_mul, R, comp_apply] using source.1)
    | succ q =>
      have hqi : q ≤ i := by omega
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hv hv1 hqi) (norm_nonneg _)).trans
        (source.2 q (hqi.trans hi))
  have bound := norm_iteratedFDerivWithin_comp_le (n := i+1) (s := U) (t := e.target)
    reg (maximalTransition_contDiffOn he hd) (by simp) e.open_target.uniqueDiffOn ho.uniqueDiffOn
    maps mem (C := P/v^i) (D := T) outer (fun p h1 hp ↦ by
      rw [iteratedFDerivWithin_of_isOpen p ho mem]
      exact transition p h1 (by omega))
  rw [iteratedFDerivWithin_of_isOpen (i+1) d.open_target hz,
    ← iteratedFDerivWithin_of_isOpen (i+1) ho mem, agree.iteratedFDerivWithin (𝕜 := ℝ) (i+1) mem]
  calc
    _ ≤ v^i * (((i+1).factorial : ℝ) * (P/v^i) * T^(i+1)) :=
      mul_le_mul_of_nonneg_left bound pos.le
    _ = (((i+1).factorial : ℝ) * T^(i+1)) * P := by field_simp [hzero] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (packetTransitionPrice_order hT0 hi) hP

/-- A preselected closed carrier window in each solving chart suffices for a
single transition price, including packets that extend beyond the support of
the partition weight. The outer observation support makes every overlap compact. -/
theorem Smoothing.BufferedScalarAtlas.exists_packet_transition_price [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (body : «ι» → Set M) (closed : ∀ i, IsClosed (body i))
    (inside : ∀ i, body i ⊆ (A.chart i).source) (g : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ c (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ 1 → ∀ i l z,
      z ∈ A.observationSet c s l → (A.nativeCharts c s l).symm z ∈ body i →
      ∀ p, 1 ≤ p → p ≤ g+1 →
        ‖iteratedFDeriv ℝ p ((A.nativeCharts c s i) ∘ (A.nativeCharts c s l).symm) z‖ ≤ T^p := by
  let K (i l : «ι») := (A.chart l) '' (A.observationBody l ∩ body i)
  have compact (i l : «ι») : IsCompact (K i l) :=
    ((A.compact_observationBody l).inter_right (closed i)).image_of_continuousOn
      ((A.chart l).continuousOn.mono (fun _ hx ↦ A.observationBody_subset_source l hx.1))
  have sub (i l : «ι») : K i l ⊆ (A.chart l).target ∩ (A.chart l).symm ⁻¹' (A.chart i).source := by
    rintro _ ⟨x,⟨hx,hi⟩,rfl⟩
    have hs := A.observationBody_subset_source l hx
    exact ⟨(A.chart l).map_source hs, by simpa only [mem_preimage,(A.chart l).left_inv hs] using inside i hi⟩
  obtain ⟨T,hT,power⟩ := exists_finite_nativeTransition_power_bound A.chart A.smoothChart K compact sub (g+1)
  refine ⟨T,hT,?_⟩
  intro c s hs i l z hz mem p hp hpg
  have phys : c l + (s : ℝ) • z ∈ tsupport (A.cutoff l) := by
    change z ∈ tsupport (A.nativeCutoffs c s l) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  exact power i l (c i) (c l) s hs p hp hpg z
    ⟨(A.nativeCharts c s l).symm z, ⟨⟨_,phys,rfl⟩,mem⟩, (A.chart l).right_inv (A.supportCutoff l phys)⟩

/-- One finite atlas price transports both fields of the same global
packet. It is chosen from the physical windows before the centers, native
radius, solving width, observation width, and global packet. -/
theorem Smoothing.BufferedScalarAtlas.exists_packet_pair_observation_bounds [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (body : «ι» → Set M) (closed : ∀ i, IsClosed (body i))
    (inside : ∀ i, body i ⊆ (A.chart i).source) (g : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ c (s : {a : ℝ // 0 < a}), (s : ℝ) ≤ 1 → ∀ i b z,
      z ∈ A.observationSet c s b → (A.nativeCharts c s b).symm z ∈ body i →
      ∀ (WR WI : M → Y), ContMDiff IM IY ∞ WR → ContMDiff IM IY ∞ WI →
      ∀ (w v price : ℝ), 0 ≤ v → v ≤ 1 →
      let d := A.nativeCharts c s b
      let e := A.nativeCharts c s i
      let P := packetWidthPrice price w v g
      NativePacketBound e (e (d.symm z)) g v WR P →
      NativePacketBound e (e (d.symm z)) g v WI P →
      NativePacketBound d z g v WR (packetTransitionPrice T g * P) ∧
      NativePacketBound d z g v WI (packetTransitionPrice T g * P) := by
  obtain ⟨T,hT,transition⟩ := A.exists_packet_transition_price body closed inside g
  refine ⟨T,hT,?_⟩
  intro c s hs i b z hz mem WR WI hR hI w v price hv hv1 d e P boundR boundI
  have he := nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
  have hd := nativeChart_mem_maximalAtlas (A.smoothChart b) (c b) s
  have obs : z ∈ d.target := nativeOuterCutoff_support_in_chart (A.supportCutoff b) _ _ hz
  have src : d.symm z ∈ e.source := inside i mem
  have tr := transition c s hs i b z hz mem
  exact ⟨nativePacketBound_chart_transition e d he hd WR hR z obs src g v hv hv1 T P hT tr boundR,
    nativePacketBound_chart_transition e d he hd WI hI z obs src g v hv hv1 T P hT tr boundI⟩

/-- The two covariant arguments of a metric component in a second chart are
the actual Jacobian applied to the two fixed observation vectors. -/
theorem quarticPacketComponent_chart_transition (e d : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (H : TensorSection (I := IM) (M := M)) (z a b : X) (hz : z ∈ d.target) (hc : d.symm z ∈ e.source) :
    let R := (e : M → X) ∘ (d.symm : X → M)
    quarticPacketComponent d a b H z =
      quarticPacketComponent e (fderiv ℝ R z a) (fderiv ℝ R z b) H (R z) := by
  intro R
  let x := d.symm z
  have self (u w : TangentSpace IM x) :
      quarticPacketComponent e (forwardChartFrame e x u) (forwardChartFrame e x w) H (e x) =
        H x u w := by
    have transport {y : M} (hy : y=x) (v₁ v₂ : TangentSpace IM y) :
        H y v₁ v₂ = H x (hy ▸ v₁) (hy ▸ v₂) := by subst y; rfl
    have hx : x ∈ e.source := hc
    have slot (v : TangentSpace IM x) :
        ((e.left_inv hx) ▸ backwardChartFrame e (e x) (forwardChartFrame e x v) : TangentSpace IM x) = v :=
      (maximalChartFrame_symm_apply he hx (forwardChartFrame e x v)).symm.trans
        ((maximalChartFrame he hx).symm_apply_apply v)
    change H (e.symm (e x))
      (backwardChartFrame e (e x) (forwardChartFrame e x u))
      (backwardChartFrame e (e x) (forwardChartFrame e x w)) = H x u w
    exact (transport (e.left_inv hx) _ _).trans
      (congrArg₂ (fun v t : TangentSpace IM x => H x v t) (slot u) (slot w))
  rw [← maximalChartTransition_apply he hd hz hc a, ← maximalChartTransition_apply he hd hz hc b]
  exact (self (backwardChartFrame d z a) (backwardChartFrame d z b)).symm

/-- Transform the solution's metric path along each of its two actual global
fields. The carrier is composed once and the principal and transport each
receive the same two changing tangent vectors. -/
theorem packet_demodulation_chart_transition (e d : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (F WR WI : M → Y) (σ w : ℝ) (carrier : X → ℂ) (principal transport : X → X → X → ℂ)
    (z a b : X) (hz : z ∈ d.target) (hc : d.symm z ∈ e.source) :
    let R := (e : M → X) ∘ (d.symm : X → M)
    let J := fderiv ℝ R z
    let γ := fun (c : OpenPartialHomeomorph M X) (x u v : X) (W : M → Y) (t : ℝ) ↦
      quarticPacketComponent c u v (inducedMetric (I := IM) (fun y ↦ F y + t • W y)) x
    (∀ u v, (carrier (R z))⁻¹ * (Complex.ofReal (deriv (γ e (R z) u v WR : ℝ → ℝ) (0 : ℝ)) +
      Complex.I * Complex.ofReal (deriv (γ e (R z) u v WI : ℝ → ℝ) (0 : ℝ))) =
      (σ : ℂ) * (principal (R z) u v + (w : ℂ) * transport (R z) u v)) →
    (carrier (R z))⁻¹ * (Complex.ofReal (deriv (γ d z a b WR : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ d z a b WI : ℝ → ℝ) (0 : ℝ))) =
      (σ : ℂ) * (principal (R z) (J a) (J b) + (w : ℂ) * transport (R z) (J a) (J b)) := by
  intro R J γ source
  have path (W : M → Y) : γ d z a b W = γ e (R z) (J a) (J b) W := by
    funext t
    exact quarticPacketComponent_chart_transition e d he hd _ z a b hz hc
  rw [path WR,path WI]
  exact source (J a) (J b)

/-- The covariant transport price contains both Jacobians. The inner sum is
the price for composition of the source tensor and the first slot, the outer
sum accounts for the second slot. -/
def packetTransportPrice (T : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) *
    (∑ q ∈ Finset.range (i+1), (i.choose q : ℝ) * ((q.factorial : ℝ) * T^q) * T^(i-q+1)) * T^(k-i+1)

/-- Transfer weighted fixed-slot transport errors from the solving coordinates.
The source is the real, already oscillatory wavelength-times-transport
bilinear tensor. Only its derivatives up to k and the actual transition
through k+1 enter the observed error. -/
theorem packetTransport_chart_jet {Ω U : Set X} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (R : X → X) (hR : ContDiffOn ℝ ∞ R U) (maps : MapsTo R U Ω)
    (G : X → ChartForm X) (hG : ContDiffOn ℝ ∞ G Ω) (z : X) (hz : z ∈ U)
    (k : ℕ) (v T C : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (transition : ∀ p, 1 ≤ p → p ≤ k+1 → ‖iteratedFDeriv ℝ p R z‖ ≤ T^p)
    (source : ∀ q ≤ k, ∀ a b : X, v^q * ‖iteratedFDeriv ℝ q (fun y ↦ G y a b) (R z)‖ ≤ C * ‖a‖ * ‖b‖)
    (a b : X) :
    v^k * ‖iteratedFDeriv ℝ k (fun y ↦ G (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)) z‖ ≤
      (packetTransportPrice T k * C) * (‖a‖*‖b‖) := by
  let P := C / v^k
  have pos := pow_pos hv k
  have hP : 0 ≤ P := div_nonneg hC pos.le
  have outer (q : ℕ) (hq : q ≤ k) : ‖iteratedFDerivWithin ℝ q G Ω (R z)‖ ≤ P := by
    rw [iteratedFDerivWithin_of_isOpen q hΩ (maps hz)]
    apply (le_div_iff₀ pos).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hv.le hv1 hq) (norm_nonneg _)).trans
      (weighted_bilinear_jet_norm_le ((hG.contDiffAt (hΩ.mem_nhds (maps hz))).of_le (by simp))
        hv hC (source q hq))
  have compose (q : ℕ) (hq : q ≤ k) :
      ‖iteratedFDeriv ℝ q (G ∘ R) z‖ ≤ ((q.factorial : ℝ) * T^q) * P := by
    rw [← iteratedFDerivWithin_of_isOpen q hU hz]
    have bd := norm_iteratedFDerivWithin_comp_le hG hR (n := q) (by simp) hΩ.uniqueDiffOn
      hU.uniqueDiffOn maps hz (C := P) (D := T) (fun p hp ↦ outer p (hp.trans hq))
      (fun p hp hpq ↦ by rw [iteratedFDerivWithin_of_isOpen p hU hz]; exact transition p hp (by omega))
    exact bd.trans_eq (by ring)
  let J := fderiv ℝ R
  have regJ : ContDiffOn ℝ ∞ J U := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hR).2
  let B := fun y ↦ (G (R y)).bilinearComp (J y) (J y)
  have regB : ContDiffOn ℝ ∞ B U := chartForm_pullback_contDiffOn (hG.comp hR maps) regJ
  have innerBound (i : ℕ) (hi : i ≤ k) :
      (∑ q ∈ Finset.range (i+1), (i.choose q : ℝ) * ‖iteratedFDeriv ℝ q (G ∘ R) z‖ *
        ‖iteratedFDeriv ℝ (i-q) J z‖) ≤
      (∑ q ∈ Finset.range (i+1), (i.choose q : ℝ) * ((q.factorial : ℝ) * T^q) * T^(i-q+1)) * P := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q hq
    have hqi := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    have jac : ‖iteratedFDeriv ℝ (i-q) J z‖ ≤ T^(i-q+1) := by
      dsimp only [J]
      rw [norm_iteratedFDeriv_fderiv]
      exact transition _ (by omega) (by omega)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (compose q (hqi.trans hi))
      (show (0 : ℝ) ≤ (i.choose q : ℝ) by positivity))
      jac (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have full : ‖iteratedFDeriv ℝ k B z‖ ≤ packetTransportPrice T k * P := by
    apply (bilinearPullback_jet_le hU hz (hG.comp hR maps) regJ k).trans
    unfold packetTransportPrice
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have jac : ‖iteratedFDeriv ℝ (k-i) J z‖ ≤ T^(k-i+1) := by
      dsimp only [J]
      rw [norm_iteratedFDeriv_fderiv]
      exact transition _ (by omega) (by omega)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (innerBound i hik)
      (show (0 : ℝ) ≤ (k.choose i : ℝ) by positivity))
      jac (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have atB : ContDiffAt ℝ k B z := (regB.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have slot := bilinear_coefficient_jet_norm_le atB a b
  calc
    _ ≤ v^k * (‖iteratedFDeriv ℝ k B z‖ * ‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left slot pos.le
    _ ≤ v^k * ((packetTransportPrice T k * P) * ‖a‖ * ‖b‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right full
        (norm_nonneg a)) (norm_nonneg b)) pos.le
    _ = _ := by dsimp [P]; field_simp [pos.ne'] <;> ring

/-- Source data are all expressed in a single solving chart. The real
bilinear coefficient is the actual wavelength-times-carried transport that
occurs in the metric equation of the two global fields. -/
structure QuarticSourceMode (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (F : M → Y) (V : QuarticModeField n M) (σ w : ℝ) where
  carrier : X → ℂ
  principal : X → X → X → ℂ
  transport : X → X → X → ℂ
  error : X → ChartForm X
  smoothError : ContDiffOn ℝ ∞ error Ω
  error_apply : ∀ y ∈ Ω, ∀ u t, error y u t = w * (carrier y * transport y u t).re
  nonzero : ∀ y ∈ Ω, carrier y ≠ 0
  metric : ∀ y ∈ Ω, ∀ u t,
    let γ := fun (W : M → Y) (r : ℝ) ↦
      quarticPacketComponent e u t (inducedMetric (I := IM) (fun x ↦ F x + r • W x)) y
    (carrier y)⁻¹ * (Complex.ofReal (deriv (γ V.realField : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ V.imagField : ℝ → ℝ) (0 : ℝ))) =
      (σ : ℂ) * (principal y u t + (w : ℂ) * transport y u t)

/-- Bilinear form of the coordinate Levi-Civita transport of the actual
solving-chart map and covector representative. -/
def packetLeviCivitaForm (G : X → Y) (C : X → X) (y : X) : ChartForm X := by
  let D := fderiv ℝ G y
  let H := fderiv ℝ (fderiv ℝ G) y
  let L (a b : X) := inner ℝ (fderiv ℝ C y a) b + inner ℝ (fderiv ℝ C y b) a -
    2 * inner ℝ ((«D».adjoint.comp «D»).inverse («D».adjoint (H a b))) (C y)
  exact (LinearMap.mk₂ ℝ L (by
    intro a b d
    simp only [L,map_add,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
    ring) (by
    intro r a b
    simp only [L,map_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
    ring) (by
    intro a b d
    simp only [L,map_add,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
    ring) (by
    intro r a b
    simp only [L,map_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
    ring)).toContinuousBilinearMap

/-- Construct the source tensor from the actual two covector fields in the
integer solve. Smoothness only uses the scalar fixed-slot ER output. -/
def QuarticSourceMode.of_leviCivita (e : OpenPartialHomeomorph M X) (Ω : Set X)
    (F : M → Y) (V : QuarticModeField n M) (σ w : ℝ) (CR CI : X → X)
    (carrier : X → ℂ) (principal : X → X → X → ℂ) :
    let G := F ∘ (e.symm : X → M)
    let LR := packetLeviCivitaForm G CR
    let LI := packetLeviCivitaForm G CI
    let tr := fun y a b ↦ ((LR y a b : ℝ) : ℂ) + Complex.I * ((LI y a b : ℝ) : ℂ)
    (∀ u t : X, ContDiffOn ℝ ∞ (fun y ↦ w * (carrier y * tr y u t).re) Ω) →
    (∀ y ∈ Ω, carrier y ≠ 0) →
    (∀ y ∈ Ω, ∀ u t,
      let γ := fun (W : M → Y) (r : ℝ) ↦
        quarticPacketComponent e u t (inducedMetric (I := IM) (fun x ↦ F x + r • W x)) y
      (carrier y)⁻¹ * (Complex.ofReal (deriv (γ V.realField : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ V.imagField : ℝ → ℝ) (0 : ℝ))) =
        (σ : ℂ) * (principal y u t + (w : ℂ) * tr y u t)) →
    QuarticSourceMode e Ω F V σ w := by
  intro G LR LI tr smooth nonzero metric
  let err := fun y ↦ (w * (carrier y).re) • LR y - (w * (carrier y).im) • LI y
  have slot (a b : X) : (fun y ↦ err y a b) = (fun y ↦ w * (carrier y * tr y a b).re) := by
    funext y
    change (w * (carrier y).re) * LR y a b - (w * (carrier y).im) * LI y a b =
      w * (carrier y * (((LR y a b : ℝ) : ℂ) + Complex.I * ((LI y a b : ℝ) : ℂ))).re
    simp [Complex.mul_re,Complex.mul_im] <;> ring
  refine ⟨carrier,principal,tr,err,?_,fun y _ a b ↦ congrFun (slot a b) y,nonzero,metric⟩
  apply contDiffOn_clm_apply.mpr
  intro a
  apply contDiffOn_clm_apply.mpr
  intro b
  rw [slot]
  exact smooth a b

/-- The native scalar transport solver pays at its fastest wavelength w.
Changing to v may enlarge the order-k table but does not introduce a
position-to-velocity factor in the already-carried scalar error. -/
theorem packetTransport_width_conversion {w v B t : ℝ} (hw : 0 < w) (hv : 0 ≤ v)
    (hB : 0 ≤ B) {q k : ℕ} (hq : q ≤ k) (source : w^q * t ≤ B) :
    v^q * t ≤ max 1 ((v/w)^k) * B := by
  have ratio := div_nonneg hv hw.le
  have weight : (v/w)^q ≤ max 1 ((v/w)^k) := by
    rcases le_total (v/w) 1 with small | large
    · exact (pow_le_one₀ ratio small).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ large hq).trans (le_max_right _ _)
  calc
    _ = (v/w)^q * (w^q * t) := by
      rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hw.ne']
    _ ≤ (v/w)^q * B := mul_le_mul_of_nonneg_left source (pow_nonneg ratio q)
    _ ≤ _ := mul_le_mul_of_nonneg_right weight hB

/-- Pull the source equation and its priced scalar jets to an open observing
germ. The fixed data need only agree with the source carrier and the two-slot
principal in that germ. -/
theorem QuarticSourceMode.observed_germ {e d : OpenPartialHomeomorph M X}
    (he : e ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    {Ω : Set X} (hΩ : IsOpen Ω) {F : M → Y} {V : QuarticModeField n M} {σ w : ℝ}
    (Q : QuarticSourceMode e Ω F V σ w) {v T C fee : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (z a b : X) (k : ℕ) (hz : z ∈ d.target)
    (hc : d.symm z ∈ e.source) (hsolve : e (d.symm z) ∈ Ω)
    (carrier principal : X → ℂ)
    (transition : ∀ p, 1 ≤ p → p ≤ k+1 → ‖iteratedFDeriv ℝ p ((e : M → X) ∘ d.symm) z‖ ≤ T^p)
    (sourceJet : ∀ q ≤ k, ∀ u t : X, v^q * ‖iteratedFDeriv ℝ q
      (fun y ↦ Q.error y u t) (e (d.symm z))‖ ≤ C * ‖u‖ * ‖t‖)
    (paid : packetTransportPrice T k * C ≤ fee)
    (symbols : ∀ᶠ y in 𝓝 z, let R := (e : M → X) ∘ (d.symm : X → M)
      carrier y = Q.carrier (R y) ∧ principal y = Q.principal (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)) :
    Nonempty (QuarticModeGerm V F d a b z k σ v w (fee * (‖a‖*‖b‖)) carrier principal) := by
  let R := (e : M → X) ∘ (d.symm : X → M)
  let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
  have ho : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have hR : ContDiffOn ℝ ∞ R U := maximalTransition_contDiffOn he hd
  obtain ⟨S,sub,hS,hzS⟩ := mem_nhds_iff.mp symbols
  let O := (U ∩ R ⁻¹' Ω) ∩ S
  have openO : IsOpen O := (hR.continuousOn.isOpen_inter_preimage ho hΩ).inter hS
  have mem : z ∈ O := ⟨⟨⟨hz,hc⟩,hsolve⟩,hzS⟩
  have inc : O ⊆ U := fun _ hy ↦ hy.1.1
  have maps : MapsTo R O Ω := fun _ hy ↦ hy.1.2
  let τ := fun y ↦ Q.transport (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)
  let B := fun y ↦ (Q.error (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y)
  have reg := chartForm_pullback_contDiffOn (Q.smoothError.comp (hR.mono inc) maps)
    (((contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hR).2.mono inc)
  have eq : EqOn (fun y ↦ w * (carrier y * τ y).re) (fun y ↦ B y a b) O := by
    intro y hy
    change w * (carrier y * τ y).re = B y a b
    rw [(sub hy.2).1]
    exact (Q.error_apply _ (maps hy) _ _).symm
  let jet : QuarticComponentJet (fun y ↦ w * (carrier y * τ y).re) z k v (fee * (‖a‖*‖b‖)) := by
    refine ⟨O,openO,mem,?_,?_⟩
    · exact ((((reg.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr eq).of_le (by simp)) z mem
    · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k mem,iteratedFDerivWithin_of_isOpen k openO mem]
      exact (packetTransport_chart_jet hΩ openO R (hR.mono inc) maps Q.error Q.smoothError z mem
        k v T C hv hv1 hT hC transition sourceJet a b).trans
        (mul_le_mul_of_nonneg_right paid (mul_nonneg (norm_nonneg a) (norm_nonneg b)))
  refine ⟨⟨τ,jet,?_,?_⟩⟩
  · intro y hy
    change y ∈ O at hy
    rw [(sub hy.2).1]
    exact Q.nonzero _ (maps hy)
  · intro y hy γ
    change y ∈ O at hy
    rw [(sub hy.2).1,(sub hy.2).2]
    exact packet_demodulation_chart_transition e d he hd F V.realField V.imagField σ w
      Q.carrier Q.principal Q.transport y a b (inc hy).1 (inc hy).2 (Q.metric _ (maps hy))

/-- For every observation of the same pair of global fields, obtain the
velocity table and the demodulated metric germ from the solving chart alone.
The fee for the value and velocity is the full wavelength conversion; the
fee for the covariant transport uses its two Jacobian factors. -/
theorem QuarticComponentData.modeReady_of_source_packet
    [Fintype «ι»] {N : ℕ} («D» : QuarticComponentData n «ι» N) (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : {a : ℝ // 0 < a}) (i : «ι») (j : Fin N)
    (F : M → Y) (V : QuarticModeField n M) (σ v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (m : ℕ) (Ω : Set X) (hΩ : IsOpen Ω) (body : Set M) (closed : IsClosed body)
    (hR : tsupport V.realField ⊆ body) (hI : tsupport V.imagField ⊆ body)
    (inside : ∀ x ∈ body, x ∈ (A.nativeCharts c s i).source ∧ A.nativeCharts c s i x ∈ Ω)
    (Q : QuarticSourceMode (A.nativeCharts c s i) Ω F V σ («D».wavelength j))
    (T : ℝ) (hT : 1 ≤ T)
    (transition : ∀ b, ∀ z ∈ A.observationSet c s b, (A.nativeCharts c s b).symm z ∈ body →
      ∀ p, 1 ≤ p → p ≤ m+3 →
        ‖iteratedFDeriv ℝ p ((A.nativeCharts c s i) ∘ (A.nativeCharts c s b).symm) z‖ ≤ T^p)
    (hw : 0 < «D».wavelength j) (sourceA : ℝ) (sourceC : ℕ → ℝ) (hC : ∀ k ≤ m, 0 ≤ sourceC k)
    (sourceValue : ∀ x ∈ body, NativePacketBound (A.nativeCharts c s i) (A.nativeCharts c s i x)
      (m+2) v V.realField (packetWidthPrice sourceA («D».wavelength j) v (m+2)))
    (sourceJet : ∀ x ∈ body, ∀ k ≤ m, ∀ q ≤ k, ∀ u t : X,
      («D».wavelength j)^q * ‖iteratedFDeriv ℝ q (fun y ↦ («D».wavelength j) * (Q.carrier y * Q.transport y u t).re)
        (A.nativeCharts c s i x)‖ ≤
        sourceC k * ‖u‖ * ‖t‖)
    (fees : ∀ b, ∀ z ∈ A.observationSet c s b, (A.nativeCharts c s b).symm z ∈ body →
      packetTransitionPrice T (m+2) * packetWidthPrice sourceA («D».wavelength j) v (m+2) ≤ «D».packetValue b z j ∧
      ∀ k ≤ m, packetTransportPrice T k * (max 1 ((v / «D».wavelength j)^k) * sourceC k) ≤ «D».packetError b z k j)
    (symbols : ∀ b, ∀ z ∈ A.observationSet c s b, (A.nativeCharts c s b).symm z ∈ body →
      ∀ a d, ∀ᶠ y in 𝓝 z, let R := (A.nativeCharts c s i) ∘ (A.nativeCharts c s b).symm
        «D».carrier b j y = Q.carrier (R y) ∧ «D».principal b j a d y =
          Q.principal (R y) (fderiv ℝ R y a) (fderiv ℝ R y d))
    (outside : ∀ b y, y ∈ (A.nativeCharts c s b).target → (A.nativeCharts c s b).symm y ∉ body →
      «D».carrier b j y ≠ 0 ∧ ∀ u t, «D».principal b j u t y = 0)
    (nonnegative : ∀ b, ∀ z ∈ A.observationSet c s b, 0 ≤ «D».packetValue b z j ∧
      ∀ k ≤ m, 0 ≤ «D».packetError b z k j) :
    «D».ModeReady (A.nativeCharts c s) (A.observationSet c s) F σ v m j V := by
  have atlas (a : «ι») := nativeChart_mem_maximalAtlas (A.smoothChart a) (c a) s
  have subset (a : «ι») : A.observationSet c s a ⊆ (A.nativeCharts c s a).target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff a) _ _
  apply «D».modeReady_of_closed_body (A.nativeCharts c s) (A.observationSet c s) subset
    F σ v m j V body closed hR hI outside nonnegative
  intro b z hz hb
  have xy := inside _ hb
  have cost := fees b z hz hb
  have bound := nativePacketBound_chart_transition _ _ (atlas i) (atlas b) V.realField V.realSmooth
    z (subset b hz) xy.1 (m+2) v hv.le hv1 T _ hT (transition b z hz hb) (sourceValue _ hb)
  refine ⟨⟨bound.1.trans cost.1,fun k hk ↦ (bound.2 k hk).trans cost.1⟩, ?_⟩
  intro k hk a d
  let L := max 1 ((v / «D».wavelength j)^k)
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  apply Q.observed_germ (atlas i) (atlas b) hΩ hv hv1 (zero_le_one.trans hT) (mul_nonneg hL (hC k hk))
    z a d k (subset b hz) xy.1 xy.2 («D».carrier b j) («D».principal b j a d)
    (fun p h1 hp ↦ transition b z hz hb p h1 (by omega)) _ (cost.2 k hk) (symbols b z hz hb a d)
  intro q hq u t
  let y₀ := A.nativeCharts c s i ((A.nativeCharts c s b).symm z)
  have same : (fun y ↦ Q.error y u t) =ᶠ[𝓝 y₀]
      fun y ↦ («D».wavelength j) * (Q.carrier y * Q.transport y u t).re :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds xy.2) (fun y hy ↦ Q.error_apply y hy u t)
  rw [(same.iteratedFDeriv ℝ q).eq_of_nhds]
  exact (packetTransport_width_conversion hw hv.le
    (mul_nonneg (mul_nonneg (hC k hk) (norm_nonneg u)) (norm_nonneg t)) hq
    (sourceJet _ hb k hk q hq u t)).trans_eq (by dsimp [L]; ring)

end CriticalEmbedding.Convergence
end
