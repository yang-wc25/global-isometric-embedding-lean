import CriticalEmbedding.Feedback.HistoryAngularWidth
import CriticalEmbedding.Feedback.HistoryTwoTaylor
import CriticalEmbedding.Feedback.HistoryFlightTrack
import CriticalEmbedding.Feedback.FlightSignedSeries

/-! The actual diagonal polynomial of one signed physical row.
For an active ray the width Taylor formula is applied at the shifted
centre, then the centre expansion returns to the observation. For a
remote ray all terms of the uncut diagonal polynomial are retained. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}
local notation "Cov" => StrongDual ℝ S
local notation "Phase" => (ℝ × X)

namespace Coefficients
variable (E₀ : G.Coefficients a t)

variable (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))

private theorem centre_germ (j : ℕ) (y z : X) (hz : z ∈ «D».domain) :
    (G.mother pol a).toTaylor.centerAmplitude t j y =ᶠ[𝓝 z] E₀.priorCentre j y := by
  filter_upwards [«D».openDomain.mem_nhds hz] with x hx
  exact E₀.prior_centre_eq pol j y x hx

include E₀ in
theorem history_read_smooth (j r : ℕ) (y z : X) (hz : z ∈ «D».domain) :
    ContDiffAt ℝ ∞ (G.nativeReading pol a t j r y) z := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => X) Cov (fun _ => -y)
  let g := E₀.priorCentre j y
  let h := fun x => (G.transport a) (((r.factorial:ℝ)⁻¹) • ev (iteratedFDeriv ℝ r g x))
  have sh : ContDiff ℝ ∞ h := (G.transport a).contDiff.comp
    ((ev.contDiff.comp ((E₀.prior_centre_smooth j y).iteratedFDeriv_right
      (i:=r) (m:=∞) (by simp))).const_smul _)
  refine sh.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [«D».openDomain.mem_nhds hz] with x hx
  change (G.transport a) (((r.factorial:ℝ)⁻¹) •
    iteratedFDeriv ℝ r ((G.mother pol a).toTaylor.centerAmplitude t j y) x (fun _ => -y)) = h x
  rw [((E₀.centre_germ pol j y x hx).iteratedFDeriv ℝ r).eq_of_nhds] <;> rfl

theorem history_centre_series (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (j q : ℕ) (d : ℝ) (y z : X) (hz : z ∈ «D».domain) :
    frechetTaylor (E₀.priorCentre j y) q z (d • (-y)) =
      ∑ r ∈ Finset.range (q+1), d^r • G.nativeReading pol a t j r y z := by
  rw [← G.native_center_series pol a t j z y d q,transport]
  change _ = frechetTaylor ((G.mother pol a).toTaylor.centerAmplitude t j y) q z (d • (-y))
  unfold frechetTaylor
  apply Finset.sum_congr rfl
  intro r _
  rw [((E₀.centre_germ pol j y z hz).iteratedFDeriv ℝ r).eq_of_nhds]

#print axioms history_read_smooth
#print axioms history_centre_series
end Coefficients

def remoteHistoryFee (q N : ℕ) (c B : ℝ) : ℝ :=
  let b := 1*B*Real.exp (1+1/(2*c))
  (((q+1:ℕ):ℝ)*(((q+1:ℕ):ℝ)*b))*flightPowerFee N (c/2)

theorem remote_history_nonneg (q N : ℕ) (c B : ℝ) (nn : 0 ≤ B) :
    0 ≤ remoteHistoryFee q N c B := by
  have hn := flight_power_nonneg N (c/2)
  dsimp only [remoteHistoryFee]
  positivity

namespace Coefficients
variable (E₀ : G.Coefficients a t)
  (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))

/-- The complete uncut polynomial on the remote branch. The actual
radius ρ gives N additional powers, without assuming any spatial
derivative control outside the physical room. -/
theorem history_remote_series (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (v d : Pos) (small : (d:ℝ)/(v:ℝ) ≤ 1)
    (ℓ q N b : ℕ) {c B mass ρ : ℝ} (hc : 0 < c) (nn : 0 ≤ B) (hr : 0 < ρ)
    (law : G.law₀.real univ ≤ mass)
    (raw : ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ y : X, ∀ k ≤ b+q,
      ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k E₀.historyTensor ((θ.val,(0,x)),y)‖ ≤
        B*Real.exp (-c*‖y‖^2))
    (z : X) (hz : z ∈ «D».domain) (y : X) (out : 1 ≤ ρ*‖y‖) :
    let p := fun x => ∑ j ∈ Finset.range (q+1), (d:ℝ)^j •
      ∑ r ∈ Finset.range (q-j+1), (d:ℝ)^r • G.nativeReading pol a t j r y x
    ContDiffAt ℝ ∞ p z ∧ ((v:ℝ)^ℓ*(v:ℝ)^b)*‖iteratedFDeriv ℝ b p z‖ ≤
      remoteHistoryFee q N c (B*mass)*ρ^N*Real.exp (-((c/2)/2)*‖y‖^2) := by
  intro p
  let base := 1*(B*mass)*Real.exp (1+1/(2*c))
  let g := Real.exp (-(c/2)*‖y‖^2)
  let row := fun j r => G.nativeReading pol a t j r y
  let block := fun j (x : X) => ∑ r ∈ Finset.range (q-j+1), (d:ℝ)^r • row j r x
  have norm : ‖(G.transport a).toContinuousLinearMap‖ ≤ 1 := by
    rw [transport]
    exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Cov)
  have hm : 0 ≤ mass := measureReal_nonneg.trans law
  have nb : 0 ≤ base := by unfold base; positivity
  have ng : 0 ≤ g := (Real.exp_pos _).le
  have lines (j : ℕ) (hj : j ≤ q) (r : ℕ) (hr : r ≤ q-j) :
      ((v:ℝ)^(ℓ+j+r)*(v:ℝ)^b)*‖iteratedFDeriv ℝ b (row j r) z‖ ≤ base*g :=
    G.native_history_price pol a t E₀ v ℓ j r b nn hc norm law
      (fun θ x hx u k hk => raw θ x hx u k (by omega)) z hz y b le_rfl
  have each (j : ℕ) (hj : j ≤ q) := flight_bounded_series v d small (ℓ+j) b (q-j) z
    (row j) (mul_nonneg nb ng) (fun r _ => E₀.history_read_smooth pol j r y z hz) (lines j hj)
  let D₀ := ((q+1:ℕ):ℝ)
  have dn : 0 ≤ D₀ := Nat.cast_nonneg _
  have upper (j : ℕ) (hj : j ≤ q) :
      ((v:ℝ)^(ℓ+j)*(v:ℝ)^b)*‖iteratedFDeriv ℝ b (block j) z‖ ≤ D₀*(base*g) :=
    (each j hj).2.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.sub_le q j) 1)) (mul_nonneg nb ng))
  have total := flight_bounded_series v d small ℓ b q z block (mul_nonneg dn (mul_nonneg nb ng))
    (fun j hj => (each j hj).1) upper
  refine ⟨total.1,total.2.trans ?_⟩
  rw [← mul_assoc D₀ base,← mul_assoc]
  exact flight_remote_power N (mul_nonneg dn (mul_nonneg dn nb)) (half_pos hc)
    (norm_nonneg _) hr.le out

#print axioms history_remote_series
end Coefficients

def activeHistoryFee (q : ℕ) (c B T : ℝ) : ℝ :=
  T+B+((q+1:ℕ):ℝ)*(B*flightPowerFee (q+1) c)

theorem active_history_nonneg (q : ℕ) (c B T : ℝ) (nn : 0 ≤ B) (tn : 0 ≤ T) :
    0 ≤ activeHistoryFee q c B T :=
  add_nonneg (add_nonneg tn nn) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg nn
    (flight_power_nonneg _ _)))

private theorem active_fees {x y a b B T : ℝ} (q : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hab : a ≤ b)
    (nn : 0 ≤ B) (tn : 0 ≤ T) (c : ℝ) :
    T*(y*a)+B*a*x+((q+1:ℕ):ℝ)*(B*flightPowerFee (q+1) c)*x*b ≤
      activeHistoryFee q c B T*(x+y)*b := by
  let U := ((q+1:ℕ):ℝ)*(B*flightPowerFee (q+1) c)
  have nb := ha.trans hab
  have un : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg nn (flight_power_nonneg _ _))
  have left : T*(y*a) ≤ T*((x+y)*b) := mul_le_mul_of_nonneg_left
    (mul_le_mul (le_add_of_nonneg_left hx) hab ha (add_nonneg hx hy)) tn
  have mid : B*a*x ≤ B*((x+y)*b) := by
    rw [mul_right_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_right hy) hab ha (add_nonneg hx hy)) nn
  have right : U*x*b ≤ U*((x+y)*b) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy) nb) un
  apply (add_le_add (add_le_add left mid) right).trans_eq
  change _ = (T+B+U)*(x+y)*b
  ring

private theorem shifted_add_charge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g h : X → V) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (w z : X) (sh : ContDiffAt ℝ ∞ h z) (k : ℕ) {s A B C : ℝ} (hs : 0 ≤ s)
    (left : s*‖iteratedFDeriv ℝ k f (w+z)‖ ≤ A)
    (mid : s*‖iteratedFDeriv ℝ k g (w+z)‖ ≤ B)
    (right : s*‖iteratedFDeriv ℝ k h z‖ ≤ C) :
    s*‖iteratedFDeriv ℝ k (fun x => f (w+x)+g (w+x)+h x) z‖ ≤ A+B+C := by
  have sh₀ : ContDiff ℝ ∞ (fun x => (f+g) (w+x)) :=
    (sf.add sg).comp (contDiff_const.add contDiff_id)
  change s*‖iteratedFDeriv ℝ k ((fun x => (f+g) (w+x))+h) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (sh₀.contDiffAt.of_le (by simp)) (sh.of_le (by simp)),
    iteratedFDeriv_comp_add_left,iteratedFDeriv_add_apply (sf.contDiffAt.of_le (by simp))
      (sg.contDiffAt.of_le (by simp))]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs).trans
  rw [mul_add]
  refine add_le_add ?_ right
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs).trans
  rw [mul_add]
  exact add_le_add left mid

namespace Coefficients
variable (E₀ : G.Coefficients a t)
  (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))

/-- Active ray. Expand in width at the destination, then move each
coefficient back along the same segment. -/
theorem history_active_series (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (v d : Pos) (ℓ q N b : ℕ) {c B mass ρ T : ℝ}
    (hc : 0 < c) (nn : 0 ≤ B) (hr : 0 < ρ) (tn : 0 ≤ T)
    (law : G.law₀.real univ ≤ mass)
    (z y : X) (path : ∀ s ∈ Icc (0:ℝ) (d:ℝ), z-s • y ∈ «D».domain)
    (raw : ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ k ≤ b+(q+1),
      ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k E₀.historyTensor ((θ.val,(s,x)),y)‖ ≤
        B*Real.exp (-c*‖y‖^2))
    (cut : let rem := fun x : X => E₀.cutAngularMean ρ (((d:ℝ),x),y) - E₀.cutAngularMean 0 (((d:ℝ),x),y)
      ContDiff ℝ ∞ rem ∧ ((v:ℝ)^ℓ*(v:ℝ)^b)*‖iteratedFDeriv ℝ b rem (z-(d:ℝ) • y)‖ ≤
        T*(ρ^N*Real.exp (-c*‖y‖^2))) :
    let err := fun x : X => E₀.cutAngularMean ρ (((d:ℝ),x-(d:ℝ) • y),y) -
      ∑ j ∈ Finset.range (q+1), (d:ℝ)^j •
        ∑ r ∈ Finset.range (q-j+1), (d:ℝ)^r • G.nativeReading pol a t j r y x
    ((v:ℝ)^ℓ*(v:ℝ)^b)*‖iteratedFDeriv ℝ b err z‖ ≤
      activeHistoryFee q c (B*mass) T*(((d:ℝ)/(v:ℝ))^(q+1)+ρ^N)*Real.exp (-(c/2)*‖y‖^2) := by
  intro err
  let g := Real.exp (-c*‖y‖^2)
  let w := -((d:ℝ) • y)
  have shift (x : X) : w+x = x-(d:ℝ) • y := by rw [add_comm w,sub_eq_add_neg] <;> rfl
  have pass := path d ⟨d.property.le,le_rfl⟩
  have hz : z ∈ «D».domain := by simpa using path 0 ⟨le_rfl,d.property.le⟩
  have hm : 0 ≤ mass := measureReal_nonneg.trans law
  have gn : 0 ≤ g := (Real.exp_pos _).le
  let f := fun p : Phase => E₀.cutAngularMean 0 (p,y)
  let cutter := fun x : X => E₀.cutAngularMean ρ (((d:ℝ),x),y) - f ((d:ℝ),x)
  let width := fun x : X => f ((d:ℝ),x) - frechetTaylor f q (0,x) ((d:ℝ),0)
  let tail := fun j (x : X) => E₀.priorCentre j y (x-(d:ℝ) • y) -
    frechetTaylor (E₀.priorCentre j y) (q-j) x ((d:ℝ) • (-y))
  let rear := fun x => ∑ j ∈ Finset.range (q+1), (d:ℝ)^j • tail j x
  have middle := E₀.prior_width_remainder v d ℓ q b (z-(d:ℝ) • y) y (mul_nonneg nn gn) law
    (fun s hs θ => raw s hs θ _ pass _ le_rfl)
  have each (j : ℕ) (hj : j ≤ q) := E₀.prior_centre_remainder v d ℓ j (q-j) b z y
    (mul_nonneg nn gn) law (fun s hs θ => raw 0 ⟨le_rfl,d.property.le⟩ θ _ (path s hs) _ (by omega))
  have pieces := flight_centre_series v d ℓ b q z tail (norm_nonneg y) hc (mul_nonneg nn hm)
    (fun j hj => (each j hj).1.contDiffAt) (fun j hj => (each j hj).2.trans_eq (by
      rw [mul_right_comm B g mass]))
  have germ : err =ᶠ[𝓝 z] fun x => cutter (w+x)+width (w+x)+rear x := by
    have moved : Continuous (fun x : X => x-(d:ℝ) • y) := continuous_id.sub continuous_const
    filter_upwards [«D».openDomain.mem_nhds hz,
      (moved.continuousAt (x:=z)).preimage_mem_nhds («D».openDomain.mem_nhds pass)] with x hx hy
    have round (j : ℕ) := E₀.history_centre_series pol transport j (q-j) d y x hx
    have back (j : ℕ) := E₀.prior_centre_eq pol j y _ hy
    have stop := E₀.uncut_width_series pol _ hy y d q
    simp only [err,cutter,width,tail,rear,f,shift,stop,back,round,smul_sub,Finset.sum_sub_distrib]
    abel
  rw [(germ.iteratedFDeriv ℝ b).eq_of_nhds]
  have head := cut.2
  have mid := middle.2
  rw [← shift z] at head mid
  have main := shifted_add_charge cutter width rear cut.1 middle.1 w z pieces.1 b
    (mul_nonneg (pow_nonneg v.property.le ℓ) (pow_nonneg v.property.le b)) head mid pieces.2
  apply main.trans
  rw [mul_right_comm B g mass]
  have weak : g ≤ Real.exp (-(c/2)*‖y‖^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (half_le_self hc.le)) (sq_nonneg _))
  exact active_fees q (pow_nonneg (div_nonneg d.property.le v.property.le) _) (pow_nonneg hr.le _)
    gn weak (mul_nonneg nn hm) tn c

#print axioms history_active_series
end Coefficients

def diagonalHistoryFee (q N : ℕ) (c B T : ℝ) : ℝ :=
  activeHistoryFee q c B T + remoteHistoryFee q N c B

theorem diagonal_history_nonneg (q N : ℕ) (c B T : ℝ) (nn : 0 ≤ B) (tn : 0 ≤ T) :
    0 ≤ diagonalHistoryFee q N c B T :=
  add_nonneg (active_history_nonneg _ _ _ _ nn tn) (remote_history_nonneg _ _ _ _ nn)

#print axioms active_history_nonneg
#print axioms remote_history_nonneg
#print axioms diagonal_history_nonneg

/-- A uniform bound for the physical amplitude minus its own native
moments of total degree at most q. The support lemma, both Taylor
estimates, and the large-offset gain all use this same width. -/
theorem Coefficients.history_diagonal_remainder (E₀ : G.Coefficients a t)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (v w d : Pos) (small : (d:ℝ)/(v:ℝ) ≤ 1) (cap : (d:ℝ) ≤ (G.plan a).cap)
    (cutoff : (G.menu a).cutoff = physicalGroundCutoff n)
    (hr : 0 < G.radius a d) (flight : (d:ℝ)*(2/G.radius a d) ≤ (w:ℝ))
    (tube : E₀.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (centre : X) (inner : «D».support ⊆ closedBall centre (8*(w:ℝ)))
    (outer : closedBall centre (16*(w:ℝ)) ⊆ «D».domain)
    (ℓ q N m : ℕ) {c B mass T : ℝ} (hc : 0 < c) (nn : 0 ≤ B) (tn : 0 ≤ T)
    (law : G.law₀.real univ ≤ mass)
    (raw : ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ y : X, ∀ k ≤ m+(q+1),
      ((v:ℝ)^ℓ*(v:ℝ)^k)*‖iteratedFDeriv ℝ k E₀.historyTensor ((θ.val,(s,x)),y)‖ ≤
        B*Real.exp (-c*‖y‖^2))
    (cut : ∀ x ∈ «D».domain, ∀ y : X, ∀ b ≤ m,
      let rem := fun u : X => E₀.cutAngularMean (G.radius a d) (((d:ℝ),u),y) -
        E₀.cutAngularMean 0 (((d:ℝ),u),y)
      ContDiff ℝ ∞ rem ∧ ((v:ℝ)^ℓ*(v:ℝ)^b)*‖iteratedFDeriv ℝ b rem x‖ ≤
        T*((G.radius a d)^N*Real.exp (-c*‖y‖^2))) :
    ∀ z ∈ «D».support, ∀ y : X, ∀ b ≤ m,
      let err := fun x => (G.transport a) (((G.mother pol a).atNativeCenter x).physicalAmplitude t y d) -
        ∑ j ∈ Finset.range (q+1), (d:ℝ)^j •
          ∑ r ∈ Finset.range (q-j+1), (d:ℝ)^r • G.nativeReading pol a t j r y x
      ((v:ℝ)^ℓ*(v:ℝ)^b)*‖iteratedFDeriv ℝ b err z‖ ≤
        diagonalHistoryFee q N c (B*mass) T*(((d:ℝ)/(v:ℝ))^(q+1)+(G.radius a d)^N)*
          Real.exp (-((c/2)/2)*‖y‖^2) := by
  intro z hz y b hb err
  let ρ := G.radius a d
  let p := fun x => ∑ j ∈ Finset.range (q+1), (d:ℝ)^j •
    ∑ r ∈ Finset.range (q-j+1), (d:ℝ)^r • G.nativeReading pol a t j r y x
  have nm := mul_nonneg nn (measureReal_nonneg.trans law)
  have nh := active_history_nonneg q c (B*mass) T nm tn
  have nl := remote_history_nonneg q N c (B*mass) nm
  have dp := pow_nonneg (div_nonneg d.property.le v.property.le) (q+1)
  have rp := pow_nonneg hr.le N
  rcases E₀.flight_amplitude_track pol w d cap cutoff hr flight tube centre inner outer z hz y with
    ⟨path,active⟩ | ⟨outside,remote⟩
  · have germ : err =ᶠ[𝓝 z] fun x => E₀.cutAngularMean ρ (((d:ℝ),x-(d:ℝ) • y),y) - p x := by
      filter_upwards [active] with x hx
      change (G.transport a) _ - p x = _
      rw [hx,transport] <;> rfl
    rw [(germ.iteratedFDeriv ℝ b).eq_of_nhds]
    have main := E₀.history_active_series pol transport v d ℓ q N b hc nn hr tn law z y path
      (fun s hs θ x hx k hk => raw s hs θ x hx y k (by omega))
      (cut _ (path d ⟨d.property.le,le_rfl⟩) y b hb)
    have weak : Real.exp (-(c/2)*‖y‖^2) ≤ Real.exp (-((c/2)/2)*‖y‖^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (half_le_self (half_pos hc).le))
        (sq_nonneg _))
    exact main.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right nl) (add_nonneg dp rp))
      weak (Real.exp_pos _).le (mul_nonneg (add_nonneg nh nl) (add_nonneg dp rp)))
  · have germ : err =ᶠ[𝓝 z] -p := by
      filter_upwards [remote] with x hx
      change (G.transport a) _ - p x = -p x
      rw [hx,map_zero,zero_sub]
    rw [(germ.iteratedFDeriv ℝ b).eq_of_nhds,iteratedFDeriv_neg_apply,norm_neg]
    have main := E₀.history_remote_series pol transport v d small ℓ q N b hc nn hr law
      (fun θ x hx u k hk => raw 0 ⟨le_rfl,d.property.le⟩ θ x hx u k (by omega))
      z («D».buffered hz) y outside
    exact main.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left nh) (le_add_of_nonneg_left dp) rp (add_nonneg nh nl))
      (Real.exp_pos _).le)

#print axioms Coefficients.history_diagonal_remainder
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
