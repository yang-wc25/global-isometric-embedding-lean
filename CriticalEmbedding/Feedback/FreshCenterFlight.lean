import CriticalEmbedding.Feedback.FreshCenterPlate
import CriticalEmbedding.Feedback.FreshCenterScale

noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology MatrixOrder ComplexOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {n m : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "X₀" => CriticalEmbedding.E n
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)
local notation "Pos₀" => {v : ℝ // 0 < v}


variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [SecondCountableTopology Θ]

local notation "T₀" => (((ℝ × (X₀ × Z)) × X₀) × X₀)

/-- The unclipped physical receiver; its arguments include the actual
moving centre rather than the frozen observation point. -/
def freshCenterFlight (E : T₀ → ℝ) (b t : ℝ) (point : Θ → Z)
    (a f : X₀ → ℝ) (h : ℝ) (p : X₀ × Θ) (x : X₀) : ℝ :=
  let z := x - (h*b) • p.1
  a z^2 * f z * E (((h,(z,t • point p.2)),x),p.1)

/-- The 3/4 plateau leaves a strict margin t₀/64 beyond the complete
closed t₀/8 mask. At each intermediate clock a centre lies on that
plateau or the full density is zero on a neighbourhood of that centre.
No fixed displacement bound is assumed for the Gaussian integration. -/
theorem fresh_center_active {o : X₀} {t₀ t : ℝ} (small : 0 < t₀) (tp : 0 < t)
    {P : Set Z} {point : Θ → Z} (marked : ∀ θ, point θ ∈ P)
    {a : X₀ → ℝ} (support : tsupport a ⊆ closedBall o (t₀/8))
    {E E₀ : T₀ → ℝ}
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → t⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀) (b h : ℝ) (x : X₀) (p : X₀ × Θ) :
    let z := x-(h*b) • p.1
    (a =ᶠ[𝓝 z] fun _ => 0) ∨
    (z ∈ ball o (3*(3*t₀/16)/4) ∧
      E =ᶠ[𝓝 (((h,(z,t • point p.2)),x),p.1)] E₀) := by
  intro z
  by_cases hit : z ∈ tsupport a
  · right
    have live : z ∈ ball o (3*(3*t₀/16)/4) :=
      closedBall_subset_ball (by linarith only [small]) (support hit)
    have addr : t⁻¹ • (t • point p.2) ∈ P := by
      rw [inv_smul_smul₀ tp.ne']
      exact marked p.2
    have inside : z ∈ closedBall o (3*(3*t₀/16)/4) := ball_subset_closedBall live
    exact ⟨live,plateau (z,t • point p.2) inside addr h x p.1⟩
  · left
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hit] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

theorem fresh_center_traverse {o : X₀} {t₀ t : ℝ} (small : 0 < t₀) (tp : 0 < t)
    {P : Set Z} {point : Θ → Z} (marked : ∀ θ, point θ ∈ P)
    {a : X₀ → ℝ} (support : tsupport a ⊆ closedBall o (t₀/8))
    {E E₀ : T₀ → ℝ}
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → t⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (b : ℝ) (f : X₀ → ℝ) (h d : ℝ) (hd : h*b=d) :
    freshCenterRow (freshCenterDressed E b (fun u => a u ^ 2*f u))
      (ContinuousLinearMap.inl ℝ X₀ Z) (fun θ => (0,t • point θ)) h d =
    freshCenterFlight E₀ b t point a f h := by
  subst d
  funext p x
  let z := x-(h*b) • p.1
  have same : ((0,t • point p.2) + (ContinuousLinearMap.inl ℝ X₀ Z) x -
      (ContinuousLinearMap.inl ℝ X₀ Z) ((h*b) • p.1)) = (z,t • point p.2) := by
    apply Prod.ext <;> simp [z]
  unfold freshCenterRow freshCenterDressed freshCenterFlight
  rw [same]
  rcases fresh_center_active small tp marked support plateau b h x p with dead|⟨_,live⟩
  · have az : a (x - (h*b) • p.1) = 0 := dead.eq_of_nhds
    simp [az]
  · rw [live.eq_of_nhds]

theorem fresh_center_masked_integrable {o : X₀} {t₀ t : ℝ} (small : 0 < t₀) (tp : 0 < t)
    {P : Set Z} {point : Θ → Z} (pt : Continuous point) (marked : ∀ θ, point θ ∈ P)
    (ν : Measure Θ) [IsFiniteMeasure ν]
    {a f : X₀ → ℝ} (cost : Continuous (fun u => a u ^ 2 * f u))
    (support : tsupport a ⊆ closedBall o (t₀/8))
    {E E₀ : T₀ → ℝ}
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → t⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    {x : X₀} {b A c h : ℝ} (an : 0 ≤ A) (cp : 0 < c)
    (smooth : ∀ p : X₀ × Z, ∀ Y : X₀, ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (paid : ∀ p : X₀ × Z, ∀ Y : X₀, ‖E (((h,p),x),Y)‖ ≤ A * Real.exp (-c*‖Y‖^2)) :
    Integrable (fun p => freshCenterFlight E₀ b t point a f h p x)
      ((volume : Measure X₀).prod ν) := by
  rw [←fresh_center_traverse small tp marked support plateau b f h (h*b) rfl]
  let g := fun u => a u ^ 2 * f u
  have cg : Continuous g := cost
  obtain ⟨K,hK⟩ := (isCompact_closedBall o (t₀/8)).exists_bound_of_continuousOn cg.continuousOn
  let B := max 0 K
  have bound (y : X₀) : ‖g y‖ ≤ B := by
    by_cases hy : y ∈ tsupport a
    · exact (hK y (support hy)).trans (le_max_right _ _)
    have vanish : g y = 0 := by simp [g,image_eq_zero_of_notMem_tsupport hy]
    rw [vanish,norm_zero]
    exact le_max_left _ _
  let loc := fun p : X₀ × Θ => (0,t • point p.2) + (ContinuousLinearMap.inl ℝ X₀ Z) x -
    (ContinuousLinearMap.inl ℝ X₀ Z) ((h*b) • p.1)
  have cl : Continuous loc := by unfold loc; fun_prop
  have meas : Continuous (fun p : X₀ × Θ => g (x-(h*b) • p.1) * E (((h,loc p),x),p.1)) := by
    apply Continuous.mul (cg.comp (show Continuous (fun p : X₀ × Θ => x-(h*b) • p.1) by fun_prop))
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (smooth (loc p) p.1).continuousAt.comp
      (f:=fun q : X₀ × Θ => (((h,loc q),x),q.1)) (by fun_prop)
  have env : Integrable (fun p : X₀ × Θ => B*A * Real.exp (-c*‖p.1‖^2))
      ((volume : Measure X₀).prod ν) :=
    ((integrable_floor_gaussian n cp).const_mul (B*A)).comp_fst ν
  apply env.mono' meas.aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖g (x-(h*b) • p.1) * E (((h,loc p),x),p.1)‖ ≤ _
  rw [norm_mul,mul_assoc B]
  exact mul_le_mul (bound _) (paid _ _) (norm_nonneg _) (le_max_left _ _)

theorem fresh_center_masked_sub {o : X₀} {t₀ t : ℝ} (small : 0 < t₀) (tp : 0 < t)
    {P : Set Z} {point : Θ → Z} (pt : Continuous point) (marked : ∀ θ, point θ ∈ P)
    (ν : Measure Θ) [IsFiniteMeasure ν]
    {a f g : X₀ → ℝ} (cf : Continuous (fun u => a u ^ 2 * f u))
    (cg : Continuous (fun u => a u ^ 2 * g u))
    (support : tsupport a ⊆ closedBall o (t₀/8))
    {E E₀ : T₀ → ℝ}
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → t⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    {x : X₀} {b A c h : ℝ} (an : 0 ≤ A) (cp : 0 < c)
    (smooth : ∀ p : X₀ × Z, ∀ Y : X₀, ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (paid : ∀ p : X₀ × Z, ∀ Y : X₀, ‖E (((h,p),x),Y)‖ ≤ A * Real.exp (-c*‖Y‖^2)) :
    let law := (volume : Measure X₀).prod ν
    let value := fun F => ∫ p, freshCenterFlight E₀ b t point a F h p x ∂law
    value (f-g) = value f - value g := by
  intro law value
  have left := fresh_center_masked_integrable (b:=b) (a:=a) (f:=f)
    small tp pt marked ν cf support plateau an cp smooth paid
  have right := fresh_center_masked_integrable (b:=b) (a:=a) (f:=g)
    small tp pt marked ν cg support plateau an cp smooth paid
  unfold value law
  rw [←integral_sub left right]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [freshCenterFlight,Pi.sub_apply,mul_sub,sub_mul]

theorem fresh_center_flight_integrable {o : X₀} {t₀ t : ℝ} (small : 0 < t₀) (tp : 0 < t)
    {P : Set Z} {point : Θ → Z} (pt : Continuous point) (marked : ∀ θ, point θ ∈ P)
    (ν : Measure Θ) [IsFiniteMeasure ν]
    {a f : X₀ → ℝ} (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f)
    (support : tsupport a ⊆ closedBall o (t₀/8))
    {E E₀ : T₀ → ℝ}
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → t⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    {x : X₀} {b A c h : ℝ} (an : 0 ≤ A) (cp : 0 < c)
    (smooth : ∀ p : X₀ × Z, ∀ Y : X₀, ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (paid : ∀ p : X₀ × Z, ∀ Y : X₀, ‖E (((h,p),x),Y)‖ ≤ A * Real.exp (-c*‖Y‖^2)) :
    Integrable (fun p => freshCenterFlight E₀ b t point a f h p x)
      ((volume : Measure X₀).prod ν) :=
  fresh_center_masked_integrable small tp pt marked ν ((sa.continuous.pow 2).mul sf.continuous)
    support plateau an cp smooth paid

/-- The signed price is charged only on the actually gated density.
The bare field need not be bounded or even continuous outside its price domain. -/
theorem fresh_center_masked_turn (w : Pos₀) (a f : X₀ → ℝ) {B : ℝ}
    (price : ForcingJet (m+1) w univ univ (fun u => a u ^ 2 * f u) B)
    {c A b d : ℝ} (cp : 0 < c) (an : 0 ≤ A) (wb : (w:ℝ) ≤ b) (dn : 0 ≤ d) (db : d ≤ b)
    (O : Set X₀) (oo : IsOpen O)
    (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → Z) (pt : Continuous point)
    {o : X₀} {t₀ t : ℝ} (small : 0 < t₀) (tp : 0 < t)
    {P : Set Z} (marked : ∀ θ, point θ ∈ P)
    (mask : tsupport a ⊆ closedBall o (t₀/8))
    (E E₀ : T₀ → ℝ)
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → t⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (regular : ∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X₀ × Z, ∀ Y : X₀,
      ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (joint : ∀ x ∈ O, ∀ p : X₀ × Z, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ m+1,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let law := (volume : Measure X₀).prod ν
    let integral := fun (F : X₀ → ℝ) (h : ℝ) (x : X₀) =>
      ∫ p, freshCenterFlight E₀ b t point a F h p x ∂law
    let defect := fun F => integral F (d/b) - integral F 0
    let A₁ := A*Real.exp (1+1/(2*c))
    let c₁ := c/2
    let band := (2:ℝ)^m * A₁ * Real.exp (1+1/(2*c₁)) * (∫ Y : X₀, Real.exp (-(c₁/2)*‖Y‖^2)) * ν.real univ
    ∀ x ∈ O, ∀ k ≤ m,
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (defect f) x‖ ≤ band*(d/(w:ℝ))*B := by
  intro law integral defect A₁ c₁ band x hx k hk
  let key := fun θ => ((0:X₀),t • point θ)
  let L := ContinuousLinearMap.inl ℝ X₀ Z
  have ct : Continuous key := continuous_const.prodMk (pt.const_smul _)
  have size : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro y
    change ‖(y,(0:Z))‖ ≤ 1*‖y‖
    simp only [Prod.norm_def,norm_zero,one_mul,max_eq_left (norm_nonneg y),le_refl]
  let painted := fun f : X₀ → ℝ => freshCenterDressed E b (fun z => a z^2 * f z)
  let clipped := fun F x => ∫ p, freshCenterRow (painted F) L key (d/b) d p x -
    freshCenterRow (painted F) L key 0 0 p x ∂law
  have allowance (v : X₀) (hv : v ∈ O) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
      (p : X₀ × Z) (Y : X₀) : ‖E (((h,p),v),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2) := by
    simpa only [norm_iteratedFDeriv_zero,freshCenterZoom,smul_zero,add_zero] using
      joint v hv p h hh 0 Y 0 (Nat.zero_le _)
  have bp := w.property.trans_le wb
  have clocks : d/b ∈ Icc (0:ℝ) 1 := ⟨div_nonneg dn bp.le,(div_le_one bp).mpr db⟩
  have agree : defect f =ᶠ[𝓝 x] clipped f := by
    filter_upwards [oo.mem_nhds hx] with v hv
    have legal (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) := fresh_center_masked_integrable
      (b:=b) (a:=a) (f:=f) small tp pt marked ν (contDiffOn_univ.mp price.smooth).continuous
      mask plateau an cp (regular v hv h hh) (allowance v hv h hh)
    change (∫ p, freshCenterFlight E₀ b t point a f (d/b) p v ∂law) -
      (∫ p, freshCenterFlight E₀ b t point a f 0 p v ∂law) = clipped f v
    rw [←integral_sub (legal _ clocks) (legal _ ⟨le_rfl,zero_le_one⟩)]
    unfold clipped painted L key
    rw [fresh_center_traverse small tp marked mask plateau b f (d/b) d (div_mul_cancel₀ _ bp.ne'),
      fresh_center_traverse small tp marked mask plateau b f 0 0 (zero_mul b)]
  rw [(agree.iteratedFDeriv ℝ k).eq_of_nhds]
  let P₁ := freshCenterRow E L key (d/b) d
  let Q₁ := freshCenterRow E L key 0 0
  have cn : 0 ≤ A₁ := mul_nonneg an (Real.exp_pos _).le
  have c1 : 0 < c₁ := half_pos cp
  have sm : ∀ u ∈ O, ∀ q Y, ContDiffAt ℝ ∞ E (((d/b,q),u),Y) ∧
      ContDiffAt ℝ ∞ E (((0,q),u),Y) :=
    fun u hu q Y => ⟨regular u hu _ clocks q Y,regular u hu 0 ⟨le_rfl,zero_le_one⟩ q Y⟩
  have pay : ∀ p : X₀ × Θ, let fee := A₁ * Real.exp (-c₁*‖p.1‖^2)
      ForcingJet m w O O (P₁ p) fee ∧ ForcingJet m w O O (P₁ p - Q₁ p) (fee*(d/(w:ℝ))) := by
    intro p
    exact fresh_center_wire (m:=m) cp an wb dn db L size E O oo p.1 (key p.2)
      (fun u hu h clocks q => regular u hu h clocks q p.1)
      (fun u hu q h clocks v => joint u hu q h clocks v p.1)
  exact (fresh_center_dressed c1 cn bp dn O oo ν key ct L E _ price sm pay).2 x hx k hk

theorem fresh_center_flight (w : Pos₀) (U : Set X₀) (op : IsOpen U) (mass R : ℝ)
    (a f g : X₀ → ℝ) (ρ : X₀ → (ℝ × V →L[ℝ] ℝ))
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (support : tsupport a ⊆ U)
    (square : WeightedJetBound (m+1) w U (fun z => a z ^ 2) mass)
    (quote : ∀ (base budget : ℝ) (t : X₀ → V), ContDiffOn ℝ ∞ t U →
      WeightedJetBound (m+1) w U t budget →
      WeightedJetBound (m+1) w U (fun z => ρ z (base,t z))
        ((2:ℝ)^(m+1)*R*max ‖base‖ budget))
    (C B cost : ℝ) (y z : X₀ → V)
    (sy : ContDiffOn ℝ ∞ y U) (sz : ContDiffOn ℝ ∞ z U)
    (py : WeightedJetBound (m+1) w U y B) (pz : WeightedJetBound (m+1) w U z B)
    (delta : WeightedJetBound (m+1) w U (y-z) cost)
    (left : EqOn f (fun u => ρ u (C,y u)) U)
    (right : EqOn g (fun u => ρ u (C,z u)) U)
    {c A b d : ℝ} (cp : 0 < c) (an : 0 ≤ A) (wb : (w:ℝ) ≤ b) (dn : 0 ≤ d) (db : d ≤ b)
    (O : Set X₀) (oo : IsOpen O)
    (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → Z) (pt : Continuous point)
    {o : X₀} {t₀ t : ℝ} (small : 0 < t₀) (tp : 0 < t)
    {P : Set Z} (marked : ∀ θ, point θ ∈ P)
    (mask : tsupport a ⊆ closedBall o (t₀/8))
    (E E₀ : T₀ → ℝ)
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*t₀/16)/4) → t⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (regular : ∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X₀ × Z, ∀ Y : X₀,
      ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (joint : ∀ x ∈ O, ∀ p : X₀ × Z, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ m+1,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let law := (volume : Measure X₀).prod ν
    let integral := fun (F : X₀ → ℝ) (h : ℝ) (x : X₀) =>
      ∫ p, freshCenterFlight E₀ b t point a F h p x ∂law
    let defect := fun F => integral F (d/b) - integral F 0
    let A₁ := A*Real.exp (1+1/(2*c))
    let c₁ := c/2
    let band := (2:ℝ)^m * A₁ * Real.exp (1+1/(2*c₁)) * (∫ Y : X₀, Real.exp (-(c₁/2)*‖Y‖^2)) * ν.real univ
    let K := band * ((2:ℝ)^(m+1)*mass) * ((2:ℝ)^(m+1)*R)
    ∀ x ∈ O, ∀ k ≤ m,
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (defect f) x‖ ≤ K*(d/(w:ℝ))*max ‖C‖ B ∧
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (defect f-defect g) x‖ ≤ K*(d/(w:ℝ))*cost := by
  intro law integral defect A₁ c₁ band K x hx k hk
  let key := fun θ => ((0:X₀),t • point θ)
  let L := ContinuousLinearMap.inl ℝ X₀ Z
  have ct : Continuous key := continuous_const.prodMk (pt.const_smul _)
  have size : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro y
    change ‖(y,(0:Z))‖ ≤ 1*‖y‖
    simp only [Prod.norm_def,norm_zero,one_mul,max_eq_left (norm_nonneg y),le_refl]
  let painted := fun f : X₀ → ℝ => freshCenterDressed E b (fun z => a z^2 * f z)
  let clipped := fun F x => ∫ p, freshCenterRow (painted F) L key (d/b) d p x -
    freshCenterRow (painted F) L key 0 0 p x ∂law
  have allowance (v : X₀) (hv : v ∈ O) (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1)
      (p : X₀ × Z) (Y : X₀) : ‖E (((h,p),v),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2) := by
    simpa only [norm_iteratedFDeriv_zero,freshCenterZoom,smul_zero,add_zero] using
      joint v hv p h hh 0 Y 0 (Nat.zero_le _)
  have bp := w.property.trans_le wb
  have clocks : d/b ∈ Icc (0:ℝ) 1 := ⟨div_nonneg dn bp.le,(div_le_one bp).mpr db⟩
  have agree (F : X₀ → ℝ) (reg : ContDiff ℝ ∞ F) : defect F =ᶠ[𝓝 x] clipped F := by
    filter_upwards [oo.mem_nhds hx] with v hv
    have legal (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) := fresh_center_flight_integrable
      (b:=b) small tp pt marked ν sa reg mask plateau an cp (regular v hv h hh)
        (allowance v hv h hh)
    change (∫ p, freshCenterFlight E₀ b t point a F (d/b) p v ∂law) -
      (∫ p, freshCenterFlight E₀ b t point a F 0 p v ∂law) = clipped F v
    rw [←integral_sub (legal _ clocks) (legal _ ⟨le_rfl,zero_le_one⟩)]
    unfold clipped painted L key
    rw [fresh_center_traverse small tp marked mask plateau b F (d/b) d (div_mul_cancel₀ _ bp.ne'),
      fresh_center_traverse small tp marked mask plateau b F 0 0 (zero_mul b)]
  rw [((agree f sf).iteratedFDeriv ℝ k).eq_of_nhds,
    (((agree f sf).sub (agree g sg)).iteratedFDeriv ℝ k).eq_of_nhds]
  exact fresh_center_turn w U op mass R a f g ρ sa sf sg support square quote C B cost
    y z sy sz py pz delta left right cp an wb dn db O oo ν key ct L size E regular joint x hx k hk

section Native
open Module (Basis)
open MvPolynomial
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {S τ : Type*} [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀

local notation "J₀" => P₀ × X₀
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ



set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

local notation "w₁" => (⟨1,one_pos⟩ : Pos₀)


open Manifold IsManifold Installation.PolarGap Installation.FirstJetClass
open scoped Classical InnerProductSpace
local notation "IM₀" => 𝓘(ℝ,X₀)

variable {L M : Type*} [Fintype L] [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {idx : L}

local notation "Eₓ" => (site.chart idx)
local notation "Bₓ" => (site.G ∘ ((Eₓ).symm:X₀→M))
local notation "Fₓ" => (site.reference ∘ ((Eₓ).symm:X₀→M))


variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Prepaid clock contraction in an actual undivided observation chart.
The row estimates are supplied for the measured divided reference at
the original slope. The input map and compact tables still need to be
paid before the installation. -/
theorem fresh_center_measured_turn (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (Ω K : Set Z) (opΩ : IsOpen Ω) (ck : IsCompact K) (sub : K ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : ∀ f∈fs, SmoothColumnOn Ω f)
    («D» m : ℕ) (A B R : ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : 0 ≤ R) 
    (P Q : Set V) (pc : IsCompact P) (qo : IsOpen Q) (pq : P ⊆ Q) :
    ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ w : Pos₀, (w:ℝ) ≤ 1 →
    ∀ (α : ℝ) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
      (O : Set X₀), IsOpen O → O ⊆ (Eₓ).target →
      PhysicalShapeRowSource site.σ α Fₓ frame strength O →
      (∀ x∈O, Function.Injective (fderiv ℝ Fₓ x)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x∈O,∀ v : N₀,frame x (strength x v)∈firstJetNormal (fderiv ℝ Fₓ x)) →
      (∀ a : A₀, ForcingJet (m+2) w O O
        (fun x => nativeAmbientRows basis j site.slope Bₓ frame strength x a) A ∧
        ∀ i : I₀, ForcingJet (m+2) w O O
          ((w:ℝ)^2 • freshQuadraticRow basis j site.slope Bₓ frame strength a i) B) →
    ∀ (ψ : X₀ × V → Z) (o : X₀) (t₀ t d : ℝ), (w:ℝ) ≤ 3*t₀/16 → (w:ℝ) ≤ t →
    0 ≤ d → d ≤ (w:ℝ) →
    let Z₀ := ball o (3*t₀/16) ×ˢ ((fun u : V => t⁻¹ • u) ⁻¹' Q)
    MapsTo ψ Z₀ K → ContDiffOn ℝ ∞ ψ Z₀ → WeightedJetBound (m+2) w Z₀ ψ R →
    ∀ (i l : I₀) (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → V),
      Continuous point → (∀ θ, point θ ∈ P) →
    ∀ U : Set X₀, IsOpen U →
    ∀ (mass rate : ℝ) (a f g : X₀ → ℝ) (ρ : X₀ → (ℝ × W →L[ℝ] ℝ)),
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      tsupport a ⊆ U → tsupport a ⊆ closedBall o (t₀/8) →
      WeightedJetBound (m+1) w U (fun z => a z ^ 2) mass →
      (∀ (base budget : ℝ) (y : X₀ → W), ContDiffOn ℝ ∞ y U →
        WeightedJetBound (m+1) w U y budget →
        WeightedJetBound (m+1) w U (fun z => ρ z (base,y z))
          ((2:ℝ)^(m+1)*rate*max ‖base‖ budget)) →
    ∀ (C bound cost : ℝ) (y z : X₀ → W),
      ContDiffOn ℝ ∞ y U → ContDiffOn ℝ ∞ z U →
      WeightedJetBound (m+1) w U y bound → WeightedJetBound (m+1) w U z bound →
      WeightedJetBound (m+1) w U (y-z) cost →
      EqOn f (fun u => ρ u (C,y u)) U → EqOn g (fun u => ρ u (C,z u)) U →
    let E₀ := ratioReceiverEnergy basis j site.σ Fₓ frame strength (H ∘ ψ) (ξ ∘ ψ)
      (fs.map (fun f => f ∘ ψ)) (fun _ => (w:ℝ)) (fun _ => 1) «D» i l
    let law := (volume : Measure X₀).prod ν
    let integral := fun (F : X₀ → ℝ) (h : ℝ) (x : X₀) =>
      ∫ p, freshCenterFlight E₀ w t point a F h p x ∂law
    let defect := fun F => integral F (d/(w:ℝ)) - integral F 0
    let A₁ := fee*Real.exp (1+1/(2*c))
    let c₁ := c/2
    let band := (2:ℝ)^m * A₁ * Real.exp (1+1/(2*c₁)) *
      (∫ Y : X₀, Real.exp (-(c₁/2)*‖Y‖^2)) * ν.real univ
    let κ := band * ((2:ℝ)^(m+1)*mass) * ((2:ℝ)^(m+1)*rate)
    ∀ x ∈ O, ∀ l ≤ m,
      (w:ℝ)^l*‖iteratedFDeriv ℝ l (defect f) x‖ ≤ κ*(d/(w:ℝ))*max ‖C‖ bound ∧
      (w:ℝ)^l*‖iteratedFDeriv ℝ l (defect f-defect g) x‖ ≤ κ*(d/(w:ℝ))*cost := by
  obtain ⟨χ,_,_,c,cp,fee,cn,buy⟩ := fresh_center_swept (k:=k)
    basis j H ξ fs Ω K opΩ ck sub hH symm positive hξ sf «D» (m+1) A B R an bn rn P Q pc qo pq
  refine ⟨c,cp,fee,cn,?_⟩
  intro w w1 α frame strength O oo inside phys inj sfr sst normal paid
    ψ o t₀ t d wl wt dn dw Z₀ place sm jet i l ν finite point pt marked
    U op mass rate a f g ρ sa sf' sg support mask square quote C bound cost y z sy sz py pz delta lf lg
  have raw := fun (a : A₀) => fresh_site_forcing (site:=site) (idx:=idx)
    basis j frame strength oo Subset.rfl inside normal inj a (paid a).1 (paid a).2
  obtain ⟨core,reg,joint⟩ := buy w w1 site.σ α Fₓ frame strength O oo phys inj sfr sst normal raw
    ψ o (3*t₀/16) t wl wt place sm jet i l
  have small : 0 < t₀ := by linarith only [w.property, wl]
  exact fresh_center_flight w U op mass rate a f g ρ sa sf' sg support square quote C bound cost
    y z sy sz py pz delta lf lg cp cn le_rfl dn dw O oo ν point pt small
    (w.property.trans_le wt) marked mask _ _ core reg joint


theorem fresh_center_measured_masked (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    (Ω K : Set Z) (opΩ : IsOpen Ω) (ck : IsCompact K) (sub : K ⊆ Ω)
    (hH : ∀ i l, ContDiffOn ℝ ∞ (fun z => H z i l) Ω)
    (symm : ∀ z∈Ω,(H z).transpose=H z)
    (positive : ∀ z∈Ω,(phaseImaginaryWeight (H z)).PosDef)
    (hξ : ContDiffOn ℝ ∞ ξ Ω) (sf : ∀ f∈fs, SmoothColumnOn Ω f)
    («D» m : ℕ) (A B R : ℝ) (an : 0 ≤ A) (bn : 0 ≤ B) (rn : 0 ≤ R) 
    (P Q : Set V) (pc : IsCompact P) (qo : IsOpen Q) (pq : P ⊆ Q) :
    ∃ c > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ w : Pos₀, (w:ℝ) ≤ 1 →
    ∀ (α : ℝ) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
      (O : Set X₀), IsOpen O → O ⊆ (Eₓ).target →
      PhysicalShapeRowSource site.σ α Fₓ frame strength O →
      (∀ x∈O, Function.Injective (fderiv ℝ Fₓ x)) →
      ContDiffOn ℝ ∞ frame O → ContDiffOn ℝ ∞ strength O →
      (∀ x∈O,∀ v : N₀,frame x (strength x v)∈firstJetNormal (fderiv ℝ Fₓ x)) →
      (∀ a : A₀, ForcingJet (m+2) w O O
        (fun x => nativeAmbientRows basis j site.slope Bₓ frame strength x a) A ∧
        ∀ i : I₀, ForcingJet (m+2) w O O
          ((w:ℝ)^2 • freshQuadraticRow basis j site.slope Bₓ frame strength a i) B) →
    ∀ (ψ : X₀ × V → Z) (o : X₀) (t₀ t d : ℝ), (w:ℝ) ≤ 3*t₀/16 → (w:ℝ) ≤ t →
    0 ≤ d → d ≤ (w:ℝ) →
    let Z₀ := ball o (3*t₀/16) ×ˢ ((fun u : V => t⁻¹ • u) ⁻¹' Q)
    MapsTo ψ Z₀ K → ContDiffOn ℝ ∞ ψ Z₀ → WeightedJetBound (m+2) w Z₀ ψ R →
    ∀ (i l : I₀) (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → V),
      Continuous point → (∀ θ, point θ ∈ P) →
    ∀ (a f : X₀ → ℝ) (cost : ℝ), tsupport a ⊆ closedBall o (t₀/8) →
      ForcingJet (m+1) w univ univ (fun z => a z ^ 2*f z) cost →
    let E₀ := ratioReceiverEnergy basis j site.σ Fₓ frame strength (H ∘ ψ) (ξ ∘ ψ)
      (fs.map (fun f => f ∘ ψ)) (fun _ => (w:ℝ)) (fun _ => 1) «D» i l
    let law := (volume : Measure X₀).prod ν
    let integral := fun (F : X₀ → ℝ) (h : ℝ) (x : X₀) =>
      ∫ p, freshCenterFlight E₀ w t point a F h p x ∂law
    let defect := fun F => integral F (d/(w:ℝ)) - integral F 0
    let A₁ := fee*Real.exp (1+1/(2*c))
    let c₁ := c/2
    let band := (2:ℝ)^m * A₁ * Real.exp (1+1/(2*c₁)) *
      (∫ Y : X₀, Real.exp (-(c₁/2)*‖Y‖^2)) * ν.real univ
    ∀ x ∈ O, ∀ l ≤ m,
      (w:ℝ)^l*‖iteratedFDeriv ℝ l (defect f) x‖ ≤ band*(d/(w:ℝ))*cost := by
  obtain ⟨χ,_,_,c,cp,fee,cn,buy⟩ := fresh_center_swept (k:=k)
    basis j H ξ fs Ω K opΩ ck sub hH symm positive hξ sf «D» (m+1) A B R an bn rn P Q pc qo pq
  refine ⟨c,cp,fee,cn,?_⟩
  intro w w1 α frame strength O oo inside phys inj sfr sst normal paid
    ψ o t₀ t d wl wt dn dw Z₀ place sm jet i l ν finite point pt marked
    a f cost mask price
  have raw := fun (a : A₀) => fresh_site_forcing (site:=site) (idx:=idx)
    basis j frame strength oo Subset.rfl inside normal inj a (paid a).1 (paid a).2
  obtain ⟨core,reg,joint⟩ := buy w w1 site.σ α Fₓ frame strength O oo phys inj sfr sst normal raw
    ψ o (3*t₀/16) t wl wt place sm jet i l
  have small : 0 < t₀ := by linarith only [w.property, wl]
  exact fresh_center_masked_turn w a f price cp cn le_rfl dn dw O oo ν point pt small
    (w.property.trans_le wt) marked mask _ _ core reg joint

#print axioms fresh_center_masked_turn
#print axioms fresh_center_masked_sub
end Native
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
