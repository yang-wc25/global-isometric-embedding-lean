import CriticalEmbedding.Feedback.PhysicalHistorySupport
import CriticalEmbedding.Feedback.GroundPacketEnvelope

/-! A common bound on the normalized ground data pays both derivatives
needed by the physical sampling rule.  The packet is read in the original
chart before taking any norm.  Its density includes the actual Jacobian
and the original product-law weight. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace

universe u
namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- The normal equation can use the larger observation ball when the
initial room estimate pays one complete cutoff displacement. -/
theorem flight_window_wide_plateau (c : X) (w d : Pos) {ρ : ℝ} (pos : 0 < ρ)
    (flight : (d:ℝ) * (2/ρ) ≤ (w:ℝ)) {z x : X}
    (hz : z ∈ closedBall c (8*(w:ℝ))) (lit : ρ • siteOffset d z x ∈ closedBall (0:X) 2) :
    flightWindow c w x = 1 := by
  have back : ((d:ℝ)/ρ) • (ρ • siteOffset d z x) = z-x := by
    rw [smul_smul,div_mul_cancel₀ _ pos.ne',siteOffset,smul_inv_smul₀ d.property.ne']
  have close : dist x z ≤ (w:ℝ) := by
    rw [dist_comm,dist_eq_norm,← back,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg d.property.le pos.le)]
    apply le_trans _ flight
    rw [show (d:ℝ) * (2/ρ) = ((d:ℝ)/ρ)*2 by ring]
    exact mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_zero_right] using lit)
      (div_nonneg d.property.le pos.le)
  apply flight_window_one
  exact Metric.mem_closedBall.mpr ((dist_triangle x z c).trans
    ((add_le_add close (Metric.mem_closedBall.mp hz)).trans (by linarith only [w.property])))

/-- The signed density may change on the previous band width, even
when the room is much larger.  Its centre cutoff is paid on either. -/
theorem flight_window_narrow_price (m : ℕ) :
    ∃ U ≥ (0:ℝ), ∀ (c : X) (w v : Pos), (v:ℝ) ≤ w →
      WeightedJetBound m v univ (flightWindow c w) U := by
  obtain ⟨U,nn,all⟩ := flight_window_price (n:=n) m
  refine ⟨U,nn,?_⟩
  intro c w v narrow
  refine ⟨nn,?_⟩
  intro k hk x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le narrow k)
    (norm_nonneg (iteratedFDeriv ℝ k (flightWindow c w) x))).trans ((all c w).2 k hk x hx)

#print axioms flight_window_wide_plateau
#print axioms flight_window_narrow_price

/-- Pack the true signed scalar once, leaving the two positions in
their original order. -/
def flightParameter {s : ℕ} (l : Fin s) (a : ℝ)
    (m : PolynomialMark (Fin s) n (criticalDim n)) : GroundParameterSpace n :=
  ((m.width,a*m.weight),m.frequency,m.damping,m.chirp,m.realCoeff l,m.imagCoeff l)

theorem flight_parameter_slot {s : ℕ} (l : Fin s) (one : s = 1)
    (a : ℝ) (m : PolynomialMark (Fin s) n (criticalDim n))
    (χ : X → ℝ) (co : Fin n → X →L[ℝ] ℝ) (ρ : ℝ) (y u v : X) :
    (parameterMark (flightParameter l a m)).cutSlot χ co (fun _ => 0) (fun _ _ => 0) ρ y u v =
      a*m.cutSlot χ co (fun _ => 0) (fun _ _ => 0) ρ y u v := by
  subst s
  have re : (fun _ : Fin 1 => m.realCoeff l) = m.realCoeff := by
    funext j
    rw [Subsingleton.elim j l]
  have im : (fun _ : Fin 1 => m.imagCoeff l) = m.imagCoeff := by
    funext j
    rw [Subsingleton.elim j l]
  have eq : parameterMark (flightParameter l a m) = weightedGaussianMark a m := by
    cases m
    dsimp only [flightParameter,parameterMark,weightedGaussianMark] at re im ⊢
    rw [re,im]
  rw [eq,weightedGaussianMark_slot]

#print axioms flight_parameter_slot

variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable {G : SpatialGaussianFamily A I}
  {pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a)}
  {T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)} {C : ℝ} {degree : ℕ}
variable {τ : Type u} [Fintype τ]
local notation "Ang" => EuclideanSpace ℝ τ
local notation "Wide" => (Ang × X) × X

/-- The auxiliary left inverse on all slot arrays need have no
uniform norm.  On these symmetric arrays the read tensor is exactly
the fixed reconstruction, even away from the material centre. -/
theorem observed_flight_entry (G : SpatialGaussianFamily A I) (a : I) (d : Pos)
    (m : PolynomialMark (Fin (G.menu a).size) n (criticalDim n)) (y : X) (r₀ s₀ : Fin n) :
    let b := nativeSlotBasis n
    let U := G.menu a
    G.observedSlots a d m y (b r₀) (b s₀) =
      m.cutSlot U.cutoff U.coordinate U.grade U.multi (G.radius a d) y (b r₀) (b s₀) := by
  intro b U
  let row := fun l : Fin n × Fin n => m.cutSlot U.cutoff U.coordinate U.grade U.multi
    (G.radius a d) y (b l.1) (b l.2)
  have symm (r s : Fin n) : row (r,s) = row (s,r) := by
    let re := m.chartAmplitude U.cutoff U.coordinate U.grade U.multi true false (G.radius a d)
    let im := m.chartAmplitude U.cutoff U.coordinate U.grade U.multi true true (G.radius a d)
    change m.weight*kernel m.frequency re im m.width y (b r) (b s) =
      m.weight*kernel m.frequency re im m.width y (b s) (b r)
    unfold kernel
    rw [real_inner_comm (realRow m.frequency re im m.width y (b r))
          (realRow m.frequency re im m.width y (b s)),
      real_inner_comm (imagRow m.frequency re im m.width y (b r))
          (imagRow m.frequency re im m.width y (b s))]
  let cov := integerFeedbackStressRead «D».stress (flightReader n row)
  have same : «D».nativeSlotMap cov = row := by
    funext l
    change integerFeedbackStressRead «D».stress (flightReader n row)
      («D».stress.symm (symmetricSquareProduct X (b l.1) (b l.2))) = _
    rw [integerFeedbackStressRead_product,flight_reader_entry,flight_reader_entry,symm l.2 l.1]
    ring
  change «D».ofNativeSlots row («D».stress.symm (symmetricSquareProduct X (b r₀) (b s₀))) = row (r₀,s₀)
  rw [← same,«D».ofNativeSlots_read] <;> rfl

#print axioms observed_flight_entry

namespace PacketPresentation
variable {a : I} {d : {s:ℝ//0<s}} {key : Kθ → EuclideanSpace ℝ τ}
  {χ : CriticalEmbedding.E n → ℝ} (p : G.PacketPresentation pol T C degree a d key χ)

def normalizedGround (l : Fin (G.menu a).size) (v : Pos) (u : Ang × X) : GroundParameterSpace n :=
  let z := (u.1,(v:ℝ) • u.2)
  flightParameter l (p.density z) (p.mark z)

theorem normalized_ground_smooth (l : Fin (G.menu a).size) (v : Pos) :
    ContDiff ℝ ∞ (p.normalizedGround l v) := by
  let shift := fun u : Ang × X => (u.1,(v:ℝ) • u.2)
  have ss : ContDiff ℝ ∞ shift := contDiff_fst.prodMk (contDiff_snd.const_smul _)
  have sm := p.smooth
  exact ((sm.width.prodMk (p.regular.mul sm.weight)).prodMk
    (sm.frequency.prodMk (sm.damping.prodMk (sm.chirp.prodMk
      ((sm.realCoeff l).prodMk (sm.imagCoeff l)))))).comp ss

theorem normalized_ground_packet (l : Fin (G.menu a).size) (v : Pos)
    (single : (G.menu a).size = 1) (rate L : ℝ) (hc : 0 < rate)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate L hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0) :
    (fun t : Wide => p.packet ((t.1.1,(v:ℝ) • t.1.2),t.2)) =
      (fun t : Wide => expandingForm (groundParameterMenu n rate L hc)
        (G.radius a d) (p.normalizedGround l v t.1,t.2)) := by
  funext t
  apply flight_reader_ext
  intro r s
  let z := (t.1.1,(v:ℝ) • t.1.2)
  unfold packet expandingForm
  dsimp only
  rw [flight_reader_entry,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    observed_flight_entry]
  try dsimp only
  rw [cut,coords,grade,powers]
  exact (flight_parameter_slot l single (p.density z) (p.mark z) (physicalGroundCutoff n)
    (groundParameterMenu n rate L hc).coordinate (G.radius a d) t.2 (nativeSlotBasis n r)
      (nativeSlotBasis n s)).symm

#print axioms normalized_ground_smooth
#print axioms normalized_ground_packet

/-- One early price works on both the broad angular body and the
normalized physical centres.  Only the primitive coefficient bounds
are used, through order J+q+n+1.  In particular, no factor involving
the reciprocal of the contracted angular radius occurs. -/
theorem ground_sampling_rows (l : Fin (G.menu a).size) (v : Pos)
    (single : (G.menu a).size = 1) (rate L : ℝ) (hc : 0 < rate) (one : 1 ≤ L)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate L hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0)
    (radius : G.radius a d ∈ Ioc (0:ℝ) 1)
    (q J : ℕ) (zone : Set Ang) (inside : ∀ θ, key θ ∈ zone)
    (raw : ∀ b ∈ zone, ∀ z : X, (v:ℝ) • z ∈ tsupport χ →
      ∀ j ≤ J+q+n+1, ‖iteratedFDeriv ℝ j (p.normalizedGround l v) (b,z)‖ ≤ L)
    (floor : ∀ b ∈ zone, ∀ z ∈ tsupport χ, ∀ y : X, rate*‖y‖^2 ≤ (p.mark (b,z)).damping y y) :
    let m := J+q+n+1
    let B := (ground_packet_envelope.{u} n m rate L hc one).choose
    (∀ b ∈ zone, ∀ z ∈ tsupport χ, ∀ y, ∀ k ≤ J,
      ‖iteratedFDeriv ℝ (q+1) (fun t => angularSiteJet p.packet k ((t,z),y)) b‖ ≤
        B * Real.exp (-(rate/2)*‖y‖^2)) ∧
    (∀ θ z, (v:ℝ) • z ∈ tsupport χ → ∀ y, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (fun t : X × X => p.packet ((key θ,(v:ℝ) • t.1),t.2)) (z,y)‖ ≤
        B * Real.exp (-(rate/2)*‖y‖^2)) := by
  intro m B
  let F₀ := fun t : Wide => p.packet ((t.1.1,(v:ℝ) • t.1.2),t.2)
  have sf : ContDiff ℝ ∞ F₀ := p.packet_smooth.comp
    (((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).const_smul (v:ℝ))).prodMk contDiff_snd)
  have joint (b : Ang) (hb : b ∈ zone) (z : X) (hz : (v:ℝ) • z ∈ tsupport χ) (y : X)
      (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDeriv ℝ k F₀ ((b,z),y)‖ ≤ B * Real.exp (-(rate/2)*‖y‖^2) := by
    unfold F₀
    rw [p.normalized_ground_packet l v single rate L hc cut coords grade powers]
    exact (ground_packet_envelope.{u} n m rate L hc one).choose_spec.2
      (p.normalizedGround l v) (p.normalized_ground_smooth l v) (b,z)
      (raw b hb z hz) (floor b hb _ hz) _ radius y k hk
  constructor
  · intro b hb z hz y k hk
    let x := (v:ℝ)⁻¹ • z
    have restore : (v:ℝ) • x = z := smul_inv_smul₀ v.property.ne' z
    have rel : (fun t => angularSiteJet p.packet k ((t,z),y)) =
        (fun t => angularSiteJet F₀ k ((t,x),y)) := by
      funext t
      simp only [angularSiteJet,F₀,restore]
    rw [rel]
    apply (angularSiteJet_broad_bound F₀ sf k (q+1) x y b).trans
    exact joint b hb x (restore.symm ▸ hz) y _ (by unfold m; omega)
  · intro θ z hz y k hk
    let embed : X × X →L[ℝ] Wide :=
      ((0 : X × X →L[ℝ] Ang).prod (ContinuousLinearMap.fst ℝ X X)).prod
        (ContinuousLinearMap.snd ℝ X X)
    have cost : ‖embed‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro t
      change ‖(((0:Ang),t.1),t.2)‖ ≤ 1*‖t‖
      simp [Prod.norm_def]
    let start : Wide := ((key θ,0),0)
    have live (t : X × X) : start + embed t = ((key θ,t.1),t.2) := by simp [start,embed]
    have price := material_affine_slice_bound F₀ sf start embed cost (z,y) k
    simp only [live] at price
    exact price.trans (joint _ (inside θ) z hz y k hk)

#print axioms ground_sampling_rows

end PacketPresentation

theorem flight_angle_inside (coords : Kθ → τ → ℝ) (origin : Ang)
    {ρ cap : ℝ} (hr : ρ ∈ Icc (0:ℝ) cap) (θ : Kθ) :
    origin + ρ • angularVector coords θ ∈ contractedAngularBody coords origin cap :=
  ⟨(ρ,θ),⟨hr,mem_univ _⟩,rfl⟩

#print axioms flight_angle_inside

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
