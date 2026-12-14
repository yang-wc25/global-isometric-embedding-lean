import CriticalEmbedding.Feedback.GroundParameterMenu
import CriticalEmbedding.Convergence.Smoothing.MixedDerivativeTransport

/-! Uniform joint derivative prices for the actual growing cutoff.
The fixed compact set contains all the ground coefficients, including
the signed density in the scalar slot.  Room coordinates, physical
widths and the observer stress map are absent from the price. -/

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
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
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

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n

section MixedCut
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] (A : GrowingPrimaryMenu J P n)

def expandingSlot (u v : X) (ρ : ℝ) (x : P × X) : ℝ :=
  (A.mark x.1).cutSlot A.cutoff A.coordinate A.grade A.powers ρ x.2 u v

theorem expanding_slot_smooth (u v : X) (ρ : ℝ) :
    ContDiff ℝ ∞ (expandingSlot A u v ρ) :=
  PolynomialMark.cutSlot_joint A.mark A.smoothMark A.cutoff A.smoothCutoff A.coordinate
    A.grade A.powers (fun _ => ρ) contDiff_const u v

/-- The entire cutoff error retains any requested power of the inverse
radius in every joint derivative.  This includes the transition annulus. -/
theorem expanding_slot_tail (flat : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1)
    (u v : X) (m N : ℕ) :
    ∃ B > 0, ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ p ∈ A.parameters, ∀ y : X, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (expandingSlot A u v ρ - A.fullSlot u v) (p,y)‖ ≤
        ρ^N * (B * Real.exp (-(A.dampingFloor/2)*‖y‖^2)) := by
  let H := fun t : (ℝ × P) × X => (A.mark t.1.2).windowDifference A.cutoff A.coordinate
    A.grade A.powers u v t.1.1 t.2
  let L : P × X →L[ℝ] (ℝ × P) × X :=
    ((0 : P × X →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ P X)).prod (ContinuousLinearMap.snd ℝ P X)
  have normL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((0:ℝ),x.1),x.2)‖ ≤ 1*‖x‖
    simp [Prod.norm_def]
  obtain ⟨B,hB,_,⟨f,sf,germ⟩,_,bill⟩ :=
    finite_polynomial_growing_tail A.mark A.smoothMark A.cutoff A.compactCutoff A.smoothCutoff
      flat A.coordinate A.grade A.powers u v A.parameters A.compactParameters A.positive A.coercive m N
  refine ⟨B,hB,?_⟩
  intro ρ hr p hp y k hk
  let b : (ℝ × P) × X := ((ρ,0),0)
  have shift (x : P × X) : b + L x = ((ρ,x.1),x.2) := by simp [b,L]
  have actual : H =ᶠ[𝓝 ((ρ,p),y)] f := germ ρ p hp y
  have moved : Tendsto (fun x : P × X => b + L x) (𝓝 (p,y)) (𝓝 ((ρ,p),y)) := by
    rw [← shift (p,y)]
    exact (continuous_const.add L.continuous).continuousAt
  have cut : expandingSlot A u v ρ - A.fullSlot u v =ᶠ[𝓝 (p,y)] fun x => f (b+L x) := by
    filter_upwards [actual.comp_tendsto moved] with x hx
    simp only [Function.comp_apply] at hx
    rw [← hx,shift]
    change (A.mark x.1).cutSlot A.cutoff A.coordinate A.grade A.powers ρ x.2 u v -
      A.fullSlot u v (x.1,x.2) =
        (A.mark x.1).windowDifference A.cutoff A.coordinate A.grade A.powers u v ρ x.2
    unfold GrowingPrimaryMenu.fullSlot PolynomialMark.cutSlot PolynomialMark.chartAmplitude
    simp [PolynomialMark.windowDifference,flat 0 (by simp),mul_sub]
  rw [(cut.iteratedFDeriv ℝ k).eq_of_nhds]
  apply (material_affine_slice_bound f sf b L normL (p,y) k).trans
  rw [shift,← (actual.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa only [Real.rpow_one,mul_one,Real.rpow_natCast,H] using
    bill (h:=ρ) (ν:=1) hr zero_le_one p hp y k hk

theorem expanding_slot_price (flat : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1)
    (u v : X) (m : ℕ) :
    ∃ B > 0, ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ p ∈ A.parameters, ∀ y : X, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (expandingSlot A u v ρ) (p,y)‖ ≤
        B * Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  obtain ⟨B,hB,full⟩ := A.fullSlot_mixed_price flat u v m
  obtain ⟨Q,hQ,tail⟩ := expanding_slot_tail A flat u v m 0
  refine ⟨Q+B,add_pos hQ hB,?_⟩
  intro ρ hr p hp y k hk
  let g := expandingSlot A u v ρ
  let f := A.fullSlot u v
  have s : ContDiff ℝ ∞ f := A.fullSlot_smooth u v
  have sg : ContDiff ℝ ∞ (g-f) := (expanding_slot_smooth A u v ρ).sub s
  have paid := tail ρ hr p hp y k hk
  rw [pow_zero,one_mul] at paid
  change ‖iteratedFDeriv ℝ k g (p,y)‖ ≤ _
  rw [← sub_add_cancel g f,iteratedFDeriv_add_apply (sg.contDiffAt.of_le (by simp))
    (s.contDiffAt.of_le (by simp)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add paid (full p hp y k hk))

end MixedCut

#print axioms expanding_slot_smooth
#print axioms expanding_slot_tail
#print axioms expanding_slot_price

/-- The two original basis slots define the chart tensor independently
of the choice of linear stress coordinates. -/
def flightReader (n : ℕ) :
    (Fin n × Fin n → ℝ) →L[ℝ] ChartForm (CriticalEmbedding.E n) :=
  ∑ i : Fin n, ∑ j : Fin n,
    (ContinuousLinearMap.proj (i,j) : (Fin n × Fin n → ℝ) →L[ℝ] ℝ).smulRight
      (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight
        ((nativeSlotBasis n).coord j).toContinuousLinearMap)

theorem flight_reader_entry (f : Fin n × Fin n → ℝ) (i j : Fin n) :
    flightReader n f (nativeSlotBasis n i) (nativeSlotBasis n j) = f (i,j) := by
  simp [flightReader,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Finsupp.single_apply,hb,Ne.symm hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Finsupp.single_apply,ha,Ne.symm ha]
  · simp

theorem flight_reader_ext (A B : ChartForm X)
    (same : ∀ i j, A (nativeSlotBasis n i) (nativeSlotBasis n j) =
      B (nativeSlotBasis n i) (nativeSlotBasis n j)) : A = B := by
  let b := nativeSlotBasis n
  have entry (i : Fin n) : A (b i) = B (b i) := by
    have eq : (A (b i)).toLinearMap = (B (b i)).toLinearMap := b.ext (same i)
    exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun eq x)
  have eq : A.toLinearMap = B.toLinearMap := b.ext entry
  exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun eq x)

section FixedPrice
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] (A : GrowingPrimaryMenu J P n)

def expandingForm (ρ : ℝ) (x : P × X) : ChartForm X :=
  flightReader n (fun i => expandingSlot A (nativeSlotBasis n i.1) (nativeSlotBasis n i.2) ρ x)

theorem expanding_form_smooth (ρ : ℝ) :
    ContDiff ℝ ∞ (expandingForm A ρ) :=
  (flightReader n).contDiff.comp (contDiff_pi.mpr
    (fun _ => expanding_slot_smooth A _ _ ρ))

theorem expanding_form_price (flat : ∀ y : X, ‖y‖ < 1 → A.cutoff y = 1) (m : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ p ∈ A.parameters, ∀ y : X, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (expandingForm A ρ) (p,y)‖ ≤
        B * Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  let b := nativeSlotBasis n
  let col := fun i : Fin n × Fin n =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (flightReader n (Pi.single i 1))
  choose C pos pay using fun i : Fin n × Fin n => expanding_slot_price A flat (b i.1) (b i.2) m
  refine ⟨∑ i, ‖col i‖*C i,Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (pos i).le),?_⟩
  intro ρ hr p hp y k hk
  let F := fun i : Fin n × Fin n => expandingSlot A (b i.1) (b i.2) ρ
  have regular (i) : ContDiff ℝ ∞ (F i) := expanding_slot_smooth A _ _ ρ
  have expand : expandingForm A ρ = fun x => ∑ i, ((col i) ∘ F i) x := by
    funext x
    have eq := congrArg (flightReader n) (pi_eq_sum_univ' (fun i => F i x))
    simp only [map_sum,map_smul] at eq
    exact eq
  rw [expand,iteratedFDeriv_fun_sum_apply (fun i _ =>
    ((col i).contDiff.comp (regular i)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [(col i).iteratedFDeriv_comp_left (regular i).contDiffAt (by simp)]
  have charged := mul_le_mul_of_nonneg_left (pay i ρ hr p hp y k hk) (norm_nonneg (col i))
  apply ((col i).norm_compContinuousMultilinearMap_le _).trans
  simpa only [mul_assoc,F] using charged

end FixedPrice

#print axioms flight_reader_entry
#print axioms flight_reader_ext
#print axioms expanding_form_smooth
#print axioms expanding_form_price

/-- No bound on the offset is needed.  Only the derivatives of the
augmented input of strictly positive order enter the chain rule. -/
theorem append_offset_price {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Z → V) (sg : ContDiff ℝ ∞ g)
    (x : Z) (y : X) {L : ℝ} (one : 1 ≤ L) (j : ℕ) (positive : 1 ≤ j)
    (bound : ‖iteratedFDeriv ℝ j g x‖ ≤ L) :
    ‖iteratedFDeriv ℝ j (fun p : Z × X => (g p.1,p.2)) (x,y)‖ ≤ L := by
  let fst := ContinuousLinearMap.fst ℝ Z X
  let snd := ContinuousLinearMap.snd ℝ Z X
  have nf : ‖fst‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖p.1‖ ≤ 1*‖p‖
    simp [Prod.norm_def]
  have ns : ‖snd‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖p.2‖ ≤ 1*‖p‖
    simp [Prod.norm_def]
  have left : ‖iteratedFDeriv ℝ j (g ∘ fst) (x,y)‖ ≤ L := by
    have est := material_affine_slice_bound g sg 0 fst nf (x,y) j
    simp only [zero_add] at est
    exact est.trans bound
  have right : ‖iteratedFDeriv ℝ j (snd : Z × X → X) (x,y)‖ ≤ 1 := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => rw [norm_iteratedFDeriv_one,snd.fderiv]; exact ns
      | succ j =>
        have eqn : fderiv ℝ (snd : Z × X → X) = fun _ => snd := funext fun _ => snd.fderiv
        rw [← norm_iteratedFDeriv_fderiv,eqn,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
        exact zero_le_one
  change ‖iteratedFDeriv ℝ j (fun p => ((g ∘ fst) p,snd p)) (x,y)‖ ≤ _
  rw [iteratedFDeriv_prodMk (sg.comp fst.contDiff).contDiffAt snd.contDiff.contDiffAt
    (by simp : (j:ℕ∞ω) ≤ ∞),ContinuousMultilinearMap.opNorm_prod]
  exact max_le left (right.trans one)

/-- The price precedes the parameter domain as well as the particular
smooth map of physical coefficients.  Its order-zero bound controls the
signed scalar together with both ground vectors and the Hessians. -/
theorem ground_packet_envelope (n m : ℕ) (c L : ℝ) (hc : 0 < c) (one : 1 ≤ L) :
    ∃ B ≥ (0:ℝ), ∀ {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ∀ (g : Z → GroundParameterSpace n), ContDiff ℝ ∞ g →
    ∀ x : Z, (∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ L) →
      (∀ y : CriticalEmbedding.E n, c*‖y‖^2 ≤ (parameterMark (g x)).damping y y) →
    ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ y : CriticalEmbedding.E n, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (fun p : Z × CriticalEmbedding.E n =>
        expandingForm (groundParameterMenu n c L hc) ρ (g p.1,p.2)) (x,y)‖ ≤
        B * Real.exp (-(c/2)*‖y‖^2) := by
  let A := groundParameterMenu n c L hc
  obtain ⟨Q,hQ,pay⟩ := expanding_form_price A (groundParameterMenu_plateau c L hc) m
  have nl := zero_le_one.trans one
  refine ⟨(m.factorial:ℝ)*Q*L^m,by positivity,?_⟩
  intro Z _ _ g sg x bound floor ρ hr y k hk
  have hit : g x ∈ A.parameters := by
    refine ⟨?_,Set.mem_iInter.mpr floor⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_trans _ (le_max_right 1 L)
    simpa only [norm_iteratedFDeriv_zero] using bound 0 (Nat.zero_le _)
  let pull := fun p : Z × CriticalEmbedding.E n => (g p.1,p.2)
  have sp : ContDiff ℝ ∞ pull := (sg.comp contDiff_fst).prodMk contDiff_snd
  have jets (j : ℕ) (hj : 1 ≤ j) (le : j ≤ k) :
      (1:ℝ)^j * ‖iteratedFDeriv ℝ j pull (x,y)‖ ≤ L := by
    rw [one_pow,one_mul]
    exact append_offset_price g sg x y one j hj (bound j (le.trans hk))
  have actual := ground_composite_jet (expandingForm A ρ) pull (x,y) m k hk
    (expanding_form_smooth A ρ) sp one_pos one
    (fun j hj => pay ρ hr (g x) hit y j (hj.trans hk)) jets
  rw [one_pow,one_mul] at actual
  apply actual.trans_eq
  change (m.factorial:ℝ)*(Q*Real.exp (-(c/2)*‖y‖^2))*L^m = _
  ring

#print axioms append_offset_price
#print axioms ground_packet_envelope

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
