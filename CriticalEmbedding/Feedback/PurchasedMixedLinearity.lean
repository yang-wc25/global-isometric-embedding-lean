import CriticalEmbedding.Feedback.PurchasedMixedAnnulus

/-!
# Additivity of a purchased mixed word

The two source summands use the identical geometry, determinant,
integer character and feedback depth. The covector derivatives are
taken on the open solving chart before the zero extension.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology InnerProductSpace NNReal
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets
open CriticalEmbedding.Phase1 Correction.IntegerCarriers

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {«ι» J S V : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Word" => MixedIntegerWord κ «ι» S V n q
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

private theorem purchased_inverse_add {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : A →L[ℝ] B) (bij : Function.Bijective F) (u v : B) :
    Function.invFun F (u+v) = Function.invFun F u + Function.invFun F v := by
  apply bij.injective
  rw [Function.rightInverse_invFun bij.surjective,map_add,
    Function.rightInverse_invFun bij.surjective,Function.rightInverse_invFun bij.surjective]

private theorem purchased_covector_read_add {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] (inc : K →L[ℝ] S)
    (mixed : StrongDual ℝ X →L[ℝ] StrongDual ℝ K) (bij : Function.Bijective mixed)
    (d : ℝ) (U V₀ W : StrongDual ℝ S) (eq : W = U + V₀) :
    let solve := fun P : StrongDual ℝ S => Function.invFun mixed (P.comp inc)
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    sharp (d • solve W) = sharp (d • solve U) + sharp (d • solve V₀) := by
  intro solve sharp
  have add : solve W = solve U + solve V₀ := by
    dsimp only [solve]
    rw [eq,ContinuousLinearMap.add_comp]
    exact purchased_inverse_add mixed bij (U.comp inc) (V₀.comp inc)
  rw [add,smul_add,map_add]

private theorem purchased_covectors_add (geo : IntegerWordGeometry S n q)
    (A B T : Rows) {z : X} (bij : Function.Bijective (geo.mixed z))
    (left : T.1 z = A.1 z + B.1 z) (right : T.2 z = A.2 z + B.2 z) :
    let cov := integerReturnCovectors geo.shape geo.mixed
    (cov T).1 z = (cov A).1 z + (cov B).1 z ∧
      (cov T).2 z = (cov A).2 z + (cov B).2 z := by
  intro cov
  exact ⟨purchased_covector_read_add (geo.shape z).ker.subtypeL (geo.mixed z) bij
      (1/2) (A.2 z) (B.2 z) (T.2 z) right,
    purchased_covector_read_add (geo.shape z).ker.subtypeL (geo.mixed z) bij
      (-1/2) (A.1 z) (B.1 z) (T.1 z) left⟩

private theorem purchased_feedback_add (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : ℝ)
    (G : X → Y) (U V₀ W : X → X) {z : X} (germ : W =ᶠ[𝓝 z] U + V₀)
    (u : DifferentiableAt ℝ U z) (v : DifferentiableAt ℝ V₀ z) :
    integerFeedbackRow j w G W z = integerFeedbackRow j w G U z + integerFeedbackRow j w G V₀ z := by
  have der : fderiv ℝ W z = fderiv ℝ U z + fderiv ℝ V₀ z := by
    rw [germ.fderiv_eq,fderiv_add u v]
  have val : W z = U z+V₀ z := germ.eq_of_nhds
  have form : packetLeviCivitaForm G W z = packetLeviCivitaForm G U z + packetLeviCivitaForm G V₀ z := by
    ext a b
    change inner ℝ (fderiv ℝ W z a) b + inner ℝ (fderiv ℝ W z b) a - 2 * inner ℝ _ (W z) =
      (inner ℝ (fderiv ℝ U z a) b + inner ℝ (fderiv ℝ U z b) a - 2 * inner ℝ _ (U z)) +
      (inner ℝ (fderiv ℝ V₀ z a) b + inner ℝ (fderiv ℝ V₀ z b) a - 2 * inner ℝ _ (V₀ z))
    rw [der,val]
    simp only [ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
    ring
  change ((-w) • integerFeedbackStressRead j) (packetLeviCivitaForm G W z) = _
  rw [form,map_add] <;> rfl

private theorem purchased_envelope_add (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] E q)
    (frame : E q →L[ℝ] Y) (strength : E q →L[ℝ] E q) (dF : X →L[ℝ] Y)
    (μ w sign : ℝ) (a b u v : X) (r s : StrongDual ℝ S) :
    let op := integerCarrierEnvelopeAt j ξ H B frame strength dF μ w sign
    op (a+b) (u+v) (r+s) = op a u r + op b v s := by
  intro op
  have stress (c d : StrongDual ℝ X) :
      mixedStressCovector j ξ (c+d) = mixedStressCovector j ξ c + mixedStressCovector j ξ d := by
    unfold mixedStressCovector
    rw [map_add]
    ext y
    exact map_add ξ (((contractionKernelCovectorOperator j.toLinearMap) c) y)
      (((contractionKernelCovectorOperator j.toLinearMap) d) y)
  have row (c d : StrongDual ℝ S) :
      metricRowCoefficient H B (c+d) = metricRowCoefficient H B c + metricRowCoefficient H B d := by
    ext y
    rfl
  have center (c d : StrongDual ℝ S) :
      sign • (c+d) - (1/2:ℝ) • (r+s) =
      (sign • c - (1/2:ℝ) • r)+(sign • d - (1/2:ℝ) • s) := by
    rw [smul_add,smul_add]
    abel
  unfold op integerCarrierEnvelopeAt
  rw [map_add (InnerProductSpace.toDual ℝ X),stress,center,row,smul_add]
  simp only [map_add]
  abel

/-- Additivity on the original guard. The derivative is paid by
regularity of each actual inverse with the fixed shape pencil. -/
private theorem purchased_row_sum (geo : IntegerWordGeometry S n q)
    {O : Set X} (op : IsOpen O) (inv : ∀ z ∈ O, Function.Bijective (geo.mixed z))
    (A B T : Rows) (H : ∀ z ∈ O, T.1 z = A.1 z + B.1 z ∧ T.2 z = A.2 z + B.2 z)
    (L : ℕ) (reg : ∀ P : Rows, P = A ∨ P = B → ∀ d ≤ L, ∀ z ∈ O,
      let cov := integerReturnCovectors geo.shape geo.mixed (geo.rows P d)
      DifferentiableAt ℝ cov.1 z ∧ DifferentiableAt ℝ cov.2 z)
    (d : ℕ) (hd : d ≤ L) (z : X) (hz : z ∈ O) :
    (geo.rows T d).1 z = (geo.rows A d).1 z + (geo.rows B d).1 z ∧
      (geo.rows T d).2 z = (geo.rows A d).2 z + (geo.rows B d).2 z := by
  revert hd z
  induction d with
  | zero => exact fun _ z hz => H z hz
  | succ d ih =>
    intro hd z hz
    let C := fun P : Rows => integerReturnCovectors geo.shape geo.mixed (geo.rows P d)
    have sum (y : X) (hy : y ∈ O) :
        (C T).1 y = (C A).1 y + (C B).1 y ∧ (C T).2 y = (C A).2 y + (C B).2 y :=
      purchased_covectors_add geo (geo.rows A d) (geo.rows B d) (geo.rows T d)
        (inv y hy) (ih (Nat.le_of_succ_le hd) y hy).1 (ih (Nat.le_of_succ_le hd) y hy).2
    have hu := reg A (.inl rfl) d (Nat.le_of_succ_le hd) z hz
    have hv := reg B (.inr rfl) d (Nat.le_of_succ_le hd) z hz
    have first : (C T).1 =ᶠ[𝓝 z] (C A).1 + (C B).1 := by
      filter_upwards [op.mem_nhds hz] with y hy
      exact (sum y hy).1
    have second : (C T).2 =ᶠ[𝓝 z] (C A).2 + (C B).2 := by
      filter_upwards [op.mem_nhds hz] with y hy
      exact (sum y hy).2
    exact ⟨purchased_feedback_add geo.quotient geo.width geo.reference _ _ _ first hu.1 hv.1,
      purchased_feedback_add geo.quotient geo.width geo.reference _ _ _ second hu.2 hv.2⟩

private theorem purchased_position_add (geo : IntegerWordGeometry S n q)
    (carrier : X → ℂ) (A B T : Rows) (d : ℕ) {z : X} (bij : Function.Bijective (geo.mixed z))
    (same : (geo.rows T d).1 z = (geo.rows A d).1 z + (geo.rows B d).1 z ∧
      (geo.rows T d).2 z = (geo.rows A d).2 z + (geo.rows B d).2 z) :
    (geo.positions T carrier d).1 z = (geo.positions A carrier d).1 z + (geo.positions B carrier d).1 z ∧
    (geo.positions T carrier d).2 z = (geo.positions A carrier d).2 z + (geo.positions B carrier d).2 z := by
  let C := fun U => integerReturnCovectors geo.shape geo.mixed (geo.rows U d)
  have cov : (C T).1 z = (C A).1 z + (C B).1 z ∧ (C T).2 z = (C A).2 z + (C B).2 z :=
    purchased_covectors_add geo (geo.rows A d) (geo.rows B d) (geo.rows T d) bij same.1 same.2
  have left : (geo.envelopes T d).1 z = (geo.envelopes A d).1 z + (geo.envelopes B d).1 z := by
    change integerCarrierEnvelopeAt _ _ _ _ _ _ _ _ _ _ ((C T).1 z) ((C T).2 z) ((geo.rows T d).1 z) = _
    rw [cov.1,cov.2,same.1]
    exact purchased_envelope_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have right : (geo.envelopes T d).2 z = (geo.envelopes A d).2 z + (geo.envelopes B d).2 z := by
    change integerCarrierEnvelopeAt _ _ _ _ _ _ _ _ _ _ ((C T).2 z) ((C T).1 z) ((geo.rows T d).2 z) = _
    rw [cov.2,cov.1,same.2]
    exact purchased_envelope_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  constructor <;> ext i <;>
    simp only [IntegerWordGeometry.positions, integerModulatedPositions, left, right, PiLp.toLp_apply,
      PiLp.add_apply, Pi.add_apply, Complex.ofReal_add, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im] <;> ring

private theorem purchased_mixed_invert
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ V} {R : MixedInverseRates} {src : Word}
    {e : OpenPartialHomeomorph M X} {G : M → Y} {μ h : ℝ} {N : ℕ}
    (raw : R.words j β basis src e G μ h N) (hΔ : 0 < src.determinant) :
    let geo := src.geometry j e G μ h
    ∀ z ∈ src.domain, Function.Bijective (geo.mixed z) := by
  intro geo z hz
  apply integerFeedback_bijective_of_reading β basis (src.kernel.fiberEquiv z (raw.inKernel hz)) (geo.mixed z)
  have same : (fun i l ↦ geo.mixed z (β l) (src.kernel.fiberEquiv z (raw.inKernel hz) (basis i)) : Matrix J J ℝ) =
      fun i l ↦ coordinatePencilOperator j (src.xi (h^src.exponent) z) (ContinuousLinearMap.id ℝ S)
        (β l) (src.kernel.inclusion z (basis i)) := by
    funext i l
    change mixedStressCovector j (src.xi (h^src.exponent) z) (β l)
        (src.kernel.fiberEquiv z (raw.inKernel hz) (basis i) : S) =
      mixedStressCovector j (src.xi (h^src.exponent) z) (β l) (src.kernel.inclusion z (basis i))
    rw [src.kernel.inclusion_eq z (raw.inKernel hz) (basis i)]
  have detEq := congrArg (fun A : Matrix J J ℝ ↦ A.det) same
  exact fun zero ↦ (abs_pos.mp (hΔ.trans_le (raw.det z hz))) (detEq.symm.trans zero)

/-- Read the derivatives of the two actual tangent fields from the
registered shape rows and the charged inputs of the finite recursion. -/
theorem purchased_mixed_covector_derivatives
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ V} {R : MixedInverseRates} {src : Word}
    {e : OpenPartialHomeomorph M X} {G : M → Y} {μ h : ℝ} {m L : ℕ}
    (raw : R.words j β basis src e G μ h (m+3+L))
    (he : e ∈ maximalAtlas IM ∞ M) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ G)
    (hh : 0 < h) (hΔ : 0 < src.determinant) (w1 : h^src.exponent ≤ 1)
    (T : Rows) {s : ℝ} (hs : 0 < s)
    (input : IntegerReturnInput src.domain src.samples src.outerBody
      (Real.sqrt (h^src.exponent)) (m+3+L) s T) :
    let geo := src.geometry j e G μ h
    ∀ d ≤ L, ∀ z ∈ src.domain,
      let cov := integerReturnCovectors geo.shape geo.mixed (geo.rows T d)
      DifferentiableAt ℝ cov.1 z ∧ DifferentiableAt ℝ cov.2 z := by
  intro geo d hd z hz cov
  let w := h^src.exponent
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have small : w ≤ Real.sqrt w := by
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg w,mul_nonneg hw.le (sub_nonneg.mpr w1)]
  have reg : ContDiffOn ℝ ∞ geo.reference src.domain :=
    (((smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono raw.inChart)
  obtain ⟨_,_,ledger⟩ := exists_integerReturn_geometry_budget («ι» := κ) (k := q) j β basis m L
    R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse R.frame R.strength R.immersion R.position
    R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2 R.frame.2 R.strength.2
    R.immersion.2 R.position.2
  have source := ledger (Real.sqrt w) src.determinant (Real.sqrt_pos.2 hw) hΔ raw.determinant_le_one
    src.domain src.samples raw.openDomain raw.sample src.label src.phase src.wavelength w hw small
    raw.fastest raw.mass raw.phaseSmooth raw.phaseValue raw.phaseJet geo.reference μ src.H src.B
    src.frame src.strength reg raw.immersion raw.reserve raw.position raw.positive raw.surj raw.shape
    raw.rowSmooth raw.rowJet raw.frameSmooth raw.strengthSmooth src.center src.kernel raw.inKernel
    raw.det raw.kernelValue raw.inverseValue raw.frameJet src.outerBody raw.compact.isClosed T s hs input d hd
  obtain ⟨_,_,shape⟩ :=
    CriticalEmbedding.ThirdBatch09.exists_actual_shape_map_jet_bound_of_normalized_row_bounds j
  have hB : ContDiffOn ℝ ∞ src.B src.domain := by
    apply contDiffOn_infty.mpr
    intro k
    have b := shape q (criticalDim n) (k+2) 0 μ (by omega) le_rfl src.domain raw.openDomain
      geo.reference src.frame src.strength src.B raw.shape (fun _ => 0)
      (fun i => contDiffOn_infty.mp (raw.rowSmooth i) (k+2))
      (by intro i y hy; simp [show k+2-1 = k+1 by omega])
    exact b.1.of_le (by exact_mod_cast (show k ≤ k+2 by omega))
  have room := raw.openDomain.mem_nhds hz
  have mem : ∀ᶠ y in 𝓝 z, y ∈ src.domain := room
  have inv := purchased_mixed_invert raw hΔ
  have hC := mixed_integer_carrier_coefficients_contDiffAt 1 z src.label src.phase src.wavelength w
    (fun l hl => contDiffAt_infty.mp ((raw.phaseSmooth l hl z hz).contDiffAt room) (1+1))
    j src.H (mem.mono fun y hy => raw.positive y hy) src.B
    (contDiffAt_infty.mp ((hB z hz).contDiffAt room) 1)
    (mem.mono fun y hy => raw.surj y hy) (geo.rows T d).1 (geo.rows T d).2
    (contDiffAt_infty.mp ((source.1 z hz).contDiffAt room) 1)
    (contDiffAt_infty.mp ((source.2.1 z hz).contDiffAt room) 1)
    src.frame src.strength (contDiffAt_infty.mp ((raw.frameSmooth z hz).contDiffAt room) 1)
    (contDiffAt_infty.mp ((raw.strengthSmooth z hz).contDiffAt room) 1)
    (mem.mono fun y hy => inv y hy)
  exact ⟨hC.1.differentiableAt (by simp),hC.2.1.differentiableAt (by simp)⟩

private theorem purchased_placed_sums (e : OpenPartialHomeomorph M X)
    {O : Set X} {L : ℕ} (a b t : Fin (L+1) → X → Y)
    (eq : ∀ d, ∀ z ∈ O, t d z = a d z + b d z) :
    integerReturnPlace e O (∑ d, t d) =
      integerReturnPlace e O (∑ d, a d) + integerReturnPlace e O (∑ d, b d) := by
  classical
  funext x
  simp only [Pi.add_apply,integerReturnPlace_apply]
  by_cases hx : x ∈ e.source ∧ e x ∈ O
  · simp only [if_pos hx,Finset.sum_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => eq d (e x) hx.2
  · simp [hx]

variable [Fintype «ι»] [T2Space M]

/-- Split the installed mode itself into the two finite responses to
the high-order source and its small tail. The zero extensions, guards
and both physical fields agree even if the original receipt stored a
different order. No second geometric election is performed. -/
theorem purchased_mixed_split
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ V} {R : MixedInverseRates} {src : Word}
    {e : OpenPartialHomeomorph M X} {G : M → Y} {μ h : ℝ} {m L : ℕ}
    (raw : R.words j β basis src e G μ h (m+3+L))
    (he : e ∈ maximalAtlas IM ∞ M) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ G)
    (nonzero : μ ≠ 0) (hh : 0 < h) (hΔ : 0 < src.determinant) (w1 : h^src.exponent ≤ 1)
    (A B : Rows) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (left : IntegerReturnInput src.domain src.samples src.outerBody
      (Real.sqrt (h^src.exponent)) (m+3+L) a A)
    (right : IntegerReturnInput src.domain src.samples src.outerBody
      (Real.sqrt (h^src.exponent)) (m+3+L) b B)
    (same : ∀ z ∈ src.domain, src.forcing.1 z = A.1 z+B.1 z ∧ src.forcing.2 z = A.2 z+B.2 z)
    (stored : ℕ) (C K : ℝ) (paid : src.sourcePlaced j e G stored L μ h C K) :
    let sa : Word := { src with forcing := A, seed := a }
    let sb : Word := { src with forcing := B, seed := b }
    let fees := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R m L
    let p := src.purchasedPiece j e G stored L μ h C K raw.openDomain raw.inChart paid
    ∃ (first : sa.sourcePlaced j e G m L μ h fees.1 fees.2)
      (last : sb.sourcePlaced j e G m L μ h fees.1 fees.2),
    let u := sa.purchasedPiece j e G m L μ h fees.1 fees.2 raw.openDomain raw.inChart first
    let v := sb.purchasedPiece j e G m L μ h fees.1 fees.2 raw.openDomain raw.inChart last
    p.paid.mode.realField = u.paid.mode.realField + v.paid.mode.realField ∧
    p.paid.mode.imagField = u.paid.mode.imagField + v.paid.mode.imagField := by
  intro sa sb fees p
  have ra : R.words j β basis sa e G μ h (m+3+L) :=
    { raw with seed_pos := ha, input := left }
  have rb : R.words j β basis sb e G μ h (m+3+L) :=
    { raw with seed_pos := hb, input := right }
  have buy := (mixedUnitFees_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R m L).2.2
  refine ⟨buy sa e he G smooth μ h nonzero hh hΔ w1 ra,
    buy sb e he G smooth μ h nonzero hh hΔ w1 rb,?_⟩
  intro u v
  let geo := src.geometry j e G μ h
  have inv := purchased_mixed_invert raw hΔ
  have reg : ∀ P : Rows, P = A ∨ P = B → ∀ d ≤ L, ∀ z ∈ src.domain,
      let cov := integerReturnCovectors geo.shape geo.mixed (geo.rows P d)
      DifferentiableAt ℝ cov.1 z ∧ DifferentiableAt ℝ cov.2 z := by
    intro P which
    rcases which with rfl | rfl
    · exact purchased_mixed_covector_derivatives raw he smooth hh hΔ w1 _ ha left
    · exact purchased_mixed_covector_derivatives raw he smooth hh hΔ w1 _ hb right
  have row := purchased_row_sum geo raw.openDomain inv A B src.forcing same L reg
  have add (d : Fin (L+1)) (z : X) (hz : z ∈ src.domain) :=
    purchased_position_add geo src.carrier A B src.forcing d.val (inv z hz)
      (row d.val (Nat.le_of_lt_succ d.isLt) z hz)
  let loc := fun (U : Rows) (d : Fin (L+1)) => geo.positions U src.carrier d.val
  constructor
  · rw [p.paid.realPlacement,u.paid.realPlacement,v.paid.realPlacement]
    exact purchased_placed_sums (O:=src.domain) (L:=L) e
      (fun d => (loc A d).1) (fun d => (loc B d).1) (fun d => (loc src.forcing d).1)
      (fun d z hz => (add d z hz).1)
  · rw [p.paid.imagPlacement,u.paid.imagPlacement,v.paid.imagPlacement]
    exact purchased_placed_sums (O:=src.domain) (L:=L) e
      (fun d => (loc A d).2) (fun d => (loc B d).2) (fun d => (loc src.forcing d).2)
      (fun d z hz => (add d z hz).2)

/-- Observe a mode on a given chart with the same demodulation used
by its installed slot. Both derivatives refer to the global fields. -/
def purchasedMixedVelocity (ob : OpenPartialHomeomorph M X) (phase : X → ℂ)
    (P : QuarticModeField n M) (z : X) :=
  let re := (actualVelocity (I:=IM) P.realField (ob.symm z)).comp (inverseChartTangent ob z)
  let im := (actualVelocity (I:=IM) P.imagField (ob.symm z)).comp (inverseChartTangent ob z)
  let a := (phase z)⁻¹
  (a.re • re-a.im • im,(-a.im) • re-a.re • im)

/-- Equality of the two physical positions gives equality of their
full velocity read, on every receiving chart. -/
theorem purchased_mixed_velocity_sum (P A B : QuarticModeField n M)
    (sa : ContMDiff IM 𝓘(ℝ,Y) ∞ A.imagField)
    (sb : ContMDiff IM 𝓘(ℝ,Y) ∞ B.imagField)
    (left : P.realField = A.realField+B.realField)
    (right : P.imagField = A.imagField+B.imagField)
    {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count)
    (re : W.realField i = P.realField) (im : W.imagField i = P.imagField)
    (ob : OpenPartialHomeomorph M X) (z : X) :
    fullIntegerVelocityOperators tab ob z (some i) =
      purchasedMixedVelocity ob (tab.phase i) A z + purchasedMixedVelocity ob (tab.phase i) B z := by
  have real : actualVelocity (I:=IM) (W.realField i) (ob.symm z) =
      actualVelocity (I:=IM) A.realField (ob.symm z)+actualVelocity (I:=IM) B.realField (ob.symm z) := by
    rw [re,left]
    exact ambientDerivative_add _ _ A.realSmooth B.realSmooth _
  have imag : actualVelocity (I:=IM) (W.imagField i) (ob.symm z) =
      actualVelocity (I:=IM) A.imagField (ob.symm z)+actualVelocity (I:=IM) B.imagField (ob.symm z) := by
    rw [im,right]
    exact ambientDerivative_add _ _ sa sb _
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro u <;>
    simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,
      purchasedMixedVelocity,real,imag,Prod.fst_add,Prod.snd_add,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      smul_add] <;> abel

private theorem purchased_annular_field
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ coefficient : ℝ≥0, 1 ≤ gain ∧
      ∀ (src : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^src.exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*src.determinant →
      gain*(w/(Real.sqrt w*src.determinant)) ≤ 1 →
      ∀ raw : R.words j β basis src e G μ h (m+3+L),
      ∀ (stored : ℕ) (C K : ℝ) (paid : src.sourcePlaced j e G stored L μ h C K),
      let p := src.purchasedPiece j e G stored L μ h C K raw.openDomain raw.inChart paid
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ∀ (Z : Set X), Z ⊆ src.samples → ∀ (seed : ℝ), 0 < seed →
      IntegerReturnInput src.domain Z src.outerBody ell (m+3+L) seed src.forcing →
      let read := purchasedMixedVelocity e src.carrier p.paid.mode
      let fee := (coefficient:ℝ)*δ^(-3/2:ℝ)*seed
      ForcingJet (m+2) ell src.domain Z (fun z => (read z).1) fee ∧
      ForcingJet (m+2) ell src.domain Z (fun z => (read z).2) fee := by
  obtain ⟨gain,c,one,buy⟩ := purchased_annular_piece
    (κ:=κ) (M:=M) («ι»:=«ι») (q:=q) j β basis R m L det
  refine ⟨gain,c,one,?_⟩
  intro src e he G smooth μ h δ bound hp dp w dw w1 floor small raw stored C K paid p ell
    Z sub seed sp input read fee
  obtain ⟨_,_,cap,jets⟩ := buy src e he G smooth μ h δ bound hp dp dw w1 floor small raw
    Z sub seed sp input
  let mode := p.paid.mode
  let W : QuarticWeight n M :=
    ⟨1,fun _ => 0,fun _ => mode.realField,fun _ => mode.imagField,contMDiff_const,
      fun _ => mode.realSmooth,fun _ => w⟩
  let tab := WeightCarrierTable.integer W (fun _ => src.label) src.phase src.wavelength
  let i : Fin W.count := ⟨0,Nat.zero_lt_one⟩
  have trial := jets stored C K paid W tab i rfl rfl rfl
  exact ⟨trial.1.increase cap,trial.2.1.increase cap⟩

/-- The high-order prefix and low-order remainder are charged on
their respective native orders. The geometry was bought to the higher
order, while only the prefix needs a source at that order. The equality
is with the full clock of the original installation on any chart. -/
theorem purchased_mixed_clock_split
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (R : MixedInverseRates) (m high L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ early late : ℝ≥0, 1 ≤ gain ∧
      ∀ (src : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
      (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h δ : ℝ), μ ≠ 0 → |μ| ≤ 1 →
      ∀ (hh : 0 < h), 0 < δ →
      let w := h^src.exponent
      δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*src.determinant →
      gain*(w/(Real.sqrt w*src.determinant)) ≤ 1 →
      ∀ raw : R.words j β basis src e G μ h (m+3+L),
      R.words j β basis src.blank e G μ h (high+3+L) →
      ∀ (stored : ℕ) (C K : ℝ) (paid : src.sourcePlaced j e G stored L μ h C K),
      let p := src.purchasedPiece j e G stored L μ h C K raw.openDomain raw.inChart paid
      let ell : {s : ℝ // 0 < s} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ∀ (A B : Rows) (a b : ℝ), 0 < a → 0 < b → m ≤ high →
      IntegerReturnInput src.domain src.samples src.outerBody ell (high+3+L) a A →
      IntegerReturnInput src.domain src.samples src.outerBody ell (m+3+L) b B →
      (∀ z ∈ src.domain, src.forcing.1 z = A.1 z+B.1 z ∧ src.forcing.2 z = A.2 z+B.2 z) →
      ∃ U V₁ : QuarticModeField n M,
        p.paid.mode.realField = U.realField + V₁.realField ∧
        p.paid.mode.imagField = U.imagField + V₁.imagField ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ U.imagField ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ V₁.imagField ∧
        tsupport U.realField ⊆ e.symm '' src.outerBody ∧ tsupport U.imagField ⊆ e.symm '' src.outerBody ∧
        tsupport V₁.realField ⊆ e.symm '' src.outerBody ∧ tsupport V₁.imagField ⊆ e.symm '' src.outerBody ∧
        (∀ {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count),
          W.realField i = p.paid.mode.realField → W.imagField i = p.paid.mode.imagField →
          ∀ (ob : OpenPartialHomeomorph M X) (z : X), fullIntegerVelocityOperators tab ob z (some i) =
            purchasedMixedVelocity ob (tab.phase i) U z + purchasedMixedVelocity ob (tab.phase i) V₁ z) ∧
        ∀ Z : Set X, Z ⊆ src.samples → ∀ u v : ℝ, 0 < u → 0 < v →
          IntegerReturnInput src.domain Z src.outerBody ell (high+3+L) u A →
          IntegerReturnInput src.domain Z src.outerBody ell (m+3+L) v B →
          let first := purchasedMixedVelocity e src.carrier U
          let last := purchasedMixedVelocity e src.carrier V₁
          let fee₁ := (early:ℝ)*δ^(-3/2:ℝ)*u
          let fee₂ := (late:ℝ)*δ^(-3/2:ℝ)*v
          ForcingJet (high+2) ell src.domain Z (fun z => (first z).1) fee₁ ∧
          ForcingJet (high+2) ell src.domain Z (fun z => (first z).2) fee₁ ∧
          ForcingJet (m+2) ell src.domain Z (fun z => (last z).1) fee₂ ∧
          ForcingJet (m+2) ell src.domain Z (fun z => (last z).2) fee₂ := by
  obtain ⟨g₁,k₁,hg₁,earlyPrice⟩ := purchased_annular_field
    (κ:=κ) (M:=M) («ι»:=«ι») (q:=q) j β basis R high L det
  obtain ⟨g₂,k₂,hg₂,remainder⟩ := purchased_annular_field
    (κ:=κ) (M:=M) («ι»:=«ι») (q:=q) j β basis R m L det
  refine ⟨max g₁ g₂,k₁,k₂,hg₁.trans (le_max_left _ _),?_⟩
  intro src e he G smooth μ h δ nz bound hp dp w dw w1 floor small raw geom stored C K paid p ell
    A B a b ha hb enough left right same
  have hΔ : 0 < src.determinant := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos det.2 bad))
      ((Real.rpow_pos_of_pos dp (1/2:ℝ)).trans_le floor)
  have ratio : 0 ≤ w/(Real.sqrt w*src.determinant) :=
    div_nonneg (dp.le.trans dw) (mul_nonneg (Real.sqrt_nonneg _) hΔ.le)
  have small₁ := (mul_le_mul_of_nonneg_right (le_max_left g₁ g₂) ratio).trans small
  have small₂ := (mul_le_mul_of_nonneg_right (le_max_right g₁ g₂) ratio).trans small
  have low : IntegerReturnInput src.domain src.samples src.outerBody ell (m+3+L) a A :=
    ⟨left.1,left.2.1,left.2.2.1,fun i hi => left.2.2.2 i (by omega)⟩
  let sa : Word := { src with forcing := A, seed := a }
  let sb : Word := { src with forcing := B, seed := b }
  have ra : R.words j β basis sa e G μ h (high+3+L) :=
    { geom with seed_pos := ha, input := left }
  have rb : R.words j β basis sb e G μ h (m+3+L) :=
    { raw with seed_pos := hb, input := right }
  let fees := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R m L
  obtain ⟨first,last,real,imag⟩ := purchased_mixed_split raw he smooth nz hp hΔ w1 A B ha hb low right
    same stored C K paid
  let u := sa.purchasedPiece j e G m L μ h fees.1 fees.2 raw.openDomain raw.inChart first
  let v := sb.purchasedPiece j e G m L μ h fees.1 fees.2 raw.openDomain raw.inChart last
  have ka : e.symm '' sa.body ⊆ e.symm '' src.outerBody :=
    Set.image_mono (mixedWordBody_subset A raw.compact.isClosed left.2.2.1)
  have kb : e.symm '' sb.body ⊆ e.symm '' src.outerBody :=
    Set.image_mono (mixedWordBody_subset B raw.compact.isClosed right.2.2.1)
  refine ⟨u.paid.mode,v.paid.mode,real,imag,u.paid.imagSmooth,v.paid.imagSmooth,
    u.paid.realSupport.trans ka,u.paid.imagSupport.trans ka,
    v.paid.realSupport.trans kb,v.paid.imagSupport.trans kb,?_,?_⟩
  · intro W tab i re im ob z
    exact purchased_mixed_velocity_sum p.paid.mode u.paid.mode v.paid.mode u.paid.imagSmooth
      v.paid.imagSmooth real imag tab i re im ob z
  intro Z sub x y xp yp za zb early late fee₁ fee₂
  have hi := earlyPrice sa e he G smooth μ h δ bound hp dp dw w1 floor small₁ ra m fees.1 fees.2
    first Z sub x xp za
  have lo := remainder sb e he G smooth μ h δ bound hp dp dw w1 floor small₂ rb m fees.1 fees.2
    last Z sub y yp zb
  exact ⟨hi.1,hi.2,lo⟩

#print axioms purchasedMixedVelocity
#print axioms purchased_mixed_velocity_sum
#print axioms purchased_mixed_clock_split

#print axioms purchased_mixed_covector_derivatives
#print axioms purchased_mixed_split

end CriticalEmbedding.Convergence
end
