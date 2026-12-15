import CriticalEmbedding.Feedback.FreshPhysicalTaylor
import CriticalEmbedding.Endpoint.AngularTaylorCubature

noncomputable section
open Module (Basis)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Matrix MatrixOrder ComplexOrder ComplexConjugate Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Endpoint.GaussianPrimary
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3200000

section Joint
variable {K Y : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Repeated jet extraction does not introduce factorials. -/
theorem fresh_norm_mixed_jet (f : K → Y) (z : K) (m j : ℕ) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ m f) z‖ =
      ‖iteratedFDeriv ℝ (j+m) f z‖ := by
  induction m generalizing j with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,Nat.add_zero]
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_fderiv, ih]
    rw [show j+1+m = j+m.succ by omega]

end Joint

section Slice
variable {K X V Y : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem fresh_slice_jet (f : K → Y) (A : V →L[ℝ] K) (p : K) (x : V)
    (reg : ContDiffAt ℝ ∞ f (p+A x)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun u => f (p+A u)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (p+A x)‖ * ‖A‖^j := by
  let g := fun u : K => f (p+u)
  have h : ContDiffAt ℝ j g (A x) :=
    (reg.comp (A x) (show ContDiffAt ℝ ∞ (fun t : K => p+t) (A x) from
      (contDiff_const.add contDiff_id).contDiffAt)).of_le (by simp)
  obtain ⟨Ω,hΩ,sΩ⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨O,incl,op,hit⟩ := _root_.mem_nhds_iff.mp hΩ
  have smooth := sΩ.mono incl
  have eq := A.iteratedFDerivWithin_comp_right smooth op.uniqueDiffOn
    (op.preimage A.continuous).uniqueDiffOn hit (i:=j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j (op.preimage A.continuous) hit,
    iteratedFDerivWithin_of_isOpen j op hit] at eq
  change ‖iteratedFDeriv ℝ j (g ∘ A) x‖ ≤ _
  rw [eq]
  apply ((iteratedFDeriv ℝ j g (A x)).norm_compContinuousLinearMap_le (fun _ : Fin j => A)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,g,iteratedFDeriv_comp_add_left] <;> exact le_rfl

/-- Restrict a mixed jet to the original physical offset directions.
Angular variables are not in this list. -/
def freshReceiverAxis (E : K → ℝ) (B : X →L[ℝ] K) (A : V →L[ℝ] K)
    (p : K) (m : ℕ) (u : V) : X [×m]→L[ℝ] ℝ :=
  (iteratedFDeriv ℝ m E (p+A u)).compContinuousLinearMap (fun _ => B)

theorem fresh_receiver_axis (E : K → ℝ) (B : X →L[ℝ] K) (A : V →L[ℝ] K)
    (p : K) (m : ℕ) (u : V) (reg : ContDiffAt ℝ ∞ E (p+A u)) (j : ℕ) :
    ContDiffAt ℝ ∞ (freshReceiverAxis E B A p m) u ∧
    ‖iteratedFDeriv ℝ j (freshReceiverAxis E B A p m) u‖ ≤
      ‖B‖^m * (‖iteratedFDeriv ℝ (j+m) E (p+A u)‖ * ‖A‖^j) := by
  let C : (K [×m]→L[ℝ] ℝ) →L[ℝ] (X [×m]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin m => B)
  have bc : ‖C‖ ≤ ‖B‖^m := by
    apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (norm_nonneg _) _)
    intro x
    exact (x.norm_compContinuousLinearMap_le (fun _ : Fin m => B)).trans_eq (by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm])
  let «D» := iteratedFDeriv ℝ m E
  let f := fun v => «D» (p+A v)
  have sm : ContDiffAt ℝ ∞ «D» (p+A u) := reg.iteratedFDeriv_right (by simp)
  have sf : ContDiffAt ℝ ∞ f u := sm.comp u (show ContDiffAt ℝ ∞ (fun v => p+A v) u from
    (contDiff_const.add A.contDiff).contDiffAt)
  refine ⟨C.contDiff.contDiffAt.comp u sf, ?_⟩
  have d := fresh_slice_jet «D» A p u sm j
  unfold «D» at d
  rw [fresh_norm_mixed_jet] at d
  exact (C.norm_iteratedFDeriv_comp_left (x:=u) (n:=j) sf (by simp)).trans
    (mul_le_mul bc d (norm_nonneg _) (by positivity))
end Slice

section Angular

variable {σ Θ B : Type*} [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ] [CompactSpace Θ]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  {μ : Measure Θ} [IsProbabilityMeasure μ] {coord : Θ → σ → ℝ} {p N : ℕ}
local notation "V" => EuclideanSpace ℝ σ

/-- There is no assumption that the window reaches any other marks than
the actual closed rays and a neighbourhood of those rays. In particular,
the straight segments are taken in the original angular parameter. -/
theorem fresh_rule_on_rays (Q : PositiveMomentRule μ
    (polynomialMoments (polynomialMomentExponent p) coord) N)
    (hc : Continuous coord) (g : V → B) (O : Set V) (op : IsOpen O)
    (smooth : ContDiffOn ℝ ∞ g O)
    (r size price : ℝ) (rp : 0 ≤ r) (pp : 0 ≤ price)
    (bounded : ∀ θ, ‖angularVector coord θ‖ ≤ size)
    (cost : ∀ θ, ∀ t ∈ Icc (0:ℝ) 1,
      t • (r • angularVector coord θ) ∈ O ∧
      ‖iteratedFDeriv ℝ (p+1) g (t • (r • angularVector coord θ))‖ ≤ price) :
    ‖(∑ j, Q.weight j • g (r • angularVector coord (Q.node j))) -
      ∫ θ, g (r • angularVector coord θ) ∂μ‖ ≤
        2*(price*(r*size)^(p+1)/(p.factorial : ℝ)) := by
  let ray := fun v : ℝ × Θ => v.1 • (r • angularVector coord v.2)
  let trace := ray '' (Icc (0:ℝ) 1 ×ˢ (univ : Set Θ))
  have reg : Continuous ray := continuous_fst.smul
    (((angularVector_continuous _ hc).const_smul r).comp continuous_snd)
  have cp : IsCompact trace := (isCompact_Icc.prod isCompact_univ).image reg
  have sub : trace ⊆ O := by
    rintro _ ⟨⟨t,θ⟩,hit,rfl⟩
    exact (cost θ t hit.1).1
  obtain ⟨U⟩ := exists_nativeMaterialBuffer trace O cp op sub
  have germ (θ : Θ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      U.extend g =ᶠ[𝓝 (t • (r • angularVector coord θ))] g :=
    U.extend_germ g (U.includes ⟨(t,θ),⟨ht,mem_univ _⟩,rfl⟩)
  have paid : ∀ θ, ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (p+1) (U.extend g) ((0:V)+t • (r • angularVector coord θ))‖ ≤ price := by
    intro θ t ht
    rw [zero_add,((germ θ t ht).iteratedFDeriv ℝ (p+1)).eq_of_nhds]
    exact (cost θ t ht).2
  have atnode (θ : Θ) : U.extend g (r • angularVector coord θ) = g (r • angularVector coord θ) := by
    simpa only [one_smul] using (germ θ 1 ⟨zero_le_one,le_rfl⟩).eq_of_nhds
  simpa only [zero_add,atnode] using
    Q.angular_taylor_error hc (U.extend g) ((U.extend_smooth op g smooth).of_le (by simp))
      0 r size price rp pp bounded paid

end Angular

section PhysicalHold
variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "coord" => EuclideanSpace.equiv I₀ ℝ
local notation "Pos₀" => {d : ℝ // 0<d}


variable {Z σ Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [Fintype σ] [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [CompactSpace Θ]
  {ν : Measure Θ} [IsProbabilityMeasure ν] {coordinates : Θ → σ → ℝ} {p N : ℕ}
local notation "V" => EuclideanSpace ℝ σ
local notation "Kₜ" => ((ℝ × Z) × X₀) × X₀

/-- Angular jets on a genuine observed slice. The angular lift enters
the material coordinate alone, whereas the offset tangent moves *both*
the observation and the Gaussian argument. -/
theorem fresh_observed_angular
    (Q : PositiveMomentRule ν (polynomialMoments (polynomialMomentExponent p) coordinates) N)
    (hc : Continuous coordinates) (f : Kₜ → ℝ) (m : ℕ)
    (U : Set Z) (op : IsOpen U) (z : Z) (L : V →L[ℝ] Z)
    (t d : ℝ) (dp : 0 ≤ d) (du : d ≤ 1) (x y : X₀)
    (r size price : ℝ) (rp : 0 ≤ r) (pp : 0 ≤ price)
    (bounded : ∀ θ, ‖angularVector coordinates θ‖ ≤ size)
    (smooth : ∀ w ∈ U, ContDiffAt ℝ ∞ f (((t,w),x),y))
    (cost : ∀ θ, ∀ s ∈ Icc (0:ℝ) 1,
      let w := z + L (s • (r • angularVector coordinates θ))
      w ∈ U ∧ ‖iteratedFDeriv ℝ (p+1+m) f (((t,w),x),y)‖ ≤ price) :
    let readout := fun θ =>
      (iteratedFDeriv ℝ m f (((t,z + L (r • angularVector coordinates θ)),x),y)
        ).compContinuousLinearMap (fun _ => freshOffsetTangent d)
    ‖(∑ j, Q.weight j • readout (Q.node j)) - ∫ θ, readout θ ∂ν‖ ≤
      2*(price*(‖L‖*(r*size))^(p+1)/(p.factorial : ℝ)) := by
  intro readout
  let A : V →L[ℝ] Kₜ :=
    (ContinuousLinearMap.inl ℝ ((ℝ × Z) × X₀) X₀).comp
      ((ContinuousLinearMap.inl ℝ (ℝ × Z) X₀).comp ((ContinuousLinearMap.inr ℝ ℝ Z).comp L))
  let B := freshOffsetTangent (n:=n) (P:=Z) d
  let base : Kₜ := (((t,z),x),y)
  let g := freshReceiverAxis f B A base m
  have coordEq (u : V) : base + A u = (((t,z+L u),x),y) := by simp [base,A]
  have read (θ : Θ) : readout θ = g (r • angularVector coordinates θ) := by
    simp only [g,freshReceiverAxis,coordEq,readout,B]
  have small : ‖A‖ ≤ ‖L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    simpa [A,Prod.norm_mk,max_eq_right (norm_nonneg _),max_eq_left (norm_nonneg _)] using L.le_opNorm u
  let O := (fun u => z+L u) ⁻¹' U
  have oo : IsOpen O := op.preimage (continuous_const.add L.continuous)
  have pay (u : V) (hu : z+L u ∈ U) :
      ContDiffAt ℝ ∞ g u ∧ ‖iteratedFDeriv ℝ (p+1) g u‖ ≤
        ‖B‖^m * (‖iteratedFDeriv ℝ (p+1+m) f (((t,z+L u),x),y)‖ * ‖A‖^(p+1)) := by
    have h : ContDiffAt ℝ ∞ f (base+A u) := by rw [coordEq]; exact smooth _ hu
    simpa only [coordEq] using fresh_receiver_axis f B A base m u h (p+1)
  have reg : ContDiffOn ℝ ∞ g O := fun u hu => (pay u hu).1.contDiffWithinAt
  simp only [read,mul_pow,mul_assoc]
  have obs := fresh_rule_on_rays Q hc g O oo reg r size (price*‖L‖^(p+1)) rp
    (by positivity) bounded
  have lhs : ∀ θ, ∀ s ∈ Icc (0:ℝ) 1, s • (r • angularVector coordinates θ) ∈ O ∧
      ‖iteratedFDeriv ℝ (p+1) g (s • (r • angularVector coordinates θ))‖ ≤ price*‖L‖^(p+1) := by
    intro θ s hs
    obtain ⟨hu,low⟩ := cost θ s hs
    refine ⟨hu,((pay _ hu).2.trans ?_)⟩
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) (fresh_offset_tangent_norm d dp du))).trans
        (mul_le_mul low (pow_le_pow_left₀ (norm_nonneg _) small _) (by positivity) pp)
  simpa only [mul_pow,mul_assoc] using obs lhs

end PhysicalHold

#print axioms fresh_rule_on_rays
#print axioms fresh_observed_angular
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
