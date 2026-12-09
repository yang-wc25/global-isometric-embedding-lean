import CriticalEmbedding.Coefficients.NativeFourDirectionPulsePacket
import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.H1FixedCoverTransport

/-! The approximation used to elect the horizontal reference normal is
chosen before the finite debit. The comparison radius comes from the
Gram identity of the C¹ isometric immersion in its own metric. The
later H2 placement and its normal transport use that same immersion. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Stress
open scoped ContDiff Topology InnerProductSpace Classical
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation "Nrm" F x => normalSpace (I := IM) F x

def referenceDerivativeBound (g : Draft.Metric n M) (f P : M → Amb) (a : ℝ) : Prop :=
  ∀ x (v : TangentSpace IM x),
    ‖mvfderiv IM P x v-mvfderiv IM f x v‖^2≤a^2*g.inner x v v

/-- The estimate is uniform over the chosen manifold and both
placements. No constant depends on the normal bundle of either smooth
approximation. -/
theorem reference_projection_estimate (g : Draft.Metric n M) (f P u : M → Amb)
    (hf : Draft.c1Realizes g f) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (ca : a≤1/2) (cb : b≤1/2)
    (p : referenceDerivativeBound g f P a) (h : referenceDerivativeBound g f u b) (x : M) :
    ‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤4*(a+b) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI metricNorm (y : M) : NormedAddCommGroup (TangentSpace IM y) :=
    (g.toRiemannianMetric.toCore y).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt y) (g.toRiemannianMetric.isVonNBounded y)
  letI metricInner (y : M) : InnerProductSpace ℝ (TangentSpace IM y) :=
    .ofCoreOfTopology (g.toRiemannianMetric.toCore y)
      (g.toRiemannianMetric.continuousAt y) (g.toRiemannianMetric.isVonNBounded y)
  have metric_sq (v : TangentSpace IM x) : g.inner x v v = ‖v‖^2 := by
    change inner ℝ v v = ‖v‖^2
    exact real_inner_self_eq_norm_sq v
  let A := mvfderiv IM f x
  let B := mvfderiv IM P x
  let C := mvfderiv IM u x
  have exactNorm (v : TangentSpace IM x) : ‖A v‖=‖v‖ := by
    have e := congrArg (fun q : Draft.Form n M => q x v v) hf.2.2
    change inner ℝ (A v) (A v)=g.inner x v v at e
    rw [real_inner_self_eq_norm_sq,metric_sq v] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  have lift {e : ℝ} (positive : 0≤e) (v : TangentSpace IM x) (y : Amb)
      (small : ‖y‖^2≤e^2*g.inner x v v) : ‖y‖≤e*‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg positive (norm_nonneg _))).mp
    rw [mul_pow,←metric_sq v]
    exact small
  have dB (v : TangentSpace IM x) : ‖B v-A v‖≤a*‖v‖ := lift ha v _ (p x v)
  have dC (v : TangentSpace IM x) : ‖C v-A v‖≤b*‖v‖ := lift hb v _ (h x v)
  have lower {e : ℝ} (Z : TangentSpace IM x →L[ℝ] Amb) (small : e≤1/2)
      (hd : ∀ v,‖Z v-A v‖≤e*‖v‖) (v : TangentSpace IM x) : (1/2:ℝ)*‖v‖≤‖Z v‖ := by
    have normed := norm_sub_norm_le (A v) (Z v)
    rw [exactNorm,norm_sub_rev] at normed
    linarith only [normed.trans (hd v), mul_le_mul_of_nonneg_right small (norm_nonneg v)]
  have difference : ‖B-C‖≤a+b := (B-C).opNorm_le_bound (add_nonneg ha hb) (by
    intro v
    change ‖B v-C v‖≤(a+b)*‖v‖
    have t := norm_sub_le_norm_sub_add_norm_sub (B v) (A v) (C v)
    rw [norm_sub_rev (A v) (C v)] at t
    exact t.trans ((add_le_add (dB v) (dC v)).trans_eq (add_mul _ _ _).symm))
  have gap := frame_normal_projection_gap (E := TangentSpace IM x) (F := Amb)
    B C (1/2) (1/2) (by norm_num) (by norm_num)
    (lower B ca dB) (lower C cb dC)
  change ‖(LinearMap.range C.toLinearMap)ᗮ.starProjection-(LinearMap.range B.toLinearMap)ᗮ.starProjection‖≤_
  calc
    _ ≤ ‖B-C‖*(1/(1/2)+1/(1/2)) := gap
    _ = 4*‖B-C‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left difference (by norm_num)

theorem reference_projection_door (g : Draft.Metric n M) (f P u : M → Amb)
    (hf : Draft.c1Realizes g f) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (ca : a≤1/16) (cb : b≤1/16)
    (p : referenceDerivativeBound g f P a) (h : referenceDerivativeBound g f u b) :
    (∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2) ∧ ProjectionDoor (n := n) P u := by
  have all (x : M) : ‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2 := by
    have gap := reference_projection_estimate g f P u hf a b ha hb (by linarith) (by linarith) p h x
    linarith
  exact ⟨all,fun x => (all x).trans_lt (by norm_num)⟩

private theorem divided_amplitude {C : ℝ} (hC : 0<C) {a : ℝ} (ha : a≤1/(16*C)) :
    C*a ≤ 1/16 := by
  have bound := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<16) hC)).mp ha
  nlinarith only [bound]

/-- Choose one smooth material normal for the whole subsequent program.
The reserve-free application uses the input metric itself. -/
theorem smooth_normal_reference (g : Draft.Metric n M) (f : M → Amb) (hf : Draft.c1Realizes g f)
    (contract : Draft.approximationContract g f) :
    ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
      (∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x)) ∧
      (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g f P a := by
  obtain ⟨A₀,C,hA,hC,buy⟩ := contract 0 le_rfl
  let A := min A₀ (1/(16*C))/2
  have small : A<min A₀ (1/(16*C)) := half_lt_self (lt_min hA (by positivity))
  have pos : 0<A := half_pos (lt_min hA (by positivity))
  have bound := divided_amplitude hC (small.le.trans (min_le_right _ _))
  obtain ⟨P,smooth,inj,_,d0,d1⟩ := buy A pos (small.trans_le (min_le_left _ _))
    g (fun _ _ => by simp) 1 zero_lt_one
  refine ⟨P,C*A,mul_pos hC pos,bound,smooth,inj,d0,?_⟩
  intro x v
  have h := d1 x v
  change inner ℝ (mvfderiv IM (P-f) x v) (mvfderiv IM (P-f) x v)≤_ at h
  simpa only [mvfderiv_sub (smooth.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt (by simp)),
    sub_apply,real_inner_self_eq_norm_sq] using h

/-- The coefficient reference remains fixed while the debit, amplitude
and final Gram accuracy vary. The reference and the responding placement
are compared to the same C¹ map. -/
def HandlesHorizontalDebits (g : Draft.Metric n M) (f P : M → Amb) : Prop :=
  ∀ K : ℝ,0≤K → ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
    ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ → K*A^2<1 →
      Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v|≤K*A^2*g.inner x v v) →
      ∀ η : ℝ,0<η → ∃ u : M → Amb,
        ContMDiff IM 𝓘(ℝ,Amb) ∞ u ∧ (∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) ∧
        (∀ x (v : TangentSpace IM x),v≠0 →
          let error := g.inner x v v-H A x v v-inducedMetric (I := IM) u x v v
          0<error ∧ error<η*g.inner x v v) ∧
        (∀ x,‖u x-f x‖≤C*A) ∧ referenceDerivativeBound g f u (C*A) ∧
        (∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2) ∧ ProjectionDoor (n := n) P u

theorem handles_horizontal_debits (g : Draft.Metric n M) (f P : M → Amb) (hf : Draft.c1Realizes g f)
    (contract : Draft.approximationContract g f) (a : ℝ) (ha : 0≤a) (small : a≤1/16)
    (before : referenceDerivativeBound g f P a) : HandlesHorizontalDebits g f P := by
  intro K hK
  obtain ⟨A₀,C,hA,hC,buy⟩ := horizontalWitness_for_debit_family g f hf contract K hK
  refine ⟨min A₀ (1/(16*C)),C,lt_min hA (by positivity),hC,?_⟩
  intro H A pos lA scaled hs hb η positive
  obtain ⟨u,smooth,inj,err,position,first⟩ := buy H A pos (lA.trans_le (min_le_left _ _)) scaled hs hb η positive
  have bound := divided_amplitude hC (lA.le.trans (min_le_right _ _))
  have door := reference_projection_door g f P u hf a (C*A) ha (mul_pos hC pos).le small bound before first
  exact ⟨u,smooth,inj,err,position,first,door⟩

/-- For an actual horizontal C¹ reference and its H2 approximation
contract, elect the normal bundle, pulse fields and rotating four-column
family before requesting a priced smooth debit. -/
theorem four_directions_on_smooth_horizontal_reference (hn : originalFourThreshold≤n)
    (g₀ g : Draft.Metric n M) (f : M → Amb) (hf : Draft.c1Realizes g₀ f)
    (contract : Draft.approximationContract g₀ f) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
      ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
        (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
        FourDirectionPulseData P inj g U Nmin ∧ HandlesHorizontalDebits g₀ f P := by
  obtain ⟨P,a,pos,bound,smooth,inj,d0,d1⟩ := smooth_normal_reference g₀ f hf contract
  exact ⟨P,a,pos,bound,smooth,inj,d0,d1,exists_four_direction_pulse_fiber hn P smooth inj g U hU Nmin,
    handles_horizontal_debits g₀ f P hf contract a pos.le bound d1⟩

#print axioms reference_projection_estimate
#print axioms smooth_normal_reference
#print axioms four_directions_on_smooth_horizontal_reference
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
