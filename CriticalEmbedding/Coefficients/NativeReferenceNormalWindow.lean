import CriticalEmbedding.Coefficients.NativeCriticalGraphColumns
import CriticalEmbedding.Endpoint.NativePaymentValidity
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
section PurchasedInventory
open NativeStress Endpoint DenseFundedCharacters DenseRewrittenFunding Incidence.FundedGraph
open scoped BigOperators
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {pos : 0<n}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "Graph" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (f : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
local notation "height₀" => inventoryHeight «D» height
local notation "P₀" => referenceGraph f height₀ s
local notation "sourceNormal" x => normalSpace (I := IM) f x
local notation "targetNormal" x => normalSpace (I := IM) P₀ x
local notation "slope" x => actualGraphSlope f height₀ s inj x
local notation "polar" x => horizontalPolarReader f f (same_horizontal_door f) x

/-- The original pulse recipe uses the same elected raw, integer, two
banks and selector. Every measured axis and the spare are the vertical
part of the full normal equivalence, and its four weak inputs are the
horizontal part on their exact supports. -/
theorem inventory_pulse_columns {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : DenseRewrittenFunding.MasterChoices n)
    (ρ : Incidence.FundedGraph.OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (ds σ : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε strength : ℝ)
    (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb) (fields : ReferencePulseFields (f := f) weight weak) :
    let data := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
    let member : ∀ i x,data.weight i x≠0 → weak i x∈sourceNormal x := fun i x _ => fields.2.2.2.1 i x
    let cols := actualGraphColumns data f f height₀ s inj (same_horizontal_door f) weak member
    cols.Valid (n := n) data P₀ ∧
      (∀ i x, Fin.lastCases cols.spare cols.measured i x =
        ((inventoryNormalSplit «D» f height s hf hh inj x
          (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i,0)) : targetNormal x) : Graph)) ∧
      ∀ j x,cols.weak j x=((inventoryNormalSplit «D» f height s hf hh inj x
        (WithLp.toLp 2 (0,activeWeak data f weak member j x)) : targetNormal x) : Graph) := by
  intro data member cols
  refine ⟨actualGraphColumns_valid data f f height₀ s hf (inventoryHeight_smooth «D» hh) inj
    (same_horizontal_door f) weak member (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1,?_,?_⟩
  · intro i x
    rw [inventoryNormalSplit_read,map_zero,add_zero,graphVerticalReader_basis]
    induction i using Fin.lastCases <;> simp [cols, actualGraphColumns]
  · intro j x
    rw [inventoryNormalSplit_read,map_zero,zero_add]
    rfl

/-- Buying the donor selector in the interior of the original sites
keeps its finite incidence pattern when it supplies the strength of the
ordinary rows. The pulse and vertical coordinates remain in the full
normal equivalence of the given graph. -/
theorem exists_inventory_inner_program (raw : «D».Inputs → M → ℝ)
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (η : ℝ) (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb) (fields : ReferencePulseFields (f := f) weight weak) :
    ∃ σ : RetainedSite n («D».beforePulse+1) → M → ℝ,
      (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ j) ∧ range (σ j)⊆Icc 0 1) ∧
      (∀ j,tsupport (d j)⊆interior {x | σ j x=1} ∧ tsupport (σ j)⊆interior {x | ds j x=1}) ∧
      (∀ J : Finset (RetainedSite n («D».beforePulse+1)),
        (⋂ j∈J,tsupport (σ j))=∅ ↔ (⋂ j∈J,tsupport (d j))=∅) ∧
      ∀ (Nmin : Fin 2 → ℕ) (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ε strength : ℝ),
        let data := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
        let member : ∀ i x,data.weight i x≠0 → weak i x∈sourceNormal x := fun i x _ => fields.2.2.2.1 i x
        let cols := actualGraphColumns data f f height₀ s inj (same_horizontal_door f) weak member
        cols.Valid (n := n) data P₀ ∧
        (∀ i x,Fin.lastCases cols.spare cols.measured i x=
          ((inventoryNormalSplit «D» f height s hf hh inj x
            (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i,0)) : targetNormal x) : Graph)) ∧
        ∀ j x,cols.weak j x=((inventoryNormalSplit «D» f height s hf hh inj x
          (WithLp.toLp 2 (0,activeWeak data f weak member j x)) : targetNormal x) : Graph) := by
  obtain ⟨σ,smooth,inside,inc⟩ := exists_inner_strength_selectors «D» raw base ρ sf θ sw K O d ds η sites
  exact ⟨σ,smooth,inside,inc,fun _ z m ε strength =>
    inventory_pulse_columns «D» f height s hf hh inj raw z m ρ θ ds σ ε strength weight weak fields⟩

#print axioms exists_inventory_inner_program
#print axioms inventory_pulse_columns
end PurchasedInventory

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
  let A := mvfderiv IM f x
  let B := mvfderiv IM P x
  let C := mvfderiv IM u x
  have exactNorm (v : TangentSpace IM x) : ‖A v‖=‖v‖ := by
    have e := congrArg (fun q : Draft.Form n M => q x v v) hf.2.2
    change inner ℝ (A v) (A v)=inner ℝ v v at e
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  have lift {e : ℝ} (positive : 0≤e) (v : TangentSpace IM x) (y : Amb)
      (small : ‖y‖^2≤e^2*g.inner x v v) : ‖y‖≤e*‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg positive (norm_nonneg _))).mp
    rw [mul_pow,←real_inner_self_eq_norm_sq v]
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
  have gap := frame_normal_projection_gap B C (1/2) (1/2) (by norm_num) (by norm_num)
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
