import CriticalEmbedding.Coefficients.NativeCriticalGraphColumns
import CriticalEmbedding.Coefficients.NativeReferenceNormalWindow
import CriticalEmbedding.Coefficients.NativeFourDirectionPulsePacket
import CriticalEmbedding.Endpoint.NativePaymentValidity

/-! Transfer the entire elected horizontal normal to the responding H2
placement by the actual polar. The resulting graph stays in the
critical target and realizes the priced error for the original metric
while preserving its separately measured height. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
  CriticalEmbedding.Reference Installation Installation.FiniteInstallationFamily
open scoped ContDiff Topology InnerProductSpace Classical
section OriginalPulsePlacement
open Stress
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

#print axioms four_directions_on_smooth_horizontal_reference
end OriginalPulsePlacement

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {pos : 0<n}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Nrm" F x => normalSpace (I := IM) F x

section Transport
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (P u : M → ReferenceAmbient n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (s : ℝ) (smooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
  (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n := n) P u)
  (h₇ : 7≤n)
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "graph₀" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)

/-- The same-reference polar already present in the installed graph
split has an explicit inverse. Conjugating by it makes the second
summand exactly the polar from the elected reference to the H2 map. -/
private def respondingHorizontalChange (x : M) : Nrm P x ≃ₗᵢ[ℝ] Nrm u x :=
  (actualNormalPolarEquiv (Nrm u x) (Nrm P x) (door x)).trans
    (actualNormalPolarEquiv (Nrm u x) (Nrm u x) (same_horizontal_door u x)).symm

private theorem horizontalChange_read (x : M) (w : Nrm P x) :
    horizontalPolarReader u u (same_horizontal_door u) x (respondingHorizontalChange P u door x w)=
      horizontalPolarReader P u door x w := by
  let J := actualNormalPolarEquiv (Nrm u x) (Nrm u x) (same_horizontal_door u x)
  let B := actualNormalPolarEquiv (Nrm u x) (Nrm P x) (door x)
  change J (J.symm (B w))=B w
  exact J.apply_symm_apply _

def respondingGraphSplit (x : M) : WithLp 2 (Paid × Nrm P x) ≃ₗᵢ[ℝ] Nrm graph₀ x :=
  (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ Paid)
    (respondingHorizontalChange P u door x)).trans
    (criticalNormalSplit «D» u height s smooth hh inj h₇ x)

theorem respondingGraphSplit_read (x : M) (z : Paid) (w : Nrm P x) :
    ((respondingGraphSplit «D» P u height s smooth hh inj door h₇ x (WithLp.toLp 2 (z,w)) : Nrm graph₀ x) :
      CriticalEmbedding.E (criticalDim n)) = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (actualGraphSlope u (inventoryHeight «D» height) s inj x) z +
          graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader P u door x) w) := by
  change ((criticalNormalSplit «D» u height s smooth hh inj h₇ x
    (WithLp.toLp 2 (z,respondingHorizontalChange P u door x w)) : Nrm graph₀ x) : _) = _
  rw [criticalNormalSplit_read]
  change inventoryGraphCoordinates «D» h₇ (_ + Reference.graphLeft (2*n-1) («D».beforePulse+1)
    ((horizontalPolarReader u u (same_horizontal_door u) x (respondingHorizontalChange P u door x w) : _) : Amb)) = _
  rw [horizontalChange_read] <;> rfl
end Transport

section Debit
variable (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (spos : 0<s) (binj : Injective height)
  (exactReserve : ∀ x v w,g₀.inner x v w = g.inner x v w-s^2*inducedMetric (I := IM) height x v w)
  (dist : M → M → ℝ) (cb db : ℝ) (heightFloor : Draft.heightMargins (fun x => s • height x) dist cb db)

include hh exactReserve in
private theorem graph_original_tensor (u : M → Amb) (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u)
    (x : M) (v w : TangentSpace IM x) :
    let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    g.inner x v w-inducedMetric (I := IM) F x v w =
      g₀.inner x v w-inducedMetric (I := IM) u x v w := by
  intro F
  let P := referenceGraph u height s
  have sm := contMDiff_referenceGraph hu hh s
  change g.inner x v w-inducedMetric (I := IM) ((criticalGraphCoordinates n h₇).toLinearIsometry ∘ P) x v w=_
  rw [inducedMetric_linear_isometry (criticalGraphCoordinates n h₇).toLinearIsometry
    (sm.mdifferentiableAt (by simp)) v w]
  change g.inner x v w-inducedMetric (I := IM) (referenceGraph u height s) x v w=_
  rw [inducedMetric_referenceGraph (hu.mdifferentiableAt (by simp))
    (hh.mdifferentiableAt (by simp)) s v w,exactReserve x v w]
  ring

/-- For a responding horizontal map, assemble the actual critical graph
in the same height block for which the reserve was paid. -/
def RespondingGraph (f P : M → Amb) (H : ℝ → Phase1.CovariantTwoTensorField n M) (A η price : ℝ) : Prop :=
  ∃ u : M → Amb, ∃ hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u,
    ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x), ∃ door : ProjectionDoor (n := n) P u,
    let F := criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
    (∀ x,‖u x-f x‖≤price*A) ∧ referenceDerivativeBound g₀ f u (price*A) ∧
    (∀ x,‖(Nrm u x).starProjection-(Nrm P x).starProjection‖≤1/2) ∧
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
    (∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) F x)) ∧
    Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db ∧ Draft.heightMargins F dist cb db ∧
    (∀ x v w,g.inner x v w-inducedMetric (I := IM) F x v w=g₀.inner x v w-inducedMetric (I := IM) u x v w) ∧
    (∀ x (v : TangentSpace IM x),v≠0 →
      let error := g.inner x v v-inducedMetric (I := IM) F x v v-H A x v v
      0<error ∧ error<η*g₀.inner x v v) ∧
    ∀ {pos : 0<n} («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (x : M),
      ∃ e : WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × Nrm P x) ≃ₗᵢ[ℝ] Nrm F x,
      ∀ z w,(e (WithLp.toLp 2 (z,w))).val = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (actualGraphSlope u (inventoryHeight «D» height) s inj x) z +
          graphHorizontalReader («D».beforePulse+1) (horizontalPolarReader P u door x) w)

include hh spos binj exactReserve heightFloor in
theorem responding_graphs_for_debits (f P : M → Amb) (buy : HandlesHorizontalDebits g₀ f P)
    (K : ℝ) (nonneg : 0≤K) :
    ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
      ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ → K*A^2<1 →
        Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v|≤K*A^2*g₀.inner x v v) →
        ∀ η : ℝ,0<η → RespondingGraph g₀ g h₇ height s dist cb db f P H A η C := by
  obtain ⟨A₀,C,pos,cpos,respond⟩ := buy K nonneg
  refine ⟨A₀,C,pos,cpos,?_⟩
  intro H A hA lA scaled smoothH priceH η hη
  obtain ⟨u,hu,inj,err,hpos,first,pgap,door⟩ := respond H A hA lA scaled smoothH priceH η hη
  let G := referenceGraph u height s
  let J := criticalGraphCoordinates n h₇
  let F := J ∘ G
  have smoothG := contMDiff_referenceGraph hu hh s
  have closedG := isClosedEmbedding_referenceGraph hu hh binj spos.ne'
  have smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F :=
    J.toContinuousLinearEquiv.contDiff.contMDiff.comp smoothG
  have margin : Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) dist cb db := by
    simpa only [comp_def,F,J,G,criticalHeightReadout_graph] using heightFloor
  have tensor := graph_original_tensor g₀ g h₇ height s hh exactReserve u hu
  refine ⟨u,hu,inj,door,hpos,first,pgap,smooth,smooth.continuous.isClosedEmbedding
    (J.injective.comp closedG.injective),?_,margin,heightMargins_of_linear_projection
    (criticalHeightReadout n h₇) (criticalHeightReadout_norm_le n h₇) margin,tensor,?_,?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry J.toLinearIsometry (smoothG.mdifferentiableAt (by simp))
      (injective_mfderiv_referenceGraph (hu.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp)) (inj x) s)
  · intro x v hv
    dsimp only
    rw [tensor x v v]
    have bounds := err x v hv
    dsimp only at bounds ⊢
    constructor <;> linarith only [bounds.1,bounds.2]
  · intro _ «D» x
    exact ⟨respondingGraphSplit «D» P u height s hu hh inj door h₇ x,
      respondingGraphSplit_read «D» P u height s hu hh inj door h₇ x⟩

end Debit


/-- A price measured in the original metric can be used directly. The
absolute amplitude threshold absorbs both the conversion to the
reserved metric and the strict positivity required in H2. -/
def OriginalMetricGraphResponse (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
    (height : M → CriticalEmbedding.E Q) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ) (f P : M → Amb) : Prop :=
  ∀ K : ℝ,0≤K → ∃ A₀ C : ℝ,0<A₀ ∧ 0<C ∧
    ∀ H : ℝ → Phase1.CovariantTwoTensorField n M,∀ A : ℝ,0<A → A<A₀ →
      Phase1.IsSmoothSymmetricTensor (H A) → (∀ x v,|H A x v v|≤K*A^2*g.inner x v v) →
      ∀ η : ℝ,0<η → RespondingGraph g₀ g h₇ height s dist cb db f P H A η C

theorem original_metric_graph_response (g₀ g : Draft.Metric n M) (h₇ : 7≤n)
    (height : M → CriticalEmbedding.E Q) (s : ℝ)
    (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) (spos : 0<s) (binj : Injective height)
    (reserve : ∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w)
    (half : ∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v)
    (dist : M → M → ℝ) (cb db : ℝ) (margin : Draft.heightMargins (fun x => s • height x) dist cb db)
    (f P : M → Amb) (buy : HandlesHorizontalDebits g₀ f P) : OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  intro K hK
  have hK₂ : 0≤2*K := by positivity
  obtain ⟨a,C,ha,hC,resp⟩ := responding_graphs_for_debits g₀ g h₇ height s hh spos binj reserve
    dist cb db margin f P buy (2*K) hK₂
  let cap := 1/(2*K+1)
  have denom : 0<2*K+1 := by linarith
  have hc : 0<cap := one_div_pos.mpr denom
  refine ⟨min a (min 1 cap),C,lt_min ha (lt_min zero_lt_one hc),hC,?_⟩
  intro H A hA upper smooth price η hη
  have both := upper.trans_le (min_le_right a (min 1 cap))
  have one : A<1 := both.trans_le (min_le_left _ _)
  have small : A<1/(2*K+1) := both.trans_le (min_le_right _ _)
  have sq : A^2≤A := by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left one.le hA.le
  have scaled : (2*K)*A^2<1 := by
    have atOne := (lt_div_iff₀ denom).mp small
    have mulBound := mul_le_mul_of_nonneg_left sq hK₂
    nlinarith only [mulBound,atOne,hA]
  apply resp H A hA (upper.trans_le (min_le_left _ _)) scaled smooth _ η hη
  intro x v
  have lower := half x v
  calc
    _ ≤ K*A^2*g.inner x v v := price x v
    _ ≤ K*A^2*(2*g₀.inner x v v) :=
      mul_le_mul_of_nonneg_left (by linarith only [lower]) (mul_nonneg hK (sq_nonneg A))
    _ = _ := by ring

/-- The separating height is chosen once. After the R03 horizontal
limit and its approximation estimates have been constructed for the
resulting reserved metric, a single smooth normal bundle supports the
elected coefficients and every subsequent debited critical graph. -/
theorem height_and_responding_four_directions (hn : originalFourThreshold≤n) (g : Draft.Metric n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let dist := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ b₀ : M → CriticalEmbedding.E (2*n+1),
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let height := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      ∃ s : ℝ,0<s ∧ ∃ g₀ : Draft.Metric n M,∃ cb db : ℝ,
        (∀ x v w,g₀.inner x v w=g.inner x v w-s^2*inducedMetric (I := IM) height x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤g₀.inner x v v) ∧
        Draft.heightMargins (fun x => s • height x) dist cb db ∧
        ∀ f : M → Amb,Draft.c1Realizes g₀ f → Draft.approximationContract g₀ f →
          ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
          ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
            (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
            FourDirectionPulseData P inj g U Nmin ∧ OriginalMetricGraphResponse g₀ g h₇ height s dist cb db f P := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let dist := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨b₀,smooth,embed,injd⟩ := heightExists_of_compact (n := n) (M := M)
  let J := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1
  let height := J ∘ b₀
  have sm : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height := J.toContinuousLinearMap.contMDiff.comp smooth
  have hinj : Injective height := J.injective.comp embed.injective
  have dheight (x : M) : Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E Q) height x) :=
    injective_mfderiv_linear_isometry J (smooth.mdifferentiableAt (by simp)) (injd x)
  obtain ⟨s,hs,g₀,reserve,half⟩ := exists_reserved_height_metric g height sm
  obtain ⟨cb,db,margins⟩ := exists_heightMargins_of_injective_immersion g height (sm.of_le (by simp)) hinj dheight
  have margin : Draft.heightMargins (fun x => s • height x) dist (s*cb) (s*db) := by
    simpa only [LinearIsometry.id_apply] using
      heightMargins_scaled_isometry margins hs (LinearIsometry.id : CriticalEmbedding.E Q →ₗᵢ[ℝ] CriticalEmbedding.E Q)
  refine ⟨b₀,smooth,embed,s,hs,g₀,s*cb,s*db,reserve,half,margin,?_⟩
  intro f hf contract
  obtain ⟨P,a,pa,upper,sP,inj,pos,der,fields,respond⟩ :=
    four_directions_on_smooth_horizontal_reference hn g₀ g f hf contract U hU Nmin
  exact ⟨P,a,pa,upper,sP,inj,pos,der,fields,original_metric_graph_response g₀ g h₇ height s sm hs hinj
    reserve half dist (s*cb) (s*db) margin f P respond⟩

#print axioms height_and_responding_four_directions
#print axioms respondingGraphSplit_read
#print axioms responding_graphs_for_debits
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
