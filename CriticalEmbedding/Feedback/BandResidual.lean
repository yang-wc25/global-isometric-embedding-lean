import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Feedback.BandMean

/-! Normalize the new physical residual after each positive correction.
All residuals are global symmetric tensors, read in the original charts.
There is no extension of unrelated coordinate functions. -/

noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096

def normal (P : PhysicalBand n M) : QuarticMeanField n M :=
  finiteNormalMean Finset.univ P.field

def gramSection (P : PhysicalBand n M) : Tensor := by
  let A := fun j => physicalHermitianMeanTensor (P.primary.realPosition j) (P.primary.imagPosition j)
  refine ⟨fun x => ∑ j, (A j).val x,?_⟩
  intro x
  constructor
  intro u w
  simp only [LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => ((A j).property x).eq u w)

def normalSection (P : PhysicalBand n M) (site : Site) : Tensor := by
  refine ⟨linearStrain (I:=IM) site.slope site.G P.normal.field,?_⟩
  intro x
  constructor
  intro u w
  let d := actualVelocity (I:=IM) site.G x
  let p := actualVelocity (I:=IM) P.normal.field x
  change site.slope⁻¹ * (inner ℝ (d u) (p w) + inner ℝ (p u) (d w)) =
    site.slope⁻¹ * (inner ℝ (d w) (p u) + inner ℝ (p w) (d u))
  rw [real_inner_comm (d u),real_inner_comm (p u),add_comm]

def defect (P : PhysicalBand n M) (site : Site) (T : Tensor) : Tensor := by
  refine ⟨T.val - P.gramSection.val - (P.normalSection site).val,?_⟩
  intro x
  constructor
  intro a b
  change T.val x a b - P.gramSection.val x a b - (P.normalSection site).val x a b =
    T.val x b a - P.gramSection.val x b a - (P.normalSection site).val x b a
  rw [(T.property x).eq a b,(P.gramSection.property x).eq a b,
    ((P.normalSection site).property x).eq a b]

def renormalize (T : Tensor) (r : ℝ) : Tensor := by
  refine ⟨r⁻¹ • T.val,?_⟩
  intro x
  constructor
  intro a b
  change r⁻¹ * T.val x a b = r⁻¹ * T.val x b a
  rw [(T.property x).eq a b]

theorem read_gram (P : PhysicalBand n M) (e : OpenPartialHomeomorph M X) (z u w : X) :
    quarticPacketComponent e u w P.gramSection.val z = P.energy e z u w := by
  let p := e.symm z
  let J := inverseChartTangent e z
  change (∑ j, (physicalHermitianMeanTensor
    (P.primary.realPosition j) (P.primary.imagPosition j)).val p) (J u) (J w) = _
  simp only [LinearMap.sum_apply]
  rfl

theorem update (P : PhysicalBand n M) (site : Site) (T : Tensor)
    (r : ℝ) (pos : 0 < r) (a : idx) (z u w : X) :
    let eval := fun A : Tensor => quarticPacketComponent (site.chart a) u w A.val z
    eval T = P.energy (site.chart a) z u w + P.strain site.G site.slope (site.chart a) z u w +
      r*eval (renormalize (P.defect site T) r) := by
  intro eval
  have eq : eval (renormalize (P.defect site T) r) = r⁻¹ * (eval T - eval P.gramSection -
      P.strain site.G site.slope (site.chart a) z u w) := rfl
  have read : eval P.gramSection = P.energy (site.chart a) z u w := read_gram ..
  rw [eq,read,mul_inv_cancel_left₀ pos.ne']
  ring

#print axioms read_gram
#print axioms update

def Priced (site : Site) (T : Tensor) (N : ℕ) (d : Pos) (fee : ℝ) : Prop :=
  ∀ a, ForcingJet N d (site.chart a).target (site.obs a)
    (chartTensorField (site.chart a) T.val) fee

theorem reduce_price (site : Site) (T : Tensor) (N : ℕ) (d : Pos) (r : ℝ) (pos : 0 < r)
    (price : Priced site T N d r) : Priced site (renormalize T r) N d 1 := by
  intro a
  have subset : site.obs a ⊆ (site.chart a).target :=
    fun _ hx => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hx
  have scaled := ForcingJet.scale (site.chart a).open_target subset r⁻¹ (price a)
  rw [abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne'] at scaled
  change ForcingJet N d _ _ (chartTensorField (site.chart a) (r⁻¹ • T.val)) 1
  rwa [chartTensorField_smul]

theorem final_price (site : Site) (T : Tensor) (N : ℕ) (d : Pos)
    (paid : Priced site T N d 1) (a : idx) (z : X) (hz : z ∈ site.obs a)
    (k : ℕ) (hk : k ≤ N) (u w : X) :
    let R := quarticPacketComponent (site.chart a) u w T.val
    ContDiffWithinAt ℝ k R (site.chart a).target z ∧
      (d:ℝ)^k * ‖iteratedFDeriv ℝ k R z‖ ≤ ‖u‖*‖w‖ := by
  intro R
  have subset : site.obs a ⊆ (site.chart a).target :=
    fun _ hx => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hx
  have pair := ForcingJet.bilinear_component (site.chart a).open_target subset (paid a) u w
  rw [one_mul] at pair
  exact ⟨(pair.smooth z (subset hz)).of_le (by simp),pair.budget.2.2 k hk z hz⟩

#print axioms reduce_price
#print axioms final_price

/-- Local prices are for an arbitrary normalized *global* tensor at
the preceding width. The same physical band has to pass the remaining
tests and produce the next tensor. -/
/-- The actual first step is at the prescribed demand. Later steps run
on the normalized defect of the already chosen predecessor. -/
theorem realize_bands_from_origin {depth : ℕ} (positive : 0 < depth) (site : Site)
    (r : ℝ) (pos : 0 < r) (C : ℝ)
    (order : Fin (depth+1) → ℕ) (width : Fin (depth+1) → Pos)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop)
    (initial : Priced site site.demand (order 0) (width 0) C)
    (step : ∀ i : Fin depth, ∀ T : Tensor,
      (i.val=0 → T=site.demand) →
      Priced site T (order i.castSucc) (width i.castSucc) (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Priced site (P.defect site T) (order i.succ) (width i.succ) r) :
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
    T 0 = site.demand ∧
    (∀ i, Priced site (T i) (order i) (width i) (if i.val = 0 then C else 1)) ∧
    (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
    (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
    Priced site (T (Fin.last depth)) (order (Fin.last depth)) (width (Fin.last depth)) 1 := by
  let State := fun i : Fin (depth+1) =>
    {T : Tensor // (i.val=0 → T=site.demand) ∧
      Priced site T (order i) (width i) (if i.val = 0 then C else 1)}
  have run (i : Fin depth) (state : State i.castSucc) :=
    step i state.val state.property.1 state.property.2
  choose band charge using run
  let next := fun (i : Fin depth) (state : State i.castSucc) =>
    (⟨renormalize ((band i state).defect site state.val) r,by
      refine ⟨fun bad ↦ (Nat.succ_ne_zero i.val bad).elim,?_⟩
      simp only [Fin.val_succ,Nat.succ_ne_zero,if_false]
      exact reduce_price _ _ _ _ _ pos (charge i state).2⟩ : State i.succ)
  let seq := Fin.induction (motive:=State) ⟨site.demand,fun _↦rfl,by simpa using initial⟩ next
  let T := fun i => (seq i).val
  let family := fun i : Fin depth => band i (seq i.castSucc)
  refine ⟨T,family,rfl,(fun i => (seq i).property.2),fun i => (charge i (seq i.castSucc)).1,?_,?_⟩
  · intro i
    change (seq i.succ).val = (next i (seq i.castSucc)).val
    simp only [seq,Fin.induction_succ]
  · simpa only [Fin.val_last,positive.ne',if_false] using (seq (Fin.last depth)).property.2

#print axioms realize_bands_from_origin

theorem realize_bands {depth : ℕ} (positive : 0 < depth) (site : Site)
    (r : ℝ) (pos : 0 < r) (C : ℝ)
    (order : Fin (depth+1) → ℕ) (width : Fin (depth+1) → Pos)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop)
    (initial : Priced site site.demand (order 0) (width 0) C)
    (step : ∀ i : Fin depth, ∀ T : Tensor,
      Priced site T (order i.castSucc) (width i.castSucc) (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Priced site (P.defect site T) (order i.succ) (width i.succ) r) :
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
    T 0 = site.demand ∧
    (∀ i, Priced site (T i) (order i) (width i) (if i.val = 0 then C else 1)) ∧
    (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
    (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
    Priced site (T (Fin.last depth)) (order (Fin.last depth)) (width (Fin.last depth)) 1 :=
  realize_bands_from_origin positive site r pos C order width keep initial
    (fun i T _ paid↦step i T paid)

#print axioms realize_bands

end PhysicalBand
end CriticalEmbedding.Feedback
