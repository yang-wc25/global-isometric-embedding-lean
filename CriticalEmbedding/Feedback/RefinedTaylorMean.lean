import CriticalEmbedding.Feedback.LongTaylorMean
import CriticalEmbedding.Feedback.BandAssembly

/-!
# A retained final price and an occupied normal layer

Refine with the original prices and record the defect estimates already
present at each step. This recovers the final tensor estimate on the same
family that supplies the material mean. A long direction is visible in the
discounted last tensor or on an actual negative normal slot of a layer.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n m : ℕ} {idx M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {x : ℝ // 0 < x}
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Weight" => MixedPhysicalWeight Key n M

private theorem last_is_successor {k : ℕ} (pos : 0 < k) :
    ∃ j : Fin k, j.succ = Fin.last k := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ k => exact ⟨Fin.last k,rfl⟩

private theorem negative_geometric_layer {depth : ℕ} {r L : ℝ}
    (pos : 0 ≤ r) (small : r ≤ 1/2) (live : 0 < L) (f : Fin depth → ℝ)
    (negative : ∑ j : Fin depth, r^j.val * f j < -(L/2)) :
    ∃ j : Fin depth, f j < -(L/4) := by
  by_contra none
  have sum : ∑ j : Fin depth, -(r^j.val * f j) ≤
      ∑ j : Fin depth, |r^j.val| * (L/2/2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have quiet : -(L/4) ≤ f j := le_of_not_gt (fun low ↦ none ⟨j,low⟩)
    have weight := pow_nonneg pos j.val
    rw [abs_of_nonneg weight,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [quiet]) weight
  rw [Finset.sum_neg_distrib] at sum
  have bound := sum.trans (geometric_charge depth pos small (half_pos live).le)
  linarith only [bound,negative]

/-- A negative layer has a negative summand supported at the observation.
No cardinality of the normal list occurs in the bound for the layer. -/
theorem occupied_negative_slot (site : Site) (P : PhysicalBand n M)
    (i : idx) (z v : X) (negative : P.strain site.G site.slope (site.chart i) z v v < 0) :
    let e := site.chart i
    ∃ l : Fin P.normals, e.symm z ∈ tsupport (P.field l).field ∧
      quarticPacketComponent e v v
        (linearStrain (I:=IM) site.slope site.G (P.field l).field) z < 0 := by
  intro e
  let x := e.symm z
  let u := inverseChartTangent e z v
  let read := fun l : Fin P.normals ↦ quarticPacketComponent e v v
    (linearStrain (I:=IM) site.slope site.G (P.field l).field) z
  have total : P.strain site.G site.slope e z v v = ∑ l, read l :=
    (finite_normal_mean_strain Finset.univ P.field site.G site.slope).2 x u u
  have found : ∃ l, read l < 0 := by
    by_contra none
    have quiet : 0 ≤ ∑ l, read l := Finset.sum_nonneg fun l _ ↦
      le_of_not_gt (fun neg ↦ none ⟨l,neg⟩)
    exact (not_lt_of_ge quiet) (total.symm.trans_lt negative)
  obtain ⟨l,low⟩ := found
  refine ⟨l,?_,low⟩
  by_contra absent
  have smooth : ContMDiff IM IY ∞ site.G :=
    contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹
  have gone := quarticMetricPath_off_support site.G (P.field l).field x absent u u
  rw [deriv_actual_metric_path site.G (P.field l).field smooth (P.field l).smooth] at gone
  have zero : read l = 0 := by
    change site.slope⁻¹ * metricCrossTerm (I:=IM) site.G (P.field l).field x u u = 0
    rw [gone,mul_zero]
  exact (not_lt_of_ge zero.ge) low

/-- The two divisions by two come from the last-row alternative and
the actual geometric sum of the elected weights. -/
theorem occupied_layer_of_negative_mean {depth : ℕ} (site : Site)
    (family : Fin depth → PhysicalBand n M) {r L : ℝ} (pos : 0 ≤ r)
    (small : r ≤ 1/2) (live : 0 < L) (i : idx) (z v : X)
    (negative : let mean := finiteNormalMean Finset.univ (means family (fun j ↦ r^j.val))
      quarticPacketComponent (site.chart i) v v
        (linearStrain (I:=IM) site.slope site.G mean.field) z < -(L/2)) :
    let e := site.chart i
    ∃ j, (family j).strain site.G site.slope e z v v < -(L/4) ∧
      ∃ l : Fin (family j).normals, e.symm z ∈ tsupport ((family j).field l).field ∧
        quarticPacketComponent e v v
          (linearStrain (I:=IM) site.slope site.G ((family j).field l).field) z < 0 := by
  intro e
  let f := fun j ↦ (family j).strain site.G site.slope e z v v
  have sum : ∑ j : Fin depth, r^j.val * f j < -(L/2) :=
    (normal_sum family (fun j ↦ r^j.val) site.G site.slope e z v v).symm.trans_lt negative
  obtain ⟨j,low⟩ := negative_geometric_layer pos small live f sum
  have neg : (family j).strain site.G site.slope e z v v < 0 :=
    low.trans (neg_lt_zero.mpr (div_pos live (by norm_num)))
  exact ⟨j,low,occupied_negative_slot site (family j) i z v neg⟩

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The inputs are those of the adaptive first mean. The extra conclusions
come from retaining each paid estimate at its original index. Every
observer uses this same family and the same material grid data. -/
theorem first_mean_by_refinement_with_terminal
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (positive : 0 < depth) (enough : (9/8:ℝ) ≤ (blockExponent stage/4096)*depth)
    (order : Fin (depth+1) → ℕ) (C : ℝ)
    (keep : Fin depth → Tensor → PhysicalBand n M → Prop) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let h := site.amplitude
    let r := h^(blockExponent stage/4096)
    let s := fun i : Fin depth => r^i.val
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := fun i : Fin (depth+1) => (⟨bandWidth par depth h i.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    1 ≤ (cost.meanError 0:ℝ) → r ≤ 1/2 → N ≤ order (Fin.last depth) →
    Priced site site.demand (order 0) v C →
    (∀ i : Fin depth, ∀ T : Tensor, Priced site T (order i.castSucc) (d i.castSucc)
        (if i.val = 0 then C else 1) →
      ∃ P : PhysicalBand n M, keep i T P ∧
        Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
        Priced site (P.defect site T) (order i.succ) (d i.succ) r) →
    ∃ T : Fin (depth+1) → Tensor, ∃ family : Fin depth → PhysicalBand n M,
      T 0 = site.demand ∧
      (∀ i : Fin depth, keep i (T i.castSucc) (family i)) ∧
      (∀ i : Fin depth, T i.succ = renormalize ((family i).defect site (T i.castSucc)) r) ∧
      (∀ j : Fin depth, Nonempty (LocalNormals S site (family j) (N+2) v
        (((cost.mean 0).coefficient:ℝ)/2))) ∧
      Priced site (T (Fin.last depth)) (order (Fin.last depth)) (d (Fin.last depth)) 1 ∧
      (∀ (i : idx) (z u : X), z ∈ site.obs i → ∀ L : ℝ, 0 < L →
        let e := site.chart i
        quarticPacketComponent e u u site.demand.val z < -L →
        let mean := finiteNormalMean Finset.univ (means family s)
        let normalRead := quarticPacketComponent e u u
          (linearStrain (I:=IM) site.slope site.G mean.field) z
        let lastRead := r^depth * quarticPacketComponent e u u (T (Fin.last depth)).val z
        |lastRead| ≤ r^depth * ‖u‖^2 ∧ normalRead+lastRead < -L ∧
        (lastRead < -(L/2) ∨ (normalRead < -(L/2) ∧
          ∃ j, (family j).strain site.G site.slope e z u u < -(L/4) ∧
            ∃ l : Fin (family j).normals, e.symm z ∈ tsupport ((family j).field l).field ∧
              quarticPacketComponent e u u
                (linearStrain (I:=IM) site.slope site.G ((family j).field l).field) z < 0 ∧
              ∃ book : LocalNormals S site (family j) (N+2) v (((cost.mean 0).coefficient:ℝ)/2),
                e.symm z ∈ (site.chart (book.owner l)).symm '' (book.chart l).support ∧
                e.symm z ∈ site.window (book.owner l)))) ∧
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro win par N h r s v d width loss reserve margin small last initial step
  let record := fun (j : Fin depth) (Q : Tensor) (P : PhysicalBand n M) ↦
    keep j Q P ∧ Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2)) ∧
      Priced site (P.defect site Q) (order j.succ) (d j.succ) r
  obtain ⟨T,family,first,records,advance,data⟩ :=
    first_mean_by_refinement (q:=q) (m:=m) (stage:=stage) stress dual basis site rates cost
      positive enough order C record width loss reserve margin small last initial (by
        intro j Q price
        obtain ⟨P,keepP,normal,amount⟩ := step j Q price
        exact ⟨P,⟨keepP,normal,amount⟩,normal,amount⟩)
  have rp : 0 < r := Real.rpow_pos_of_pos site.positive _
  have endPrice : Priced site (T (Fin.last depth)) (order (Fin.last depth))
      (d (Fin.last depth)) 1 := by
    obtain ⟨j,eq⟩ := last_is_successor positive
    rw [← eq,advance j]
    exact reduce_price site _ _ _ r rp (records j).2.2
  refine ⟨T,family,first,(fun j ↦ (records j).1),advance,(fun j ↦ (records j).2.1),
    endPrice,?_,data⟩
  intro i z u seen L live e negative mean normalRead lastRead
  obtain ⟨bound,combined,choice⟩ :=
    long_mean_alternative site r rp i z u seen negative T family first advance
      (order (Fin.last depth)) (d (Fin.last depth)) endPrice
  refine ⟨bound,combined,?_⟩
  rcases choice with low | tail
  · obtain ⟨j,layer,l,hit,slot⟩ :=
      occupied_layer_of_negative_mean site family rp.le small live i z u low
    obtain ⟨book⟩ := (records j).2.1
    have owner := book.support l hit
    exact Or.inr ⟨low,j,layer,l,hit,slot,book,owner,book.body l owner⟩
  exact Or.inl tail

#print axioms occupied_negative_slot
#print axioms occupied_layer_of_negative_mean
#print axioms first_mean_by_refinement_with_terminal

end CriticalEmbedding.Feedback.PhysicalBand
end
