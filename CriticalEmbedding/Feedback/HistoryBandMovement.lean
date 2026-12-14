import CriticalEmbedding.Feedback.BandAssembly
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder

/-! # First-band movement at the fixed split budget

The large first source coefficient remains available in the normal
construction. For its actual field the factor h^(1/40) pays the movement
cost before the data pass to the three-stage split. The same sections,
residual, observation jets and unrestricted later weights are retained.
-/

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

variable [T2Space M] [CompactSpace M]
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

theorem history_fixed_movement {h δ C : ℝ} (hp : 0 < h) (dp : 0 < δ)
    (gate : C*h^(1/40:ℝ) ≤ 3) :
    (Real.sqrt h)^2 * (C*δ^(-3/2:ℝ)) ≤ 3*(h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by
  rw [Real.sq_sqrt hp.le]
  calc
    _ = C * (h^(1/40:ℝ)*h^(1-1/40:ℝ)) * δ^(-3/2:ℝ) := by
      rw [←Real.rpow_add hp,show (1:ℝ)/40+(1-1/40)=1 by norm_num,Real.rpow_one]
      ring
    _ = C*h^(1/40:ℝ) * (h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right gate
      (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg dp.le _))

#print axioms history_fixed_movement

/-- The movement bound uses the explicit value of this particular first
mean. A bound on an arbitrary first mean would not suffice. -/
theorem history_reprice_first_mean
    {q : ℕ} {Idx F : Type*} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
    (site : MixedPhysicalSite (ℕ⊕ℕ) idx n M) (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (stage m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (old : MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates raw
      U V Z (0:Fin 2).castSucc)
    (C : ℝ) (price : ∀ a z, old.value a z = C * site.δ^(-3/2:ℝ))
    (gate : C*site.amplitude^(1/40:ℝ) ≤ 3) :
    Nonempty (MaterialGridMeanData (q:=q) tensor dual basis site phase wave stage m rates
      ({raw with meanMovement := fun i => if i = 0 then ⟨3,by norm_num⟩ else raw.meanMovement i} : NativeGridSeedCosts)
      U V Z (0:Fin 2).castSucc) := by
  let compact := ({raw with meanMovement := fun i => if i = 0 then ⟨3,by norm_num⟩ else raw.meanMovement i} : NativeGridSeedCosts)
  let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
  let P := fun cost => pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis
    site.atlas win stage m rates cost
  have fixed : P compact = P raw := by
    dsimp only [P,pricedGridParameters]
    apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=idx) (codim₁:=q) (Manifold₁:=M) tensor dual basis stage m
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      rfl
  refine ⟨⟨old.count,old.summands,old.value,old.error,old.movement,old.remaining,?_,old.paidError,?_⟩⟩
  · intro a z hz
    rw [price a z]
    change (Real.sqrt site.amplitude)^2 * (C*site.δ^(-3/2:ℝ)) ≤
      3 * (site.amplitude^((((1:ℕ):ℝ)+1)/2-1/40) * site.δ^(-3*((1:ℕ):ℝ)/2:ℝ))
    rw [Nat.cast_one,show ((1:ℝ)+1)/2 = 1 by norm_num,mul_one]
    exact history_fixed_movement site.positive (Real.rpow_pos_of_pos site.positive _) gate
  · intro l hl a z hz
    obtain ⟨fee,bought,regular⟩ := old.jets l hl a z hz
    refine ⟨fee,?_,regular⟩
    change (raw.mean l).Pays site.amplitude site.δ
      ((P compact).β+(P compact).η) (l.val+1) (∑ i,fee i)
    rw [fixed]
    exact bought

#print axioms history_reprice_first_mean

/-- The residual telescope supplies the measured error at the original
normal tariff. Its explicit first value pays the smaller movement entry. -/
theorem history_first_mean_of_bands
    {q stage depth : ℕ} {J F : Type*} {S : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (phase : Key → M → ℝ) (tune : Key → ℝ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (family : Fin depth → PhysicalBand n M)
    (r v : ℝ) (pos : 0 ≤ r) (fine : site.δ ≤ v)
    (small : r^depth ≤ site.amplitude^(9/8:ℝ)) (margin : 1 ≤ (cost.meanError 0:ℝ))
    (entry : Fin (depth+1) → idx → X → X → X → ℝ) :
    let L := site.withMaterialPhases phase tune
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Key) (q:=q) stress dual basis site.atlas win stage m rates cost
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let s := fun i : Fin depth => r^i.val
    let U := total family s
    let sections := means family s
    site.exponent = blockExponent stage + 2*par.β →
    (cost.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0 →
    (cost.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    SpatialNormalMeanSources (q:=q) stress dual basis site phase tune stage m rates cost
      (0:Fin 2).castSucc (Fintype.card (NormalIndex family)) sections 0 →
    (∀ a z, z ∈ (site.chart a).target → ∀ u v, entry 0 a u v z =
      quarticPacketComponent (site.chart a) u v site.demand.val z) →
    (∀ i : Fin depth, ∀ a z, z ∈ (site.chart a).target → ∀ u v,
      entry i.castSucc a u v z = (family i).energy (site.chart a) z u v +
        (family i).strain L.G L.slope (site.chart a) z u v + r*entry i.succ a u v z) →
    (∀ a z, z ∈ site.obs a → ∀ k ≤ N, ∀ u w : X,
      let R := entry (Fin.last depth) a u w
      ContDiffWithinAt ℝ k R (site.chart a).target z ∧
      v^k * ‖iteratedFDeriv ℝ k R z‖ ≤ ‖u‖*‖w‖) →
    ∀ V Z : Weight, Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase tune
      stage m rates
      ({cost with meanMovement := fun i => if i = 0 then ⟨3,by norm_num⟩ else cost.meanMovement i} : NativeGridSeedCosts)
      U V Z (0:Fin 2).castSucc) := by
  intro L win par N s U sections width loss reserve gate source initial step final V Z
  let C : ℝ≥0 := ((N+3:ℕ):ℝ≥0) * (cost.mean 0).coefficient
  have paid : (C:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 :=
    (mul_le_mul_of_nonneg_right (show (C:ℝ) ≤ (cost.meanMovement 0:ℝ) from reserve)
      (Real.rpow_nonneg site.positive.le _)).trans gate
  refine history_reprice_first_mean (q:=q) stress dual basis site phase tune stage m rates cost U V Z
    (MaterialGridMeanData.of_broad_physical_error_jets (q:=q) stress dual basis site phase tune
      stage m rates cost U V Z sections source width loss reserve ?_) C (fun _ _ => rfl) paid
  intro a z hz k hk u w
  let e := site.chart a
  let f := (mixedChartLift L U V Z (0:Fin 2).castSucc).formalMean a e u w
  let P := finiteNormalMean Finset.univ sections
  let Q := fun y => f y - quarticPacketComponent e u w
    (linearStrain (I:=IM) L.slope L.G P.field) y
  let R := entry (Fin.last depth) a u w
  have inChart : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have eq : EqOn Q (r^depth • R) e.target := by
    intro y hy
    exact physical_residual family r pos L V Z a y u w (fun i => entry i a u w y)
      (initial a y hy u w) (fun i => step i a y hy u w)
  obtain ⟨reg,upper⟩ := final a z hz k hk u w
  refine ⟨f,0,r^depth*(‖u‖*‖w‖),?_,zero_component f z k _,?_⟩
  · change 0 + _ ≤ ((cost.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*(‖u‖*‖w‖)
    rw [zero_add,show (1+1/8:ℝ) = 9/8 by norm_num]
    exact mul_le_mul_of_nonneg_right
      (small.trans (le_mul_of_one_le_left (Real.rpow_nonneg site.positive.le _) margin))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact residual_component e.open_target inChart Q R k site.δ v (r^depth) _
      (Real.rpow_nonneg site.positive.le _) fine (pow_nonneg pos _) eq reg upper

#print axioms history_first_mean_of_bands

/-- Use the same history throughout the adaptive refinement and keep every
layer witness when charging the first movement at three. -/
theorem first_mean_by_refinement_at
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
    (cost.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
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
      let U := total family s
      ∀ (phase' : Key → M → ℝ) (tune' : Key → ℝ) (V Z : Weight),
        Nonempty (MaterialGridMeanData (q:=q) stress dual basis site phase' tune'
          stage m rates
          ({cost with meanMovement := fun i => if i = 0 then ⟨3,by norm_num⟩ else cost.meanMovement i} : NativeGridSeedCosts)
          U V Z (0:Fin 2).castSucc) := by
  intro win par N h r s v d width loss reserve gate margin small last initial step
  have rp : 0 < r := Real.rpow_pos_of_pos site.positive _
  have head : d 0 = v := Subtype.ext (band_endpoints (h:=h) par positive).1
  let occupied := fun (i : Fin depth) (T : Tensor) (P : PhysicalBand n M) => keep i T P ∧
    Nonempty (LocalNormals S site P (N+2) v (((cost.mean 0).coefficient:ℝ)/2))
  obtain ⟨T,family,first,_,good,eq,terminal⟩ :=
    realize_bands positive site r rp C order d occupied (head.symm ▸ initial) (by
      intro i Q inRange
      obtain ⟨P,hp,sp,result⟩ := step i Q inRange
      exact ⟨P,⟨hp,sp⟩,result⟩)
  refine ⟨T,family,first,(fun i => (good i).1),eq,?_⟩
  intro U phase' tune' V Z
  let paid := fun i => Classical.choice (good i).2
  obtain ⟨sources⟩ := local_price_total (q:=q) (stage:=stage) (m:=m)
    stress dual basis site phase' tune' rates cost family s (fun _ => ((cost.mean 0).coefficient:ℝ)/2)
    (geometric_charge depth rp.le small (cost.mean 0).coefficient.property) loss paid
  let entry := fun (i : Fin (depth+1)) (a : idx) (u w : X) =>
    quarticPacketComponent (site.chart a) u w (T i).val
  have fine : site.δ ≤ (d (Fin.last depth):ℝ) := by
    unfold MixedPhysicalSite.δ
    rw [width]
    exact (band_range par positive site.positive site.small depth le_rfl).2.1
  apply history_first_mean_of_bands (stage:=stage) (m:=m) (q:=q)
    stress dual basis site phase' tune' rates cost family r (d (Fin.last depth)) rp.le fine
    (band_comparison enough site.positive site.small) margin entry width loss reserve gate sources _ _ _ V Z
  · intro a z hz u w
    simp only [entry,first]
  · intro i a z hz u w
    unfold entry
    rw [eq i]
    exact update (family i) site _ r rp a z u w
  · intro a z hz k hk u w
    exact final_price site _ _ _ terminal a z hz k (hk.trans last) u w

#print axioms first_mean_by_refinement_at

end PhysicalBand
end CriticalEmbedding.Feedback
