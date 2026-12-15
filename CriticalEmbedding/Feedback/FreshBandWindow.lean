import CriticalEmbedding.Feedback.FreshBandVelocity

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "IM₀" => 𝓘(ℝ,X₀)
local notation "Pos₀" => {t:ℝ//0<t}


private local instance bandWindowFin (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- The retained labels may have arbitrary intermediate radii. Only a
lower bound on their actual wavelengths is used, and one unit of the
velocity order pays the entire ordinary inverse loss. -/
theorem broad_velocity_ratio {h a y β η : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (pb : 0 ≤ β) (pe : 0 ≤ η) (d : Pos₀)
    (floor : h^(a+2*β) ≤ (d:ℝ)^2)
    (receiver : y=a ∨ y=a+2*β)
    (N order : ℕ) (le : N ≤ order) (one : 1 ≤ order) :
    (max 1 (Real.sqrt (h^y)/(d:ℝ)))^N*h^(-η) ≤ h^(-(order:ℝ)*(β+η)) := by
  have low : Real.sqrt (h^(a+2*β)) ≤ (d:ℝ) :=
    (Real.sqrt_le_sqrt floor).trans_eq (Real.sqrt_sq d.property.le)
  have cap := forcingSeed_width_ratio hp small pb (le_refl (0:ℝ))
    (show (a+2*β)=a ∨ (a+2*β)=a+2*β from Or.inr rfl) receiver N
  have move : max 1 (Real.sqrt (h^y)/(d:ℝ)) ≤
      max 1 (Real.sqrt (h^y)/Real.sqrt (h^(a+2*β))) :=
    max_le_max le_rfl (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hp _)) low)
  have first : (max 1 (Real.sqrt (h^y)/(d:ℝ)))^N ≤ h^(-(N:ℝ)*(β+0)) :=
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) move N).trans cap
  refine (mul_le_mul_of_nonneg_right first (Real.rpow_nonneg hp.le _)).trans ?_
  rw [← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  have m : (N:ℝ) ≤ order := by exact_mod_cast le
  have n : (1:ℝ) ≤ order := by exact_mod_cast one
  nlinarith only [mul_le_mul_of_nonneg_right m pb,mul_le_mul_of_nonneg_right n pe]

/-- A witnessed harmonic at the original center and clock, including
the square root of the atomic mass. There is no second choice of
profile after the global letter is fixed. -/
def BroadVelocityInput (e:OpenPartialHomeomorph M X₀) (Z:Set X₀) (f g:M→Y₀)
    (phase:X₀→ℝ) (clock h a β η:ℝ) (order:ℕ) (sample shape freq:ℝ≥0) : Prop :=
  ∃ (d:Pos₀) (O:Set X₀) (center:X₀) (ξ:StrongDual ℝ X₀)
    (P S:X₀→Y₀) (ρ C:ℝ),
  let d₀:=registeredPrimaryWidth d
  let T:=materialIntegerPhase (Finsupp.single () (2:ℤ)) (fun _:Unit=>fun x=>ξ (x-center))
    (fun _:Unit=>(d₀:ℝ)^2)
  (d:ℝ)≤1 ∧ h^(a+2*β)≤(d:ℝ)^2 ∧ clock=(d:ℝ)^2 ∧
  IsOpen O ∧ Z⊆O ∧ O⊆e.target ∧ EqOn phase (GaussianPrimary.phase ξ center) O ∧
  |ρ|≤sample ∧ 0≤C ∧ 2*C≤shape ∧ ‖ξ‖≤freq ∧
  (∀x∈O, f (e.symm x)=ρ • ((T x).re • P x + (-(T x).im) • S x) ∧
         g (e.symm x)=ρ • ((T x).im • P x + (T x).re • S x)) ∧
  ForcingJet (order+1) d₀ O Z P ((d₀:ℝ)^2*(C*h^(-η))) ∧
  ForcingJet (order+1) d₀ O Z S ((d₀:ℝ)^2*(C*h^(-η)))


/-- The two endpoint observation windows of the measured total. Each
owner reads its true chart and primary on the actual occupied set. -/
theorem broad_observed_velocity (site:Site₀) (φ:Key₀→M→ℝ) (tune:Key₀→ℝ)
    (family:Fin depth→PhysicalBand n M)
    (scales:Fin depth→ℝ) (positive:∀i,0≤scales i)
    (units:∀i,scales i≤1)
    (cover:MixedPrimaryCover (site.withMaterialPhases φ tune) (total family scales))
    (inWindow:∀ i,((site.withMaterialPhases φ tune).chart (cover.source i)).symm '' cover.body i ⊆ site.window (cover.source i))
    (order N:ℕ) (grade:N≤order) (one:1≤order)
    (a β η:ℝ) (ha:0≤a) (hb:0≤β) (he:0≤η)
    (y:ℝ) (receiver:y=a ∨ y=a+2*β)
    (count:ForcingSeedRate) (sample shape freq chart:ℝ≥0)
    (countBound:cover.countRate ≤ count.coefficient)
    (lossBound:(cover.loss:ℝ)≤(count.loss:ℝ)*(β+η))
    (chartBound:returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N≤chart)
    (source:∀ i:Fin (Fintype.card (Label family)),
      let b:=cover.source i
      BroadVelocityInput ((site.withMaterialPhases φ tune).chart b) (cover.body i) ((raw family).realPosition i)
        ((raw family).imagPosition i) ((site.withMaterialPhases φ tune).phase b (.inl i.val)) ((site.withMaterialPhases φ tune).wavelength b (.inl i.val))
        site.amplitude a β η order sample shape freq)
    (b:idx) (z:X₀) (hz:z ∈ site.obs b) :
    let v : Pos₀ := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    (site.withMaterialPhases φ tune).observedVelocityWindow (total family scales) b N v
      (sampledPrimarySeedRate count sample shape freq chart order) (β+η) 0 z := by
  classical
  intro v
  let W:=total family scales
  let h:=site.amplitude
  let cells:=fixedLabelCells (Fintype.card (Label family))
  let law:=primaryAtomicLaw (mass family scales)
  let tab:=fun b=>WeightCarrierTable.integer W.weight W.label ((site.withMaterialPhases φ tune).phase b) ((site.withMaterialPhases φ tune).wavelength b)
  have hy : 0≤y := by rcases receiver with rfl|rfl <;> linarith
  have vSmall:(v:ℝ)≤1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small hy)).trans_eq Real.sqrt_one
  refine primary_observed_velocity_of_native_jets site φ tune W cover rfl inWindow N v vSmall
    (β+η) count (sample*shape*(1+(2:ℝ≥0)^order*freq)) chart order countBound lossBound chartBound ?_ b z hz
  intro i
  obtain ⟨d,O,center,ξ,P,S,ρ,C,tiny,floor,wave,op,inz,target,letter,sampled,nc,price,
    frequency,placed,re,im⟩:=source i
  let e:=(site.withMaterialPhases φ tune).chart (cover.source i)
  let d₀:=registeredPrimaryWidth d
  let T:=materialIntegerPhase (Finsupp.single () (2:ℤ)) (fun _:Unit=>fun x=>ξ (x-center))
    (fun _:Unit=>(d₀:ℝ)^2)
  let r:=Real.sqrt (mass family scales i)
  have rn:0≤r:=Real.sqrt_nonneg _
  have rs:r≤1:=(Real.sqrt_le_sqrt (units _)).trans_eq Real.sqrt_one
  have readSlot (x:X₀) (hx:x∈O) :
      W.weight.realField i (e.symm x)=(r*ρ) • ((T x).re • P x + (-(T x).im) • S x) ∧
      W.weight.imagField i (e.symm x)=(r*ρ) • ((T x).im • P x + (T x).re • S x) := by
    change (cells.positions law id (raw family)).realPosition i (e.symm x)=_ ∧
      (cells.positions law id (raw family)).imagPosition i (e.symm x)=_
    rw [positions family scales positive]
    change r • (raw family).realPosition i (e.symm x)=_ ∧ r • (raw family).imagPosition i (e.symm x)=_
    rw [(placed x hx).1,(placed x hx).2,smul_smul,smul_smul]
  have jets:=broad_native_velocity i (.inl i.val) (tab (cover.source i)) ((site.withMaterialPhases φ tune).phase (cover.source i))
    ((site.withMaterialPhases φ tune).wavelength (cover.source i)) rfl e (nativeChart_mem_maximalAtlas ((site.withMaterialPhases φ tune).atlas.smoothChart _) _ _)
    ((cells.positions law id (raw family)).imagSmooth i) order d tiny wave
    O (cover.body i) op inz target center ξ P S (r*ρ) (C*h^(-η)) letter readSlot re im
  let srcFee:=|r*ρ| * (2*(C*h^(-η)))*(1+(2:ℝ)^order*‖ξ‖)
  let ratio:=(max 1 ((v:ℝ)/(d:ℝ)))^N
  let unitCost:=(sample:ℝ)*shape*(1+(2:ℝ)^order*freq)
  have rr : ForcingJet N v O (cover.body i)
      (fun t ↦ (fullIntegerVelocityOperators (tab (cover.source i)) e t (some i)).1) (ratio*srcFee) :=
    jets.1.change_width grade Subset.rfl Subset.rfl
  have ii : ForcingJet N v O (cover.body i)
      (fun t ↦ (fullIntegerVelocityOperators (tab (cover.source i)) e t (some i)).2) (ratio*srcFee) :=
    jets.2.change_width grade Subset.rfl Subset.rfl
  have rsample : |r*ρ|≤sample := by
    rw [abs_mul,abs_of_nonneg rn]
    exact (mul_le_of_le_one_left (abs_nonneg _) rs).trans sampled
  have cap : |r*ρ| * (2*C)*(1+(2:ℝ)^order*‖ξ‖)≤unitCost :=
    mul_le_mul (mul_le_mul rsample price (by positivity) sample.property)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left frequency (by positivity)))
      (by positivity) (by positivity)
  have transfer : ratio*h^(-η)≤h^(-(order:ℝ)*(β+η)) :=
    broad_velocity_ratio site.positive site.small hb he d floor receiver N order grade one
  have bound : ratio*srcFee ≤ h^(-(order:ℝ)*(β+η))*unitCost := by
    rw [show ratio*srcFee=ratio*h^(-η)*(|r*ρ| * (2*C)*(1+(2:ℝ)^order*‖ξ‖)) by
      dsimp only [srcFee]; ring]
    exact mul_le_mul transfer cap (by positivity) (Real.rpow_nonneg site.positive.le _)
  have agree : ((sample*shape*(1+(2:ℝ≥0)^order*freq):ℝ≥0):ℝ)=unitCost := by
    dsimp only [unitCost]; push_cast <;> rfl
  refine ⟨O,op,inz,target,?_,?_⟩
  · simpa only [agree,NNReal.coe_natCast] using rr.increase bound
  · simpa only [agree,NNReal.coe_natCast] using ii.increase bound

#print axioms broad_velocity_ratio
#print axioms broad_observed_velocity
end CriticalEmbedding.Feedback.PhysicalBand
end
