import CriticalEmbedding.Feedback.BandPacket
import CriticalEmbedding.Endpoint.MaterialTargetJets

/-! The actual zero Fourier coefficient of a sequence of positive
corrections. Error is propagated on open observation sets before any
derivative is taken. -/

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

theorem residual_telescope (r : ℝ) (entry : Fin (m+1) → ℝ)
    (cost : Fin m → ℝ) (pay : ∀ i : Fin m, entry i.castSucc = cost i + r * entry i.succ) :
    entry 0 - ∑ i : Fin m, r^i.val * cost i = r^m * entry (Fin.last m) := by
  let f : Fin (m+1) → ℝ := fun i => r^i.val * entry i
  have step (i : Fin m) : r^i.val * cost i = f i.castSucc - f i.succ := by
    simp only [f,Fin.val_castSucc,Fin.val_succ,pow_succ,pay]
    ring
  have both := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  have zero : f 0 = entry 0 := by simp [f]
  have last : f (Fin.last m) = r^m * entry (Fin.last m) := rfl
  simp_rw [step]
  rw [Finset.sum_sub_distrib, ← zero, ← last]
  linarith

theorem physical_residual (family : Fin m → PhysicalBand n M) (r : ℝ) (pos : 0 ≤ r)
    (site : Site) (V Z : Weight) (a : idx) (z u v : X) (entry : Fin (m+1) → ℝ)
    (start : entry 0 = quarticPacketComponent (site.chart a) u v site.demand.val z)
    (pay : ∀ i : Fin m, entry i.castSucc =
      (family i).energy (site.chart a) z u v +
        (family i).strain site.G site.slope (site.chart a) z u v + r * entry i.succ) :
    let s := fun i : Fin m => r^i.val
    let U := total family s
    let mean := finiteNormalMean Finset.univ (means family s)
    (mixedChartLift site U V Z (0 : Fin 2).castSucc).formalMean a (site.chart a) u v z -
      quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G mean.field) z =
        r^m * entry (Fin.last m) := by
  intro s U mean
  have eq := residual_telescope r entry (fun i =>
    (family i).energy (site.chart a) z u v +
      (family i).strain site.G site.slope (site.chart a) z u v) pay
  change quarticPacketComponent (site.chart a) u v site.demand.val z -
    U.observedGram U (site.phase a) (site.wavelength a) (site.chart a) z u v - _ = _
  rw [← start, diagonal family s (fun _ => pow_nonneg pos _), normal_sum]
  simp only [mul_add,Finset.sum_add_distrib] at eq
  rw [sub_sub]
  exact eq

#print axioms residual_telescope
#print axioms physical_residual

theorem residual_component {z : X} {O : Set X} (op : IsOpen O) (hz : z ∈ O)
    (Q R : X → ℝ) (k : ℕ) (δ v t b : ℝ) (nd : 0 ≤ δ) (under : δ ≤ v)
    (nt : 0 ≤ t) (eq : EqOn Q (t • R) O)
    (reg : ContDiffWithinAt ℝ k R O z)
    (bound : v^k * ‖iteratedFDeriv ℝ k R z‖ ≤ b) :
    Nonempty (QuarticComponentJet Q z k δ (t*b)) := by
  refine ⟨⟨O,op,hz,(reg.const_smul t).congr_of_mem (fun _ hx => eq hx) hz,?_⟩⟩
  rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k hz,iteratedFDerivWithin_const_smul_apply reg op.uniqueDiffOn hz,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg nt,iteratedFDerivWithin_of_isOpen k op hz,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nd under _) (norm_nonneg _)).trans bound) nt

theorem zero_component (f : X → ℝ) (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun y => f y - f y) z k δ 0) := by
  rw [show (fun y => f y - f y) = (fun _ : X => (0:ℝ)) from funext fun _ => sub_self _]
  refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ l => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℝ),Pi.zero_apply,norm_zero,mul_zero]

#print axioms residual_component
#print axioms zero_component

variable [T2Space M] [CompactSpace M]

/-- One measured comparison on a finite sequence of different physical
widths. No equality between the number of nodes in adjacent bands is used.
The comparison is against the actual first mean, with arbitrary later
weights and the given phases. -/
theorem first_mean_of_bands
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
      stage m rates cost U V Z (0:Fin 2).castSucc) := by
  intro L win par N s U sections width loss reserve source initial step final V Z
  refine ⟨MaterialGridMeanData.of_broad_physical_error_jets (q:=q) stress dual basis site phase tune
    stage m rates cost U V Z sections source width loss reserve ?_⟩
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

#print axioms first_mean_of_bands

end PhysicalBand
end CriticalEmbedding.Feedback
