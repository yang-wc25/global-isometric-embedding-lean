import CriticalEmbedding.Convergence.PhysicalMeasuredRoomGlue

/-! The quadrature error uses the unweighted derivatives, while both
the chart tail and integral correction already contain the gain.  The
same signed defect is charged exactly once at each stage. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
namespace FreshRadialWindow
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Chart" => OpenPartialHomeomorph M X
local notation "Model₁" => 𝓘(ℝ,X)
local notation "Demand" => TensorSection (I := Model₁) (M := M)


/-- Recover smoothness of the raw quadrature defect when it is needed.
No assumption of global smoothness or compact support of the continuum
receiver is used. The charge may depend on the differentiation order. -/
theorem integral_ledger (gain : ℝ) (live grid continuum ground : X → ℝ)
    {m : ℕ} {w : Pos} {O : Set X} {x : X} {hot cold reserve : ℝ}
    (op : IsOpen O) (hx : x ∈ O) (spare : 0 ≤ reserve)
    (velocity : ContDiffOn ℝ ∞ live O) (realized : ContDiffOn ℝ ∞ ground O)
    (tail : ForcingJet m w O {x} (fun y => gain*(live y - grid y)) hot)
    (integral : ForcingJet m w O {x} (fun y => gain*(continuum y - ground y)) cold)
    (discrete : ∀ k ≤ m, ∃ fee : ℝ,
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => grid y - continuum y) x‖ ≤ fee ∧
        |gain| * fee ≤ reserve) :
    ForcingJet m w O {x} (fun y => gain*(grid y-ground y)) (reserve+cold) := by
  let err := fun y => grid y - continuum y
  have sub := singleton_subset_iff.mpr hx
  have paid : ForcingJet m w O {x} (gain • err) reserve := by
    by_cases off : gain = 0
    · rw [off,zero_smul]
      exact ForcingJet.zero.increase spare
    have smooth : ContDiffOn ℝ ∞ (gain • err) O := by
      refine (((velocity.sub realized).const_smul gain).sub
        (tail.smooth.add integral.smooth)).congr ?_
      intro y _
      simp only [Pi.smul_apply,err,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
      ring
    have regular : ContDiffOn ℝ ∞ err O := by
      have recover : gain⁻¹ • gain • err = err := by rw [smul_smul,inv_mul_cancel₀ off,one_smul]
      have scaled : ContDiffOn ℝ ∞ (gain⁻¹ • gain • err) O := smooth.const_smul (gain⁻¹)
      rwa [recover] at scaled
    refine ⟨smooth,smooth.of_le (by simp),spare,?_⟩
    intro k hk z hz
    rw [mem_singleton_iff] at hz
    subst z
    obtain ⟨fee,bound,feePaid⟩ := discrete k hk
    have diff : ContDiffAt ℝ k err x := (regular.contDiffAt (op.mem_nhds hx)).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply diff,norm_smul,Real.norm_eq_abs,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left bound (abs_nonneg gain)).trans feePaid
  apply ForcingJet.congr op sub (ForcingJet.add op sub paid integral)
  intro y _
  simp only [err,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
#print axioms integral_ledger

/-- Insert the actual two-quadrature sum and the *same* tensor read. -/
theorem measured_integral_ledger {I : Type*} [Fintype I] {J : I → Type*}
    [∀ t, Fintype (J t)] (V : ∀ t, GlobalSamplingPrimary (J t) n M)
    (H : Demand) (gain : ℝ) (e : Chart) (u v : X)
    (mass : ∀ t, J t → ℝ) (raw : ∀ t, J t → X → ℝ) (continuum : X → ℝ)
    {m : ℕ} {w : Pos} {O : Set X} {x : X} {hot cold reserve : ℝ}
    (atlas : e ∈ maximalAtlas Model₁ ∞ M) (target : O ⊆ e.target)
    (op : IsOpen O) (hx : x ∈ O) (spare : 0 ≤ reserve)
    (regular : ContDiffOn ℝ ∞ (chartTensorField e H) O)
    (tail : ForcingJet m w O {x} (fun y =>
        ∑ t, ∑ i, gain*((V t).chartMean e i y u v - mass t i*raw t i y)) hot)
    (integral : ForcingJet m w O {x} (fun y =>
        gain*(continuum y-chartTensorField e H y u v)) cold)
    (discrete : ∀ k ≤ m, ∃ fee : ℝ, (w:ℝ)^k *
      ‖iteratedFDeriv ℝ k (fun y => (∑ t, ∑ i, mass t i*raw t i y)-continuum y) x‖ ≤ fee ∧
        |gain| * fee ≤ reserve) :
    ForcingJet m w O {x} (fun y =>
        gain*((∑ t, ∑ i, mass t i*raw t i y)-chartTensorField e H y u v)) (reserve+cold) := by
  let live := fun y => ∑ t, ∑ i, (V t).chartMean e i y u v
  have smooth : ContDiffOn ℝ ∞ live O := by
    dsimp only [live]
    apply ContDiffOn.sum (s := Finset.univ)
    intro t _
    apply ContDiffOn.sum (s := Finset.univ)
    intro i _
    have chartSmooth : ContDiffOn ℝ ∞ ((V t).chartMean e i) e.target := by
      change ContDiffOn ℝ ∞ (chartTensorField e ((1/2 : ℝ) •
        (inducedMetric (I := Model₁) ((V t).realPosition i) +
          inducedMetric (I := Model₁) ((V t).imagPosition i)))) e.target
      rw [chartTensorField_smul,chartTensorField_add]
      exact ((chartTensorField_inducedMetric_contDiffOn e atlas _ ((V t).realSmooth i)).add
        (chartTensorField_inducedMetric_contDiffOn e atlas _ ((V t).imagSmooth i))).const_smul (1/2 : ℝ)
    exact ((chartSmooth.mono target).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  refine integral_ledger gain live (fun y => ∑ t, ∑ i, mass t i*raw t i y)
    continuum (fun y => chartTensorField e H y u v) (hot:=hot) op hx spare smooth
    ((regular.clm_apply contDiffOn_const).clm_apply contDiffOn_const) ?_ integral discrete
  refine ForcingJet.congr op (singleton_subset_iff.mpr hx) tail ?_
  intro y _
  simp only [live,← Finset.mul_sum,Finset.sum_sub_distrib]
#print axioms measured_integral_ledger


private theorem downwidth {m : ℕ} {w δ : Pos} {O : Set X} {x : X}
    {g : X → ℝ} {fee : ℝ} (scale : (δ:ℝ) ≤ w)
    (jet : ForcingJet m w O {x} g fee) : ForcingJet m δ O {x} g fee := by
  refine ⟨jet.smooth,jet.budget.1,jet.budget.2.1,?_⟩
  intro i hi y hy
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le scale i)
    (norm_nonneg _)).trans (jet.budget.2.2 i hi y hy)

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M] {L : Type*} [Fintype L]

/-- Compare the original quadrature (unguarded mass) with the continuum.
The stronger width of the cutoff and low-frequency estimates is not
imposed on the discretization. The observer bound is bought first. -/
theorem measured_integral_rooms (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ (j : L) (w : Pos), (w:ℝ) ≤ 1 → ∀ δ : Pos, (δ:ℝ) ≤ w →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (cap : ℕ)
      (K : I → Set M) (O : I → Set X) (gain tailFee reserve integralFee : ℝ),
    let charts := A.nativeCharts c s
    let f := charts j
    let e := fun i => charts (owner i)
    let unit := EuclideanSpace.basisFun (Fin n) ℝ
    (∀ x : M, (Finset.univ.filter (fun i : I => x ∈ K i)).card ≤ cap) →
    (∀ i, IsClosed (K i)) → (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    0 ≤ tailFee → 0 ≤ reserve → 0 ≤ integralFee →
    ∀ {P : I → Type*} [∀ i, Fintype (P i)]
      {J : ∀ i, P i → Type*} [∀ i t, Fintype (J i t)]
      (V : ∀ i t, GlobalSamplingPrimary (J i t) n M)
      (H : I → Demand) (mask : I → M → ℝ) (center : ∀ i, P i → X)
      (weight intensity : ∀ i t, J i t → ℝ) (jac : ℝ)
      (continuum : I → Fin n → Fin n → X → ℝ)
      (raw : ∀ i t, J i t → Fin n → Fin n → X → ℝ),
    let mass := fun i t k => weight i t k *
      (jac*((materialChartPart (e i) (mask i) (center i t))^2*intensity i t k))
    (∀ i, O i ⊆ (e i).target) →
    (∀ i, ContDiffOn ℝ ∞ (chartTensorField (e i) (H i)) (O i)) →
    (∀ i t b, tsupport ((V i t).realPosition b) ⊆ K i ∧
      tsupport ((V i t).imagPosition b) ⊆ K i) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a b,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (unit a) (unit b)-mass i t k*raw i t k a b y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*(continuum i a b y -
        chartTensorField (e i) (H i) y (unit a) (unit b))) integralFee ∧
      ∀ l ≤ m, ∃ fee : ℝ, (δ:ℝ)^l *
        ‖iteratedFDeriv ℝ l (fun y => (∑ t, ∑ k, mass i t k*raw i t k a b y) -
          continuum i a b y) (e i p)‖ ≤ fee ∧ |gain| * fee ≤ reserve) →
    ∀ z ∈ A.observationSet c s j, ∀ u v : X,
      ForcingJet m δ f.target {z} (fun y => ∑ i, measuredCompactError (V i) (H i) gain f y u v)
        ((cap:ℝ)*
          (C*(tailFee+(reserve+integralFee))*(‖u‖*‖v‖))) := by
  obtain ⟨C,hC,solve⟩ := measured_room_rates A body closed inside m
  refine ⟨C,hC,?_⟩
  intro c s hs j w hw δ scale I _ owner cap K O gain tailFee reserve integralFee charts f e unit
    paid closedK bodyK op hp rp ip P _ J _ V H mask center weight intensity jac continuum raw
    mass target regular supp off charge
  refine solve c s hs j δ (scale.trans hw) owner cap K O gain tailFee (reserve+integralFee)
    paid closedK bodyK op hp (add_nonneg rp ip) V H mass raw supp off ?_
  intro i p hit
  obtain ⟨mem,both⟩ := charge i p hit
  refine ⟨mem,fun a b => ?_⟩
  obtain ⟨clipped,low,discrete⟩ := both a b
  have atlas : e i ∈ maximalAtlas Model₁ ∞ M :=
    nativeChart_mem_maximalAtlas (A.smoothChart (owner i)) (c (owner i)) s
  have tail := downwidth scale clipped
  exact ⟨tail,measured_integral_ledger (V i) (H i) gain (e i) (unit a) (unit b)
    (mass i) (fun t k => raw i t k a b) (continuum i a b) atlas (target i)
    (op i) mem rp (regular i) tail (downwidth scale low) discrete⟩
#print axioms measured_integral_rooms

end FreshRadialWindow
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
