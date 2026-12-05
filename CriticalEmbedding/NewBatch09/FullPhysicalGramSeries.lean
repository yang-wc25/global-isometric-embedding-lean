import CriticalEmbedding.NewBatch09.PhysicalGramSeries
import CriticalEmbedding.NewBatch09.TensorGramSeries

/-! The full tensor Gram of the same physical series on every chart sub-buffer. -/

noncomputable section
open Filter Set Manifold
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch09

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

section Prefix
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Map" => X →L[ℝ] H
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

private local instance diffNorm : NormedAddCommGroup Map := inferInstance
private local instance diffSpace : NormedSpace ℝ Map := inferInstance
private local instance dualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance

private local instance formNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pullNorm : NormedAddCommGroup (Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pullSpace : NormedSpace ℝ (Map →L[ℝ] Form) := inferInstance
private local instance doubleNorm : NormedAddCommGroup (Map →L[ℝ] Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- A physical prefix with `l` installed increments has `l+1` entries when the
reference is included at index zero. The square is the Gram of that exact map. -/
theorem physicalPrefix_tensor_eq (ref : X → H) (u : ℕ → X → H)
    (l : ℕ) (y : X) (hr : DifferentiableAt ℝ ref y)
    (hu : ∀ j < l, DifferentiableAt ℝ (u j) y) :
    (∑ p ∈ Finset.range (l+1) ×ˢ Finset.range (l+1), chartGramTensor (withReference ref u) p y) =
      orderedGram (fderiv ℝ (fun z => ref z + ∑ j ∈ Finset.range l, u j z) y)
        (fderiv ℝ (fun z => ref z + ∑ j ∈ Finset.range l, u j z) y) := by
  let aug := withReference ref u
  have pf : (fun z => ∑ j ∈ Finset.range (l+1), aug j z) =
      fun z => ref z + ∑ j ∈ Finset.range l, u j z := by
    funext z
    rw [Finset.sum_range_succ']
    exact add_comm _ _
  have hd (j : ℕ) (hj : j ∈ Finset.range (l+1)) : DifferentiableAt ℝ (aug j) y := by
    cases j with
    | zero => exact hr
    | succ j => exact hu j (by have h := Finset.mem_range.mp hj; omega)
  rw [← pf, fderiv_fun_sum hd]
  simpa [chartGramTensor] using (gram_prefix_expansion (0 : X →L[ℝ] H)
    (fun j => fderiv ℝ (aug j) y) (Finset.range (l+1))).symm

end Prefix

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The same complete bilinear tensor limit, its actual square prefixes,
its reference rows, and its identification with the differential of the physical sum. -/
def PhysicalGramBuffer (F : M → E N) (U : ℕ → M → E N) (x : M) (V : Set (E n)) : Prop :=
  let u := fun j => U j ∘ (extChartAt IM x).symm
  let ref := F ∘ (extChartAt IM x).symm
  let aug := withReference ref u
  let A := chartGramTensor aug
  ContDiffOn ℝ ∞ (fun y => ∑' p, A p y) V ∧
  (∀ k : ℕ, TendstoUniformlyOn (fun (s : Finset (ℕ × ℕ)) =>
    iteratedFDerivWithin ℝ k (fun y => ∑ p ∈ s, A p y) V)
    (iteratedFDerivWithin ℝ k (fun y => ∑' p, A p y) V) atTop V) ∧
  (∀ k : ℕ, TendstoUniformlyOn (fun l => iteratedFDerivWithin ℝ k
    (fun y => ∑ p ∈ Finset.range l ×ˢ Finset.range l, A p y) V)
    (iteratedFDerivWithin ℝ k (fun y => ∑' p, A p y) V) atTop V) ∧
  (∀ row : ℕ → ℕ × ℕ, Function.Injective row →
    ContDiffOn ℝ ∞ (fun y => ∑' j, A (row j) y) V ∧ ∀ k : ℕ,
      TendstoUniformlyOn (fun l => iteratedFDerivWithin ℝ k
        (fun y => ∑ j ∈ Finset.range l, A (row j) y) V)
        (iteratedFDerivWithin ℝ k (fun y => ∑' j, A (row j) y) V) atTop V) ∧
  (∀ y ∈ V, (∑' p, A p y) =
    orderedGram (fderiv ℝ (fun z => ref z + ∑' j, u j z) y)
      (fderiv ℝ (fun z => ref z + ∑' j, u j z) y))

/-- On one chosen buffer the entire ordered tensor series and its reference
rows converge at every derivative order. The square truncations use exactly the
actual finite physical prefixes. The augmented sum is identified with the
Gram of the differential of the specified reference plus the same increments. -/
theorem finiteBlocks_tensorGramSeries [IsManifold IM ∞ M] (F : M → E N) (hF : ContMDiff IM IV ∞ F)
    (U : ℕ → M → E N) (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (grade : ℕ → ℕ) (hgrade : Tendsto grade atTop atTop)
    (ht0 : 0 ≤ t) (hq : Summable quota) (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (x : M) : ∃ V : Set (E n), IsOpen V ∧ extChartAt IM x x ∈ V ∧
      PhysicalGramBuffer F U x V := by
  obtain ⟨ht, hc⟩ := Endpoint.chartControl_of_finiteBlocks U t quota B grade hgrade ht0 hq
    hcover hblock hchart
  obtain ⟨O, hO, hx, hu, hbounds⟩ := hc x
  obtain ⟨V, hV, hxV, hsub, _, haug⟩ := physicalChartPrices F hF U t ht ht0 x hO hx hu hbounds
  let u := fun j => U j ∘ (extChartAt IM x).symm
  let ref := F ∘ (extChartAt IM x).symm
  let aug := withReference ref u
  obtain ⟨hreg, hbase⟩ := haug
  choose cost hcst hn hcost using hbase
  have hb (k : ℕ) : ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ V →
      ‖iteratedFDeriv ℝ k (chartGramTensor aug p) y‖ ≤ b p := by
    obtain ⟨b, hs, _, h⟩ := tensorGramJetMajorant hV (Subset.rfl) aug hreg cost hcst hn hcost k
    exact ⟨b, hs, h⟩
  have hseries := smooth_tensorGramSeries hV aug hreg hb
  refine ⟨V, hV, hxV, hseries.1, hseries.2, tensorGram_squarePrefix_convergence hV aug hreg hb,
    smooth_tensorGramSubseries hV aug hreg hb, ?_⟩
  intro y hy
  let ta := withReference 0 t
  have hta : Summable ta := (summable_nat_add_iff 1).mp ht
  have hbudget (k : ℕ) : ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ z ∈ V,
      ‖iteratedFDerivWithin ℝ k (aug j) V z‖ ≤ C * ta j := by
    obtain ⟨C, J, hJ⟩ := hbounds k
    refine ⟨C, J+1, ?_⟩
    intro j hj z hz
    cases j with
    | zero => omega
    | succ j =>
      have h := hJ j (by omega) z (hsub hz)
      rw [iteratedFDerivWithin_of_isOpen _ hO (hsub hz)] at h
      rw [iteratedFDerivWithin_of_isOpen _ hV hz]
      exact h
  have heq : (fun z => ∑' j, aug j z) =ᶠ[𝓝 y] (fun z => ref z + ∑' j, u j z) := by
    filter_upwards [hV.mem_nhds hy] with z hz
    have hs : Summable fun j => u j z := by
      obtain ⟨C, J, hJ⟩ := hbounds 0
      apply Summable.of_norm_bounded_eventually_nat (ht.mul_left C)
      filter_upwards [eventually_ge_atTop J] with j hj
      simpa only [norm_iteratedFDerivWithin_zero] using hJ j hj z (hsub hz)
    exact ((summable_nat_add_iff (f := fun j => aug j z) 1).mp hs).tsum_eq_zero_add
  rw [← heq.fderiv_eq]
  exact tensorGramSeries_eq hV aug hreg ta hta hbudget hy

end CriticalEmbedding.NewBatch09
