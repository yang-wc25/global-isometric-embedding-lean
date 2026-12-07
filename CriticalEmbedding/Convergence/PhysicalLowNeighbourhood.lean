import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Convergence.PhysicalSeriesBudgetSchedule
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The actual low neighbourhood of the material displacement

The block scheduler measures movement in a metric space. Here that space is
the finite supremum product of spaces of bounded continuous jet fields on the
compact supports of the actual native chart cutoffs. Distances compare the
jets at the same point and in the same chart. This gives the low neighbourhood
used both for the unfiltered placement and for its actual convolution.

The order, offset and weights can also be chosen independently for the higher
position and residual tables. The third-order neighbourhood uses unit weights
and zero offset (TeX 3413–3422, 3450–3462, 3567–3587 and 3636–3646).
-/

noncomputable section
open Set Manifold IsManifold Metric Filter GlobalEmbedding.Offline
open scoped Topology ContDiff BoundedContinuousFunction

namespace CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas

open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing

variable {n : ℕ} {M ι F : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)


variable (A : BufferedScalarAtlas ι n M) (c : ι → E n) (s : {r : ℝ // 0 < r})

/-- The full outer supports are compact, including a chart with empty support. -/
abbrev observationSet (A : BufferedScalarAtlas ι n M) (c : ι → E n)
    (s : {r : ℝ // 0 < r}) (i : ι) : Set (E n) := tsupport (A.nativeCutoffs c s i)

/-- The finite supremum norm runs over the chart index and the derived order.
Each component is the genuine supremum norm on bounded continuous functions. -/
abbrev JetSpace (A : BufferedScalarAtlas ι n M) (c : ι → E n) (s : {r : ℝ // 0 < r})
    (offset order : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (i : ι) → (k : Fin (order+1)) → (A.observationSet c s i) →ᵇ
    ContinuousMultilinearMap ℝ (fun _ : Fin (k.val+offset) => X) V

/-- Restrict a smooth chart function's full derivative to the compact
observation region and take the bounded continuous realization. -/
def compactJetComponent (i : ι) (j : ℕ) (f : X → F)
    (hf : ContDiffOn ℝ ∞ f (A.nativeCharts c s i).target) :
    (A.observationSet c s i) →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin j => X) F := by
  let K : Set (E n) := A.observationSet c s i
  have hc : IsCompact K := nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) (c i) s
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hsub : K ⊆ (A.nativeCharts c s i).target := nativeOuterCutoff_support_in_chart (A.supportCutoff i) _ _
  have hcont : ContinuousOn (iteratedFDeriv ℝ j f) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf (A.nativeCharts c s i).open_target (by simp)).mono hsub
  exact BoundedContinuousFunction.mkOfCompact ⟨_,continuousOn_iff_continuous_restrict.mp hcont⟩

/-- Weighted finite-grade data. Each source function is evaluated in its
actual chart. It can be a scalar, an ambient map, or model-valued tensor
coordinates in a fixed normed model. -/
def materialJet (offset order : ℕ) (weight : ℕ → ℝ) (f : ι → X → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (A.nativeCharts c s i).target) : A.JetSpace c s offset order F :=
  fun i k => weight k.val • A.compactJetComponent c s i (k.val+offset) (f i) (hf i)

theorem materialJet_apply (offset order : ℕ) (weight : ℕ → ℝ) (f : ι → X → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (A.nativeCharts c s i).target)
    (i : ι) (k : Fin (order+1)) (z : A.observationSet c s i) :
    A.materialJet c s offset order weight f hf i k z =
      weight k.val • iteratedFDeriv ℝ (k.val+offset) (f i) z.val := rfl

/-- The scheduler's metric records every jet on every outer support. Supremum
bounds include zero, which also covers an empty chart or index family. -/
theorem jetSpace_dist_le_iff {offset order : ℕ} (P Q : A.JetSpace c s offset order F)
    {R : ℝ} (hR : 0 ≤ R) : dist P Q ≤ R ↔
      ∀ i (k : Fin (order+1)) (z : A.observationSet c s i), dist (P i k z) (Q i k z) ≤ R := by
  constructor
  · intro h i k
    exact (BoundedContinuousFunction.dist_le hR).mp ((dist_pi_le_iff hR).mp ((dist_pi_le_iff hR).mp h i) k)
  · intro h
    exact (dist_pi_le_iff hR).mpr fun i => (dist_pi_le_iff hR).mpr fun k =>
      (BoundedContinuousFunction.dist_le hR).mpr (h i k)

/-- The genuine weighted supremum norm equals the least nonnegative bound
on the corresponding coordinate inequalities. -/
theorem materialJet_norm_le_iff (offset order : ℕ) (weight : ℕ → ℝ) (f : ι → X → F)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (A.nativeCharts c s i).target) {R : ℝ} (hR : 0 ≤ R) :
    ‖A.materialJet c s offset order weight f hf‖ ≤ R ↔
      ∀ i, ∀ k ≤ order, ∀ z ∈ A.observationSet c s i,
        |weight k| * ‖iteratedFDeriv ℝ (k+offset) (f i) z‖ ≤ R := by
  rw [← dist_zero_right (A.materialJet c s offset order weight f hf), A.jetSpace_dist_le_iff c s _ _ hR]
  constructor
  · intro h i k hk z hz
    have H := h i ⟨k,by omega⟩ ⟨z,hz⟩
    change dist (weight k • iteratedFDeriv ℝ (k+offset) (f i) z) 0 ≤ R at H
    simpa only [dist_zero_right, norm_smul, Real.norm_eq_abs] using H
  · intro h i k z
    change dist (weight k.val • iteratedFDeriv ℝ (k.val+offset) (f i) z.val) 0 ≤ R
    simpa only [dist_zero_right, norm_smul, Real.norm_eq_abs] using h i k.val (by omega) z.val z.property

private theorem native_coordinate_smooth (W : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W) (i : ι) :
    ContDiffOn ℝ ∞ (W ∘ (A.nativeCharts c s i).symm) (A.nativeCharts c s i).target :=
  (hW.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s))).contDiffOn

/-- The actual unweighted `C³` position used for the low guard. -/
def lowPosition (W : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W) : A.JetSpace c s 0 3 F :=
  A.materialJet c s 0 3 (fun _ => 1) (fun i => W ∘ (A.nativeCharts c s i).symm)
    (A.native_coordinate_smooth c s W hW)

theorem lowPosition_apply (W : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W)
    (i : ι) (k : Fin 4) (z : A.observationSet c s i) :
    A.lowPosition c s W hW i k z = iteratedFDeriv ℝ k.val (W ∘ (A.nativeCharts c s i).symm) z.val := by
  exact one_smul ℝ (iteratedFDeriv ℝ k.val (W ∘ (A.nativeCharts c s i).symm) z.val)

theorem lowPosition_norm_le_iff (W : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W) {R : ℝ} (hR : 0 ≤ R) :
    ‖A.lowPosition c s W hW‖ ≤ R ↔ ∀ i, ∀ k ≤ 3, ∀ z ∈ A.observationSet c s i,
      ‖iteratedFDeriv ℝ k (W ∘ (A.nativeCharts c s i).symm) z‖ ≤ R := by
  simpa only [lowPosition, abs_one, one_mul, Nat.add_zero] using
    A.materialJet_norm_le_iff c s 0 3 (fun _ => 1) (fun i => W ∘ (A.nativeCharts c s i).symm)
      (A.native_coordinate_smooth c s W hW) hR

/-- Adding the realized displacement translates the true position by precisely
its jet. This identity holds throughout each compact region including its boundary. -/
theorem lowPosition_add (W V : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W) (hV : ContMDiff IM 𝓘(ℝ,F) ∞ V) :
    A.lowPosition c s (W+V) (hW.add hV) = A.lowPosition c s W hW + A.lowPosition c s V hV := by
  funext i k
  apply BoundedContinuousFunction.ext
  intro z
  change A.lowPosition c s (W+V) _ i k z = A.lowPosition c s W _ i k z + A.lowPosition c s V _ i k z
  simp only [A.lowPosition_apply]
  let e := A.nativeCharts c s i
  have ht := nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s z.property
  have hWz := (A.native_coordinate_smooth c s W hW i).contDiffAt (e.open_target.mem_nhds ht)
  have hVz := (A.native_coordinate_smooth c s V hV i).contDiffAt (e.open_target.mem_nhds ht)
  exact iteratedFDeriv_add_apply (hWz.of_le (by simp)) (hVz.of_le (by simp))

private theorem dist_jet_add {V : Type*} [SeminormedAddCommGroup V] (p q : V) :
    dist (p+q) p = ‖q‖ := by rw [dist_eq_norm,add_sub_cancel_left]

/-- The unweighted low distance of an installation is exactly the low norm of
the increment. The source and destination positions may be stored separately. -/
theorem dist_lowPosition_update (W W' V : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W)
    (hW' : ContMDiff IM 𝓘(ℝ,F) ∞ W') (hV : ContMDiff IM 𝓘(ℝ,F) ∞ V) (hstep : W' = W + V) :
    dist (A.lowPosition c s W hW) (A.lowPosition c s W' hW') = ‖A.lowPosition c s V hV‖ := by
  subst W'
  rw [dist_comm,A.lowPosition_add c s W V hW hV]
  exact dist_jet_add (A.lowPosition c s W hW) (A.lowPosition c s V hV)

/-- The two actual outputs of the finite correction pay the movement in the
scheduler's distance. The undifferentiated `V` is priced separately, while
positive orders are unweighted using the actual outgoing width. -/
theorem lowPosition_move_of_velocity (W W' V : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W)
    (hW' : ContMDiff IM 𝓘(ℝ,F) ∞ W') (hV : ContMDiff IM 𝓘(ℝ,F) ∞ V) (hstep : W' = W + V)
    (r : ℕ) {β h C : ℝ} (hβ0 : 0 ≤ β) (hβ : 2*β ≤ blockExponent r/4096)
    (hh : 0 < h) (hh1 : h ≤ 1) (hC : 0 ≤ C)
    (value : ∀ x, ‖V x‖ ≤ C*h^(2/5 : ℝ))
    (velocity : ∀ i, ∀ z ∈ A.observationSet c s i,
      ∀ j ≤ Checks.outputGrade (blockExponent (r+1))+2,
        (h^(blockExponent r+2*β))^j *
          ‖iteratedFDeriv ℝ j (fderiv ℝ (V ∘ (A.nativeCharts c s i).symm)) z‖ ≤ C*h^(2/5 : ℝ)) :
    dist (A.lowPosition c s W hW) (A.lowPosition c s W' hW') ≤ C*h^(1/3 : ℝ) := by
  rw [A.dist_lowPosition_update c s W W' V hW hW' hV hstep]
  apply (A.lowPosition_norm_le_iff c s V hV (mul_nonneg hC (Real.rpow_nonneg hh.le _))).mpr
  intro i k hk z hz
  have hthree : 3 ≤ Checks.observedGrade (blockExponent r) := by
    first | exact le_max_left _ _ | exact le_max_right _ _ | simp [Checks.observedGrade]
  exact native_placement_of_finite_velocity (V ∘ (A.nativeCharts c s i).symm) z r
    hβ0 hβ hh hh1 hC (value _) (velocity i z hz) k (hk.trans hthree)

/-- The concrete state map into the scheduler's metric space. Positions can
be fields of any larger finite state containing the input and return data. -/
def stateLowPosition {S : Type*} (W : S → M → F)
    (hW : ∀ x, ContMDiff IM 𝓘(ℝ,F) ∞ (W x)) : S → A.JetSpace c s 0 3 F :=
  fun x => A.lowPosition c s (W x) (hW x)

/-- Produce the full `PricedBlockStep` from its raw/standardized operation,
amplitude recurrence, installed-map identity, and finite velocity estimates.
There is no incoming low-distance or scalar movement hypothesis. -/
theorem pricedBlockStep_of_finite_velocity {S : Type*} (raw : ℕ → S → S → Prop)
    (standard : ℕ → S → Prop) (amplitude : S → ℝ) (W : S → M → F)
    (hW : ∀ x, ContMDiff IM 𝓘(ℝ,F) ∞ (W x)) (C : ℕ → ℝ) (r : ℕ) (x y : S)
    (hraw : raw r x y) (hx : standard r x) (hy : standard r y)
    (hnext : amplitude y = amplitude x ^ (65/32 : ℝ))
    (V : M → F) (hV : ContMDiff IM 𝓘(ℝ,F) ∞ V) (hstep : W y = W x + V)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : 2*β ≤ blockExponent r/4096)
    (hh : 0 < amplitude x) (hh1 : amplitude x ≤ 1) (hC : 0 ≤ C r)
    (value : ∀ p, ‖V p‖ ≤ C r * amplitude x ^ (2/5 : ℝ))
    (velocity : ∀ i, ∀ z ∈ A.observationSet c s i,
      ∀ j ≤ Checks.outputGrade (blockExponent (r+1))+2,
        (amplitude x ^ (blockExponent r+2*β))^j *
          ‖iteratedFDeriv ℝ j (fderiv ℝ (V ∘ (A.nativeCharts c s i).symm)) z‖ ≤
            C r * amplitude x ^ (2/5 : ℝ)) :
    PricedBlockStep raw standard amplitude (A.stateLowPosition c s W hW) C r x y :=
  ⟨hraw,hx,hy,hnext,A.lowPosition_move_of_velocity c s (W x) (W y) V (hW x) (hW y) hV hstep
    r hβ0 hβ hh hh1 hC value velocity⟩

/-- The true coordinate norm of the smoothed placement uses the same low
constant for every moment order, after all charts have been recentered. -/
theorem exists_lowPosition_smoothing_bound [CompleteSpace F] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius →
      ∀ (W : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W),
        ‖A.lowPosition c s (A.smoothMap c s m b W) (A.smoothMap_contMDiff c s m b hW)‖ ≤
          C * ‖A.lowPosition c s W hW‖ := by
  obtain ⟨C,hC,hbound⟩ := A.exists_smoothMap_C3_bound (V := F)
  refine ⟨C,hC,?_⟩
  intro c s hs m b hb hbτ W hW
  let T := A.lowPosition c s W hW
  have hsource := (A.lowPosition_norm_le_iff c s W hW (norm_nonneg T)).mp (le_refl ‖T‖)
  apply (A.lowPosition_norm_le_iff c s _ _ (mul_nonneg hC.le (norm_nonneg T))).mpr
  intro i j hj z hz
  exact hbound c s hs m b hb hbτ W hW ‖T‖ (norm_nonneg T)
    (fun l k hk w hw => hsource l k hk w (A.native_window_subset_cutoff c s hs l (subset_closure hw))) i z hz j hj

/-- One positive position radius keeps both placements in a prescribed low
neighbourhood. It is booked before the scales, widths, inputs, or kernel order. -/
theorem exists_common_lowPosition_radius [CompleteSpace F] {target : ℝ} (ht : 0 < target) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius →
      ∀ (W : M → F) (hW : ContMDiff IM 𝓘(ℝ,F) ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
        ‖A.lowPosition c s W hW‖ < target ∧
        ‖A.lowPosition c s (A.smoothMap c s m b W) (A.smoothMap_contMDiff c s m b hW)‖ < target := by
  obtain ⟨C,hC,hbound⟩ := A.exists_lowPosition_smoothing_bound (F := F)
  let ρ := min 1 (min (target/2) ((target/2)/C))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min (half_pos ht) (div_pos (half_pos ht) hC))
  have hd : ρ ≤ target/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hscaled : ρ ≤ (target/2)/C := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,hρ,min_le_left _ _,?_⟩
  intro c s hs m b hb hbτ W hW hw
  exact ⟨(hw.trans hd).trans_lt (half_lt_self ht),
    (hbound c s hs m b hb hbτ W hW).trans_lt (lt_of_le_of_lt
      (by simpa only [mul_comm C] using (le_div_iff₀ hC).mp (hw.trans hscaled)) (half_lt_self ht))⟩

/-- The reference for displacement histories is the zero element of the genuine
product space. The constant zero field has vanishing jets in every component. -/
theorem lowPosition_zero (hzero : ContMDiff IM 𝓘(ℝ,F) ∞ (0 : M → F)) :
    A.lowPosition c s 0 hzero = 0 := by
  funext i k
  apply BoundedContinuousFunction.ext
  intro z
  change A.lowPosition c s 0 hzero i k z = 0
  rw [A.lowPosition_apply]
  change iteratedFDeriv ℝ k.val (fun _ : X ↦ (0 : F)) z.val = 0
  by_cases hk : k.val = 0
  · apply norm_eq_zero.mp
    rw [hk,norm_iteratedFDeriv_zero,norm_zero]
  · rw [iteratedFDeriv_const_of_ne hk (0 : F),Pi.zero_apply]

/-- Turn a raw finite history into a priced one, tracking positivity while it
is being constructed. The analytic return supplies velocity on the same
increment at each actual move. It need only apply to standardized states. -/
theorem continuing_priced_of_finite_velocity {S : Type*} (raw : ℕ → S → S → Prop)
    (standard : ℕ → S → Prop) (amplitude : S → ℝ) (W : S → M → F)
    (hW : ∀ x, ContMDiff IM 𝓘(ℝ,F) ∞ (W x)) (C : ℕ → ℝ) (r : ℕ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : 2*β ≤ blockExponent r/4096) (hC : 0 ≤ C r)
    (valid : ∀ x y, raw r x y → standard r x → 0 < amplitude x → amplitude x < 1 →
      standard r y ∧ amplitude y = amplitude x ^ (65/32 : ℝ) ∧
      ∃ (V : M → F), ContMDiff IM 𝓘(ℝ,F) ∞ V ∧ W y = W x + V ∧
        (∀ p, ‖V p‖ ≤ C r * amplitude x ^ (2/5 : ℝ)) ∧
        ∀ i, ∀ z ∈ A.observationSet c s i, ∀ j ≤ Checks.outputGrade (blockExponent (r+1))+2,
          (amplitude x ^ (blockExponent r+2*β))^j *
            ‖iteratedFDeriv ℝ j (fderiv ℝ (V ∘ (A.nativeCharts c s i).symm)) z‖ ≤ C r * amplitude x ^ (2/5 : ℝ))
    (test : S → Prop) (start : S) (hclass : standard r start) (hp : 0 < amplitude start)
    (hsmall : amplitude start < 1) {N : ℕ} {x : S} (history : Checks.Continuing (raw r) test start N x) :
    Checks.Continuing (PricedBlockStep raw standard amplitude (A.stateLowPosition c s W hW) C r)
      test start N x ∧ standard r x ∧ 0 < amplitude x ∧ amplitude x < 1 := by
  induction history with
  | zero => exact ⟨.zero,hclass,hp,hsmall⟩
  | @next k x y prev step cont ih =>
    rcases ih with ⟨prev',hx,hpos,hlt⟩
    obtain ⟨hy,hnext,V,hV,hupdate,hvalue,hvel⟩ := valid x y step hx hpos hlt
    have priced := A.pricedBlockStep_of_finite_velocity c s raw standard amplitude W hW C r x y
      step hx hy hnext V hV hupdate hβ0 hβ hpos hlt.le hC hvalue hvel
    refine ⟨.next prev' priced cont,hy,?_,?_⟩
    · rw [hnext]
      exact Real.rpow_pos_of_pos hpos _
    · rw [hnext]
      exact Real.rpow_lt_one hpos.le hlt (by norm_num)

/-- Elect a true low radius and reduce the analytic amplitude thresholds once.
Every reached state has the strict low reserve. Its actual filtered and
unfiltered placements meet the requested low bound together. -/
theorem exists_paid_lowPosition_guard [CompleteSpace F] {S : Type*}
    {target : ℝ} (ht : 0 < target) (C analytic : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hanalytic : ∀ r, 0 < analytic r) :
    ∃ (ρ : ℝ) (threshold : ℕ → ℝ), 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ r, 0 < threshold r ∧ threshold r < 1 ∧ threshold r ≤ analytic r) ∧
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (raw : ℕ → S → S → Prop) (standard : ℕ → S → Prop) (amplitude : S → ℝ)
        (W : S → M → F) (hW : ∀ x, ContMDiff IM 𝓘(ℝ,F) ∞ (W x)),
      let low := A.stateLowPosition c s W hW
      ∀ (r : ℕ) (test : S → Prop) (start : S), BlockEntrance standard amplitude low 0 threshold ρ r start →
      ∀ (N : ℕ) (x : S), Checks.Continuing (PricedBlockStep raw standard amplitude low C r) test start N x →
        standard r x ∧ 0 < amplitude x ∧ amplitude x < 1 ∧ amplitude x ≤ threshold r ∧
        ‖low x‖ < ρ/4 ∧ ‖low x‖ < target ∧ ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius →
          ‖A.lowPosition c s (A.smoothMap c s m b (W x)) (A.smoothMap_contMDiff c s m b (hW x))‖ < target := by
  obtain ⟨ρ,hρ,hρ1,hguard⟩ := A.exists_common_lowPosition_radius (F := F) ht
  obtain ⟨threshold,hth,paid⟩ := exists_paid_block_thresholds C analytic hρ hanalytic
  refine ⟨ρ,threshold,hρ,hρ1,hth,?_⟩
  intro c s hs raw standard amplitude W hW low r test start entrance N x history
  obtain ⟨hclass,hpos,hlt,hsmall,_,hreserve⟩ := continuing_inside_paid_neighbourhood
    raw standard amplitude low C threshold 0 hρ hC paid r test start entrance history
  have hnorm : ‖low x‖ < ρ/4 := (dist_zero_left (low x)) ▸ hreserve
  have hnear : ‖low x‖ ≤ ρ := hnorm.le.trans (by linarith)
  have hb : 0 < A.radius/4 := div_pos A.radius_pos (by norm_num)
  have hwidth : 2*(A.radius/4) ≤ A.radius := by linarith [A.radius_pos]
  refine ⟨hclass,hpos,hlt,hsmall,hnorm,(hguard c s hs 0 _ hb hwidth (W x) (hW x) hnear).1,?_⟩
  intro m b hb' hbτ
  exact (hguard c s hs m b hb' hbτ (W x) (hW x) hnear).2

end CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas
end
