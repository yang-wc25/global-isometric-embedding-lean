import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A scaled lattice partition refining the original material partition.
Each one-dimensional cardinal function is a difference of translates of
one fixed smooth step. The tensor product therefore sums exactly to one
on each physical chart. The original atlas part confines each cell to
the original observation buffer. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
variable {«ι» M : Type*} {n : ℕ}
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,E n)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance pgcjDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pgcjDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance pgcjChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pgcjChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

/-- The right transition of a cell is precisely the left transition of
its right neighbor. The support stays a quarter unit inside the grid
window, including at the endpoints of the transition. -/
def gridCardinalLine (t : ℝ) : ℝ :=
  Real.smoothTransition (2*t+3/2)-Real.smoothTransition (2*t-1/2)

theorem gridCardinalLine_smooth : ContDiff ℝ ∞ gridCardinalLine :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem gridCardinalLine_nonneg (t : ℝ) : 0 ≤ gridCardinalLine t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem gridCardinalLine_off {t : ℝ} (far : 3/4 ≤ |t|) : gridCardinalLine t = 0 := by
  by_cases right : 0 ≤ t
  · rw [abs_of_nonneg right] at far
    simp only [gridCardinalLine,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*t+3/2),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*t-1/2),sub_self]
  · rw [abs_of_neg (lt_of_not_ge right)] at far
    simp only [gridCardinalLine,Real.smoothTransition.zero_of_nonpos (by linarith : 2*t+3/2 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : 2*t-1/2 ≤ 0),sub_self]

def gridCardinalAdjacent (x : ℝ) : Finset ℤ := {⌊x⌋,⌊x⌋+1}

theorem gridCardinalLine_partition (x : ℝ) :
    ∑ m ∈ gridCardinalAdjacent x, gridCardinalLine (x-(m:ℝ)) = 1 := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  have distinct : ⌊x⌋ ≠ ⌊x⌋+1 := by omega
  have join : 2*(x-((⌊x⌋:ℝ)+1))+3/2 = 2*(x-(⌊x⌋:ℝ))-1/2 := by ring
  simp only [gridCardinalAdjacent,Finset.sum_pair distinct,
    gridCardinalLine,Int.cast_add,Int.cast_one,join]
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*(x-(⌊x⌋:ℝ))+3/2),
    Real.smoothTransition.zero_of_nonpos (by linarith : 2*(x-((⌊x⌋:ℝ)+1))-1/2 ≤ 0)]
  ring

theorem gridCardinalLine_off_adjacent (x : ℝ) {m : ℤ} (miss : m ∉ gridCardinalAdjacent x) :
    gridCardinalLine (x-(m:ℝ)) = 0 := by
  have not₁ : m ≠ ⌊x⌋ := fun eq ↦ miss (by simp [gridCardinalAdjacent,eq])
  have not₂ : m ≠ ⌊x⌋+1 := fun eq ↦ miss (by simp [gridCardinalAdjacent,eq])
  have alternatives : m+1 ≤ ⌊x⌋ ∨ ⌊x⌋+2 ≤ m := by omega
  apply gridCardinalLine_off
  rcases alternatives with left | right
  · have bound : (m:ℝ)+1 ≤ (⌊x⌋:ℝ) := by exact_mod_cast left
    exact (show 3/4 ≤ x-(m:ℝ) by linarith [Int.floor_le x]).trans (le_abs_self _)
  · have bound : (⌊x⌋:ℝ)+2 ≤ (m:ℝ) := by exact_mod_cast right
    exact (show 3/4 ≤ -(x-(m:ℝ)) by linarith [Int.lt_floor_add_one x]).trans (neg_le_abs _)

def gridCardinalCube (z : X) : ℝ := ∏ j, gridCardinalLine (z j)

def gridIndexVector (m : Fin n → ℤ) : X := WithLp.toLp 2 (fun j ↦ (m j:ℝ))

def gridCardinalStencil (z : X) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun j ↦ gridCardinalAdjacent (z j))

theorem gridCardinalCube_smooth : ContDiff ℝ ∞ (gridCardinalCube (n := n)) := by
  apply contDiff_prod
  intro j _
  exact gridCardinalLine_smooth.comp (EuclideanSpace.proj j : X →L[ℝ] ℝ).contDiff

theorem gridCardinalCube_nonneg (z : X) : 0 ≤ gridCardinalCube z :=
  Finset.prod_nonneg fun _ _ ↦ gridCardinalLine_nonneg _

theorem gridCardinalCube_partition (z : X) :
    ∑ m ∈ gridCardinalStencil z, gridCardinalCube (z-gridIndexVector m) = 1 := by
  change ∑ m ∈ Fintype.piFinset (fun j ↦ gridCardinalAdjacent (z j)), ∏ j, gridCardinalLine (z j-(m j:ℝ)) = 1
  rw [← Finset.prod_univ_sum (f := fun j (a : ℤ) ↦ gridCardinalLine (z j-(a:ℝ)))]
  simp only [gridCardinalLine_partition,Finset.prod_const_one]

theorem gridCardinalCube_off_stencil (z : X) {m : Fin n → ℤ} (miss : m ∉ gridCardinalStencil z) :
    gridCardinalCube (z-gridIndexVector m) = 0 := by
  have bad : ¬ ∀ j, m j ∈ gridCardinalAdjacent (z j) := fun all ↦ miss (Fintype.mem_piFinset.mpr all)
  obtain ⟨j,hj⟩ := not_forall.mp bad
  exact Finset.prod_eq_zero (Finset.mem_univ j) (gridCardinalLine_off_adjacent (z j) hj)

theorem gridCardinalCube_coordinate {z : X} (hz : gridCardinalCube z ≠ 0) (j : Fin n) : |z j| < 3/4 := by
  by_contra! far
  exact hz (Finset.prod_eq_zero (Finset.mem_univ j) (gridCardinalLine_off far))

theorem gridCardinalCube_compact : HasCompactSupport (gridCardinalCube (n := n)) := by
  let B := Set.pi (Set.univ : Set (Fin n)) (fun _ ↦ Icc (-1:ℝ) 1)
  have cb : IsCompact B := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  let f : (Fin n → ℝ) → X := WithLp.toLp 2
  have compact : IsCompact (f '' B) := cb.image (PiLp.continuous_toLp 2 _)
  apply compact.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ compact.isClosed
  intro z hz
  refine ⟨fun j ↦ z j,?_,rfl⟩
  intro j _
  have b := abs_lt.mp (gridCardinalCube_coordinate hz j)
  constructor <;> linarith

/-- A finite bound for all derivatives of the fixed cardinal cube.
Numerical prices are independent of lattice translations and spacing. -/
theorem exists_gridCardinalCube_prices (n N : ℕ) :
    ∃ C : ℝ≥0, ∀ k ≤ N, ∀ z : E n, ‖iteratedFDeriv ℝ k gridCardinalCube z‖ ≤ (C:ℝ) := by
  obtain ⟨b,hb,jet⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    (gridCardinalCube_compact (n := n)) isOpen_univ (Set.subset_univ _) gridCardinalCube gridCardinalCube_smooth.contDiffOn
  let C := ∑ k ∈ Finset.range (N+1), b k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ hb k
  refine ⟨⟨C,hC⟩,?_⟩
  intro k hk z
  by_cases active : z ∈ tsupport (gridCardinalCube (n := n))
  · exact (jet k z active).trans (Finset.single_le_sum (fun l _ ↦ hb l) (by simpa using hk : k ∈ Finset.range (N+1)))
  · have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
    rw [eq.eq_of_nhds]
    cases k with
    | zero =>
      change ‖iteratedFDeriv ℝ 0 (0 : E n → ℝ) z‖ ≤ C
      simpa only [norm_iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using hC
    | succ k =>
      change ‖iteratedFDeriv ℝ (k+1) (fun _ : E n ↦ (0:ℝ)) z‖ ≤ C
      simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ), Pi.zero_apply, norm_zero] using hC

section Physical
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»]
variable (A : BufferedScalarAtlas «ι» n M) (baseOrigin : «ι» → E n) (s : {t : ℝ // 0 < t})
  (o : «ι» → E n) (b : {t : ℝ // 0 < t})
local notation "eᵢ" => A.nativeCharts baseOrigin s
local notation "a₀" => (fun i ↦ nativeChart (eᵢ i) (o i) b)

/-- One real mask, with the original fixed atlas part as its first
factor. Here b is the grid spacing in the native coordinates at s. -/
def physicalGridMask (p : «ι») (m : Fin n → ℤ) (x : M) : ℝ :=
  A.part p x * gridCardinalCube (nativeChart (eᵢ p) (nativeGridCenter (o p) b m) b x)

theorem physicalGridMask_eq (p : «ι») (m : Fin n → ℤ) (x : M) :
    physicalGridMask A baseOrigin s o b p m x =
      A.part p x*gridCardinalCube (a₀ p x-gridIndexVector m) := by
  unfold physicalGridMask
  apply congrArg (fun t ↦ A.part p x*gridCardinalCube t)
  ext j
  exact nativeGridChart_coord _ _ _ _ _ _

theorem physicalGridMask_smooth (p : «ι») (m : Fin n → ℤ) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (physicalGridMask A baseOrigin s o b p m) := by
  apply A.part.contMDiff_smul
  intro x hx
  apply gridCardinalCube_smooth.contMDiff.contMDiffAt.comp
  exact contMDiffAt_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart p) _ _) _ _) (A.subordinate p hx)

theorem physicalGridMask_tsupport (p : «ι») (m : Fin n → ℤ) :
    tsupport (physicalGridMask A baseOrigin s o b p m) ⊆ tsupport (A.part p) := by
  apply closure_mono
  intro x hx hz
  exact hx (by simp [physicalGridMask,hz])

theorem physicalGridMask_window (p : «ι») (m : Fin n → ℤ) :
    tsupport (physicalGridMask A baseOrigin s o b p m) ⊆
      nativeGridWindow (eᵢ p) (eᵢ p).source (o p) b m := by
  intro x hx
  let e := nativeChart (eᵢ p) (nativeGridCenter (o p) b m) b
  have inside := A.subordinate p (physicalGridMask_tsupport A baseOrigin s o b p m hx)
  refine ⟨inside,?_⟩
  intro j
  by_contra! bad
  have h : (3/4:ℝ) < |e x j| := by change 1 ≤ |e x j| at bad; linarith
  have cont : ContinuousAt (fun y ↦ |e y j|) x :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).continuousAt.comp (e.continuousAt inside)).abs
  have «near» : ∀ᶠ y in 𝓝 x, (3/4:ℝ) < |e y j| := cont (Ioi_mem_nhds h)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [«near»] with y hy
  have zero : gridCardinalCube (e y) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (gridCardinalLine_off hy.le)
  exact mul_eq_zero.mpr (Or.inr zero)

/-- The finite index truncation may depend on s, b and the origins.
The cardinal profile, the partition identity and all derivative
constants are independent of its size. -/
theorem exists_gridStencil_truncation [CompactSpace M] :
    ∃ box : Finset (Fin n → ℤ), ∀ p x, x ∈ tsupport (A.part p) → gridCardinalStencil (a₀ p x) ⊆ box := by
  classical
  have bounded (p : «ι») : ∃ R : ℝ, ∀ x ∈ tsupport (A.part p), ‖a₀ p x‖ ≤ R :=
    (isClosed_tsupport (A.part p)).isCompact.exists_bound_of_continuousOn
      ((a₀ p).continuousOn.mono (A.subordinate p))
  choose R bounds using bounded
  let C := ∑ p, max 0 (R p)
  obtain ⟨N,large⟩ := exists_nat_ge (C+2)
  let box := Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N:ℤ)) N)
  refine ⟨box,?_⟩
  intro p x hx m hm
  apply Fintype.mem_piFinset.mpr
  intro j
  let t := a₀ p x j
  have nt : |t| ≤ C := ((PiLp.norm_apply_le (a₀ p x) j).trans (bounds p x hx)).trans
    ((le_max_right _ _).trans (Finset.single_le_sum (fun i _ ↦ le_max_left (0:ℝ) (R i)) (Finset.mem_univ p)))
  have mem := Fintype.mem_piFinset.mp hm j
  change m j ∈ ({⌊t⌋,⌊t⌋+1} : Finset ℤ) at mem
  have low := (abs_le.mp nt).1
  have high := (abs_le.mp nt).2
  have floorLow : -(N:ℤ) ≤ ⌊t⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have floorHigh : ⌊t⌋+1 ≤ (N:ℤ) := by
    have real : (⌊t⌋:ℝ)+1 ≤ (N:ℝ) := by linarith [Int.floor_le t]
    exact_mod_cast real
  rw [Finset.mem_Icc]
  rcases Finset.mem_insert.mp mem with eq | eq
  · rw [eq]
    omega
  · rw [Finset.mem_singleton.mp eq]
    omega

/-- The finite product partition, including the case of no physical
points. Its members are exactly the fixed cardinal profile times the
original atlas part. -/
def physicalGridPartition (box : Finset (Fin n → ℤ))
    (enough : ∀ p x, x ∈ tsupport (A.part p) → gridCardinalStencil (a₀ p x) ⊆ box) :
    SmoothPartitionOfUnity (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) IM M univ := by
  classical
  let I := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  let f (a : I) : C^∞⟮IM,M;𝓘(ℝ,ℝ),ℝ⟯ :=
    ⟨physicalGridMask A baseOrigin s o b a.val.1 a.val.2,physicalGridMask_smooth A baseOrigin s o b _ _⟩
  have sum (x : M) : (∑ a : I, f a x) = 1 := by
    have one (p : «ι») : ∑ m ∈ box,physicalGridMask A baseOrigin s o b p m x = A.part p x := by
      simp_rw [physicalGridMask_eq,← Finset.mul_sum]
      by_cases active : A.part p x = 0
      · rw [active,zero_mul]
      · have stencil := enough p x (subset_tsupport _ active)
        have subset := Finset.sum_subset stencil (fun m _ h ↦ gridCardinalCube_off_stencil (a₀ p x) h)
        rw [← subset,gridCardinalCube_partition,mul_one]
    change (∑ a : I, (fun y : «ι» × (Fin n → ℤ) ↦ physicalGridMask A baseOrigin s o b y.1 y.2 x) a.val) = 1
    rw [Finset.sum_coe_sort (Finset.univ ×ˢ box) (fun y ↦ physicalGridMask A baseOrigin s o b y.1 y.2 x)]
    change (∑ a ∈ Finset.univ ×ˢ box, physicalGridMask A baseOrigin s o b a.1 a.2 x) = 1
    rw [Finset.sum_product]
    simp_rw [one]
    simpa only [finsum_eq_sum_of_fintype] using A.part.sum_eq_one (Set.mem_univ x)
  exact { toFun := f
          locallyFinite' := locallyFinite_of_finite _
          nonneg' := fun a x ↦ mul_nonneg (A.part.nonneg _ _) (gridCardinalCube_nonneg _)
          sum_eq_one' := fun x _ ↦ by simpa only [finsum_eq_sum_of_fintype] using sum x
          sum_le_one' := fun x ↦ by simpa only [finsum_eq_sum_of_fintype] using (sum x).le }

theorem physicalGridPartition_spec (box : Finset (Fin n → ℤ))
    (enough : ∀ p x, x ∈ tsupport (A.part p) → gridCardinalStencil (a₀ p x) ⊆ box) :
    let I := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let «π» := physicalGridPartition A baseOrigin s o b box enough
    (∀ a : I, ⇑(«π» a) = physicalGridMask A baseOrigin s o b a.val.1 a.val.2) ∧
      «π».IsSubordinate (fun a ↦ nativeGridWindow (eᵢ a.val.1) (eᵢ a.val.1).source (o a.val.1) b a.val.2) ∧
      (∀ x, («π».fintsupport x).card ≤ Fintype.card «ι»*2^n) ∧ ∀ a, tsupport («π» a) ⊆ tsupport (A.part a.val.1) := by
  intro I «π»
  have sub : «π».IsSubordinate (fun a ↦ nativeGridWindow (eᵢ a.val.1) (eᵢ a.val.1).source (o a.val.1) b a.val.2) :=
    fun a ↦ physicalGridMask_window A baseOrigin s o b _ _
  exact ⟨fun _ ↦ rfl,sub,nativeGrid_partition_overlap eᵢ (fun i ↦ (eᵢ i).source) o b I «π» sub,
    fun _ ↦ physicalGridMask_tsupport A baseOrigin s o b _ _⟩

end Physical

section Body
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [CompactSpace M] [T2Space M]
variable (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {t : ℝ // 0 < t})
  (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (i : «ι») (m : Fin n → ℤ)
local notation "e₀" => A.nativeCharts c s i
local notation "ρ₀" => physicalGridMask A c s o b i m

/-- The actual compact body in native source coordinates. -/
def physicalGridSourceBody : Set X := e₀ '' tsupport ρ₀

theorem physicalGridSourceBody_spec (hs : (s:ℝ) ≤ 1) :
    IsCompact (physicalGridSourceBody A c s o b i m) ∧
      physicalGridSourceBody A c s o b i m ⊆ A.observationSet c s i ∧
      physicalGridSourceBody A c s o b i m ⊆ (e₀).target := by
  have src := (physicalGridMask_tsupport A c s o b i m).trans (A.subordinate i)
  refine ⟨(isClosed_tsupport ρ₀).isCompact.image_of_continuousOn ((e₀).continuousOn.mono src),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply A.native_window_subset_cutoff c s hs i
    apply subset_closure
    exact Metric.mem_thickening_iff.mpr ⟨e₀ x,⟨x,physicalGridMask_tsupport A c s o b i m hx,rfl⟩,
      by simpa using A.radius_pos⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (e₀).map_source (src hx)

/-- Smooth global native representative. The underlying chart inverse
can have arbitrary values off its target. Zero extension records the
actual compact support while retaining every source-domain jet. -/
def nativeGridMaskExtension : X → ℝ := (e₀).target.indicator (ρ₀ ∘ ((e₀).symm : X → M))

theorem nativeGridMaskExtension_spec (hs : (s:ℝ) ≤ 1) :
    let f := nativeGridMaskExtension A c s o b i m
    let body := physicalGridSourceBody A c s o b i m
    tsupport f ⊆ body ∧ ContDiff ℝ ∞ f ∧
      ∀ z ∈ (e₀).target, f =ᶠ[𝓝 z] ρ₀ ∘ ((e₀).symm : X → M) := by
  classical
  intro f body
  have target := physicalGridSourceBody_spec A c s o b i m hs
  have onTarget (z : X) (hz : z ∈ (e₀).target) : f =ᶠ[𝓝 z] ρ₀ ∘ ((e₀).symm : X → M) := by
    filter_upwards [(e₀).open_target.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  have sub : tsupport f ⊆ body := by
    apply closure_minimal _ target.1.isClosed
    intro z hz
    by_cases h : z ∈ (e₀).target
    · exact ⟨(e₀).symm z,subset_tsupport _ (mem_support.mpr (by simpa only [mem_support,f,nativeGridMaskExtension,Set.indicator_of_mem h,Function.comp_apply] using hz)),(e₀).right_inv h⟩
    · exact (hz (Set.indicator_of_notMem h _)).elim
  refine ⟨sub,contDiff_iff_contDiffAt.mpr (fun z ↦ ?_),onTarget⟩
  by_cases h : z ∈ tsupport f
  · have hit := target.2.2 (sub h)
    have reg := ((physicalGridMask_smooth A c s o b i m).contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart i) _ _) hit)).contDiffAt
    exact reg.congr_of_eventuallyEq (onTarget z hit)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

/-- Selecting the compact physical mask body as the source samples
keeps every old observation table available. The original stage mask
vanishes off that body throughout any true chart domain. -/
theorem physicalGrid_mask_samples (hs : (s:ℝ) ≤ 1) {Ω : Set X} (chart : Ω ⊆ (e₀).target) :
    let f := ρ₀ ∘ ((e₀).symm : X → M)
    let body := physicalGridSourceBody A c s o b i m
    Ω ∩ tsupport f ⊆ body ∧ body ⊆ A.observationSet c s i ∧
      ∀ y ∈ Ω, y ∉ body → f y = 0 := by
  intro f body
  have known := nativeGridMaskExtension_spec A c s o b i m hs
  have inside : Ω ∩ tsupport f ⊆ body := by
    intro y hy
    apply known.1
    by_contra h
    have germ := (known.2.2 y (chart hy.1)).symm.trans (notMem_tsupport_iff_eventuallyEq.mp h)
    exact (notMem_tsupport_iff_eventuallyEq.mpr germ) hy.2
  exact ⟨inside,(physicalGridSourceBody_spec A c s o b i m hs).2.1,
    fun y hy off ↦ by by_contra nz; exact off (inside ⟨hy,subset_tsupport _ nz⟩)⟩

end Body

section Prices
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [DecidableEq «ι»]

/-- Derivatives of the affine grid read cancel their spacing to the
original fixed-cube derivatives, including the zeroth derivative. -/
theorem gridCardinalCube_scaled_jet (N : ℕ) (C : ℝ≥0)
    (price : ∀ k ≤ N, ∀ y : X, ‖iteratedFDeriv ℝ k gridCardinalCube y‖ ≤ (C:ℝ))
    (b : {t : ℝ // 0 < t}) (x₀ : X) (O Z : Set X) :
    ForcingJet N b O Z (fun y ↦ gridCardinalCube (x₀+(b:ℝ)⁻¹ • y)) C := by
  have smooth : ContDiff ℝ ∞ (fun y : X ↦ gridCardinalCube (x₀+(b:ℝ)⁻¹ • y)) :=
    gridCardinalCube_smooth.comp (contDiff_const.add (contDiff_id.const_smul _))
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),C.2,?_⟩
  intro k hk y _
  rw [GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling gridCardinalCube x₀ b.property.ne' k y,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr b.property.le) _)]
  calc
    _ = ‖iteratedFDeriv ℝ k gridCardinalCube (x₀+(b:ℝ)⁻¹ • y)‖ := by
      rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ b.property.ne',one_pow,one_mul]
    _ ≤ _ := price k hk _

/-- One coefficient for every physical origin, native scale, grid spacing
and lattice translate. A wavelength larger than the grid spacing pays
the explicit Nth power of their ratio. -/
theorem exists_physicalGridMask_prices (A : BufferedScalarAtlas «ι» n M) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (c : «ι» → E n) (s : {t : ℝ // 0 < t}), (s:ℝ) ≤ 1 →
      ∀ (o : «ι» → E n) (b : {t : ℝ // 0 < t}), (b:ℝ) ≤ 1 → ∀ (ell : {t : ℝ // 0 < t})
        (i : «ι») (m : Fin n → ℤ) (Ω Z : Set X), IsOpen Ω → Ω ⊆ (A.nativeCharts c s i).target →
        Z ⊆ Ω → Z ⊆ A.observationSet c s i →
      ForcingJet N ell Ω Z ((physicalGridMask A c s o b i m) ∘ ((A.nativeCharts c s i).symm : X → M))
        ((max 1 ((ell:ℝ)/(b:ℝ)))^N*(C:ℝ)) := by
  obtain ⟨P,T,hP,_hT,atlas⟩ := A.exists_native_observation_prices N
  obtain ⟨C,hC⟩ := exists_gridCardinalCube_prices n N
  let pNN : ℝ≥0 := ⟨P,hP⟩
  let total : ℝ≥0 := (2:ℝ≥0)^N*pNN*C
  refine ⟨total,?_⟩
  intro c s hs o b hb ell i m Ω Z openΩ target incl obs
  let e := A.nativeCharts c s i
  let part := (A.part i) ∘ (e.symm : X → M)
  let x₀ := -((b:ℝ)⁻¹ • nativeGridCenter (o i) b m)
  let cube := fun y : X ↦ gridCardinalCube (x₀+(b:ℝ)⁻¹ • y)
  have smooth : ContDiffOn ℝ ∞ part Ω := by
    intro y hy
    exact (((A.part i).contMDiff.contMDiffAt.comp y
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart i) _ _)
        (target hy))).contDiffAt).contDiffWithinAt
  have partJet : ForcingJet N b Ω Z part P := by
    refine ⟨smooth,smooth.of_le (by simp),hP,?_⟩
    intro k hk y hy
    have rate : ‖iteratedFDeriv ℝ k part y‖ ≤ P := by
      by_cases present : i ∈ A.part.fintsupport (e.symm y)
      · exact (atlas c s hs i y (obs hy) i present).1 k hk
      · have absent : e.symm y ∉ tsupport (A.part i) :=
          fun mem ↦ present ((A.part.mem_fintsupport_iff _ _).mpr mem)
        have dead := (notMem_tsupport_iff_eventuallyEq.mp absent).comp_tendsto
          (e.continuousAt_symm (target (incl hy)))
        have zero : part =ᶠ[𝓝 y] (fun _ : X ↦ (0:ℝ)) := dead
        rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
        cases k with
        | zero => simpa using hP
        | succ k => simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ),Pi.zero_apply,norm_zero] using hP
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.property.le hb)).trans rate
  have cubeJet : ForcingJet N b Ω Z cube C := gridCardinalCube_scaled_jet N C hC b x₀ Ω Z
  have combine := ForcingJet.product openΩ incl partJet cubeJet
  have identity : EqOn ((physicalGridMask A c s o b i m) ∘ (e.symm : X → M)) (fun y ↦ part y • cube y) Ω := by
    intro y hy
    change A.part i (e.symm y)*gridCardinalCube ((b:ℝ)⁻¹ • (e (e.symm y)-nativeGridCenter (o i) b m)) = _
    rw [e.right_inv (target hy),smul_sub]
    congr 1
    change gridCardinalCube _ = gridCardinalCube _
    congr 1
    dsimp [x₀]
    abel
  have maskJet := ForcingJet.congr openΩ incl combine identity
  change ForcingJet N ell Ω Z _ ((max 1 ((ell:ℝ)/(b:ℝ)))^N*(total:ℝ))
  have moved := maskJet.change_width (v := ell) le_rfl (Subset.rfl : Ω ⊆ Ω) (Subset.rfl : Z ⊆ Z)
  have htot : (total : ℝ) = (2 : ℝ) ^ N * P * (C : ℝ) := by
    dsimp only [total]
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow]
    simp only [NNReal.coe_ofNat, pNN]
    rfl
  rw [htot]
  exact moved

end Prices

section PhysicalSpacing
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [DecidableEq «ι»]
variable {A : BufferedScalarAtlas «ι» n M} {c : «ι» → E n} {s : {t : ℝ // 0 < t}} {hs : (s:ℝ) ≤ 1}
  {B : ℕ → TransferBlock}
  {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → E (criticalDim n)} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}

/-- The same grid spacing works on every material word. The inherited
physical width and the calibrated determinant floor fix it before
reading any of the coarse/fine labels or local shape determinants. -/
def physicalGridSpacing (amp incoming ε loss κ : ℝ) : ℝ :=
  κ*(incoming*amp^ε)*amp^loss

/-- One amplitude threshold buys the small fixed geometric fraction of
the common native grid. Within that cap no h-loss is needed in the mask
price. The grid also fits the height proportional to each true
determinant, with exactly its measured constant. -/
theorem PhysicalIterationStandard.grid_spacing (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (exp : (B r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r)
    (κ : {t : ℝ // 0 < t}) (κ1 : (κ:ℝ) ≤ 1)
    (cap : p.amplitude ≤ physicalFeedbackEntryCap r (κ:ℝ)⁻¹ 1) :
    let h := p.amplitude
    let base := p.width*h^(B r).ε
    let spacing := physicalGridSpacing h p.width (B r).ε P.detLoss κ
    0 < spacing ∧ spacing ≤ 1 ∧
      (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*P.β → Real.sqrt (h^x) ≤ spacing) ∧
      ∀ C Δ : ℝ, h^P.detLoss ≤ C*Δ → spacing ≤ (κ:ℝ)*base*(C*Δ) := by
  intro h base spacing
  have hD : 0 < h^P.detLoss := Real.rpow_pos_of_pos p.positive _
  have hb : 0 < base := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hε : 0 ≤ (B r).ε := by rw [exp]; exact div_nonneg (blockExponent_pos r).le (by norm_num)
  have b1 : base ≤ 1 := mul_le_one₀ p.width_le_one (Real.rpow_nonneg p.positive.le _)
    (Real.rpow_le_one p.positive.le p.small.le hε)
  have nonneg : 0 ≤ P.detLoss := add_nonneg P.eta_pos.le (mul_nonneg (by positivity) P.beta_pos.le)
  have small := Real.rpow_le_one p.positive.le p.small.le nonneg
  have gain := ((physicalFeedbackEntryCap_spec (r := r) (inv_pos.mpr κ.property) (le_refl (1:ℝ))).2.2
    h p.positive cap).2
  have fraction : h^(physicalFeedbackGain r) ≤ (κ:ℝ) := by
    have step := mul_le_mul_of_nonneg_left gain κ.property.le
    simpa only [← mul_assoc,mul_inv_cancel₀ κ.property.ne',one_mul,mul_one] using step
  refine ⟨mul_pos (mul_pos κ.property hb) hD,
    mul_le_one₀ (mul_le_one₀ κ1 hb.le b1) hD.le small,?_,
    fun C Δ floor ↦ mul_le_mul_of_nonneg_left floor (mul_nonneg κ.property.le hb.le)⟩
  intro x kind
  have reserve : p.amplitude ^ P.detLoss ≤ (1 : ℝ) * h ^ P.detLoss := by
    exact le_of_eq (one_mul _).symm
  have windows := PhysicalIterationStandard.feedback_windows std exp P
    (C := 1) (Δ := h ^ P.detLoss) (x := x) zero_lt_one reserve kind
  have ratio : Real.sqrt (h^x) / (base * h^P.detLoss) ≤ h^(physicalFeedbackGain r) := by
    exact (windows.2.2.2.2.2.2.2.1).trans_eq (one_mul _)
  exact ((div_le_iff₀ (mul_pos hb hD)).mp (ratio.trans fraction)).trans_eq
    (mul_assoc (κ : ℝ) base (h ^ P.detLoss)).symm

/-- Preselect the true partition's coefficient and a positive amplitude cap
before any origins, mesh or mask are supplied. The physical grid spacing
costs zero loss coefficient, including at the highest mixed source order. -/
theorem exists_prepaid_physicalGridCutoffs (A : BufferedScalarAtlas «ι» n M) (N r : ℕ) (κ : {t : ℝ // 0 < t}) :
    ∃ C : ℝ≥0, 0 < physicalFeedbackEntryCap r (κ:ℝ)⁻¹ 1 ∧ physicalFeedbackEntryCap r (κ:ℝ)⁻¹ 1 < 1 ∧
      ∀ (c : «ι» → E n) (s : {t : ℝ // 0 < t}), (s:ℝ) ≤ 1 →
      ∀ (o : «ι» → E n) (b : {t : ℝ // 0 < t}), (b:ℝ) ≤ 1 → ∀ (ell : {t : ℝ // 0 < t}), (ell:ℝ) ≤ b →
      ∀ (i : «ι») (m : Fin n → ℤ) (Ω Z : Set X), IsOpen Ω → Ω ⊆ (A.nativeCharts c s i).target → Z ⊆ Ω →
        Z ⊆ A.observationSet c s i → ∀ h δ τ : ℝ,
      ForcingJet N ell Ω Z ((physicalGridMask A c s o b i m) ∘ ((A.nativeCharts c s i).symm : X → M)) C ∧
        (ForcingSeedRate.fixed C).Pays h δ τ 0 (C:ℝ) := by
  obtain ⟨C,buy⟩ := exists_physicalGridMask_prices A N
  have threshold := physicalFeedbackEntryCap_spec (r := r) (inv_pos.mpr κ.property) (le_refl (1:ℝ))
  refine ⟨C,threshold.1,threshold.2.1,?_⟩
  intro c s hs o b hb ell fit i m Ω Z openΩ inside sample obs h δ τ
  have ratio := (div_le_one b.property).mpr fit
  exact ⟨by simpa only [max_eq_left ratio,one_pow,one_mul] using buy c s hs o b hb ell i m Ω Z openΩ inside sample obs,
    ForcingSeedRate.fixed_pays C.2 le_rfl⟩

end PhysicalSpacing

section Elected
variable [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [DecidableEq «ι»]
  [CompactSpace M] [T2Space M]

/-- Elect the fixed derivative coefficient first, then the finite native
partition for the selected spatial scale. The overlap, the compact
source sampling set and all cutoff jets read this same partition. -/
theorem exists_actual_prepaid_native_grid (A : BufferedScalarAtlas «ι» n M) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (c : «ι» → E n) (s : {t : ℝ // 0 < t}), (s:ℝ) ≤ 1 →
    ∀ (o : «ι» → E n) (b : {t : ℝ // 0 < t}), (b:ℝ) ≤ 1 →
    ∃ I : Finset («ι» × (Fin n → ℤ)), ∃ «π» : SmoothPartitionOfUnity I IM M univ,
    let e := A.nativeCharts c s
    «π».IsSubordinate (fun a ↦ nativeGridWindow (e a.val.1) (e a.val.1).source (o a.val.1) b a.val.2) ∧
    (∀ x, («π».fintsupport x).card ≤ Fintype.card «ι»*2^n) ∧ ∀ a : I,
    let i := a.val.1
    let body := e i '' tsupport («π» a)
    let mask := («π» a) ∘ ((e i).symm : X → M)
    tsupport («π» a) ⊆ tsupport (A.part i) ∧ IsCompact body ∧
    body ⊆ A.observationSet c s i ∧ (e i).target ∩ tsupport mask ⊆ body ∧
    ∀ (ell : {t : ℝ // 0 < t}), (ell:ℝ) ≤ b → ∀ (Ω Z : Set X), IsOpen Ω → Ω ⊆ (e i).target →
      Z ⊆ Ω → Z ⊆ A.observationSet c s i → ForcingJet N ell Ω Z mask C := by
  obtain ⟨C,price⟩ := exists_physicalGridMask_prices A N
  refine ⟨C,?_⟩
  intro c s hs o b hb
  obtain ⟨box,enough⟩ := exists_gridStencil_truncation A c s o b
  let I := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  let «π» := physicalGridPartition A c s o b box enough
  have partition := physicalGridPartition_spec A c s o b box enough
  refine ⟨I,«π»,partition.2.1,partition.2.2.1,?_⟩
  intro a i body mask
  have chosen := physicalGridSourceBody_spec A c s o b i a.val.2 hs
  have carrying := physicalGrid_mask_samples A c s o b i a.val.2 hs (Ω := (A.nativeCharts c s i).target) Subset.rfl
  refine ⟨partition.2.2.2 a,chosen.1,chosen.2.1,carrying.1,?_⟩
  intro ell fit Ω Z openΩ target sample observed
  have hmask : mask = physicalGridMask A c s o b i a.val.2 ∘ ((A.nativeCharts c s i).symm : X → M) :=
    funext fun y ↦ congrFun (partition.1 a) _
  rw [hmask]
  simpa only [max_eq_left ((div_le_one b.property).mpr fit),one_pow,one_mul] using
    price c s hs o b hb ell i a.val.2 Ω Z openΩ target sample observed

end Elected

#print axioms exists_actual_prepaid_native_grid
#print axioms physicalGridPartition_spec
#print axioms exists_gridStencil_truncation
#print axioms exists_physicalGridMask_prices
#print axioms physicalGrid_mask_samples
#print axioms PhysicalIterationStandard.grid_spacing
#print axioms exists_prepaid_physicalGridCutoffs
end CriticalEmbedding.Convergence
end
