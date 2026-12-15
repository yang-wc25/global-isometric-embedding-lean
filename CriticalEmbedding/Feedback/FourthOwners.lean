import CriticalEmbedding.Feedback.FourthSecondaryModes
import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Convergence.PhysicalCarrierGeometry

/-! Reindex only the fourth-stage masks, not the three supplied fields.
The new owner partition and all its prices live before the state. -/
noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Installation Installation.FiniteInstallationFamily Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {κ «ι» M A : Type*} {n m : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M

variable {ag : BufferedScalarAtlas «ι» n M} {collar₀ : PrefixChartCollars ag m} {P : A → Set M}

/-- A second partition subordinate to the *actual* eighth-rooms.
The observer cutoffs remain identical. -/
structure FourthOwners (C : FundedPolarChartCover ag collar₀ P) where
  part : SmoothPartitionOfUnity «ι» IM M univ
  source : part.IsSubordinate (fun i ↦ (ag.chart i).source)
  room : ∀ i x, x ∈ tsupport (part i) → ∃ a ∈ C.centers,
    C.chart a = i ∧ ag.chart i x ∈ Metric.ball (ag.chart i a) (C.radius a/8)
  width : Pos
  plateau : ∀ i x, x ∈ tsupport (part i) →
    EqOn (ag.cutoff i) (fun _ ↦ 1) (Metric.ball (ag.chart i x) width.val)

/-- Choose the fourth owner once from the funded rooms. No chart is
prescribed at an arbitrary point, and empty manifolds are permitted. -/
theorem fourthOwners_exist (C : FundedPolarChartCover ag collar₀ P) : Nonempty (FourthOwners C) := by
  classical
  let V (i : «ι») := {x : M | x ∈ (ag.chart i).source ∧ ∃ a ∈ C.centers,
    C.chart a = i ∧ ag.chart i x ∈ Metric.ball (ag.chart i a) (C.radius a/8)}
  have opened (i : «ι») : IsOpen (V i) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨src,a,ha,eq,room⟩
    filter_upwards [(ag.chart i).open_source.mem_nhds src,
      ((ag.chart i).continuousAt src).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds room)]
      with z hz hz'
    exact ⟨hz,a,ha,eq,hz'⟩
  have cover : univ ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨a,ha,src,room⟩ := C.covers x
    exact mem_iUnion.mpr ⟨C.chart a,src,a,ha,rfl,room⟩
  obtain ⟨p,sub⟩ := exists_chart_partition (E := X) V opened cover
  have each : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ a : ↥C.centers, b < C.radius a.val/2 :=
    eventually_all.2 (fun a ↦ (eventually_lt_nhds (half_pos (C.positive a.val))).filter_mono nhdsWithin_le_nhds)
  have pos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨r,rp,small⟩ := (pos.and each).exists
  refine ⟨⟨p,fun i x hx ↦ (sub i hx).1,fun i x hx ↦ (sub i hx).2,⟨r,rp⟩,?_⟩⟩
  intro i x hx y hy
  obtain ⟨a,ha,eq,room⟩ := (sub i hx).2
  subst i
  refine (C.supported a y ?_).2.1
  apply Metric.mem_closedBall.mpr
  refine (dist_triangle y (ag.chart (C.chart a) x) (ag.chart (C.chart a) a)).trans ?_
  have lo : dist y (ag.chart (C.chart a) x) < r := Metric.mem_ball.mp hy
  have hi := Metric.mem_ball.mp room
  have u : r < C.radius a/2 := small ⟨a,ha⟩
  linarith only [lo,hi,u,C.positive a]

namespace FourthOwners
def atlas {C : FundedPolarChartCover ag collar₀ P} (p : FourthOwners C) : BufferedScalarAtlas «ι» n M := {
  ag with
    part := p.part
    subordinate := p.source
    radius := p.width.val
    radius_pos := p.width.property
    plateau := p.plateau }


/-- Spend the slack of the original affine-ball entitlement *before*
the state. This fits the entire old square-root grid and hence every
smaller common grid, including the one needed for the fresh letter. -/
theorem full_mesh (n : ℕ) (e : ℝ) (positive : 0 < e) (τ : Pos) :
    ∃ old : Pos, ∀ h : ℝ, 0 < h → h ≤ (old:ℝ) →
      ∀ b : Pos, (b:ℝ) ≤ Real.sqrt (h^e) →
        2*materialGridRadius n b ≤ (τ:ℝ)*Real.sqrt (h^(e-e/256)) := by
  let K := 2*(Real.sqrt (n:ℝ)+1)
  let gap := e/512
  have kp : 0 < K := by unfold K; positivity
  have gp : 0 < gap := by unfold gap; positivity
  let q := (τ:ℝ)/K
  have qp : 0 < q := div_pos τ.2 kp
  refine ⟨⟨q^gap⁻¹,Real.rpow_pos_of_pos qp _⟩,?_⟩
  intro h hp small b fit
  have little : h^gap ≤ q := by
    refine (Real.rpow_le_rpow hp.le small gp.le).trans_eq ?_
    change (q^gap⁻¹)^gap = q
    rw [←Real.rpow_mul qp.le,inv_mul_cancel₀ gp.ne',Real.rpow_one]
  have buy : K*h^gap ≤ (τ:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ kp).mp little
  have split : Real.sqrt (h^e) = h^gap * Real.sqrt (h^(e-e/256)) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,←Real.rpow_add hp]
    congr 1
    unfold gap
    ring
  calc
    _ = K*(b:ℝ) := by unfold K materialGridRadius; ring
    _ ≤ K*Real.sqrt (h^e) := mul_le_mul_of_nonneg_left fit kp.le
    _ = K*h^gap*Real.sqrt (h^(e-e/256)) := by rw [split]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right buy (Real.sqrt_nonneg _)

/-- The chart transition is Lipschitz on the entire compact overlap,
not just on convex patches. Extend on a buffer, then work on one
closed ball containing the overlap. No radius depends on the mesh. -/
private theorem priced_transition (a : BufferedScalarAtlas «ι» n M) (i j : «ι») :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ x ∈ a.observationBody i, x ∈ a.observationBody j →
      ∀ y ∈ a.observationBody i, y ∈ a.observationBody j →
        dist (a.chart j x) (a.chart j y) ≤ D₀ * dist (a.chart i x) (a.chart i y) := by
  let K := a.observationBody i ∩ a.observationBody j
  let e := a.chart i
  let f := a.chart j
  let O := e.target ∩ (e.symm : X → M) ⁻¹' f.source
  let F := (f : M → X) ∘ (e.symm : X → M)
  have op : IsOpen O := e.isOpen_inter_preimage_symm f.open_source
  have smooth : ContDiffOn ℝ ∞ F O := maximalTransition_contDiffOn (a.smoothChart j) (a.smoothChart i)
  have en (x : M) (hx : x ∈ K) : x ∈ e.source := a.observationBody_subset_source i hx.1
  have compact : IsCompact (e '' K) :=
    ((a.compact_observationBody i).inter_right (a.compact_observationBody j).isClosed).image_of_continuousOn
      (e.continuousOn.mono (fun x hx ↦ en x hx))
  have inside : e '' K ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨e.map_source (en x hx),?_⟩
    change e.symm (e x) ∈ f.source
    rw [e.left_inv (en x hx)]
    exact a.observationBody_subset_source j hx.2
  obtain ⟨χ,V,dχ,_,sub,_,_,within,unit⟩ := exists_buffer_cutoff compact op inside
  let G := fun z ↦ χ z • F z
  have smoothG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact dχ.contDiffAt.smul (smooth.contDiffAt (op.mem_nhds (sub hz)))
    · have hzero : G =ᶠ[𝓝 z] fun _ ↦ (0:X) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with x hx
        exact (congrArg (fun t : ℝ ↦ t • F x) (show χ x = 0 from hx)).trans (zero_smul ℝ _)
      exact (contDiffAt_const (c := (0:X))).congr_of_eventuallyEq hzero
  have equal (x : M) (hx : x ∈ K) : G (e x) = f x := by
    have hχ : χ (e x) = 1 := unit (within ⟨x,hx,rfl⟩)
    simp only [G,hχ,one_smul,F,Function.comp_apply,e.left_inv (en x hx)]
  obtain ⟨r,hr⟩ := compact.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  have ball (x : M) (hx : x ∈ K) : e x ∈ Metric.closedBall (0:X) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hr (e x) ⟨x,hx,rfl⟩
  have continuous : Continuous (fderiv ℝ G) := (smoothG.fderiv_right (m:=∞) (by simp)).continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:X) r).exists_bound_of_continuousOn continuous.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x hx vx y hy vy
  have convex : Convex ℝ (Metric.closedBall (0:X) r) := convex_closedBall _ _
  have sum := convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ show DifferentiableAt ℝ G z from smoothG.contDiffAt.differentiableAt (by simp)) (fun z hz ↦ (hB z hz).trans (le_max_left B 0))
    (ball y ⟨hy,vy⟩) (ball x ⟨hx,vx⟩)
  rw [equal x ⟨hx,vx⟩,equal y ⟨hy,vy⟩] at sum
  simpa only [dist_eq_norm] using sum

/-- A single constant for all charts and every common positive
native scale; the scale cancels, even if it is very small. -/
theorem native_diameter (a : BufferedScalarAtlas «ι» n M) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ c : «ι» → X, ∀ s : Pos, ∀ i j : «ι»,
      ∀ x ∈ a.observationBody i, x ∈ a.observationBody j →
      ∀ y ∈ a.observationBody i, y ∈ a.observationBody j →
        dist (a.nativeCharts c s j x) (a.nativeCharts c s j y) ≤
          D₀ * dist (a.nativeCharts c s i x) (a.nativeCharts c s i y) := by
  choose L₀ pos lip using priced_transition a
  let D₀ := ∑ i, ∑ j, L₀ i j
  have row (i : «ι») : 0 ≤ ∑ j, L₀ i j := Finset.sum_nonneg (fun j _ ↦ pos i j)
  refine ⟨D₀,Finset.sum_nonneg (fun i _ ↦ row i),?_⟩
  intro c s i j x hx vx y hy vy
  have le : L₀ i j ≤ D₀ :=
    (Finset.single_le_sum (f := L₀ i) (fun j _ ↦ pos i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, L₀ i j) (fun i _ ↦ row i) (Finset.mem_univ i))
  have scale (k : «ι») :
      dist (a.nativeCharts c s k x) (a.nativeCharts c s k y) =
        (s:ℝ)⁻¹ * dist (a.chart k x) (a.chart k y) := by
    change dist ((s:ℝ)⁻¹ • (a.chart k x-c k)) ((s:ℝ)⁻¹ • (a.chart k y-c k)) = _
    rw [dist_eq_norm, ← smul_sub,show (a.chart k x-c k)-(a.chart k y-c k) = a.chart k x-a.chart k y by abel,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr s.2.le),dist_eq_norm]
  rw [scale j,scale i,← mul_assoc,mul_comm D₀,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((lip i j x hx vx y hy vy).trans
    (mul_le_mul_of_nonneg_right le dist_nonneg)) (inv_nonneg.mpr s.2.le)

section Live
variable (L : MixedPhysicalSite κ «ι» n M)
variable {collar : PrefixChartCollars L.atlas m} {opens : A → Set M}
  {rooms : FundedPolarChartCover L.atlas collar opens} (p : FourthOwners rooms)

def site : MixedPhysicalSite κ «ι» n M := {
  L with
    atlas := p.atlas
    window := fun i ↦ tsupport (p.part i)
    closed := fun _ ↦ isClosed_tsupport _
    inside := fun j ↦ p.source j }

local notation "L₄" => site L p

/-- Only the witness of the same chart-covering proposition may
differ in the tensor reconstruction. There is no choice of a new
ambient field, of a phase, or of a preferred index for the given x. -/
theorem identical (U V Z : Weight) :
    (L₄).chart = L.chart ∧ (L₄).obs = L.obs ∧
    (L₄).forcing U V Z = L.forcing U V Z ∧
    mixedFourthZeroTensor L₄ U V Z = mixedFourthZeroTensor L U V Z := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem phases (phase : κ → M → ℝ) (wave : κ → ℝ) :
    (site L p).withMaterialPhases phase wave = site (L.withMaterialPhases phase wave) p := rfl

theorem uses (A₀ : Weight)
    (f : «ι» → X → X → X → ((κ →₀ ℤ) →₀ ℝ) × ((κ →₀ ℤ) →₀ ℝ)) :
    (site L p).uses A₀ f ↔ L.uses A₀ f := Iff.rfl

def primary {U : Weight} (cover : MixedPrimaryCover L U) :
    MixedPrimaryCover L₄ U where
  source := cover.source
  body := cover.body
  primary := cover.primary
  closed := cover.closed
  realBody := cover.realBody
  imagBody := cover.imagBody
  label := cover.label
  countRate := cover.countRate
  loss := cover.loss
  count := cover.count

theorem in_funded_room (o : «ι» → X) (b : Pos) (i : «ι») (k : Fin n → ℤ)
    (z : X) (hz : z ∈ physicalGridSourceBody p.atlas L.center L.scale o b i k) :
    z ∈ (L.chart i).target ∧ z ∈ L.obs i ∧
      ∃ a ∈ rooms.centers, rooms.chart a = i ∧
        L.center i + (L.scale:ℝ) • z ∈ Metric.ball (L.atlas.chart i a) (rooms.radius a/8) := by
  have hit := physicalGridSourceBody_spec p.atlas L.center L.scale o b i k L.smallScale
  refine ⟨hit.2.2 hz,hit.2.1 hz,?_⟩
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨a,ha,hi,tiny⟩ := p.room i x (physicalGridMask_tsupport p.atlas L.center L.scale o b i k hx)
  refine ⟨a,ha,hi,?_⟩
  change L.center i + (L.scale:ℝ) • ((L.scale:ℝ)⁻¹ • (L.atlas.chart i x-L.center i)) ∈ _
  rw [smul_smul,mul_inv_cancel₀ L.scale.property.ne',one_smul,add_comm,sub_add_cancel]
  exact tiny

/-- From the actual spot in any other source chart to the common
fourth cell. A line segment between observation points may leave
the overlap: use the buffered transition, never a derivative taken
on an unverified segment. -/
theorem live_diameter (o : «ι» → X) (b : Pos) (i : «ι») (k : Fin n → ℤ)
    (D₀ : ℝ) (pos : 0 ≤ D₀)
    (lip : ∀ i j : «ι», ∀ x ∈ L.atlas.observationBody i, x ∈ L.atlas.observationBody j →
      ∀ y ∈ L.atlas.observationBody i, y ∈ L.atlas.observationBody j →
        dist (L.chart j x) (L.chart j y) ≤ D₀*dist (L.chart i x) (L.chart i y))
    {Q : Type*} (mask : Q → M → ℝ) (owner : Q → «ι»)
    (spot : ∀ l, tsupport (mask l) ⊆ (L.chart (owner l)).symm '' L.obs (owner l)) :
    let B₀ := tsupport (physicalGridMask p.atlas L.center L.scale o b i k)
    ∀ l, ∀ x ∈ B₀, x ∈ tsupport (mask l) → ∀ y ∈ B₀, y ∈ tsupport (mask l) →
      dist (L.chart (owner l) x) (L.chart (owner l) y) ≤ D₀ * (2*materialGridRadius n b) := by
  intro B₀
  have strip (j : «ι») : (L.chart j).symm '' L.obs j ⊆ L.atlas.observationBody j := by
    rintro _ ⟨z,hz,rfl⟩
    change z ∈ tsupport (nativeOuterCutoff (L.atlas.cutoff j) (L.center j) L.scale) at hz
    rw [nativeOuterCutoff_tsupport] at hz
    exact ⟨L.center j+(L.scale:ℝ) • z,hz,rfl⟩
  have body (x : M) (hx : x ∈ B₀) :
      L.chart i x ∈ physicalGridSourceBody p.atlas L.center L.scale o b i k :=
    ⟨x,hx,rfl⟩
  have hit (x : M) (hx : x ∈ B₀) : x ∈ L.atlas.observationBody i := by
    have src := p.source i (physicalGridMask_tsupport p.atlas L.center L.scale o b i k hx)
    exact strip i ⟨L.chart i x,(in_funded_room L p o b i k _ (body x hx)).2.1,
      (L.chart i).left_inv src⟩
  intro l x hx vx y hy vy
  have r := physicalGridSourceBody_ball (site L p) o b i k
  have h₁ := Metric.mem_ball.mp (r (body x hx))
  have h₂ := Metric.mem_ball.mp (r (body y hy))
  rw [dist_comm] at h₂
  refine (lip i (owner l) x (hit x hx) (strip _ (spot l vx)) y (hit y hy) (strip _ (spot l vy))).trans ?_
  apply mul_le_mul_of_nonneg_left _ pos
  refine (dist_triangle (L.chart i x) (nativeGridCenter (o i) b k) (L.chart i y)).trans ?_
  rw [two_mul]
  exact add_le_add h₁.le h₂.le

/-- Both stages take one partition. The row read and the zero mode
use identical masks. All derivative tariffs are those of the newly
chosen partition, fixed without the observation point or amplitude.
An empty cell never acquires a fictitious normal-chart obligation. -/
theorem real_grid (U V Z W H : Weight) (cover : MixedPrimaryCover L U)
    (v₂ : V.hasLetterOrder 2) (w₂ : W.hasLetterOrder 2)
    (z₃ : Z.hasLetterOrder 3) (h₃ : H.hasLetterOrder 3)
    (o : «ι» → X) (b : Pos) (small : (b:ℝ) ≤ 1)
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (p.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box) :
    let G := secondary_grid L₄ U V Z W H (primary L p cover) v₂ w₂ z₃ h₃ o b box enough
    (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι»*2^n) ∧
    (∀ x, ∑ c, G.partition c x = 1) ∧
    ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
         let i := c.val.1
         let k := c.val.2
         ⇑(G.partition c) = physicalGridMask p.atlas L.center L.scale o b i k ∧
         G.origin c = i ∧ G.body c = physicalGridSourceBody p.atlas L.center L.scale o b i k ∧
         ∀ z ∈ G.body c, z ∈ (L.chart i).target ∧ z ∈ L.obs i ∧
         (∃ a ∈ rooms.centers, rooms.chart a = i ∧ L.center i+(L.scale:ℝ) • z ∈
           Metric.ball (L.atlas.chart i a) (rooms.radius a/8)) ∧
         ∀ (N : ℕ) (ell : Pos), (ell:ℝ) ≤ b → ∀ Ω : Set X, IsOpen Ω → Ω ⊆ (L.chart i).target →
           z ∈ Ω → ForcingJet N ell Ω {z} ((G.partition c) ∘ ((L.chart i).symm : X → M))
             (carrierObservationCutoffPrice p.atlas N) := by
  intro G
  have cuts := physicalGridPartition_spec p.atlas L.center L.scale o b box enough
  refine ⟨cuts.2.2.1,?_,?_⟩
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using G.partition.sum_eq_one (mem_univ x)
  intro c i k
  refine ⟨rfl,rfl,rfl,?_⟩
  intro z hz
  obtain ⟨src,observed,owner⟩ := in_funded_room L p o b i k z hz
  refine ⟨src,observed,owner,?_⟩
  intro N ell fit Ω op inside here
  exact (carrierObservationCutoffPrice_spec L₄ N o b small i k ell fit Ω op inside z here hz 0).1

/-- Enumerate exactly the nonempty cells. Every chosen center lies
inside its own charged support, not a displaced lattice center that
might be outside the funded cover. -/
theorem occupied (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ)) :
    let Ix := ↥((Finset.univ : Finset «ι») ×ˢ box)
    let body := fun c : Ix ↦ physicalGridSourceBody p.atlas L.center L.scale o b c.val.1 c.val.2
    ∃ count : ℕ, ∃ slot : Fin count ↪ Ix,
      (∀ c : Ix, (body c).Nonempty → ∃ a, slot a = c) ∧
      ∀ j, let i := (slot j).val.1
           ∃ z ∈ body (slot j), z ∈ (L.chart i).target ∧ z ∈ L.obs i ∧
             ∃ a ∈ rooms.centers, rooms.chart a = i ∧
               L.center i+(L.scale:ℝ) • z ∈ Metric.ball (L.atlas.chart i a) (rooms.radius a/8) := by
  classical
  intro Ix body
  let Live := {c : Ix // (body c).Nonempty}
  let e := Fintype.equivFin Live
  let slot : Fin (Fintype.card Live) ↪ Ix := {
    toFun := fun a ↦ (e.symm a).val
    inj' := fun _ _ h ↦ e.symm.injective (Subtype.ext h) }
  refine ⟨_,slot,?_,?_⟩
  · intro c ne
    exact ⟨e ⟨c,ne⟩,congrArg Subtype.val (e.symm_apply_apply ⟨c,ne⟩)⟩
  · intro j i
    obtain ⟨z,hz⟩ := (e.symm j).property
    exact ⟨z,hz,in_funded_room L p o b i (slot j).val.2 z hz⟩

/-- Injectivity is read from the *original* smoothing pair. The new
partition is for the fourth solve; the earlier installation is not
smoothed again with that partition. -/
theorem retained_immersion {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → E (criticalDim n)} {μ fee α ρ : ℝ} {r N : ℕ}
    {state : PhysicalIterationState (n:=n) (M:=M)} (pos : 0 < α)
    (actual : PhysicalCorrectionOrderAt L.atlas L.center L.scale B g F μ fee α ρ r N state)
    (base : let d := state.width * state.amplitude ^ (B r).ε
            let σ := (L.scale:ℝ) * μ
            let T := originalTransferDemand g (installedPosition F state.position σ) σ state.amplitude
            let A₀ := TransferAtlas.ofBufferedScalarAtlas L.atlas L.center L.scale L.smallScale
            let Q := smoothedCorrectionPair (B r).grade d A₀.part A₀.chart A₀.cutoff state.position T
            L.reference = installedPosition F Q.1 σ)
    (i : «ι») (z : X) (obs : z ∈ (L₄).obs i) :
    Injective (fderiv ℝ ((L₄).reference ∘ (((L₄).chart i).symm : X → M)) z) := by
  let d := state.width * state.amplitude ^ (B r).ε
  have hp : 0 < d := mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)
  have mapPrice := actual.carrier_map_prices L.smallScale pos i (L.obs i) (L.obs i)
    Subset.rfl Subset.rfl d hp.le le_rfl
  have inj : Injective (fderiv ℝ (L.G ∘ ((L.chart i).symm : X → M)) z) := by
    change Injective (fderiv ℝ (((L.scale:ℝ)⁻¹ • L.reference) ∘ ((L.chart i).symm : X → M)) z)
    dsimp only at base
    rw [base]
    exact mapPrice.2.1 z obs
  intro u v eq
  apply inj
  let R := L.reference ∘ ((L.chart i).symm : X → M)
  change fderiv ℝ R z u = fderiv ℝ R z v at eq
  change fderiv ℝ (fun y ↦ (L.scale:ℝ)⁻¹ • R y) z u =
    fderiv ℝ (fun y ↦ (L.scale:ℝ)⁻¹ • R y) z v
  rw [fderiv_const_smul_field]
  exact congrArg (fun a ↦ (L.scale:ℝ)⁻¹ • a) eq

end Live
end FourthOwners
end CriticalEmbedding.Convergence.FourthPolarization
