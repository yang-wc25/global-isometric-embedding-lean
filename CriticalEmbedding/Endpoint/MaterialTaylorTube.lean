import CriticalEmbedding.Endpoint.PhasePrincipalAssembly
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Compactness.Compact

/-!
# A common physical width for the material Taylor rows

The material source stores a representative at width zero, together
with a pointwise right germ of an actual physical expression. Replacing
that representative on the positive half-line gives pointwise equality
with the physical expression there and preserves all coefficients at
zero. Joint continuity of the extended derivatives is a separate
geometric condition. It permits a single tube and price over a compact
class, including all prescribed native observation rows.
-/

noncomputable section

local instance (priority := 2000) materialTaylorStrongDualNorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (StrongDual ℝ V) := ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2000) materialTaylorDualOperatorNorm
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (StrongDual ℝ V →L[ℝ] StrongDual ℝ V) :=
  ContinuousLinearMap.toNormedAddCommGroup

open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators Classical

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1

section UniformWidth

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]

/-- Uniform positive radius over a compact section, retaining an open
buffer in the parameter variable as well. The track need only be
jointly continuous at the zero section. -/
theorem exists_material_track_tube (K : Set P) (hK : IsCompact K) (U : Set Z) (hU : IsOpen U)
    (track : ℝ × P → Z) (reg : ∀ p ∈ K, ContinuousAt track (0,p)) (inside : ∀ p ∈ K, track (0,p) ∈ U) :
    ∃ r > 0, ∃ V : Set P, IsOpen V ∧ K ⊆ V ∧
      ∀ t : ℝ, |t| ≤ r → ∀ p ∈ V, track (t,p) ∈ U := by
  let A := interior (track ⁻¹' U)
  have zero : ({0} : Set ℝ) ×ˢ K ⊆ A := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    obtain rfl : t = 0 := ht
    exact mem_interior_iff_mem_nhds.mpr ((reg p hp) (hU.mem_nhds (inside p hp)))
  obtain ⟨I,V,opI,opV,i0,cover,tube⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior zero
  have start : (0:ℝ) ∈ I := i0 (mem_singleton _)
  obtain ⟨a,ha,ball⟩ := Metric.mem_nhds_iff.mp (opI.mem_nhds start)
  refine ⟨a/2,by linarith,V,opV,cover,?_⟩
  intro t ht p hp
  have «near» : t ∈ Metric.ball 0 a := by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; linarith
  change (t,p) ∈ track ⁻¹' U
  exact interior_subset (tube ⟨ball «near»,hp⟩)

/-- The common tube is obtained in the actual open domain, before any
width or compact parameter is picked. -/
theorem exists_material_width_tube (K : Set P) (hK : IsCompact K) (U : Set (ℝ × P)) (hU : IsOpen U)
    (inside : ∀ p ∈ K, ((0:ℝ),p) ∈ U) :
    ∃ r > 0, ∃ V : Set P, IsOpen V ∧ K ⊆ V ∧ ∀ t : ℝ, |t| ≤ r → ∀ p ∈ V, (t,p) ∈ U :=
  exists_material_track_tube K hK U hU id (fun _ _ ↦ continuousAt_id) inside

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def materialTaylorPolynomial (q : ℕ) (f : ℝ → B) (d : ℝ) : B :=
  ∑ j ∈ Finset.range (q+1), (d^j * (j.factorial : ℝ)⁻¹) • iteratedDeriv j f 0

/-- An ambient Taylor polynomial can be read on the positive interval
at zero since the coefficient functions have the declared two-sided
smooth extension. Mathlib's quantitative bound uses the factorial of
the truncation order. -/
theorem materialTaylor_remainder {q : ℕ} (f : ℝ → B) {r d C : ℝ} (hr : 0 < r)
    (reg : ∀ x ∈ Icc 0 r, ContDiffAt ℝ (q+1) f x)
    (price : ∀ x ∈ Icc 0 r, ‖iteratedDeriv (q+1) f x‖ ≤ C) (xd : d ∈ Icc 0 r) :
    ‖f d - materialTaylorPolynomial q f d‖ ≤ C * d^(q+1) / (q.factorial : ℝ) := by
  let I := Icc (0:ℝ) r
  have uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hr
  have hf : ContDiffOn ℝ (q+1) f I := fun z hz ↦ (reg z hz).contDiffWithinAt
  have coeff {j : ℕ} (hj : j ≤ q+1) {z : ℝ} (hz : z ∈ I) :
      iteratedDerivWithin j f I z = iteratedDeriv j f z :=
    iteratedDerivWithin_eq_iteratedDeriv uniq ((reg z hz).of_le (by exact_mod_cast hj)) hz
  have taylor : taylorWithinEval f q I 0 d = materialTaylorPolynomial q f d := by
    rw [taylor_within_apply]
    unfold materialTaylorPolynomial
    apply Finset.sum_congr rfl
    intro j hj
    rw [coeff (by have := Finset.mem_range.mp hj; omega) (show (0:ℝ) ∈ I from ⟨le_rfl,hr.le⟩),sub_zero,mul_comm]
  dsimp only [I] at taylor
  have charge := taylor_mean_remainder_bound hr.le hf xd
    (fun y hy ↦ by rw [coeff (j := q+1) le_rfl hy]; exact price y hy)
  simpa only [taylor,sub_zero] using charge

/-- The mixed derivatives are actual derivatives of the displayed rows.
Their joint continuity on one open neighbourhood, not a bound at the
elected sites, gives a common finite supremum on the shrunken closed tube. -/
theorem exists_uniform_materialTaylor {I : Type*} [Fintype I] {B : I → Type*}
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)] (q : ℕ)
    (K : Set P) (hK : IsCompact K) (U : Set (ℝ × P)) (hU : IsOpen U) (inside : ∀ p ∈ K, ((0:ℝ),p) ∈ U)
    (row : (i : I) → P → ℝ → B i)
    (regular : ∀ i t, t ∈ U → ContDiffAt ℝ (q+1) (row i t.2) t.1)
    (highest : ∀ i, ContinuousOn (fun t : ℝ × P ↦ iteratedDeriv (q+1) (row i t.2) t.1) U) :
    ∃ C > 0, ∃ r > 0, r ≤ 1 ∧ ∃ V : Set P, IsOpen V ∧ K ⊆ V ∧
      (∀ t : ℝ, |t| ≤ r → ∀ p ∈ V, (t,p) ∈ U) ∧
      ∀ i p, p ∈ K → ∀ d ∈ Icc 0 r,
        ‖row i p d - materialTaylorPolynomial q (row i p) d‖ ≤ C * d^(q+1) / (q.factorial : ℝ) := by
  classical
  obtain ⟨r₀,hr,V,opV,all,small⟩ := exists_material_width_tube K hK U hU inside
  let r := min r₀ 1
  have pos : 0 < r := lt_min hr one_pos
  have tube (t : ℝ) (ht : |t| ≤ r) (p : P) (hp : p ∈ V) := small t (ht.trans (min_le_left _ _)) p hp
  have sub : Icc (0:ℝ) r ×ˢ K ⊆ U := fun t ht ↦ tube t.1 (by rw [abs_of_nonneg ht.1.1]; exact ht.1.2) t.2 (all ht.2)
  have bound (i : I) := (isCompact_Icc.prod hK).exists_bound_of_continuousOn ((highest i).mono sub)
  choose price paid using bound
  let C := 1 + ∑ i, |price i|
  refine ⟨C,by dsimp [C]; positivity,r,pos,min_le_right _ _,V,opV,all,tube,?_⟩
  intro i p hp d hd
  have hi := Finset.single_le_sum (f := fun j ↦ |price j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  apply materialTaylor_remainder _ pos (fun y hy ↦ regular i (y,p) (sub ⟨hy,hp⟩)) _ hd
  intro y hy
  have h := paid i (y,p) ⟨hy,hp⟩
  dsimp [C]
  linarith [le_abs_self (price i)]

end UniformWidth

section Sources

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Ω : Type*} [MeasurableSpace Ω]
variable {F : M → (E (criticalDim n))} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} {«D» : NormalMeanChart (n := n) S k F e σ}
variable {A : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω}

namespace MaterialPrimarySource

variable (L : MaterialPrimarySource (n := n) A)

/-- A positive-width reading of the actual global positions in the
native stress fiber of the source. -/
def physicalKernel (x y : (E n)) (θ : Ω) (d : ℝ) : (StrongDual ℝ S) :=
  L.transport.symm (L.scalar d x y θ • «D».readGlobalMeanTensor
    (physicalHermitianMeanTensor (L.realPosition d x θ) (L.imagPosition d x θ)) (L.observation d x y))

def physicalExtension (x y : (E n)) (θ : Ω) (d : ℝ) : (StrongDual ℝ S) :=
  if 0 < d then L.physicalKernel x y θ d else L.resolved x y θ d

theorem physicalExtension_germ (x y : (E n)) (θ : Ω) :
    L.physicalExtension x y θ =ᶠ[𝓝 (0:ℝ)] L.resolved x y θ := by
  have right : ∀ᶠ d in 𝓝 (0:ℝ), 0 < d → L.resolved x y θ d = L.physicalKernel x y θ d :=
    eventually_nhdsWithin_iff.mp (L.physical x y θ)
  filter_upwards [right] with d hd
  by_cases h : 0 < d <;> simp [physicalExtension,h,hd]

/-- Choose a representative that reads the same global positions at
every positive width. Its fiberwise smoothness at zero follows from
the actual right germ; no assertion of joint regularity is made here. -/
def physicalRepresentative : MaterialPrimarySource (n := n) A :=
  { L with
    resolved := L.physicalExtension
    regular := fun x y θ ↦ (L.regular x y θ).congr_of_eventuallyEq (L.physicalExtension_germ x y θ)
    physical := by
      intro x y θ
      filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with d hd
      exact if_pos hd }

theorem physicalRepresentative_at (d : ℝ) (hd : 0 < d) (x y : (E n)) (θ : Ω) :
    L.physicalRepresentative.resolved x y θ d = L.physicalKernel x y θ d := if_pos hd

theorem physicalRepresentative_kernel : L.physicalRepresentative.kernelCoefficient = L.kernelCoefficient := by
  funext j x y θ
  have germ : L.physicalExtension x y θ =ᶠ[𝓝[univ] (0:ℝ)] L.resolved x y θ := by
    simpa using L.physicalExtension_germ x y θ
  have jets : iteratedFDeriv ℝ j (L.physicalExtension x y θ) =ᶠ[𝓝 (0:ℝ)] iteratedFDeriv ℝ j (L.resolved x y θ) := by
    simpa only [iteratedFDerivWithin_univ,nhdsWithin_univ] using germ.iteratedFDerivWithin ℝ j
  have h : iteratedDeriv j (L.physicalExtension x y θ) 0 = iteratedDeriv j (L.resolved x y θ) 0 :=
    congrArg (fun f ↦ f (fun _ ↦ (1:ℝ))) jets.self_of_nhds
  exact congrArg (fun a : (StrongDual ℝ S) ↦ ((j.factorial : ℝ)⁻¹) • a) h

theorem physicalRepresentative_toTaylor : L.physicalRepresentative.toTaylor = L.toTaylor := by
  unfold toTaylor
  rw [L.physicalRepresentative_kernel] <;> rfl

/-- All center derivatives inside every native moment are preserved,
including those differentiating a center-dependent angular law. -/
theorem physicalRepresentative_moments (t : MeanIntensityField A) (j r : ℕ) :
    L.physicalRepresentative.toTaylor.moment t j r = L.toTaylor.moment t j r ∧
      L.physicalRepresentative.toTaylor.coefficient t j = L.toTaylor.coefficient t j := by
  rw [physicalRepresentative_toTaylor]
  exact ⟨rfl,rfl⟩

end MaterialPrimarySource

def MaterialPrimaryTable.withPhysicalRepresentatives (table : MaterialPrimaryTable (n := n) A) : MaterialPrimaryTable (n := n) A where
  source z i j := (table.source z i j).physicalRepresentative
  elected z i j := table.elected z i j

/-- Replacing all representatives simultaneously preserves the entire
material operator, not only its value in degree zero. -/
theorem MaterialPrimaryTable.physicalRepresentatives_operator (table : MaterialPrimaryTable (n := n) A) :
    table.withPhysicalRepresentatives.operator = table.operator := by
  funext a t z
  simp only [MaterialPrimaryTable.operator,MaterialPrimaryTable.withPhysicalRepresentatives,
    MaterialPrimarySource.physicalRepresentative_toTaylor]

/-- The shape-row difference driving the recovered global normal is the
same function of the observation point for each grade. -/
theorem NormalMeanChart.physicalRepresentatives_difference («D» : NormalMeanChart (n := n) S k F e σ)
    (A : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω) (table : MaterialPrimaryTable (n := n) A)
    (T : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M)) (C : ℝ) (a : ℕ) :
    «D».materialMeanDifference A table.withPhysicalRepresentatives T C a =
      «D».materialMeanDifference A table T C a := by
  funext z
  simp only [NormalMeanChart.materialMeanDifference,table.physicalRepresentatives_operator]

namespace MaterialPrimarySource

variable (L : MaterialPrimarySource (n := n) A)

/-- The native angular law and finite-width Hermitian integral are the
same before and after replacing the germ. Unlike pointwise right germs,
this representative can be used at one width for all chosen marks. -/
theorem physicalRepresentative_reading [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    {d : ℝ} (hd : 0 < d) (x y u v : (E n)) (mass : ∀ θ, 0 ≤ L.scalar d x y θ)
    (hi : Integrable (fun θ ↦ L.physicalKernel x y θ d) (L.siteLaw x)) :
    let G := (GlobalSamplingPrimary.ofMaterialSource L hd (fun _ : Ω ↦ x) id).reweight (fun θ ↦ L.scalar d x y θ)
    (∫ θ, G.chartMean e θ (L.observation d x y) u v ∂L.siteLaw x) =
      L.transport (∫ θ, L.physicalRepresentative.resolved x y θ d ∂L.siteLaw x)
        («D».stress.symm (symmetricSquareProduct (E n) u v)) := by
  intro G
  have represented (θ : Ω) := L.physicalRepresentative_at d hd x y θ
  apply GlobalSamplingPrimary.material_source_mean_reading L.physicalRepresentative hd x y u v mass
  · exact .of_forall represented
  · change Integrable (fun θ ↦ L.physicalExtension x y θ d) (L.siteLaw x)
    exact hi.congr (.of_forall fun θ ↦ (show L.physicalExtension x y θ d = L.physicalKernel x y θ d from if_pos hd).symm)

/-- Scalar observation in the native chart. The two velocities are
derivatives of the actual whole fields at the transported observation. -/
def nativeKernelSlot (x y : (E n)) (θ : Ω) (u v : (E n)) (d : ℝ) : ℝ :=
  let z := L.observation d x y
  let R := fderiv ℝ (L.realPosition d x θ ∘ (e.symm : (E n) → M)) z
  let I := fderiv ℝ (L.imagPosition d x θ ∘ (e.symm : (E n) → M)) z
  L.scalar d x y θ * ((1/2 : ℝ) * (inner ℝ (R u) (R v) + inner ℝ (I u) (I v)))

theorem physicalRepresentative_native {d : ℝ} (hd : 0 < d) (x y : (E n)) (θ : Ω)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (site : L.observation d x y ∈ e.target) (u v : (E n)) :
    L.transport (L.physicalRepresentative.resolved x y θ d) («D».stress.symm (symmetricSquareProduct (E n) u v)) =
      L.nativeKernelSlot x y θ u v d := by
  rw [L.physicalRepresentative_at d hd,physicalKernel,L.transport.apply_symm_apply]
  change L.scalar d x y θ * «D».readGlobalMeanTensor _ _ («D».stress.symm (symmetricSquareProduct (E n) u v)) = _
  rw [«D».readGlobalMeanTensor_slot]
  unfold nativeKernelSlot
  simp only [fderiv_chart_repr_apply _ e chart site ((L.realSmooth d hd x θ).contMDiffAt.mdifferentiableAt (by simp)),
    fderiv_chart_repr_apply _ e chart site ((L.imagSmooth d hd x θ).contMDiffAt.mdifferentiableAt (by simp))] <;> rfl

/-- On an open buffer of the entire compact material/observation
class, the physical representative and its chart calculation have the
same jets. A single positive tube is chosen before the material and
the observation. The sampled angular mark does not depend on the
spatial variable in which those derivatives are taken. -/
theorem exists_native_observation_tube {Γ : Type*} [TopologicalSpace Γ] (K : Set (Γ × (E n))) (hK : IsCompact K)
    (center : Γ → (E n)) (offset : Γ → (E n) → (E n)) (angle : Γ → Ω)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (track : ∀ p ∈ K, ContinuousAt
      (fun t : ℝ × (Γ × (E n)) ↦ L.observation t.1 (center t.2.1) (offset t.2.1 t.2.2)) (0,p))
    (entry : ∀ p ∈ K, L.observation 0 (center p.1) (offset p.1 p.2) ∈ e.target) :
    ∃ r > 0, ∃ V : Set (Γ × (E n)), IsOpen V ∧ K ⊆ V ∧ ∀ d, 0 < d → d ≤ r → ∀ p z, (p,z) ∈ V →
      L.observation d (center p) (offset p z) ∈ e.target ∧ ∀ (u v : (E n)) (j : ℕ),
      iteratedFDeriv ℝ j (fun y ↦ L.transport (L.physicalRepresentative.resolved (center p) (offset p y) (angle p) d)
        («D».stress.symm (symmetricSquareProduct (E n) u v))) z =
      iteratedFDeriv ℝ j (fun y ↦ L.nativeKernelSlot (center p) (offset p y) (angle p) u v d) z := by
  obtain ⟨r,hr,V,op,all,tube⟩ := exists_material_track_tube K hK e.target e.open_target
    (fun t : ℝ × (Γ × (E n)) ↦ L.observation t.1 (center t.2.1) (offset t.2.1 t.2.2)) track entry
  refine ⟨r,hr,V,op,all,?_⟩
  intro d hd small p z hz
  have hit (y : (E n)) (hy : (p,y) ∈ V) := tube d (by rwa [abs_of_pos hd]) (p,y) hy
  refine ⟨hit z hz,?_⟩
  intro u v j
  let O := (fun y : (E n) ↦ (p,y)) ⁻¹' V
  have openO : IsOpen O := op.preimage (continuous_const.prodMk continuous_id)
  have eq : EqOn (fun y ↦ L.transport (L.physicalRepresentative.resolved (center p) (offset p y) (angle p) d)
        («D».stress.symm (symmetricSquareProduct (E n) u v)))
      (fun y ↦ L.nativeKernelSlot (center p) (offset p y) (angle p) u v d) O :=
    fun y hy ↦ L.physicalRepresentative_native hd _ _ _ chart (hit y hy) u v
  have h := eq.iteratedFDerivWithin (𝕜 := ℝ) j (show z ∈ O from hz)
  simpa only [iteratedFDerivWithin_of_isOpen j openO (show z ∈ O from hz)] using h

/-- The slow observation derivatives and the width ratio are scaled
on this very material input. The joint bound can therefore be taken
before electing one member, including one member's slow scale. -/
def scaledObservationRow {Γ : Type*} (center : Γ → (E n)) (offset : Γ → (E n) → (E n)) (angle : Γ → Ω)
    (slow : Γ → ℝ) (j : ℕ) (p : Γ × (E n)) (t : ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (E n)) (StrongDual ℝ S) :=
  (slow p.1)^j • iteratedFDeriv ℝ j (fun y ↦ L.physicalRepresentative.resolved
    (center p.1) (offset p.1 y) (angle p.1) (slow p.1*t)) p.2

/-- Compact jet bounds yield a true Taylor power in d/ell, for all
observation degrees through m simultaneously. The inputs describe the
joint *extended derivatives* at zero as well as at positive width.
No power rate or uniform remainder is among the inputs. -/
theorem exists_scaled_observationTaylor {Γ : Type*} [TopologicalSpace Γ] (K : Set (Γ × (E n))) (hK : IsCompact K)
    (m q : ℕ) (center : Γ → (E n)) (offset : Γ → (E n) → (E n)) (angle : Γ → Ω) (slow : Γ → ℝ)
    (pos : ∀ p, 0 < slow p) (U : Set (ℝ × (Γ × (E n)))) (op : IsOpen U) (zero : ∀ p ∈ K, ((0:ℝ),p) ∈ U)
    (regular : ∀ j ≤ m, ∀ t ∈ U, ContDiffAt ℝ (q+1) (L.scaledObservationRow center offset angle slow j t.2) t.1)
    (joint : ∀ j ≤ m, ContinuousOn (fun t : ℝ × (Γ × (E n)) ↦
      iteratedDeriv (q+1) (L.scaledObservationRow center offset angle slow j t.2) t.1) U) :
    ∃ C > 0, ∃ r > 0, r ≤ 1 ∧ ∀ (p : Γ) (z : (E n)), (p,z) ∈ K →
      ∀ j ≤ m, ∀ d : ℝ, 0 < d → d ≤ r*slow p →
      ‖(slow p)^j • iteratedFDeriv ℝ j (fun y ↦ L.physicalKernel (center p) (offset p y) (angle p) d) z -
        materialTaylorPolynomial q (L.scaledObservationRow center offset angle slow j (p,z)) (d/slow p)‖ ≤
        C * (d/slow p)^(q+1) / (q.factorial : ℝ) := by
  let rows := fun (j : Fin (m+1)) ↦ L.scaledObservationRow center offset angle slow j.val
  obtain ⟨C,hC,r,hr,h1,V,hV,_,_,estimate⟩ := exists_uniform_materialTaylor q K hK U op zero rows
    (fun i ↦ regular i.val (by omega)) (fun i ↦ joint i.val (by omega))
  refine ⟨C,hC,r,hr,h1,?_⟩
  intro p z hp j hj d hd within
  have hs := pos p
  have width : d / slow p ∈ Icc 0 r := ⟨div_nonneg hd.le hs.le,(div_le_iff₀ hs).mpr within⟩
  have raw := estimate ⟨j,by omega⟩ (p,z) hp (d/slow p) width
  have select : slow p * (d/slow p) = d := by field_simp [ne_of_gt hs]
  have same : (fun y ↦ L.physicalRepresentative.resolved (center p) (offset p y) (angle p) d) =
      fun y ↦ L.physicalKernel (center p) (offset p y) (angle p) d :=
    funext fun y ↦ L.physicalRepresentative_at d hd _ _ _
  change ‖(slow p)^j • iteratedFDeriv ℝ j (fun y ↦ L.physicalRepresentative.resolved
    (center p) (offset p y) (angle p) (slow p*(d/slow p))) z - _‖ ≤ _ at raw
  rw [select,same] at raw
  exact raw

end MaterialPrimarySource
end Sources

section AngularIntegral

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable {F : M → (E (criticalDim n))} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} {«D» : NormalMeanChart (n := n) S k F e σ}
  {A : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω}

/-- The finite-width angular integral in the original native law has
Taylor coefficients from the original resolved source, with no new
coefficient or moment choices. The price includes the actual measure
mass at the given center. It is uniform over the compact set of center
and offset pairs, even when those angular laws differ. -/
theorem MaterialPrimarySource.exists_angular_kernelTaylor (L : MaterialPrimarySource (n := n) A) (q : ℕ)
    (K : Set ((E n) × (E n))) (hK : IsCompact K) (U : Set (ℝ × (((E n) × (E n)) × Ω))) (op : IsOpen U)
    (zero : ∀ p ∈ K, ∀ θ : Ω, ((0:ℝ),(p,θ)) ∈ U)
    (regular : ∀ t ∈ U, ContDiffAt ℝ (q+1) (L.physicalExtension t.2.1.1 t.2.1.2 t.2.2) t.1)
    (joint : ∀ j ≤ q+1, ContinuousOn (fun t : ℝ × (((E n) × (E n)) × Ω) ↦
      iteratedDeriv j (L.physicalExtension t.2.1.1 t.2.1.2 t.2.2) t.1) U)
    (finite : ∀ p ∈ K, IsFiniteMeasure (L.siteLaw p.1)) :
    ∃ C > 0, ∃ r > 0, ∀ x y, (x,y) ∈ K → ∀ d, 0 < d → d ≤ r →
      ‖(∫ θ, L.physicalKernel x y θ d ∂L.siteLaw x) -
        ∑ j ∈ Finset.range (q+1), d^j • (∫ θ, L.kernelCoefficient j x y θ ∂L.siteLaw x)‖ ≤
        (C*d^(q+1)/(q.factorial : ℝ)) * (L.siteLaw x).real univ := by
  let W := K ×ˢ (univ : Set Ω)
  let row := fun (_ : Unit) (p : ((E n) × (E n)) × Ω) ↦ L.physicalExtension p.1.1 p.1.2 p.2
  obtain ⟨C,hC,r,hr,_,V,_,all,tube,price⟩ := exists_uniform_materialTaylor q W (hK.prod isCompact_univ) U op
    (fun p hp ↦ zero _ hp.1 p.2) row (fun _ ↦ regular) (fun _ ↦ joint (q+1) le_rfl)
  refine ⟨C,hC,r,hr,?_⟩
  intro x y hp d hd small
  letI : IsFiniteMeasure (L.siteLaw x) := finite (x,y) hp
  have slice {j : ℕ} (hj : j ≤ q+1) (s : ℝ) (hs : |s| ≤ r) :
      Continuous (fun θ ↦ iteratedDeriv j (L.physicalExtension x y θ) s) :=
    (joint j hj).comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun θ ↦ tube s hs ((x,y),θ) (all ⟨hp,trivial⟩))
  have kg (j : ℕ) (θ : Ω) : L.kernelCoefficient j x y θ =
      ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (L.physicalExtension x y θ) 0 := by
    change L.kernelCoefficient j x y θ = L.physicalRepresentative.kernelCoefficient j x y θ
    rw [L.physicalRepresentative_kernel]
  have cInt (j : ℕ) (hj : j ∈ Finset.range (q+1)) :
      Integrable (fun θ ↦ d^j • L.kernelCoefficient j x y θ) (L.siteLaw x) := by
    have c : Continuous (fun θ ↦ ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (L.physicalExtension x y θ) 0) :=
      (slice (j := j) (by have := Finset.mem_range.mp hj; omega) 0 (by simp [hr.le])).const_smul
        ((j.factorial : ℝ)⁻¹)
    have cs : Continuous (fun θ ↦ d^j • L.kernelCoefficient j x y θ) :=
      (c.const_smul (d^j)).congr fun θ ↦ congrArg (d^j • ·) (kg j θ).symm
    exact cs.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have physical (θ : Ω) : L.physicalExtension x y θ d = L.physicalKernel x y θ d := if_pos hd
  have cont : Continuous (fun θ ↦ L.physicalKernel x y θ d) := by
    simpa only [iteratedDeriv_zero,physical] using slice (j := 0) (by omega) d (by rwa [abs_of_pos hd])
  have bound (θ : Ω) := price () ((x,y),θ) ⟨hp,trivial⟩ d ⟨hd.le,small⟩
  have poly (θ : Ω) : materialTaylorPolynomial q (L.physicalExtension x y θ) d =
      ∑ j ∈ Finset.range (q+1), d^j • L.kernelCoefficient j x y θ := by
    simp only [materialTaylorPolynomial,kg,smul_smul]
  have integrate : (∫ θ, ∑ j ∈ Finset.range (q+1), d^j • L.kernelCoefficient j x y θ ∂L.siteLaw x) =
      ∑ j ∈ Finset.range (q+1), d^j • (∫ θ, L.kernelCoefficient j x y θ ∂L.siteLaw x) := by
    rw [integral_finsetSum _ cInt]
    simp only [integral_smul]
  rw [← integrate, ← integral_sub (cont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    (integrable_finsetSum _ cInt)]
  apply norm_integral_le_of_norm_le_const
  exact .of_forall fun θ ↦ by simpa only [row,physical,poly] using bound θ

end AngularIntegral

section SignedCenter

variable {Θ Ω : Type*} {n : ℕ} {S : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
variable (L : PrimaryTaylorSource Θ Ω S (E n))

/-- The center amplitude contains the original center-dependent law,
Jacobian, and *signed* intensity. It is the actual expression
differentiated in each row of PrimaryTaylorSource.moment. -/
def PrimaryTaylorSource.centerAmplitude (t : Θ) (j : ℕ) (y x : (E n)) : (StrongDual ℝ S) :=
  (L.intensity t x * L.jacobian x) • ∫ θ, L.kernel j x y θ ∂L.angularLaw x

private theorem signedLine_jet {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : (E n) → B) (x y : (E n)) (r : ℕ) (reg : ContDiff ℝ r f) :
    iteratedDeriv r (fun d : ℝ ↦ f (x + d • (-y))) 0 = iteratedFDeriv ℝ r f x (fun _ ↦ -y) := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight (-y)
  let g := fun v ↦ f (x+v)
  have hg : ContDiff ℝ r g := reg.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ r (g ∘ T) 0 (fun _ ↦ (1:ℝ)) = _
  rw [T.iteratedFDeriv_comp_right hg 0 le_rfl,map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,g,iteratedFDeriv_comp_add_left,
    add_zero,T,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]

/-- Every native moment is the coefficient of the actual translated
center path x-dY, including the sign and the factorial normalization.
The measure and target-stress transport are exactly those of the source. -/
theorem PrimaryTaylorSource.moment_eq_centerLine (t : Θ) (j r : ℕ)
    (reg : ∀ y, ContDiff ℝ r (L.centerAmplitude t j y)) :
    L.moment t j r = L.observe (((r.factorial : ℝ)⁻¹) •
      ∫ y, iteratedDeriv r (fun d : ℝ ↦ L.centerAmplitude t j y (L.native + d • (-y))) 0 ∂L.measure) := by
  simp only [signedLine_jet _ _ _ r (reg _)] <;> rfl

/-- Integrate the true translated-center Taylor remainder, allowing the
native center measure to be infinite. The raw majorant bounds the actual
highest width derivative, and its integrability is charged in the final
price. Compactness of the angular variable gives no such spatial tail
estimate by itself. -/
theorem PrimaryTaylorSource.centerLine_integralTaylor (t : Θ) (j q : ℕ) {r d : ℝ} (hr : 0 < r)
    (hd : d ∈ Icc 0 r) (majorant : (E n) → ℝ) (integrable : Integrable majorant L.measure)
    (smooth : ∀ y, ContDiff ℝ (q+1) (L.centerAmplitude t j y))
    (derivBound : ∀ᵐ y ∂L.measure, ∀ s ∈ Icc 0 r,
      ‖iteratedDeriv (q+1) (fun v : ℝ ↦ L.centerAmplitude t j y (L.native+v • (-y))) s‖ ≤ majorant y)
    (actualInt : Integrable (fun y ↦ L.centerAmplitude t j y (L.native+d • (-y))) L.measure)
    (coefficientInt : ∀ a ≤ q, Integrable (fun y ↦ iteratedFDeriv ℝ a (L.centerAmplitude t j y) L.native (fun _ ↦ -y))
      L.measure) :
    ‖L.observe (∫ y, L.centerAmplitude t j y (L.native+d • (-y)) ∂L.measure) -
      ∑ a ∈ Finset.range (q+1), d^a • L.moment t j a‖ ≤
      ‖L.observe‖ * ((d^(q+1)/(q.factorial : ℝ)) * ∫ y, majorant y ∂L.measure) := by
  let line := fun (y : (E n)) (s : ℝ) ↦ L.centerAmplitude t j y (L.native+s • (-y))
  let cov := fun (a : ℕ) (y : (E n)) ↦ iteratedFDeriv ℝ a (L.centerAmplitude t j y) L.native (fun _ ↦ -y)
  let c := fun a : ℕ ↦ d^a * (a.factorial : ℝ)⁻¹
  let orders := Finset.range (q+1)
  have along (y : (E n)) : ContDiff ℝ (q+1) (line y) :=
    (smooth y).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have coeff (a : ℕ) (ha : a ∈ orders) (y : (E n)) : iteratedDeriv a (line y) 0 = cov a y :=
    signedLine_jet _ _ _ _ ((smooth y).of_le (by exact_mod_cast (show a ≤ q+1 from by have := Finset.mem_range.mp ha; omega)))
  have ci (a : ℕ) (ha : a ∈ orders) : Integrable (fun y ↦ c a • cov a y) L.measure :=
    (coefficientInt a (by have := Finset.mem_range.mp ha; omega)).smul (c a)
  have moment (a : ℕ) : d^a • L.moment t j a = L.observe (c a • ∫ y, cov a y ∂L.measure) := by
    simp only [PrimaryTaylorSource.moment,cov,PrimaryTaylorSource.centerAmplitude,c,map_smul,smul_smul] <;> rfl
  let tail : (E n) → (StrongDual ℝ S) := fun y ↦ line y d - ∑ a ∈ orders, c a • cov a y
  have identify : L.observe (∫ y, tail y ∂L.measure) =
      L.observe (∫ y, line y d ∂L.measure) - ∑ a ∈ orders, d^a • L.moment t j a := by
    have hsub : ∫ y, tail y ∂L.measure =
        (∫ y, line y d ∂L.measure) - ∑ a ∈ orders, c a • ∫ y, cov a y ∂L.measure := by
      change ∫ y, line y d - ∑ a ∈ orders, c a • cov a y ∂L.measure = _
      rw [integral_sub actualInt (integrable_finsetSum _ ci),integral_finsetSum _ ci]
      congr 1
      exact Finset.sum_congr rfl fun a _ ↦ integral_smul (c a) (cov a)
    rw [hsub,map_sub,map_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ (moment a).symm
  have hp : ∀ᵐ y ∂L.measure, ‖tail y‖ ≤ (d^(q+1)/(q.factorial : ℝ)) * majorant y := by
    filter_upwards [derivBound] with y h
    have h := materialTaylor_remainder (line y) hr (fun _ _ ↦ (along y).contDiffAt) h hd
    have poly : materialTaylorPolynomial q (line y) d = ∑ a ∈ orders, c a • cov a y := by
      unfold materialTaylorPolynomial
      apply Finset.sum_congr rfl
      intro a ha
      rw [coeff a ha y]
    rw [poly] at h
    simpa only [tail,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  rw [← identify]
  apply (L.observe.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have estimate := norm_integral_le_of_norm_le (integrable.const_mul (d^(q+1)/(q.factorial : ℝ))) hp
  simpa only [integral_const_mul] using estimate


private theorem material_triangular_sum {B : Type*} [AddCommMonoid B] (q : ℕ) (f : ℕ → ℕ → B) :
    (∑ j ∈ Finset.range (q+1), ∑ a ∈ Finset.range (q-j+1), f j a) =
      ∑ a ∈ Finset.range (q+1), ∑ j ∈ Finset.range (a+1), f j (a-j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have rows : (∑ j ∈ Finset.range (q+1), ∑ a ∈ Finset.range (q+1-j+1), f j a) =
        (∑ j ∈ Finset.range (q+1), ∑ a ∈ Finset.range (q-j+1), f j a) +
          ∑ j ∈ Finset.range (q+1), f j (q+1-j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h : q+1-j = (q-j)+1 := by omega
      rw [h,Finset.sum_range_succ]
    have last : (∑ j ∈ Finset.range (q+2), f j (q+1-j)) =
        (∑ j ∈ Finset.range (q+1), f j (q+1-j)) + f (q+1) 0 := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self]
    rw [Finset.sum_range_succ (f := fun j ↦ ∑ a ∈ Finset.range (q+1-j+1), f j a),
      Finset.sum_range_succ (f := fun a ↦ ∑ j ∈ Finset.range (a+1), f j (a-j)),rows,ih,last]
    simp only [Nat.sub_self,zero_add,Finset.sum_range_one,add_assoc]

/-- The diagonal order is the sum of the width-kernel index and the
number of translated-center derivatives. Regrouping preserves every
signed moment of the original source's continuous Taylor operator. -/
theorem PrimaryTaylorSource.triangular_center_polynomial (t : Θ) (q : ℕ) (d : ℝ) :
    (∑ j ∈ Finset.range (q+1), d^j • (∑ r ∈ Finset.range (q-j+1), d^r • L.moment t j r)) =
      ∑ a ∈ Finset.range (q+1), d^a • L.coefficient t a := by
  simp only [Finset.smul_sum,smul_smul,← pow_add]
  rw [material_triangular_sum q (fun j r ↦ d^(j+r) • L.moment t j r)]
  apply Finset.sum_congr rfl
  intro a ha
  unfold PrimaryTaylorSource.coefficient
  rw [Finset.smul_sum]
  change (∑ j ∈ Finset.range (a+1), d^(j+(a-j)) • L.moment t j (a-j)) =
    ∑ j : Fin (a+1), (fun j : ℕ ↦ d^a • L.moment t j (a-j)) j
  calc
    _ = ∑ j ∈ Finset.range (a+1), d^a • L.moment t j (a-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have le : j ≤ a := by have := Finset.mem_range.mp hj; omega
      simp [Nat.add_sub_of_le le]
    _ = _ := (Fin.sum_univ_eq_sum_range _ _).symm

/-- A single spatial price for all rows of the original coefficient
operator through q. The measure is the native measure of L, and the
majorants apply to the actual derivatives on the translated-center
paths. Their integrals are taken before electing the evaluation width.
The width multiplication supplies the missing power for each row. -/
theorem PrimaryTaylorSource.centerOperator_remainder (t : Θ) (q : ℕ) {r : ℝ} (hr : 0 < r)
    (majorant : ℕ → (E n) → ℝ) (integrable : ∀ j ≤ q, Integrable (majorant j) L.measure)
    (smooth : ∀ j ≤ q, ∀ y, ContDiff ℝ (q-j+1) (L.centerAmplitude t j y))
    (derivBound : ∀ j ≤ q, ∀ᵐ y ∂L.measure, ∀ s ∈ Icc 0 r,
      ‖iteratedDeriv (q-j+1) (fun v : ℝ ↦ L.centerAmplitude t j y (L.native+v • (-y))) s‖ ≤ majorant j y)
    (actualInt : ∀ j ≤ q, ∀ d ∈ Icc 0 r, Integrable (fun y ↦ L.centerAmplitude t j y (L.native+d • (-y))) L.measure)
    (coefficientInt : ∀ j ≤ q, ∀ a ≤ q-j, Integrable
      (fun y ↦ iteratedFDeriv ℝ a (L.centerAmplitude t j y) L.native (fun _ ↦ -y)) L.measure) :
    let price := ∑ j ∈ Finset.range (q+1), ‖L.observe‖ * ((∫ y, majorant j y ∂L.measure) / ((q-j).factorial : ℝ))
    ∀ d ∈ Icc 0 r, ‖(∑ j ∈ Finset.range (q+1), d^j • L.observe
        (∫ y, L.centerAmplitude t j y (L.native+d • (-y)) ∂L.measure)) -
      (∑ a ∈ Finset.range (q+1), d^a • L.coefficient t a)‖ ≤ price * d^(q+1) := by
  intro price d hd
  let s := Finset.range (q+1)
  let value := fun j ↦ L.observe (∫ y, L.centerAmplitude t j y (L.native+d • (-y)) ∂L.measure)
  let poly := fun j ↦ ∑ a ∈ Finset.range (q-j+1), d^a • L.moment t j a
  have id : (∑ j ∈ s, d^j • value j) - (∑ a ∈ s, d^a • L.coefficient t a) =
      ∑ j ∈ s, d^j • (value j - poly j) := by
    rw [← L.triangular_center_polynomial t q d]
    simp [s,poly,smul_sub,Finset.sum_sub_distrib]
  rw [id]
  apply (norm_sum_le _ _).trans
  change _ ≤ (∑ j ∈ s, ‖L.observe‖ * ((∫ y, majorant j y ∂L.measure) / ((q-j).factorial : ℝ))) * d^(q+1)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have le : j ≤ q := by have := Finset.mem_range.mp hj; omega
  have paid := L.centerLine_integralTaylor t j (q-j) hr hd (majorant j) (integrable j le) (smooth j le)
    (derivBound j le) (actualInt j le d hd) (coefficientInt j le)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd.1 _)]
  calc
    _ ≤ d^j * (‖L.observe‖ * ((d^(q-j+1)/((q-j).factorial : ℝ)) * ∫ y, majorant j y ∂L.measure)) :=
      mul_le_mul_of_nonneg_left paid (pow_nonneg hd.1 _)
    _ = _ := by
      have powers : d^j * d^(q-j+1) = d^(q+1) := by rw [← pow_add]; congr 1; omega
      rw [← powers]
      ring

end SignedCenter

section FullSource

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {Ω : Type*} [MeasurableSpace Ω]
variable {F : M → (E (criticalDim n))} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} {«D» : NormalMeanChart (n := n) S k F e σ}
  {A : (z : «D».domain) → PhysicalMeanCover (n := n) «D» z.1 z.2 Ω} (L : MaterialPrimarySource (n := n) A)

/-- Derivative data for an angular integral with the native law at this
center. The law can be infinite. The data carry the dominating function
of the actual highest derivative and the integrability of the actual
term and the original coefficients, before estimating the remainder. -/
structure MaterialAngularDerivativeTable (L : MaterialPrimarySource (n := n) A) (q : ℕ) (cap : ℝ) (x y : (E n)) (d : ℝ) where
  majorant : Ω → ℝ
  integrable : Integrable majorant (L.siteLaw x)
  regular : ∀ᵐ θ ∂L.siteLaw x, ∀ s ∈ Icc 0 cap, ContDiffAt ℝ (q+1) (L.physicalExtension x y θ) s
  derivative : ∀ᵐ θ ∂L.siteLaw x, ∀ s ∈ Icc 0 cap, ‖iteratedDeriv (q+1) (L.physicalExtension x y θ) s‖ ≤ majorant θ
  actual : Integrable (fun θ ↦ L.physicalKernel x y θ d) (L.siteLaw x)
  coefficients : ∀ j ≤ q, Integrable (L.kernelCoefficient j x y) (L.siteLaw x)

theorem MaterialAngularDerivativeTable.remainder {L : MaterialPrimarySource (n := n) A} {q : ℕ} {cap d : ℝ} {x y : (E n)}
    (T : MaterialAngularDerivativeTable L q cap x y d) (hc : 0 < cap) (hd : 0 < d) (small : d ≤ cap) :
    ‖(∫ θ, L.physicalKernel x y θ d ∂L.siteLaw x) -
      ∑ j ∈ Finset.range (q+1), d^j • (∫ θ, L.kernelCoefficient j x y θ ∂L.siteLaw x)‖ ≤
      (d^(q+1)/(q.factorial : ℝ)) * (∫ θ, T.majorant θ ∂L.siteLaw x) := by
  let s := Finset.range (q+1)
  have ci (j : ℕ) (hj : j ∈ s) : Integrable (fun θ ↦ d^j • L.kernelCoefficient j x y θ) (L.siteLaw x) :=
    (T.coefficients j (by have := Finset.mem_range.mp hj; omega)).smul (d^j)
  let tail := fun θ ↦ L.physicalKernel x y θ d - ∑ j ∈ s, d^j • L.kernelCoefficient j x y θ
  have eq : (∫ θ, tail θ ∂L.siteLaw x) =
      (∫ θ, L.physicalKernel x y θ d ∂L.siteLaw x) - ∑ j ∈ s, d^j • (∫ θ, L.kernelCoefficient j x y θ ∂L.siteLaw x) := by
    simp only [tail,integral_sub T.actual (integrable_finsetSum _ ci),integral_finsetSum _ ci,integral_smul]
  have hrem : ∀ᵐ θ ∂L.siteLaw x, ‖tail θ‖ ≤ (d^(q+1)/(q.factorial : ℝ)) * T.majorant θ := by
    filter_upwards [T.regular,T.derivative] with θ reg price
    have localTaylor := materialTaylor_remainder (L.physicalExtension x y θ) hc reg price ⟨hd.le,small⟩
    have coeff (j : ℕ) : L.kernelCoefficient j x y θ =
        ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (L.physicalExtension x y θ) 0 := by
      change L.kernelCoefficient j x y θ = L.physicalRepresentative.kernelCoefficient j x y θ
      rw [L.physicalRepresentative_kernel]
    have poly : materialTaylorPolynomial q (L.physicalExtension x y θ) d =
        ∑ j ∈ s, d^j • L.kernelCoefficient j x y θ := by simp only [s,materialTaylorPolynomial,coeff,smul_smul]
    rw [poly,show L.physicalExtension x y θ d = L.physicalKernel x y θ d from if_pos hd] at localTaylor
    simpa only [tail,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using localTaylor
  rw [← eq]
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le (T.integrable.const_mul (d^(q+1)/(q.factorial : ℝ))) hrem

def MaterialPrimarySource.shiftedCenter (y : (E n)) (d : ℝ) := L.center + d • (-y)

def MaterialPrimarySource.physicalAmplitude (t : MeanIntensityField A) (y : (E n)) (d : ℝ) : (StrongDual ℝ S) :=
  let x := L.shiftedCenter y d
  (L.siteIntensity t x * L.centerJacobian x) • ∫ θ, L.physicalKernel x y θ d ∂L.siteLaw x

/-- Taylor expansion of the actual continuum source. Inner angular
and outer spatial integrals are its original two measures. The angular
derivative price is multiplied by the absolute *shifted* signed density;
the translated-center price is the sum of the signed moment row prices.
Both bounds come from actual derivative integrals. -/
theorem MaterialPrimarySource.continuumTaylor_remainder (t : MeanIntensityField A) (q : ℕ) {cap : ℝ} (hc : 0 < cap)
    (angles : ∀ d, 0 < d → d ≤ cap → ∀ y, MaterialAngularDerivativeTable L q cap (L.shiftedCenter y d) y d)
    (envelope : (E n) → ℝ) (envelopeInt : Integrable envelope L.nativeMeasure)
    (density : ∀ d (hd : 0 < d) (small : d ≤ cap), ∀ᵐ y ∂L.nativeMeasure,
      let x := L.shiftedCenter y d
      |L.siteIntensity t x * L.centerJacobian x| * (∫ θ, (angles d hd small y).majorant θ ∂L.siteLaw x) ≤ envelope y)
    (sourceInt : ∀ d, 0 < d → d ≤ cap → Integrable (fun y ↦ L.physicalAmplitude t y d) L.nativeMeasure)
    (major : ℕ → (E n) → ℝ) (majorInt : ∀ j ≤ q, Integrable (major j) L.nativeMeasure)
    (smooth : ∀ j ≤ q, ∀ y, ContDiff ℝ (q-j+1) (L.toTaylor.centerAmplitude t j y))
    (centerBound : ∀ j ≤ q, ∀ᵐ y ∂L.nativeMeasure, ∀ s ∈ Icc 0 cap,
      ‖iteratedDeriv (q-j+1) (fun a ↦ L.toTaylor.centerAmplitude t j y (L.shiftedCenter y a)) s‖ ≤ major j y)
    (centerInt : ∀ j ≤ q, ∀ d ∈ Icc 0 cap, Integrable
      (fun y ↦ L.toTaylor.centerAmplitude t j y (L.shiftedCenter y d)) L.nativeMeasure)
    (coefficientInt : ∀ j ≤ q, ∀ a ≤ q-j, Integrable (fun y ↦ iteratedFDeriv ℝ a
      (L.toTaylor.centerAmplitude t j y) L.center (fun _ ↦ -y)) L.nativeMeasure) :
    let angularPrice := ‖L.toTaylor.observe‖ * ((∫ y, envelope y ∂L.nativeMeasure)/(q.factorial : ℝ))
    let centerPrice := ∑ j ∈ Finset.range (q+1), ‖L.toTaylor.observe‖ * ((∫ y, major j y ∂L.nativeMeasure)/((q-j).factorial : ℝ))
    ∀ d, 0 < d → d ≤ cap → ‖L.transport (∫ y, L.physicalAmplitude t y d ∂L.nativeMeasure) -
      ∑ a ∈ Finset.range (q+1), d^a • L.toTaylor.coefficient t a‖ ≤ (angularPrice+centerPrice)*d^(q+1) := by
  intro angularPrice centerPrice d hd small
  let scale : ℝ := d^(q+1)/(q.factorial : ℝ)
  let s := Finset.range (q+1)
  let term := fun j y ↦ L.toTaylor.centerAmplitude t j y (L.shiftedCenter y d)
  let approx := ∑ j ∈ s, d^j • L.toTaylor.observe (∫ y, term j y ∂L.nativeMeasure)
  let Taylor := ∑ a ∈ s, d^a • L.toTaylor.coefficient t a
  let full := L.transport (∫ y, L.physicalAmplitude t y d ∂L.nativeMeasure)
  let tail := fun y ↦ L.physicalAmplitude t y d - ∑ j ∈ s, d^j • term j y
  have ci (j : ℕ) (hj : j ∈ s) : Integrable (fun y ↦ d^j • term j y) L.nativeMeasure :=
    (centerInt j (by have := Finset.mem_range.mp hj; omega) d ⟨hd.le,small⟩).smul (d^j)
  have eq : L.toTaylor.observe (∫ y, tail y ∂L.nativeMeasure) = full - approx := by
    simp only [full,approx,tail,integral_sub (sourceInt d hd small) (integrable_finsetSum _ ci),
      integral_finsetSum _ ci,integral_smul,map_sub,map_sum,map_smul] <;> rfl
  have point : ∀ᵐ y ∂L.nativeMeasure, ‖tail y‖ ≤ scale * envelope y := by
    filter_upwards [density d hd small] with y dom
    let x := L.shiftedCenter y d
    let w := L.siteIntensity t x * L.centerJacobian x
    let kernels := fun j ↦ ∫ θ, L.kernelCoefficient j x y θ ∂L.siteLaw x
    let phys := ∫ θ, L.physicalKernel x y θ d ∂L.siteLaw x
    have priced : ‖phys - ∑ j ∈ s, d^j • kernels j‖ ≤ scale * ∫ θ, (angles d hd small y).majorant θ ∂L.siteLaw x :=
      (angles d hd small y).remainder hc hd small
    have combine : (∑ j ∈ s, d^j • term j y) = w • (∑ j ∈ s, d^j • kernels j) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact smul_comm _ _ _
    change ‖w • phys - ∑ j ∈ s, d^j • term j y‖ ≤ _
    rw [combine]
    have distribute : w • phys - w • (∑ j ∈ s, d^j • kernels j) =
        w • (phys - ∑ j ∈ s, d^j • kernels j) := by
      apply ContinuousLinearMap.ext
      intro v
      change w * phys v - w * ((∑ j ∈ s, d^j • kernels j) v) =
        w * (phys v - (∑ j ∈ s, d^j • kernels j) v)
      ring
    rw [distribute,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |w| * (scale * ∫ θ, (angles d hd small y).majorant θ ∂L.siteLaw x) :=
        mul_le_mul_of_nonneg_left priced (abs_nonneg _)
      _ = scale * (|w| * ∫ θ, (angles d hd small y).majorant θ ∂L.siteLaw x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dom (by dsimp [scale]; positivity)
  have first : ‖full-approx‖ ≤ angularPrice*d^(q+1) := by
    rw [← eq]
    apply (L.toTaylor.observe.le_opNorm _).trans
    have raw := norm_integral_le_of_norm_le (envelopeInt.const_mul scale) point
    rw [integral_const_mul] at raw
    calc
      _ ≤ ‖L.toTaylor.observe‖ * (scale * ∫ y, envelope y ∂L.nativeMeasure) :=
        mul_le_mul_of_nonneg_left raw (norm_nonneg _)
      _ = _ := by dsimp [angularPrice,scale]; ring
  have second : ‖approx-Taylor‖ ≤ centerPrice*d^(q+1) :=
    L.toTaylor.centerOperator_remainder t q hc major majorInt smooth centerBound centerInt coefficientInt d ⟨hd.le,small⟩
  calc
    ‖full-Taylor‖ ≤ ‖full-approx‖ + ‖approx-Taylor‖ := by simpa only [dist_eq_norm] using dist_triangle full approx Taylor
    _ ≤ angularPrice*d^(q+1) + centerPrice*d^(q+1) := add_le_add first second
    _ = _ := by ring

end FullSource
end CriticalEmbedding.Endpoint
end
