import CriticalEmbedding.Endpoint.SpatialPrimaryQuadrature
import CriticalEmbedding.SignedPencils.P04.NativeSpectralSampling
import CriticalEmbedding.SignedPencils.P04.NativeShapeFrames
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

/-!
# The native angular ground field on its elected physical window

Compatible right covectors have the same reconstructed normal coefficient
for any positive auxiliary stress metric. Thus the actual chart metric can
vary with the center even if a fixed metric was used to find the ordinary
sheet. The two complex-column components, the matrix Hessian and the
spectral ratio are compared before the angular integration.
-/

noncomputable section
open Set Metric Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open GlobalEmbedding.Upgrade
open scoped Topology ContDiff BigOperators Classical NNReal ENNReal InnerProductSpace Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open Convergence Convergence.Smoothing GaussianPrimary Correction.Phase1 Installation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section Metric

variable {V S N «ι» : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [Fintype «ι»] [DecidableEq «ι»]

theorem native_ground_row_metric (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (onto : Function.Surjective C) (G J : S ≃L[ℝ] StrongDual ℝ S)
    (pg : ∀ q : S, q ≠ 0 → 0 < G q q) (pj : ∀ q : S, q ≠ 0 → 0 < J q q)
    (ξ b : StrongDual ℝ V) (null : mixedStressPencil j C ξ b = 0) :
    metricRowCoefficient G C (mixedStressCovector j ξ b) =
      metricRowCoefficient J C (mixedStressCovector j ξ b) :=
  metricRowCoefficient_independent G J pg pj C onto _ ((mem_mixedStressPencil_ker_iff j C ξ b).mp null)

theorem native_ground_table_metric (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (onto : Function.Surjective C) (G J : S ≃L[ℝ] StrongDual ℝ S)
    (pg : ∀ q : S, q ≠ 0 → 0 < G q q) (pj : ∀ q : S, q ≠ 0 → 0 < J q q)
    (e : Module.Basis «ι» ℝ V) (dC : V →L[ℝ] S →L[ℝ] N)
    (ξ b : StrongDual ℝ V) (null : mixedStressPencil j C ξ b = 0) (left : Fin 2 → S) :
    fullShapeJetTable j G e (C,dC) ξ b left = fullShapeJetTable j J e (C,dC) ξ b left := by
  unfold fullShapeJetTable fullShapeJetTableFor
  rw [native_ground_row_metric j C onto G J pg pj ξ b null]

theorem native_ground_pair_metric (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (onto : Function.Surjective C) (G J : S ≃L[ℝ] StrongDual ℝ S)
    (pg : ∀ q : S, q ≠ 0 → 0 < G q q) (pj : ∀ q : S, q ≠ 0 → 0 < J q q)
    (e : Module.Basis «ι» ℝ V) (dC : V →L[ℝ] S →L[ℝ] N)
    (ξ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (left : Fin 2 → S)
    (null : ∀ i, mixedStressPencil j C ξ (b i) = 0) :
    nativePhysicalPair j G e C dC ξ b left = nativePhysicalPair j J e C dC ξ b left := by
  have eq := funext fun i ↦ native_ground_table_metric j C onto G J pg pj e dC ξ (b i) (null i) left
  exact congrArg (fun f : Fin 2 → Matrix «ι» (Fin 2) ℝ × Matrix «ι» (Fin 2) ℝ ↦
    (openedRightTable (fun i ↦ (f i).1),openedRightTable (fun i ↦ (f i).2))) eq

theorem native_ground_ratio_metric (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (onto : Function.Surjective C) (G J : S ≃L[ℝ] StrongDual ℝ S)
    (pg : ∀ q : S, q ≠ 0 → 0 < G q q) (pj : ∀ q : S, q ≠ 0 → 0 < J q q)
    (e : Module.Basis «ι» ℝ V) (dC : V →L[ℝ] S →L[ℝ] N)
    (ξ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (left : Fin 2 → S)
    (null : ∀ i, mixedStressPencil j C ξ (b i) = 0) (H : Matrix «ι» «ι» ℂ) :
    nativePhysicalRatio j G e C dC ξ b left H = nativePhysicalRatio j J e C dC ξ b left H := by
  unfold nativePhysicalRatio
  rw [native_ground_pair_metric j C onto G J pg pj e dC ξ b left null]

theorem native_ground_sample_metric (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N)
    (onto : Function.Surjective C) (G J : S ≃L[ℝ] StrongDual ℝ S)
    (pg : ∀ q : S, q ≠ 0 → 0 < G q q) (pj : ∀ q : S, q ≠ 0 → 0 < J q q)
    (e : Module.Basis «ι» ℝ V) (dC : V →L[ℝ] S →L[ℝ] N)
    (ξ : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (left : Fin 2 → S) (H : Matrix «ι» «ι» ℂ)
    (sample : NativePhysicalSampleAt j G e C dC ξ b left H) :
    NativePhysicalSampleAt j J e C dC ξ b left H := by
  have null := sample.1
  have pair := native_ground_pair_metric j C onto G J pg pj e dC ξ b left null
  have ratio := native_ground_ratio_metric j C onto G J pg pj e dC ξ b left null H
  unfold NativePhysicalSampleAt at sample ⊢
  rw [← pair,← ratio]
  exact sample

end Metric

section Fiber

variable {n k : ℕ} {M S Z : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
local notation "Cov" => StrongDual ℝ S
local notation "Mark" => X × Z
variable {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ} («D» : NormalMeanChart S k F e σ)

/-- A local realization of the physical crossing. The data include both
the rate used for the Haar purchase and the actual material frame on its
guard. The source radius is measured in its pre-elected angular chart. -/
structure NativeAngularField («D» : NormalMeanChart S k F e σ) (basis : Module.Basis (Fin n) ℝ X)
    (dC : X → X →L[ℝ] S →L[ℝ] E k) (ξ : Mark → StrongDual ℝ X)
    (o : Mark) where
  guard : Set Mark
  isOpen_guard : IsOpen guard
  anchor : o ∈ guard
  inDomain : ∀ p ∈ guard, p.1 ∈ «D».domain
  right : Mark → Fin 2 → StrongDual ℝ X
  left : Mark → Fin 2 → S
  hessian : Mark → Matrix (Fin n) (Fin n) ℂ
  face : ContDiffOn ℝ ∞ ξ guard
  smoothRight : ∀ l, ContDiffOn ℝ ∞ (fun p ↦ right p l) guard
  smoothLeft : ∀ l, ContDiffOn ℝ ∞ (fun p ↦ left p l) guard
  smoothHessian : ContDiffOn ℝ ∞ hessian guard
  physical : ∀ p ∈ guard, NativePhysicalSampleAt «D».stress («D».metric p.1) basis («D».row p.1) (dC p.1)
    (ξ p) (right p) (left p) (hessian p)


/-- A joint physical field together with the complete local Haar estimate.
A cell that has already purchased one fixed original angular support can
also use the field independently of this stronger purchase. -/
structure NativeAngularGround («D» : NormalMeanChart S k F e σ) (basis : Module.Basis (Fin n) ℝ X)
    (dC : X → X →L[ℝ] S →L[ℝ] E k) (ξ : Mark → StrongDual ℝ X)
    (μ : Measure Z) (o : Mark) extends NativeAngularField «D» basis dC ξ o where
  purchase : ∀ K : Set Z, IsCompact K → NativeHaarSampling μ
    (fun p : Mark ↦ nativePhysicalRatio «D».stress («D».metric p.1) basis («D».row p.1) (dC p.1) (ξ p)
      (right p) (left p) (hessian p)) o.1 o.2 guard K

/-- The purchase on a guard is unchanged when the rate is identified
there. This does not impose equality on unused angles or on another
sheet of the discriminant. -/
theorem nativeHaarSampling_congr {ν : Measure Z} {R S : Mark → ℝ} {x : X} {z : Z} {U : Set Mark}
    {K : Set Z} (same : EqOn R S U) (h : NativeHaarSampling ν R x z U K) :
    NativeHaarSampling ν S x z U K := by
  obtain ⟨O,W,cap,C,N,op,hx,wo,hz,hc,hC,fee⟩ := h
  refine ⟨O,W,cap,C,N,op,hx,wo,hz,hc,hC,?_⟩
  intro p hp b hb a ha hcap
  obtain ⟨maps,all⟩ := fee p hp b hb a ha hcap
  refine ⟨maps,?_⟩
  intro L meas sub w «D» bound
  let law := (ν.restrict L).withDensity w
  let rr := fun θ : Z ↦ R (p,b+a • θ)
  let ss := fun θ : Z ↦ S (p,b+a • θ)
  have sites : ∀ᵐ θ ∂law, θ ∈ L := (withDensity_absolutelyContinuous (ν.restrict L) w).ae_le (ae_restrict_mem meas)
  have eq : rr =ᵐ[law] ss := sites.mono fun _ hθ ↦ same (maps (sub hθ))
  have ⟨hm,hp',bad⟩ := all L meas sub w «D» bound
  refine ⟨hm.congr eq,?_,?_⟩
  · exact (Measure.map_congr eq) ▸ hp'
  · intro ε le0 le1
    have sets : {θ | ∃ j : ℕ, 0 < j ∧ ∃ t : ℤ, |(j:ℝ)*rr θ-(t:ℝ)| < ε/(j:ℝ)^2} =ᵐ[law]
        {θ | ∃ j : ℕ, 0 < j ∧ ∃ t : ℤ, |(j:ℝ)*ss θ-(t:ℝ)| < ε/(j:ℝ)^2} :=
      eq.mono fun _ hr ↦ by simp only [mem_setOf_eq,hr]
    exact (measure_congr sets) ▸ bad ε le0 le1

/-- Uniformity in the whole compact angular body is obtained before
either component of the center or the affine scale is selected. -/
theorem exists_native_affine_body_scale (K : Set Z) (compact : IsCompact K) (o : Mark)
    (r : ℝ) (pos : 0 < r) :
    ∃ a₀ > 0, ∀ x ∈ ball o.1 (r/4), ∀ b ∈ ball o.2 (r/4),
      ∀ a : ℝ, 0 < a → a ≤ a₀ → MapsTo (fun θ : Z ↦ (x,b+a • θ)) K (ball o r) := by
  obtain ⟨M,bound⟩ := compact.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let B := |M|+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(r/4)/B,div_pos (by positivity) hB,?_⟩
  intro x hx b hb a ha small θ ht
  have hθ : ‖θ‖ ≤ B := by
    have h := bound θ ht
    change ‖θ‖ ≤ M at h
    dsimp [B]
    linarith [le_abs_self M]
  have hs : a*B ≤ r/4 := (le_div_iff₀ hB).mp small
  have term : ‖a • θ‖ ≤ r/4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hθ ha.le).trans hs
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨lt_trans hx (by linarith),?_⟩
  have hb' : ‖b-o.2‖ < r/4 := by simpa only [mem_ball,dist_eq_norm] using hb
  rw [dist_eq_norm]
  calc
    ‖(b+a • θ)-o.2‖ = ‖(b-o.2)+a • θ‖ := by congr 1; abel
    _ ≤ ‖b-o.2‖+‖a • θ‖ := norm_add_le _ _
    _ < r := by linarith

/-- Restrict a purchased native fiber to an inner material ball. The
elected compact angular body can have arbitrary diameter. The same
pushed measure and the same small-divisor fee work after shrinking
the two center windows and the single upper angular scale. -/
theorem nativeHaarSampling_inner {ν : Measure Z} {R : Mark → ℝ} {o : Mark} {U : Set Mark}
    {K : Set Z} (compact : IsCompact K) (r : ℝ) (pos : 0 < r)
    (purchase : NativeHaarSampling ν R o.1 o.2 U K) :
    NativeHaarSampling ν R o.1 o.2 (U ∩ ball o r) K := by
  obtain ⟨O,W,cap,C,N,oO,inO,oW,inW,hcap,hC,fees⟩ := purchase
  obtain ⟨a₀,apos,tube⟩ := exists_native_affine_body_scale K compact o r pos
  refine ⟨O ∩ ball o.1 (r/4),W ∩ ball o.2 (r/4),min cap a₀,C,N,oO.inter isOpen_ball,
    ⟨inO,mem_ball_self (by positivity)⟩,oW.inter isOpen_ball,⟨inW,mem_ball_self (by positivity)⟩,
    lt_min hcap apos,hC,?_⟩
  intro x hx b hb a ha small
  have band := fees x hx.1 b hb.1 a ha (small.trans (min_le_left _ _))
  exact ⟨fun θ ht ↦ ⟨band.1 ht,tube x hx.2 b hb.2 a ha (small.trans (min_le_right _ _)) ht⟩,band.2⟩

/-- Select the ground family in the original joint material and angular
coordinates of a physical crossing. The sole row derivative is the
derivative of «D».row itself. The Hessian and both fields are anchored at
their original values. -/
theorem exists_original_native_angular_ground {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (basis : Module.Basis (Fin n) ℝ X) (μ : Measure Z) [μ.IsAddHaarMeasure]
    (ξ : Mark → StrongDual ℝ X) (U : Set Mark) (op : IsOpen U)
    (p₀ : X) (base : p₀ ∈ «D».domain) (Ψ : P → Z) (curve : ℝ → P) (t₀ : ℝ)
    (inU : (p₀,Ψ (curve t₀)) ∈ U) (smoothξ : ContDiffOn ℝ ∞ ξ U)
    (corank : ∀ y ∈ U, Module.finrank ℝ (mixedStressPencil «D».stress («D».row y.1) (ξ y)).ker = 2)
    (dim : Module.finrank ℝ S = Module.finrank ℝ (E k)+Module.finrank ℝ X)
    (curveReg : DifferentiableAt ℝ curve t₀) (inverseReg : DifferentiableAt ℝ Ψ (curve t₀))
    (b : ℝ → Fin 2 → StrongDual ℝ X) (L : ℝ → Fin 2 → S) (H : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (trace : NativePhysicalCrossingTrace «D».stress («D».metric p₀) basis («D».row p₀) (fderiv ℝ «D».row p₀)
      (fun t ↦ ξ (p₀,Ψ (curve t))) b L H t₀) :
    ∃ G : NativeAngularGround «D» basis (fderiv ℝ «D».row) ξ μ (p₀,Ψ (curve t₀)),
      G.guard ⊆ U ∧ G.right (p₀,Ψ (curve t₀)) = b t₀ ∧ G.left (p₀,Ψ (curve t₀)) = L t₀ ∧
        G.hessian (p₀,Ψ (curve t₀)) = H t₀ := by
  let o : Mark := (p₀,Ψ (curve t₀))
  let inside := U ∩ Prod.fst ⁻¹' «D».domain
  have openI : IsOpen inside := op.inter («D».openDomain.preimage continuous_fst)
  have oi : o ∈ inside := ⟨inU,base⟩
  have source : ∀ᶠ y in 𝓝 o,
      ContDiffAt ℝ ∞ (fun y : Mark ↦ «D».row y.1) y ∧ ContDiffAt ℝ ∞ (fun y : Mark ↦ fderiv ℝ «D».row y.1) y ∧
        ContDiffAt ℝ ∞ ξ y ∧ Module.finrank ℝ (mixedStressPencil «D».stress («D».row y.1) (ξ y)).ker = 2 := by
    filter_upwards [openI.mem_nhds oi] with y hy
    have nh := «D».openDomain.mem_nhds hy.2
    exact ⟨(«D».rowSmooth.contDiffAt nh).comp y contDiffAt_fst,
      ((«D».rowSmooth.fderiv_of_isOpen «D».openDomain (m := ∞) (by simp)).contDiffAt nh).comp y contDiffAt_fst,
      smoothξ.contDiffAt (op.mem_nhds hy.1),corank y hy.1⟩
  obtain ⟨r,l,Q,haarDomain,openV,ov,ar,al,ah,geom,slope,_,sr,sl,sq⟩ :=
    smooth_joint_native_haar_of_physical_crossing «D».stress («D».metric p₀) («D».positive p₀ base) basis
      «D».row (fderiv ℝ «D».row) p₀ («D».onto p₀ base) dim μ ξ Ψ curve t₀ curveReg inverseReg source b L H trace
  let guard := haarDomain ∩ inside
  have opened : IsOpen guard := openV.inter openI
  have og : o ∈ guard := ⟨ov,oi⟩
  let raw := fun y : Mark ↦ nativePhysicalRatio «D».stress («D».metric p₀) basis («D».row y.1) (fderiv ℝ «D».row y.1)
    (ξ y) (r y) (l y) (Q y)
  let rate := fun y : Mark ↦ nativePhysicalRatio «D».stress («D».metric y.1) basis («D».row y.1) (fderiv ℝ «D».row y.1)
    (ξ y) (r y) (l y) (Q y)
  have same : EqOn raw rate guard := by
    intro y hy
    exact native_ground_ratio_metric «D».stress («D».row y.1) («D».onto y.1 hy.2.2) _ _ («D».positive p₀ base)
      («D».positive y.1 hy.2.2) basis _ _ _ _ (geom y hy.1).1 (Q y)
  have physical (y : Mark) (hy : y ∈ guard) :
      NativePhysicalSampleAt «D».stress («D».metric y.1) basis («D».row y.1) (fderiv ℝ «D».row y.1)
        (ξ y) (r y) (l y) (Q y) := by
    obtain ⟨right,left,sym,interp,pd,compatible,gram,_⟩ := geom y hy.1
    apply native_ground_sample_metric «D».stress («D».row y.1) («D».onto y.1 hy.2.2) («D».metric p₀) («D».metric y.1)
      («D».positive p₀ base) («D».positive y.1 hy.2.2)
    exact ⟨right,left,sym,interp,pd,compatible,gram,
      fun irr ↦ native_gaussian_correction_at_irrational basis (ξ y) _ _ (Q y) sym interp pd gram irr⟩
  have fee (K : Set Z) (ck : IsCompact K) : NativeHaarSampling μ rate o.1 o.2 guard K := by
    apply nativeHaarSampling_congr same
    have hraw : ContDiffAt ℝ ∞ raw o := (geom o ov).2.2.2.2.2.2.2
    exact CriticalEmbedding.Correction.SpectralSampling.exists_local_haar_sampling_window μ raw p₀ (Ψ (curve t₀))
      (fderiv ℝ Ψ (curve t₀) (deriv curve t₀)) opened og (hraw.of_le (by simp)) slope ck
  let result : NativeAngularGround «D» basis (fderiv ℝ «D».row) ξ μ o :=
    ⟨⟨guard,opened,og,fun _ h ↦ h.2.2,r,l,Q,smoothξ.mono (fun _ h ↦ h.2.1),
      fun j ↦ (sr j).mono inter_subset_left,fun j ↦ (sl j).mono inter_subset_left,
      sq.mono inter_subset_left,physical⟩,fee⟩
  exact ⟨result,fun _ h ↦ h.2.1,ar,al,ah⟩

namespace NativeAngularField

variable {«D»} {basis : Module.Basis (Fin n) ℝ (E n)} {dC : (E n) → (E n) →L[ℝ] S →L[ℝ] E k}
  {ξ : (E n × Z) → StrongDual ℝ (E n)} {μ : Measure Z} {o : (E n × Z)} (G : NativeAngularField «D» basis dC ξ o)

def realGround (j : Fin 2) (q : Mark) : V := «D».groundVector q.1 (ξ q) (G.right q j)

/-- No scalar normalization or frame choice takes place in this
smoothness proof; the derivative is of the actual lifted vector. -/
theorem realGround_smooth (j : Fin 2) : ContDiffOn ℝ ∞ (G.realGround j) G.guard := by
  have row : ContDiffOn ℝ ∞ (fun z ↦ metricRowRightInverse («D».metric z) («D».row z)) «D».domain :=
    (contMDiffOn_metricRowRightInverse «D».metric «D».row «D».metricSmooth.contMDiffOn «D».rowSmooth.contMDiffOn
      «D».positive «D».onto).contDiffOn
  have mixed : ContDiffOn ℝ ∞ (fun p : Mark ↦ mixedStressCovector «D».stress (ξ p) (G.right p j)) G.guard := by
    unfold mixedStressCovector
    exact G.face.clm_comp ((contractionKernelCovectorOperator «D».stress.toLinearMap).contDiff.comp_contDiffOn
      (G.smoothRight j))
  have coeff := mixed.clm_comp (row.comp contDiffOn_fst G.inDomain)
  let sharp := (InnerProductSpace.toDual ℝ (E k)).symm.toContinuousLinearEquiv
  have actual := («D».frameSmooth.comp contDiffOn_fst G.inDomain).clm_apply
    (sharp.toContinuousLinearMap.contDiff.comp_contDiffOn coeff)
  exact actual

theorem realGround_shape (j : Fin 2) {p : Mark} (hp : p ∈ G.guard) :
    let coeff := metricRowCoefficient («D».metric p.1) («D».row p.1) (mixedStressCovector «D».stress (ξ p) (G.right p j))
    coeff.comp («D».row p.1) = mixedStressCovector «D».stress (ξ p) (G.right p j) ∧
      G.realGround j p ∈ (LinearMap.range (fderiv ℝ (F ∘ (e.symm : X → M)) p.1).toLinearMap)ᗮ :=
  ⟨«D».groundVector_recovered (G.inDomain _ hp) _ _
      ((mem_normedMixedStressPencil_ker_iff _ _ _ _).mpr
        ((mem_mixedStressPencil_ker_iff _ _ _ _).mp ((G.physical p hp).1 j))),
    «D».groundVector_normal (G.inDomain _ hp) _ _⟩

/-- Read the Hessian pairing of the selected normal vector with its
original right covector. Both slots are in the native chart. -/
theorem realGround_hessian_pairing (j : Fin 2) {p : Mark} (hp : p ∈ G.guard)
    (u v : X) :
    let Fc := F ∘ (e.symm : X → M)
    σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ Fc) p.1 u v) (G.realGround j p) =
      (1/2 : ℝ) * (ξ p u * G.right p j v + ξ p v * G.right p j u) := by
  intro Fc
  let q := «D».stress.symm (symmetricSquareProduct X u v)
  let B := fderiv ℝ (fderiv ℝ Fc) p.1 u v
  let II := (LinearMap.range (fderiv ℝ Fc p.1).toLinearMap)ᗮ.starProjection B
  let c := metricRowCoefficient («D».metric p.1) («D».row p.1)
    (mixedStressCovector «D».stress (ξ p) (G.right p j))
  have recovered : c.comp («D».row p.1) =
      mixedStressCovector «D».stress (ξ p) (G.right p j) := (G.realGround_shape j hp).1
  have swap : inner ℝ B (G.realGround j p) = inner ℝ II (G.realGround j p) := by
    have h := Submodule.starProjection_inner_eq_zero B (G.realGround j p) (G.realGround_shape j hp).2
    rwa [inner_sub_left, sub_eq_zero] at h
  have shape : «D».row p.1 q = σ⁻¹ • («D».frame p.1).adjoint II :=
    «D».shape p.1 (G.inDomain p hp) u v
  have pair : inner ℝ II (G.realGround j p) = c ((«D».frame p.1).adjoint II) := by
    calc
      _ = inner ℝ ((«D».frame p.1).adjoint II) ((InnerProductSpace.toDual ℝ (E k)).symm c) :=
        ((«D».frame p.1).adjoint_inner_left _ II).symm
      _ = _ := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  calc
    _ = c («D».row p.1 q) := by rw [swap, pair, shape, map_smul, smul_eq_mul]
    _ = mixedStressCovector «D».stress (ξ p) (G.right p j) q :=
      DFunLike.congr_fun recovered q
    _ = _ := by
      dsimp only [q]
      rw [mixedStressCovector_apply, «D».stress.apply_symm_apply, contractionKernelCovectorEval_apply,
        contractionKernelQuotientMap_product]
      simp only [map_smul, map_add, smul_eq_mul] <;> ring!

/-- The first spatial Taylor coefficient of the moving ground vector
cancels the Hessian pairing of the frozen one. The angular parameter
and the right-column index stay fixed. -/
theorem realGround_first_transport (j : Fin 2) {p : Mark} (hp : p ∈ G.guard)
    (reg : DifferentiableAt ℝ (fderiv ℝ (F ∘ (e.symm : X → M))) p.1) (u v : X) :
    let Fc := F ∘ (e.symm : X → M)
    let N := fun y : X ↦ G.realGround j (y,p.2)
    σ⁻¹ * inner ℝ (fderiv ℝ Fc p.1 v) (fderiv ℝ N p.1 u) =
      -((1/2 : ℝ) * (ξ p u * G.right p j v + ξ p v * G.right p j u)) := by
  intro Fc N
  let move := fun y : X ↦ (y,p.2)
  have smooth : ContDiff ℝ ∞ move := contDiff_id.prodMk contDiff_const
  have mem : move p.1 ∈ G.guard := hp
  have dn : DifferentiableAt ℝ N p.1 :=
    (((G.realGround_smooth j).contDiffAt (G.isOpen_guard.mem_nhds mem)).comp p.1
      smooth.contDiffAt).differentiableAt (by simp)
  have hn : ∀ᶠ y in 𝓝 p.1, N y ∈ (LinearMap.range (fderiv ℝ Fc y).toLinearMap)ᗮ := by
    have tube : move ⁻¹' G.guard ∈ 𝓝 p.1 :=
      smooth.continuous.continuousAt.preimage_mem_nhds (G.isOpen_guard.mem_nhds mem)
    filter_upwards [tube] with y hy
    exact (G.realGround_shape j (p := move y) hy).2
  have da : DifferentiableAt ℝ (fun y ↦ fderiv ℝ Fc y v) p.1 :=
    reg.clm_apply (differentiableAt_const v)
  have zero := Installation.NormalStrain.normal_pairing_fderiv_zero Fc N p.1 v hn
  have sum : inner ℝ (fderiv ℝ Fc p.1 v) (fderiv ℝ N p.1 u) +
      inner ℝ (fderiv ℝ (fderiv ℝ Fc) p.1 u v) (G.realGround j p) = 0 := by
    have h : fderiv ℝ (fun y ↦ inner ℝ (fderiv ℝ Fc y v) (N y)) p.1 u = 0 := by
      rw [zero, ContinuousLinearMap.zero_apply]
    rw [fderiv_inner_apply ℝ da dn, fderiv_clm_apply reg (differentiableAt_const v)] at h
    simpa [N, add_comm] using h
  rw [eq_neg_iff_add_eq_zero.mpr sum, mul_neg]
  exact congrArg Neg.neg (G.realGround_hessian_pairing j hp u v)

/-- Coordinate realization of an entire smooth graph of complex
Hessians. The two arguments of the original form use one material
basis, with the chosen real or imaginary part applied at the end. -/
theorem hessianForm_smooth (coord : X ≃L[ℝ] (Fin n → ℝ)) (part : ℂ →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (fun p : Mark ↦ markHessianForm (G.hessian p) coord part) G.guard := by
  have entries (i j : Fin n) : ContDiffOn ℝ ∞ (fun p ↦ G.hessian p i j) G.guard :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp G.smoothHessian i) j)
  unfold markHessianForm materialPhaseBilinear
  fun_prop

theorem damping_definite (coord : X ≃L[ℝ] (Fin n → ℝ)) {p : Mark} (hp : p ∈ G.guard) :
    ∀ y : X, y ≠ 0 → 0 < markHessianForm (G.hessian p) coord Complex.imCLM y y := by
  obtain ⟨_,_,sym,_,pd,_⟩ := G.physical p hp
  exact markHessianForm_definite _ _ sym pd

end NativeAngularField
end Fiber

section Extension

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Multiplication by the patch cutoff extends an actual smooth field
to the whole parameter model, although the field's uncut values outside
the guard were never required to vary continuously. -/
theorem ground_cut_extension (O : Set U) (op : IsOpen O) (f : U → V) (reg : ContDiffOn ℝ ∞ f O)
    (χ : U → ℝ) (sm : ContDiff ℝ ∞ χ) (support : tsupport χ ⊆ O) :
    ContDiff ℝ ∞ (fun y ↦ χ y • f y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases inside : q ∈ O
  · exact sm.contDiffAt.smul (reg.contDiffAt (op.mem_nhds inside))
  · have away : q ∉ tsupport χ := fun h ↦ inside (support h)
    apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp away] with t zero
    simp [zero]

theorem exists_ground_cut {O : Set U} (op : IsOpen O) {o : U} (inside : o ∈ O) :
    ∃ r > 0, ∃ χ : U → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ O ∧
      ∀ p ∈ closedBall o r, χ =ᶠ[𝓝 p] fun _ ↦ 1 := by
  obtain ⟨R,rp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds inside)
  let χ : ContDiffBump o := ⟨R/2,3*R/4,by positivity,by linarith⟩
  have body : tsupport (χ : U → ℝ) ⊆ O := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change 3*R/4 < R; linarith)).trans sub
  refine ⟨R/4,by positivity,χ,χ.contDiff,body,?_⟩
  intro p hp
  apply χ.eventuallyEq_one_of_mem_ball
  exact lt_of_le_of_lt hp (by change R/4 < R/2; linarith)

end Extension

section GroundMenu

variable {n k : ℕ} {M S Z : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
local notation "Mark" => X × Z
variable {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ} {«D» : NormalMeanChart S k F e σ}
  {basis : Module.Basis (Fin n) ℝ (E n)} {dC : (E n) → (E n) →L[ℝ] S →L[ℝ] E k}
  {ξ : (E n × Z) → StrongDual ℝ (E n)} {μ : Measure Z} {o : (E n × Z)} (G : NativeAngularField «D» basis dC ξ o)

namespace NativeAngularField

/-- A true positive damping floor over the closed inner material window,
and the two true Riesz coefficients on a full neighborhood of each of
its points, define an actual B growing menu with one ground monomial.
The late source width is a separate argument of its mark. -/
theorem exists_ground_growing_primary (coord : X ≃L[ℝ] (Fin n → ℝ))
    (χx : X → ℝ) (supportχ : HasCompactSupport χx) (regχ : ContDiff ℝ ∞ χx)
    (weight : Mark → ℝ) (regw : ContDiffOn ℝ ∞ weight G.guard) :
    ∃ r > 0, ∃ T : GrowingPrimaryMenu (Fin 1) (ℝ × Mark) n,
      T.parameters = Icc (0:ℝ) 1 ×ˢ closedBall o r ∧
      T.cutoff = χx ∧ (∀ j, T.grade j = 0 ∧ ∀ l, T.powers j l = 0) ∧
      ∀ p ∈ closedBall o r, ∀ d : ℝ,
        T.mark (d,p) = ⟨d,weight p,ξ p,markHessianForm (G.hessian p) coord Complex.imCLM,
          markHessianForm (G.hessian p) coord Complex.reCLM,fun _ ↦ G.realGround 0 p,fun _ ↦ G.realGround 1 p⟩ := by
  obtain ⟨r,positive,cut,sc,body,one⟩ := exists_ground_cut G.isOpen_guard G.anchor
  let core := closedBall o r
  have included (p : Mark) (hp : p ∈ core) : p ∈ G.guard := by
    apply body
    apply subset_tsupport
    change cut p ≠ 0
    rw [(one p hp).eq_of_nhds]
    exact one_ne_zero
  let Q := fun p ↦ markHessianForm (G.hessian p) coord Complex.imCLM
  let R := fun p ↦ markHessianForm (G.hessian p) coord Complex.reCLM
  let raw := fun t : ℝ × Mark ↦ (⟨t.1,cut t.2 * weight t.2,cut t.2 • ξ t.2,
    cut t.2 • Q t.2,cut t.2 • R t.2,fun _ ↦ cut t.2 • G.realGround 0 t.2,
    fun _ ↦ cut t.2 • G.realGround 1 t.2⟩ : PolynomialMark (Fin 1) n (criticalDim n))
  have paid {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : Mark → A)
      (sf : ContDiffOn ℝ ∞ f G.guard) :
      ContDiff ℝ ∞ (fun t : ℝ × Mark ↦ cut t.2 • f t.2) :=
    (ground_cut_extension G.guard G.isOpen_guard f sf cut sc body).comp contDiff_snd
  have smooth : PolynomialMarkSmooth raw :=
    ⟨contDiff_fst,paid weight regw,paid ξ G.face,paid Q (G.hessianForm_smooth coord Complex.imCLM),
      paid R (G.hessianForm_smooth coord Complex.reCLM),fun _ ↦ paid _ (G.realGround_smooth 0),
      fun _ ↦ paid _ (G.realGround_smooth 1)⟩
  let K := Icc (0:ℝ) 1 ×ˢ core
  have compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨dampingFloor,pos,floor⟩ := exists_spatialGaussian_floor raw smooth K compact (by
    intro p hp y hy
    change 0 < (cut p.2 • Q p.2) y y
    rw [(one p.2 hp.2).eq_of_nhds,one_smul]
    exact G.damping_definite coord (included p.2 hp.2) y hy)
  let T : GrowingPrimaryMenu (Fin 1) (ℝ × Mark) n :=
    ⟨raw,smooth,χx,supportχ,regχ,fun i ↦ (ContinuousLinearMap.proj i).comp coord.toContinuousLinearMap,
      fun _ ↦ 0,fun _ _ ↦ 0,K,compact,dampingFloor,pos,floor⟩
  refine ⟨r,positive,T,rfl,rfl,fun _ ↦ ⟨rfl,fun _ ↦ rfl⟩,?_⟩
  intro p hp d
  simp only [T,raw,(one p hp).eq_of_nhds,one_mul,one_smul,Q,R]

end NativeAngularField

namespace NativeAngularGround

variable (G' : NativeAngularGround «D» basis dC ξ μ o)

/-- One compact material core simultaneously carries the original
angular Haar estimates and the distinct real and imaginary physical seeds.
The lower Gaussian bound is already part of the elected growing menu.
The angular source body may be chosen after the menu and its core. -/
theorem exists_purchased_ground_primary (coord : X ≃L[ℝ] (Fin n → ℝ))
    (χ : X → ℝ) (hc : HasCompactSupport χ) (sc : ContDiff ℝ ∞ χ)
    (w : Mark → ℝ) (sw : ContDiffOn ℝ ∞ w G'.guard) :
    ∃ r > 0, ∃ T : GrowingPrimaryMenu (Fin 1) (ℝ × Mark) n,
      T.parameters = Icc (0:ℝ) 1 ×ˢ closedBall o r ∧ T.cutoff = χ ∧
      (∀ j, T.grade j = 0 ∧ ∀ l, T.powers j l = 0) ∧
      (∀ p ∈ closedBall o r, ∀ d : ℝ,
        T.mark (d,p) = ⟨d,w p,ξ p,markHessianForm (G'.hessian p) coord Complex.imCLM,
          markHessianForm (G'.hessian p) coord Complex.reCLM,fun _ ↦ G'.toNativeAngularField.realGround 0 p,
          fun _ ↦ G'.toNativeAngularField.realGround 1 p⟩) ∧
      ∀ K : Set Z, IsCompact K → NativeHaarSampling μ
        (fun p : Mark ↦ nativePhysicalRatio «D».stress («D».metric p.1) basis («D».row p.1)
          (dC p.1) (ξ p) (G'.right p) (G'.left p) (G'.hessian p))
        o.1 o.2 (G'.guard ∩ ball o r) K := by
  obtain ⟨r,pos,T,body,cut,degree,material⟩ := G'.toNativeAngularField.exists_ground_growing_primary coord χ hc sc w sw
  exact ⟨r,pos,T,body,cut,degree,material,fun K compact ↦
    nativeHaarSampling_inner compact r pos (G'.purchase K compact)⟩

end NativeAngularGround
end GroundMenu

section AngularLaw

variable {n k : ℕ} {M : Type*} {S : Type} {Z : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Mark" => X × Z
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
variable {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ} {«D» : NormalMeanChart S k F e σ}
  {basis : Module.Basis (Fin n) ℝ (E n)} {dC : (E n) → (E n) →L[ℝ] S →L[ℝ] E k}
  {ξ : (E n × Z) → StrongDual ℝ (E n)} {μ : Measure Z} [μ.IsAddHaarMeasure] {o : (E n × Z)}
  (G : NativeAngularField «D» basis dC ξ o)

namespace NativeAngularField

/-- Realize one patch's column on the *whole* compact native parameter
body. Restriction to the chart, all angle dependence and the two weights
are distinct: the law density weights the measure, the scalar inside
the physical mark weights its own tensor. -/
def fiberMenu {μ : Measure Z} [μ.IsAddHaarMeasure] (K : Set Z) (compact : IsCompact K) (x : X) (hx : x ∈ «D».domain)
    (b : Z) (a : ℝ) (maps : MapsTo (fun θ : Z ↦ (x,b+a • θ)) K G.guard)
    (weight : K → ℝ≥0) (cw : Continuous weight) (scalar : K → ℝ) (cs : Continuous scalar)
    (coord : X ≃L[ℝ] (Fin n → ℝ)) {dim : ℕ} (frame : («D».row x).ker ≃L[ℝ] E dim) (J : ℝ) :
    PhysicalMeanMenu «D» x hx K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let ν := compactMaterialHaar K μ
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec K μ compact).1
  let law := ν.withDensity (fun θ ↦ (weight θ : ℝ≥0∞))
  have finite : IsFiniteMeasure law := compactMaterialHaar_weight_finite ν weight cw
  let z := fun θ : K ↦ (x,b+a • θ.val)
  have cz : Continuous z := continuous_const.prodMk (continuous_const.add (continuous_subtype_val.const_smul a))
  have inside (θ : K) : z θ ∈ G.guard := maps θ.property
  have pull {Y : Type} [TopologicalSpace Y] (f : Mark → Y) (cont : ContinuousOn f G.guard) :
      Continuous (fun θ : K ↦ f (z θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (cont.continuousAt (G.isOpen_guard.mem_nhds (inside θ))).comp cz.continuousAt
  let Q := fun θ ↦ markHessianForm (G.hessian (z θ)) coord Complex.imCLM
  exact nativeComplexMenu «D» x hx (N := 1) one_pos frame (fun _ ↦ law) (fun _ ↦ finite) J
    (fun _ θ ↦ ξ (z θ)) (fun _ θ ↦ G.right (z θ) 0) (fun _ θ ↦ G.right (z θ) 1)
    (fun _ ↦ Q) (fun _ ↦ scalar) (fun _ ↦ pull _ G.face.continuousOn)
    (fun _ ↦ pull _ (G.smoothRight 0).continuousOn) (fun _ ↦ pull _ (G.smoothRight 1).continuousOn)
    (fun _ ↦ pull _ (G.hessianForm_smooth coord Complex.imCLM).continuousOn) (fun _ ↦ cs)
    (fun _ θ ↦ G.damping_definite coord (inside θ))

/-- The finite Haar density in this formula is that of the selected
angular body. All cross components use the original unprojected column. -/
theorem fiberMenu_column (K : Set Z) (compact : IsCompact K) (x : X) (hx : x ∈ «D».domain)
    (b : Z) (a : ℝ) (maps : MapsTo (fun θ : Z ↦ (x,b+a • θ)) K G.guard)
    (weight : K → ℝ≥0) (cw : Continuous weight) (scalar : K → ℝ) (cs : Continuous scalar)
    (coord : X ≃L[ℝ] (Fin n → ℝ)) {dim : ℕ} (frame : («D».row x).ker ≃L[ℝ] E dim) (J : ℝ) :
    let P := G.fiberMenu (μ := μ) K compact x hx b a maps weight cw scalar cs coord frame J
    let j : Fin P.count := ⟨0,one_pos⟩
    P.law j = (compactMaterialHaar K μ).withDensity (fun θ ↦ (weight θ : ℝ≥0∞)) ∧
    (∀ θ : K, let p := (x,b+a • θ.val)
       P.mark j θ = «D».complexColumnMark x (ξ p) (G.right p 0) (G.right p 1)
         (J*nativeGaussianMass (markHessianForm (G.hessian p) coord Complex.imCLM)*scalar θ)) ∧
    ∀ u v : X, P.column j («D».stress.symm (symmetricSquareProduct X u v)) =
      ∫ θ : K, let p := (x,b+a • θ.val)
        (J*nativeGaussianMass (markHessianForm (G.hessian p) coord Complex.imCLM)*scalar θ)*
          (1/2:ℝ)*«D».groundEnergy x (ξ p) (G.right p 0) (G.right p 1)*(ξ p u*ξ p v)
          ∂((compactMaterialHaar K μ).withDensity (fun θ ↦ (weight θ : ℝ≥0∞))) := by
  intro P j
  refine ⟨rfl,fun _ ↦ rfl,?_⟩
  intro u v
  change «D».primaryColumn x (P.law j) (P.mark j) («D».stress.symm (symmetricSquareProduct X u v)) = _
  rw [NormalMeanChart.primaryColumn,ContinuousLinearMap.integral_apply (P.integrable j)]
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  exact «D».complexColumnMark_slot x _ _ _ _ u v

end NativeAngularField

namespace NativeAngularGround

variable (G' : NativeAngularGround «D» basis dC ξ μ o)

/-- An original compact Haar purchase elects the center and radius
windows before any particular material point or angle. Its column has
the physical mass under the original law, including the zero-law case. -/
theorem exists_original_fiber_menus (K : Set Z) (compact : IsCompact K)
    (coord : X ≃L[ℝ] (Fin n → ℝ)) :
    ∃ O : Set X, ∃ W : Set Z, ∃ cap > 0, IsOpen O ∧ o.1 ∈ O ∧ IsOpen W ∧ o.2 ∈ W ∧
      ∀ x ∈ O, ∀ b ∈ W, ∀ a ∈ Ioc (0:ℝ) cap, ∀ hx : x ∈ «D».domain,
      ∀ (weight : K → ℝ≥0), Continuous weight → ∀ (scalar : K → ℝ), Continuous scalar →
      ∀ {dim : ℕ} (frame : («D».row x).ker ≃L[ℝ] E dim) (J : ℝ),
      ∃ P : PhysicalMeanMenu «D» x hx K, ∃ j : Fin P.count,
        P.law j = (compactMaterialHaar K μ).withDensity (fun θ ↦ (weight θ : ℝ≥0∞)) ∧
        (∀ θ : K, let p := (x,b+a • θ.val)
          P.mark j θ = «D».complexColumnMark x (ξ p) (G'.right p 0) (G'.right p 1)
            (J*nativeGaussianMass (markHessianForm (G'.hessian p) coord Complex.imCLM)*scalar θ)) ∧
        ∀ u v : X, P.column j («D».stress.symm (symmetricSquareProduct X u v)) =
          ∫ θ : K, let p := (x,b+a • θ.val)
            (J*nativeGaussianMass (markHessianForm (G'.hessian p) coord Complex.imCLM)*scalar θ)*
              (1/2:ℝ)*«D».groundEnergy x (ξ p) (G'.right p 0) (G'.right p 1)*(ξ p u*ξ p v)
              ∂((compactMaterialHaar K μ).withDensity (fun θ ↦ (weight θ : ℝ≥0∞))) := by
  obtain ⟨O,W,cap,C,N,op,ox,ow,oz,pos,hc,all⟩ := G'.purchase K compact
  refine ⟨O,W,cap,pos,op,ox,ow,oz,?_⟩
  intro x hx b hb a ha inside weight cw scalar cs dim frame J
  let maps := (all x hx b hb a ha.1 ha.2).1
  let P := G'.toNativeAngularField.fiberMenu (μ := μ) K compact x inside b a maps weight cw scalar cs coord frame J
  let j : Fin P.count := ⟨0,one_pos⟩
  exact ⟨P,j,G'.toNativeAngularField.fiberMenu_column (μ := μ) K compact x inside b a maps
    weight cw scalar cs coord frame J⟩

end NativeAngularGround
end AngularLaw

section MarkedChart

variable {n k r : ℕ} {M S P K κ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Raw" => X × ((S →L[ℝ] E k) × (X →L[ℝ] S →L[ℝ] E k))
variable {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ} («D» : NormalMeanChart S k F e σ)

/-- The full material/shape jet that enters the native cell is evaluated
on the same normal chart as the Riesz lift, including its derivative. -/
def NormalMeanChart.nativeChartJet (x : X) : Raw := (x,(«D».row x,fderiv ℝ «D».row x))

theorem NormalMeanChart.nativeChartJet_smooth : ContDiffOn ℝ ∞ «D».nativeChartJet «D».domain :=
  contDiffOn_id.prodMk («D».rowSmooth.prodMk («D».rowSmooth.fderiv_of_isOpen «D».openDomain (m := ∞) (by simp)))

def NormalMeanChart.nativeCellPoint (c : NativeMarkedCell r X P X S (E k) (Fin n))
    (p : X × NativeMarkSource r c.d) : Raw × NativeMarkSource r c.d := («D».nativeChartJet p.1,p.2)

theorem NormalMeanChart.nativeCellPoint_smooth (c : NativeMarkedCell r X P X S (E k) (Fin n)) :
    ContDiffOn ℝ ∞ («D».nativeCellPoint c) (Prod.fst ⁻¹' «D».domain) :=
  («D».nativeChartJet_smooth.comp contDiffOn_fst (fun _ h ↦ h)).prodMk contDiffOn_snd

/-- Pull back the very cell whose original Haar law was purchased.
The physical frame, its section point, and the Hessian are left intact.
The positive auxiliary metric at the election point may differ from
the smooth stress metric used by the chart at another point. -/
def markedCellAngularField (basis : Module.Basis (Fin n) ℝ X) (x₀ : X) (hx : x₀ ∈ «D».domain)
    (s : NativeCubicCenter r «D».stress («D».metric x₀) basis («D».row x₀) (fderiv ℝ «D».row x₀) P K κ)
    (c : NativeMarkedCell r X P X S (E k) (Fin n)) (opened : IsOpen c.guard) (smooth : c.smoothOnGuard)
    {μ : Measure (NativeMarkSource r c.d)} {support : Set (NativeMarkSource r c.d)}
    (works : c.works «D».stress («D».metric x₀) basis s μ support («D».nativeChartJet x₀)) :
    NativeAngularField «D» basis (fderiv ℝ «D».row)
      (fun p ↦ s.chart (1,c.angle («D».nativeCellPoint c p)))
      (x₀,c.sectionPoint («D».nativeChartJet x₀)) := by
  let Z := NativeMarkSource r c.d
  let B := (Prod.fst : X × Z → X) ⁻¹' «D».domain
  let inc := «D».nativeCellPoint c
  let G := B ∩ inc ⁻¹' c.guard
  have ob : IsOpen B := «D».openDomain.preimage continuous_fst
  have reg : ContDiffOn ℝ ∞ inc B := «D».nativeCellPoint_smooth c
  have og : IsOpen G := isOpen_iff_mem_nhds.mpr fun p hp ↦
    inter_mem (ob.mem_nhds hp.1) ((reg.contDiffAt (ob.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
      (opened.mem_nhds hp.2))
  have track := reg.mono (show G ⊆ B from inter_subset_left)
  have inGuard : MapsTo inc G c.guard := fun _ h ↦ h.2
  have angle : ContDiffOn ℝ ∞ (fun p ↦ s.chart (1,c.angle (inc p))) G :=
    s.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (smooth.2.2.2.comp track inGuard))
  have samples := works.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨G,og,⟨hx,works.1⟩,fun _ h ↦ h.1,fun p ↦ c.right (inc p),fun p ↦ c.left (inc p),
    fun p ↦ c.hessian (inc p),angle,fun j ↦ (smooth.1 j).comp track inGuard,
    fun j ↦ (smooth.2.1 j).comp track inGuard,smooth.2.2.1.comp track inGuard,?_⟩
  intro p hp
  exact native_ground_sample_metric «D».stress («D».row p.1) («D».onto p.1 hp.1) («D».metric x₀) («D».metric p.1)
    («D».positive x₀ hx) («D».positive p.1 hp.1) basis _ _ _ _ _ (samples _ hp.2).1

end MarkedChart

section MarkedChartMenu

variable {n k r : ℕ} {M : Type*} {S : Type} {P K κ : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Raw" => X × ((S →L[ℝ] E k) × (X →L[ℝ] S →L[ℝ] E k))
variable {e : OpenPartialHomeomorph M (E n)} {F : M → E (criticalDim n)} {σ : ℝ} («D» : NormalMeanChart S k F e σ)

/-- An installed cubic center actually elects one smooth marked cell,
one chart ball and one growing Gaussian profile. Every angle of the
original compact source at every admitted center is inside its compact
material window. Its affine scale is capped before choosing any such
center or angle. All source marks are the two Gaussian quadratures of
the original row and derivative; the cell's spectral fees stay available
for its original law and section point. -/
theorem exists_original_cell_growing_ground (hr : 4 ≤ r) (basis : Module.Basis (Fin n) ℝ X)
    (dim : Module.finrank ℝ S = Module.finrank ℝ (E k)+Module.finrank ℝ X)
    (x₀ : X) (hx : x₀ ∈ «D».domain)
    (s : NativeCubicCenter r «D».stress («D».metric x₀) basis («D».row x₀) (fderiv ℝ «D».row x₀) P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X (TangentSpace 𝓘(ℝ,X) : M → Type _))
    (base : X → M) (regBase : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (compact : ∀ d, IsCompact (L d))
    (coord : X ≃L[ℝ] (Fin n → ℝ)) (χ : X → ℝ) (hc : HasCompactSupport χ) (sc : ContDiff ℝ ∞ χ)
    (amp : ∀ d, X × NativeMarkSource r d → ℝ) (regAmp : ∀ d, ContDiff ℝ ∞ (amp d)) :
    ∃ c : NativeMarkedCell r X P X S (E k) (Fin n), c.smoothOnGuard ∧ 0 < c.constant ∧
      ∃ T : GrowingPrimaryMenu (Fin 1) (ℝ × (X × NativeMarkSource r c.d)) n,
      ∃ ε > 0, ∃ a₀ > 0, a₀ ≤ c.scale ∧ T.cutoff = χ ∧
      (∀ j, T.grade j = 0 ∧ ∀ l, T.powers j l = 0) ∧
      ∀ x ∈ ball x₀ ε, ∃ inside : x ∈ «D».domain,
        c.works «D».stress («D».metric x₀) basis s (μ c.d) (L c.d) («D».nativeChartJet x) ∧
        ∀ a ∈ Ioc (0:ℝ) a₀,
        let p := fun θ ↦ (x,c.sectionPoint («D».nativeChartJet x)+a • θ)
        let t := fun θ ↦ «D».nativeCellPoint c (p θ)
        let ξ := fun θ ↦ s.chart (1,c.angle (t θ))
        (∀ θ ∈ L c.d, ∀ d ∈ Icc (0:ℝ) 1, (d,p θ) ∈ T.parameters ∧
          T.mark (d,p θ) = ⟨d,amp c.d (p θ),ξ θ,markHessianForm (c.hessian (t θ)) coord Complex.imCLM,
            markHessianForm (c.hessian (t θ)) coord Complex.reCLM,
            fun _ ↦ «D».groundVector x (ξ θ) (c.right (t θ) 0),
            fun _ ↦ «D».groundVector x (ξ θ) (c.right (t θ) 1)⟩) ∧
        ∀ (weight : L c.d → ℝ≥0), Continuous weight → ∀ (scalar : L c.d → ℝ), Continuous scalar →
        ∀ {dim : ℕ} (frame : («D».row x).ker ≃L[ℝ] E dim) (J : ℝ),
          ∃ P : PhysicalMeanMenu «D» x inside (L c.d), ∃ j : Fin P.count,
          P.law j = (compactMaterialHaar (L c.d) (μ c.d)).withDensity (fun θ ↦ (weight θ : ℝ≥0∞)) ∧
          (∀ θ : L c.d, P.mark j θ = «D».complexColumnMark x (ξ θ) (c.right (t θ) 0) (c.right (t θ) 1)
            (J*nativeGaussianMass (markHessianForm (c.hessian (t θ)) coord Complex.imCLM)*scalar θ)) ∧
          ∀ u v : X, P.column j («D».stress.symm (symmetricSquareProduct X u v)) =
            ∫ θ : L c.d, (J*nativeGaussianMass (markHessianForm (c.hessian (t θ)) coord Complex.imCLM)*scalar θ)*
              (1/2:ℝ)*«D».groundEnergy x (ξ θ) (c.right (t θ) 0) (c.right (t θ) 1)*(ξ θ u*ξ θ v)
              ∂((compactMaterialHaar (L c.d) (μ c.d)).withDensity (fun θ ↦ (weight θ : ℝ≥0∞))) := by
  obtain ⟨c,cap,cost,op,smooth,budget,hb,works⟩ :=
    exists_smooth_native_marked_cell hr «D».stress («D».metric x₀) («D».positive x₀ hx) basis dim
      («D».row x₀) (fderiv ℝ «D».row x₀) s g x₀ base regBase μ haar L compact
  let raw := «D».nativeChartJet
  let o := (x₀,c.sectionPoint (raw x₀))
  have atBase := works (raw x₀) (mem_ball_self hb)
  let G := markedCellAngularField «D» basis x₀ hx s c op smooth atBase
  obtain ⟨r₀,pos,T,body,cut,degree,seed⟩ :=
    G.exists_ground_growing_primary coord χ hc sc (amp c.d) (regAmp c.d).contDiffOn
  obtain ⟨h,hpos,tube⟩ := exists_native_affine_body_scale (L c.d) (compact c.d) o r₀ pos
  have rawCont : ContinuousAt raw x₀ := («D».nativeChartJet_smooth.contDiffAt («D».openDomain.mem_nhds hx)).continuousAt
  have sectionCont := atBase.2.1.continuousAt.comp rawCont
  have «near» : ∀ᶠ x in 𝓝 x₀, x ∈ «D».domain ∧ raw x ∈ ball (raw x₀) budget ∧
      x ∈ ball x₀ (r₀/4) ∧ c.sectionPoint (raw x) ∈ ball o.2 (r₀/4) := by
    have rawBall := ball_mem_nhds (raw x₀) hb
    have sectionBall := ball_mem_nhds o.2 (show 0 < r₀/4 by positivity)
    filter_upwards [«D».openDomain.mem_nhds hx, rawCont.preimage_mem_nhds rawBall,
      ball_mem_nhds x₀ (show 0 < r₀/4 by positivity),
      sectionCont.preimage_mem_nhds sectionBall] with x h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨ε,ep,window⟩ := Metric.mem_nhds_iff.mp «near»
  refine ⟨c,smooth,cost,T,ε,ep,min h c.scale,lt_min hpos cap,min_le_right _ _,cut,degree,?_⟩
  intro x hε
  have good := window hε
  have active := works _ good.2.1
  refine ⟨good.1,active,?_⟩
  intro a ha
  dsimp only
  constructor
  · intro θ hθ d hd
    let p := (x,c.sectionPoint (raw x)+a • θ)
    have inside : p ∈ closedBall o r₀ := ball_subset_closedBall
      (tube x good.2.2.1 _ good.2.2.2 a ha.1 (ha.2.trans (min_le_left _ _)) hθ)
    exact ⟨by rw [body]; exact ⟨hd,inside⟩,seed p inside d⟩
  · intro weight cw scalar cs dim frame J
    letI : (μ c.d).IsAddHaarMeasure := haar c.d
    let b := c.sectionPoint (raw x)
    have farm := active.2.2.2.2.2.2.2.2.2.2.2.2.2
    have maps : MapsTo (fun θ ↦ (x,b+a • θ)) (L c.d) G.guard := by
      intro θ ht
      exact ⟨good.1,(farm a ha.1 (ha.2.trans (min_le_right _ _))).1 ht⟩
    let P := G.fiberMenu (μ := μ c.d) (L c.d) (compact c.d) x good.1 b a maps
      weight cw scalar cs coord frame J
    exact ⟨P,⟨0,one_pos⟩,G.fiberMenu_column (μ := μ c.d) (L c.d) (compact c.d)
      x good.1 b a maps weight cw scalar cs coord frame J⟩

end MarkedChartMenu
end CriticalEmbedding.Endpoint
end
