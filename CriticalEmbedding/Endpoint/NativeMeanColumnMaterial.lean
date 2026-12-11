import Mathlib.Analysis.Normed.Module.HahnBanach
import CriticalEmbedding.Endpoint.NativeSelectedMeanCoefficients
import CriticalEmbedding.Endpoint.NativeKernelMaterial

/-!
# Smooth original angular mean columns

The Gaussian mass is the native volume integral, with its determinant
factor retained. The two real normal coefficients enter through the sum
of their squared norms. The possibly discontinuous choice used to encode
that sum by a single real polarization is never differentiated.

Angular integration uses the original finite measure on a compact body.
The entire affine angular map is differentiated at fixed normalized
angle. Its contraction parameter can equal zero; no inverse contraction
enters the joint derivatives. The same full unprojected column is then
read by the material kernel coordinates.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical NNReal ENNReal MatrixOrder ComplexOrder

namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing

section GaussianMass

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Positivity of the actual imaginary Hessian makes the native mass
smooth, including zero-dimensional physical coordinates. -/
theorem nativeHessian_standard_mass_smoothOn (O : Set Z)
    (H : Z → Matrix (Fin n) (Fin n) ℂ)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ H z i j) O)
    (sym : ∀ z∈O,(H z).transpose=H z)
    (pos : ∀ z∈O,(CriticalEmbedding.NewBatch06.phaseImaginaryWeight (H z)).PosDef) :
    ContDiffOn ℝ ∞ (fun z ↦ nativeGaussianMass
      (markHessianForm (H z) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)) O := by
  have entry (i j : Fin n) : ContDiffOn ℝ ∞ (fun z ↦ realDampingMatrix (H z) i j) O :=
    Complex.imCLM.contDiff.comp_contDiffOn (smooth i j)
  have det : ContDiffOn ℝ ∞ (fun z ↦ (realDampingMatrix (H z)).det) O := by
    simp only [Matrix.det_apply']
    fun_prop
  have positive (z : Z) (hz : z∈O) : 0 < (realDampingMatrix (H z)).det :=
    (realDampingMatrix_pos (H z) (sym z hz) (pos z hz)).det_pos
  have root := det.sqrt (fun z hz ↦ (positive z hz).ne')
  have quotient : ContDiffOn ℝ ∞
      (fun z ↦ Real.pi ^ ((n:ℝ)/2) / Real.sqrt (realDampingMatrix (H z)).det) O :=
    contDiffOn_const.div root (fun z hz ↦ (Real.sqrt_pos.mpr (positive z hz)).ne')
  exact quotient.congr fun z hz ↦ nativeHessian_standard_mass (H z) (sym z hz) (pos z hz)

end GaussianMass

/-- The forcing-jet conditions with an arbitrary material parameter space.
The derivative budget is the same JetBudget used on the physical chart. -/
structure MaterialForcingJet {Z B : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (N : ℕ) (v : {r : ℝ // 0 < r})
    (O K : Set Z) (f : Z → B) (C : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f O
  budget : Installation.NativeAccelerationJets.JetBudget N v O K f C

theorem materialForcingJet_iff_chart {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {N : ℕ} {v : {r : ℝ // 0 < r}} {O K : Set (E n)} {f : E n → B} {C : ℝ} :
    MaterialForcingJet N v O K f C ↔ ForcingJet N v O K f C :=
  ⟨fun h ↦ ⟨h.smooth, h.budget⟩, fun h ↦ ⟨h.smooth, h.budget⟩⟩

section OriginalCompactIntegral

variable {P Z B Θ : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- All actual observation jets follow from joint primitive regularity
on an open set containing the entire compact angular fiber. -/
def compactParameterObservation (W : Set (P × Z)) (openW : IsOpen W)
    (O : Set Z) (openO : IsOpen O) (f : P × Z → B) (smooth : ContDiffOn ℝ ∞ f W)
    (key : Θ → P) (continuousKey : Continuous key)
    (inside : ∀ z∈O,∀ θ,(key θ,z)∈W) (N : ℕ) : NativeMeanObservation Θ Z B N where
  domain := O
  openDomain := openO
  window := ∅
  compact := isCompact_empty
  inside := empty_subset _
  field θ z := f (key θ,z)
  regular θ := smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ inside z hz θ)
  joint q _ := by
    have jets := (PrimaryGaussianTransport.spatial_slice_jet_smoothOn f W openW smooth q).continuousOn
    have map : Continuous (fun t : Z × Θ ↦ (key t.2,t.1)) :=
      (continuousKey.comp continuous_snd).prodMk continuous_fst
    exact jets.comp map.continuousOn (fun t ht ↦ inside t.1 ht.1 t.2)

theorem compact_parameter_integral_smoothOn (ν : Measure Θ) [IsFiniteMeasure ν]
    (W : Set (P × Z)) (openW : IsOpen W) (O : Set Z) (openO : IsOpen O)
    (f : P × Z → B) (smooth : ContDiffOn ℝ ∞ f W)
    (key : Θ → P) (continuousKey : Continuous key)
    (inside : ∀ z∈O,∀ θ,(key θ,z)∈W) :
    ContDiffOn ℝ ∞ (fun z ↦ ∫ θ,f (key θ,z) ∂ν) O := by
  apply contDiffOn_infty.mpr
  intro N
  exact (compactParameterObservation W openW O openO f smooth key continuousKey inside N).mean_regular ν

theorem compact_parameter_integral_jet (ν : Measure Θ) [IsFiniteMeasure ν]
    (W : Set (P × Z)) (openW : IsOpen W) (O : Set Z) (openO : IsOpen O)
    (f : P × Z → B) (smooth : ContDiffOn ℝ ∞ f W)
    (key : Θ → P) (continuousKey : Continuous key)
    (inside : ∀ z∈O,∀ θ,(key θ,z)∈W) (q : ℕ) {z : Z} (hz : z∈O) :
    iteratedFDeriv ℝ q (fun x ↦ ∫ θ,f (key θ,x) ∂ν) z =
      ∫ θ,iteratedFDeriv ℝ q (fun x ↦ f (key θ,x)) z ∂ν := by
  exact (compactParameterObservation W openW O openO f smooth key continuousKey inside q).mean_jet ν q
    (by omega) hz

/-- The price of a finite set of observation orders is taken over the
compact product before the evaluation point or observation width.
The original angular mass remains explicit. -/
theorem exists_compact_parameter_integral_price (ν : Measure Θ) [IsFiniteMeasure ν]
    (W : Set (P × Z)) (openW : IsOpen W) (O : Set Z) (openO : IsOpen O)
    (f : P × Z → B) (smooth : ContDiffOn ℝ ∞ f W)
    (key : Θ → P) (continuousKey : Continuous key)
    (inside : ∀ z∈O,∀ θ,(key θ,z)∈W)
    (K : Set Z) (compact : IsCompact K) (inK : K⊆O) (N : ℕ) :
    ∃ C≥0, ∀ q≤N,∀ z∈K,
      ‖iteratedFDeriv ℝ q (fun x ↦ ∫ θ,f (key θ,x) ∂ν) z‖ ≤ C*ν.real univ := by
  classical
  let obs := compactParameterObservation W openW O openO f smooth key continuousKey inside N
  have product : IsCompact (K ×ˢ (univ : Set Θ)) := compact.prod isCompact_univ
  have regular (q : Fin (N+1)) : ContinuousOn
      (fun p : Z × Θ ↦ iteratedFDeriv ℝ q.val (fun x ↦ f (key p.2,x)) p.1)
      (K ×ˢ univ) :=
    (obs.joint q.val (by have := q.isLt; omega)).mono (fun p hp ↦ ⟨inK hp.1,hp.2⟩)
  choose bound bounded using fun q : Fin (N+1) ↦ product.exists_bound_of_continuousOn (regular q)
  let C := ∑ q : Fin (N+1), |bound q|
  have nonneg : 0≤C := Finset.sum_nonneg fun q _ ↦ abs_nonneg (bound q)
  have leC (q : Fin (N+1)) : bound q≤C := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (bound j)) (Finset.mem_univ q))
  refine ⟨C,nonneg,?_⟩
  intro q hq z hz
  rw [compact_parameter_integral_jet ν W openW O openO f smooth key continuousKey inside q (inK hz)]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun θ ↦ (bounded ⟨q,by omega⟩ (z,θ) ⟨hz,mem_univ θ⟩).trans (leC _)

theorem exists_compact_parameter_forcingJet (ν : Measure Θ) [IsFiniteMeasure ν]
    (W : Set (P × Z)) (openW : IsOpen W) (O : Set Z) (openO : IsOpen O)
    (f : P × Z → B) (smooth : ContDiffOn ℝ ∞ f W)
    (key : Θ → P) (continuousKey : Continuous key)
    (inside : ∀ z∈O,∀ θ,(key θ,z)∈W)
    (K : Set Z) (compact : IsCompact K) (inK : K⊆O) (N : ℕ) :
    ∃ C≥0,∀ v : {r : ℝ // 0<r},(v:ℝ)≤1 →
      MaterialForcingJet N v O K (fun z ↦ ∫ θ,f (key θ,z) ∂ν) (C*ν.real univ) := by
  obtain ⟨C,hC,paid⟩ := exists_compact_parameter_integral_price ν W openW O openO f smooth
    key continuousKey inside K compact inK N
  have reg := compact_parameter_integral_smoothOn ν W openW O openO f smooth key continuousKey inside
  refine ⟨C,hC,?_⟩
  intro v hv
  refine ⟨reg,reg.of_le (by simp),mul_nonneg hC measureReal_nonneg,?_⟩
  intro q hq z hz
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le hv)).trans (paid q hq z hz)

end OriginalCompactIntegral

section NativeGround

variable {n k : ℕ} {M S Z : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Mark" => X × Z
variable {e : OpenPartialHomeomorph M (E n)} {F : M → (E (criticalDim n))} {σ : ℝ}
  {«D» : NormalMeanChart S k F e σ}
  {basis : Module.Basis (Fin n) ℝ (E n)} {dC : (E n) → (E n) →L[ℝ] S →L[ℝ] E k}
  {ξ : (E n × Z) → StrongDual ℝ (E n)} {o : (E n × Z)}

namespace NativeAngularField

variable (G : NativeAngularField «D» basis dC ξ o)

def gaussianMass (p : Mark) : ℝ := nativeGaussianMass
  (markHessianForm (G.hessian p) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM)

theorem gaussianMass_smooth : ContDiffOn ℝ ∞ G.gaussianMass G.guard := by
  apply nativeHessian_standard_mass_smoothOn G.guard G.hessian
  · intro i j
    exact contDiffOn_pi.mp (contDiffOn_pi.mp G.smoothHessian i) j
  · intro p hp
    exact (G.physical p hp).2.2.1
  · intro p hp
    exact (G.physical p hp).2.2.2.2.1

theorem groundEnergy_smooth : ContDiffOn ℝ ∞
    (fun p : Mark ↦ «D».groundEnergy p.1 (ξ p) (G.right p 0) (G.right p 1)) G.guard := by
  have sr := G.realGround_smooth 0
  have si := G.realGround_smooth 1
  have sum := (sr.inner ℝ sr).add (si.inner ℝ si)
  apply sum.congr
  intro p _
  simp only [NormalMeanChart.groundEnergy,realGround,real_inner_self_eq_norm_sq]

/-- One original unit-intensity unprojected complex column. The branch
used by complexColumnMark disappears from this exact expression. -/
def unitColumn (p : Mark) : Cov :=
  (G.gaussianMass p*(1/2:ℝ)*«D».groundEnergy p.1 (ξ p) (G.right p 0) (G.right p 1)) •
    mixedStressCovector «D».stress (ξ p) (ξ p)

theorem unitColumn_smooth : ContDiffOn ℝ ∞ G.unitColumn G.guard := by
  have tensor : ContDiffOn ℝ ∞ (fun p : Mark ↦ mixedStressCovector «D».stress (ξ p) (ξ p)) G.guard := by
    unfold mixedStressCovector
    exact G.face.clm_comp ((contractionKernelCovectorOperator «D».stress.toLinearMap).contDiff.comp_contDiffOn G.face)
  exact ((G.gaussianMass_smooth.mul contDiffOn_const).mul G.groundEnergy_smooth).smul tensor


end NativeAngularField
end NativeGround

section AffineAngularColumn

variable {n k : ℕ} {M S Z : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Mark" => X × Z
local notation "Material" => X × (Z × ℝ)
local notation "Total" => Z × Material
variable {e : OpenPartialHomeomorph M (E n)} {F : M → (E (criticalDim n))} {σ : ℝ}
  {«D» : NormalMeanChart S k F e σ}
  {basis : Module.Basis (Fin n) ℝ (E n)} {dC : (E n) → (E n) →L[ℝ] S →L[ℝ] E k}
  {ξ : (E n × Z) → StrongDual ℝ (E n)} {o : (E n × Z)}

/-- The normalized angular coordinate is the first variable. The
material point includes both the physical center and the angular
center and radius. -/
def nativeAffineGroundPoint (p : Total) : Mark := (p.2.1,p.2.2.1+p.2.2.2 • p.1)

theorem nativeAffineGroundPoint_smooth : ContDiff ℝ ∞ (nativeAffineGroundPoint (n:=n) (Z:=Z)) := by
  unfold nativeAffineGroundPoint
  fun_prop

namespace NativeAngularField
variable (G : NativeAngularField «D» basis dC ξ o)

def affineColumnDomain (O : Set Material) : Set Total :=
  Prod.snd ⁻¹' O ∩ nativeAffineGroundPoint ⁻¹' G.guard

theorem affineColumnDomain_open (O : Set Material) (op : IsOpen O) : IsOpen (G.affineColumnDomain O) :=
  (op.preimage continuous_snd).inter (G.isOpen_guard.preimage nativeAffineGroundPoint_smooth.continuous)

def affineColumnRaw (J : Material → ℝ) (scalar density : Total → ℝ) (p : Total) : Cov :=
  ((J p.2*scalar p)*density p) • G.unitColumn (nativeAffineGroundPoint p)

theorem affineColumnRaw_smooth (O : Set Material) (J : Material → ℝ) (scalar density : Total → ℝ)
    (sJ : ContDiffOn ℝ ∞ J O)
    (ss : ContDiffOn ℝ ∞ scalar (G.affineColumnDomain O))
    (sw : ContDiffOn ℝ ∞ density (G.affineColumnDomain O)) :
    ContDiffOn ℝ ∞ (G.affineColumnRaw J scalar density) (G.affineColumnDomain O) := by
  have j : ContDiffOn ℝ ∞ (fun p : Total ↦ J p.2) (G.affineColumnDomain O) :=
    sJ.comp contDiffOn_snd (fun p (hp : p ∈ G.affineColumnDomain O) ↦ hp.1)
  have original : ContDiffOn ℝ ∞ (fun p : Total ↦ G.unitColumn (nativeAffineGroundPoint p))
      (G.affineColumnDomain O) :=
    G.unitColumn_smooth.comp nativeAffineGroundPoint_smooth.contDiffOn
      (fun p (hp : p ∈ G.affineColumnDomain O) ↦ hp.2)
  exact ((j.mul ss).mul sw).smul original

def affineColumnMean {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (key : Θ → Z)
    (J : Material → ℝ) (scalar density : Total → ℝ) (p : Material) : Cov :=
  ∫ θ,G.affineColumnRaw J scalar density (key θ,p) ∂ν

theorem affineColumnMean_smooth {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (key : Θ → Z) (ck : Continuous key) (O : Set Material) (op : IsOpen O)
    (J : Material → ℝ) (scalar density : Total → ℝ)
    (sJ : ContDiffOn ℝ ∞ J O)
    (ss : ContDiffOn ℝ ∞ scalar (G.affineColumnDomain O))
    (sw : ContDiffOn ℝ ∞ density (G.affineColumnDomain O))
    (inside : ∀ p∈O,∀ θ,nativeAffineGroundPoint (key θ,p)∈G.guard) :
    ContDiffOn ℝ ∞ (G.affineColumnMean ν key J scalar density) O :=
  compact_parameter_integral_smoothOn ν (G.affineColumnDomain O) (G.affineColumnDomain_open O op) O op
    (G.affineColumnRaw J scalar density) (G.affineColumnRaw_smooth O J scalar density sJ ss sw)
    key ck (fun p hp θ ↦ ⟨hp,inside p hp θ⟩)

theorem affineColumnMean_jet {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (key : Θ → Z) (ck : Continuous key) (O : Set Material) (op : IsOpen O)
    (J : Material → ℝ) (scalar density : Total → ℝ)
    (sJ : ContDiffOn ℝ ∞ J O)
    (ss : ContDiffOn ℝ ∞ scalar (G.affineColumnDomain O))
    (sw : ContDiffOn ℝ ∞ density (G.affineColumnDomain O))
    (inside : ∀ p∈O,∀ θ,nativeAffineGroundPoint (key θ,p)∈G.guard)
    (q : ℕ) {p : Material} (hp : p∈O) :
    iteratedFDeriv ℝ q (G.affineColumnMean ν key J scalar density) p =
      ∫ θ,iteratedFDeriv ℝ q (fun w ↦ G.affineColumnRaw J scalar density (key θ,w)) p ∂ν :=
  compact_parameter_integral_jet ν (G.affineColumnDomain O) (G.affineColumnDomain_open O op) O op
    (G.affineColumnRaw J scalar density) (G.affineColumnRaw_smooth O J scalar density sJ ss sw)
    key ck (fun p hp θ ↦ ⟨hp,inside p hp θ⟩) q hp


/-- Full mixed material derivatives are priced on an early compact set.
Taking that set to include a closed interval of angular contractions
prices every such contraction at once, including its zero endpoint. -/
theorem exists_affineColumnMean_price {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (key : Θ → Z) (ck : Continuous key) (O : Set Material) (op : IsOpen O)
    (J : Material → ℝ) (scalar density : Total → ℝ)
    (sJ : ContDiffOn ℝ ∞ J O)
    (ss : ContDiffOn ℝ ∞ scalar (G.affineColumnDomain O))
    (sw : ContDiffOn ℝ ∞ density (G.affineColumnDomain O))
    (inside : ∀ p∈O,∀ θ,nativeAffineGroundPoint (key θ,p)∈G.guard)
    (K : Set Material) (compact : IsCompact K) (inK : K⊆O) (N : ℕ) :
    ∃ C≥0,∀ v : {r : ℝ // 0<r},(v:ℝ)≤1 →
      MaterialForcingJet N v O K (G.affineColumnMean ν key J scalar density) (C*ν.real univ) :=
  exists_compact_parameter_forcingJet ν (G.affineColumnDomain O) (G.affineColumnDomain_open O op) O op
    (G.affineColumnRaw J scalar density) (G.affineColumnRaw_smooth O J scalar density sJ ss sw)
    key ck (fun p hp θ ↦ ⟨hp,inside p hp θ⟩) K compact inK N

end NativeAngularField
end AffineAngularColumn

section OriginalAngularMenu

variable {n k : ℕ} {M Z : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Mark" => X × Z
local notation "Material" => X × (Z × ℝ)
local notation "Total" => Z × Material
variable {e : OpenPartialHomeomorph M (E n)} {F : M → (E (criticalDim n))} {σ : ℝ}
  {«D» : NormalMeanChart S k F e σ}
  {basis : Module.Basis (Fin n) ℝ (E n)} {dC : (E n) → (E n) →L[ℝ] S →L[ℝ] E k}
  {ξ : (E n × Z) → StrongDual ℝ (E n)} {o : (E n × Z)}

namespace NativeAngularField
variable (G : NativeAngularField «D» basis dC ξ o)

theorem unitColumn_same (p : Mark) (J w : ℝ) :
    «D».primaryIntegrand p.1
      («D».complexColumnMark p.1 (ξ p) (G.right p 0) (G.right p 1) (J*G.gaussianMass p*w)) =
      (J*w) • G.unitColumn p := by
  rw [«D».complexColumnMark_value]
  dsimp only [unitColumn]
  rw [smul_smul]
  congr 1
  ring

/-- This is equality of the entire original physical covector column,
not merely its projection or its values on a selected diagonal. -/
theorem affineColumnMean_original (K : Set Z) (compact : IsCompact K)
    (μ : Measure Z) [μ.IsAddHaarMeasure] (p : Material) (hx : p.1∈«D».domain)
    (maps : MapsTo (fun θ : Z ↦ (p.1,p.2.1+p.2.2 • θ)) K G.guard)
    (weight : K → ℝ≥0) (cw : Continuous weight) (value : K → ℝ) (cv : Continuous value)
    {dim : ℕ} (frame : («D».row p.1).ker ≃L[ℝ] E dim)
    (J : Material → ℝ) (scalar density : Total → ℝ)
    (sameScalar : ∀ θ : K,scalar (θ.val,p)=value θ)
    (sameDensity : ∀ θ : K,density (θ.val,p)=(weight θ:ℝ)) :
    let menu := G.fiberMenu (μ:=μ) K compact p.1 hx p.2.1 p.2.2 maps weight cw value cv
      (EuclideanSpace.equiv (Fin n) ℝ) frame (J p)
    G.affineColumnMean (compactMaterialHaar K μ) ((↑) : K → Z) J scalar density p =
      menu.column ⟨0,one_pos⟩ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  intro menu
  have identities := G.fiberMenu_column (μ:=μ) K compact p.1 hx p.2.1 p.2.2 maps weight cw value cv
    (EuclideanSpace.equiv (Fin n) ℝ) frame (J p)
  change (∫ θ,G.affineColumnRaw J scalar density (θ.val,p) ∂compactMaterialHaar K μ) =
    «D».primaryColumn p.1 (menu.law ⟨0,one_pos⟩) (menu.mark ⟨0,one_pos⟩)
  rw [NormalMeanChart.primaryColumn,identities.1,integral_withDensity_eq_integral_smul₀ cw.aemeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  change G.affineColumnRaw J scalar density (θ.val,p) =
    weight θ • «D».primaryIntegrand p.1 (menu.mark ⟨0,one_pos⟩ θ)
  rw [identities.2.1 θ]
  let a : Mark := nativeAffineGroundPoint (θ.val,p)
  have actual : «D».primaryIntegrand p.1
      («D».complexColumnMark p.1 (ξ a) (G.right a 0) (G.right a 1)
        (J p*G.gaussianMass a*value θ)) = (J p*value θ) • G.unitColumn a :=
    G.unitColumn_same a (J p) (value θ)
  change G.affineColumnRaw J scalar density (θ.val,p)=
    weight θ • «D».primaryIntegrand p.1
      («D».complexColumnMark p.1 (ξ a) (G.right a 0) (G.right a 1) (J p*G.gaussianMass a*value θ))
  rw [actual]
  simp only [affineColumnRaw,sameScalar,sameDensity,NNReal.smul_def,smul_smul]
  congr 1
  ring

end NativeAngularField
end OriginalAngularMenu

section ProjectedMeanCoordinates

variable {n k dim : ℕ} {M S : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Cov" => StrongDual ℝ S
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  («D» : NormalMeanChart S k F e σ)

/-- The original stress metric is inverted as an operator. No new
inner product is substituted for the material metric. -/
theorem nativeMeanMetricInverse_smooth :
    ContDiffOn ℝ ∞ (fun z ↦ («D».metric z).symm.toContinuousLinearMap) «D».domain := by
  intro z hz
  simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using
    ((contDiffAt_map_inverse («D».metric z)).comp z
      («D».metricSmooth.contDiffAt («D».openDomain.mem_nhds hz))).contDiffWithinAt

theorem nativeMeanMetricProjection_smooth :
    ContDiffOn ℝ ∞ (fun z ↦ metricKernelProjection («D».metric z) («D».row z)) «D».domain := by
  apply (PrimaryGaussianTransport.nativeKernelProjector_smooth «D»).congr
  intro z _
  ext v
  rfl

variable {base : (E n)} (c : KernelAtlasChart «D».row («D».row base).ker base)
  (coordinates : («D».row base).ker ≃L[ℝ] E dim)

/-- Read the actual metric projection in the fixed model of one kernel
chart. The graph equivalence need not preserve the ambient inner product. -/
def nativeMeanGraphRead (z : X) : Cov →L[ℝ] E dim :=
  coordinates.toContinuousLinearMap.comp (c.coordinates.comp
    ((metricKernelProjection («D».metric z) («D».row z)).comp («D».metric z).symm.toContinuousLinearMap))

theorem nativeMeanGraphRead_smooth :
    ContDiffOn ℝ ∞ (nativeMeanGraphRead «D» c coordinates) «D».domain :=
  contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
    ((nativeMeanMetricProjection_smooth «D»).clm_comp (nativeMeanMetricInverse_smooth «D»)))


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothness includes the changing metric and the changing kernel;
all material parameters of the unprojected column remain present. -/
theorem nativeMeanGraphColumn_smooth (O : Set P) (center : P → X)
    (sc : ContDiffOn ℝ ∞ center O) (inside : MapsTo center O «D».domain)
    (column : P → Cov) (smooth : ContDiffOn ℝ ∞ column O) :
    ContDiffOn ℝ ∞ (fun p ↦ nativeMeanGraphRead «D» c coordinates (center p) (column p)) O :=
  ((nativeMeanGraphRead_smooth «D» c coordinates).comp sc inside).clm_apply smooth

/-- A finite family of genuine columns is read in the same fixed
model. These are the primitive columns used by the exponential moment
solver; no regularity of the selected intensity is an input here. -/
theorem nativeMeanGraphColumns_smooth {«ι» : Type*} (O : Set P) (center : P → X)
    (sc : ContDiffOn ℝ ∞ center O) (inside : MapsTo center O «D».domain)
    (column : P → «ι» → Cov) (smooth : ∀ j,ContDiffOn ℝ ∞ (fun p ↦ column p j) O) :
    ∀ j,ContDiffOn ℝ ∞ (fun p ↦ nativeMeanGraphRead «D» c coordinates (center p) (column p j)) O :=
  fun j ↦ nativeMeanGraphColumn_smooth «D» c coordinates O center sc inside (fun p ↦ column p j) (smooth j)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
variable {basis : Module.Basis (Fin n) ℝ (E n)} {dC : (E n) → (E n) →L[ℝ] S →L[ℝ] E k}
  {ξ : (E n) × Z → StrongDual ℝ (E n)} {o : (E n) × Z}

/-- The actual affine angular column is smooth after projection, for
every contraction in the chosen open material window, including zero. -/
theorem nativeMeanGraphAngularColumn_smooth (G : NativeAngularField «D» basis dC ξ o)
    {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (ν : Measure Θ) [IsFiniteMeasure ν] (key : Θ → Z) (ck : Continuous key)
    (O : Set (X × (Z × ℝ))) (op : IsOpen O) (centerInside : MapsTo Prod.fst O «D».domain)
    (J : X × (Z × ℝ) → ℝ) (scalar density : Z × (X × (Z × ℝ)) → ℝ)
    (sJ : ContDiffOn ℝ ∞ J O)
    (ss : ContDiffOn ℝ ∞ scalar (G.affineColumnDomain O))
    (sw : ContDiffOn ℝ ∞ density (G.affineColumnDomain O))
    (inside : ∀ p∈O,∀ θ,nativeAffineGroundPoint (key θ,p)∈G.guard) :
    ContDiffOn ℝ ∞ (fun p ↦ nativeMeanGraphRead «D» c coordinates p.1
      (G.affineColumnMean ν key J scalar density p)) O :=
  nativeMeanGraphColumn_smooth «D» c coordinates O Prod.fst contDiffOn_fst centerInside _
    (G.affineColumnMean_smooth ν key ck O op J scalar density sJ ss sw inside)

end ProjectedMeanCoordinates

section ProjectedMeanMenu

variable {n k dim : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Cov" => StrongDual ℝ S
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  («D» : NormalMeanChart S k F e σ)
variable {base : (E n)} (c : KernelAtlasChart «D».row («D».row base).ker base)
  (coordinates : («D».row base).ker ≃L[ℝ] E dim)

theorem nativeMeanGraphRead_same (z : X) (hz : z∈«D».domain) (cz : z∈c.domain) (H : Cov) :
    nativeMeanGraphRead «D» c coordinates z H =
      coordinates ((c.fiberEquiv z cz).symm («D».projectMean z hz H)) := by
  change coordinates (c.coordinates («D».projectMean z hz H : S)) = _
  rw [c.coordinates_eq z cz («D».projectMean z hz H)]

/-- This comparison is with the entire original named column, after
the original material projection and the same kernel chart. -/
theorem nativeMeanGraphRead_menu {Θ : Type*} [MeasurableSpace Θ]
    (z : X) (hz : z∈«D».domain) (cz : z∈c.domain)
    (menu : PhysicalMeanMenu «D» z hz Θ)
    (menuCoordinates : («D».row base).ker ≃L[ℝ] E menu.dim)
    (same : menu.coordinates = (c.fiberEquiv z cz).symm.trans menuCoordinates)
    (j : Fin menu.count) :
    nativeMeanGraphRead «D» c menuCoordinates z (menu.column j) = menu.vector j := by
  rw [nativeMeanGraphRead_same «D» c menuCoordinates z hz cz]
  simp only [PhysicalMeanMenu.vector,same,ContinuousLinearEquiv.trans_apply]

end ProjectedMeanMenu

section MovingTestPrices
open Function Installation Installation.NativeAccelerationJets
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 800000
variable {n J : ℕ} {width : {w : ℝ // 0 < w}} {U Z : Set (E n)}


/-- Centering on a convex window recovers a small jet at every order.
Only positive derivatives of the original projection are charged here. -/
theorem centered_variation_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (op : IsOpen U) (inside : Z ⊆ U) (convex : Convex ℝ Z)
    (b : {r : ℝ // 0 < r}) (fit : (width:ℝ) ≤ (b:ℝ)) (first : 1 ≤ J)
    (f : E n → V) (reg : ContDiffOn ℝ ∞ f U)
    (C : ℝ) (nn : 0 ≤ C)
    (paid : ∀ k : ℕ, 1 ≤ k → k ≤ J → ∀ y ∈ Z, (b:ℝ)^k * ‖iteratedFDeriv ℝ k f y‖ ≤ C)
    (c : E n) (hc : c ∈ Z) (r : ℝ) (bound : ∀ y ∈ Z, ‖y-c‖ ≤ r) :
    ForcingJet J width U Z (fun y ↦ f y - f c) (max (r/(b:ℝ)) ((width:ℝ)/(b:ℝ)) * C) := by
  have h : ContDiffOn ℝ ∞ (fun y ↦ f y - f c) U := reg.sub contDiffOn_const
  have ratio := div_nonneg width.property.le b.property.le
  refine ⟨h, h.of_le (by simp), mul_nonneg (ratio.trans (le_max_right _ _)) nn, ?_⟩
  intro k hk y hy
  have der (x : E n) (hx : x ∈ Z) : DifferentiableAt ℝ f x :=
    (reg.contDiffAt (op.mem_nhds (inside hx))).differentiableAt (by simp)
  cases k with
  | zero =>
    have price (x : E n) (hx : x ∈ Z) : ‖fderiv ℝ f x‖ ≤ C/(b:ℝ) := by
      apply (le_div_iff₀ b.property).mpr
      rw [mul_comm, ← norm_iteratedFDeriv_one]
      simpa only [pow_one] using paid 1 le_rfl first x hx
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    calc
      _ ≤ C/(b:ℝ) * ‖y-c‖ := convex.norm_image_sub_le_of_norm_fderiv_le der price hc hy
      _ ≤ C/(b:ℝ) * r := mul_le_mul_of_nonneg_left (bound y hy) (div_nonneg nn b.property.le)
      _ = r/(b:ℝ) * C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) nn
  | succ k =>
    have one : (width:ℝ)/(b:ℝ) ≤ 1 := (div_le_one b.property).mpr fit
    have small : ((width:ℝ)/(b:ℝ))^(k+1) ≤ (width:ℝ)/(b:ℝ) := by
      rw [pow_succ]
      exact mul_le_of_le_one_left ratio (pow_le_one₀ ratio one)
    have regK : ContDiffAt ℝ (k+1 : ℕ) f y :=
      (reg.contDiffAt (op.mem_nhds (inside hy))).of_le (by simp)
    change (width:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) (f - fun _ : E n ↦ f c) y‖ ≤ _
    rw [iteratedFDeriv_sub_apply regK (contDiffAt_const (c := f c)),
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (f c), Pi.zero_apply, sub_zero]
    calc
      _ = ((width:ℝ)/(b:ℝ))^(k+1) * ((b:ℝ)^(k+1) * ‖iteratedFDeriv ℝ (k+1) f y‖) := by
        rw [div_pow]
        field_simp [b.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul (small.trans (le_max_right _ _)) (paid (k+1) (by omega) hk y hy)
        (mul_nonneg (pow_nonneg b.property.le _) (norm_nonneg _)) (ratio.trans (le_max_right _ _))

private theorem moving_test_apply {S V : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {A : E n → S →L[ℝ] V} {v : E n → S}
    {C B : ℝ} (op : IsOpen U) (inside : Z ⊆ U) (ha : ForcingJet J width U Z A C)
    (hv : ForcingJet J width U Z v B) :
    ForcingJet J width U Z (fun y ↦ A y (v y)) ((2:ℝ)^J * C * B) :=
  ForcingJet.bilinear (V := S →L[ℝ] V) (P := S) (Q := V) op inside
    (ContinuousLinearMap.id ℝ (S →L[ℝ] V))
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := S →L[ℝ] V)) ha hv

/-- On the moving kernel, the physical right-inverse correction is exactly
minus the square of the change of projection. Even the two metrics can differ. -/
theorem moving_kernel_drift_eq_neg_square {S Q : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (met met₀ : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) (B B₀ : S →L[ℝ] Q)
    (onto : Function.Surjective B) (v : S) :
    let P := metricKernelProjection met B
    let P₀ := metricKernelProjection met₀ B₀
    let R₀ := metricRowRightInverse met₀ B₀
    (P-P₀) (R₀ ((B-B₀) (P v))) = -((P-P₀) ((P-P₀) (P v))) := by
  intro P P₀ R₀
  let k := P v
  have member : k ∈ B.ker := metricKernelProjection_mem met positive B onto v
  have bk : B k = 0 := member
  have pk : P k = k := metricKernelProjection_of_mem met B k member
  have innerDiff : (P-P₀) k = R₀ (B₀ k) := by
    rw [ContinuousLinearMap.sub_apply, pk]
    change k - (k - R₀ (B₀ k)) = R₀ (B₀ k)
    exact sub_sub_cancel _ _
  change (P-P₀) (R₀ ((B-B₀) k)) = -((P-P₀) ((P-P₀) k))
  have rows : (B-B₀) k = -B₀ k := by rw [ContinuousLinearMap.sub_apply, bk, zero_sub]
  rw [innerDiff, rows, map_neg, map_neg]

/-- Charge the same moving stress test twice against the variation jet.
The resulting fee is quadratic in the variation and linear in the test. -/
theorem moving_kernel_drift_jet {S Q : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (op : IsOpen U) (inside : Z ⊆ U)
    (met : E n → S ≃L[ℝ] StrongDual ℝ S) (met₀ : S ≃L[ℝ] StrongDual ℝ S)
    (B : E n → S →L[ℝ] Q) (B₀ : S →L[ℝ] Q)
    (positive : ∀ y ∈ U, ∀ v : S, v ≠ 0 → 0 < met y v v)
    (onto : ∀ y ∈ U, Function.Surjective (B y)) (C Δ : ℝ) (v : S) :
    let P := fun y ↦ metricKernelProjection (met y) (B y)
    let P₀ := metricKernelProjection met₀ B₀
    let R₀ := metricRowRightInverse met₀ B₀
    ForcingJet J width U Z P C →
    ForcingJet J width U Z (fun y ↦ P y-P₀) Δ →
    ForcingJet J width U Z (fun y ↦ (P y-P₀) (R₀ ((B y-B₀) (P y v))))
      (((2:ℝ)^J*Δ)^2 * ((2:ℝ)^J*C) * ‖v‖) := by
  intro P P₀ R₀ projection changeP
  have k := moving_test_apply op inside projection (ForcingJet.const v)
  have drift := ForcingJet.neg op inside
    (moving_test_apply op inside changeP (moving_test_apply op inside changeP k))
  rw [show ((2:ℝ)^J*Δ)^2 * ((2:ℝ)^J*C) * ‖v‖ =
    (2:ℝ)^J*Δ * ((2:ℝ)^J*Δ * ((2:ℝ)^J*C * ‖v‖)) by ring]
  apply ForcingJet.congr op inside drift
  intro y hy
  exact moving_kernel_drift_eq_neg_square (met y) met₀ (positive y hy) (B y) B₀ (onto y hy) v

/-- Cost of the three terms in the placed double return. A, R, B, H, and Δ
pay respectively for the carrier, kernel remainder, forcing row, homogeneous
row, and projection drift. The argument of either row is the same drift. -/
def doubleReturnResidualFee (J : ℕ) (A R B H Δ : ℝ) : ℝ :=
  2 * ((2:ℝ)^J * A * R) + (2:ℝ)^J * A * ((2:ℝ)^J * B * Δ) + 2 * ((2:ℝ)^J * H * Δ)

theorem double_return_residual_jet {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (op : IsOpen U) (inside : Z ⊆ U) (phase rem : E n → ℂ) (row hom : E n → S →L[ℝ] ℂ)
    (drift : E n → S) (A R B H Δ t : ℝ)
    (carrier : ForcingJet J width U Z phase A) (kernel : ForcingJet J width U Z rem (R*t))
    (forcing : ForcingJet J width U Z row B) (stress : ForcingJet J width U Z hom H)
    (slide : ForcingJet J width U Z drift (Δ*t)) :
    ForcingJet J width U Z (fun y ↦ 2*phase y*rem y + phase y*row y (drift y) - 2*hom y (drift y))
      (doubleReturnResidualFee J A R B H Δ*t) := by
  have first := ForcingJet.bilinear op inside (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) carrier kernel
  have second := ForcingJet.bilinear op inside (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) carrier (moving_test_apply op inside forcing slide)
  have third := moving_test_apply op inside stress slide
  have bill := ForcingJet.sub op inside
    (ForcingJet.add op inside (ForcingJet.scale op inside 2 first) second) (ForcingJet.scale op inside 2 third)
  have cost : doubleReturnResidualFee J A R B H Δ*t =
      |(2:ℝ)| * ((2:ℝ)^J*A*(R*t)) + (2:ℝ)^J*A*((2:ℝ)^J*B*(Δ*t)) +
        |(2:ℝ)| * ((2:ℝ)^J*H*(Δ*t)) := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold doubleReturnResidualFee
    ring
  rw [cost]
  apply ForcingJet.congr op inside bill
  intro y _
  change 2*phase y*rem y + phase y*row y (drift y) - 2*hom y (drift y) =
    (2:ℝ) • (phase y * rem y) + phase y*row y (drift y) - (2:ℝ) • hom y (drift y)
  norm_num [Complex.real_smul, mul_assoc]

set_option synthInstance.maxHeartbeats 100000

private abbrev movingFormSemi (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    SeminormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := StrongDual ℝ X)

private abbrev movingFormSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := X) (F := StrongDual ℝ X)

attribute [local instance 2400] movingFormSemi movingFormSpace

private abbrev movingReaderNorm (X S : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] :
    Norm (StrongDual ℝ S →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := StrongDual ℝ S) (F := X →L[ℝ] X →L[ℝ] ℝ)

attribute [local instance 2500] movingReaderNorm

private theorem stress_test_norm {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    (read : StrongDual ℝ S →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) (u t : X)
    (v : S) (same : ∀ f : StrongDual ℝ S, read f u t = f v) :
    ‖v‖ ≤ ‖read‖ * ‖u‖ * ‖t‖ := by
  obtain ⟨f, hf, hfv⟩ := exists_dual_vector'' ℝ v
  have hval : read f u t = ‖v‖ := (same f).trans hfv
  calc
    ‖v‖ = ‖read f u t‖ := by rw [hval, norm_norm]
    _ ≤ ‖read‖ * ‖u‖ * ‖t‖ :=
      (read f).le_of_opNorm₂_le_of_le (read.unit_le_opNorm f hf) le_rfl le_rfl

/-- The three exact complex errors on the moving test pay for the real,
fixed-slot estimate used by observed_placed_residual_jet, at all orders up
to J. Only equality of germs is used, so no derivative of an indicator is needed. -/
theorem double_return_offset_bound {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (op : IsOpen U) (inside : Z ⊆ U)
    (c Y : E n) (hit : Y ∈ Z) (phase : E n → ℂ) (rem : E n → S → ℂ)
    (row hom : E n → S →L[ℝ] ℂ) (drift : E n → S → S) (res : E n → E n → E n → ℂ)
    (A R B H Δ : ℝ) (hr : 0 ≤ R) (hΔ : 0 ≤ Δ)
    (carrier : ForcingJet J width U Z phase A) (forcing : ForcingJet J width U Z row B)
    (stress : ForcingJet J width U Z hom H)
    (kernel : ∀ v, ForcingJet J width U Z (fun y ↦ rem y v) (R * ‖v‖))
    (slide : ∀ v, ForcingJet J width U Z (fun y ↦ drift y v) (Δ * ‖v‖))
    (actual : ∀ u t, let v := j.symm (symmetricSquareProduct (E n) u t)
      ∀ᶠ y in 𝓝 Y, res (c + (width:ℝ) • y) u t =
        2*phase y*rem y v + phase y*row y (drift y v) - 2*hom y (drift y v)) :
    ∀ q ≤ J, ∀ u t : E n, (width:ℝ)^q *
      ‖iteratedFDeriv ℝ q (fun y ↦ (res (c + (width:ℝ) • y) u t).re) Y‖ ≤
        (‖Complex.reCLM‖ * doubleReturnResidualFee J A R B H Δ * ‖normalMeanStressReader j‖) * ‖u‖ * ‖t‖ := by
  intro q hq u t
  let v := j.symm (symmetricSquareProduct (E n) u t)
  let f := fun y ↦ 2*phase y*rem y v + phase y*row y (drift y v) - 2*hom y (drift y v)
  have paid := double_return_residual_jet op inside phase (fun y ↦ rem y v) row hom
    (fun y ↦ drift y v) A R B H Δ ‖v‖ carrier (kernel v) forcing stress (slide v)
  have bound := (ForcingJet.linear op inside Complex.reCLM paid).budget.2.2 q hq Y hit
  have germ : (fun y ↦ (res (c + (width:ℝ) • y) u t).re) =ᶠ[𝓝 Y] Complex.reCLM ∘ f := by
    filter_upwards [actual u t] with y hy
    exact congrArg Complex.re hy
  have nn : 0 ≤ doubleReturnResidualFee J A R B H Δ := by
    have ha := carrier.budget.2.1
    have hb := forcing.budget.2.1
    have hh := stress.budget.2.1
    unfold doubleReturnResidualFee
    positivity
  rw [(germ.iteratedFDeriv ℝ q).eq_of_nhds]
  refine bound.trans ?_
  simpa only [mul_assoc, v] using mul_le_mul_of_nonneg_left (stress_test_norm (normalMeanStressReader j) u t v (fun _ ↦ rfl))
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg Complex.reCLM) nn)

end MovingTestPrices

end CriticalEmbedding.Endpoint
