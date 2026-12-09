import CriticalEmbedding.Coefficients.NativeEquatorialFibers
import CriticalEmbedding.Coefficients.OriginalSlowCompression

/-!
# One global polynomial endpoint in the original indexed coefficient space

The finite samples, Fourier coefficients and positive enlargement threshold
are chosen before the material point, pulse and angle. Every sampled
coefficient keeps an actual smooth stress chart and its original normal
value. The endpoint is therefore a section of the full product of
independent four-column spheres and one fixed finite polynomial space.

The common four-column seed is useful at the enlarged endpoint. Its bare
residual has rank at most four, even after restriction to the held kernel.
Thus removing the polynomial must also permit the independently indexed
sphere coefficients to move. No bare endpoint is obtained here by setting
the enlargement multiplier to zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint

open Stress NativeStress AngularPolynomial HeldHomotopy FrozenNormal ProbeRetraction
  EnlargedEndpoint PolynomialEndpoint Equatorial
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Y" => StressCoordinateModel n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Lifts" => HeldChartMark E₀ (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Marks" => PaidMark n M lo hi
local notation "G" => (Probe D.atlas → ℝ)

/-- With the same four-column matrix on every label, the actual Fourier
residual factors through that one four-dimensional domain. -/
theorem common_column_factor (x : M) (U : FourEnergy →ₗ[ℝ] Nrm x) (a : Angles) :
    originalFourierResidual D raw z sf ds x (fun _ => U) a =
      U.comp (originalFourierResidual D raw z sf ds x (fun _ => LinearMap.id) a) := by
  ext Q
  simp only [originalFourierResidual,LinearMap.comp_apply,LinearMap.sum_apply,
    LinearMap.smulRight_apply,terminalFourierVector,LinearMap.id_apply,map_sum,map_smul]

/-- This bound applies to every subspace, in particular the actual held
kernel. It uses the original masked square rows without changing them. -/
theorem common_column_restricted_rank (x : M) (U : FourEnergy →ₗ[ℝ] Nrm x)
    (a : Angles) (K : Submodule ℝ (Old x)) :
    Module.finrank ℝ
      ((originalFourierResidual D raw z sf ds x (fun _ => U) a).domRestrict K).range ≤ 4 := by
  have sub : ((originalFourierResidual D raw z sf ds x (fun _ => U) a).domRestrict K).range ≤ U.range := by
    rintro _ ⟨Q,rfl⟩
    refine ⟨originalFourierResidual D raw z sf ds x (fun _ => LinearMap.id) a Q.val,?_⟩
    exact (congrArg (fun L : Old x →ₗ[ℝ] Nrm x => L Q.val)
      (common_column_factor D raw z sf ds x U a)).symm
  have bound := (Submodule.finrank_mono sub).trans U.finrank_range_le
  simpa only [FourEnergy,finrank_euclideanSpace_fin] using bound

/-- The forbidden zero-polynomial specialization is explicitly ruled
out once the original reference normal has dimension greater than four. -/
theorem common_column_not_onto (hn : 6≤n) (x : M)
    (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (U : FourEnergy →ₗ[ℝ] Nrm x) (a : Angles) (K : Submodule ℝ (Old x)) :
    ¬ Surjective ((originalFourierResidual D raw z sf ds x (fun _ => U) a).domRestrict K) := by
  intro onto
  have bound := common_column_restricted_rank D raw z sf ds x U a K
  have dim : Module.finrank ℝ (Nrm x)=n-1 :=
    referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dim] at bound
  omega

variable (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ)

local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "Res" => residual D raw z sf ds seed
local notation "Test" => trial D raw z m ρ θ d ds δ C code ε f

/-- All data are uniform over the whole compact slow base. In particular,
the smooth chart is retained for the sampled field itself, before taking
any possibly linearly dependent finite Fourier combination. -/
structure UniformEndpoint (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n (D.beforePulse+1) → M → ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n}
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (m : MasterChoices n)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) where
  field : ∀ k : PaidMark n M lo hi,
    VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) k.1 →L[ℝ]
      normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f k.1
  chart : M → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n →L[ℝ] ReferenceAmbient n
  samples : Finset Angles
  fourier : samples → Freq →₀ ℂ
  threshold : ℝ
  threshold_pos : 0<threshold
  smooth : ∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
    ContDiffAt ℝ ∞ (chart c) (extChartAt I₀ c c,v,s.val)
  original : ∀ (c x : M) (hx : x∈(extChartAt I₀ c).source)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
    chart c (extChartAt I₀ c x,v,s.val) Q =
      (field (x,(fun j => (v j : Real.Angle)),s) (originalStressFrame (I := I₀) b c x hx Q) : Amb)
  onto : ∀ «λ»≥threshold, ∀ k : PaidMark n M lo hi, Surjective
    ((residual D raw z sf ds seed k).comp
      (originalIntegerHeld (I := I₀) (code := code) D raw z m ρ θ d ds δ C ε k).ker.subtypeL +
      «λ» • trial (I := I₀) (code := code) D raw z m ρ θ d ds δ C ε f (polynomial D field samples fourier) k)

namespace UniformEndpoint

variable (e : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f)
  b D raw z sf ds seed m ρ θ d δ C code ε)

section CoefficientCharts

variable {b D raw z sf ds seed m ρ θ d δ C code ε}

/-- Every coefficient of the common finite polynomial lives in the
same original normal fiber and is independent of the current angle. -/
def coefficientsAt («λ» : ℝ) (x : M) (s : Icc lo hi) (i : e.samples) : Old x →L[ℝ] Nrm x :=
  «λ» • e.field (x,i.val,s)

/-- The actual chart of one sampled coefficient, with the sample fixed
once for the whole slow base. -/
def coefficientChart («λ» : ℝ) (i : e.samples) (c : M) (y : Lifts) : Y →L[ℝ] Amb :=
  «λ» • e.chart c (y.1,(fun j => (i.val j).toReal),y.2.2)

theorem coefficientChart_smooth («λ» : ℝ) (i : e.samples) (x : M)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) :
    ContDiffAt ℝ ∞ (e.coefficientChart «λ» i x) (extChartAt I₀ x x,v,s.val) := by
  let move (y : Lifts) : Lifts := (y.1,(fun j => (i.val j).toReal),y.2.2)
  have sm : ContDiff ℝ ∞ move :=
    contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  exact ((e.smooth x (fun j => (i.val j).toReal) s).comp
    (extChartAt I₀ x x,v,s.val) sm.contDiffAt).const_smul «λ»

theorem coefficientChart_original («λ» : ℝ) (i : e.samples) (c x : M)
    (hx : x∈(extChartAt I₀ c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y) :
    e.coefficientChart «λ» i c (extChartAt I₀ c x,v,s.val) Q =
      (e.coefficientsAt «λ» x s i (originalStressFrame (I := I₀) b c x hx Q) : Amb) := by
  have angle : (fun j => (((i.val j).toReal) : Real.Angle))=i.val :=
    funext fun _ => Real.Angle.coe_toReal _
  have eq := e.original c x hx (fun j => (i.val j).toReal) s Q
  rw [angle] at eq
  change «λ» • e.chart c (extChartAt I₀ c x,(fun j => (i.val j).toReal),s.val) Q =
    («λ» • e.field (x,i.val,s) (originalStressFrame (I := I₀) b c x hx Q) : Amb)
  exact congrArg (fun u : Amb => «λ» • u) eq

/-- A chart for the full polynomial, formed from the same globally fixed
finite angular data and the just-proved smooth coefficient charts. -/
def polynomialChart («λ» : ℝ) (c : M) (y : Lifts) : Y →L[ℝ] Amb :=
  ∑ i : e.samples, realPolynomial (e.fourier i) (fun j => (y.2.1 j : Real.Angle)) •
    e.coefficientChart «λ» i c y

theorem polynomialChart_smooth («λ» : ℝ) (x : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi) :
    ContDiffAt ℝ ∞ (e.polynomialChart «λ» x) (extChartAt I₀ x x,v,s.val) := by
  apply ContDiffAt.sum
  intro i _
  let y : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt I₀ x x,v,s.val)
  have phase : ContDiffAt ℝ ∞ (fun w : Lifts =>
      realPolynomial (e.fourier i) (fun j => (w.2.1 j : Real.Angle))) y :=
    (realPolynomial_lift_smooth (e.fourier i)).contDiffAt.comp y (contDiffAt_fst.comp y contDiffAt_snd)
  exact phase.smul (e.coefficientChart_smooth «λ» i x v s)

theorem polynomialChart_original («λ» : ℝ) (c x : M) (hx : x∈(extChartAt I₀ c).source)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y) :
    e.polynomialChart «λ» c (extChartAt I₀ c x,v,s.val) Q =
      (angularPolynomialValue e.fourier (e.coefficientsAt «λ» x s)
        (fun j => (v j : Real.Angle)) (originalStressFrame (I := I₀) b c x hx Q) : Amb) := by
  simp only [polynomialChart,angularPolynomialValue,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u : Amb => realPolynomial (e.fourier i)
    (fun j => (v j : Real.Angle)) • u) (e.coefficientChart_original «λ» i c x hx v s Q)

end CoefficientCharts

/-- The exact original compression, with independent coefficient matrices
available for every label. The particular enlarged endpoint below is one
point of this full coefficient space. -/
def indexedOperator {J : Type*} [Fintype J] (c : J → Freq →₀ ℂ)
    (x : M) (s : Icc lo hi) (B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x)
    (u : J → Old x →L[ℝ] Nrm x) (a : Angles) :
    (Hold (x,a,s)).ker →L[ℝ] Nrm x :=
  ((originalFourierResidual D raw z sf ds x B a).toContinuousLinearMap +
    angularPolynomialValue c u a).comp (Hold (x,a,s)).ker.subtypeL

theorem indexedOperator_apply {J : Type*} [Fintype J] (c : J → Freq →₀ ℂ)
    (x : M) (s : Icc lo hi) (B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x)
    (u : J → Old x →L[ℝ] Nrm x) (a : Angles) (Q : (Hold (x,a,s)).ker) :
    indexedOperator D raw z sf ds m ρ θ d δ C code ε c x s B u a Q =
      originalFourierResidual D raw z sf ds x B a Q.val+angularPolynomialValue c u a Q.val := rfl

section EndpointEquations

variable {b D raw z sf ds seed m ρ θ d δ C code ε}

theorem coefficient_polynomial_original («λ» : ℝ) (x : M) (s : Icc lo hi)
    (a : Angles) (Q : (Hold (x,a,s)).ker) :
    angularPolynomialValue e.fourier (e.coefficientsAt «λ» x s) a Q =
      «λ» • Test (polynomial D e.field e.samples e.fourier) (x,a,s) Q := by
  rw [← sampledPolynomial_on_original D raw z m ρ θ d ds δ C code ε x s
    e.field e.samples e.fourier a Q]
  simp only [angularPolynomialValue,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    coefficientsAt,sampledCoefficients,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

/-- The total enlarged endpoint is surjective simultaneously for every
slow point, every pulse and every angle, with one common multiplier. -/
theorem endpoint_onto («λ» : ℝ) («hλ» : e.threshold≤«λ») (x : M) (s : Icc lo hi) (a : Angles) :
    Surjective (indexedOperator D raw z sf ds m ρ θ d δ C code ε e.fourier x s
      (fun _ => (seed.normalColumn x).toLinearMap) (e.coefficientsAt «λ» x s) a) := by
  have eq : indexedOperator D raw z sf ds m ρ θ d δ C code ε e.fourier x s
      (fun _ => (seed.normalColumn x).toLinearMap) (e.coefficientsAt «λ» x s) a =
      (Res (x,a,s)).comp (Hold (x,a,s)).ker.subtypeL +
        «λ» • Test (polynomial D e.field e.samples e.fourier) (x,a,s) := by
    ext Q
    exact congrArg (fun u : Nrm x => Res (x,a,s) Q+u)
      (e.coefficient_polynomial_original «λ» x s a Q)
  rw [eq]
  exact e.onto «λ» «hλ» (x,a,s)

/-- A direct root-free certificate on the original projective incidence,
without choosing a separate finite polynomial space at each slow point. -/
theorem endpoint_root_free («λ» : ℝ) («hλ» : e.threshold≤«λ») (x : M) (s : Icc lo hi)
    (a : Angles) (l : UnitLeft (Nrm x)) :
    ∃ Q∈(Hold (x,a,s)).ker, inner ℝ (l:Nrm x)
      (originalFourierResidual D raw z sf ds x (fun _ => (seed.normalColumn x).toLinearMap) a Q+
        angularPolynomialValue e.fourier (e.coefficientsAt «λ» x s) a Q)≠0 := by
  obtain ⟨Q,hQ⟩ := e.endpoint_onto «λ» «hλ» x s a l.val
  refine ⟨Q.val,Q.property,?_⟩
  change inner ℝ l.val
    (indexedOperator D raw z sf ds m ρ θ d δ C code ε e.fourier x s
      (fun _ => (seed.normalColumn x).toLinearMap) (e.coefficientsAt «λ» x s) a Q)≠0
  rw [hQ]
  exact (real_inner_self_pos.mpr (left_ne_zero l)).ne'

end EndpointEquations

/-- The actual four-column coefficients of the enlarged endpoint have
the required energy and rank for all labels and all slow points. -/
theorem endpoint_energy_rank (x : M) (i : OldLine n) :
    ‖fourEnergyColumns (seed.normalColumn x).toLinearMap‖=1 ∧
      3≤Module.finrank ℝ (seed.normalColumn x).toLinearMap.range := by
  refine ⟨?_,seed.normal_rank x⟩
  have h : ‖fourEnergyColumns (seed.normalColumn x).toLinearMap‖^2=1 :=
    (energyColumn_norm_sq (seed.normalColumn x).toLinearMap).trans (seed.energy x)
  nlinarith [norm_nonneg (fourEnergyColumns (seed.normalColumn x).toLinearMap)]

include e in
/-- The global data recover the older installed interface while
retaining the stronger individual coefficient-chart information. -/
theorem toInstalled : Installed b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi) := by
  exact ⟨e.field,e.chart,e.samples,e.fourier,e.threshold,e.threshold_pos,
    polynomial_normal D e.field e.samples e.fourier,
    (fun x v s => chartPolynomial_smooth b D e.chart e.smooth x v s e.samples e.fourier),
    (fun c x hx v s => chartPolynomial_original b D e.field e.chart e.original
      c x hx v s e.samples e.fourier),e.onto⟩

/-- One finite frequency set contains all sampled Fourier supports
before any slow point or pulse is evaluated. -/
theorem endpoint_frequencies :
    ∃ L : Finset Freq, ∀ i : e.samples, (e.fourier i).support ⊆ L := by
  refine ⟨Finset.univ.biUnion (fun i : e.samples => (e.fourier i).support),?_⟩
  intro i k hk
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩

end UniformEndpoint

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
  (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

include g in
/-- The stronger global endpoint is constructed directly from the
original paid window. No fiberwise choice of finite Fourier degree,
sample family or enlargement threshold appears in this construction. -/
theorem elect_uniform_endpoint (hn : 11≤n)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds i))
    (hcut : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d i))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f)
    (inj : ∀ x,Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε∈Ioc 0 η,
      Nonempty (UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi)) := by
  obtain ⟨η,hη,works⟩ := paid_margin b D raw z m ρ θ d ds δ C code f g sf (by omega) hf hcut hfRef inj win
  refine ⟨η,hη,?_⟩
  intro ε hε
  obtain ⟨F,A,r,L,cont,smooth,link,margin⟩ := works ε hε
  let Slow := M×Icc lo hi
  let reorder (k : Slow×Angles) : Marks := (k.1.1,k.2,k.1.2)
  have hc : Continuous reorder := (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  obtain ⟨t,c,near⟩ := compact_family_uniform_approximation
    (shadow D f F ∘ reorder) (cont.comp hc) (r/2) (half_pos margin.1)
  have approx (k : Marks) : ‖polynomial D F t c k-shadow D f F k‖<r/2 :=
    near (k.1,k.2.2) k.2.1
  obtain ⟨μ,hμ,onto⟩ := large_multiple D raw z m ρ θ d ds δ C code ε f g
    (shadow D f F) (polynomial D F t c) r L margin approx (residual D raw z sf ds seed)
    (residual_shadow_continuous b D raw z sf ds seed hf hflag hsite)
  exact ⟨⟨F,A,t,c,μ,hμ,smooth,link,onto⟩⟩

include g in
/-- One coupling realizes the mixed kernel geometry and a global polynomial
endpoint with its coefficient charts on the same reference seed. -/
theorem choose_mixed_uniform_endpoint (hn : 11≤n)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds i))
    (hcut : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d i))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f)
    (inj : ∀ x,Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code) (upper : ℝ) (hu : 0<upper) :
    ∃ e ∈ Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      (∀ mark : Marks,
        NativeExactHeldAt D raw z m ρ θ d ds b g δ C code e mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code e mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code e mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code e mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed e ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) e ∧
      Nonempty (UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code e (lo := lo) (hi := hi)) := by
  have basic := NativeMainlineWindow.basic D raw z m ρ sf θ d ds b g lo hi δ C code full
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨a,ha,endpoint⟩ := elect_uniform_endpoint b D raw z sf ds seed m ρ θ d δ C code g
    hn hf hflag hsite hcut hfRef inj held
  obtain ⟨e,he,κ,hκ,geometry,marks,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d g lo hi δ C code seed (by omega : 4≤n) hf hcut full (min upper a) (lt_min hu ha)
  exact ⟨e,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,
    endpoint e ⟨he.1,he.2.le.trans (min_le_right _ _)⟩⟩

#print axioms choose_mixed_uniform_endpoint

include g in
/-- Keep the smooth measuring solution on the same coupling as the elected
polynomial endpoint. The original held maps are onto at every paid mark. -/
theorem choose_mixed_uniform_endpoint_with_smooth_solution (hn : 11≤n)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds i))
    (hcut : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d i))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f)
    (inj : ∀ x,Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε) ∧
      (∀ mark : Marks, Surjective (originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos)
        (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε mark)) ∧
      Nonempty (UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi)) := by
  have solutionWindow : ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a,
      ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε) := by
    obtain ⟨_,_,paid⟩ := full
    obtain ⟨_,_,a,_,ha,_,_,_,_,_,hsolve,_⟩ := paid
    refine ⟨a,ha,?_⟩
    intro ε hε
    exact (hsolve ε (by rw [abs_of_pos hε.1]; exact hε.2)).1
  obtain ⟨a,ha,solved⟩ := solutionWindow
  obtain ⟨ε,hε,κ,hκ,geometry,_,mixed,kernel,endpoint⟩ := choose_mixed_uniform_endpoint
    b D raw z sf ds seed m ρ θ d δ C code g hn hf hflag hsite hcut hfRef inj full
    (min upper a) (lt_min hu ha)
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,mixed,kernel,
    solved ε ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩,geometry.1.1,endpoint⟩

#print axioms choose_mixed_uniform_endpoint_with_smooth_solution

open MeasureTheory in
include g in
/-- One coupling and one finite polynomial endpoint work for all slow points.
At each point and pulse the parameter selected for a test family has both
full-angle original surjectivity and uniqueness along its in-ball translations. -/
theorem choose_uniform_endpoint_with_projective_translations (hn : 100≤n)
    (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds i))
    (hcut : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d i))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f)
    (inj : ∀ x, Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) :
    let k := Module.finrank ℝ (NormalCoefficientParameters n)
    let coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n :=
      (Module.finBasis ℝ (NormalCoefficientParameters n)).equivFun.symm.toContinuousLinearEquiv
    ∃ r : ℝ, 0<r ∧
      (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r, ∀ i x,
        3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
        (1/2 : ℝ)*∑ j : Fin 4, ‖accelerationColumn (seed.deformed a i x).toLinearMap j‖^2/(residualFrequency j)^2=1) ∧
      ∀ upper : ℝ, 0<upper → ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
        NativeMainlineGeometry (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
        InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
        KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
        ∃ endpoint : UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi),
          ∀ (x : M) (pulse : Icc lo hi) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
            [FiniteDimensional ℝ X] (test : X → NormalCoefficientParameters n),
            ContDiff ℝ ∞ test → Module.finrank ℝ X ≤ n+5 →
            let root := fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
              seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
            let uniqueAt (p : Fin k → ℝ) := ∀ t : X, let a := coord p+test t
              a∈Metric.closedBall (0 : NormalCoefficientParameters n) r →
              ∀ u v : (Fin (n/20) → ℝ) × Nrm x, u.2≠0 → v.2≠0 → root a u → root a v →
                (fun j => (u.1 j : Real.Angle))=(fun j => (v.1 j : Real.Angle)) ∧
                Submodule.span ℝ {u.2}=Submodule.span ℝ {v.2}
            (∀ᵐ p : Fin k → ℝ, uniqueAt p) ∧
            ∃ p : Fin k → ℝ, coord p∈Metric.ball (0 : NormalCoefficientParameters n) r ∧ uniqueAt p ∧
              ∀ ζ : Angles,
                Surjective (originalSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
                  seed D raw z m ρ sf θ d ds lo hi ε δ C (coord p) (x,ζ,pulse)) ∧
                ∀ scale : ℝ, endpoint.threshold ≤ scale →
                  Surjective (UniformEndpoint.indexedOperator D raw z sf ds m ρ θ d δ C code ε endpoint.fourier x pulse
                    (fun _ => (seed.normalColumn x).toLinearMap) (endpoint.coefficientsAt scale x pulse) ζ) := by
  intro k coord
  obtain ⟨r,hr,rankEnergy,η,_,hη,_,translations⟩ := NativeMainlineWindow.fixedSlow_projective_in_ball
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi δ C hn hfRef inj hf full
  refine ⟨r,hr,rankEnergy,?_⟩
  intro upper hu
  obtain ⟨ε,hε,κ,hκ,geometry,_,mixed,kernel,⟨endpoint⟩⟩ := choose_mixed_uniform_endpoint
    b D raw z sf ds seed m ρ θ d δ C code g (by omega : 11≤n) hf hflag hsite hcut hfRef inj full
    (min upper η) (lt_min hu hη)
  have window : ε∈Ioc 0 η := ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  refine ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,mixed,kernel,endpoint,?_⟩
  intro x pulse X _ _ _ test smooth dim root uniqueAt
  obtain ⟨aeUnique,p,hp,unique,onto⟩ := (translations ε window).2 x pulse X test smooth dim
  exact ⟨aeUnique,p,hp,unique,fun ζ => ⟨onto ζ,fun scale hscale => endpoint.endpoint_onto scale hscale x pulse ζ⟩⟩

#print axioms choose_uniform_endpoint_with_projective_translations

include g in
/-- Elect the original normal sphere seed and then a uniform enlarged
endpoint for each sufficiently small positive coupling. The original
reference map remains unchanged throughout. -/
theorem elect_original_global_endpoint (hn : 11≤n)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds i))
    (hcut : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d i))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f)
    (inj : ∀ x,Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ U : UnitReferenceSeed (E := E₀) f, ∃ η : ℝ,0<η ∧ ∀ ε∈Ioc 0 η,
      Nonempty (UniformEndpoint b D raw z sf ds U m ρ θ d δ C code ε (lo := lo) (hi := hi)) := by
  have dim : Module.finrank ℝ E₀=n :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  obtain ⟨U⟩ := exists_unitReferenceSeed hn dim f hfRef inj
  exact ⟨U,elect_uniform_endpoint b D raw z sf ds U m ρ θ d δ C code g
    hn hf hflag hsite hcut hfRef inj win⟩

#print axioms common_column_factor
#print axioms common_column_not_onto
#print axioms UniformEndpoint.coefficientChart_original
#print axioms UniformEndpoint.endpoint_onto
#print axioms UniformEndpoint.endpoint_root_free
#print axioms elect_uniform_endpoint
#print axioms elect_original_global_endpoint

section MainlineElection

open MeasureTheory Matrix

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The polynomial endpoint and the candidate's angular parameter tests use the same
reference seed, solved scalar family and positive coupling. -/
theorem choose_parameter_global_endpoint (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (f : M → ReferenceAmbient n) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (hfRef : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (hsf : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (d i))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate (n := n) (M := M) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (pos := pos) (Nmin := Nmin) (code := code) D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C z m)
    (full : NativeMainlineWindow D (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      z m ρ sf θ d ds b g lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      Nonempty (UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi)) ∧
      let foot : PaidMark n M lo hi → M := Prod.fst
      letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,CriticalEmbedding.E n)) b foot continuous_fst).Fiber :=
        ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
      let σ := NativeStress.reading (I := 𝓘(ℝ,CriticalEmbedding.E n)) b foot continuous_fst
      let axis := fundedTorusAxis n
      let recv := fundedReceiver D.name
      let detector := restoredMasterCode z D.name recv (rowCode code)
      let «G» := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
      let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
        (paidSiteColor (n := n))
      let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m D.name ρ θ raw i x
      let ren := D.name.trans expandName
      let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
      let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
      let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
      CoupledQuint.Returns (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos D.name (layout m) «G» θ upperSiteLabel (paidSiteColor (n := n)) d ε
        (solvedScalarFamily A ds base ε) ∧
      ParameterAngularTests seed z.oldRows
        (coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm)
        (physicalOptionalReading (n := n) foot σ (fun l => «G» (.inl (.inl l))))
        (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2)) ε := by
  intro raw
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  have hraw : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i) :=
    fun i => (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  have basic := NativeMainlineWindow.basic D raw z m ρ sf θ d ds b g lo hi δ C code full
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨a,ha,endpoint⟩ := elect_uniform_endpoint b D raw z sf ds seed m ρ θ d δ C code g
    (by omega : 11 ≤ n) hraw hsf hds hd hfRef hinj held
  obtain ⟨ε,hε,κ,hκ,geometry,marks,mixed,kernel,tests⟩ :=
    @NativeFourierCandidate.choose_parameter_mixed_kernel n (CriticalEmbedding.E n) M
      _ _ _ _ _ _ _ _ _ pos f seed pos D Cdrop Nmin f₀ hf t b g ρ sf θ sw d ds hd
      lo hi δ C code z m cand full (min upper a) (lt_min hu ha)
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,
    endpoint ε ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩,tests⟩

#print axioms choose_parameter_global_endpoint

/-- The paid mainline election, its global polynomial endpoint and its angular
parameter tests at one coupling below each positive bound. -/
def MainlineEndpointFiber (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {f : M → ReferenceAmbient n}
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := 𝓘(ℝ,CriticalEmbedding.E n)) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := 𝓘(ℝ,CriticalEmbedding.E n)) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows 𝓘(ℝ,CriticalEmbedding.E n) (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (n := n) (M := M) (I := 𝓘(ℝ,CriticalEmbedding.E n)) (pos := pos) (Nmin := Nmin)
            (code := code) D 35 f₀ t b g ρ sf θ sw d ds lo hi C z m ∧
          NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          (∀ upper : ℝ, 0 < upper → ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
            NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
            (∀ mark : PaidMark n M lo hi,
              NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark ∧
              NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
              RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
              NativeStress.OriginalComplexDirections D b mark.1
                (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
            InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
            KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
            Nonempty (UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi)) ∧
            let foot : PaidMark n M lo hi → M := Prod.fst
            letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,CriticalEmbedding.E n)) b foot continuous_fst).Fiber :=
              ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
            let σ := NativeStress.reading (I := 𝓘(ℝ,CriticalEmbedding.E n)) b foot continuous_fst
            let axis := fundedTorusAxis n
            let recv := fundedReceiver D.name
            let detector := restoredMasterCode z D.name recv (rowCode code)
            let «G» := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
            let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
              (paidSiteColor (n := n))
            let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m D.name ρ θ raw i x
            let ren := D.name.trans expandName
            let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
            let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
            let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
            CoupledQuint.Returns (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos D.name (layout m) «G» θ upperSiteLabel (paidSiteColor (n := n)) d ε
              (solvedScalarFamily A ds base ε) ∧
            ParameterAngularTests seed z.oldRows
              (coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm)
              (physicalOptionalReading (n := n) foot σ (fun l => «G» (.inl (.inl l))))
              (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2)) ε) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos D.name D.reserve D.atlas b held

/-- One endpoint and one global kernel comparison work at every mark of the
elected coupling. The reading on the reference kernel uses the inverse of the
same equivalence whose original and chart representatives are specified here. -/
theorem MainlineEndpointFiber.frozen_root_free
    {D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {f : M → ReferenceAmbient n}
    {seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f} {Nmin : Fin 2 → ℕ} {f₀ : D.Inputs → M → ℝ}
    {t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ}
    {b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {old : Set (OldLine n → M → ℝ)} {bank : Set (Fin 2 → M → ℝ)}
    {w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)}
    {region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)} {lo hi : ℝ} {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    (fiber : MainlineEndpointFiber D seed Nmin f₀ t b g old bank w region lo hi C) :
    let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    let start : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      MaterialFlagProgram (I := 𝓘(ℝ,CriticalEmbedding.E n)) (pointShift start.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos raw) (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I := 𝓘(ℝ,CriticalEmbedding.E n)) (rewrittenList pos D.name raw ρ θ start) D.name (fun a => tsupport (sw a)) ∧
      ∃ K O d ds η, InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos D.name raw start ρ sf θ sw K O d ds η ∧
      ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows 𝓘(ℝ,CriticalEmbedding.E n) (rewrittenList pos D.name raw ρ θ start) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0 < δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → start ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (n := n) (M := M) (I := 𝓘(ℝ,CriticalEmbedding.E n)) (pos := pos) (Nmin := Nmin)
            (code := code) D 35 f₀ t b g ρ sf θ sw d ds lo hi C z m ∧
          NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          let rows := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b rows ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos D.name D.reserve D.atlas b rows ∧
          ∀ upper : ℝ, 0 < upper → ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
            NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
            (∀ mark : PaidMark n M lo hi,
              NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark ∧
              NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
              RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
              NativeStress.OriginalComplexDirections D b mark.1
                (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
            InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
            (∃ endpoint : UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi),
              (∀ (x : M) (_i : OldLine n), ‖fourEnergyColumns (seed.normalColumn x).toLinearMap‖ = 1 ∧
                3 ≤ Module.finrank ℝ (seed.normalColumn x).toLinearMap.range) ∧
              let heldMap := originalIntegerHeld D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε
              ∃ (P : (Probe D.atlas → ℝ) →L[ℝ] (Fin (D.beforePulse+1) → ℝ)) (times : ℕ → unitInterval) (N : ℕ),
                times 0 = 0 ∧ times N = 1 ∧ Monotone times ∧
                (∀ k : PaidMark n M lo hi,
                  let ref := heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1
                  ∃ transport : (heldMap k).ker ≃L[ℝ] (heldMap ref).ker,
                    (∀ u, (transport u).val = KernelTransport.originalComparison g D raw z m ρ θ d ds δ C code ε P times N k u) ∧
                    ∀ scale ≥ endpoint.threshold, ∀ l : UnitLeft (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f k.1),
                      ∃ v : (heldMap ref).ker, inner ℝ l.val
                        (originalFourierResidual D raw z sf ds k.1 (fun _ => (seed.normalColumn k.1).toLinearMap) k.2.1
                            (transport.symm v).val +
                          angularPolynomialValue endpoint.fourier (endpoint.coefficientsAt scale k.1 k.2.2) k.2.1
                            (transport.symm v).val) ≠ 0) ∧
                (∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi), ContDiffAt ℝ ∞
                  (KernelTransport.chartComparison b g D raw z m ρ θ d ds δ C code ε P c lo times N)
                  (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c c,v,s.val)) ∧
                ∀ (c x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c).source)
                    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : StressCoordinateModel n),
                  originalStressFrame (I := 𝓘(ℝ,CriticalEmbedding.E n)) b c x hx
                      (KernelTransport.chartComparison b g D raw z m ρ θ d ds δ C code ε P c lo times N
                        (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c x,v,s.val) Q) =
                    KernelTransport.originalComparison g D raw z m ρ θ d ds δ C code ε P times N
                      (x,(fun j => (v j : Real.Angle)),s) (originalStressFrame (I := 𝓘(ℝ,CriticalEmbedding.E n)) b c x hx Q)) ∧
            let foot : PaidMark n M lo hi → M := Prod.fst
            letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,CriticalEmbedding.E n)) b foot continuous_fst).Fiber :=
              ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
            let σ := NativeStress.reading (I := 𝓘(ℝ,CriticalEmbedding.E n)) b foot continuous_fst
            let axis := fundedTorusAxis n
            let recv := fundedReceiver D.name
            let detector := restoredMasterCode z D.name recv (rowCode code)
            let «G» := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
            let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
              (paidSiteColor (n := n))
            let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m D.name ρ θ raw i x
            let ren := D.name.trans expandName
            let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
            let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
            let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
            CoupledQuint.Returns (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos D.name (layout m) «G» θ upperSiteLabel (paidSiteColor (n := n)) d ε
              (solvedScalarFamily A ds base ε) ∧
            ParameterAngularTests seed z.oldRows
              (coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm)
              (physicalOptionalReading (n := n) foot σ (fun l => «G» (.inl (.inl l))))
              (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2)) ε := by
  intro raw start
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,code,hcode,detect,selectCandidate⟩ := fiber
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,code,hcode,detect,?_⟩
  intro δ hδ J hJ hstart
  obtain ⟨z,m,hm,cand,paid,window,initial,prefixPass⟩ := selectCandidate δ hδ J hJ hstart
  refine ⟨z,m,hm,cand,paid,initial,prefixPass,?_⟩
  intro upper hu
  obtain ⟨ε,hε,κ,hκ,geometry,marks,mixed,kernel,⟨endpoint⟩,tests⟩ := window upper hu
  refine ⟨ε,hε,κ,hκ,geometry,marks,mixed,?_,tests⟩
  obtain ⟨P,times,N,timeZero,timeOne,monotoneTimes,transport,charts,original⟩ := kernel
  refine ⟨endpoint,fun x i => UniformEndpoint.endpoint_energy_rank seed x i,P,times,N,timeZero,timeOne,monotoneTimes,?_,charts,original⟩
  intro k
  obtain ⟨equiv,hequiv⟩ := transport k
  refine ⟨equiv,hequiv,?_⟩
  intro scale hscale l
  obtain ⟨Q,hQ,hread⟩ := endpoint.endpoint_root_free scale hscale k.1 k.2.2 k.2.1 l
  let u : (originalIntegerHeld D raw z m ρ θ d ds δ C code ε k).ker := ⟨Q,hQ⟩
  refine ⟨equiv u,?_⟩
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hread

#print axioms MainlineEndpointFiber.frozen_root_free

/-- Elect one normal seed, one raw tuple and one receiver code in each region.
The elected candidate and the endpoint retain that code and the original prefix. -/
theorem elect_mainline_global_endpoint (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (f : M → ReferenceAmbient n)
    (hfRef : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : nativeBasicRankThreshold ≤ n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
    let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := 𝓘(ℝ,CriticalEmbedding.E n)) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧
      NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b ∧
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        MainlineEndpointFiber D seed Nmin f₀ t b g old bank w region lo hi C := by
  intro hd b
  have hcoef : nativeCoefficientThreshold 35 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hseed : 11 ≤ n := by
    dsimp only [nativeCoefficientThreshold] at hcoef
    omega
  obtain ⟨seed⟩ := exists_unitReferenceSeed hseed hd f hfRef hinj
  obtain ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,rewritten,basic,hit⟩ :=
    NativeInventory.elect_mainline D hn hd g f₀ hf Nmin lo hi hl W hW hw
  refine ⟨seed,C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,rewritten,basic,?_⟩
  intro region hreg
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := hit region hreg
  unfold MainlineEndpointFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  refine ⟨z,m,hm,cand,paid,?_,initial,prefixPass⟩
  intro upper hu
  exact choose_parameter_global_endpoint D f seed hfRef hinj 35 f₀ hf t b g ρ sf θ sw d ds
    prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth lo hi δ C code z m cand paid upper hu

#print axioms elect_mainline_global_endpoint

/-- Choose the inventory inside the prescribed neighborhoods and use the zero
offset for the common affine election and its global polynomial endpoints. -/
theorem exists_native_mainline_global_endpoint (f : M → ReferenceAmbient n)
    (hfRef : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : nativeBasicRankThreshold ≤ n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) :
    ∃ hpos : 0<n, ∃ D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n hpos,
      (∀ c, tsupport (D.atlas.bump c : M → ℝ) ⊆ U c) ∧
      let hd : Module.finrank ℝ (CriticalEmbedding.E n) = n := by simp [CriticalEmbedding.E]
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : D.Inputs → M → ℝ := fun _ _ => 0
      ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
        ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
          (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := 𝓘(ℝ,CriticalEmbedding.E n)) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
        NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
          MainlineEndpointFiber D seed Nmin f₀ t b g old bank w region lo hi C := by
  have hnat : nativeCoefficientThreshold 35 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hpos : 0<n := by
    dsimp only [nativeCoefficientThreshold] at hnat
    omega
  obtain ⟨D,hD⟩ := exists_native_inventory (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) hpos 35 hnat U hU
  let f₀ : D.Inputs → M → ℝ := fun _ _ => 0
  have hf₀ : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (f₀ i) := fun _ => contMDiff_const
  obtain ⟨seed,C,hC,dist,old,ho,bank,hbank,lib,w,_,t,rewritten,basic,regions⟩ :=
    elect_mainline_global_endpoint D f hfRef hinj hn g f₀ hf₀ Nmin lo hi hl univ isOpen_univ ⟨0,mem_univ _⟩
  exact ⟨hpos,D,hD,seed,C,hC,dist,old,ho,bank,hbank,lib,w,t,rewritten,basic,regions⟩

#print axioms exists_native_mainline_global_endpoint

end MainlineElection

end CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint


