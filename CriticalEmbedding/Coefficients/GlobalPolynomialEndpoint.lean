import CriticalEmbedding.Coefficients.NativeEquatorialFibers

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

variable (b : Module.Basis (Fin n) ℝ E₀) (D : NativeInventory I₀ M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := E₀) f)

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
structure UniformEndpoint where
  field : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1
  chart : M → Lifts → Y →L[ℝ] Amb
  samples : Finset Angles
  fourier : samples → Freq →₀ ℂ
  threshold : ℝ
  threshold_pos : 0<threshold
  smooth : ∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
    ContDiffAt ℝ ∞ (chart c) (extChartAt I₀ c c,v,s.val)
  original : ∀ (c x : M) (hx : x∈(extChartAt I₀ c).source)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
    chart c (extChartAt I₀ c x,v,s.val) Q =
      (field (x,(fun j => (v j : Real.Angle)),s) (originalStressFrame b c x hx Q) : Amb)
  onto : ∀ «λ»≥threshold, ∀ k : Marks, Surjective
    ((Res k).comp (Hold k).ker.subtypeL + «λ» • Test (polynomial D field samples fourier) k)

local notation "Endpoint" => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi)

namespace UniformEndpoint

variable (e : Endpoint)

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
      (e.coefficientsAt «λ» x s i (originalStressFrame b c x hx Q) : Amb) := by
  have angle : (fun j => (((i.val j).toReal) : Real.Angle))=i.val :=
    funext fun _ => Real.Angle.coe_toReal _
  have eq := e.original c x hx (fun j => (i.val j).toReal) s Q
  rw [angle] at eq
  change «λ» • e.chart c (extChartAt I₀ c x,(fun j => (i.val j).toReal),s.val) Q =
    («λ» • e.field (x,i.val,s) (originalStressFrame b c x hx Q) : Amb)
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
  have phase := (realPolynomial_lift_smooth (e.fourier i)).contDiffAt.comp
    (extChartAt I₀ x x,v,s.val) (contDiffAt_fst.comp _ contDiffAt_snd)
  exact phase.smul (e.coefficientChart_smooth «λ» i x v s)

theorem polynomialChart_original («λ» : ℝ) (c x : M) (hx : x∈(extChartAt I₀ c).source)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y) :
    e.polynomialChart «λ» c (extChartAt I₀ c x,v,s.val) Q =
      (angularPolynomialValue e.fourier (e.coefficientsAt «λ» x s)
        (fun j => (v j : Real.Angle)) (originalStressFrame b c x hx Q) : Amb) := by
  simp only [polynomialChart,angularPolynomialValue,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun u : Amb => realPolynomial (e.fourier i)
    (fun j => (v j : Real.Angle)) • u) (e.coefficientChart_original «λ» i c x hx v s Q)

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

/-- The actual four-column coefficients of the enlarged endpoint have
the required energy and rank for all labels and all slow points. -/
theorem endpoint_energy_rank (x : M) (i : OldLine n) :
    ‖fourEnergyColumns (seed.normalColumn x).toLinearMap‖=1 ∧
      3≤Module.finrank ℝ (seed.normalColumn x).toLinearMap.range := by
  refine ⟨?_,seed.normal_rank x⟩
  have h : ‖fourEnergyColumns (seed.normalColumn x).toLinearMap‖^2=1 :=
    (energyColumn_norm_sq (seed.normalColumn x).toLinearMap).trans (seed.energy x)
  nlinarith [norm_nonneg (fourEnergyColumns (seed.normalColumn x).toLinearMap)]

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

variable (g : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))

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

end CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint


