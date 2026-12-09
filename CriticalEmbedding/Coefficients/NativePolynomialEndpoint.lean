import CriticalEmbedding.Coefficients.NativeEnlargedEndpoint
import CriticalEmbedding.Coefficients.AngularPolynomialApproximation
import CriticalEmbedding.Coefficients.ActualMixedAngularVariation
import CriticalEmbedding.Coefficients.InstalledMixedAngularRank

/-! # The enlarged polynomial endpoint with the physical energy columns

The prescribed residual energy in the native debit is one. The selected
smooth normal coefficient has that energy and at least three independent
columns at every material point. The term added to its physical residual
is a single finite real trigonometric polynomial over the slow base.
Its size is uniform over the actual compact paid marks.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Set Filter Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint

open HeldHomotopy FrozenNormal ProbeRetraction EnlargedEndpoint AngularPolynomial Stress NativeStress
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.BaselineBlocks Incidence.FundedBaseline Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Y" => StressCoordinateModel n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)

local notation "G" => (Probe D.atlas → ℝ)
local notation "Marks" => PaidMark n M lo hi
local notation "Lifts" => HeldChartMark E₀ (n/20)
local notation "Nrm" => normalSpace (I := I₀) f

/-- The true normal compression, prior to restricting it to the current
held kernel. Both frequencies of the actual integer angles are evaluated. -/
def residual (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (k : PaidMark n M lo hi) :
    VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) k.1 →L[ℝ]
      normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f k.1 :=
  (originalFourierResidual D raw z sf ds k.1 (fun _ => (seed.normalColumn k.1).toLinearMap) k.2.1).toContinuousLinearMap

def chartResidual (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (c : M)
    (y : HeldChartMark (CriticalEmbedding.E n) (n/20)) : StressCoordinateModel n →L[ℝ] ReferenceAmbient n :=
  ∑ i : OldLine n, (chartOptionalRow D raw z sf ds b c i y).smulRight
    (seed.columns ((extChartAt I₀ c).symm y.1) (integerEnergyValue z.oldRows (fun j => (y.2.1 j:Real.Angle)) i))

theorem chartResidual_smooth (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf j)) (hsite : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds j))
    (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi) :
    ContDiffAt ℝ ∞ (chartResidual b D raw z sf ds seed c :
      HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n →L[ℝ] ReferenceAmbient n)
      (extChartAt I₀ c c,v,s.val) := by
  let y : Lifts := (extChartAt I₀ c c,v,s.val)
  let e := extChartAt I₀ c
  have hy := e.map_source (mem_extChartAt_source (I := I₀) c)
  have near := (isOpen_extChartAt_target (I := I₀) c).mem_nhds hy
  have col := ((seed.smooth.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I₀) c)).contDiffOn.contDiffAt near).comp y contDiffAt_fst
  have harmonics : ContDiff ℝ ∞ (fun t : ℝ => fourHarmonicColumn (t : Real.Angle)) := by
    let coordinates (t : ℝ) : Fin 4 → ℝ := ![Real.cos t, Real.sin t, Real.cos (2*t), Real.sin (2*t)]
    have hcoordinates : ContDiff ℝ ∞ coordinates := by
      apply contDiff_pi.mpr
      intro j
      fin_cases j <;> dsimp [coordinates] <;> fun_prop
    have twice (t : ℝ) : (2 : ℕ) • (t : Real.Angle) = ((2*t : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_nsmul, two_nsmul, two_mul]
    let toColumn : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    have same : (fun t : ℝ => fourHarmonicColumn (t : Real.Angle)) = toColumn ∘ coordinates := by
      funext t
      apply PiLp.ext
      intro j
      fin_cases j <;> simp only [Function.comp_apply, toColumn, coordinates, fourHarmonicColumn,
        twice, Real.Angle.cos_coe, Real.Angle.sin_coe, PiLp.coe_symm_continuousLinearEquiv] <;> rfl
    rw [same]
    exact toColumn.contDiff.comp hcoordinates
  apply ContDiffAt.sum
  intro i _
  have mask := ((((installedOptionalMask_smooth D sf ds hflag hsite i).comp_contMDiffOn
    (contMDiffOn_extChartAt_symm (I := I₀) c)).contDiffOn).contDiffAt near).comp y contDiffAt_fst
  have row := ((heldChartSquare_smooth b c _ (installedOptionalScalar_smooth D raw z hf i)).contDiffAt near).comp y contDiffAt_fst
  have rate : ContDiff ℝ ∞ (markedIntegerRate (z.oldRows i)) := by
    change ContDiff ℝ ∞ (fun v : Fin (n/20) → ℝ => ∑ j, (z.oldRows i j : ℝ) * v j)
    exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ _ j)
  have angle (v : Fin (n/20) → ℝ) : markedIntegerAngle (z.oldRows i) (fun j => (v j : Real.Angle)) =
      (markedIntegerRate (z.oldRows i) v : Real.Angle) := by
    simpa [markedIntegerAngle] using markedIntegerAngle_line (z.oldRows i) 0 v 1
  have lifted : ContDiff ℝ ∞
      (fun v : Fin (n/20) → ℝ => integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i) := by
    simp only [integerEnergyValue, angle]
    exact accelerationEnergyCoordinates.toContinuousLinearEquiv.contDiff.comp (harmonics.comp rate)
  have phase := lifted.contDiffAt.comp y (contDiffAt_fst.comp y contDiffAt_snd)
  exact (mask.smul row).smulRight (col.clm_apply phase)

theorem chartResidual_original (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (c x : M)
    (hx : x∈(extChartAt I₀ c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y) :
    chartResidual b D raw z sf ds seed c (extChartAt I₀ c x,v,s.val) Q =
      (residual D raw z sf ds seed (x,(fun j => (v j:Real.Angle)),s) (originalStressFrame b c x hx Q):Amb) := by
  let y : Lifts := (extChartAt I₀ c x,v,s.val)
  have row (i : OldLine n) : chartOptionalRow D raw z sf ds b c i y Q =
      originalMaskedOptional D raw z sf ds x i (originalStressFrame b c x hx Q) := by
    simp only [chartOptionalRow,originalMaskedOptional,ContinuousLinearMap.smul_apply,y,(extChartAt I₀ c).left_inv hx]
    rw [heldChartSquare_original b c _ (installedOptionalScalar_smooth D raw z hf i) x hx Q]
  change (∑ i : OldLine n, (chartOptionalRow D raw z sf ds b c i y).smulRight
    (seed.columns ((extChartAt I₀ c).symm (extChartAt I₀ c x)) (integerEnergyValue z.oldRows (fun j => (v j:Real.Angle)) i))) Q =
    (Nrm x).subtypeL (originalFourierResidual D raw z sf ds x (fun _ => (seed.normalColumn x).toLinearMap)
      (fun j => (v j:Real.Angle)) (originalStressFrame b c x hx Q))
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,(extChartAt I₀ c).left_inv hx,
    originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul,row]
  rfl

include b in
theorem residual_shadow_continuous (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf j)) (hsite : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds j)) :
    Continuous (shadow D f (residual D raw z sf ds seed (lo := lo) (hi := hi))) :=
  shadow_continuous b D f _ _ (chartResidual_smooth b D raw z sf ds seed hf hflag hsite)
    (chartResidual_original b D raw z sf ds seed hf)

variable (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "Test" => trial D raw z m ρ θ d ds δ C code ε f
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Res" => residual D raw z sf ds seed

/-- The actual polynomial field is expressed by common fixed angular
samples of one smooth operator on the original stress bundle. -/
def polynomial (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {lo hi : ℝ} {f : M → ReferenceAmbient n}
    (F : ∀ k : PaidMark n M lo hi, Old k.1 →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f k.1)
    (t : Finset (Torus (n/20))) (c : t → Frequency (n/20) →₀ ℂ) (k : PaidMark n M lo hi) :
    (Probe D.atlas → ℝ) →L[ℝ] ReferenceAmbient n :=
  ∑ i : t, realPolynomial (c i) k.2.1 • shadow D f F (k.1,i.val,k.2.2)

theorem polynomial_normal (F : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1)
    (t : Finset Angles) (c : t → Freq →₀ ℂ) (k : Marks) (s : G) :
    polynomial D F t c k s∈Nrm k.1 := by
  simp only [polynomial,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  exact (Nrm k.1).sum_mem fun i _ => (Nrm k.1).smul_mem _ (F (k.1,i.val,k.2.2) _).property

/-- Adjacent charts describe the same actual field. The chart formula
uses real representatives only for the finitely many fixed sample angles. -/
def chartPolynomial (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (A : M → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n →L[ℝ] ReferenceAmbient n)
    (c₀ : M) (t : Finset (Torus (n/20))) (c : t → Frequency (n/20) →₀ ℂ)
    (y : HeldChartMark (CriticalEmbedding.E n) (n/20)) : (Probe D.atlas → ℝ) →L[ℝ] ReferenceAmbient n :=
  ∑ i : t, realPolynomial (c i) (fun j => (y.2.1 j:Real.Angle)) •
    (A c₀ (y.1,(fun j => (i.val j).toReal),y.2.2)).comp (displayed b D c₀ y.1)

theorem chartPolynomial_smooth (A : M → Lifts → Y →L[ℝ] Amb)
    (smooth : ∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi), ContDiffAt ℝ ∞ (A c) (extChartAt I₀ c c,v,s.val))
    (c₀ : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (t : Finset Angles) (c : t → Freq →₀ ℂ) :
    ContDiffAt ℝ ∞ (chartPolynomial b D A c₀ t c) (extChartAt I₀ c₀ c₀,v,s.val) := by
  let y : Lifts := (extChartAt I₀ c₀ c₀,v,s.val)
  have proj := (displayed_smoothAt b D c₀ y.1 ((extChartAt I₀ c₀).map_source (mem_extChartAt_source (I := I₀) c₀))).comp y contDiffAt_fst
  apply ContDiffAt.sum
  intro i _
  have phase := (realPolynomial_lift_smooth (c i)).contDiffAt.comp y (contDiffAt_fst.comp y contDiffAt_snd)
  have move (u : Angles) : ContDiff ℝ ∞ (fun w : Lifts => (w.1,(fun j => (u j).toReal),w.2.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  exact phase.smul (((smooth c₀ (fun j => (i.val j).toReal) s).comp y (move i.val).contDiffAt).clm_comp proj)

theorem chartPolynomial_original (F : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (A : M → Lifts → Y →L[ℝ] Amb)
    (link : ∀ (c x : M) (hx : x∈(extChartAt I₀ c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
      A c (extChartAt I₀ c x,v,s.val) Q=(F (x,(fun i => (v i:Real.Angle)),s)
        (originalStressFrame (I := 𝓘(ℝ,CriticalEmbedding.E n)) b c x hx Q):Amb))
    (c₀ x : M) (hx : x∈(extChartAt I₀ c₀).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi)
    (t : Finset Angles) (c : t → Freq →₀ ℂ) :
    chartPolynomial b D A c₀ t c (extChartAt I₀ c₀ x,v,s.val)=polynomial D F t c (x,(fun j => (v j:Real.Angle)),s) := by
  apply Finset.sum_congr rfl
  intro i _
  have angle : (fun j => (((i.val j).toReal):Real.Angle))=i.val := funext fun _ => Real.Angle.coe_toReal _
  have eq := shadow_charts b D f F A link c₀ x hx (fun j => (i.val j).toReal) s
  rw [angle] at eq
  exact congrArg (fun H : G →L[ℝ] Amb => realPolynomial (c i) (fun j => (v j:Real.Angle)) • H) eq

/-- All finite angular data and the positive multiplier are shared by
the entire compact marked space. The finite sampled coefficient produces
a normal value before any projection, and every chart uses the same data. -/
def Installed : Prop :=
  ∃ (F : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (A : M → Lifts → Y →L[ℝ] Amb)
    (t : Finset Angles) (c : t → Freq →₀ ℂ) (a : ℝ), 0<a ∧
    (∀ (k : Marks) (v : G), polynomial D F t c k v∈Nrm k.1) ∧
    (∀ (x : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi), ContDiffAt ℝ ∞
      (chartPolynomial b D A x t c) (extChartAt I₀ x x,v,s.val)) ∧
    (∀ (c₀ x : M) (hx : x∈(extChartAt I₀ c₀).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      chartPolynomial b D A c₀ t c (extChartAt I₀ c₀ x,v,s.val)=
        polynomial D F t c (x,(fun j => (v j:Real.Angle)),s)) ∧
    ∀ «λ»≥a, ∀ k : Marks, Surjective
      ((Res k).comp (Hold k).ker.subtypeL + «λ» • Test (polynomial D F t c) k)

include g in
/-- The same coefficient seed has the prescribed unit energy and three
independent columns throughout the slow base. Its physical Fourier
contribution is retained with coefficient one in the enlarged map. -/
theorem install (hn : 11≤n) (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf j)) (hsite : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds j))
    (hcut : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d j))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x, Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a,
      Installed b D raw z sf ds seed m ρ θ d δ C code ε (lo := lo) (hi := hi) := by
  obtain ⟨a,ha,works⟩ := paid_margin b D raw z m ρ θ d ds δ C code f g sf (by omega) hf hcut hfRef inj win
  refine ⟨a,ha,?_⟩
  intro e he
  obtain ⟨F,A,r,L,cont,smooth,link,margin⟩ := works e he
  let Slow := M × Icc lo hi
  let reorder (k : Slow × Angles) : Marks := (k.1.1,k.2,k.1.2)
  have hc : Continuous reorder := (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have approx := compact_family_uniform_approximation (shadow D f F ∘ reorder) (cont.comp hc) (r/2) (half_pos margin.1)
  obtain ⟨t,c,approx⟩ := approx
  have near (k : Marks) : ‖polynomial D F t c k-shadow D f F k‖<r/2 := approx (k.1,k.2.2) k.2.1
  obtain ⟨μ,hμ,onto⟩ := large_multiple D raw z m ρ θ d ds δ C code e f g
    (shadow D f F) (polynomial D F t c) r L margin near (residual D raw z sf ds seed)
    (residual_shadow_continuous b D raw z sf ds seed hf hflag hsite)
  exact ⟨F,A,t,c,μ,hμ,polynomial_normal D F t c,(fun x v s => chartPolynomial_smooth b D A smooth x v s t c),
    (fun c₀ x hx v s => chartPolynomial_original b D F A link c₀ x hx v s t c),onto⟩

include g in
/-- The same positive coupling realizes the mixed kernel geometry at every
mark and the polynomial endpoint for the specified normal seed. -/
theorem choose_mixed_endpoint (hn : 11≤n) (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf j)) (hsite : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds j))
    (hcut : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d j))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x, Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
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
      Installed b D raw z sf ds seed m ρ θ d δ C code e (lo := lo) (hi := hi) := by
  have basic := NativeMainlineWindow.basic D raw z m ρ sf θ d ds b g lo hi δ C code full
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨a,ha,endpoint⟩ := install b D raw z sf ds seed m ρ θ d δ C code g hn hf hflag hsite hcut hfRef inj held
  obtain ⟨e,he,κ,hκ,geometry,marks,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d g lo hi δ C code seed (by omega : 4≤n) hf hcut full (min upper a) (lt_min hu ha)
  exact ⟨e,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,
    endpoint e ⟨he.1,he.2.le.trans (min_le_right _ _)⟩⟩

#print axioms choose_mixed_endpoint

include g in
/-- From the original reference immersion and the original paid window,
elect the actual coefficient matrices and the full-angle enlarged endpoint.
The same seed works for all sufficiently small positive coupling values. -/
theorem elect_original_enlarged_endpoint (hn : 11≤n) (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (sf j)) (hsite : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (ds j))
    (hcut : ∀ j, ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (d j))
    (hfRef : ContMDiff I₀ 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x, Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ U : UnitReferenceSeed (E := E₀) f,
      (∀ x, 3≤Module.finrank ℝ (U.normalColumn x).toLinearMap.range) ∧
      (∀ x, (1/2 : ℝ)*∑ i : Fin 4, ‖accelerationColumn (U.normalColumn x).toLinearMap i‖^2/(residualFrequency i)^2=1) ∧
      ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a,
        Installed b D raw z sf ds U m ρ θ d δ C code ε (lo := lo) (hi := hi) := by
  have dim : Module.finrank ℝ E₀=n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  obtain ⟨U⟩ := exists_unitReferenceSeed hn dim f hfRef inj
  exact ⟨U,U.normal_rank,U.normal_energy,install b D raw z sf ds U m ρ θ d δ C code g hn hf hflag hsite hcut hfRef inj win⟩

#print axioms residual_shadow_continuous
#print axioms chartPolynomial_original
#print axioms install
#print axioms elect_original_enlarged_endpoint

end CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint

