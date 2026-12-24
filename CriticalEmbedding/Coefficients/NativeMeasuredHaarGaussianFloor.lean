import CriticalEmbedding.Coefficients.NativeMeasuredHaarPriceCore
import CriticalEmbedding.Coefficients.NativeMeasuredHaarTests
import CriticalEmbedding.Coefficients.NativeMeasuredHaarMassFloor

/-! Gaussian tests on the original finite centers. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable (J : ℕ) (charge fund cap τ : ℝ)

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
variable {names}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Nrm" => normalSpace (I := IM) f
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "bCount" => «D».beforePulse
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section OriginalFrozenTarget

section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsRaw" => (CriticalEmbedding.E («D».beforePulse+1) × Amb)
local notation "ObsOut" => CriticalEmbedding.E qFrame

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*Recipe.pulsePhase innerData x
local notation "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
      incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
        (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)

section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint

section FundedMeanColumns

open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
local notation "pencilShellAt" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "pencilShell" => pencilShellAt i

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))

section IndexedHaarPrices

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)

local notation "pShape" h₀:arg => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "pJet" h₀:arg => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "value₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pShape h₀ (Prod.fst p))
local notation "jet₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pJet h₀ (Prod.fst p))

local notation "HaarStem" => (HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)
local notation "HaarParameter" => (HaarStem × ((Vg→L[ℝ]ObsOut) ×
  (Model→L[ℝ]Vg→L[ℝ]ObsOut))) × (ObsOut→L[ℝ]Target)

/-- A common physical lower bound follows from the center test on the two
true ground vectors, the bounded positive imaginary Hessian, and the original
positive Haar mass of each cell. -/
theorem OriginalTerminalTemplates.tested_angular_haar_floor_of_gaussian
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {δ₁ upper «λ» amplitude gain:ℝ} (small:δ₁≤r) (hr:0<r) («hλ»:0<«λ») (hg:0<gain)
    (bounds:book.GaussianBounds δ₁ upper «λ» amplitude) :
    ∃ γ>0,book.TestedAngularHaarFloor δ₁ upper gain γ := by
  obtain ⟨m,hm,masses⟩:=book.haar_mass_floor haar compact mass
  obtain ⟨b,hb,hessian⟩:=gaussian_form_mass_floor n «λ» amplitude «hλ»
  let weight:=b*(1/2:ℝ)*gain
  have hw:0<weight:=mul_pos (mul_pos hb (by norm_num)) hg
  refine ⟨(weight*r)*m,mul_pos (mul_pos hw hr) hm,?_⟩
  intro i side a stem move row jet «near» onto frame upperBound amplitude₀ inRange pair q₀ qNear
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let src:=T.source a.center.val
  let l:=a.haarSheet (registry:=book)
  let L:=bodies i l cell.d
  let μ:=laws i l cell.d
  letI:μ.IsAddHaarMeasure:=haar i l cell.d
  let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have hC:‖row-(a.nominalJetPair book).1‖≤r:=
    clm_norm_sub_le_of_dist_le
      ((le_max_left (_root_.Dist.dist row (a.nominalJetPair book).1)
        (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small))
  have hD:‖jet-(a.nominalJetPair book).2‖≤r:=
    clm_norm_sub_le_of_dist_le
      ((le_max_right (_root_.Dist.dist row (a.nominalJetPair book).1)
        (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small))
  let sg:ℝ:=if side then 1 else -1
  have node:=T.haar_box a.center live a.selected stem (move.trans small) row hC jet hD q₀ qNear
    sg (by simpa only [sg,sub_self,abs_zero] using T.positive.le)
  obtain ⟨_,_,scale,_,opened,regular,_⟩:=T.paid a.center
  let law:=compactMaterialHaar L μ
  letI:IsFiniteMeasure law:=(compactMaterialHaar_spec L μ (compact i l cell.d)).1
  let field:=fun θ:L=>jointPhysicalHaarIntegrand j₀ met eb src cell amplitude₀ (θ.val,((stem,(row,jet)),frame))
  have integrable:Integrable field law:=jointPhysicalHaarColumn_integrable j₀ met eb src cell positive
    amplitude₀ inRange.1 (inRange.2.trans scale) L (compact i l cell.d) μ opened regular onto node.1 frame
  have comparison (θ:L):weight*r≤sg*field θ q₀:=by
    let p:=a.gaussianRaw book (amplitude₀ • θ.val,((stem,(row,jet)),frame))
    have gh:=bounds i side a stem move row jet «near» frame upperBound amplitude₀ ⟨inRange.1.le,inRange.2⟩ θ.val θ.property
    have form:‖p.2.1‖≤amplitude:=
      (show ‖p.2.1‖≤‖p‖ from (le_max_left _ _).trans (le_max_right _ _)).trans gh.2
    have mh:=hessian p.2.1 form gh.1
    have ground:=pair θ.val θ.property
    have angle: r≤sg*mixedStressCovector j₀ p.1 p.1 q₀:=
      ((node.2 amplitude₀ inRange.1 inRange.2).1 θ.val θ.property).1.le
    have scalar:weight≤nativeGaussianMass p.2.1*(1/2:ℝ)*(‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2):=
      mul_le_mul (mul_le_mul_of_nonneg_right mh (by norm_num)) ground hg.le
        (mul_nonneg (hb.le.trans mh) (by norm_num))
    calc
      weight*r≤(nativeGaussianMass p.2.1*(1/2:ℝ)*(‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2))*
          (sg*mixedStressCovector j₀ p.1 p.1 q₀):=mul_le_mul scalar angle hr.le (hw.le.trans scalar)
      _=sg*field θ q₀:=by change _=sg*((nativeGaussianMass p.2.1*(1/2:ℝ)*
          (‖p.2.2.2.1‖^2+‖p.2.2.2.2‖^2))*mixedStressCovector j₀ p.1 p.1 q₀);ring
  have integral:=integral_mono (integrable_const (weight*r))
    (((ContinuousLinearMap.apply ℝ ℝ q₀).integrable_comp integrable).const_mul sg) comparison
  have massBound:m≤law.real univ:=masses i side a
  calc
    (weight*r)*m ≤ (weight*r)*law.real univ:=mul_le_mul_of_nonneg_left massBound (mul_nonneg hw.le hr.le)
    _ ≤ sg*(a.jointColumnAtScale (registry:=book) amplitude₀) ((stem,(row,jet)),frame) q₀:=by
      change _≤sg*(∫ t,field t ∂law) q₀
      rw [ContinuousLinearMap.integral_apply integrable,←integral_const_mul]
      simpa only [integral_const,smul_eq_mul,mul_comm (law.real univ) (weight*r)] using integral

theorem OriginalTerminalTemplates.tested_haar_floor_of_gaussian
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    {δ₁ upper «λ» amplitude gain:ℝ} (small:δ₁≤r) (hr:0<r) («hλ»:0<«λ») (hg:0<gain)
    (bounds:book.GaussianBounds δ₁ upper «λ» amplitude) :
    ∃ γ>0,book.TestedHaarFloor δ₁ upper gain γ := by
  obtain ⟨γ,hγ,all⟩:=book.tested_angular_haar_floor_of_gaussian positive haar compact mass small hr «hλ» hg bounds
  exact ⟨γ,hγ,fun i side a stem move row jet «near» onto frame upperBound pair q qNear=>
    all i side a stem move row jet «near» onto frame upperBound r ⟨hr,le_rfl⟩ pair q qNear⟩

/-- The actual frequency supplied by the whole Gaussian value controls
the norm of the original positive-sheet integral relative to its own
reading. No singular-value estimate enters this purchase. -/
theorem OriginalTerminalTemplates.positive_column_ratio_of_gaussian
    (positive:∀ v:Vg,v≠0→0<met v v) (haar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k))
    {δ₁ upper «λ» amplitude:ℝ} (small:δ₁≤r) (value:book.GaussianBounds δ₁ upper «λ» amplitude) :
    book.PositiveColumnRatio δ₁ upper (bareAngularStressPrice j₀ amplitude/r) := by
  intro i a stem move row jet «near» onto frame bound q₀ qNear
  let T:=book.template i true a.room
  let cell:=T.cell a.center
  let src:=T.source a.center.val
  let l:=a.haarSheet (registry:=book)
  let L:=bodies i l cell.d
  let μ:=laws i l cell.d
  letI:μ.IsAddHaarMeasure:=haar i l cell.d
  let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have hC:‖row-(a.nominalJetPair book).1‖≤r:=
    clm_norm_sub_le_of_dist_le
      ((le_max_left (_root_.Dist.dist row (a.nominalJetPair book).1)
        (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small))
  have hD:‖jet-(a.nominalJetPair book).2‖≤r:=
    clm_norm_sub_le_of_dist_le
      ((le_max_right (_root_.Dist.dist row (a.nominalJetPair book).1)
        (_root_.Dist.dist jet (a.nominalJetPair book).2)).trans («near».trans small))
  have stressNear:‖q₀-(a.room.val.stress ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) Prod.snd T.null a.mark:Vg)‖≤r:=by
    rw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
    exact qNear
  have node:=T.haar_box a.center live a.selected stem (move.trans small) row hC jet hD q₀
    stressNear (1:ℝ) (by simpa only [sub_self,abs_zero] using T.positive.le)
  obtain ⟨_,_,scale,_,opened,regular,_⟩:=T.paid a.center
  apply jointPhysicalHaarColumn_self_price_of_frequency j₀ met eb src cell positive r T.positive
    scale L (compact i l cell.d) μ opened regular onto node.1 frame q₀ T.positive
  intro θ hθ
  let raw:=a.gaussianRaw book (r • θ,((stem,(row,jet)),frame))
  have cap:‖raw‖≤amplitude:=
    (value i true a stem move row jet «near» frame bound r ⟨T.positive.le,le_rfl⟩ θ hθ).2
  refine ⟨(show ‖raw.1‖≤‖raw‖ from le_max_left _ _).trans cap,?_⟩
  simpa only [one_mul] using ((node.2 r T.positive le_rfl).1 θ hθ).1.le

end IndexedHaarPrices

end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
