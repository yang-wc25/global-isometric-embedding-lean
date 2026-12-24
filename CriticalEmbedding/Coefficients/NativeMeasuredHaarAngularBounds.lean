import CriticalEmbedding.Coefficients.NativeMeasuredHaarPriceCore
import CriticalEmbedding.Coefficients.NativeMeasuredHaarTests

/-! Angular bounds before choosing the strength and scale. -/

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

theorem OriginalTerminalTemplates.whole_gaussian_prices_before_scale (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (ca:∀ i,ContinuousOn ((pJet i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (compact:∀ i l k,IsCompact (bodies i l k)) (upper:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ «λ»>0,∃ value>0,book.GaussianBounds δ₁ upper «λ» value ∧
      ∀ J,∃ price>0,book.GaussianJets δ₁ upper J price := by
  classical
  let I:=Σ i:«ι»,Σ side:Bool,book.rooms i side
  have each (j:I):=(book.template j.1 j.2.1 j.2.2).joint_gaussian_prices_before_scale
    positive (cp j.1) (ca j.1) (compact j.1) upper
  choose d pos below «λ₀» «positiveλ» cost posCost atZero jets using each
  obtain ⟨dd,posδ,tubes⟩:=positive_floor_on_finset d pos Finset.univ
  obtain ⟨«λ»,«posλ»,floors⟩:=positive_floor_on_finset «λ₀» «positiveλ» Finset.univ
  have finitePrice (p:I→ℝ) (hp:∀ j,0<p j) :
      0<1+(∑ j,p j) ∧ ∀ j,p j≤1+(∑ j,p j) := by
    have nonneg:0≤∑ j,p j:=Finset.sum_nonneg (fun j _=>(hp j).le)
    refine ⟨by linarith,?_⟩
    intro j
    have le:=Finset.single_le_sum (fun l _=>(hp l).le) (Finset.mem_univ j)
    linarith
  obtain ⟨valuePos,values⟩:=finitePrice cost posCost
  let δ₁:=min r dd
  have cut (j:I):δ₁≤d j:=(min_le_right _ _).trans (tubes j (Finset.mem_univ j))
  refine ⟨δ₁,lt_min hr posδ,min_le_left _ _,«λ»,«posλ»,_,valuePos,?_,?_⟩
  · intro i side a stem move row jet «near» frame frameBound scale hs θ hθ
    let j:I:=⟨i,side,a.room⟩
    let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have h:=atZero j a.center live a.selected (stem,(row,jet)) ((max_le move «near»).trans (cut j))
      frame frameBound scale hs θ hθ
    exact ⟨fun u=>(mul_le_mul_of_nonneg_right (floors j (Finset.mem_univ j)) (sq_nonneg ‖u‖)).trans
      (h.1 u),h.2.trans (values j)⟩
  · intro J
    choose p hp paid using fun j:I=>jets j J
    obtain ⟨positiveP,prices⟩:=finitePrice p hp
    refine ⟨_,positiveP,?_⟩
    intro i side a stem move row jet «near» frame frameBound scale hs θ hθ k hk
    let j:I:=⟨i,side,a.room⟩
    let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    exact (paid j a.center live a.selected (stem,(row,jet)) ((max_le move «near»).trans (cut j))
      frame frameBound scale hs θ hθ k hk).trans (prices j)

/-- Both signs and every preferred chart use one closed perturbation tube.
The magnitude price and the physical margin precede the angular scale.
The positive scale and the derivative order may affect the derivative price. -/

theorem OriginalTerminalTemplates.whole_price_at_scale {δ₁ upper cost:ℝ} {J:ℕ} {a:ℝ}
    (paid:book.AngularHaarJets δ₁ upper a J cost) :
    book.WholeHaarPrice δ₁ upper J cost a := by
  intro i side live stem move row jet «near» frame bound
  have reads:=paid i side live stem move row jet «near» frame bound
  refine ⟨?_,reads⟩
  simpa only [norm_iteratedFDeriv_zero] using reads 0 (Nat.zero_le J)

theorem OriginalTerminalTemplates.whole_price_at_original_radius {δ₁ upper cost:ℝ} {J:ℕ}
    (paid:book.AngularHaarJets δ₁ upper r J cost) :
    book.WholeHaarPrice δ₁ upper J cost := book.whole_price_at_scale paid

theorem OriginalTerminalTemplates.tested_floor_at_scale {δ₁ upper gain margin:ℝ}
    {a:ℝ} (ha:a∈Ioc 0 r) (floor:book.TestedAngularHaarFloor δ₁ upper gain margin) :
    book.TestedHaarFloor δ₁ upper gain margin a := by
  intro i side live stem move row jet «near» onto frame bound
  exact floor i side live stem move row jet «near» onto frame bound a ha

theorem OriginalTerminalTemplates.tested_floor_at_original_radius {δ₁ upper gain margin:ℝ}
    (hr:0<r) (floor:book.TestedAngularHaarFloor δ₁ upper gain margin) :
    book.TestedHaarFloor δ₁ upper gain margin := book.tested_floor_at_scale ⟨hr,le_rfl⟩ floor

theorem OriginalTerminalTemplates.whole_uniform_angular_haar_jets (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (ca:∀ i,ContinuousOn ((pJet i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (upper:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∀ J:ℕ,∃ price>0,∀ scale∈Icc 0 r,
      book.AngularHaarJets δ₁ upper scale J price := by
  classical
  let I:=Σ i:«ι»,Σ side:Bool,book.rooms i side
  have each (j:I):=(book.template j.1 j.2.1 j.2.2).uniform_angular_haar_norms
    positive (cp j.1) (ca j.1) (haar j.1) (compact j.1) upper
  choose d pos smaller value positiveValue bounded all using each
  obtain ⟨dd,hd,small⟩:=positive_floor_on_finset d pos Finset.univ
  let δ₁:=min r dd
  have finiteMax (f₁:I→ℝ) (hp:∀ j,0<f₁ j) :
      0 < 1+(∑ j,f₁ j) ∧ ∀ j,f₁ j≤1+(∑ l,f₁ l) := by
    have nonneg : 0≤∑ j,f₁ j := Finset.sum_nonneg (fun j _=>(hp j).le)
    refine ⟨by linarith,fun j=>?_⟩
    exact (Finset.single_le_sum (fun l _=>(hp l).le) (Finset.mem_univ j)).trans (by linarith)
  refine ⟨δ₁,lt_min hr hd,min_le_left _ _,?_⟩
  intro J
  choose price positivePrice atJet using fun j:I=>all j J
  obtain ⟨hM,bounds⟩:=finiteMax price positivePrice
  refine ⟨_,hM,?_⟩
  intro scale hscale i side a stem move row jet «near» frame fit k hk
  let j:I:=⟨i,side,a.room⟩
  let anchor:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=
    ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  have close:_root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤d j:=
    (max_le move «near»).trans ((min_le_right r dd).trans (small j (Finset.mem_univ j)))
  exact (atJet j scale hscale a.center anchor a.selected (stem,(row,jet)) close frame fit k hk).trans (bounds j)

theorem OriginalTerminalTemplates.whole_haar_bounds_before_strength (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (ca:∀ i,ContinuousOn ((pJet i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) (upper:ℝ) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,(∀ strength₁:ℝ,0<strength₁ → ∃ γ>0,book.AngularHaarBounds δ₁ strength₁ upper M₀ γ) ∧
      ∀ scale∈Ioc 0 r,∀ J:ℕ,∃ price>0,book.AngularHaarJets δ₁ upper scale J price := by
  classical
  let I := Σ i:«ι»,Σ s:Bool,book.rooms i s
  have each (j:I) := (book.template j.1 j.2.1 j.2.2).joint_haar_prices_before_strength
    positive (cp j.1) (ca j.1) (haar j.1) (compact j.1) (mass j.1) upper
  choose d pos smaller cap posCap floorAt jets using each
  obtain ⟨dd,hd,small₀⟩ := positive_floor_on_finset d pos Finset.univ
  let δ₁ := min r dd
  have shrink (j:I) : δ₁≤d j := (min_le_right _ _).trans (small₀ j (Finset.mem_univ j))
  have finiteMax (f₁:I→ℝ) (hp:∀ j,0<f₁ j) :
      0 < 1+(∑ j,f₁ j) ∧ ∀ j,f₁ j≤1+(∑ l,f₁ l) := by
    have nonneg : 0≤∑ j,f₁ j := Finset.sum_nonneg (fun j _=>(hp j).le)
    refine ⟨by linarith,fun j=>?_⟩
    exact (Finset.single_le_sum (fun l _=>(hp l).le) (Finset.mem_univ j)).trans (by linarith)
  obtain ⟨hCap,capped⟩ := finiteMax cap posCap
  refine ⟨δ₁,lt_min hr hd,min_le_left _ _,_,hCap,?_,?_⟩
  · intro strength₁ hs
    choose floor₁ posFloor bounds using fun j=>floorAt j strength₁ hs
    obtain ⟨γ,hγ,lower⟩:=positive_floor_on_finset floor₁ posFloor Finset.univ
    refine ⟨γ,hγ,?_⟩
    intro i side a stem move row jet «near» frame fit
    let j:I := ⟨i,side,a.room⟩
    let anchor : a.room.val.core ×ˢ orthogonalOutputActions ObsOut :=
      ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have close : _root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤d j :=
      (max_le move «near»).trans (shrink j)
    obtain ⟨up,lo⟩ := bounds j a.center anchor a.selected (stem,(row,jet)) close frame fit
    refine ⟨fun scale hs' => (up scale hs').trans (capped j),?_⟩
    intro gain scale hscale v test
    exact (lower j (Finset.mem_univ j)).trans (lo gain scale hscale.1 hscale.2 v test
      (if side then 1 else -1) (by simpa only [j, sub_self, abs_zero] using hr.le))
  · intro scale hscale J
    choose p hp atJet using fun j:I=>jets j scale hscale J
    obtain ⟨hM,M⟩ := finiteMax p hp
    refine ⟨_,hM,?_⟩
    intro i side a stem move row jet «near» frame fit k hk
    let j:I := ⟨i,side,a.room⟩
    let anchor : a.room.val.core ×ˢ orthogonalOutputActions ObsOut :=
      ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
    have close : _root_.Dist.dist (stem,(row,jet)) ((a.mark,a.action),a.nominalJetPair book)≤d j :=
      (max_le move «near»).trans (shrink j)
    exact (atJet j a.center anchor a.selected (stem,(row,jet)) close frame fit k hk).trans (M j)

theorem OriginalTerminalTemplates.whole_haar_bounds_before_scale (hr:0<r)
    (positive:∀ w:Vg,w≠0→0<met w w)
    (cp:∀ i,ContinuousOn ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (ca:∀ i,ContinuousOn ((pJet i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) (pencilShellAt i))
    (haar:∀ i l k,(laws i l k).IsAddHaarMeasure) (compact:∀ i l k,IsCompact (bodies i l k))
    (mass:∀ i l k,0<laws i l k (bodies i l k)) (strength₁ upper:ℝ) (hs:0<strength₁) :
    ∃ δ₁>0,δ₁≤r ∧ ∃ M₀>0,∃ γ>0,book.AngularHaarBounds δ₁ strength₁ upper M₀ γ ∧
      ∀ scale∈Ioc 0 r,∀ J:ℕ,∃ price>0,book.AngularHaarJets δ₁ upper scale J price := by
  obtain ⟨δ₁,hδ,cap,M₀,hM,paid,jets⟩:=
    book.whole_haar_bounds_before_strength hr positive cp ca haar compact mass upper
  obtain ⟨γ,hγ,lower⟩:=paid strength₁ hs
  exact ⟨δ₁,hδ,cap,M₀,hM,γ,hγ,lower,jets⟩

end IndexedHaarPrices

end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
