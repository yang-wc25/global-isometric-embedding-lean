import CriticalEmbedding.Coefficients.NativeCubicSheetComparison
import CriticalEmbedding.Coefficients.NativeOriginalGraphSelection

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section
open MeasureTheory
open scoped MeasureTheory

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)


open Module MeasureTheory CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped MeasureTheory

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "MarkModel" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Patch" e:arg => MaterialKernelPatch «D» raw z m ρ sf θ d ds e δ C code (f := f)
local notation "D₄" => (n-1-96*96)
local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "Pivots" => (Fin 4 → Fin (Module.finrank ℝ Cov))
local notation "allPivots" => (fun (e : Pivots) (j : Fin 4) => originalMaterialPivot (X := Cov) (e j))

theorem elect_original_four_rotations_with_spray (ord : lo≤hi) (tail : 6400*(2048+1)≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
            ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  have comparison := original_kernel_graph_comparison
    (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
    (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (g := g) ((by decide : 100 ≤ 6400*(2048+1)).trans tail) imm hf
  exact elect_original_four_rotations_with_spray_of_comparison
    (lo := lo) (hi := hi) (f := f)
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (seed := seed) (b := b) (g := g)
    ord tail href imm hf hflag hsite hinner comparison full numeric sw K O η installed

/-- The four-direction election with its original output ordering. -/
theorem elect_original_four_rotations (ord : lo≤hi) (tail : 6400*(2048+1)≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
            ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  have comparison := original_kernel_graph_comparison
    (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
    (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (g := g) ((by decide : 100 ≤ 6400*(2048+1)).trans tail) imm hf
  exact elect_original_four_rotations_of_comparison
    (lo := lo) (hi := hi) (f := f)
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (seed := seed) (b := b) (g := g)
    ord tail href imm hf hflag hsite hinner comparison full numeric sw K O η installed

section RegularRotation

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open RewrittenPrefix MaterialDirection

private local instance regularRotationFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- The original four-frame election chooses one rotation for every physical
mark. In the actual chart at each mark, every normalized regular direction
has an analytic sheet and the compressed complex pencil has the original
one- and two-direction bounds. The velocity is the second component of the
same raw readout. -/
theorem elect_original_regular_cubic_sheets (hn : nativeComplexDirectionThreshold ≤ n)
    (ord : lo ≤ hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧
    ∃ e ∈ Ioo 0 upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0 < radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k, 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
            ∀ R : Set Parameter, IsOpen R → 0∈R → ∃ q∈R, extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q ∧
              ∀ mark : Marks, ∃ (μ : ChartSpace → UnitMark) (v : ChartSpace) (P : (Patch e) ord radius B μ),
                sprayMark ord (μ v)=mark ∧ ∃ hq : (q,v)∈P.rawSource,
                  let s := (v,(P.rawRead (q,v)).2)
                  let hs := P.within_support (materialRawDecode (n := n) q,v) hq
                  let W := materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)
                  let C₀ := P.cubicCompression b q s hs imm
                  let A := Submodule.span ℝ (Set.range (P.cubicBeta s))
                  ∃ (c : «D».atlas.centers) (hx : (μ v).1.1 ∈ (extChartAt IM (c : M)).source),
                    «D».atlas.bump c (μ v).1.1=1 ∧
                    let basis := (materialCoframe b hx).map (P.cotangentReindex s hs).symm
                    let residual := cubicComplexResidual basis W C₀
                    finrank ℝ C₀.ker=n ∧
                    (∀ reg : RetainedBasicRegister,
                      let columns := (nativeBasicFirstMatrix (I := IM) (n := n) (M := M) (pos := pos) «D» raw (μ v).1.1
                        (materialChartBasis b hx) reg).map (algebraMap ℝ ℂ)
                      let basic := Submodule.span ℂ (Set.range columns.col)
                      ∀ Q ∈ residual, Q ≠ 0 →
                        97*n/100 ≤ Q.rank ∧ 9*finrank ℂ basic <
                          10*finrank ℂ ((Matrix.toBilin (Pi.basisFun ℂ (Fin n)) Q).restrict basic).range) ∧
                    (∀ a : Fin n → ℂ, a≠0 → finrank ℂ
                      (complexPencilRadical residual (Submodule.span ℂ ({a} : Set _))) ≤
                        n-1+13603*(Nat.sqrt n+1)) ∧
                    (∀ a : Fin 2 → Fin n → ℂ, LinearIndependent ℂ a → finrank ℂ
                      (complexPencilRadical residual (Submodule.span ℂ (Set.range a))) ≤
                        13603*(Nat.sqrt n+1)) ∧
                    ∀ (i : Fin (finrank ℝ Cov)) (u : Cov), (originalMaterialPivot (X := Cov) i).read u=1 →
                      finrank ℝ (rightAt W C₀ u)=96 → Surjective (intrinsicTerminalSchur W A C₀ u) →
                    ∃ (φ : RealChartSpace D₄ → Cov) (S : Set (RealChartSpace D₄)),
                      IsOpen S ∧ 0∈S ∧ φ 0=u ∧ AnalyticOnNhd ℝ φ S ∧
                      (∀ y∈S,Injective (fderiv ℝ φ y)) ∧
                      (∀ y∈S,(originalMaterialPivot (X := Cov) i).read (φ y)=1) ∧
                      (∀ y∈S,finrank ℝ (rightAt W C₀ (φ y))=96) ∧
                      (∀ y∈S,Surjective (intrinsicTerminalSchur W A C₀ (φ y))) ∧
                      ∃ (J : Type) (_ : Countable J),
                        Nonempty (IntrinsicCubicBadCharts W C₀ (P.cubicBeta s) (P.cubicMask s) φ S J) := by
  have comparison := original_kernel_graph_comparison
    (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
    (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (g := g) ((by decide : 100 ≤ 6400*(2048+1)).trans (fourSelection_threshold hn).2.1) imm hf
  exact elect_original_regular_cubic_sheets_of_comparison
    (lo := lo) (hi := hi) (f := f)
    («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (seed := seed) (b := b) (g := g)
    hn ord href imm hf hflag hsite hinner comparison full numeric sw K O η installed upper hu

end RegularRotation
#print axioms elect_original_regular_cubic_sheets
#print axioms elect_original_four_rotations_with_spray
#print axioms elect_original_four_rotations
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
