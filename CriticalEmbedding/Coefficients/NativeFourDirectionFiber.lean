import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection
import CriticalEmbedding.Coefficients.NativeTerminalElection

/-! Joint election of the original integer, flags, detector, receiver
code, smooth coefficient field and positive-coupling rotation. The
integer remains selectable inside every prescribed open neighborhood
after the sites are fixed. The same field works for every later
positive-measure restriction of the spherical rotation parameters. -/

noncomputable section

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
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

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
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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

open MeasureTheory
open scoped MeasureTheory
private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

def OriginalFourDirectionWindow (ord : lo≤hi) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ t : ℝ,0<t ∧ ∀ e∈Ioc 0 t,∃ E : Endp e,
    ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
      (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
      ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
        ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
        (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (f := f) (lo := lo) (hi := hi) «D» raw z m ρ sf θ d ds δ C code e y.1 y.2 E.fourier
            (fun i => radius i (y.1,y.2.val))))) ∧
        NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
        ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter,extra q) →
          ∀ Vᵣ : Set Parameter,IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ,extra q ∧
            OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q

def NativeFourDirectionFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (ord : lo≤hi) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := IM) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := IM) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := IM) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows IM (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed ord imm ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held


theorem from_terminal (tail : 6400*(2048+1)≤n) (ord : lo≤hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (r : ℝ)
    (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (f₀ j))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ))
    (full : NativeTerminalFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C) :
    NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C ord imm := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeFourDirectionFiber
  intro actual base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,mem,cand,pay,mixed,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  refine ⟨z,m,mem,cand,pay,mixed,?_,initial,prefixPass⟩
  exact elect_original_four_rotations_with_spray b «D» actual z m ρ sf θ d ds δ C code seed g ord tail href imm
    (fun i => (hf i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i))
    prog.switch_smooth sites.layout.selector_smooth sites.layout.donor_smooth pay
    base sw K O η sites

/-- Both bounds depend only on the dimension. The chart centers,
manifold, metric, parameter neighborhood and Fourier radii do not enter
either estimate. -/
def originalFourThreshold : ℕ := max nativeBasicRankThreshold (6400*(2048+1))

theorem exists_native_four_directions (hn : originalFourThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) (ord : lo≤hi) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lo hi C ord hiF := by
  intro hd
  have basic : nativeBasicRankThreshold≤n := (le_max_left _ _).trans hn
  have tail : 6400*(2048+1)≤n := (le_max_right _ _).trans hn
  obtain ⟨seed,r,hr,hpos,«D»,hD,C,hC,dist,old,ho,bank,hb,lib,w,t,hseed,hbasic,full⟩ :=
    exists_native_terminal basic f hf hiF g U hU Nmin lo hi hl
  refine ⟨seed,r,hr,hpos,«D»,hD,C,hC,dist,old,ho,bank,hb,lib,w,t,hseed,hbasic,?_⟩
  intro region hreg
  exact from_terminal (b := _) («D» := «D») (seed := seed) (g := g) (C := C)
    tail ord hf hiF r Nmin (fun _ _ => 0) (fun _ => contMDiff_const) t old bank w region (full region hreg)

#print axioms from_terminal
#print axioms exists_native_four_directions
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
