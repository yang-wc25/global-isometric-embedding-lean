import CriticalEmbedding.Coefficients.NativeCriticalReferenceFiber
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Reference.C1Realization

/-! The incoming pulse interval, the fixed-energy four-rotation and
the held geometry have one common positive coupling. The acceleration
energy is read from the selected rotated columns at the original pulse,
including both endpoints of the physical interval. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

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
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

-- Pull the normalization back along any surjection onto the pulse interval.
private theorem pulseEnergyAtImage {X Y Z : Type*} {pulse : Y → Z}
    (onto : Surjective pulse) (energy : X × Z → ℝ) (y : X × Z)
    (normalized : ∀ s, energy (y.1,pulse s) = (1:ℝ)^2) :
    energy y = 1 := by
  obtain ⟨s,hs⟩ := onto y.2
  have same : (y.1,pulse s) = y := Prod.ext rfl hs
  exact (congrArg energy same).symm.trans ((normalized s).trans (one_pow 2))

-- Select once inside both closed upper bounds and the requested open bound.
private theorem jointPulseCoupling {P : ℝ → Prop} {s t upper : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < upper)
    (chooseAt : ∀ cap > (0:ℝ), ∃ ε ∈ Ioo 0 cap, P ε) :
    ∃ ε ∈ Ioo 0 upper, ε ∈ Ioc 0 s ∧ ε ∈ Ioc 0 t ∧ P ε := by
  obtain ⟨ε,he,hP⟩ := chooseAt (min upper (min s t)) (lt_min hu (lt_min hs ht))
  have limits := he.2.le.trans (min_le_right upper (min s t))
  exact ⟨ε,⟨he.1,he.2.trans_le (min_le_left _ _)⟩,
    ⟨he.1,limits.trans (min_le_left _ _)⟩,⟨he.1,limits.trans (min_le_right _ _)⟩,hP⟩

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
  (lo := lo) (hi := hi) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε'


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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i

/-- The material pulse value has the same prescribed primitive energy
after the actual rotation. The identity uses the selected raw vector and
the two original Fourier frequencies. -/
theorem OriginalFourRotation.unit_pair_energy (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {B : M×ℝ → Arr} {q : Parameter}
    (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (y : PhysicalSlow) (i : Label) :
    (1/2 : ℝ)*(∑ k : Fin 2, (‖pairCos (accel B q y i) k‖^2+‖pairSin (accel B q y i) k‖^2)/
      (TerminalFourierData.harmonicOrder k : ℝ)^2)=1 := by
  refine (true_pair_energy (accel B q y i)).trans (pulseEnergyAtImage (sprayPulse_onto orderₚ)
    (fun point : PhysicalSlow => seedColumnEnergy (accel B q point i)) y ?_)
  intro s
  let unit : UnitSlow := (y.1,s)
  have pull := materialSpray_pullback (f := f) orderₚ radius₁ B (materialRawDecode (n := n) q) unit i
  exact (congrArg (fun col : FourEnergy →L[ℝ] Amb => seedColumnEnergy col) pull).trans
    ((rot.1 (unit,0)).1 i)

/-- Every realization of the pulse can read the chosen point of the
closed interval. The linear rows, their coordinate atlas, and the
residual energy use exactly the same rotation. -/
def PhysicalFourDirectionAt (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧
      (univ : Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧ ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
      (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ sf θ d ds δ C ε
          y.1 y.2 E.fourier (fun _ => 1)))) ∧
      NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B ∧
      ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
        ∀ Vᵣ : Set Parameter, IsOpen Vᵣ → 0∈Vᵣ → ∃ q∈Vᵣ, extra q ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q ∧
          ∀ (y : PhysicalSlow) (i : Label),
            (1/2 : ℝ)*(∑ k : Fin 2,(‖pairCos (accel B q y i) k‖^2+
              ‖pairSin (accel B q y i) k‖^2)/(TerminalFourierData.harmonicOrder k : ℝ)^2)=1

theorem elect_joint_pulse_rotations (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (weight : Fin 4 → M → ℝ) (r : ℝ)
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    (main : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code)
    (mixed : TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r)
    (rot : OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm)
    (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
      PhysicalFourDirectionAt b «D» raw z m ρ sf θ d ds ε δ C code seed imm := by
  obtain ⟨s,hs,good⟩ := rot
  obtain ⟨t,κ₀,ht,_,terminal⟩ := mixed
  obtain ⟨ε,he,es,et,κ,hκ,geom,marks⟩ := jointPulseCoupling hs ht hu
    (NativeMainlineWindow.choose «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code main)
  refine ⟨ε,he,⟨κ,hκ,geom,marks,?_,?_⟩,?_⟩
  · intro strength hs'
    exact (InstalledRewrittenSites.physical_weights «D».name raw base ρ sf θ sw K O d ds η
      sites (C := strength) (zero_lt_one.trans_le hs')).2.1
  · intro a ha
    have field := (terminal ε et).2.1 a ha
    exact ⟨field,terminalFields_physicalPulseMeans «D» raw z seed m ρ sf θ d ds ε δ C code weight a field⟩
  · obtain ⟨E,ready⟩ := good ε es
    obtain ⟨V,B,opened,slab,smooth,norm,compare,spray,rotate⟩ :=
      ready radius₁ (fun _ => contMDiff_const) (fun _ _ => zero_lt_one)
    refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
    intro extra ae U hU hz
    obtain ⟨q,hq,hx,rotated⟩ := rotate extra ae U hU hz
    exact ⟨q,hq,hx,rotated,OriginalFourRotation.unit_pair_energy b «D» raw z m ρ sf θ d ds ε δ C code imm rotated⟩

def FourDirectionPulseFiber (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (weight : Fin 4 → M → ℝ) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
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
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lowerₚ upperₚ C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code ∧
          TerminalMixedWindow «D» raw z m ρ sf θ d ds b g lowerₚ upperₚ δ C code seed r ∧
          OriginalFourDirectionWindow b «D» raw z m ρ sf θ d ds δ C code seed orderₚ imm ∧
          (∀ upper : ℝ,0<upper → ∃ ε∈Ioo 0 upper,
            ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight r ∧
            PhysicalFourDirectionAt b «D» raw z m ρ sf θ d ds ε δ C code seed imm) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held


theorem four_direction_pulse_fiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (weight : Fin 4 → M → ℝ)
    (full : NativeFourDirectionFiber «D» seed r Nmin f₀ t b g old bank w region lowerₚ upperₚ C orderₚ imm) :
    FourDirectionPulseFiber «D» seed r Nmin f₀ t b g old bank w region C weight imm := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,det,select⟩ := full
  unfold FourDirectionPulseFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,det,?_⟩
  intro δ hδ J openJ mem
  obtain ⟨z,m,inJ,cand,main,mixed,rot,initial,prefixPass⟩ := select δ hδ J openJ mem
  exact ⟨z,m,inJ,cand,main,mixed,rot,elect_joint_pulse_rotations b «D» raw z m ρ sf θ d ds δ C code
    seed g imm weight r base sw K O η sites main mixed rot,initial,prefixPass⟩

/-- The pulse partition and both coefficient families occupy the same
reference normal bundle and use the same raw material parameters. -/
def FourDirectionPulseData (f : M → Amb) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (g : Reference.Draft.Metric n M) (U : M → Set M) (Nmin : Fin 2 → ℕ) : Prop :=
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f,
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb),ReferencePulseFields (f := f) weight weak ∧
    ∃ r : ℝ, 0<r ∧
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
          FourDirectionPulseFiber «D» seed r Nmin f₀ t b g old bank w region C weight imm

theorem FourDirectionData.with_pulse {f : M → Amb} {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
    {g : Reference.Draft.Metric n M} {U : M → Set M} {Nmin : Fin 2 → ℕ}
    (initialData : FourDirectionData f imm g U Nmin lowerₚ upperₚ orderₚ) :
    FourDirectionPulseData f imm g U Nmin := by
  delta FourDirectionPulseData
  intro hd
  obtain ⟨seed,r,hr,hpos,«D»,support,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,every⟩ :=
    initialData
  obtain ⟨weight,weak,fields⟩ := referencePulse_materials seed
  refine ⟨seed,weight,weak,fields,r,hr,hpos,«D»,support,C,minors,distance,old,ho,bank,hb,lib,w,t,initial,basic,?_⟩
  intro region hreg
  exact four_direction_pulse_fiber (b := _) («D» := «D») (C := C) (seed := seed) (g := g)
    imm r Nmin (fun _ _ => 0) t old bank w region weight (every region hreg)

theorem exists_four_direction_pulse_fiber (hn : originalFourThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric IM ∞ (CriticalEmbedding.E n) (TangentSpace IM : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    FourDirectionPulseData f hiF g U Nmin :=
  FourDirectionData.with_pulse (exists_native_four_directions hn f hf hiF g U hU Nmin
    lowerₚ upperₚ (materialPulseInterval 4).1 orderₚ)

open CriticalEmbedding.Reference Topology
local notation "Q" => ((n-2)*(n-1)/2)
local notation "Final" => CriticalEmbedding.E (criticalDim n)

-- Read the intrinsic distance with the same fiber norm as the height margins.
attribute [local instance 2000] _root_.CriticalEmbedding.Reference.h1RiemannianTangentNorm

/-- The short graph carries the chosen four-window incoming pulse and
one physical rotation at the critical target dimension. -/
theorem physical_pulse_on_critical_graph (hn : originalFourThreshold≤n)
    (g : Draft.Metric n M) (horizontal : Draft.horizontalStart n M)
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    let h₇ : 7≤n := (show 7≤6400*(2048+1) by decide).trans ((le_max_right _ _).trans hn)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ (u : M → Amb) (b₀ : M → CriticalEmbedding.E (2*n+1))
      (t δ cb db : ℝ) (reserve : Draft.Metric n M),0<t ∧ 0<δ ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (2*n+1)) ∞ b₀ ∧ IsEmbedding b₀ ∧
      let f := t • u
      let b := verticalHeightInclusion (Phase1Check.reference_inventory n h₇).2.2.1 ∘ b₀
      let F := criticalGraphCoordinates n h₇ ∘ referenceGraph f b δ
      let d := fun x y : M => (riemannianEDist IM x y).toReal
      ContMDiff IM 𝓘(ℝ,Amb) ∞ f ∧ ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x),
        (∀ x,criticalHorizontalRead h₇ (F x)=f x) ∧
        (∀ x,criticalHeightReadout n h₇ (F x)=δ • b x) ∧
        (∀ x v w,reserve.inner x v w=g.inner x v w-δ^2*inducedMetric (I := IM) b x v w) ∧
        (∀ x v,(1/2:ℝ)*g.inner x v v≤reserve.inner x v v) ∧
        ContMDiff IM 𝓘(ℝ,Final) ∞ F ∧ IsClosedEmbedding F ∧
        (∀ x,Injective (mfderiv IM 𝓘(ℝ,Final) F x)) ∧
        (∀ x v,(1/4:ℝ)*g.inner x v v≤g.inner x v v-inducedMetric (I := IM) F x v v) ∧
        Draft.heightMargins (criticalHeightReadout n h₇ ∘ F) d cb db ∧ Draft.heightMargins F d cb db ∧
        FourDirectionPulseData f inj g U Nmin := by
  intro h₇
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,hb,embed,hf,inj,readF,readH,
    metric,half,smooth,closed,dF,short,hm,hmF,coeff⟩ :=
    original_four_directions_on_critical_graph hn g horizontal U hU Nmin lowerₚ upperₚ
      (materialPulseInterval 4).1 orderₚ
  exact ⟨u,b₀,t,δ,cb,db,reserve,ht,hδ,hb,embed,hf,inj,readF,readH,metric,half,
    smooth,closed,dF,short,hm,hmF,FourDirectionData.with_pulse coeff⟩

#print axioms pulseEnergyAtImage
#print axioms jointPulseCoupling
#print axioms PhysicalFourDirectionAt
#print axioms FourDirectionPulseFiber
#print axioms four_direction_pulse_fiber
#print axioms FourDirectionPulseData
#print axioms FourDirectionData.with_pulse
#print axioms physical_pulse_on_critical_graph
#print axioms OriginalFourRotation.unit_pair_energy
#print axioms elect_joint_pulse_rotations
#print axioms exists_four_direction_pulse_fiber
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
