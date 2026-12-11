import CriticalEmbedding.Coefficients.NativeGaussianRawReadings

/-! The original scalar, harmonic, and stress coordinates throughout a marked parameter chart. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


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
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)


section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

def MaterialKernelPatch.gaussianScalarFirst (φ : M → ℝ) (x : ChartSpace) : Cov :=
  fderiv ℝ (φ ∘ (extChartAt IM P.anchor).symm) (extChartAt IM P.anchor (μ x).1.1)

theorem MaterialKernelPatch.gaussianScalarFirst_smooth (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) :
    ContDiffOn ℝ ∞ (P.gaussianScalarFirst φ) P.support := by
  let e := extChartAt IM P.anchor
  have base : ContMDiffOn 𝓘(ℝ,ChartSpace) IM ∞ (fun x => (μ x).1.1) P.support :=
    contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn P.mark_smooth)
  have first : ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target :=
    (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm P.anchor)).contDiffOn
  have coords : ContDiffOn ℝ ∞ (fun x => e (μ x).1.1) P.support :=
    (contMDiffOn_extChartAt.comp base P.material_source).contDiffOn
  exact (first.fderiv_of_isOpen (isOpen_extChartAt_target (I := IM) P.anchor) (by simp)).comp coords
    (fun x hx => e.map_source (P.material_source x hx))

theorem MaterialKernelPatch.gaussianScalarFirst_pull (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (x : ChartSpace) (hx : x∈P.support) :
    (P.gaussianScalarFirst φ x).comp (chart_tangent_equiv (P.material_source x hx)).choose.toContinuousLinearMap =
      mvfderiv IM φ (μ x).1.1 := by
  rw [mvfderiv_eq_chart_first (P.material_source x hx) (hφ.mdifferentiableAt (by simp)),
    ←(chart_tangent_equiv (P.material_source x hx)).choose_spec]
  rfl

/-- Applies also to stresses outside the held kernel, as needed by the full transpose equation. -/
theorem MaterialKernelPatch.gaussianPrimitivePolar (x : ChartSpace) (hx : x∈P.support)
    (Q : Primitives) (u v : Cov) :
    let y := (μ x).1.1
    let e := (chart_tangent_equiv (P.material_source x hx)).choose
    materialPencilRead b Q u v = originalPolarRow y (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap)
      ((originalStressCoordinates b (P.material_source x hx)).symm Q) := by
  intro y e
  have cov (t : Cov) : (materialCoframe b (P.material_source x hx)).equivFun (t.comp e.toContinuousLinearMap)=
        (modelCotangentBasis b).equivFun t := by
    funext i
    rw [modelCotangentBasis_apply]
    change (materialCoframe b (P.material_source x hx)).repr _ i=_
    rw [materialCoframe_repr]
    change t (e (e.symm (b i)))=_
    rw [e.apply_symm_apply]
  have h := originalStressCoordinates_mixed b (P.material_source x hx)
    (u.comp e.toContinuousLinearMap) (v.comp e.toContinuousLinearMap) Q
  change HeldPencil.bilinear _ _ _ _ = materialStress n Q _ _ at h
  simpa only [materialPencilRead_eval,cov] using h.symm

theorem MaterialKernelPatch.gaussianScalarSquare (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ)
    (x : ChartSpace) (hx : x∈P.support) (Q : Primitives) :
    materialPencilRead b Q (P.gaussianScalarFirst φ x) (P.gaussianScalarFirst φ x) =
      sourceSquare (μ x).1.1 φ ((originalStressCoordinates b (P.material_source x hx)).symm Q) := by
  rw [P.gaussianPrimitivePolar,P.gaussianScalarFirst_pull φ hφ x hx,originalPolarRow_diagonal]
  let y := (μ x).1.1
  let T := (originalStressCoordinates b (P.material_source x hx)).symm Q
  change originalSquare (I := IM) y (mvfderiv IM φ y) T=_
  rw [originalSquare_apply]
  exact ((Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) y).2 T _).symm

def MaterialKernelPatch.gaussianReadInAmbient (_P : Patch ord radius B μ) (p : Parameter×ChartSpace) (j : Label) (l : Fin 2) : Amb :=
  (materialPairRead z (f := f) ord radius B (μ p.2) p.1 j l).val

/-- Both position and velocity use the true normal vector in the fixed physical ambient space. -/
theorem MaterialKernelPatch.gaussianReadInAmbient_smooth
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (i : Label) (j : Fin 2) : ContDiffOn ℝ ∞ (fun p => P.gaussianReadInAmbient p i j) P.rawSource := by
  obtain ⟨normal,smooth,_⟩ := spray
  let R (i : Label) (y : UnitSlow) := radius (ℓ i) (y.1,(sprayPulse lo hi ord y.2).val)
  let C₀ (i : Label) (y : UnitSlow) := energyColumnOperator (B (y.1,(sprayPulse lo hi ord y.2).val) (ℓ i))
  let Ω := referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M) R (fun _ _ => (1:ℝ)) C₀
  have mark : ContMDiffOn 𝓘(ℝ,Parameter×ChartSpace) MarkModel ∞ (fun p => μ p.2) P.rawSource :=
    P.mark_smooth.comp contMDiff_snd.contMDiffOn (fun p hp => P.within_support (materialRawDecode p.1,p.2) hp)
  have pars : ContMDiffOn 𝓘(ℝ,Parameter×ChartSpace) (𝓘(ℝ,Raw).prod UnitModel) ∞
      (fun p => (materialRawDecode p.1,(μ p.2).1)) P.rawSource :=
    ((materialRawDecode (n := n)).contDiff.contMDiff.comp_contMDiffOn contMDiff_fst.contMDiffOn).prodMk
      (contMDiff_fst.comp_contMDiffOn mark)
  have family : ContDiffOn ℝ ∞ (fun (p : Parameter×ChartSpace) => Ω (materialRawDecode p.1) (μ p.2).1) P.rawSource :=
    (smooth.comp_contMDiffOn pars).contDiffOn
  have coord := (sprayTwoReads_smooth z i j).comp_contMDiffOn mark
  have h := ((contDiff_apply ℝ _ i).comp_contDiffOn family).clm_apply coord.contDiffOn
  apply h.congr
  intro p hp
  let N := Nrm (μ p.2).1.1
  let w := Ω (materialRawDecode p.1) (μ p.2).1 i (sprayTwoReads z (μ p.2) i j)
  let c : N := ⟨w,normal _ _ _ _⟩
  exact congrArg Subtype.val (N.orthogonalProjectionOnto_mem_subspace_eq_self c)

local notation:max "Slow" r:arg => (fun x => dotProduct (fun j => ((r j : ℤ) : ℝ)) (masterSlowMap axis raw x))
local notation "Master" => sprayMasterRow z
local notation "Target" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))

def MaterialKernelPatch.gaussianHeldRow (x : ChartSpace) (Q : Primitives) (i : Fin («D».beforePulse+1)) : ℝ :=
  let form := materialPencilRead b Q
  let sq (φ : M → ℝ) := form (P.gaussianScalarFirst φ x) (P.gaussianScalarFirst φ x)
  let mode (r : Fin (n/20) → ℤ) := (integerRowCharacter r (μ x).2).cos * sq (Slow r)
  let row := fun l t => Master (recv i) l t
  pulseDiagonal (Fin.last «D».beforePulse) (sprayPulse lo hi ord (μ x).1.2).val i * sq (fun y => Sol y i) -
    δ*siteAmplitude Target d i (μ x).1.1 * ∑ l,C.mulVec (Detector i) l *
      (mode (row l 0)+mode (row l 1)+mode (row l 0+row l 1))

theorem MaterialKernelPatch.gaussianHeldRow_spec
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (x : ChartSpace) (hx : x∈P.support) (Q : Primitives) (i : Fin («D».beforePulse+1)) :
    P.gaussianHeldRow b x Q i=Hold (sprayMark ord (μ x)) ((originalStressCoordinates b (P.material_source x hx)).symm Q) i := by
  let sq (r : Fin (n/20) → ℤ) := (materialCharacterFunctional r).contDiff.contMDiff.comp (masterSlowMap_smooth axis raw hf)
  have sφ (r : Fin (n/20) → ℤ) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Slow r) := by
    simpa only [materialCharacterFunctional_apply] using sq r
  have h := sprayHeld_natural «D» raw z m ρ θ d ds ε δ C code ord (μ x)
    ((originalStressCoordinates b (P.material_source x hx)).symm Q) ((sprayHeldIndex «D»).symm i)
  change Hold _ _ ((sprayHeldIndex «D») ((sprayHeldIndex «D»).symm i))=_ at h
  simp only [Equiv.apply_symm_apply] at h
  unfold MaterialKernelPatch.gaussianHeldRow
  simpa only [sprayMode,P.gaussianScalarSquare b _ ((contMDiff_pi_module_iff.mp hsol) i),
    P.gaussianScalarSquare b _ (sφ _)] using h.symm

theorem MaterialKernelPatch.gaussianHeldRow_smooth
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (Q : Primitives) (i : Fin («D».beforePulse+1)) :
    ContDiffOn ℝ ∞ (fun x => P.gaussianHeldRow b x Q i) P.support := by
  have sq (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) :
      ContDiffOn ℝ ∞ (fun x => materialPencilRead b Q (P.gaussianScalarFirst φ x) (P.gaussianScalarFirst φ x)) P.support :=
    (contDiffOn_const.clm_apply (P.gaussianScalarFirst_smooth φ hφ)).clm_apply (P.gaussianScalarFirst_smooth φ hφ)
  have mode (r : Fin (n/20) → ℤ) : ContDiffOn ℝ ∞ (fun x => (integerRowCharacter r (μ x).2).cos *
      materialPencilRead b Q (P.gaussianScalarFirst (Slow r) x) (P.gaussianScalarFirst (Slow r) x)) P.support := by
    have chr := ((NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial (Fin (n/20)) ∞).1 r).2.1
    have sc := (materialCharacterFunctional r).contDiff.contMDiff.comp (masterSlowMap_smooth axis raw hf)
    exact ((chr.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn P.mark_smooth)).contDiffOn).mul
      (sq _ (by simpa only [materialCharacterFunctional_apply] using sc))
  have diag : ContDiffOn ℝ ∞ (fun x => pulseDiagonal (Fin.last «D».beforePulse) (sprayPulse lo hi ord (μ x).1.2).val i) P.support := by
    by_cases eq : i=Fin.last «D».beforePulse
    · simp only [pulseDiagonal,if_pos eq]
      exact (((spraySlow_smooth (M := M) ord).snd.comp contMDiff_fst).comp_contMDiffOn P.mark_smooth).contDiffOn
    · simp only [pulseDiagonal,if_neg eq]
      exact contDiffOn_const
  have amp := (siteAmplitude_contMDiff Target d hinner i).comp_contMDiffOn
    (contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn P.mark_smooth))
  exact (diag.mul (sq _ ((contMDiff_pi_module_iff.mp hsol) i))).sub
    ((contDiffOn_const.mul amp.contDiffOn).mul (ContDiffOn.sum fun l _ =>
      contDiffOn_const.mul (((mode _).add (mode _)).add (mode _))))

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
