import CriticalEmbedding.Coefficients.NativeGaussianMarkedScalars

/-! The original joint paid and normal read in fixed ambient coordinates throughout a marked chart. -/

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

local notation "Paid" => Fin («D».beforePulse+1) → ℝ
local notation "Obs" => (Paid × Amb)
local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm

/-- The target retains the original ambient acceleration vector rather
than making a choice of normal frame in each material fiber. -/
def MaterialKernelPatch.gaussianJointPacket (p : Parameter×ChartSpace) : Primitives →L[ℝ] Obs :=
  if hx : p.2∈P.support then
    let v := μ p.2
    let e := (originalStressCoordinates b (P.material_source p.2 hx)).symm.toContinuousLinearEquiv
    let col := materialMarkColumn (f := f) ord radius B v p.1
    let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2
    ((Hold (sprayMark ord v)).prod ((Nrm v.1.1).subtypeL.comp R.toContinuousLinearMap)).comp e.toContinuousLinearMap
  else 0

theorem MaterialKernelPatch.gaussianJointPacket_formula
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (p : Parameter×ChartSpace) (hp : p.2∈P.support) (Q : Primitives) :
    P.gaussianJointPacket b p Q=
      (fun i => P.gaussianHeldRow b p.2 Q i,∑ j : Label,
        (P.mask p.2 j * materialPencilRead b Q (P.beta p.2 j) (P.beta p.2 j)) •
          P.gaussianReadInAmbient p j 0) := by
  let v := μ p.2
  let T := (originalStressCoordinates b (P.material_source p.2 hp)).symm Q
  let col := materialMarkColumn (f := f) ord radius B v p.1
  unfold MaterialKernelPatch.gaussianJointPacket
  rw [dif_pos hp]
  refine Prod.ext (funext fun i => (P.gaussianHeldRow_spec b hf hsol p.2 hp Q i).symm) ?_
  change (Nrm v.1.1).subtypeL (originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2 T)=_
  rw [originalFourierResidual_apply,map_sum,←(ℓ).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  have sq : originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 (ℓ j)) T=
      materialPencilRead b Q (P.beta p.2 j) (P.beta p.2 j) := by
    rw [P.gaussianPrimitivePolar,materialCovectorInChart_pullback «D» raw z P.anchor v.1.1 (P.material_source p.2 hp) hf,
      originalPolarRow_diagonal]
  have read : terminalFourierVector z (fun l => (col l).toLinearMap) v.2 (ℓ j)=
      materialPairRead z (f := f) ord radius B v p.1 j 0 := by
    simp only [col,terminalFourierVector,materialMarkColumn,materialPairRead,sprayTwoReads,Equiv.symm_apply_apply]
    rfl
  rw [map_smul,sq,read]
  rfl

theorem MaterialKernelPatch.gaussianJointPacket_smooth
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) :
    ContDiffOn ℝ ∞ (P.gaussianJointPacket b) P.rawSource := by
  obtain ⟨_,beta,mask⟩ := P.measured_rows_smooth b hf hflag hsite
  have within : MapsTo (Prod.snd : Parameter×ChartSpace → ChartSpace) P.rawSource P.support :=
    fun p hp => P.within_support (materialRawDecode p.1,p.2) hp
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply smoothAt_of_basis_evaluation
  intro Q
  let paid (t : Parameter×ChartSpace) (i) := P.gaussianHeldRow b t.2 Q i
  let weak (t : Parameter×ChartSpace) := ∑ j : Label,
    (P.mask t.2 j * materialPencilRead b Q (P.beta t.2 j) (P.beta t.2 j)) • P.gaussianReadInAmbient t j 0
  have left : ContDiffOn ℝ ∞ paid P.rawSource := contDiffOn_pi.mpr fun i =>
    (P.gaussianHeldRow_smooth b hf hinner hsol Q i).comp contDiffOn_snd within
  have right : ContDiffOn ℝ ∞ weak P.rawSource := by
    apply ContDiffOn.sum
    intro j _
    have hβ := (beta j).comp contDiffOn_snd within
    exact (((mask j).comp contDiffOn_snd within).mul ((contDiffOn_const.clm_apply hβ).clm_apply hβ)).smul
      (P.gaussianReadInAmbient_smooth spray j 0)
  apply ((left.prodMk right).contDiffAt (P.raw_submersion.1.mem_nhds hp)).congr_of_eventuallyEq
  filter_upwards [P.raw_submersion.1.mem_nhds hp] with t ht
  exact P.gaussianJointPacket_formula b hf hsol t (within ht) Q

/-- Every pair of a paid value and a physical normal vector has a preimage
under this very full packet. -/
theorem MaterialKernelPatch.gaussianJointPacket_image
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    (val : Paid×Amb) :
    val∈(P.gaussianJointPacket b p).range ↔ val.2∈Nrm (μ p.2).1.1 := by
  let v := μ p.2
  let x := v.1.1
  let k := sprayMark ord v
  let N := Nrm x
  let G := Hold k
  let s := MarkAt p.1 p.2
  let hs := P.within_support (materialRawDecode p.1,p.2) hp
  let co := originalStressCoordinates b (P.material_source p.2 hs)
  let col := materialMarkColumn (f := f) ord radius B v p.1
  let R := originalFourierResidual «D» raw z sf ds x (fun i => (col i).toLinearMap) v.2
  have restrict : R.domRestrict G.ker=(materialCompression «D» raw z m ρ sf θ d ds ε δ C code
      (f := f) radius B (materialRawDecode p.1) k).toLinearMap := by
    simpa only [R,col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using
      electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray (materialRawDecode p.1)
        (fun _ => k.2.2) k.1 v.2
  have hit : Surjective (R.domRestrict G.ker) := by
    intro y
    obtain ⟨Q,hQ⟩ := onto (P.normalCoord s imm y)
    exact ⟨P.heldCoord p.2 hs ((P.formEquiv b s hs).symm Q),by
      rw [restrict]
      exact (P.normalCoord s imm).injective hQ⟩
  have atQ (Q : Old x) : P.gaussianJointPacket b p (co Q)=(G Q,(R Q).val) := by
    unfold MaterialKernelPatch.gaussianJointPacket
    rw [dif_pos hs]
    change (G (co.symm (co Q)),(R (co.symm (co Q))).val)=_
    rw [co.symm_apply_apply]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨Q,rfl⟩ := co.surjective u
    rw [atQ]
    exact (R Q).property
  · intro mem
    obtain ⟨Q,hQ⟩ := gonto val.1
    obtain ⟨w,hw⟩ := hit (⟨val.2,mem⟩-R Q)
    change R w.val=⟨val.2,mem⟩-R Q at hw
    refine ⟨co (Q+w.val),?_⟩
    rw [atQ]
    apply Prod.ext
    · change G (Q+w.val)=val.1
      rw [map_add,show G w.val=0 from w.property,add_zero,hQ]
    · change (R (Q+w.val)).val=val.2
      have eq : R (Q+w.val)=⟨val.2,mem⟩ := by rw [map_add,hw]; abel
      exact congrArg Subtype.val eq

/-- Finrank is the same on any election neighborhood on which the true
normal dimension and the two original surjectivity conditions hold. -/
theorem MaterialKernelPatch.gaussianJointPacket_rank
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2)))) :
    finrank ℝ (P.gaussianJointPacket b p).range = «D».beforePulse+1 + finrank ℝ (Nrm (μ p.2).1.1) := by
  let N := Nrm (μ p.2).1.1
  let inclusion : Paid×N →ₗ[ℝ] Obs :=
    (LinearMap.fst ℝ Paid N).prod (N.subtype.comp (LinearMap.snd ℝ Paid N))
  have inj : Injective inclusion := by
    intro u v e
    exact Prod.ext (congrArg Prod.fst e) (Subtype.ext (congrArg Prod.snd e))
  have eq : (P.gaussianJointPacket b p).range=inclusion.range := by
    ext y
    rw [P.gaussianJointPacket_image b width spray p hp imm onto gonto]
    constructor
    · intro hy
      exact ⟨(y.1,⟨y.2,hy⟩),rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.2.property
  rw [eq,←(LinearEquiv.ofInjective inclusion inj).finrank_eq,Module.finrank_prod,Module.finrank_fin_fun]

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
