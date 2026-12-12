import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns
import CriticalEmbedding.Coefficients.NativeRawSchurGroupContinuation
import CriticalEmbedding.Coefficients.NativeWeakGroupPersistence
import CriticalEmbedding.Coefficients.NativeCubicGroupPersistence

/-! The complete weak evaluations and masked cubic columns of a single
continued group family. The actual reading arrays determine the smaller
window, so membership persists along fixed zeroth-value fibers. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem open_spanning_families {J Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] :
    IsOpen {z : J → Y | Submodule.span ℝ (range z)=⊤} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨U,op,here,_,support⟩ := spanning_columns_neighborhood z (univ:Set (J → Y)) isOpen_univ
    (mem_univ _) id (fun j => (continuous_apply j).continuousOn) hz
  exact Filter.mem_of_superset (op.mem_nhds here) (fun _ hw => support _ hw)

/-- Keep both finite tests on one open region and expose its exact
membership criterion for transport along fixed-value fibers. -/
private theorem simultaneous_table_window {Z G I J V W : Type*}
    [TopologicalSpace Z] [Fintype I] [Fintype J] [Fintype G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (wk : Z → I → V) (col : Z → G → J → W) {U : Set Z} {center : Z}
    (op : IsOpen U) (point : center ∈ U) (sw : ContinuousOn wk U) (sc : ContinuousOn col U)
    (ind : LinearIndependent ℝ (wk center)) (full : ∀ j, Submodule.span ℝ (range (col center j)) = ⊤) :
    ∃ A : Set Z, IsOpen A ∧ center ∈ A ∧ A ⊆ U ∧
      ∀ w, w ∈ A ↔ w ∈ U ∧ LinearIndependent ℝ (wk w) ∧
        ∀ j, Submodule.span ℝ (range (col w j)) = ⊤ := by
  let independent := {v : I → V | LinearIndependent ℝ v}
  let spanning := {v : G → J → W | ∀ j, Submodule.span ℝ (range (v j)) = ⊤}
  have opened : IsOpen spanning := by
    have eq : spanning = ⋂ j, (fun v : G → J → W => v j) ⁻¹' {c | Submodule.span ℝ (range c) = ⊤} :=
      Set.ext fun _ => mem_iInter.symm
    rw [eq]
    exact isOpen_iInter_of_finite fun j => open_spanning_families.preimage (continuous_apply j)
  let A := U ∩ (fun w => (wk w,col w)) ⁻¹' (independent ×ˢ spanning)
  have openA : IsOpen A := (sw.prodMk sc).isOpen_inter_preimage op
    (isOpen_setOfPred_linearIndependent.prod opened)
  exact ⟨A,openA,⟨point,ind,full⟩,inter_subset_left,fun _ => Iff.rfl⟩

private theorem smooth_raw_group_tables {Z G J X : Type*} [Fintype G] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z}
    (mask : Z → J → ℝ) (β : Z → J → X) (right : G → Z → Fin 2 → X)
    (value : Z → G → X → X → Fin 96 → ℝ)
    (sm : ∀ h, ContDiffOn ℝ ∞ (fun w => mask w h) U)
    (s₁ : ∀ j h ν c, ContDiffOn ℝ ∞ (fun w => value w j (β w h) (right j w ν) c) U)
    (s₂ : ∀ j h k, ContDiffOn ℝ ∞ (fun w => value w j (β w h) (β w h) k) U) :
    ContDiffOn ℝ ∞ (fun w j h ν c k => mask w h *
      (value w j (β w h) (right j w ν) c * value w j (β w h) (β w h) k)) U :=
  contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun h => contDiffOn_pi.mpr fun ν =>
    contDiffOn_pi.mpr fun c => contDiffOn_pi.mpr fun k => (sm h).mul ((s₁ j h ν c).mul (s₂ j h k))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
end
attribute [local instance] oldNorm oldSpace oldFinite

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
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

local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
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
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)

private local instance tableGroupFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

/-- Each column pairs two independently continued left stresses with a
single true material label, in the original measured covectors. -/
def MaterialKernelPatch.rawSignedCubic (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (right : Fin 2 → Cov) (j : Label) : Table :=
  let s := MarkAt p x
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let Q := fun i => e (enc.symm (left i))
  let C' := AtCompression p x hx imm
  P.cubicMask s j • markedCubicColumn (fun i => kernelForm (Forms b P s) C' (Q i)) right (P.cubicBeta s j)

theorem MaterialKernelPatch.rawSignedCubic_entry (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (right : Fin 2 → Cov)
    (j : Label) (ν : Fin 2) (c h : Fin 96) :
    let s := MarkAt p x
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    let e := P.varyingStressEquiv b q a ha p x hx imm
    let Q := fun i => e ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (left i))
    let Y := fun i => P.heldTensor b s hs (Q i).val
    let cov := terminalCovector «D» raw z (μ x).1.1 (sprayLabel n j)
    P.rawSignedCubic b q a ha p x hx imm left right j ν c h=
      installedOptionalMask «D» sf ds (sprayLabel n j) (μ x).1.1 * originalSquare (I := IM) (μ x).1.1 cov (Y h) *
        cov (originalStressTangent (μ x).1.1 (Y c) (P.cotangentReindex s hs (right ν))) := by
  intro s hs e Q Y cov
  exact P.actual_cubic_column b hf p s hs imm Q right j ν c h

/-- View the full weak and cubic tables as functions on a single
open rotation, mark and stress neighborhood. All the values are
unchanged when only the remaining raw observations change. -/
theorem MaterialKernelPatch.raw_group_arrays
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    ∀ (U : Set (Zraw C₀)) (u : G → Zraw C₀ → Cov) (r : G → Zraw C₀ → Fin 2 → Cov)
      (l : G → Zraw C₀ → Fin 96 → CubicKernelCoordinates C₀.ker),
      (∀ w∈U,w.1∈P.rawSource) → P.fixedValueGroupData U u r l →
      (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) →
      ∃ (wk : Zraw C₀ → G×Fin 2 → Fin (finrank ℝ P.domain) → ℝ) (col : Zraw C₀ → G → Label → Table),
        ContDiffOn ℝ ∞ wk U ∧ ContDiffOn ℝ ∞ col U ∧
        (∀ w∈U,∀ i,wk w i=P.weakBasisValues b w.1.1 w.1.2 (u i.1 w) (r i.1 w i.2)) ∧
        (∀ w (hw : w∈U) (hx : w.1∈P.rawSource) j,col w j=P.rawSignedCubic b q a ha w.1.1 w.1.2 hx imm (l j w) (r j w)) ∧
        ∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
          (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0=materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
          ∀ v,wk ((p,x),v)=wk ((p',x),v) ∧ col ((p,x),v)=col ((p',x),v) := by
  intro C₀ U u r l adm fixed smooth
  obtain ⟨A,sA,_,read,keep⟩ := P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  let X := Zraw C₀
  let s (w : X) := MarkAt w.1.1 w.1.2
  have rs : ContDiffOn ℝ ∞ (fun w : X => P.rawRead w.1) U := P.raw_submersion.2.1.comp contDiffOn_fst adm
  have ss : ContDiffOn ℝ ∞ s U := contDiff_fst.snd.contDiffOn.prodMk rs.snd
  obtain ⟨_,cub,beta,mask,inChart⟩ := P.cubic_inputs b hf hflag hsite
  have mapU (w : X) (hw : w∈U) := inChart w.1 (adm w hw)
  let wk (w : X) (i : G×Fin 2) := P.weakBasisValues b w.1.1 w.1.2 (u i.1 w) (r i.1 w i.2)
  have sw : ContDiffOn ℝ ∞ wk U := contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun h =>
    (((cub.comp ss mapU).clm_apply (contDiffOn_const (c := finBasis ℝ P.domain h))).clm_apply
      (smooth i.1).1).clm_apply ((smooth i.1).2.1 i.2)
  let β (w : X) (j : Label) := P.cubicBeta (s w) j
  let value (w : X) (j : G) (b₁ b₂ : Cov) (i : Fin 96) :=
    coefficientPair C₀.ker (A w.1 b₁ b₂) (l j w i)
  let col (w : X) (j : G) (h : Label) : Table := fun ν c k =>
    P.cubicMask (s w) h * (value w j (β w h) (r j w ν) c * value w j (β w h) (β w h) k)
  have cb (h : Label) : ContDiffOn ℝ ∞ (fun w => β w h) U := (beta h).comp ss mapU
  have sv (j : G) (i : Fin 96) (y z' : X → Cov) (sy : ContDiffOn ℝ ∞ y U) (sz : ContDiffOn ℝ ∞ z' U) :
      ContDiffOn ℝ ∞ (fun w => value w j (y w) (z' w) i) U :=
    ((coefficientPair C₀.ker).contDiff.comp_contDiffOn (((sA.comp contDiffOn_fst adm).clm_apply sy).clm_apply sz)).clm_apply
      ((smooth j).2.2 i)
  have sc : ContDiffOn ℝ ∞ col U :=
    smooth_raw_group_tables (fun w => P.cubicMask (s w)) β r value
      (fun h => (mask h).comp ss mapU)
      (fun j h ν c => sv j c _ _ (cb h) ((smooth j).2.1 ν))
      (fun j h k => sv j k _ _ (cb h) (cb h))
  refine ⟨wk,col,sw,sc,fun _ _ _ => rfl,?_,?_⟩
  · intro w hw hx j
    let C' := AtCompression w.1.1 w.1.2 hx imm
    let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
    let Q := fun i => e ((cubicKernelCoordinatesEquiv C₀.ker).symm (l j w i))
    funext h ν c k
    have val (η : Cov) (i : Fin 96) : value w j (β w h) η i=kernelForm (Forms b P (s w)) C' (Q i) (β w h) η :=
      (read w.1.1 w.1.2 hx (β w h)).2 η ((cubicKernelCoordinatesEquiv C₀.ker).symm (l j w i))
    change P.cubicMask (s w) h * (value w j (β w h) (r j w ν) c * value w j (β w h) (β w h) k)=
      P.cubicMask (s w) h * (kernelForm (Forms b P (s w)) C' (Q c) (β w h) (r j w ν) *
        kernelForm (Forms b P (s w)) C' (Q k) (β w h) (β w h))
    rw [val,val]
  · intro p p' x hp hp' same v
    let w : X := ((p,x),v)
    let w' : X := ((p',x),v)
    have rows := (fixed p p' x hp hp' same v).2
    have opEq := keep p p' x hp hp' same
    constructor
    · funext i
      change P.weakBasisValues b p x (u i.1 w) (r i.1 w i.2)=P.weakBasisValues b p' x (u i.1 w') (r i.1 w' i.2)
      rw [(rows i.1).1,(rows i.1).2.1] <;> rfl
    · funext j h ν c k
      have cp (y₁ y₂ : Cov) (i : Fin 96) : value w j y₁ y₂ i=value w' j y₁ y₂ i :=
        congrArg₂ (fun (op : Cov →L[ℝ] Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C₀.ker)) v' =>
          coefficientPair C₀.ker (op y₁ y₂) v') opEq (congrFun (rows j).2.2 i)
      change P.cubicMask (s w) h*(value w j (β w h) (r j w ν) c*value w j (β w h) (β w h) k)=
        P.cubicMask (s w') h*(value w' j (β w' h) (r j w' ν) c*value w' j (β w' h) (β w' h) k)
      rw [(rows j).2.1,cp,cp]

/-- Recover physical independence of the right weak covectors from
their actual values on the full material held basis. -/
private theorem MaterialKernelPatch.rawWeak_from_values
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (onto : Surjective (AtCompression q a ha imm)) (u : G → Cov) (r : G → Fin 2 → Cov)
    (right : ∀ j i,r j i∈rightAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) (u j))
    (ind : LinearIndependent ℝ (fun i : G×Fin 2 => P.weakBasisValues b p x (u i.1) (r i.1 i.2))) :
    let s := MarkAt p x
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    ∃ onto' : Surjective (AtCompression p x hx imm),
      let weak := fun i : G×Fin 2 => P.physicalWeakReading b p s hs imm onto' (u i.1) ⟨_,right i.1 i.2⟩
      LinearIndependent ℝ weak ∧ ∀ i (t : (Hold (sprayMark ord (μ x))).ker),
        weak i (MC radius B (materialRawDecode (n := n) p) (sprayMark ord (μ x)) t)=
          packetPolarRow (n := n) (M := M) (μ x).1.1 (P.cotangentReindex s hs (u i.1)) (P.cotangentReindex s hs (r i.1 i.2)) t.val := by
  intro s hs
  let C' := AtCompression p x hx imm
  let W' := Forms b P s
  let ea := P.formEquiv b (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
  let ex := P.formEquiv b s hs
  have onto' := onto_of_same_kernel_dimension (AtCompression q a ha imm) C'
    (ea.symm.trans ex) (P.varyingStressEquiv b q a ha p x hx imm) onto
  let R := weakBasisRead (finBasis ℝ P.domain) (C'.comp ex.toLinearMap)
  let vec (i : G×Fin 2) : rightAt W' C' (u i.1) := ⟨_,right i.1 i.2⟩
  let λ' (i : G×Fin 2) := weakReading W' C' onto' (u i.1) (vec i)
  have factor (i : G×Fin 2) : R (λ' i)=P.weakBasisValues b p x (u i.1) (r i.1 i.2) :=
    P.weakBasisValues_read b p x hx imm onto' (u i.1) (vec i)
  have ind' : LinearIndependent ℝ (R ∘ λ') := by
    have eq : R ∘ λ' = (fun i : G×Fin 2 => P.weakBasisValues b p x (u i.1) (r i.1 i.2)) :=
      funext factor
    rw [eq]
    exact ind
  exact ⟨onto',P.physicalWeakReading_independent b p s hs imm onto' (fun i : G×Fin 2 => u i.1) vec
    (LinearIndependent.of_comp R ind'),fun i t => P.physicalWeakReading_apply b p s hs imm onto' (u i.1) (vec i) t⟩

/-- The successful family supplies one open parameter, material and stress
window for all rows. Both numerical arrays, all group frames, and the
window membership are invariant under changes of first readings with
all the zeroth readings fixed. -/
theorem MaterialKernelPatch.raw_signed_tables_window
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let enc := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      let center : Zraw C₀ := ((q,a),enc τ)
      ∃ (V : Set (Zraw C₀)) (u : G → Zraw C₀ → Cov) (r : G → Zraw C₀ → Fin 2 → Cov)
        (l : G → Zraw C₀ → Fin 96 → CubicKernelCoordinates C₀.ker)
        (wk : Zraw C₀ → G×Fin 2 → Fin (finrank ℝ P.domain) → ℝ) (col : Zraw C₀ → G → Label → Table),
        IsOpen V ∧ center∈V ∧ P.fixedValueGroupData V u r l ∧
        (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
          ∀ i,l j center i=enc ((F.mark j).leftVector i)) ∧
        (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
          ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧ ContDiffOn ℝ ∞ wk V ∧ ContDiffOn ℝ ∞ col V ∧
        (∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
          (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0=materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
          ∀ v,wk ((p,x),v)=wk ((p',x),v) ∧ col ((p,x),v)=col ((p',x),v)) ∧
        ∀ w∈V,∃ hx : w.1∈P.rawSource,
          let p := w.1.1
          let x := w.1.2
          let s := MarkAt p x
          let W' := Forms b P s
          let C' := AtCompression p x hx imm
          let hs := P.within_support (materialRawDecode (n := n) p,x) hx
          P.rawSchurGroupAt b q a ha p x hx imm w.2 sign plane pivot (fun j => u j w) (fun j => r j w) (fun j => l j w) ∧
          LinearIndependent ℝ (wk w) ∧
          (∀ i,wk w i=P.weakBasisValues b p x (u i.1 w) (r i.1 w i.2)) ∧
          (∀ j,Submodule.span ℝ (range (col w j))=⊤ ∧ col w j=P.rawSignedCubic b q a ha p x hx imm (l j w) (r j w)) ∧
          ∃ (onto' : Surjective C') (right : ∀ j i,r j w i∈rightAt W' C' (u j w)),
            let weak := fun i : G×Fin 2 => P.physicalWeakReading b p s hs imm onto' (u i.1 w) ⟨_,right i.1 i.2⟩
            LinearIndependent ℝ weak ∧ ∀ i (t : (Hold (sprayMark ord (μ x))).ker),
              weak i (MC radius B (materialRawDecode (n := n) p) (sprayMark ord (μ x)) t)=
                packetPolarRow (n := n) (M := M) (μ x).1.1 (P.cotangentReindex s hs (u i.1 w)) (P.cotangentReindex s hs (r i.1 w i.2)) t.val := by
  intro C₀ enc W₀ onto τ sign plane pivot F center
  obtain ⟨U,u,r,l,op,point,fixed,init,smooth,rows⟩ := P.raw_signed_group_window b width spray room q a ha imm
    hf hflag hsite onto τ sign plane pivot F
  have admitted (w : Zraw C₀) (hw : w∈U) : w.1∈P.rawSource := (rows w hw).choose
  obtain ⟨wk,col,sw,sc,weakValues,equalCol,keep⟩ := P.raw_group_arrays b width spray q a ha imm hf hflag hsite
    U u r l admitted fixed smooth
  have right (w : Zraw C₀) (hw : w∈U) (j : G) (i : Fin 2) :
      r j w i∈rightAt (Forms b P (MarkAt w.1.1 w.1.2)) (AtCompression w.1.1 w.1.2 (admitted w hw) imm) (u j w) :=
    ((rows w hw).choose_spec.2.2 j).2.2.2.2.1 i
  let ex := P.formEquiv b (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
  let R := weakBasisRead (finBasis ℝ P.domain) (C₀.comp ex.toLinearMap)
  have weakCenter (i : G×Fin 2) : R ((F.mark i.1).reading onto i.2)=wk center i := by
    rw [weakValues center point i,(init i.1).1,(init i.1).2.1 i.2]
    exact P.weakBasisValues_read b q a ha imm onto (F.mark i.1).u ((F.mark i.1).rightPair i.2)
  have atWeak : LinearIndependent ℝ (wk center) := by
    rw [← funext weakCenter]
    exact F.weak_independent.map' R (LinearMap.ker_eq_bot.mpr
      (weakBasisRead_injective (finBasis ℝ P.domain) (C₀.comp ex.toLinearMap) (onto.comp ex.surjective)))
  have atSpan (j : G) : Submodule.span ℝ (range (col center j))=⊤ := by
    rw [equalCol center point ha j]
    let s := MarkAt q a
    let e := P.varyingStressEquiv b q a ha q a ha imm
    have left (i : Fin 96) : e (enc.symm (l j center i)) = (F.mark j).leftVector i := by
      rw [(init j).2.2 i,enc.symm_apply_apply]
      exact P.varyingStressEquiv_self b q a ha imm _
    let table (v : Fin 96 → C₀.ker) (d : Fin 2 → Cov) (h : Label) : Table :=
      P.cubicMask s h • markedCubicColumn (fun i => kernelForm W₀ C₀ (v i)) d (P.cubicBeta s h)
    have eq := congrArg₂ table (funext left) (funext (init j).2.1)
    change Submodule.span ℝ (range (table (fun i => e (enc.symm (l j center i))) (r j center)))=⊤
    rw [eq]
    exact (F.mark j).cubic
  obtain ⟨V,vo,centerV,sub,test⟩ := simultaneous_table_window wk col op point
    sw.continuousOn sc.continuousOn atWeak atSpan
  refine ⟨V,u,r,l,wk,col,vo,centerV,?_,init,fun j => ⟨((smooth j).1).mono sub,
    fun i => ((smooth j).2.1 i).mono sub,fun i => ((smooth j).2.2 i).mono sub⟩,sw.mono sub,sc.mono sub,keep,?_⟩
  · intro p p' x hp hp' same v c c'
    obtain ⟨ad,eq⟩ := fixed p p' x hp hp' same v
    obtain ⟨we,ce⟩ := keep p p' x hp hp' same v
    exact ⟨by rw [test c,test c',ad,we,ce],eq⟩
  · intro w hw
    have hwU := sub hw
    let hx := admitted w hwU
    refine ⟨hx,?_⟩
    intro p x s W' C' hs
    have source := (rows w hwU).choose_spec
    have facts := (test w).mp hw
    have ih : LinearIndependent ℝ (wk w) := facts.2.1
    have toWeak : wk w=(fun i : G×Fin 2 => P.weakBasisValues b p x (u i.1 w) (r i.1 w i.2)) :=
      funext (weakValues w hwU)
    obtain ⟨onto',proof⟩ := P.rawWeak_from_values b q a ha p x hx imm onto (fun j => u j w) (fun j => r j w)
      (right w hwU) (toWeak ▸ ih)
    exact ⟨source,ih,weakValues w hwU,fun j => ⟨facts.2.2 j,equalCol w hwU hx j⟩,onto',right w hwU,proof⟩

end MaterialPatchProofs

#print axioms MaterialKernelPatch.rawSignedCubic
#print axioms MaterialKernelPatch.rawSignedCubic_entry
#print axioms MaterialKernelPatch.raw_group_arrays
#print axioms MaterialKernelPatch.raw_signed_tables_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
