import CriticalEmbedding.Coefficients.NativePaidCubicMinors

/-! Material first values determine the full compression and the ordered
unsheared graph in the original signed chart. -/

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

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section Graph

variable {K H W : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [AddCommGroup W] [Module ℝ W]

/-- The first projection of an unsheared graph is the identity, so its
image determines the entire ordered graph map. -/
private theorem graph_slope_from_range (j : K×H ≃ₗ[ℝ] W) (u v : K →L[ℝ] H)
    (h : (j.toLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod u).toLinearMap).range =
      (j.toLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod v).toLinearMap).range) : u=v := by
  ext1 x
  have hx : j (x,u x)∈(j.toLinearMap.comp ((ContinuousLinearMap.id ℝ K).prod v).toLinearMap).range := by
    rw [←h]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hx
  have eq : (y,v y)=(x,u x) := j.injective hy
  have fst : y=x := congrArg Prod.fst eq
  subst y
  exact (congrArg Prod.snd eq).symm

end Graph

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

/-- On the actual held kernel, the zeroth material pair samples are
the entire residual operator. No normal frame appears in this equality. -/
theorem materialPairRead_compression_eq (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (v : UnitMark) (p q : Parameter)
    (same : ∀ i,materialPairRead z (f := f) width.le radius B v p i 0 =
      materialPairRead z (f := f) width.le radius B v q i 0) :
    MC radius B (materialRawDecode (n := n) p) (sprayMark width.le v) =
      MC radius B (materialRawDecode (n := n) q) (sprayMark width.le v) := by
  let x := v.1.1
  let k := sprayMark width.le v
  let A := materialMarkColumn (f := f) width.le radius B v
  let R := fun t => originalFourierResidual «D» raw z sf ds x (fun l => (A t l).toLinearMap) v.2
  have restrict (t : Parameter) :
      (R t).domRestrict (Hold k).ker=(MC radius B (materialRawDecode (n := n) t) k).toLinearMap := by
    simpa only [R,A,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using
      (electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray (materialRawDecode (n := n) t)
        (fun _ => k.2.2) x v.2)
  have eq : R p=R q := materialMarkColumn_residual_eq «D» raw z sf ds width.le radius B v p q same
  apply ContinuousLinearMap.ext
  intro w
  exact (DFunLike.congr_fun (restrict p) w).symm.trans
    ((DFunLike.congr_fun eq w.val).trans (DFunLike.congr_fun (restrict q) w))

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation:max "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj
local notation "Split" => supportedRankKernelCoordinates (P.compression P.center)
private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

theorem MaterialKernelPatch.fixed_value_compression (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (s : ChartSpace × Vel) (hs : s.1∈P.support) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (p q : Parameter) (same : ∀ i,materialPairRead z (f := f) ord radius B (μ s.1) p i 0 =
      materialPairRead z (f := f) ord radius B (μ s.1) q i 0) :
    C₀ p s hs imm=C₀ q s hs imm := by
  have eq := materialPairRead_compression_eq «D» raw z m ρ sf θ d ds ε δ C code width radius B spray (μ s.1) p q same
  unfold MaterialKernelPatch.cubicCompression MaterialKernelPatch.formCompression
  rw [eq]

/-- At a fixed material mark and arbitrary velocity coordinate the rank
graph and every one of its ordered basis columns are exactly preserved
on the physical first-value fiber. -/
theorem MaterialKernelPatch.fixed_value_graph (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (s : ChartSpace × Vel) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (p q : Parameter) (hp : (p,s.1)∈P.rawSource) (hq : (q,s.1)∈P.rawSource)
    (same : ∀ i,materialPairRead z (f := f) ord radius B (μ s.1) p i 0 =
      materialPairRead z (f := f) ord radius B (μ s.1) q i 0) :
    (P.rawRead (p,s.1)).1=(P.rawRead (q,s.1)).1 ∧
      P.registeredOrderedFrame b p s hp=P.registeredOrderedFrame b q s hq := by
  let hs := P.within_support (materialRawDecode (n := n) p,s.1) hp
  let j := (Split).toLinearEquiv.trans (P.formEquiv b s hs)
  have c := P.fixed_value_compression b width spray s hs imm p q same
  have im : (P.registeredOrderedFrame b p s hp).range=(P.registeredOrderedFrame b q s hq).range :=
    (P.registeredOrderedFrame_image b p s hp imm).2.trans
      ((congrArg LinearMap.ker c).trans (P.registeredOrderedFrame_image b q s hq imm).2.symm)
  have eq := graph_slope_from_range j (P.rawRead (p,s.1)).1 (P.rawRead (q,s.1)).1 im
  refine ⟨eq,?_⟩
  unfold MaterialKernelPatch.registeredOrderedFrame
  rw [eq]

end MaterialPatchProofs

#print axioms materialPairRead_compression_eq
#print axioms MaterialKernelPatch.fixed_value_compression
#print axioms MaterialKernelPatch.fixed_value_graph

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
