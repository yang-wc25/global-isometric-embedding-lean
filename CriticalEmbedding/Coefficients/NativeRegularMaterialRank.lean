import CriticalEmbedding.Coefficients.NativeRegularGroupGeometry
import CriticalEmbedding.Coefficients.NativeElectedFrameRank

/-! # Rank on the original material rotation

The graph dimension and surjectivity at a patch center determine the dimension
of the held kernel on its whole support. At the elected parameter the regular
fiber then supplies the surjective compression in the actual normal space.
Use the physical pulse equality to pass to the original packet rows in any
ordering and normal frame. None of these choices requires a stress metric.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01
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

open NativeStress.ElectedRows
open Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns

private theorem held_dimension_from_kernel_chart {n : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : X →L[ℝ] Y) (onto : Surjective T) (normal : finrank ℝ Y=n-1)
    (graph : finrank ℝ (T.ker →L[ℝ] T.kerᗮ)=n*(n-1)) (nz : n-1≠0) :
    finrank ℝ X=n+(n-1) := by
  have rank := T.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Surjective T.toLinearMap from onto),
    finrank_top,normal] at rank
  have split := T.ker.finrank_add_finrank_orthogonal
  have perp : finrank ℝ T.kerᗮ=n-1 := by omega
  let toCL : (T.ker →ₗ[ℝ] T.kerᗮ) ≃ₗ[ℝ] (T.ker →L[ℝ] T.kerᗮ) :=
    LinearMap.toContinuousLinearMap
  rw [←toCL.finrank_eq,Module.finrank_linearMap,perp] at graph
  have center : finrank ℝ T.ker=n := mul_right_cancel₀ nz graph
  omega

private theorem held_surjective_of_kernel_dimension {n h : ℕ} (pos : 0<n)
    (count : h+1=(n-1).choose 2) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (G : V →ₗ[ℝ] (Fin (h+1) → ℝ))
    (oldDim : finrank ℝ V=(n+1).choose 2) (ker : finrank ℝ G.ker=n+(n-1)) :
    Surjective G := by
  have total := stressHeldCount pos
  have row := G.finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  omega

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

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
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

variable {b «D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
variable {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}

include b in
/-- The original held map is onto throughout the support of this one patch.
Its dimensions are forced by the given graph at the center. -/
theorem MaterialKernelPatch.held_onto_from_dimensions
    (P : Patch ord radius B μ)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (u : ChartSpace) (hu : u∈P.support) : Surjective (Hold (sprayMark ord (μ u))) := by
  have normal : finrank ℝ (Nrm (μ P.center.2).1.1)=n-1 :=
    referenceHorizontalNormal_finrank (I:=IM) (n:=n) f (by simp [CriticalEmbedding.E]) _ (imm _)
  have nz : n-1≠0 := by
    have count := «D».heldCount
    intro bad
    rw [bad] at count
    simp at count
  have dom : finrank ℝ P.domain=n+(n-1) :=
    held_dimension_from_kernel_chart (n:=n) (P.compression P.center) P.center_onto normal P.dim nz
  let G := (Hold (sprayMark ord (μ u))).toLinearMap
  have ker : finrank ℝ G.ker=n+(n-1) :=
    (P.heldCoord u hu).symm.finrank_eq.trans dom
  have oldDim : finrank ℝ (Old (μ u).1.1)=(n+1).choose 2 :=
    (originalStressCoordinates (I:=IM) b (mem_extChartAt_source (I:=IM) (μ u).1.1)).finrank_eq.trans (by simp)
  exact held_surjective_of_kernel_dimension pos «D».heldCount G oldDim ker

variable {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)}

/-- Both maps are onto at the same mark of the elected rotation. Pull the
normal target through the regular fiber, then undo its form coordinates. -/
theorem OriginalRegularSignedGroupRotation.held_and_compression_onto
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code
      ord radius B imm q) (k : PaidMark n M lo hi) :
    Surjective (Hold k) ∧ Surjective (materialCompression «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) radius B (materialRawDecode (n:=n) q) k) := by
  obtain ⟨centers,U,μ,L,_,patch,_,represented,fibers⟩ := regular
  obtain ⟨i,v,_,l,hm,src⟩ := represented k
  let P := patch i l
  let s := (v,(P.rawRead (q,v)).2)
  let hs := P.within_support (materialRawDecode (n:=n) q,v) src
  obtain ⟨onto,_⟩ := fibers i l v src
  rw [←hm]
  refine ⟨P.held_onto_from_dimensions (b:=b) imm v hs,?_⟩
  intro y
  obtain ⟨Q,hQ⟩ := onto (P.normalCoord s imm y)
  refine ⟨P.heldCoord v hs ((P.formEquiv b s hs).symm Q),?_⟩
  exact (P.normalCoord s imm).injective hQ

variable (width : lo<hi)
variable (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) width.le radius B)
local notation "decoded" => materialRawDecode (n:=n) q
local notation "column" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  width.le radius B spray decoded

/-- Rank of the actual packet at every physical pulse, angle, ordering and
normal frame. The residual restricted to this held kernel is exactly the
compression for the same parameter, without a further election. -/
theorem OriginalRegularSignedGroupRotation.packet_rows_onto
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code
      width.le radius B imm q) (pulse : M → Icc lo hi) (x : M) (angle : Fin (n/20) → Real.Angle)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) :
    let mark : PaidMark n M lo hi := (x,angle,pulse x)
    let G := (Hold mark).toLinearMap
    let R := originalFourierResidual (I:=IM) «D» raw z sf ds x
      (fun i => (column (fun u => physicalPulseCoordinate width (pulse u)) i x).toLinearMap) angle
    Surjective (packetStratumRows labels frame G R) := by
  intro mark G R
  obtain ⟨held,compressed⟩ := regular.held_and_compression_onto mark
  have agree : R.domRestrict G.ker =
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
        radius B decoded mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code
      width radius B spray decoded pulse x angle
  refine packetStratumRows_onto labels frame G R held ?_
  rw [agree]
  exact compressed

#print axioms MaterialKernelPatch.held_onto_from_dimensions
#print axioms OriginalRegularSignedGroupRotation.held_and_compression_onto
#print axioms OriginalRegularSignedGroupRotation.packet_rows_onto

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
