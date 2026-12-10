import CriticalEmbedding.Coefficients.GoodDiskExtensions
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Convert the actual disk fillings into endpoint-fixed homotopies of
paths. The two named paths are placed on two sides of one triangle;
the third side is constant at their common endpoint. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.ColorCarrier
open Set Function
open scoped Classical Topology BigOperators

private abbrev Face (k : ℕ) := face (Finset.univ : Finset (Fin k))
private abbrev Edge (k : ℕ) := boundary (Finset.univ : Finset (Fin k))

private def fullWeights {k : ℕ} (v : Fin k → unitInterval) (total : ∑ j,(v j).val=1) : Face k :=
  ⟨⟨v,total⟩,fun i hi => (hi (Finset.mem_univ i)).elim⟩

private def edgeCoord {k : ℕ} (z : Edge k) (j : Fin k) : unitInterval := z.val.val.val j

private theorem edgeCoord_cont {k : ℕ} (j : Fin k) : Continuous (fun z : Edge k => edgeCoord z j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))

private def zeroSide {k : ℕ} (j : Fin k) : Set (Edge k) := {z | edgeCoord z j=0}

private theorem zeroSide_closed {k : ℕ} (j : Fin k) : IsClosed (zeroSide j) :=
  isClosed_eq (edgeCoord_cont j) continuous_const

private theorem zeroSide_cover {k : ℕ} (z : Edge k) : ∃ j : Fin k,z∈zeroSide j := by
  obtain ⟨j,_,h⟩ := z.property
  exact ⟨j,Subtype.ext h⟩

private def segmentWeights (t : unitInterval) : Face 2 :=
  fullWeights ![revI t,t] (by simp [Fin.sum_univ_two,revI])

private theorem segmentWeights_cont : Continuous segmentWeights := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  fin_cases j
  · exact revI_cont
  · exact continuous_id

private theorem segment_fill {X : Type*} [TopologicalSpace X] (fill : FillsFaces (Fin 2) X) (x y : X) :
    Joined x y := by
  let value : Fin 2 → X := ![y,x]
  have equal (z : Edge 2) (i j : Fin 2) (hi : z∈zeroSide i) (hj : z∈zeroSide j) : value i=value j := by
    have total := z.val.val.property
    change ∑ i,(edgeCoord z i).val=1 at total
    rw [Fin.sum_univ_two] at total
    change edgeCoord z i=0 at hi
    change edgeCoord z j=0 at hj
    fin_cases i <;> fin_cases j <;> first | rfl | simp [hi,hj] at total
  obtain ⟨g,atG⟩ := paste_closed (fun i : Fin 2 => zeroSide i) zeroSide_closed zeroSide_cover
    (fun i => ContinuousMap.const _ (value i)) equal
  obtain ⟨F,onBoundary⟩ := fill Finset.univ g
  let p := F.comp (⟨segmentWeights,segmentWeights_cont⟩ : C(unitInterval,Face 2))
  have endpt (t : unitInterval) (j : Fin 2) (hj : weight (segmentWeights t).val j=0) : p t=value j := by
    let z : Edge 2 := ⟨segmentWeights t,j,Finset.mem_univ _,hj⟩
    exact (onBoundary z).trans (atG z j (Subtype.ext hj))
  exact ⟨⟨p,endpt 0 1 rfl,endpt 1 0 (by simp [weight,segmentWeights,fullWeights,revI])⟩⟩

private def triangleWeights (q : unitInterval×unitInterval) : Face 3 :=
  fullWeights ![revI q.2,q.2*revI q.1,q.2*q.1] (by
    rw [Fin.sum_univ_succ,Fin.sum_univ_two]
    change 1-(q.2:ℝ)+((q.2:ℝ)*(1-(q.1:ℝ))+(q.2:ℝ)*(q.1:ℝ))=1
    ring)

private theorem triangleWeights_cont : Continuous triangleWeights := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact revI_cont.comp continuous_snd
  · exact continuous_snd.mul (revI_cont.comp continuous_fst)
  · exact continuous_snd.mul continuous_fst

private theorem triangle_homotopy {X : Type*} [TopologicalSpace X] (fill : FillsFaces (Fin 3) X)
    {x y : X} (p q : Path x y) : Path.Homotopic p q := by
  let value : Fin 3 → C(Edge 3,X) := ![ContinuousMap.const _ y,
    q.toContinuousMap.comp ⟨fun z => edgeCoord z 2,edgeCoord_cont 2⟩,
    p.toContinuousMap.comp ⟨fun z => edgeCoord z 1,edgeCoord_cont 1⟩]
  have total (z : Edge 3) : (edgeCoord z 0:ℝ)+(edgeCoord z 1:ℝ)+(edgeCoord z 2:ℝ)=1 := by
    have h := z.val.val.property
    change ∑ i,(edgeCoord z i).val=1 at h
    rw [Fin.sum_univ_succ,Fin.sum_univ_two] at h
    simpa only [add_assoc] using h
  have pair (z : Edge 3) : ∀ i j : Fin 3,z∈zeroSide i → z∈zeroSide j → value i z=value j z := by
    have top₂ (h₀ : edgeCoord z 0=0) (h₁ : edgeCoord z 1=0) : edgeCoord z 2=1 := by
      apply Subtype.ext
      have h := total z
      rw [h₀,h₁] at h
      change (0:ℝ)+0+(edgeCoord z 2:ℝ)=1 at h
      simpa using h
    have top₁ (h₀ : edgeCoord z 0=0) (h₂ : edgeCoord z 2=0) : edgeCoord z 1=1 := by
      apply Subtype.ext
      have h := total z
      rw [h₀,h₂] at h
      change (0:ℝ)+(edgeCoord z 1:ℝ)+0=1 at h
      simpa using h
    intro i j hi hj
    change edgeCoord z i=0 at hi
    change edgeCoord z j=0 at hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((congrArg q (top₂ hi hj)).trans q.target).symm
    · exact ((congrArg p (top₁ hi hj)).trans p.target).symm
    · exact (congrArg q (top₂ hj hi)).trans q.target
    · rfl
    · exact ((congrArg q hj).trans q.source).trans ((congrArg p hi).trans p.source).symm
    · exact (congrArg p (top₁ hj hi)).trans p.target
    · exact ((congrArg p hj).trans p.source).trans ((congrArg q hi).trans q.source).symm
    · rfl
  obtain ⟨g,atG⟩ := paste_closed (fun i : Fin 3 => zeroSide i) zeroSide_closed zeroSide_cover
    (fun i => (value i).restrict (zeroSide i)) pair
  obtain ⟨F,onBoundary⟩ := fill Finset.univ g
  let H := F.comp (⟨triangleWeights,triangleWeights_cont⟩ : C(unitInterval×unitInterval,Face 3))
  have boundaryAt (t u : unitInterval) (i : Fin 3) (hi : weight (triangleWeights (t,u)).val i=0) :
      let z : Edge 3 := ⟨triangleWeights (t,u),i,Finset.mem_univ _,hi⟩
      H (t,u)=value i z := by
    intro z
    exact (onBoundary z).trans (atG z i (Subtype.ext hi))
  refine ⟨{toContinuousMap := H,map_zero_left := ?_,map_one_left := ?_,prop' := ?_}⟩
  · intro u
    have h := boundaryAt 0 u 2 (by simp [triangleWeights,fullWeights,weight])
    simpa [value,triangleWeights,fullWeights,edgeCoord] using h
  · intro u
    have h := boundaryAt 1 u 1 (by simp [triangleWeights,fullWeights,weight,revI])
    simpa [value,triangleWeights,fullWeights,edgeCoord] using h
  · intro t u hu
    rcases hu with hu | hu
    · subst u
      have h := boundaryAt t 0 2 (by simp [triangleWeights,fullWeights,weight])
      simpa [value,triangleWeights,fullWeights,edgeCoord] using h
    · have one : u=1 := hu
      subst u
      have h := boundaryAt t 1 0 (by simp [triangleWeights,fullWeights,weight,revI])
      simpa [value] using h

/-- Fillings of the actual zero-, one- and two-dimensional disks yield
path connectivity and homotopies of all paths fixing both endpoints. -/
theorem simplyConnected_of_diskExtensions {X : Type*} [TopologicalSpace X] (fill : DiskExtensions 2 X) :
    SimplyConnectedSpace X := by
  have two : FillsFaces (Fin 3) X := fillsFaces_of_diskExtensions (X := X) (k := 3) (by decide) fill
  have oneDisk : DiskExtensions 1 X := fun j hj => fill j (hj.trans (by decide : 1≤2))
  have one : FillsFaces (Fin 2) X := fillsFaces_of_diskExtensions (X := X) (k := 2) (by decide) oneDisk
  have empty (v : Sphere 0) : False := by
    have eq : v.val=0 := Subsingleton.elim _ _
    have unit : ‖v.val‖=(1 : ℝ) := by simpa only [Metric.mem_sphere,dist_zero_right] using v.property
    rw [eq,norm_zero] at unit
    exact zero_ne_one unit
  let vac : C(Sphere 0,X) := ⟨fun v => (empty v).elim,continuous_iff_continuousAt.mpr fun v => (empty v).elim⟩
  obtain ⟨u,_⟩ := fill 0 (by decide) vac
  have connected : PathConnectedSpace X := ⟨⟨u (origin 0)⟩,fun x y => segment_fill one x y⟩
  refine simply_connected_iff_paths_homotopic'.mpr ⟨connected,?_⟩
  intro x y p q
  exact triangle_homotopy two p q

end CriticalEmbedding.Coefficients.ColorCarrier

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ColorCarrier
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Dir" => originalNominatedDirection D raw z m ρ sf θ d ds δ C code ε x s c


variable (R : OldLine n → ℝ)
local notation "SphereFamily" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c

local notation "Small" => prescribedSmallGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R
local notation "Large" => prescribedEnergyGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)

/-- Every two paths between the same endpoints in either of the two
original good fibers are homotopic relative to their endpoints. -/
theorem original_good_fibers_simplyConnected
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    SimplyConnectedSpace Small ∧ SimplyConnectedSpace Large := by
  obtain ⟨small,large,_,_⟩ := original_good_fiber_disk_extensions (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C
    ε x s c b R metric hn inj κ frames hR hf hsol
  have dim : 2≤n-n/20 := by omega
  have smallTwo : DiskExtensions 2 Small := fun j hj => small j (hj.trans dim)
  have largeTwo : DiskExtensions 2 Large := fun j hj => large j (hj.trans dim)
  exact ⟨simplyConnected_of_diskExtensions smallTwo,simplyConnected_of_diskExtensions largeTwo⟩

#print axioms ColorCarrier.simplyConnected_of_diskExtensions
#print axioms original_good_fibers_simplyConnected

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

