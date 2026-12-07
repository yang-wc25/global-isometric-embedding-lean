import CriticalEmbedding.Coefficients.MarkEquationGenerators
import CriticalEmbedding.Coefficients.OriginalProjectorAtlas

/-! # The orientation cover over every actual mark at a fixed slow point

Real angle lifts supplied by a projective chart carry the original held
kernel frame to the actual stress submodule. Its basis vectors are
continuous at the given mark. Applying the determinant construction
over the entire mark space precedes every deletion of coefficient
parameters. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  IncidenceOrientation Module
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace TensorProduct BigOperators Classical AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : IsClosed (symmetricSquareRelations F : Set (F ⊗[ℝ] F)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : NormedAddCommGroup (SymmetricSquare F) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations F)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)
  (D : NativeInventory Iₘ M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (pulse : Icc lo hi)

local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (y : M) (i : Fin (D.beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i y
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun v : AngularPolynomial.Torus (n/20) => (Hold (x,v,pulse)).ker)

local notation "Marks" => Equatorial.ProjectiveMark (E := Nrm x) z.oldRows

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

theorem NativeOptionalFramesOn.held_mark_frame (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε η)
    (hraw : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout ds base ε))
    (p : Marks) : Nonempty (Equatorial.HeldFrameAt z.oldRows K p (2*n-1)) := by
  let hx := mem_extChartAt_source (I := Iₘ) x
  let e := originalStressFrame b x x hx
  let H := nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε
  have dim := referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hiRef
  let normBasis := Module.finBasisOfFinrankEq ℝ (Nrm x) dim
  obtain ⟨i,hip⟩ := Equatorial.originalProjectorChart_covers z.oldRows normBasis p
  let chart := Equatorial.originalProjectorChart z.oldRows normBasis i
  let angle (k : Marks) : Ang := (chart.symm k).1
  let host (k : Marks) : Host := (extChartAt Iₘ x x,angle k,pulse.val)
  have angle_eq (k : Marks) (hk : k∈chart.target) : (fun t => (angle k t : Real.Angle))=k.val.1 :=
    congrArg (fun z : Marks => z.val.1) (chart.right_inv hk)
  have smooth : ContinuousAt host p :=
    continuousAt_const.prodMk (((chart.symm.continuousAt hip).fst).prodMk continuousAt_const)
  obtain ⟨U,op,atP,_,fr,smo,ker,_⟩ := frames x x hx (angle p) pulse
  let valid (k : Marks) := k∈chart.target ∧ host k∈U
  have hp : valid p := ⟨hip,atP⟩
  have near : ∀ᶠ k in 𝓝 p,valid k := (chart.open_target.mem_nhds hip).and (smooth.preimage_mem_nhds (op.mem_nhds atP))
  have eqn (k : Marks) (hk : valid k) (Q : StressCoordinateModel n) : Q∈(H (host k)).ker ↔ e Q∈K k.val.1 := by
    rw [← angle_eq k hk.1]
    let ω := fun t => (angle k t : Real.Angle)
    have co (j) := nativeIntegerHeldChart_original b x D raw z m ρ θ d ds δ C code ε
      hraw hsol x hx (angle k) pulse Q j
    constructor
    · intro h
      change Hold (x,ω,pulse) (e Q)=0
      funext j
      exact (co j).symm.trans (congrArg (fun u : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => u j)
        (show H (host k) Q=0 from h))
    · intro h
      change H (host k) Q=0
      apply PiLp.ext
      intro j
      exact (co j).trans (congrFun (show Hold (x,ω,pulse) (e Q)=0 from h) j)
  let frame (k : Marks) (hk : valid k) : Basis (Fin (2*n-1)) ℝ (K k.val.1) :=
    materialBasis (H (host k)).ker (K k.val.1) e.toLinearEquiv (eqn k hk)
      (fun j => fr j (host k)) (ker _ hk.2).1 (ker _ hk.2).2
  let vectors (k : Marks) (j : Fin (2*n-1)) : K k.val.1 := if h : valid k then frame k h j else 0
  refine ⟨⟨vectors,frame p hp,fun _ => dif_pos hp,?_⟩⟩
  intro j
  have co : ContinuousAt (fun k => e (fr j (host k))) p :=
    e.continuous.continuousAt.comp (((smo j).continuousOn.continuousAt (op.mem_nhds atP)).comp smooth)
  apply co.congr_of_eventuallyEq
  filter_upwards [near] with k hk
  change ((if h : valid k then frame k h j else 0 : K k.val.1) : Old x)=_
  rw [dif_pos hk]
  exact materialBasis_apply (H (host k)).ker (K k.val.1) e.toLinearEquiv (eqn k hk) _ _ _ j

/-- This bundle is over the complete space of marks, including all
marks of nonregular or absent roots. Its fiber is the actual relative
determinant system of the projective tangent and held equations. -/
def NativeOptionalFramesOn.mark_orientation_atlas (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε η)
    (hraw : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout ds base ε)) :
    IntegralOrientationCover.Atlas (ι := Marks)
      (fun p => Equatorial.markOrientation z.oldRows K (Fin (n/20+(n-1-1))) (Fin (n+1-n/20)) p) :=
  let dim := referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hiRef
  let bN := Module.finBasisOfFinrankEq ℝ (Nrm x) dim
  let F := fun p => (NativeOptionalFramesOn.held_mark_frame x D raw z m ρ sf θ d ds b g lo hi ε δ C code pulse
    hiRef η frames hraw hsol p).some
  Equatorial.markOrientationAtlas z.oldRows K bN F (n+1-n/20) (by omega)

#print axioms NativeOptionalFramesOn.held_mark_frame
#print axioms NativeOptionalFramesOn.mark_orientation_atlas

end CriticalEmbedding.Coefficients.FlagStarRows
