import CriticalEmbedding.Coefficients.ProjectorMarkedCoordinates
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover
import CriticalEmbedding.Coefficients.NativeEquatorialFibers

/-!
# The original equation in the same held frame as the residual

The fixed-slow, polynomial-zero marked section is intrinsically a
bilinear reading on the projective line and the true material held
kernel. Its coordinates are exactly the rows differentiated by the
projected-root calculation, on the entire common chart.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  IncidenceOrientation Module
open NativeStress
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

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) (pulse : Icc lo hi)

local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (y : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i y
local notation "Hold" => originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
abbrev physicalHeldKernelAt (v : AngularPolynomial.Torus (n/20)) : Submodule ℝ (Old x) :=
  let L : Old x →L[ℝ] (Fin («D».beforePulse+1) → ℝ) := Hold (x,v,pulse)
  L.toLinearMap.ker

local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := pulse)

local notation "Marks" => Equatorial.ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

local notation "ephys" => originalStressFrame (I := Iₘ) b x x (mem_extChartAt_source (I := Iₘ) x)
local notation "Hchart" => nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (code := code) b x «D» raw z m ρ θ d ds δ C ε
local notation:max "ω₀" α:arg => (fun i => (α i : Real.Angle))
local notation:max "host₀" α:arg => ((extChartAt Iₘ x x,α,Subtype.val pulse) : Host)

private def physicalLineReading {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : Submodule ℝ V) (S : Submodule ℝ W) (F : W →ₗ[ℝ] V) :
    L →ₗ[ℝ] S →ₗ[ℝ] ℝ where
  toFun l :=
    { toFun := fun Q => inner ℝ (l : V) (F Q.val)
      map_add' := by intro Q R; simp only [Submodule.coe_add, map_add, inner_add_right]
      map_smul' := by
        intro t Q
        simp only [Submodule.coe_smul_of_tower, map_smul, real_inner_smul_right, smul_eq_mul, RingHom.id_apply] }
  map_add' l m := by
    apply LinearMap.ext
    intro Q
    change inner ℝ ((l : V) + (m : V)) (F Q.val) =
      inner ℝ (l : V) (F Q.val) + inner ℝ (m : V) (F Q.val)
    rw [inner_add_left]
  map_smul' t l := by
    apply LinearMap.ext
    intro Q
    change inner ℝ (t • (l : V)) (F Q.val) = t * inner ℝ (l : V) (F Q.val)
    rw [real_inner_smul_left]

def physicalMarkSection (a : Par) (k : Marks) : Equatorial.equationFiber (SparseIntegerCharacters.oldRows z) K k :=
  let F : Old x →ₗ[ℝ] Nrm x := originalFourierResidual (I := Iₘ) (M := M) (n := n) «D» raw z sf ds x (fun i => seed.parameterNormal x (a i)) k.val.1
  physicalLineReading (Equatorial.markLine (SparseIntegerCharacters.oldRows z) k) (K k.val.1) F

theorem physical_held_iff
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout ds base ε))
    (α : Ang) (v : StressCoordinateModel n) : v∈(Hchart (host₀ α)).toLinearMap.ker ↔ ephys v∈K (ω₀ α) := by
  have co (j : Fin («D».beforePulse+1)) :
      Hchart (host₀ α) v j = Hold (x,ω₀ α,pulse) (ephys v) j :=
    nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b x «D» raw z m ρ θ d ds δ C ε hf hs x
      (mem_extChartAt_source (I := Iₘ) x) α pulse v j
  constructor
  · intro h
    change Hold (x,ω₀ α,pulse) (ephys v)=0
    funext j
    exact (co j).symm.trans (congrArg (fun u : EuclideanSpace ℝ (Fin («D».beforePulse+1)) => u j)
      (show Hchart (host₀ α) v=0 from h))
  · intro h
    change Hchart (host₀ α) v=0
    apply PiLp.ext
    intro j
    exact (co j).trans (congrFun (show Hold (x,ω₀ α,pulse) (ephys v)=0 from h) j)

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
  (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)

def physicalHeldBasis (α : Ang) (ind : LinearIndependent ℝ (fun i => fr i (host₀ α)))
    (sp : Submodule.span ℝ (range fun i => fr i (host₀ α))=(Hchart (host₀ α)).toLinearMap.ker) :
    Basis (Fin (2*n-1)) ℝ (K (ω₀ α)) :=
  materialBasis (Hchart (host₀ α)).toLinearMap.ker (K (ω₀ α)) (ephys).toLinearEquiv
    (physical_held_iff x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs α)
    (fun i => fr i (host₀ α)) ind sp

theorem physicalHeldBasis_apply (α : Ang) (ind : LinearIndependent ℝ (fun i => fr i (host₀ α)))
    (sp : Submodule.span ℝ (range fun i => fr i (host₀ α))=(Hchart (host₀ α)).toLinearMap.ker) (j : Fin (2*n-1)) :
    (physicalHeldBasis x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs fr α ind sp j : Old x)=ephys (fr j (host₀ α)) :=
  materialBasis_apply (Hchart (host₀ α)).toLinearMap.ker (K (ω₀ α)) (ephys).toLinearEquiv _ _ _ _ j

theorem original_marked_section_coordinates (bN : Basis (Fin (n-1)) ℝ (Nrm x)) (pivot : Fin (n-1))
    (v : Equatorial.ProjectorModel n (n-1))
    (ind : LinearIndependent ℝ (fun i => fr i (host₀ v.1)))
    (sp : Submodule.span ℝ (range fun i => fr i (host₀ v.1))=(Hchart (host₀ v.1)).toLinearMap.ker) (a : Par) :
    let k := Equatorial.chartMark (SparseIntegerCharacters.oldRows z) bN pivot v
    let wb := physicalHeldBasis x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs fr v.1 ind sp
    Equatorial.chartEquationEquiv (SparseIntegerCharacters.oldRows z) bN pivot v K wb
        (physicalMarkSection seed x «D» raw z m ρ sf θ d ds lo hi ε δ C code pulse a k)=
      markedFrameSection seed «D» raw z sf ds b lo hi x pulse a fr (Equatorial.normalizedMarkLift bN pivot v) := by
  intro k wb
  funext j
  rw [Equatorial.chartEquation_value]
  change inner ℝ (Equatorial.chartLeft bN pivot v.2)
    (originalFourierResidual (I := Iₘ) (M := M) (n := n) «D» raw z sf ds x (fun i => seed.parameterNormal x (a i)) (ω₀ v.1) (wb j : Old x))=
      fixedMarkProfile seed x a (fun i => (frameOptionalRow (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds b x fr i (host₀ v.1)).toLinearMap)
        (Equatorial.chartLeft bN pivot v.2) (integerEnergyValue (SparseIntegerCharacters.oldRows z) (ω₀ v.1)) j
  simp only [fixedMarkProfile,dualEntries_apply,scalarIncidenceVariation_apply,originalFourierResidual,
    LinearMap.sum_apply,LinearMap.smulRight_apply,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  have h := frameOptionalRow_original (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds b x hf fr i x (mem_extChartAt_source (I := Iₘ) x)
    v.1 pulse.val (Pi.single j 1)
  have sum : (∑ t : Fin (2*n-1), ((Pi.single j 1 : Fin (2*n-1) → ℝ) t) • fr t (host₀ v.1))=fr j (host₀ v.1) := by
    classical
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · simp
  dsimp only at h
  rw [sum] at h
  have val : (wb j : Old x)=ephys (fr j (host₀ v.1)) :=
    physicalHeldBasis_apply x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs fr v.1 ind sp j
  rw [val]
  exact congrArg (fun scalar : ℝ => scalar * inner ℝ (Equatorial.chartLeft bN pivot v.2)
    (seed.parameterNormal x (a i) (integerEnergyValue (SparseIntegerCharacters.oldRows z) (ω₀ v.1) i))) h.symm

#print axioms physicalHeldKernelAt
#print axioms physicalHeldBasis
#print axioms original_marked_section_coordinates

end CriticalEmbedding.Coefficients.FlagStarRows
