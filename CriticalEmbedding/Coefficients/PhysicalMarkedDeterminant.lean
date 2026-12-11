import CriticalEmbedding.Coefficients.PhysicalMarkedChartChange
import CriticalEmbedding.Coefficients.MarkedCostalkChange

/-!
# The original marked coefficient on a physical chart overlap

Left representatives, angular coordinates and held bases may all
change. Comparing the two derivatives of the physical section gives
the same transition as that of the relative determinant on the
original mark. The resulting element of the integral normal costalk
is independent of all these choices.
-/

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

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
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

open Equatorial MarkedDerivativeNaturality

local notation "Mod" => ProjectorModel n (n-1)
local notation "Frame" => (Fin (2*n-1) → Host → StressCoordinateModel n)
local notation "physical" => physicalMarkSection seed x «D» raw z m ρ sf θ d ds lo hi ε δ C code pulse
local notation:max "rows" r:arg fr:arg lift:arg => markedFrameSection seed «D» raw z sf ds b lo hi x pulse r fr lift

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))

local notation "win" => heldWindow x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse
local notation "atRow" => originalReadAt x b lo hi pulse
local notation "wb" => physicalHeldBasis x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs

variable (b₁ b₂ : Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (j : Fin (n-1))
  (d₂ : ProjectorChartIndex n (n-1) (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x))
  (fr₁ fr₂ : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)

local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "sw" => switchChart A₀ b₁ j b₂ d₂
local notation:max "mark₁" k:arg => chartMark A₀ b₁ j k
local notation:max "mark₂" k:arg => chartMark A₀ b₂ d₂.pivot k
local notation:max "left₁" k:arg => normalizedMarkLift b₁ j k
local notation:max "left₂" k:arg => normalizedMarkLift b₂ d₂.pivot k
local notation "S₁" => (fun v : Par×Mod => rows (Prod.fst v) fr₁ (left₁ (Prod.snd v)))
local notation "S₂" => (fun v : Par×Mod => rows (Prod.fst v) fr₂ (left₂ (Prod.snd v)))
local notation "readEq" => physical_equation_at_record seed x «D» raw z m ρ sf θ d ds b lo hi ε δ C code pulse hf hs
local notation "actualBasis" => physical_basis_at_record x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs
local notation "windowRead" => heldWindow_reads x «D» raw z m ρ θ d ds b lo hi ε δ C code pulse


private theorem relative_transport_composition
    {U V U' V' U'' V'' «ι» κ : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup U'] [Module ℝ U'] [AddCommGroup V'] [Module ℝ V']
    [AddCommGroup U''] [Module ℝ U''] [AddCommGroup V''] [Module ℝ V'']
    (s : U ≃ₗ[ℝ] U') (d : V ≃ₗ[ℝ] V') (s' : U' ≃ₗ[ℝ] U'') (d' : V' ≃ₗ[ℝ] V'')
    (f : RelativeLattice ι κ U V) :
    relativeTransport s' d' (relativeTransport s d f)=relativeTransport (s.trans s') (d.trans d') f := by
  apply Subtype.ext
  funext r
  apply congrArg f.val
  apply Prod.ext <;> apply DFunLike.ext <;> intro i <;> rfl

include hf hs in
/-- Both original charts read the same actual mark. The comparison
retains the commutation on each parameter and mark differential and
on every integral marked coefficient. -/
theorem physical_determinant_change {l c : ℕ} (p : Par) (k k' : Mod) (m₀ : Marks)
    (eq₁ : mark₁ k=m₀) (eq₂ : mark₂ k'=m₀) (in₂ : k'∈(originalProjectorChart A₀ b₂ d₂).source)
    (w₁ : win fr₁ k.1) (w₂ : win fr₂ k'.1)
    (a a' : Basis (Fin (2*n-1)) ℝ (K m₀.val.1))
    (hA : ∀ i,(a i : Old x)=atRow fr₁ k.1 i) (hA' : ∀ i,(a' i : Old x)=atRow fr₂ k'.1 i)
    (h₁ : DifferentiableAt ℝ S₁ (p,k)) (h₂ : DifferentiableAt ℝ S₂ (p,k')) (zero : S₁ (p,k)=0) :
    ∃ (t : Mod ≃L[ℝ] Mod) (d₀ : Frm ≃L[ℝ] Frm),
       (∀ h,d₀ (fderiv ℝ (fun r => S₁ (r,k)) p h)=fderiv ℝ (fun r => S₂ (r,k')) p h) ∧
       (∀ v,d₀ (fderiv ℝ (fun u => S₁ (p,u)) k v)=fderiv ℝ (fun u => S₂ (p,u)) k' (t v)) ∧
       ∀ f₀ : markOrientation A₀ K (Fin l) (Fin c) m₀,
       relativeTransport t.toLinearEquiv d₀.toLinearEquiv
           (relativeTransport (ι := Fin l) (κ := Fin c)
            (U := tangentFiber A₀ m₀) (V := equationFiber A₀ K m₀)
            (X := Mod) (Y := Frm)
            (tangentAtRecord A₀ b₁ j k m₀ eq₁).symm (equationAtRecord A₀ K b₁ j k m₀ eq₁ a) f₀)=
         relativeTransport (ι := Fin l) (κ := Fin c)
            (U := tangentFiber A₀ m₀) (V := equationFiber A₀ K m₀)
            (X := Mod) (Y := Frm)
            (tangentAtRecord A₀ b₂ d₂.pivot k' m₀ eq₂).symm
           (equationAtRecord A₀ K b₂ d₂.pivot k' m₀ eq₂ a') f₀ := by
  cases eq₁
  have target : mark₁ k∈chartMarkTarget A₀ b₂ d₂ := by rw [← eq₂]; exact (originalProjectorChart A₀ b₂ d₂).map_source in₂
  let e := originalProjectorChart A₀ b₂ d₂
  have rev : sw k=k' := (congrArg e.symm eq₂).symm.trans (e.left_inv in₂)
  subst k'
  let t := switchChartDerivative A₀ b₁ j b₂ d₂ k target
  obtain ⟨a₁,a₂,D₀,basis₁,basis₂,equations,_,para,mark⟩ :=
    physical_marked_chart_change seed x «D» raw z m ρ sf θ d ds b lo hi ε δ C code pulse
      hf hs b₁ b₂ j d₂ fr₁ fr₂ k target w₁ w₂ p h₁ h₂ zero
  have old : a₁=a := DFunLike.ext _ _ fun i => Subtype.ext ((basis₁ i).trans (hA i).symm)
  have other : a₂=a' := DFunLike.ext _ _ fun i => Subtype.ext ((basis₂ i).trans (hA' i).symm)
  subst a₁
  subst a₂
  refine ⟨t,D₀,para,mark,?_⟩
  let tz := chartTangentEquiv A₀ b₁ j k
  let tz' := tangentAtRecord A₀ b₂ d₂.pivot (sw k) (mark₁ k) eq₂
  let ed := chartEquationEquiv A₀ b₁ j k K a
  let ed' := equationAtRecord A₀ K b₂ d₂.pivot (sw k) (mark₁ k) eq₂ a'
  have tangents : tz.symm.trans t.toLinearEquiv=tz'.symm := by
    apply LinearEquiv.ext
    intro u
    exact congrArg tz'.symm (tz.apply_symm_apply u)
  have measured : ed.trans D₀.toLinearEquiv=ed' := DFunLike.ext _ _ equations
  intro f₀
  change relativeTransport t.toLinearEquiv D₀.toLinearEquiv (relativeTransport (ι := Fin l) (κ := Fin c)
      (U := tangentFiber A₀ (mark₁ k)) (V := equationFiber A₀ K (mark₁ k))
      (X := Mod) (Y := Frm) tz.symm ed f₀)=
    relativeTransport (ι := Fin l) (κ := Fin c)
      (U := tangentFiber A₀ (mark₁ k)) (V := equationFiber A₀ K (mark₁ k))
      (X := Mod) (Y := Frm) tz'.symm ed' f₀
  rw [relative_transport_composition,tangents,measured]

#print axioms physical_determinant_change

end CriticalEmbedding.Coefficients.FlagStarRows
