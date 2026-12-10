import CriticalEmbedding.Coefficients.NormalOrientationClass

/-!
# Integral local normal homology of the original simple marked root

The frame that gives the original held stress basis and the original
parameter derivative also gives the projective marking orientation.
Its projected parameter tangent is computed from those two derivatives.
The orientation group of the mark identifies with integral relative
singular homology of this normal space and with the relative group
of every positive-radius normal disk.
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

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (x : M)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (pulse : Icc lo hi)

local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (y : M) (i : Fin (D.beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i y
local notation "Hold" => originalIntegerHeld (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun v : AngularPolynomial.Torus (n/20) =>
  (LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,v,pulse))) : Submodule ℝ (Old x)))


private local instance projectedClosed {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Z : Submodule ℝ W) : IsClosed (Z : Set W) := Z.closed_of_finiteDimensional

set_option maxHeartbeats 3000000 in
/-- On the given original root, the same frame has the stated radial
kernel, normal codimension and actual parameter-normal homology. -/
theorem NativeOptionalFramesOn.simple_root_local_homology (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := Iₘ)
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε η)
    (hraw : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout ds base ε))
    (a : Par) (α : Ang) (l : Equatorial.UnitLeft (Nrm x))
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a (α,l))
    (simple : ∀ v : Ang×Nrm x,
      heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a (α,l) v →
      v.1=0 ∧ v.2∈Submodule.span ℝ {(l:Nrm x)}) :
    let «ω» : AngularPolynomial.Torus (n/20) := fun i => (α i : Real.Angle)
    let mark := Equatorial.markOf (n := n) (E := Nrm x) z.oldRows «ω» l
    let T := Equatorial.tangentFiber (n := n) (E := Nrm x) z.oldRows mark
    let y : Host := (extChartAt Iₘ x x,α,pulse.val)
    ∃ fr : Fin (2*n-1) → Host → StressCoordinateModel n,
      ∃ bW : Basis (Fin (2*n-1)) ℝ (K «ω»),
      (∀ i,(bW i : Old x)=originalStressFrame (I := Iₘ) b x x (mem_extChartAt_source (I := Iₘ) x) (fr i y)) ∧
      let A : Par →ₗ[ℝ] Frm := originalParameterDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed x D raw z sf ds b lo hi pulse a fr (α,l)
      let B : Ang × Nrm x →ₗ[ℝ] Frm := originalMarkDerivative (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        seed x D raw z sf ds b lo hi pulse a fr (α,l)
      Surjective A ∧ B.ker=Submodule.span ℝ {((0:Ang),(l:Nrm x))} ∧
        let Q := Par ⧸ IncidenceNormal.projectedTangent A B
        let c := n+1-n/20
        let O := Equatorial.markOrientation (n := n) (E := Nrm x) (V := Old x)
          z.oldRows K (Fin (Module.finrank ℝ T)) (Fin c) mark
        Module.finrank ℝ Q=c ∧ Nonempty (O ≃+ (LocalRelativeHomology.integral c).obj (LocalRelativeHomology.normalPair Q)) ∧
          ∀ r : ℝ,0 < r → Nonempty (O ≃+ (LocalRelativeHomology.integral c).obj (LocalRelativeHomology.diskPair Q r)) := by
  intro «ω» mark T y
  obtain ⟨fr,bW,basisEq,onto,kerB,⟨ori⟩⟩ :=
    NativeOptionalFramesOn.simple_root_orientation
      (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
      (seed := seed) (x := x) (D := D) (raw := raw) (z := z) (m := m)
      (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (b := b) (g := g)
      (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := pulse)
      hn hiRef η frames hraw hsol a α l rank root simple
  refine ⟨fr,bW,basisEq,?_⟩
  intro A B
  refine ⟨onto,kerB,?_⟩
  intro Q c O
  have nz := Equatorial.left_ne_zero l
  have radial : B ((0:Ang),(l:Nrm x))=0 := by
    change ((0:Ang),(l:Nrm x))∈B.ker
    rw [kerB]
    exact Submodule.subset_span (mem_singleton _)
  have simpleB (v : Ang×Nrm x) (hv : B v=0) : v.1=0 ∧ v.2∈Submodule.span ℝ {(l:Nrm x)} := by
    have mem : v∈B.ker := hv
    rw [kerB] at mem
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp mem
    have first : s • (0 : Ang) = v.1 := congrArg Prod.fst hs
    have second : s • (l : Nrm x) = v.2 := congrArg Prod.snd hs
    exact ⟨first.symm.trans (smul_zero _),Submodule.mem_span_singleton.mpr ⟨s,second⟩⟩
  have angleDim : Module.finrank ℝ Ang = n/20 := by simp only [Module.finrank_fin_fun]
  have leftDim : Module.finrank ℝ (Nrm x) = n-1 :=
    referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hiRef
  have frameDim : Module.finrank ℝ Frm = 2*n-1 := by simp only [Module.finrank_fin_fun]
  have dim : Module.finrank ℝ Q = c := IncidenceNormal.original_normal_codimension A B onto
    (l : Nrm x) nz radial simpleB n (by omega) angleDim leftDim frameDim
  have hc : 0<c := by change 0<n+1-n/20; omega
  let basisQ : Basis (Fin c) ℝ Q := (Module.finBasis ℝ Q).reindex (finCongr dim)
  let pairIso : O ≃+ (LocalRelativeHomology.integral c).obj (LocalRelativeHomology.normalPair Q) :=
    ori.trans (NormalOrientationClass.positiveClassIso (E := Q) (c := c) hc basisQ).symm
  refine ⟨dim,⟨pairIso⟩,?_⟩
  intro r hr
  let disk := LocalRelativeHomology.diskInclusionIso Q r hr SingularChainComparison.IntObject c
  exact ⟨pairIso.trans (NormalOrientationClass.underlyingGroup disk).symm⟩

#print axioms NativeOptionalFramesOn.simple_root_local_homology

end CriticalEmbedding.Coefficients.FlagStarRows
