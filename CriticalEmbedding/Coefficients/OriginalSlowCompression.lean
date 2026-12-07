import CriticalEmbedding.Coefficients.FixedSlowCompression

/-! The fixed-slow compression on the actual held stress fiber and
the original angle torus. Every lift is related by the same material
stress-frame equivalence. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}
local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory Iₘ M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

def terminalSolvedScalars : M → Fin (D.beforePulse+1) → ℝ :=
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  solvedScalarFamily A ds (fun x i => restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x) ε

def originalSlowCompression (a : Par) (mark : PaidMark n M lo hi) :
    (originalIntegerHeld D raw z m ρ θ d ds δ C code ε mark).ker →ₗ[ℝ] Nrm mark.1 :=
  (∑ i,(originalMaskedOptional D raw z sf ds mark.1 i).toLinearMap.smulRight
    (seed.parameterNormal mark.1 (a i) (integerEnergyValue z.oldRows mark.2.1 i))).domRestrict _

theorem fixedSlowCompression_original_iff (x : M) (p : Icc lo hi) (v : Ang) (a : Par)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε)) :
    Surjective (fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code p a v) ↔
    Surjective (originalSlowCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code a (x,(fun j => (v j : Real.Angle)),p)) := by
  let hx := mem_extChartAt_source (I := Iₘ) x
  let h := (extChartAt Iₘ x x,v,p.val)
  let mark : PaidMark n M lo hi := (x,(fun j => (v j : Real.Angle)),p)
  let B := nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε h
  let O := originalIntegerHeld D raw z m ρ θ d ds δ C code ε mark
  let e := originalStressFrame b x x hx
  have ker (Q) : Q∈B.ker ↔ e Q∈O.ker := by
    change B Q = 0 ↔ O (e Q)=0
    constructor
    · intro hQ
      funext i
      exact (nativeIntegerHeldChart_original b x D raw z m ρ θ d ds δ C code ε hf hs x hx v p Q i).symm.trans
        (congrArg (fun t : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => t i) hQ)
    · intro hQ
      apply PiLp.ext
      intro i
      exact (nativeIntegerHeldChart_original b x D raw z m ρ θ d ds δ C code ε hf hs x hx v p Q i).trans (congrFun hQ i)
  let eK : B.ker ≃ O.ker := {
    toFun Q := ⟨e Q.val,(ker _).mp Q.property⟩
    invFun Q := ⟨e.symm Q.val,(ker _).mpr (by simpa only [e.apply_symm_apply] using Q.property)⟩
    left_inv Q := Subtype.ext (e.symm_apply_apply _)
    right_inv Q := Subtype.ext (e.apply_symm_apply _) }
  let F := fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code p a v
  let G := originalSlowCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code a mark
  have row (j : OldLine n) (Q : StressCoordinateModel n) : chartOptionalRow D raw z sf ds b x j h Q =
      originalMaskedOptional D raw z sf ds x j (e Q) := by
    simp only [chartOptionalRow,originalMaskedOptional,h,ContinuousLinearMap.smul_apply,(extChartAt Iₘ x).left_inv hx]
    rw [heldChartSquare_original b x _ (installedOptionalScalar_smooth D raw z hf j) x hx Q]
  have eq (Q : B.ker) : F Q=G (eK Q) := by
    change fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code p a v Q = _
    rw [fixedSlowCompression_apply]
    change (∑ i,(chartOptionalRow D raw z sf ds b x i h Q.val) • _) = _
    simp only [row,G,originalSlowCompression,LinearMap.domRestrict_apply,LinearMap.sum_apply,LinearMap.smulRight_apply] <;> rfl
  constructor
  · intro onto y
    obtain ⟨Q,hQ⟩ := onto y
    exact ⟨eK Q,(eq Q).symm.trans hQ⟩
  · intro onto y
    obtain ⟨Q,hQ⟩ := onto y
    exact ⟨eK.symm Q,(eq (eK.symm Q)).trans (by simpa only [eK.apply_symm_apply] using hQ)⟩

theorem elect_originalSlowCompression (x : M) (hn : 100≤n)
    (hinj : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (r κ : ℝ)
    (rank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ) (pulse : Icc lo hi)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ p∈P,coord p∈Metric.closedBall (0 : Par) r) :
    ∃ p∈P, ∀ ζ : Fin (n/20) → Real.Angle,
      Surjective (originalSlowCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code (coord p) (x,ζ,pulse)) := by
  obtain ⟨p,hp,all⟩ := elect_fixedSlowCompression seed x coord D raw z m ρ sf θ d ds b g lo hi ε δ C code
    hn hinj r κ rank frames pulse P hP hsub
  refine ⟨p,hp,?_⟩
  intro ζ
  let v : Ang := fun j => (ζ j).toReal
  have eq : (fun j => (v j : Real.Angle))=ζ := funext fun j => Real.Angle.coe_toReal (ζ j)
  have onto := (fixedSlowCompression_original_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse v (coord p) hf hs).mp (all v)
  rwa [eq] at onto

/-- The smooth measuring solution, the kernel floor, and the full torus
all come from the same positive mainline window. -/
theorem NativeMainlineWindow.fixedSlow (hn : 100≤n) (hinj : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i x,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (win : NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ e κ : ℝ,0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧ ∀ (x : M) (s : Icc lo hi)
        {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)), 0<volume P →
        (∀ p∈P, coord p∈Metric.closedBall (0 : Par) r) → ∃ p∈P,∀ ζ : Fin (n/20) → Real.Angle,
          Surjective (originalSlowCompression seed D raw z m ρ sf θ d ds lo hi ε δ C code (coord p) (x,ζ,s)) := by
  obtain ⟨κ,hκ,paid⟩ := win
  obtain ⟨_,_,e,_,he,_,_,_,_,_,solve,works⟩ := paid
  refine ⟨e,κ,he,hκ,?_⟩
  intro ε hε
  have geom := (works ε hε).2
  refine ⟨geom,?_⟩
  intro x s k coord P hP hsub
  exact elect_originalSlowCompression seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x hn
    (hinj x) r κ (fun a ha i => rank a ha i x) geom.2.1 s hf
    (solve ε (by rw [abs_of_pos hε.1]; exact hε.2)).1 coord P hP hsub

#print axioms NativeMainlineWindow.fixedSlow
#print axioms fixedSlowCompression_original_iff
#print axioms elect_originalSlowCompression

end CriticalEmbedding.Coefficients.FlagStarRows
