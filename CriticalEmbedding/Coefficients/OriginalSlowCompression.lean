import CriticalEmbedding.Coefficients.FixedSlowCompression
import CriticalEmbedding.Coefficients.TwoRootTranslation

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

private local instance originalSlowCompressionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

def terminalSolvedScalars (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (ε : ℝ) : M → Fin (D.beforePulse+1) → ℝ :=
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  solvedScalarFamily A ds (fun x i => restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i x) ε

def originalSlowCompression (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (lo hi ε δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (a : NormalCoefficientParameters n) (mark : PaidMark n M lo hi) :
    let O := originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε mark
    O.ker →ₗ[ℝ] normalSpace (I := Iₘ) f mark.1 :=
  let O := originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε mark
  (∑ i : OldLine n,(originalMaskedOptional (I := Iₘ) D raw z sf ds mark.1 i).toLinearMap.smulRight
    (seed.parameterNormal mark.1 (a i) (integerEnergyValue z.oldRows mark.2.1 i))).domRestrict O.ker

theorem fixedSlowCompression_original_iff (x : M) (p : Icc lo hi) (v : Ang) (a : Par)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε)) :
    Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C p a v) ↔
    Surjective (originalSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds lo hi ε δ C a (x,(fun j => (v j : Real.Angle)),p)) := by
  let hx := mem_extChartAt_source (I := Iₘ) x
  let h : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt Iₘ x x,v,p.val)
  let mark : PaidMark n M lo hi := (x,(fun j => (v j : Real.Angle)),p)
  let B : StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin (D.beforePulse+1)) :=
    nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b x D raw z m ρ θ d ds δ C ε h
  let O : Old x →L[ℝ] (Fin (D.beforePulse+1) → ℝ) :=
    originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε mark
  let e : StressCoordinateModel n ≃L[ℝ] Old x := originalStressFrame (I := Iₘ) b x x hx
  have ker (Q : StressCoordinateModel n) : Q∈B.ker ↔ e Q∈O.ker := by
    change B Q = 0 ↔ O (e Q)=0
    constructor
    · intro hQ
      funext i
      exact (nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε hf hs x hx v p Q i).symm.trans
        (congrArg (fun t : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => t i) hQ)
    · intro hQ
      apply PiLp.ext
      intro i
      exact (nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε hf hs x hx v p Q i).trans (congrFun hQ i)
  let eK : B.ker ≃ O.ker := {
    toFun Q := ⟨e Q.val,(ker _).mp Q.property⟩
    invFun Q := ⟨e.symm Q.val,(ker _).mpr (by simpa only [e.apply_symm_apply] using Q.property)⟩
    left_inv Q := Subtype.ext (e.symm_apply_apply _)
    right_inv Q := Subtype.ext (e.apply_symm_apply _) }
  let F : B.ker →ₗ[ℝ] Nrm x := fixedSlowCompression (n := n) (M := M) (Nmin := Nmin) (pos := pos)
    (code := code) seed x D raw z m ρ sf θ d ds b lo hi ε δ C p a v
  let G : O.ker →ₗ[ℝ] Nrm x := originalSlowCompression (n := n) (M := M) (Nmin := Nmin) (pos := pos)
    (code := code) seed D raw z m ρ sf θ d ds lo hi ε δ C a mark
  have row (j : OldLine n) (Q : StressCoordinateModel n) : chartOptionalRow (I := Iₘ) D raw z sf ds b x j h Q =
      originalMaskedOptional (I := Iₘ) D raw z sf ds x j (e Q) := by
    simp only [chartOptionalRow,originalMaskedOptional,h,ContinuousLinearMap.smul_apply,(extChartAt Iₘ x).left_inv hx]
    rw [heldChartSquare_original (I := Iₘ) b x _ (installedOptionalScalar_smooth (I := Iₘ) D raw z hf j) x hx Q]
  have eq (Q : B.ker) : F Q=G (eK Q) := by
    change fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C p a v Q = _
    rw [fixedSlowCompression_apply]
    change (∑ i : OldLine n,(chartOptionalRow (I := Iₘ) D raw z sf ds b x i h Q.val) • _) = _
    simp only [row,G,originalSlowCompression,LinearMap.domRestrict_apply,LinearMap.sum_apply,LinearMap.smulRight_apply] <;> rfl
  constructor
  · intro onto y
    obtain ⟨Q,hQ⟩ := onto y
    exact ⟨eK Q,(eq Q).symm.trans hQ⟩
  · intro onto y
    obtain ⟨Q,hQ⟩ := onto y
    exact ⟨eK.symm Q,(eq (eK.symm Q)).trans (by simpa only [eK.apply_symm_apply] using hQ)⟩

include g in
theorem elect_originalSlowCompression (x : M) (hn : 100≤n)
    (hinj : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (r κ : ℝ)
    (rank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ) (pulse : Icc lo hi)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ p∈P,coord p∈Metric.closedBall (0 : Par) r) :
    ∃ p∈P, ∀ ζ : Fin (n/20) → Real.Angle,
      Surjective (originalSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed D raw z m ρ sf θ d ds lo hi ε δ C (coord p) (x,ζ,pulse)) := by
  obtain ⟨p,hp,all⟩ := elect_fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed x coord D raw z m ρ sf θ d ds b g lo hi ε δ C
    hn hinj r κ rank frames pulse P hP hsub
  refine ⟨p,hp,?_⟩
  intro ζ
  let v : Ang := fun j => (ζ j).toReal
  have eq : (fun j => (v j : Real.Angle))=ζ := funext fun j => Real.Angle.coe_toReal (ζ j)
  have onto := (fixedSlowCompression_original_iff (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse v (coord p) hf hs).mp (all v)
  rwa [eq] at onto

include g in
/-- The smooth measuring solution, the kernel floor, and the full torus
all come from the same positive mainline window. -/
theorem NativeMainlineWindow.fixedSlow (hn : 100≤n) (hinj : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i x,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (win : NativeMainlineWindow (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) :
    ∃ e κ : ℝ,0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      NativeMainlineGeometry (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧ ∀ (x : M) (s : Icc lo hi)
        {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)), 0<volume P →
        (∀ p∈P, coord p∈Metric.closedBall (0 : Par) r) → ∃ p∈P,∀ ζ : Fin (n/20) → Real.Angle,
          Surjective (originalSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
            seed D raw z m ρ sf θ d ds lo hi ε δ C (coord p) (x,ζ,s)) := by
  obtain ⟨κ,hκ,paid⟩ := win
  obtain ⟨_,_,e,_,he,_,_,_,_,_,solve,works⟩ := paid
  refine ⟨e,κ,he,hκ,?_⟩
  intro ε hε
  have geom := (works ε hε).2
  refine ⟨geom,?_⟩
  intro x s k coord P hP hsub
  exact elect_originalSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x hn
    (hinj x) r κ (fun a ha i => rank a ha i x) geom.2.1 s hf
    (solve ε (by rw [abs_of_pos hε.1]; exact hε.2)).1 coord P hP hsub

include g in
/-- A single rank neighborhood works for every coupling in the mainline
window. At each material point and pulse, one parameter in its open ball
makes the original compression surjective at every angle. -/
theorem NativeMainlineWindow.fixedSlow_in_ball (hn : 100≤n)
    (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i, ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (win : NativeMainlineWindow (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) :
    ∃ r : ℝ, 0<r ∧
      (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r, ∀ i x,
        3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
        (1/2 : ℝ)*∑ j : Fin 4, ‖accelerationColumn (seed.deformed a i x).toLinearMap j‖^2/(residualFrequency j)^2=1) ∧
      ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
        NativeMainlineGeometry (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
        ∀ (x : M) (s : Icc lo hi), ∃ a∈Metric.ball (0 : NormalCoefficientParameters n) r,
          ∀ ζ : Fin (n/20) → Real.Angle, Surjective (originalSlowCompression (n := n) (M := M)
            (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds lo hi ε δ C a (x,ζ,s)) := by
  obtain ⟨r,hr,rank⟩ := seed.rank_neighborhood hfRef hinj
  obtain ⟨e,κ,he,hκ,works⟩ := NativeMainlineWindow.fixedSlow (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b g lo hi δ C hn hinj r rank hf win
  let k := Module.finrank ℝ (NormalCoefficientParameters n)
  let coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n :=
    (Module.finBasis ℝ (NormalCoefficientParameters n)).equivFun.symm.toContinuousLinearEquiv
  let P : Set (Fin k → ℝ) := coord ⁻¹' Metric.ball (0 : NormalCoefficientParameters n) r
  have hOpen : IsOpen P := Metric.isOpen_ball.preimage coord.continuous
  have hzero : (0 : Fin k → ℝ) ∈ P := by
    change coord 0 ∈ Metric.ball (0 : NormalCoefficientParameters n) r
    rw [map_zero]
    exact Metric.mem_ball_self hr
  have hP : 0<volume P := hOpen.measure_pos volume ⟨0,hzero⟩
  have hsub (p : Fin k → ℝ) (hp : p∈P) : coord p∈Metric.closedBall (0 : NormalCoefficientParameters n) r :=
    Metric.ball_subset_closedBall (show coord p ∈ Metric.ball (0 : NormalCoefficientParameters n) r from hp)
  refine ⟨r,hr,fun a ha i x => ⟨rank a ha i x,seed.deformed_energy a i x⟩,e,κ,he,hκ,?_⟩
  intro ε hε
  obtain ⟨geometry,elect⟩ := works ε hε
  refine ⟨geometry,?_⟩
  intro x s
  obtain ⟨p,hp,onto⟩ := elect x s coord P hP hsub
  exact ⟨coord p,hp,onto⟩

include g in
/-- At each slow point and pulse, one parameter in the original rank ball
gives surjectivity at every angle and projective uniqueness along every
in-ball translation of the prescribed finite-dimensional test family. -/
theorem NativeMainlineWindow.fixedSlow_projective_in_ball (hn : 100≤n)
    (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (win : NativeMainlineWindow (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) :
    let k := Module.finrank ℝ (NormalCoefficientParameters n)
    let coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n :=
      (Module.finBasis ℝ (NormalCoefficientParameters n)).equivFun.symm.toContinuousLinearEquiv
    ∃ r : ℝ, 0<r ∧
      (∀ a∈Metric.closedBall (0 : Par) r, ∀ i x,
        3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
        (1/2 : ℝ)*∑ j : Fin 4, ‖accelerationColumn (seed.deformed a i x).toLinearMap j‖^2/(residualFrequency j)^2=1) ∧
      ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
        NativeMainlineGeometry (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
        ∀ (x : M) (pulse : Icc lo hi) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
          [FiniteDimensional ℝ X] (test : X → NormalCoefficientParameters n),
          ContDiff ℝ ∞ test → Module.finrank ℝ X ≤ n+5 →
          let root := fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
            seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
          let uniqueAt (p : Fin k → ℝ) := ∀ t : X, let a := coord p+test t
            a∈Metric.closedBall (0 : Par) r → ∀ u v : Ang × Nrm x, u.2≠0 → v.2≠0 → root a u → root a v →
              (fun j => (u.1 j : Real.Angle))=(fun j => (v.1 j : Real.Angle)) ∧
              Submodule.span ℝ {u.2}=Submodule.span ℝ {v.2}
          (∀ᵐ p : Fin k → ℝ, uniqueAt p) ∧
          ∃ p : Fin k → ℝ, coord p∈Metric.ball (0 : Par) r ∧ uniqueAt p ∧
            ∀ ζ : Fin (n/20) → Real.Angle, Surjective (originalSlowCompression (n := n) (M := M)
              (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds lo hi ε δ C (coord p) (x,ζ,pulse)) := by
  intro k coord
  obtain ⟨r,hr,rank⟩ := seed.rank_neighborhood hfRef hinj
  obtain ⟨e,κ,he,hκ,works⟩ := NativeMainlineWindow.fixedSlow (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b g lo hi δ C hn hinj r rank hf win
  let P : Set (Fin k → ℝ) := coord ⁻¹' Metric.ball (0 : Par) r
  have hOpen : IsOpen P := Metric.isOpen_ball.preimage coord.continuous
  have hzero : (0 : Fin k → ℝ) ∈ P := by
    change coord 0 ∈ Metric.ball (0 : Par) r
    rw [map_zero]
    exact Metric.mem_ball_self hr
  have hP : 0<volume P := hOpen.measure_pos volume ⟨0,hzero⟩
  refine ⟨r,hr,fun a ha i x => ⟨rank a ha i x,seed.deformed_energy a i x⟩,e,κ,he,hκ,?_⟩
  intro ε hε
  obtain ⟨geometry,elect⟩ := works ε hε
  refine ⟨geometry,?_⟩
  intro x pulse X _ _ _ test smooth dim root uniqueAt
  have hUnique : ∀ᵐ p : Fin k → ℝ, uniqueAt p :=
    finiteTest_unique_projective_root (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse coord
      hn (hinj x) r κ (fun a ha i => rank a ha i x) geometry.2.1 test smooth dim
  let S : Set (Fin k → ℝ) := P ∩ {p | uniqueAt p}
  have agree : S =ᵐ[volume] P := by
    filter_upwards [hUnique] with p hu
    exact propext ⟨fun hp => hp.1,fun hp => ⟨hp,hu⟩⟩
  have hS : 0<volume S := (measure_congr agree).symm ▸ hP
  obtain ⟨p,hp,onto⟩ := elect x pulse coord S hS (fun p hp =>
    Metric.ball_subset_closedBall (show coord p∈Metric.ball (0 : Par) r from hp.1))
  exact ⟨hUnique,p,hp.1,hp.2,onto⟩

#print axioms NativeMainlineWindow.fixedSlow_projective_in_ball
#print axioms NativeMainlineWindow.fixedSlow_in_ball
#print axioms NativeMainlineWindow.fixedSlow
#print axioms fixedSlowCompression_original_iff
#print axioms elect_originalSlowCompression

end CriticalEmbedding.Coefficients.FlagStarRows

