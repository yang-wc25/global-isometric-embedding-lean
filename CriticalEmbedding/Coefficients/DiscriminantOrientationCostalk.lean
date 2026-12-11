import CriticalEmbedding.Coefficients.NormalHomologyCostalk
import CriticalEmbedding.Coefficients.NativeDiscriminantLocalGroups

/-!
# The normal orientation fiber of the original good-parameter pair

At an original regular discriminant point, use all parameter
neighborhoods and their actual relative inclusion maps. The fiber of
compatible integral classes is concentrated in the normal degree.
Its remaining group is the orientation lattice of the residual. Its
identification under a second residual chart is given by the actual
normal derivative of the transition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

namespace CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

open Set Function Filter Module Manifold
open scoped ContDiff Topology Classical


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
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance discriminantOrientationCostalkCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi)
local notation "Model" => Equatorial.ProjectorModel n (n-1)

local notation "Disc" => discriminant (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
  (lo := lo) (hi := hi) (code := code) seed D raw z m ρ sf θ d ds b ε δ C x pulse
local notation "unique" => uniqueMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
  (lo := lo) (hi := hi) (code := code) seed D raw z m ρ sf θ d ds b ε δ C x pulse


include g in
/-- Original parameter neighborhoods, regular locus and all-angle good
parameters are retained in the computed relative pair. -/
theorem original_discriminant_costalk (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Disc) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a.val.val i x).toLinearMap.range) :
    let compression := fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
      (lo := lo) (hi := hi) (code := code) seed x D raw z m ρ sf θ d ds b ε δ C pulse
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (mark : Par → Model) (read : Frm →L[ℝ] Model) (F : Par → read.toLinearMap.ker) (O : Set Par)
        (H : ResidualCoordinates F a.val.val O),
      Module.finrank ℝ read.toLinearMap.ker=n+1-n/20 ∧ IsOpen O ∧ a.val.val∈O ∧
      ContDiffOn ℝ ∞ mark O ∧ ContDiffOn ℝ ∞ F O ∧
      Equatorial.chartMark z.oldRows basis d₀.pivot (mark a.val.val)=unique a ∧
      let good : Set Par := {p | ∀ v : Ang,Surjective (compression p v)}
      let c := n+1-n/20
      ∃ hH : ∀ p∈H.chart.source,p∈good ↔ (H.chart p).2≠0,
      ∃ e : NormalHomologyCostalk.costalk good a.val.val c ≃+ IncidenceOrientation.OrientationLattice (Fin c) read.toLinearMap.ker,
        (∀ k : ℕ,k≠c → Subsingleton (NormalHomologyCostalk.costalk good a.val.val k)) ∧
        ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
          (K : Par → Z) (V : Set Par) (J : ResidualCoordinates K a.val.val V)
          (hJ : ∀ p∈J.chart.source,p∈good ↔ (J.chart p).2≠0) (dZ : Module.finrank ℝ Z=c)
          (v : NormalHomologyCostalk.costalk good a.val.val c),
          NormalHomologyCostalk.orientationIso J good hJ c (by dsimp [c]; omega) dZ v=
            IncidenceOrientation.transport (ResidualChartTransition.normalEquiv H J
              (ResidualChartTransition.same_actual H J good hH hJ)).toLinearEquiv (e v) := by
  intro compression
  obtain ⟨basis,d₀,mark,read,F,O,H,dim,op,has,smMark,smF,name,uniform,_⟩ :=
    original_discriminant_normal_slice (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
      (lo := lo) (hi := hi) (code := code) seed D raw z m ρ sf θ d ds b g ε δ C x pulse
      hn hiRef κ frames hf hs a rank
  refine ⟨basis,d₀,mark,read,F,O,H,dim,op,has,smMark,smF,name,?_⟩
  intro good c
  have hH (p) (hp : p∈H.chart.source) : p∈good ↔ (H.chart p).2≠0 := by
    change (∀ v : Ang,Surjective (compression p v)) ↔ (H.chart p).2≠0
    simpa only [not_exists,not_not] using not_congr (uniform p hp).1
  have hc : 0<c := by change 0<n+1-n/20; omega
  refine ⟨hH,NormalHomologyCostalk.orientationIso H good hH c hc dim,NormalHomologyCostalk.off_degree H good hH c hc dim,?_⟩
  intro Z _ _ _ K V J hJ dZ v
  exact NormalHomologyCostalk.orientation_natural H good hH J hJ c hc dim dZ v

#print axioms original_discriminant_costalk

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence
