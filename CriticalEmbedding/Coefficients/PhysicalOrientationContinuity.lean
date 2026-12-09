import CriticalEmbedding.Coefficients.PhysicalOrientationPatches
import CriticalEmbedding.Coefficients.MarkedOrientationReadings
import CriticalEmbedding.Coefficients.OrientationTotalPullback

/-!
# Continuity of the primitive costalk comparison for the original rows

In an original discriminant chart, the numerical normal reading is
the signed determinant of the actual adapted frame. Its change
relative to a fixed mark chart is locally constant. The comparison
therefore acts continuously on the two sheets, including when the
sign differs between components.
-/

noncomputable section
set_option autoImplicit false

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

private local instance physicalOrientationContinuityCompactAngle : CompactSpace Real.Angle := by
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
local notation "Root" => fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Model" => Equatorial.ProjectorModel n (n-1)

local notation "Marks" => Equatorial.ProjectiveMark (E := Nrm x) z.oldRows
local notation "Roots" => rootSet (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Reg" => Regular (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Disc" => discriminant (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "unique" => uniqueMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse


open ResidualMarkedGerm ResidualMarkedSplitting IncidenceOrientation DiscriminantCostalkTransport
local notation "comp₀" => fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
  seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
local notation "good₀" => ({p : Par | ∀ v : Ang,Surjective (comp₀ p v)} : Set Par)

open Equatorial NormalHomologyCostalk ResidualOrientationCover MarkedCostalkChange

local notation "Frame" => (Fin (2*n-1) → Host → StressCoordinateModel n)
local notation "hold₀" => originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K₀" => (fun ω : AngularPolynomial.Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (hold₀ (x,ω,pulse))))
local notation "win" => heldWindow x D raw z m ρ θ d ds b lo hi ε δ C code pulse
local notation "atRow" => originalReadAt x b lo hi pulse
local notation "markDim" => (n/20+(n-1-1))
local notation "codim" => (n+1-n/20)
local notation "Hchart" => nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (code := code) b x D raw z m ρ θ d ds δ C ε
local notation "host₀" α => ((extChartAt Iₘ x x,α,pulse.val) : Host)

local notation "Patch" => PhysicalOrientationPatch seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse

variable (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))

namespace PhysicalOrientationPatch

variable {p₀ : Par} (H : Patch p₀) {X : Type} [TopologicalSpace X]
  (u : X → Disc) (a : X) (anchor : (u a).val.val=p₀)
  (inside : ∀ v,(u v).val.val∈H.domain) (bad : ∀ v,(u v).val.val∉good₀)
  (ci : ContinuousAt u a)
  (b₀ : Module.Basis (Fin (n-1)) ℝ (Nrm x))
  (localFrames : ∀ m₀ : Marks,HeldFrameAt z.oldRows K₀ m₀ (2*n-1))
  (size : markDim+codim=2*n-1)

local notation "full" => markOrientationAtlas z.oldRows K₀ b₀ localFrames codim size
local notation "Hnorm" => normalChart seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse H
local notation "coef" => coefficient seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs H
local notation "chosenBasis" => materialBasis seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs H

include anchor ci in
theorem read_at_center (i : Marks) (atI : unique (u a)∈(full).domain i) :
    let value (v : X) := ((full).read i (unique (u v))).symm.trans
      ((coef (u v) (inside v) (bad v)).trans
        ((Hnorm).reading (by omega) (u v).val.val (H.inside (inside v)) (bad v)))
    ∀ᶠ v in 𝓝 a,value v=value a := by
  intro value
  let p (v : X) : Par := (u v).val.val
  let k (v : X) := H.germ.mark (p v)
  let mark (v : X) := unique (u v)
  let eq (v : X) := H.records (u v) (inside v)
  let W (v : X) := (chosenBasis (u v) (inside v)).choose
  let B (v : X) := markD H.germ (p v)
  let T := H.germ.read
  let ok (v : X) := H.regular (p v) (inside v)
  let zT := (Module.finBasis ℝ Model).reindex (finCongr (projector_model_dimension n (n-1)))
  let qT := (Module.finBasis ℝ T.ker).reindex (finCongr H.dim)
  have cp : ContinuousAt p a := continuous_subtype_val.continuousAt.comp (continuous_subtype_val.continuousAt.comp ci)
  have cm : ContinuousAt H.germ.mark (p a) := by rw [show p a=p₀ from anchor]; exact H.germ.mark_smooth.continuousAt
  have ck : ContinuousAt k a := cm.comp cp
  have marked : ContinuousAt mark a :=
    ((chartMark_continuous z.oldRows H.basis H.chart.pivot).continuousAt.comp ck).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => (eq v).symm)
  have cd : ContinuousAt B a := by
    have atP : ContinuousAt (markD H.germ) (p a) := by rw [show p a=p₀ from anchor]; exact markD_continuous H.germ
    exact atP.comp cp
  have rows := (heldWindow_reads x D raw z m ρ θ d ds b lo hi ε δ C code pulse H.frame (k a).1
    (H.actual (p a) (inside a))).1
  have hw (j : Fin (2*n-1)) : ContinuousAt (fun v => (W v j : Old x)) a :=
    ((rows j).comp ck.fst).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => (chosenBasis (u v) (inside v)).choose_spec j)
  have stable := read_locally_constant z.oldRows K₀ H.basis b₀ H.chart.pivot localFrames size
    mark k eq W T B ok zT qT a marked ck cd hw i atI
  have identify (v : X) (m₀ : ℤ) : value v m₀=
      chartSignedRead z.oldRows K₀ H.basis b₀ H.chart.pivot localFrames size mark k eq W T B ok zT qT i v m₀ := by
    let posC : 0<codim := by omega
    let pt := (Hnorm).point (p v) (H.inside (inside v)) (bad v)
    let normal := orientation H.coord good₀ H.good codim posC H.dim pt
    let src := ((full).read i (mark v)).symm m₀
    let f₀ := relativeTransport (tangentAtRecord z.oldRows H.basis H.chart.pivot (k v) (mark v) (eq v)).symm
      (equationAtRecord z.oldRows K₀ H.basis H.chart.pivot (k v) (mark v) (eq v) (W v)) src
    let value₀ := determinant T (B v) (ok v) zT qT f₀
    change (normal (normal.symm value₀)).val qT=value₀.val qT
    rw [normal.apply_symm_apply]
  filter_upwards [stable] with v hv
  exact AddEquiv.ext fun m₀ => (identify v m₀).trans ((hv m₀).trans (identify a m₀).symm)

end PhysicalOrientationPatch

#print axioms PhysicalOrientationPatch.read_at_center

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence
