import CriticalEmbedding.Coefficients.ResidualOrientationCover
import CriticalEmbedding.Coefficients.DiscriminantOrientationCostalk

/-!
# The orientation double cover on the original regular discriminant

A single parameter ball works for all slow points and all pulses. Its
radius comes from the actual rank-three reference deformation. At each
point of the regular discriminant the normal equations in the original
coefficient parameters produce the charts on its primitive-generator
cover. The deck transformation negates the actual local integral class.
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

variable (x : M) (pulse : Icc lo hi)
local notation "Root" => fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
local notation "Model" => Equatorial.ProjectorModel n (n-1)

local notation "Marks" => Equatorial.ProjectiveMark (E := Nrm x) z.oldRows
local notation "Roots" => rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
local notation "Reg" => Regular seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
local notation "Disc" => discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
local notation "unique" => uniqueMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse


open IntegralOrientationCover NormalHomologyCostalk

local notation "compression" => fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse
local notation "good" => ({u : Par | ∀ v : Ang,Surjective (compression u v)} : Set Par)

def diskDiscriminant (r : ℝ) := {u : Disc // u.val.val∈Metric.ball (0:Par) r}

local notation "Base" => diskDiscriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse

def diskParameter (r : ℝ) (u : Base r) : Par := u.val.val.val

local notation "param" => diskParameter seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse

theorem diskParameter_continuous (r : ℝ) : Continuous (param r) :=
  continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem diskParameter_bad (r : ℝ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (u : Base r) : param r u∉good := fun h =>
  (not_mem_discriminant_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs u.val.val).mpr h u.val.property

theorem disk_residual_charts (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (r : ℝ) (rank : ∀ a∈Metric.ball (0:Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (u : Base r) : Nonempty (ResidualOrientationCover.Chart Frm Model good (param r u) (n+1-n/20)) := by
  obtain ⟨basis,d₀,mark,read,F,O,H,dim,_,_,_,_,_,uniform,_⟩ :=
    original_discriminant_normal_slice seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse hn hiRef
      κ frames hf hs u.val (rank _ u.property)
  refine ⟨⟨read,F,O,H,dim,?_⟩⟩
  intro p hp
  change (∀ v : Ang,Surjective (compression p v)) ↔ (H.chart p).2≠0
  simpa only [not_exists,not_not] using not_congr (uniform p hp).1

/-- In the same coefficient ball, the local charts and the topology of
the actual two-sheeted cover are supplied at every slow material point
and every original pulse. The regular discriminant inside the ball may
be empty. -/
theorem original_orientation_cover (hn : 100≤n)
    (smoothRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε)) :
    ∃ r : ℝ,0<r ∧ ∀ (x : M) (pulse : Icc lo hi),
      let compression' := fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse
      let G : Set Par := {u | ∀ v : Ang,Surjective (compression' u v)}
      let B := diskDiscriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
      let π₀ := diskParameter seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
      let c := n+1-n/20
      ∃ (charts : ∀ u : B,ResidualOrientationCover.Chart Frm Model G (π₀ u) c)
        (T : Atlas (ι := B) (fun u => costalk G (π₀ u) c)),
        (∀ i,T.domain i=π₀ ⁻¹' (charts i).coordinates.chart.source) ∧
        IsCoveringMap T.proj ∧
        (∀ u : B,Nonempty ({v : T.Total // T.proj v=u} ≃ Primitive (costalk G (π₀ u) c))) ∧
        (∀ u : B,Nonempty ({v : T.Total // T.proj v=u} ≃ Bool)) ∧
        (∀ v : T.Total,T.involution (T.involution v)=v ∧ T.involution v≠v ∧
          (T.primitive (T.involution v)).val= -(T.primitive v).val) ∧
        ∀ (i : B) (v : T.Total) (inside : π₀ v.proj∈(charts i).coordinates.chart.source),
          (T.core.localTriv i v).2.val=(charts i).reading (by dsimp [c]; omega) (π₀ v.proj) inside
            (diskParameter_bad seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r hf hs v.proj) (T.primitive v).val := by
  obtain ⟨r,positive,rank⟩ := seed.rank_neighborhood smoothRef hiRef
  refine ⟨r,positive,?_⟩
  intro x pulse compr G B π₀ c
  let charts (u : B) : ResidualOrientationCover.Chart Frm Model G (π₀ u) c :=
    (disk_residual_charts seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse hn (hiRef x) κ frames hf hs
      r (fun a ha i => rank a (Metric.ball_subset_closedBall ha) i x) u).some
  let bad := diskParameter_bad seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r hf hs
  let cont := diskParameter_continuous seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
  have posC : 0<c := by change 0<n+1-n/20; omega
  let T := ResidualOrientationCover.atlas π₀ cont bad posC charts
  exact ⟨charts,T,fun _ => rfl,T.isCoveringMap,fun q => ⟨T.fiberEquiv q⟩,fun q => ⟨T.twoPointFiber q⟩,
    fun v => ⟨T.deck_square v,T.deck_free v,T.deck_primitive v⟩,
    fun i v inside => ResidualOrientationCover.chart_generator π₀ cont bad posC charts i v inside⟩

#print axioms disk_residual_charts
#print axioms original_orientation_cover

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence
