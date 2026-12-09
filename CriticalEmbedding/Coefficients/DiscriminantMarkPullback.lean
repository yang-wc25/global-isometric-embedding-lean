import CriticalEmbedding.Coefficients.PhysicalOrientationContinuity

/-!
# The generator cover on the original regular discriminant is the mark pullback

For the fixed material point and pulse, choose a residual chart at
each point of the regular discriminant. The map between true integral
fibers agrees on overlaps of these independently chosen charts.
Its chart readings give the homeomorphism from the actual topological
fiber product with the full marked orientation cover. This works with
one positive rank-three radius at all slow points and pulses.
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

private local instance discriminantMarkPullbackCompactAngle : CompactSpace Real.Angle := by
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
local notation "rows" r:max fr:max lift:max => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
  seed D raw z sf ds b lo hi x pulse r fr lift
local notation "hold₀" => originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K₀" => (fun ω : AngularPolynomial.Torus (n/20) =>
  LinearMap.ker (ContinuousLinearMap.toLinearMap (hold₀ (x,ω,pulse))))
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

open IntegralOrientationCover

local notation "baseR" r:max => diskDiscriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
local notation "param" r:max => diskParameter seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
local notation "chartOf" => PhysicalOrientationPatch.normalChart seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
local notation "coef" => PhysicalOrientationPatch.coefficient seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs
local notation "overlap" => PhysicalOrientationPatch.overlap seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs
local notation "stableAt" => PhysicalOrientationPatch.read_at_center seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs

def diskMark (r : ℝ) (u : baseR r) : Marks := unique u.val

local notation "μ" r:max => diskMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r

theorem diskMark_continuous (η : ℝ) (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε η)
    (r : ℝ) : Continuous (μ r) :=
  (uniqueMark_continuous (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse η frames).comp continuous_subtype_val

variable (r : ℝ) (patch : ∀ u : baseR r,Patch (param r u))
local notation "bad" => diskParameter_bad seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r hf hs
local notation "paramCont" => diskParameter_continuous seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
local notation "chart" => fun u : baseR r => chartOf (patch u)
local notation "normal" => ResidualOrientationCover.atlas (param r) paramCont bad (show 0<codim by omega) chart

def costalkOfMark (u : baseR r) : markOrientation z.oldRows K₀ (Fin markDim) (Fin codim) (μ r u) ≃+
    costalk good₀ (param r u) codim :=
  coef (patch u) u.val (patch u).contains (bad u)

local notation "fiberMap" => costalkOfMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs r patch

theorem costalkOfMark_in_patch (i u : baseR r) (inside : param r u∈(patch i).domain) :
    fiberMap u=coef (patch i) u.val inside (bad u) :=
  overlap (patch u) (patch i) u.val (patch u).contains inside (bad u)

variable (b₀ : Module.Basis (Fin (n-1)) ℝ (Nrm x))
  (localFrames : ∀ m₀ : Marks,HeldFrameAt z.oldRows K₀ m₀ (2*n-1))
  (size : markDim+codim=2*n-1) (cm : Continuous (μ r))
local notation "full" => markOrientationAtlas z.oldRows K₀ b₀ localFrames codim size

theorem costalkOfMark_compatible : Atlas.Compatible ((full).pulled (μ r) cm) normal fiberMap := by
  intro a
  let H := patch a
  let i := (full).atPoint (μ r a)
  have atI : μ r a∈(full).domain i := (full).contains _
  refine ⟨i,a,atI,(patch a).coord.center,?_⟩
  let clip (v : baseR r) := if (param r v)∈H.domain then v else a
  have inside (v : baseR r) : param r (clip v)∈H.domain := by
    by_cases h : param r v∈H.domain
    · simp only [clip,if_pos h]; exact h
    · simp only [clip,if_neg h]; exact H.contains
  have near : ∀ᶠ v in 𝓝 a,param r v∈H.domain := (paramCont).continuousAt.preimage_mem_nhds (H.opens.mem_nhds H.contains)
  have same : clip =ᶠ[𝓝 a] id := near.mono fun v hv => if_pos hv
  have clipAt : clip a=a := if_pos H.contains
  let read (v : baseR r) : ℤ ≃+ ℤ := ((full).read i (μ r (clip v))).symm.trans
    ((coef H (clip v).val (inside v) (bad (clip v))).trans
      ((chartOf H).reading (by omega) (param r (clip v)) (H.inside (inside v)) (bad (clip v))))
  have stable : ∀ᶠ v in 𝓝 a,read v=read a :=
    stableAt H (fun v => (clip v).val) a (congrArg (param r) clipAt) inside
      (fun v => bad (clip v)) (continuous_subtype_val.continuousAt.comp (continuousAt_id.congr_of_eventuallyEq same))
      b₀ localFrames size i (by rw [show (clip a).val=a.val from congrArg Subtype.val clipAt]; exact atI)
  have localRead (v : baseR r) (hv : param r v∈H.domain) :
      Atlas.comparisonRead ((full).pulled (μ r) cm) normal fiberMap i a v=read v := by
    change ((full).read i (μ r v)).symm.trans ((fiberMap v).trans
      (ResidualOrientationCover.read (param r) bad (by omega) chart a v))=_
    rw [ResidualOrientationCover.read_on (param r) bad _ chart a v (H.inside hv),
      costalkOfMark_in_patch seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs r patch a v hv]
    simp only [read,clip,if_pos hv,H]
  filter_upwards [near,stable] with v hv eqv
  exact (localRead v hv).trans (eqv.trans (localRead a H.contains).symm)

section Original

local notation "markAtlas" hn:max hiRef:max η:max frames:max => NativeOptionalFramesOn.mark_orientation_atlas (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) x D raw z m ρ sf θ d ds b g ε δ C pulse hn hiRef η frames hf hs

/-- The source is the fiber product with the orientation cover on all
marks, taken along the continuous unique-mark map after restriction to
the regular locus. The target is the true integral costalk cover. -/
theorem disk_mark_cover (hn : 100≤n) (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε η) :
    let S := markAtlas hn hiRef η frames
    let cM := diskMark_continuous seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse η frames r
    let B := baseR r
    ∃ e : Atlas.PullbackTotal S (μ r) ≃ₜ (normal).Total,
      (∀ u,(normal).proj (e u)=u.val.1) ∧
      (∀ u,e (Atlas.pullbackNeg S (μ r) u)=(normal).deck (e u)) ∧
      ∀ u, (⟨(normal).proj (e u),((normal).primitive (e u)).val⟩ : Σ b : B,costalk good₀ (param r b) codim)=
        ⟨u.val.1,fiberMap u.val.1 ((S.pulled (μ r) cM).primitive (Atlas.baseChangeInverse S (μ r) cM u)).val⟩ := by
  intro S cM B
  let bN := Module.finBasisOfFinrankEq ℝ (Nrm x) (referenceHorizontalNormal_finrank (I := Iₘ) f
    (by simp [CriticalEmbedding.E]) x hiRef)
  let localF := fun p => (NativeOptionalFramesOn.held_mark_frame (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) x D raw z m ρ sf θ d ds b g ε δ C pulse
    hiRef η frames hf hs p).some
  have valid : Atlas.Compatible (S.pulled (μ r) cM) normal fiberMap :=
    costalkOfMark_compatible seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs r patch bN localF (by omega) cM
  let cH := Atlas.comparisonHomeomorph (S.pulled (μ r) cM) normal fiberMap valid
  let pH := Atlas.pullbackHomeomorph S (μ r) cM
  refine ⟨pH.symm.trans cH,fun u => rfl,?_,?_⟩
  · intro u
    exact Atlas.comparison_deck (S.pulled (μ r) cM) normal fiberMap (pH.symm u)
  · intro u
    exact congrArg (fun a : costalk good₀ (param r u.val.1) codim => Sigma.mk u.val.1 a)
      (Atlas.comparison_sheet (S.pulled (μ r) cM) normal fiberMap (pH.symm u))

/-- A single original coefficient radius supplies the cover comparison
at every material point and every pulse of the given interval. -/
theorem original_discriminant_mark_pullback (hn : 100≤n)
    (smoothRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε η) :
    ∃ r : ℝ,0<r ∧ ∀ (x : M) (pulse : Icc lo hi),
      let B := diskDiscriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
      let p₀ := diskParameter seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
      let k := diskMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
      let G := ({p : Par | ∀ v : Ang, Surjective
        (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
           seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)} : Set Par)
      let S := NativeOptionalFramesOn.mark_orientation_atlas (n := n) (M := M) (pos := pos) (Nmin := Nmin)
         (f := f) (lo := lo) (hi := hi) (code := code) x D raw z m ρ sf θ d ds b g ε δ C pulse
        hn (hiRef x) η frames hf hs
      ∃ (patch : ∀ u : B,PhysicalOrientationPatch seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse (p₀ u))
        (N : Atlas (ι := B) (fun u => costalk G (p₀ u) codim)) (e : Atlas.PullbackTotal S k ≃ₜ N.Total),
        IsCoveringMap N.proj ∧ (∀ u,N.proj (e u)=u.val.1) ∧
        (∀ u,e (Atlas.pullbackNeg S k u)=N.deck (e u)) ∧
        ∀ (i : B) (v : N.Total) (hsource : p₀ v.proj∈(patch i).coord.chart.source),
          (N.core.localTriv i v).2.val=
            (PhysicalOrientationPatch.normalChart seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse (patch i)).reading
              (by omega) (p₀ v.proj) hsource
              (diskParameter_bad seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r hf hs v.proj) (N.primitive v).val := by
  obtain ⟨r,hr,rank⟩ := seed.rank_neighborhood smoothRef hiRef
  refine ⟨r,hr,?_⟩
  intro x pulse B p₀ k G S
  let patch (u : B) := (physical_orientation_patches seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse hf hs
    hn (hiRef x) η frames u.val (fun i => rank _ (Metric.ball_subset_closedBall u.property) i x)).some
  let charts (u : B) := PhysicalOrientationPatch.normalChart seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse (patch u)
  let bad₀ := diskParameter_bad seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r hf hs
  let cont₀ := diskParameter_continuous seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r
  let N := ResidualOrientationCover.atlas p₀ cont₀ bad₀ (show 0<codim by omega) charts
  obtain ⟨e,hp,hd,_⟩ := disk_mark_cover seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse hf hs r patch
    hn (hiRef x) η frames
  exact ⟨patch,N,e,N.isCoveringMap,hp,hd,fun i v h => ResidualOrientationCover.chart_generator p₀ cont₀ bad₀
    _ charts i v h⟩

end Original

#print axioms costalkOfMark_in_patch
#print axioms costalkOfMark_compatible
#print axioms disk_mark_cover
#print axioms original_discriminant_mark_pullback

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence
