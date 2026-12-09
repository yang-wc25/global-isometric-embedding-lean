import CriticalEmbedding.Coefficients.PhysicalMarkedDeterminant
import CriticalEmbedding.Coefficients.DiscriminantGeneratorCover

/-!
# Compatible physical charts for the normal orientation of the discriminant

The charts below retain their original projective frame, true stress
rows, output reading, and projected submanifold. All the required
first derivative formulas hold on the indicated open neighborhood.
Their values at a common discriminant point define one integral
costalk comparison, even when their centers are distinct.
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

private local instance physicalOrientationPatchesCompactAngle : CompactSpace Real.Angle := by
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

structure PhysicalOrientationPatch (center : Par) where
  basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)
  chart : ProjectorChartIndex n (n-1) (Nrm x)
  frame : Frame
  k : Model
  germ : RegularProjectionGerm (fun v : Par×Model => rows (Prod.fst v) frame (normalizedMarkLift basis chart.pivot (Prod.snd v))) center k
  environment : Set Par
  coord : ResidualCoordinates germ.residual center environment
  dim : Module.finrank ℝ germ.read.ker=codim
  good : ∀ p∈coord.chart.source,p∈good₀ ↔ (coord.chart p).2≠0
  domain : Set Par
  opens : IsOpen domain
  contains : center∈domain
  inside : domain⊆coord.chart.source
  markInside : ∀ p∈domain,germ.mark p∈(originalProjectorChart z.oldRows basis chart).source
  records : ∀ (u : Disc),u.val.val∈domain → chartMark z.oldRows basis chart.pivot (germ.mark u.val.val)=unique u
  actual : ∀ p∈domain,win frame (germ.mark p).1
  smooth : ∀ p∈domain,DifferentiableAt ℝ
    (fun v : Par×Model => rows (Prod.fst v) frame (normalizedMarkLift basis chart.pivot (Prod.snd v))) (p,germ.mark p)
  equation : ∀ p∈domain,(germ.residual p).val=rows p frame (normalizedMarkLift basis chart.pivot (germ.mark p))
  regular : ∀ p∈domain,Bijective (germ.read.comp (markD germ p))
  quotient : ∀ p (hp : p∈domain) (v : Par),trueQuotient germ.read (markD germ p) (regular p hp)
    ((markD germ p).toLinearMap.range.mkQ (parameterD germ p v))=fderiv ℝ germ.residual p v

local notation "Patch" => PhysicalOrientationPatch seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))

include hf hs in
theorem physical_orientation_patches (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε η)
    (a : Disc) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a.val.val i x).toLinearMap.range) :
    Nonempty (Patch a.val.val) := by
  obtain ⟨basis,d₀,fr,k,G,⟨W,wOpen,wAt,rowsSm,rowsKer⟩,_,_,dim,near,_,O,op,has,_,resSm,uniform⟩ :=
    original_discriminant_projector_with_frame (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
      (code := code) seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse
      hn hiRef η frames hf hs a rank
  obtain ⟨H⟩ := residualCoordinates G.residual a.val.val O op has resSm G.residual_at (uniform _ has).1
  have good (p) (hp : p∈H.chart.source) : p∈good₀ ↔ (H.chart p).2≠0 := by
    rw [H.normal_coordinate]
    simpa only [not_exists,not_not] using not_congr (uniform p (H.source_le hp)).2.2.1
  let S (v : Par×Model) := rows (Prod.fst v) fr (normalizedMarkLift basis d₀.pivot (Prod.snd v))
  let graph (p : Par) := (p,G.mark p)
  have ct : ContinuousAt graph a.val.val := continuousAt_id.prodMk G.mark_smooth.continuousAt
  have cs : ContDiffAt ℝ ∞ S (graph a.val.val) := by
    change ContDiffAt ℝ ∞ S (a.val.val,G.mark a.val.val)
    rw [G.mark_at]
    exact G.section_smooth
  have sNear := ct ((cs.of_le (m := 1) (by simp)).eventually (by simp))
  let foot (p : Par) : Host := host₀ (G.mark p).1
  have cont : ContinuousAt foot a.val.val := continuousAt_const.prodMk (G.mark_smooth.continuousAt.fst.prodMk continuousAt_const)
  have wn := cont.preimage_mem_nhds (wOpen.mem_nhds (show foot a.val.val∈W by
    change (host₀ (G.mark a.val.val).1)∈W; rwa [G.mark_at]))
  have all := (H.chart.open_source.mem_nhds H.center).and
    (near.and (wn.and (sNear.and (G.equation_on_graph.and (derivatives_near G)))))
  obtain ⟨U,into,opened,inU⟩ := mem_nhds_iff.mp all
  let inv (p : Par) (hp : p∈U) := (into hp).2.2.2.2.2.choose
  refine ⟨⟨basis,d₀,fr,k,G,O,H,dim,good,U,opened,inU,fun _ h => (into h).1,
    fun _ h => (into h).2.1.1,?_,?_,?_,?_,inv,?_⟩⟩
  · intro u hu
    exact ((into hu).2.1.2.2 (unique u)
      (uniqueMark_graph (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse u)).symm
  · intro p hp
    exact ⟨W,wOpen,(into hp).2.2.1,rowsSm,rowsKer⟩
  · intro p hp
    exact (into hp).2.2.2.1.differentiableAt (by simp)
  · intro p hp
    exact (into hp).2.2.2.2.1
  · intro p hp
    exact (into hp).2.2.2.2.2.choose_spec

namespace PhysicalOrientationPatch

variable {center center' : Par} (H : Patch center)

def normalChart : ResidualOrientationCover.Chart Frm Model good₀ center codim :=
  ⟨H.germ.read,H.germ.residual,H.environment,H.coord,H.dim,H.good⟩

include hf hs in
theorem materialBasis (u : Disc) (pu : u.val.val∈H.domain) :
    ∃ B : Module.Basis (Fin (2*n-1)) ℝ (K₀ (unique u).val.1),
      ∀ i,(B i : Old x)=atRow H.frame (H.germ.mark u.val.val).1 i := by
  let α := (H.germ.mark u.val.val).1
  obtain ⟨W,_,atW,_,ker⟩ := H.actual _ pu
  exact physical_basis_at_record (f := f) x D raw z m ρ θ d ds b lo hi ε δ C code pulse hf hs H.frame H.basis H.chart.pivot
    (H.germ.mark u.val.val) (unique u) (H.records u pu) (ker (host₀ α) atW).1 (ker (host₀ α) atW).2

def coefficient (u : Disc) (pu : u.val.val∈H.domain) (bad : u.val.val∉good₀) :
    markOrientation z.oldRows K₀ (Fin markDim) (Fin codim) (unique u) ≃+ costalk good₀ u.val.val codim :=
  let p := u.val.val
  let B := (H.materialBasis seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs u pu).choose
  let t := tangentAtRecord z.oldRows H.basis H.chart.pivot (H.germ.mark p) (unique u) (H.records u pu)
  let e := equationAtRecord z.oldRows K₀ H.basis H.chart.pivot (H.germ.mark p) (unique u) (H.records u pu) B
  let bZ := (Module.finBasis ℝ Model).reindex (finCongr (projector_model_dimension n (n-1)))
  let bQ := (Module.finBasis ℝ H.germ.read.ker).reindex (finCongr H.dim)
  let cH : ResidualOrientationCover.Chart Frm Model good₀ center codim :=
    ⟨H.germ.read,H.germ.residual,H.environment,H.coord,H.dim,H.good⟩
  (relativeTransport t.symm e).trans
    ((determinant H.germ.read (markD H.germ p) (H.regular p pu) bZ bQ).trans
      (orientation H.coord good₀ H.good codim (by omega) H.dim (cH.point p (H.inside pu) bad)).symm)

theorem overlap (J : Patch center') (u : Disc) (hu : u.val.val∈H.domain) (ju : u.val.val∈J.domain)
    (bad : u.val.val∉good₀) :
    coefficient seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs H u hu bad=
      coefficient seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs J u ju bad := by
  let p := u.val.val
  let Hm := materialBasis seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs H u hu
  let Jm := materialBasis seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs J u ju
  let b₁ := Hm.choose
  let b₂ := Jm.choose
  let ch : ResidualOrientationCover.Chart Frm Model good₀ center codim :=
    ⟨H.germ.read,H.germ.residual,H.environment,H.coord,H.dim,H.good⟩
  let cj : ResidualOrientationCover.Chart Frm Model good₀ center' codim :=
    ⟨J.germ.read,J.germ.residual,J.environment,J.coord,J.dim,J.good⟩
  let q : DiscriminantOrientationTransitions.Common H.coord J.coord :=
    ⟨p,(ch.point p (H.inside hu) bad).property,(cj.point p (J.inside ju) bad).property⟩
  have hz : H.germ.residual p=0 :=
    (H.coord.normal_coordinate p).symm.trans (ch.point p (H.inside hu) bad).property.2
  have zero := (H.equation p hu).symm.trans (congrArg Subtype.val hz)
  obtain ⟨t,d₀,par,dirs,integral⟩ :=
    physical_determinant_change seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse hf hs
      H.basis J.basis H.chart.pivot J.chart H.frame J.frame (l := markDim) (c := codim) p
      (H.germ.mark p) (J.germ.mark p) (unique u) (H.records u hu) (J.records u ju) (J.markInside p ju)
      (H.actual p hu) (J.actual p ju) b₁ b₂ Hm.choose_spec Jm.choose_spec (H.smooth p hu) (J.smooth p ju) zero
  let bZ := (Module.finBasis ℝ Model).reindex (finCongr (projector_model_dimension n (n-1)))
  let r₁ := (Module.finBasis ℝ H.germ.read.ker).reindex (finCongr H.dim)
  let r₂ := (Module.finBasis ℝ J.germ.read.ker).reindex (finCongr J.dim)
  apply AddEquiv.ext
  intro f₀
  let f₁ := relativeTransport
    (tangentAtRecord z.oldRows H.basis H.chart.pivot (H.germ.mark p) (unique u) (H.records u hu)).symm
    (equationAtRecord z.oldRows K₀ H.basis H.chart.pivot (H.germ.mark p) (unique u) (H.records u hu) b₁) f₀
  have eqn := marked_costalk_same good₀ H.germ.read (markD H.germ p) (H.regular p hu)
    J.germ.read (markD J.germ p) (J.regular p ju) t d₀ dirs H.coord J.coord H.good J.good q
    (parameterD H.germ p) (parameterD J.germ p) par (H.quotient p hu) (J.quotient p ju)
    (by dsimp; omega) H.dim J.dim bZ bZ r₁ r₂ f₁
  rw [show relativeTransport t.toLinearEquiv d₀.toLinearEquiv f₁=_ from integral f₀] at eqn
  exact eqn

end PhysicalOrientationPatch

#print axioms physical_orientation_patches
#print axioms PhysicalOrientationPatch.overlap

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence
