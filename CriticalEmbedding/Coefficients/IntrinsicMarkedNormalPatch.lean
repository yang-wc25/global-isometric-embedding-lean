import CriticalEmbedding.Coefficients.OriginalMarkedNormalPatch
import CriticalEmbedding.Coefficients.PhysicalMarkSectionCoordinates

/-!
# Intrinsic marked determinant on the projected original parameter patch

The tangent coordinate is the differential of the actual normalized
mark chart. Equation coordinates evaluate on the same held basis as
the equations defining the projected submanifold. Their quotient
gives an integral identification with the original relative costalk
at every discriminant point of a common open chart.
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 4800000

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

private local instance intrinsicMarkedNormalCompactAngle : CompactSpace Real.Angle := by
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
local notation "comp₀" => fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code) seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse

local notation "K₀" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := D) (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := pulse)

private local instance oldFinite (y : M) : FiniteDimensional ℝ (Old y) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private abbrev MarkDegree (n : ℕ) := n/20+(n-1-1)
private abbrev NormalDegree (n : ℕ) := n+1-n/20

theorem original_intrinsic_marked_normal_patch (hn : 100≤n)
    (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Disc) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a.val.val i x).toLinearMap.range) :
    ∃ (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (k : Model)
        (G : RegularProjectionGerm (fun v : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
          seed D raw z sf ds b lo hi x pulse
          v.1 fr (Equatorial.normalizedMarkLift basis d₀.pivot v.2)) a.val.val k)
        (O : Set Par) (H : ResidualCoordinates G.residual a.val.val O)
        (dim : Module.finrank ℝ G.read.toLinearMap.ker=NormalDegree n)
        (good : ∀ p∈H.chart.source,p∈{s : Par | ∀ v : Ang, Surjective (comp₀ s v)} ↔ (H.chart p).2≠0)
        (U : Set Par),IsOpen U ∧ a.val.val∈U ∧ U⊆H.chart.source ∧
      ∀ p∈U,
        let v := G.mark p
        let q := Equatorial.chartMark z.oldRows basis d₀.pivot v
        ∃ wb : Module.Basis (Fin (2*n-1)) ℝ (K₀ q.val.1),
          (∀ r : Par,Equatorial.chartEquationEquiv z.oldRows basis d₀.pivot v K₀ wb
            (physicalMarkSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
              seed x D raw z m ρ sf θ d ds lo hi ε δ C pulse r q)=
            markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
              seed D raw z sf ds b lo hi x pulse r fr (Equatorial.normalizedMarkLift basis d₀.pivot v)) ∧
          (∀ t : Marks,(p,t)∈Roots → t=q) ∧
          ∃ inv : Bijective (G.read.comp (markD G p)),
            (∀ h : Par,trueQuotient G.read (markD G p) inv
              ((markD G p).toLinearMap.range.mkQ (parameterD G p h))=fderiv ℝ G.residual p h) ∧
            ∀ point : Locus H,point.val=p →
              ∃ e : Equatorial.markOrientation z.oldRows K₀ (Fin (MarkDegree n)) (Fin (NormalDegree n)) q ≃+
                NormalHomologyCostalk.costalk {s : Par | ∀ v : Ang, Surjective (comp₀ s v)} point.val (NormalDegree n),
                let bZ := (Module.finBasis ℝ Model).reindex (finCongr (Equatorial.projector_model_dimension n (n-1)))
                let bR := (Module.finBasis ℝ G.read.toLinearMap.ker).reindex (finCongr dim)
                ∀ z₀,NormalOrientationClass.positiveClassIso (c := NormalDegree n) (by change 0<n+1-n/20; omega) bR
                    (trivialization H {s : Par | ∀ v : Ang, Surjective (comp₀ s v)} good point (NormalDegree n) (e z₀))=
                  determinant G.read (markD G p) inv bZ bR
                    (Equatorial.chartDeterminant z.oldRows basis d₀.pivot v K₀ wb z₀) := by
  -- Keep the motive independent of the frame certificate. Only the frame
  -- and the open chart are needed from the two long conjunctions.
  refine Exists.elim (original_discriminant_projector_with_frame
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse
    hn hiRef κ frames hf hs a rank) ?_
  intro basis hb
  refine Exists.elim hb ?_
  intro d₀ hd₀
  refine Exists.elim hd₀ ?_
  intro fr hfr
  refine Exists.elim hfr ?_
  intro k hk
  refine Exists.elim hk ?_
  intro G hgerm
  refine Exists.elim hgerm.1 ?_
  intro W frame
  have wOpen := frame.1
  have wAt := frame.2.1
  have wKer := frame.2.2.2
  have dim := hgerm.2.2.2.1
  refine Exists.elim hgerm.2.2.2.2.2.2 ?_
  intro O chart
  have op := chart.1
  have has := chart.2.1
  have smooth := chart.2.2.2.1
  have uniform := chart.2.2.2.2
  refine Nonempty.elim (residualCoordinates G.residual a.val.val O op has smooth G.residual_at (uniform _ has).1) ?_
  intro H
  refine Exists.elim (local_normal_quotient G H) ?_
  intro U patchU
  have openU := patchU.1
  have atU := patchU.2.1
  have subU := patchU.2.2.1
  have alpha := patchU.2.2.2
  let foot (p : Par) : Host := ((extChartAt Iₘ x x,(G.mark p).1,pulse.val) : Host)
  have cont : ContinuousAt foot a.val.val := continuousAt_const.prodMk (G.mark_smooth.continuousAt.fst.prodMk continuousAt_const)
  have inW : foot a.val.val ∈ W := by
    change (extChartAt Iₘ x x,(G.mark a.val.val).1,pulse.val) ∈ W
    rw [G.mark_at]
    exact wAt
  have nearFoot : ∀ᶠ p in 𝓝 a.val.val, foot p ∈ W :=
    cont.preimage_mem_nhds (wOpen.mem_nhds inW)
  refine Exists.elim (mem_nhds_iff.mp nearFoot) ?_
  intro V patchV
  have subV := patchV.1
  have openV := patchV.2.1
  have atV := patchV.2.2
  have good (p) (hp : p∈H.chart.source) : p∈{s : Par | ∀ v : Ang, Surjective (comp₀ s v)} ↔ (H.chart p).2≠0 := by
    change (∀ v : Ang, Surjective (comp₀ p v)) ↔ (H.chart p).2 ≠ 0
    rw [H.normal_coordinate]
    simpa only [not_exists,not_not] using not_congr (uniform p (H.source_le hp)).2.2.1
  refine ⟨basis,d₀,fr,k,G,O,H,dim,good,U∩V,openU.inter openV,⟨atU,atV⟩,fun _ h => subU h.1,?_⟩
  intro p hp v q
  let ind := (wKer (foot p) (subV hp.2)).1
  let sp := (wKer (foot p) (subV hp.2)).2
  let wb := physicalHeldBasis (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      x D raw z m ρ θ d ds b lo hi ε δ C pulse hf hs fr v.1 ind sp
  refine Exists.elim (alpha p hp.1) ?_
  intro inv hinv
  have deriv := hinv.1
  refine ⟨wb,fun r => original_marked_section_coordinates (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
      hf hs fr basis d₀.pivot v ind sp r,(uniform p (H.source_le (subU hp.1))).2.2.2,inv,deriv,?_⟩
  intro point _
  have posC : 0<NormalDegree n := by change 0<n+1-n/20; omega
  let bZ := (Module.finBasis ℝ Model).reindex (finCongr (Equatorial.projector_model_dimension n (n-1)))
  let bR := (Module.finBasis ℝ G.read.toLinearMap.ker).reindex (finCongr dim)
  let orient := Equatorial.chartDeterminant (ι := Fin (MarkDegree n)) (κ := Fin (NormalDegree n))
    z.oldRows basis d₀.pivot v K₀ wb
  let N := determinant G.read (markD G p) inv bZ bR
  let O₀ := NormalOrientationClass.positiveClassIso posC bR
  let C₀ := trivialization H {s : Par | ∀ v : Ang, Surjective (comp₀ s v)} good point (NormalDegree n)
  refine ⟨orient.trans (N.trans (O₀.symm.trans C₀.symm)),?_⟩
  intro bZ' bR' z₀
  change O₀ (C₀ (C₀.symm (O₀.symm (N (orient z₀)))))=N (orient z₀)
  rw [C₀.apply_symm_apply,O₀.apply_symm_apply]

#print axioms original_intrinsic_marked_normal_patch

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence
