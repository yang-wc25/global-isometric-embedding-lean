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


private theorem intrinsicNormalDegree_pos (r : ℕ) : 0 < NormalDegree r := by
  change 0 < r+1-r/20
  omega

section ProjectionFamily

variable {P Z Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {S : P×Z → Y} {a : P} {u : Z} (G : RegularProjectionGerm S a u)

/-- For any given orientation coordinates, use the quotient of this
very derivative, followed by the two inverse integral identifications. -/
private theorem intrinsicComparison {O A : Set P} (H : ResidualCoordinates G.residual a O)
    (good : ∀ p∈H.chart.source,p∈A ↔ (H.chart p).2≠0)
    {j c : ℕ} (posC : 0<c) (bZ : Module.Basis (Fin j) ℝ Z)
    (bR : Module.Basis (Fin c) ℝ G.read.toLinearMap.ker)
    (p : P) (inv : Bijective (G.read.comp (markD G p))) (point : Locus H)
    {L : Type} [Add L] (orient : L ≃+ RelativeLattice (Fin j) (Fin c) Z Y) :
    ∃ e : L ≃+ NormalHomologyCostalk.costalk A point.val c,
      ∀ z₀, NormalOrientationClass.positiveClassIso posC bR
        (trivialization H A good point c (e z₀)) =
        determinant G.read (markD G p) inv bZ bR (orient z₀) := by
  let N := determinant G.read (markD G p) inv bZ bR
  let R := NormalOrientationClass.positiveClassIso posC bR
  let T := trivialization H A good point c
  refine ⟨orient.trans (N.trans (R.symm.trans T.symm)),?_⟩
  intro z₀
  change R (T (T.symm (R.symm (N (orient z₀))))) = N (orient z₀)
  rw [T.apply_symm_apply,R.apply_symm_apply]

/-- Shrink once where both the frames and the quotient derivative
exist. The same frame supplies the section law and the determinant. -/
private theorem intrinsicProjectionFamily (O A : Set P) (op : IsOpen O) (has : a∈O)
    (sm : ContDiffOn ℝ ∞ G.residual O)
    (detect : ∀ p∈O,p∈A ↔ G.residual p≠0)
    (roots : P → Z → Prop) (identified : ∀ p∈O,roots p (G.mark p))
    (j c : ℕ) (posC : 0<c) (bZ : Module.Basis (Fin j) ℝ Z)
    (rankC : Module.finrank ℝ G.read.toLinearMap.ker=c)
    (B : Z → Type) (law : ∀ v, B v → Prop)
    (available : ∀ᶠ v in 𝓝 u,∃ wb : B v,law v wb)
    (L : Z → Type) [addL : ∀ v, Add (L v)]
    (orient : ∀ v, B v → (L v ≃+ RelativeLattice (Fin j) (Fin c) Z Y)) :
    ∃ (H : ResidualCoordinates G.residual a O)
      (dim : Module.finrank ℝ G.read.toLinearMap.ker=c)
      (good : ∀ p∈H.chart.source,p∈A ↔ (H.chart p).2≠0)
      (U : Set P),IsOpen U ∧ a∈U ∧ U⊆H.chart.source ∧
      ∀ p∈U,
        let v := G.mark p
        ∃ wb : B v,law v wb ∧ roots p v ∧
          ∃ inv : Bijective (G.read.comp (markD G p)),
            (∀ h : P,trueQuotient G.read (markD G p) inv
              ((markD G p).toLinearMap.range.mkQ (parameterD G p h))=fderiv ℝ G.residual p h) ∧
            ∀ point : Locus H,point.val=p →
              ∃ e : L v ≃+ NormalHomologyCostalk.costalk A point.val c,
                let bR := (Module.finBasis ℝ G.read.toLinearMap.ker).reindex (finCongr dim)
                ∀ z₀,NormalOrientationClass.positiveClassIso posC bR
                    (trivialization H A good point c (e z₀))=
                  determinant G.read (markD G p) inv bZ bR (orient v wb z₀) := by
  obtain ⟨H⟩ := residualCoordinates G.residual a O op has sm G.residual_at G.residual_onto
  have good (p) (hp : p∈H.chart.source) : p∈A ↔ (H.chart p).2≠0 := by
    rw [H.normal_coordinate]
    exact detect p (H.source_le hp)
  have tend := G.mark_smooth.continuousAt.tendsto
  rw [G.mark_at] at tend
  obtain ⟨V,inside,opened,centerV⟩ :=
    mem_nhds_iff.mp ((tend.eventually available).and (derivatives_near G))
  refine ⟨H,rankC,good,V∩H.chart.source,opened.inter H.chart.open_source,
    ⟨centerV,H.center⟩,inter_subset_right,?_⟩
  intro p hp v
  obtain ⟨wb,eq⟩ := (inside hp.1).1
  obtain ⟨inv,deriv⟩ := (inside hp.1).2
  refine ⟨wb,eq,identified p (H.source_le hp.2),inv,deriv,?_⟩
  intro point _
  exact intrinsicComparison G (A := A) H good posC bZ
    ((Module.finBasis ℝ G.read.toLinearMap.ker).reindex (finCongr rankC))
    p inv point (orient v wb)

end ProjectionFamily

private theorem intrinsicFramesNear
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (k : Model)
    (frame : (∃ U : Set Host,IsOpen U ∧ (extChartAt Iₘ x x,k.1,pulse.val)∈U ∧
        (∀ t,ContDiffOn ℝ ∞ (fr t) U) ∧ ∀ y∈U,LinearIndependent ℝ (fun t => fr t y) ∧
          Submodule.span ℝ (range fun t => fr t y)=(nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (code := code) b x D raw z m ρ θ d ds δ C ε y).toLinearMap.ker)) :
    ∀ᶠ v in 𝓝 k,
        let q := Equatorial.chartMark z.oldRows basis d₀.pivot v
        ∃ wb : Module.Basis (Fin (2*n-1)) ℝ (K₀ q.val.1),
          (∀ r : Par,Equatorial.chartEquationEquiv z.oldRows basis d₀.pivot v K₀ wb
            (physicalMarkSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
              seed x D raw z m ρ sf θ d ds lo hi ε δ C pulse r q)=
            markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
              seed D raw z sf ds b lo hi x pulse r fr (Equatorial.normalizedMarkLift basis d₀.pivot v)) := by
  refine Exists.elim frame ?_
  intro W hW
  have wOpen := hW.1
  have wAt := hW.2.1
  have wKer := hW.2.2.2
  let foot (v : Model) : Host := (extChartAt Iₘ x x,v.1,pulse.val)
  have cont : ContinuousAt foot k :=
    continuousAt_const.prodMk (continuousAt_fst.prodMk continuousAt_const)
  have valid : ∀ᶠ v in 𝓝 k, foot v ∈ W := cont.preimage_mem_nhds (wOpen.mem_nhds wAt)
  filter_upwards [valid] with v hv
  let ind := (wKer (foot v) hv).1
  let sp := (wKer (foot v) hv).2
  let wb := physicalHeldBasis (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    x D raw z m ρ θ d ds b lo hi ε δ C pulse hf hs fr v.1 ind sp
  exact ⟨wb,fun r => original_marked_section_coordinates (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (f := f) (code := code) seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse
    hf hs fr basis d₀.pivot v ind sp r⟩

private theorem intrinsicProjectionAtFrame
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Disc)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (d₀ : Equatorial.ProjectorChartIndex n (n-1) (Nrm x))
        (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (k : Model)
        (G : RegularProjectionGerm (fun v : Par×Model => markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
          seed D raw z sf ds b lo hi x pulse
          v.1 fr (Equatorial.normalizedMarkLift basis d₀.pivot v.2)) a.val.val k)
    (frame : (∃ U : Set Host,IsOpen U ∧ (extChartAt Iₘ x x,k.1,pulse.val)∈U ∧
        (∀ t,ContDiffOn ℝ ∞ (fr t) U) ∧ ∀ y∈U,LinearIndependent ℝ (fun t => fr t y) ∧
          Submodule.span ℝ (range fun t => fr t y)=(nativeIntegerHeldChart (I := Iₘ) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (code := code) b x D raw z m ρ θ d ds δ C ε y).toLinearMap.ker))
    (rankC : Module.finrank ℝ G.read.toLinearMap.ker=NormalDegree n)
    (chart : ∃ O : Set Par, IsOpen O ∧ a.val.val∈O ∧ ContDiffOn ℝ ∞ G.mark O ∧ ContDiffOn ℝ ∞ G.residual O ∧
        ∀ p∈O,Surjective (fderiv ℝ G.residual p) ∧
          G.mark p∈(Equatorial.originalProjectorChart z.oldRows basis d₀).source ∧
          ((∃ v : Ang,¬Surjective (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
          seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse p v)) ↔
            G.residual p=0) ∧ ∀ q : Marks,(p,q)∈Roots → q=Equatorial.chartMark z.oldRows basis d₀.pivot (G.mark p)) :
    ∃ (O : Set Par) (H : ResidualCoordinates G.residual a.val.val O)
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
                ∀ z₀,NormalOrientationClass.positiveClassIso (c := NormalDegree n) (intrinsicNormalDegree_pos n) bR
                    (trivialization H {s : Par | ∀ v : Ang, Surjective (comp₀ s v)} good point (NormalDegree n) (e z₀))=
                  determinant G.read (markD G p) inv bZ bR
                    (Equatorial.chartDeterminant z.oldRows basis d₀.pivot v K₀ wb z₀) := by
  refine Exists.elim chart ?_
  intro O hO
  have op := hO.1
  have has := hO.2.1
  have sm := hO.2.2.2.1
  have uniform := hO.2.2.2.2
  have detect (p) (hp : p∈O) : p∈{s : Par | ∀ v : Ang, Surjective (comp₀ s v)} ↔ G.residual p ≠ 0 := by
    change (∀ v : Ang, Surjective (comp₀ p v)) ↔ G.residual p ≠ 0
    simpa only [not_exists,not_not] using not_congr (uniform p hp).2.2.1
  let q (v : Model) := Equatorial.chartMark z.oldRows basis d₀.pivot v
  let basisAt (v : Model) := Module.Basis (Fin (2*n-1)) ℝ (K₀ (q v).val.1)
  let law (v : Model) (wb : basisAt v) :=
    ∀ r : Par,Equatorial.chartEquationEquiv z.oldRows basis d₀.pivot v K₀ wb
      (physicalMarkSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
        seed x D raw z m ρ sf θ d ds lo hi ε δ C pulse r (q v))=
      markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
        seed D raw z sf ds b lo hi x pulse r fr (Equatorial.normalizedMarkLift basis d₀.pivot v)
  let L (v : Model) : Type := Equatorial.markOrientation z.oldRows K₀ (Fin (MarkDegree n)) (Fin (NormalDegree n)) (q v)
  have available : ∀ᶠ v in 𝓝 k,∃ wb : basisAt v,law v wb :=
    intrinsicFramesNear (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse hf hs basis d₀ fr k frame
  refine ⟨O,?_⟩
  exact intrinsicProjectionFamily G O {s : Par | ∀ v : Ang, Surjective (comp₀ s v)} op has sm detect
    (fun p v => ∀ t : Marks,(p,t)∈Roots → t=q v) (fun p hp => (uniform p hp).2.2.2)
    (MarkDegree n) (NormalDegree n) (intrinsicNormalDegree_pos n)
    ((Module.finBasis ℝ Model).reindex (finCongr (Equatorial.projector_model_dimension n (n-1))))
    rankC basisAt law available L (addL := fun v => inferInstanceAs
      (Add (Equatorial.markOrientation z.oldRows K₀ (Fin (MarkDegree n)) (Fin (NormalDegree n)) (q v))))
    (fun v wb => Equatorial.chartDeterminant (ι := Fin (MarkDegree n)) (κ := Fin (NormalDegree n))
      z.oldRows basis d₀.pivot v K₀ wb)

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
  exact ⟨basis,d₀,fr,k,G,intrinsicProjectionAtFrame
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse hf hs a basis d₀ fr k G
    hgerm.1 hgerm.2.2.2.1 hgerm.2.2.2.2.2.2⟩

#print axioms original_intrinsic_marked_normal_patch

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence
