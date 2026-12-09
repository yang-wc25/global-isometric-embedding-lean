import CriticalEmbedding.Coefficients.OriginalSlowCompression
import CriticalEmbedding.Coefficients.OriginalPrimitiveColumns
import CriticalEmbedding.Coefficients.Continuation.CompactChartBuffers
import CriticalEmbedding.Stress.QuantitativeKernelSurjectivity

/-! Full-angle surjectivity at a fixed slow point persists on a product
neighborhood in the same finite normal parameter, material and pulse.
The output normal fiber may move. Its orthogonal projection onto the
normal fiber at the center detects full rank nearby. -/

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
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance slowCompressionPersistenceCompactAngle : CompactSpace Real.Angle := by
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

local notation "Holds" => originalIntegerHeld (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "Hchart" => nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (code := code)
local notation "Sols" => terminalSolvedScalars (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  D raw z m ρ θ ds ε
local notation "Comp" => originalSlowCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (code := code) seed D raw z m ρ sf θ d ds lo hi ε δ C

private theorem onto_of_projected_onto {V F G : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (A : V →ₗ[ℝ] F) (L : F →ₗ[ℝ] G) (dim : Module.finrank ℝ F=Module.finrank ℝ G)
    (onto : Surjective (L.comp A)) : Surjective A := by
  have h := Submodule.finrank_map_le L A.range
  rw [← LinearMap.range_comp,LinearMap.range_eq_top.mpr onto,finrank_top,← dim] at h
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)

def frameProjectedCompression (center anchor x : M) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (a : Par) (v : Ang) (s : Icc lo hi) : FC →L[ℝ] Nrm anchor :=
  let y : Host := (extChartAt Iₘ center x,v,s.val)
  ∑ i : OldLine n,(frameOptionalRow (I := Iₘ) D raw z sf ds b center fr i y : FC →L[ℝ] ℝ).smulRight
    ((Nrm anchor).orthogonalProjectionOnto
      (seed.deformed a i x (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i)))

/-- Surjectivity of the projected frame map is equivalent to surjectivity
of the projection of the original compression. -/
theorem projectedFrame_onto_iff (c anchor x : M) (hx : x∈(extChartAt Iₘ c).source)
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (a : Par) (v : Ang) (s : Icc lo hi)
    (hf : ∀ i, ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i)) (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (hker : let y : Host := (extChartAt Iₘ c x,v,s.val)
      Submodule.span ℝ (range fun i => fr i y) = (Hchart b c raw z m ρ θ d ds δ C ε y).ker) :
    let mark : PaidMark n M lo hi := (x,(fun j => (v j : Real.Angle)),s)
    let L : Nrm x →ₗ[ℝ] Nrm anchor := (Nrm anchor).orthogonalProjectionOnto.toLinearMap.comp (Nrm x).subtype
    Surjective (frameProjectedCompression seed D raw z sf ds b lo hi c anchor x fr a v s) ↔ Surjective (L.comp (Comp a mark)) := by
  intro mark L
  let y : Host := (extChartAt Iₘ c x,v,s.val)
  let e : StressCoordinateModel n ≃L[ℝ] Old x := originalStressFrame (I := Iₘ) b c x hx
  let comb : FC →ₗ[ℝ] StressCoordinateModel n := Fintype.linearCombination ℝ (fun i => fr i y)
  let O : Old x →L[ℝ] (Fin (D.beforePulse+1) → ℝ) := Holds mark
  let B : StressCoordinateModel n →L[ℝ] EuclideanSpace ℝ (Fin (D.beforePulse+1)) :=
    Hchart b c raw z m ρ θ d ds δ C ε y
  have rng : comb.range=B.ker := by rw [← hker]; exact Fintype.range_linearCombination _ _
  have mem (u : StressCoordinateModel n) : u∈B.ker ↔ e u∈O.ker := by
    change B u=0 ↔ O (e u)=0
    constructor
    · intro h
      funext j
      exact (nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b c D raw z m ρ θ d ds δ C ε hf hs x hx v s u j).symm.trans
        (congrArg (fun w : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => w j) h)
    · intro h
      exact PiLp.ext (fun j => (nativeIntegerHeldChart_original (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b c D raw z m ρ θ d ds δ C ε hf hs x hx v s u j).trans
        (congrFun h j))
  let build (u : FC) : O.ker := ⟨e (comb u),(mem _).mp (rng ▸ ⟨u,rfl⟩ : comb u∈B.ker)⟩
  have onto : Surjective build := by
    intro Q
    have ht : e.symm Q.val∈B.ker := (mem _).mpr (by simpa only [e.apply_symm_apply] using Q.property)
    rw [← rng] at ht
    obtain ⟨u,hu⟩ := ht
    exact ⟨u,Subtype.ext ((congrArg e hu).trans (e.apply_symm_apply _))⟩
  have eq (u : FC) : frameProjectedCompression seed D raw z sf ds b lo hi c anchor x fr a v s u = L ((Comp a mark) (build u)) := by
    simp only [frameProjectedCompression,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      originalSlowCompression,LinearMap.domRestrict_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [frameOptionalRow_original (I := Iₘ) D raw z sf ds b c hf fr i x hx v s.val u]
    rfl
  constructor
  · intro full w
    obtain ⟨u,hu⟩ := full w
    exact ⟨build u,(eq u).symm.trans hu⟩
  · intro full w
    obtain ⟨Q,hQ⟩ := full w
    obtain ⟨u,rfl⟩ := onto Q
    exact ⟨u,(eq u).trans hQ⟩

local notation "Base" => Par × (M × Icc lo hi)
local notation "Marks" => Base × Ang

theorem isOpen_lifted_originalCompression
    (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f) (hiRef : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i)) (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ) :
    IsOpen {t : Marks | Surjective (Comp t.1.1 (t.1.2.1,(fun j => (t.2 j : Real.Angle)),t.1.2.2))} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  let c := t.1.2.1
  let hx := mem_extChartAt_source (I := Iₘ) c
  let loc (q : Marks) : Host := (extChartAt Iₘ c q.1.2.1,q.2,q.1.2.2.val)
  let xx (q : Marks) := q.1.2.1
  let aa (q : Marks) := q.1.1
  have cx : Continuous xx := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have ca : Continuous aa := continuous_fst.comp continuous_fst
  have cloc : ContinuousAt loc t := (((continuousOn_extChartAt (I := Iₘ) c).continuousAt
    ((isOpen_extChartAt_source (I := Iₘ) c).mem_nhds hx)).comp cx.continuousAt).prodMk
      (continuousAt_snd.prodMk (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt)
  obtain ⟨U,hU,htU,_,fr,_,ker,rows,_⟩ := frames c c hx t.2 t.1.2.2
  let F (q : Marks) : FC →L[ℝ] Nrm c := frameProjectedCompression seed D raw z sf ds b lo hi c c q.1.2.1 fr q.1.1 q.2 q.1.2.2
  have hcF : ContinuousAt F t := by
    apply continuousAt_clm_apply.mpr
    intro u
    let term (i : OldLine n) (q : Marks) : Nrm c := (frameOptionalRow (I := Iₘ) D raw z sf ds b c fr i (loc q) u) •
      (Nrm c).orthogonalProjectionOnto (seed.deformed q.1.1 i q.1.2.1 (integerEnergyValue z.oldRows (fun j => (q.2 j : Real.Angle)) i))
    have each (i : OldLine n) : ContinuousAt (term i) t := by
      let scalar := fun q : Marks ↦ frameOptionalRow (I := Iₘ) D raw z sf ds b c fr i (loc q) u
      let vector := fun q : Marks ↦ (Nrm c).orthogonalProjectionOnto (seed.deformed q.1.1 i q.1.2.1
        (integerEnergyValue z.oldRows (fun j ↦ (q.2 j : Real.Angle)) i))
      have rowAt : ContinuousAt (frameOptionalRow (I := Iₘ) D raw z sf ds b c fr i) (loc t) :=
        (rows i).continuousOn.continuousAt (hU.mem_nhds htU)
      have scalarAt : ContinuousAt scalar t :=
        (rowAt.comp (f := loc) cloc).clm_apply (continuousAt_const (x := t) (y := u))
      have coeff := (seed.deformed_smooth hfRef hiRef i).continuous.comp (ca.prodMk cx)
      have ev := coeff.clm_apply ((integerEnergyValue_lift_smooth z.oldRows i).continuous.comp continuous_snd)
      have vectorAt : ContinuousAt vector t := ((Nrm c).orthogonalProjectionOnto.continuous.comp ev).continuousAt
      have eq : term i = scalar • vector := by funext q; rfl
      rw [eq]
      exact scalarAt.smul vectorAt
    have finite (s : Finset (OldLine n)) : ContinuousAt (fun q => ∑ i∈s,term i q) t := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y := (0 : Nrm c)) (x := t))
      | @insert i s fresh ih =>
        have eq : (fun q : Marks ↦ ∑ j ∈ insert i s, term j q) =
            (term i + fun q : Marks ↦ ∑ j ∈ s, term j q) := by
          funext q
          exact Finset.sum_insert fresh
        rw [eq]
        exact (each i).add ih
    simpa only [F,frameProjectedCompression,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,term,loc] using finite Finset.univ
  have center := projectedFrame_onto_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C c c c hx fr t.1.1 t.2 t.1.2.2 hf hs (ker _ htU).2
  have onto : Surjective (F t) := center.mpr (by
    intro u
    obtain ⟨Q,hQ⟩ := ht u
    exact ⟨Q,by change (Nrm c).orthogonalProjectionOnto _=u; rw [hQ]; exact (Nrm c).orthogonalProjectionOnto_mem_subspace_eq_self u⟩)
  have near := hcF (isOpen_surjective_finite_target.mem_nhds onto)
  have chart := cx.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := Iₘ) c).mem_nhds hx)
  filter_upwards [near,cloc.preimage_mem_nhds (hU.mem_nhds htU),chart] with q hq hqU hxq
  have eq := projectedFrame_onto_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C c c (xx q) hxq fr q.1.1 q.2 q.1.2.2 hf hs (ker _ hqU).2
  have dim (p : M) : Module.finrank ℝ (Nrm p)=n-1 :=
    referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) p (hiRef p)
  exact onto_of_projected_onto _ _ ((dim (xx q)).trans (dim c).symm) (eq.mp hq)

/-- The moving coefficient compression is literally the residual operator
seen by the primitive material columns, restricted to the original kernel. -/
theorem originalSlowCompression_primitive (a : Par) (mark : PaidMark n M lo hi) :
    Comp a mark = (NativeStress.originalFourierResidual (I := Iₘ) D raw z sf ds mark.1
      (fun i => seed.parameterNormal mark.1 (a i)) mark.2.1).domRestrict (Holds mark).ker := rfl

/-- Compact real representatives avoid any discontinuous global choice of angle
coordinates in the proof of openness. -/
theorem isOpen_allAngles_originalCompression
    (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f) (hiRef : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i)) (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ) :
    IsOpen {q : Base | ∀ ζ : Fin (n/20) → Real.Angle, Surjective (Comp q.1 (q.2.1,ζ,q.2.2))} := by
  let Box := Fin (n/20) → Icc (-Real.pi) Real.pi
  let lift (v : Box) : Ang := fun j => (v j).val
  let good : Set (Base × Box) := {s | Surjective (Comp s.1.1 (s.1.2.1,(fun j => ((lift s.2 j : ℝ) : Real.Angle)),s.1.2.2))}
  have hmap : Continuous lift := continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  have hg : IsOpen good := (isOpen_lifted_originalCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C
    hfRef hiRef hf hs κ frames).preimage (continuous_fst.prodMk (hmap.comp continuous_snd))
  have eq : {q : Base | ∀ ζ : Fin (n/20) → Real.Angle, Surjective (Comp q.1 (q.2.1,ζ,q.2.2))} = (Prod.fst '' goodᶜ)ᶜ := by
    ext q
    constructor
    · intro all
      rintro ⟨⟨q,v⟩,bad,rfl⟩
      exact bad (all _)
    · intro h ζ
      let v : Box := fun j => ⟨(ζ j).toReal,(ζ j).neg_pi_lt_toReal.le,(ζ j).toReal_le_pi⟩
      have he : (fun j => ((lift v j : ℝ) : Real.Angle))=ζ := funext fun j => Real.Angle.coe_toReal _
      by_contra failed
      apply h
      refine ⟨(q,v),?_,rfl⟩
      intro hz
      change Surjective (Comp q.1 (q.2.1,(fun j => ((lift v j : ℝ) : Real.Angle)),q.2.2)) at hz
      exact failed (he ▸ hz)
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ hg.isClosed_compl).isOpen_compl

/-- Each fixed-slow election extends to a genuine open slow neighborhood
for that same coefficient parameter. -/
theorem local_originalCompression (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i x,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i)) (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (x : M) (s : Icc lo hi) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ p∈P,coord p∈Metric.closedBall (0 : Par) r) :
    ∃ p∈P,∃ U : Set (M×Icc lo hi),IsOpen U ∧ (x,s)∈U ∧
      ∀ y∈U,∀ ζ : Fin (n/20) → Real.Angle,Surjective (Comp (coord p) (y.1,ζ,y.2)) := by
  obtain ⟨p,hp,onto⟩ := elect_originalSlowCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x hn
    (hiRef x) r κ (fun a ha i => rank a ha i x) frames s hf hs coord P hP hsub
  have hopen := (isOpen_allAngles_originalCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C hfRef hiRef hf hs κ frames).preimage
    (continuous_const.prodMk continuous_id : Continuous (fun y : M×Icc lo hi => (coord p,y)))
  exact ⟨p,hp,_,hopen,onto,fun _ h => h⟩

/-- Finite buffered slow domains carrying genuine constant-in-parameter local
epimorphisms. Each compact closure uses one unchanged parameter and all angles. -/
theorem finite_slow_compression_buffers (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i x,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i)) (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ p∈P,coord p∈Metric.closedBall (0 : Par) r) :
    ∃ (t : Finset (M×Icc lo hi)) (V : t → Set (M×Icc lo hi)) (a : t → Fin k → ℝ),
      (univ : Set (M×Icc lo hi)) ⊆ ⋃ i,V i ∧ ∀ i,IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ a i∈P ∧
        ∀ y∈closure (V i),∀ ζ : Fin (n/20) → Real.Angle,Surjective (Comp (coord (a i)) (y.1,ζ,y.2)) := by
  let S := M×Icc lo hi
  choose p hp U ho hm sound using fun y : S => local_originalCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C
    hfRef hiRef hn r κ rank hf hs frames y.1 y.2 coord P hP hsub
  obtain ⟨t,V,hcov,hV,hcl,compact⟩ := Continuation.existsFiniteBufferedRefinement (univ : Set S) isCompact_univ U ho
    (fun y _ => mem_iUnion.mpr ⟨y,hm y⟩)
  exact ⟨t,V,fun i => p i.val,hcov,fun i => ⟨hV i,compact i,hp i.val,fun y hy => sound i.val y (hcl i hy)⟩⟩

#print axioms frameProjectedCompression
#print axioms finite_slow_compression_buffers
#print axioms originalSlowCompression_primitive
#print axioms isOpen_allAngles_originalCompression
#print axioms local_originalCompression

end CriticalEmbedding.Coefficients.FlagStarRows
