import CriticalEmbedding.SignedPencils.P03.NativePrescribedEnergyRows
import CriticalEmbedding.Coefficients.NativeTerminalWindow

/-!
# All-angle persistence for the prescribed normal-column radii

The scalar weights may vary with both material position and pulse. A fixed
raw array defines a continuous compression after projection to a fixed
normal space in any actual moving held frame. Its surjectivity persists
on a slow neighborhood simultaneously for the original compact angle torus.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct InnerProductSpace AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open Function

section Persistence

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Marks" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" x:arg => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
local notation "Paid" => PaidMark n M lo hi
local notation "Held" => NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Sols" => terminalSolvedScalars «D» raw z m ρ θ ds ε

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Lift" => (Fin (n/20) → ℝ)
local notation "Frame" => (Fin (2*n-1) → ℝ)
local notation "Holds" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

local notation "Rad" => nativeRadiusCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code
local notation "Hchart" => nativeIntegerHeldChart

/-- Project the physically weighted frame reading to the fixed normal
space at a nearby reference point. The source is a genuine held basis. -/
def nativeRadiusProjectedFrame (w : OldLine n → ℝ) (c anchor x : M)
    (fr : Fin (2*n-1) → Marks → StressCoordinateModel n)
    (a : Par) (v : Lift) (pulse : Icc lo hi) : Frame →L[ℝ] Nrm anchor :=
  let y : Marks := (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c x,v,pulse.val)
  ∑ i, (w i • frameOptionalRow «D» raw z sf ds b c fr i y).smulRight
    ((Nrm anchor).orthogonalProjectionOnto
      (seed.deformed a i x (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i)))

local notation "ProjFrame" => nativeRadiusProjectedFrame seed «D» raw z sf ds b lo hi

theorem native_radius_projected_frame_onto_iff (w : OldLine n → ℝ) (c anchor x : M)
    (hx : x∈(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c).source) (fr : Fin (2*n-1) → Marks → StressCoordinateModel n)
    (a : Par) (v : Lift) (pulse : Icc lo hi)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (hfr : let y : Marks := (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c x,v,pulse.val)
      Submodule.span ℝ (range fun i => fr i y)=(Hchart b c «D» raw z m ρ θ d ds δ C code ε y).ker) :
    let p : Paid := (x,(fun j => (v j : Real.Angle)),pulse)
    let L := (Nrm anchor).orthogonalProjectionOnto.toLinearMap.comp (Nrm x).subtype
    Surjective (ProjFrame w c anchor x fr a v pulse) ↔ Surjective (L.comp (Rad w a p)) := by
  intro p L
  let y : Marks := (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c x,v,pulse.val)
  let B := Hchart b c «D» raw z m ρ θ d ds δ C code ε y
  let O := Held p
  let e := originalStressFrame b c x hx
  let comb := Fintype.linearCombination ℝ (fun i => fr i y)
  have rng : comb.range=B.ker := by rw [← hfr]; exact Fintype.range_linearCombination _ _
  have mem (q : StressCoordinateModel n) : q∈B.ker ↔ e q∈O.ker :=
    native_radius_original_kernel «D» raw z m ρ θ d ds b lo hi ε δ C code hx hr hs v pulse q
  let Q (u : Frame) : O.ker := ⟨e (comb u),(mem _).mp (rng ▸ ⟨u,rfl⟩ : comb u∈B.ker)⟩
  have ontoQ : Surjective Q := by
    intro A
    have ht : e.symm A.val∈B.ker := (mem _).mpr (by simpa only [e.apply_symm_apply] using A.property)
    rw [← rng] at ht
    obtain ⟨u,hu⟩ := ht
    exact ⟨u,Subtype.ext ((congrArg e hu).trans (e.apply_symm_apply _))⟩
  have eq (u : Frame) : ProjFrame w c anchor x fr a v pulse u=L (Rad w a p (Q u)) := by
    rw [nativeRadiusCompression_apply,map_sum]
    simp only [nativeRadiusProjectedFrame,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [frameOptionalRow_original «D» raw z sf ds b c hr fr i x hx v pulse.val u]
    rfl
  constructor
  · intro onto t
    obtain ⟨u,hu⟩ := onto t
    exact ⟨Q u,(eq u).symm.trans hu⟩
  · intro onto t
    obtain ⟨A,hA⟩ := onto t
    obtain ⟨u,rfl⟩ := ontoQ A
    exact ⟨u,(eq u).trans hA⟩

/-- The held frame and the tangent normal frames may both move. If the
projected compression onto a fixed equal-dimensional normal space is
onto, the actual compression at the new point is onto. -/
private theorem native_radius_onto_of_projection
    {V F G : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (A : V →ₗ[ℝ] F) (L : F →ₗ[ℝ] G) (dim : finrank ℝ F=finrank ℝ G)
    (sur : Surjective (L.comp A)) : Surjective A := by
  have h := Submodule.finrank_map_le L A.range
  rw [← LinearMap.range_comp,LinearMap.range_eq_top.mpr sur,finrank_top,← dim] at h
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h))

variable (w : (M × Icc lo hi) → OldLine n → ℝ)

private theorem continuous_slice_left {X M P F : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace P] [TopologicalSpace F]
    {g : P × M → F} (hg : Continuous g) (a : P) {xx : X → M} (hxx : Continuous xx) :
    Continuous (fun q : X => g (a, xx q)) :=
  hg.comp (continuous_const.prodMk hxx)

/-- On the real angle lift the whole original weighted epimorphism is
open, including relative neighborhoods at endpoints of the paid pulse. -/
theorem native_radius_isOpen_lifted (hw : ∀ i, Continuous (fun y : (M × Icc lo hi) => w y i)) (a : Par)
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (κ : ℝ) (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ) :
    IsOpen {t : ((M × Icc lo hi) × Lift) | Surjective (Rad (w t.1) a (t.1.1,(fun j => (t.2 j : Real.Angle)),t.1.2))} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  let c := t.1.1
  let hx := mem_extChartAt_source (I := 𝓘(ℝ,CriticalEmbedding.E n)) c
  let xx (q : ((M × Icc lo hi) × Lift)) := q.1.1
  let loc (q : ((M × Icc lo hi) × Lift)) : Marks := (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c q.1.1,q.2,q.1.2.val)
  have cx : Continuous xx := continuous_fst.comp continuous_fst
  have cp : Continuous (fun q : ((M × Icc lo hi) × Lift) => q.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have cloc : ContinuousAt loc t :=
    (((continuousOn_extChartAt (I := 𝓘(ℝ,CriticalEmbedding.E n)) c).continuousAt
      ((isOpen_extChartAt_source (I := 𝓘(ℝ,CriticalEmbedding.E n)) c).mem_nhds hx)).comp cx.continuousAt).prodMk
        (continuousAt_snd.prodMk cp.continuousAt)
  obtain ⟨U,hU,htU,_,fr,_,ker,rows,_⟩ := frames c c hx t.2 t.1.2
  let F (q : ((M × Icc lo hi) × Lift)) := ProjFrame (w q.1) c c q.1.1 fr a q.2 q.1.2
  have hF : ContinuousAt F t := by
    apply continuousAt_clm_apply.mpr
    intro u
    let value (i : OldLine n) (q : ((M × Icc lo hi) × Lift)) :=
      (w q.1 i * frameOptionalRow «D» raw z sf ds b c fr i (loc q) u) •
        (Nrm c).orthogonalProjectionOnto
          (seed.deformed a i q.1.1 (integerEnergyValue z.oldRows (fun j => (q.2 j : Real.Angle)) i))
    have each (i : OldLine n) : ContinuousAt (value i) t := by
      have rowAt : ContinuousAt (frameOptionalRow «D» raw z sf ds b c fr i) (loc t) :=
        (rows i).continuousOn.continuousAt (hU.mem_nhds htU)
      have cr : ContinuousAt (fun q : ((M × Icc lo hi) × Lift) =>
          frameOptionalRow «D» raw z sf ds b c fr i (loc q)) t :=
        rowAt.comp (f := loc) cloc
      let scalar : ((M × Icc lo hi) × Lift) → ℝ := fun q =>
        w q.1 i * frameOptionalRow «D» raw z sf ds b c fr i (loc q) u
      let vector : ((M × Icc lo hi) × Lift) → Nrm c := fun q =>
        (Nrm c).orthogonalProjectionOnto
          (seed.deformed a i q.1.1 (integerEnergyValue z.oldRows (fun j => (q.2 j : Real.Angle)) i))
      have scalarAt : ContinuousAt scalar t :=
        ((hw i).comp continuous_fst).continuousAt.mul (cr.clm_apply (continuousAt_const (x := t) (y := u)))
      have ca : Continuous (fun q : ((M × Icc lo hi) × Lift) => seed.deformed a i q.1.1) :=
        continuous_slice_left (seed.deformed_smooth hf hiRef i).continuous a cx
      have ev := ca.clm_apply ((integerEnergyValue_lift_smooth z.oldRows i).continuous.comp continuous_snd)
      have vectorAt : ContinuousAt vector t :=
        ((Nrm c).orthogonalProjectionOnto.continuous.comp ev).continuousAt
      have heq : value i = scalar • vector := by funext q; rfl
      rw [heq]
      exact scalarAt.smul vectorAt
    have sum (S : Finset (OldLine n)) : ContinuousAt (fun q => ∑ i∈S,value i q) t := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y := (0 : Nrm c)) (x := t))
      | @insert i S hfresh ih =>
        have heq : (fun q : ((M × Icc lo hi) × Lift) => ∑ j ∈ insert i S, value j q) =
            (value i + fun q : ((M × Icc lo hi) × Lift) => ∑ j ∈ S, value j q) := by
          funext q
          exact Finset.sum_insert hfresh
        rw [heq]
        exact (each i).add ih
    have hFeq : (fun q => F q u) = (fun q => ∑ i ∈ Finset.univ, value i q) := by
      funext q
      simp only [F, nativeRadiusProjectedFrame, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, value, loc]
    rw [hFeq]
    exact sum Finset.univ
  have center := native_radius_projected_frame_onto_iff seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code
    (w t.1) c c c hx fr a t.2 t.1.2 hr hs (ker _ htU).2
  have onto : Surjective (F t) := center.mpr (by
    intro u
    obtain ⟨Q,hQ⟩ := ht u
    refine ⟨Q,?_⟩
    change (Nrm c).orthogonalProjectionOnto _ = u
    rw [hQ]
    exact (Nrm c).orthogonalProjectionOnto_mem_subspace_eq_self u)
  have hnear := hF (isOpen_surjective_finite_target.mem_nhds onto)
  have chart := cx.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ,CriticalEmbedding.E n)) c).mem_nhds hx)
  filter_upwards [hnear,cloc.preimage_mem_nhds (hU.mem_nhds htU),chart] with q hq hqu hxq
  have eq := native_radius_projected_frame_onto_iff seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code (w q.1)
    c c (xx q) hxq fr a q.2 q.1.2 hr hs (ker _ hqu).2
  have dim (y : M) : finrank ℝ (Nrm y)=n-1 :=
    referenceHorizontalNormal_finrank (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (by simp [CriticalEmbedding.E]) y (hiRef y)
  exact native_radius_onto_of_projection _ _ ((dim (xx q)).trans (dim c).symm) (eq.mp hq)

/-- Compact real representatives of the entire torus give one common
slow neighborhood. No global choice of a continuous angle lift is needed. -/
theorem native_radius_isOpen_all_angles (hw : ∀ i, Continuous (fun y : (M × Icc lo hi) => w y i)) (a : Par)
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (κ : ℝ) (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ) :
    IsOpen {y : (M × Icc lo hi) | ∀ t : Angles,Surjective (Rad (w y) a (y.1,t,y.2))} := by
  let Box := Fin (n/20) → Icc (-Real.pi) Real.pi
  let lift (v : Box) : Lift := fun j => (v j).val
  let phi (q : (M × Icc lo hi) × Box) : ((M × Icc lo hi) × Lift) := (q.1,lift q.2)
  let good : Set ((M × Icc lo hi) × Box) := {s | Surjective
    (Rad (w s.1) a (s.1.1,(fun j => ((lift s.2 j : ℝ) : Real.Angle)),s.1.2))}
  have hc : Continuous lift := continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
  have hg : IsOpen good :=
    (native_radius_isOpen_lifted seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code w hw a hf hiRef hr hs κ frames).preimage
      (continuous_fst.prodMk (hc.comp continuous_snd) : Continuous phi)
  have he : {y : (M × Icc lo hi) | ∀ t : Angles,Surjective (Rad (w y) a (y.1,t,y.2))} = (Prod.fst '' goodᶜ)ᶜ := by
    ext y
    constructor
    · intro all
      rintro ⟨⟨y,v⟩,bad,rfl⟩
      exact bad (all _)
    · intro noBad t
      let v : Box := fun i => ⟨(t i).toReal,(t i).neg_pi_lt_toReal.le,(t i).toReal_le_pi⟩
      have ht : (fun i => ((lift v i : ℝ) : Real.Angle))=t := funext fun i => Real.Angle.coe_toReal _
      by_contra fail
      apply noBad
      refine ⟨(y,v),?_,rfl⟩
      intro goodLift
      change Surjective (Rad (w y) a (y.1,(fun i => ((lift v i : ℝ) : Real.Angle)),y.2)) at goodLift
      revert ht; generalize (fun i => ((lift v i : ℝ) : Real.Angle)) = ang at goodLift ⊢
      rintro rfl; exact fail goodLift
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hg.isClosed_compl).isOpen_compl

/-- Finitely many slow buffers cover the whole original slab. An array
chosen in the nominated raw region works on the closure of its buffer
for every angle with the actual prescribed radii there. -/
theorem native_prescribed_energy_finite_buffers
    (hw : ∀ i, Continuous (fun y : (M × Icc lo hi) => w y i)) (hpos : ∀ y i,0<w y i)
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i y,3≤finrank ℝ (seed.deformed a i y).toLinearMap.range)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ p∈P,coord p∈Metric.closedBall (0 : Par) r) :
    ∃ (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Fin k → ℝ),
      (univ : Set (M × Icc lo hi)) ⊆ ⋃ j,U j ∧ ∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ a j∈P ∧
        ∀ y∈closure (U j), (∀ angles : Angles,Surjective (Rad (w y) (coord (a j)) (y.1,angles,y.2))) ∧
          ∀ i, ‖fourEnergyColumns (nativeRadiusColumn seed (w y) y.1 (coord (a j)) i)‖=w y i ∧
            3≤finrank ℝ (nativeRadiusColumn seed (w y) y.1 (coord (a j)) i).range := by
  choose a ha good hfields using fun y : (M × Icc lo hi) => native_elect_radius_fixed_slow seed «D» raw z m ρ sf θ d ds b g
    lo hi ε δ C code y.1 y.2 (w y) (hpos y) hn (hiRef y.1) hr hs r κ
    (fun v hv i => rank v hv i y.1) frames coord P hP hsub
  let V (p : (M × Icc lo hi)) : Set (M × Icc lo hi) := {y | ∀ angles : Angles, Surjective (Rad (w y) (coord (a p)) (y.1,angles,y.2))}
  have hV (p) : IsOpen (V p) := native_radius_isOpen_all_angles seed «D» raw z m ρ sf θ d ds b g lo hi
    ε δ C code w hw (coord (a p)) hf hiRef hr hs κ frames
  obtain ⟨t,U,cov,openU,cl,compact⟩ := Continuation.existsFiniteBufferedRefinement (univ : Set (M × Icc lo hi))
    isCompact_univ V hV (fun y _ => mem_iUnion.mpr ⟨y,good y⟩)
  refine ⟨t,U,fun j => a j.val,cov,?_⟩
  intro j
  refine ⟨openU j,compact j,ha j.val,?_⟩
  intro y hy
  refine ⟨cl j hy,?_⟩
  intro i
  rw [nativeRadiusColumn_range seed (w y) y.1 (coord (a j.val)) i (hpos y i).ne']
  exact ⟨nativeRadiusColumn_frobenius seed (w y) y.1 (coord (a j.val)) i (hpos y i).le,
    seed.moved_normal_rank _ y.1 i (rank _ (hsub _ (ha j.val)) i y.1)⟩

/-- Properties on each elected compact closure, with its unchanged raw
parameter and its changing physical radius at every material-pulse point. -/
def nativePrescribedBufferAt (bound : ℝ) : Prop :=
  ∃ (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par), (univ : Set (M × Icc lo hi)) ⊆ ⋃ j,U j ∧
    ∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound ∧
      ∀ y∈closure (U j), (∀ angles : Angles,Surjective (Rad (w y) (a j) (y.1,angles,y.2))) ∧
        ∀ i, ‖fourEnergyColumns (nativeRadiusColumn seed (w y) y.1 (a j) i)‖=w y i ∧
          3≤finrank ℝ (nativeRadiusColumn seed (w y) y.1 (a j) i).range

private theorem native_prescribed_buffers_on_rank_ball
    (hw : ∀ i, Continuous (fun y : (M × Icc lo hi) => w y i)) (hpos : ∀ y i, 0<w y i)
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (r κ : ℝ) (hrpos : 0<r)
    (rank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i x, 3≤finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (bound : ℝ) (hb : 0<bound) :
    nativePrescribedBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code w bound := by
  let coord := originalSprayRawDecode (OldLine n) (2*n-1)
  let normBound := min r bound
  let P := coord ⁻¹' Metric.ball (0 : Par) normBound
  have hnb : 0<normBound := lt_min hrpos hb
  have hP : 0<volume P := (Metric.isOpen_ball.preimage coord.continuous).measure_pos volume
    ⟨0,by change coord 0∈Metric.ball (0 : Par) normBound; rw [map_zero]; exact Metric.mem_ball_self hnb⟩
  have small (p) (hp : p∈P) : ‖coord p‖<normBound := by
    have hp' : coord p ∈ Metric.ball (0 : Par) normBound := hp
    simpa only [Metric.mem_ball,dist_zero_right] using hp'
  have ball (p) (hp : p∈P) : coord p∈Metric.closedBall (0 : Par) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (small p hp).le.trans (min_le_left _ _)
  obtain ⟨t,U,a,cov,h⟩ := native_prescribed_energy_finite_buffers seed «D» raw z m ρ sf θ d ds b g
    lo hi ε δ C code w hw hpos hf hiRef hn hr hs r κ rank frames coord P hP ball
  exact ⟨t,U,fun j => coord (a j),cov,fun j => ⟨(h j).1,(h j).2.1,
    (small (a j) (h j).2.2.1).trans_le (min_le_right _ _),(h j).2.2.2⟩⟩

/-- The smooth measuring solution, its optional frames and the terminal fields give
all-angle buffers at the same coupling. Each parameter lies in the original normal
ball and satisfies the prescribed size bound. -/
theorem native_prescribed_buffers_of_smooth_at
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)) (ord : lo≤hi)
    (r κ : ℝ) (hrpos : 0<r)
    (solve : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (fields : ∀ a∈Metric.closedBall (0 : Par) r,
      TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed a ε)
    (hw : ∀ i, Continuous (fun y : (M × Icc lo hi) => w y i)) (hpos : ∀ y i, 0<w y i)
    (bound : ℝ) (hb : 0<bound) :
    nativePrescribedBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code w (min r bound) := by
  let pulse : M → Icc lo hi := fun _ => ⟨lo,le_rfl,ord⟩
  have rank (a : Par) (ha : a∈Metric.closedBall (0 : Par) r) (i : OldLine n) (x : M) :
      3≤finrank ℝ (seed.deformed a i x).toLinearMap.range := by
    have data := fields a ha 1 le_rfl pulse (fun _ => 0) 0 0 (fun _ => 0) (fun _ => 0)
    exact (data.2.2.2.2.1 i x).1
  exact native_prescribed_buffers_on_rank_ball seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code w
    hw hpos hf hiRef hn hr solve r κ hrpos rank frames (min r bound) (lt_min hrpos hb)

/-- Apply the weighted result after the original positive coupling has
been fixed. The radius function and the allowed raw size may be specified
after that choice; neither affects the original measuring window. -/
theorem native_basic_window_prescribed_buffers
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n)
    (hr : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (d i))
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ e > (0 : ℝ), ∀ ε∈Ioc 0 e,
      ∀ w : (M × Icc lo hi) → OldLine n → ℝ, (∀ i,Continuous (fun y => w y i)) → (∀ y i,0<w y i) →
        ∀ bound>0,nativePrescribedBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code w bound := by
  have dim : finrank ℝ (CriticalEmbedding.E n)=n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  obtain ⟨seed⟩ := exists_unitReferenceSeed (by omega : 11≤n) dim f hf hiRef
  obtain ⟨r,hpos,rank⟩ := seed.rank_neighborhood hf hiRef
  obtain ⟨κ,_,geometry⟩ := NativeBasicRankWindow.mainline «D» hn raw hr z m ρ sf θ d ds b g lo hi δ C code
    hsf hds hd paid
  obtain ⟨_,_,e,_,he,_,_,_,_,_,solve,works⟩ := geometry
  refine ⟨seed,e,he,?_⟩
  intro ε hε w hcw hpw bound hb
  have heps : |ε|≤e := by simpa only [abs_of_pos hε.1] using hε.2
  exact native_prescribed_buffers_on_rank_ball seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code w
    hcw hpw hf hiRef hn hr (solve ε heps).1 r κ hpos rank (works ε hε).2.2.1 bound hb

/-- In every chart of the same finite terminal atlas the original bounded
pulse is retained in the slow argument of the coefficient. Hence the
registered compression sees precisely the prescribed radius at this mark. -/
theorem native_weighted_buffer_registered_seed
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (T : Atlas) (i : T.ids) (primal : Basis (Fin n) ℝ (Eu n))
    (a : Par) (y : Marks) (hy : y∈T.K i)
    (h : Surjective (Rad (w (nativeSlabPoint T i y)) a (T.decode i y))) :
    let slow := nativeSlabPoint T i
    let c := T.center i
    let db := terminalCovectorBasis primal
    let β := fun v : Marks => nativeChartTerminalLabel «D» raw z b (c:M) db v.1
    let mask := fun v : Marks => nativeChartTerminalMask «D» (c:M) sf ds v.1
    Surjective (CriticalEmbedding.Stress.Phase1.compression (V := fun _ : (M × Icc lo hi) => PencilStressCoordinates n)
      slow (Rows T i) (fun v k => (mask v k • measuredSquareRow db (β v k)).toLinearMap)
      (fun p j => nativeRadiusColumn seed (w p) p.1 a j)
      (nativeFiniteMarkedAngle z) (fun _ => fourHarmonicAccelerationColumn) y) := by
  intro slow c db β mask
  exact native_original_compression_seed «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr T i primal
    slow (fun p j => nativeRadiusColumn seed (w p) p.1 a j) y hy h

/-- Finite compact refinement of each already chosen terminal core with
the actual rank and energy data and all registered epimorphisms. -/
theorem native_prescribed_buffers_on_terminal_atlas
    (hr : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)) (bound : ℝ)
    (hb : nativePrescribedBufferAt seed «D» raw z m ρ sf θ d ds lo hi ε δ C code w bound)
    (T : Atlas) (basis : T.ids → Basis (Fin n) ℝ (Eu n)) :
    ∃ (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par), (∀ j, ‖a j‖<bound) ∧
      (∀ i, (⋃ j,nativeBufferedMarkCore T i (U j))=T.K i) ∧
      (∀ i j, IsCompact (nativeBufferedMarkCore T i (U j))) ∧
      (∀ p : Paid, ∃ (i : T.ids) (j : t) (y : Marks), y∈nativeBufferedMarkCore T i (U j) ∧ T.decode i y=p) ∧
      ∀ (i : T.ids) (j : t) (y : Marks), y∈nativeBufferedMarkCore T i (U j) →
        let slow := nativeSlabPoint T i
        let db := terminalCovectorBasis (basis i)
        let β := fun v : Marks => nativeChartTerminalLabel «D» raw z b (T.center i:M) db v.1
        let mask := fun v : Marks => nativeChartTerminalMask «D» (T.center i:M) sf ds v.1
        let coeff := fun (p : (M × Icc lo hi)) (k : OldLine n) => nativeRadiusColumn seed (w p) p.1 (a j) k
        (∀ k, ‖fourEnergyColumns (coeff (slow y) k)‖=w (slow y) k ∧ 3≤finrank ℝ (coeff (slow y) k).range) ∧
          Surjective (CriticalEmbedding.Stress.Phase1.compression (V := fun _ : (M × Icc lo hi) => PencilStressCoordinates n)
            slow (Rows T i) (fun v k => (mask v k • measuredSquareRow db (β v k)).toLinearMap)
            coeff (nativeFiniteMarkedAngle z) (fun _ => fourHarmonicAccelerationColumn) y) := by
  obtain ⟨t,U,a,cov,good⟩ := hb
  refine ⟨t,U,a,fun j => (good j).2.2.1,?_,fun i j => nativeBufferedMarkCore_compact T i (U j),?_,?_⟩
  · intro i
    exact (nativeBufferedMarkCore_cover T i U (fun j => (good j).1) cov).2.2
  · intro p
    obtain ⟨i,j,y,hy,hp,_⟩ := nativeBufferedMarkCore_paid_cover T U cov p
    exact ⟨i,j,y,hy,hp⟩
  · intro i j y hy slow db β mask coeff
    have h := (good j).2.2.2 (slow y) hy.2
    exact ⟨h.2,native_weighted_buffer_registered_seed seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code
      w hr T i (basis i) (a j) y hy.1 (h.1 (T.decode i y).2.1)⟩

end Persistence

end CriticalEmbedding.SignedPencils.P03
