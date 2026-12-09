import CriticalEmbedding.Coefficients.OpenRegularRoots
import CriticalEmbedding.Coefficients.ProjectiveEquatorialIncidence
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Closed projection of the original projective root incidence

The compact angular box and unit normal sphere map to the actual
projective marking space. The closed lifted root graph descends along
this proper map, including both representatives at an angular cut and
both unit representatives of a left line. Over the regular parameter
space the root projection is injective and proper, hence a closed
embedding. Its complement is exactly the all-angle epimorphism set.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

section CompactMarks

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ)

/-- The original angle and unoriented line associated to a compact lift. -/
def unitMark (q : AngleUnitMarks (n/20) V) : Equatorial.ProjectiveMark (E := V) A :=
  Equatorial.markOf A (fun j => ((q.1 j).val : Real.Angle)) q.2

theorem continuous_unitMark : Continuous (unitMark (V := V) A) := by
  have angle : Continuous (fun q : AngleUnitMarks (n/20) V =>
      fun j => ((q.1 j).val : Real.Angle)) :=
    continuous_pi fun j => Real.Angle.continuous_coe.comp
      (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst))
  exact (Equatorial.mark_quotient (E := V) A).continuous.comp (angle.prodMk continuous_snd)

theorem unitMark_surjective : Surjective (unitMark (V := V) A) := by
  rintro ⟨_,⟨⟨θ,l⟩,rfl⟩⟩
  let lift (j : Fin (n/20)) : Icc (-Real.pi) Real.pi :=
    ⟨(θ j).toReal,(θ j).neg_pi_lt_toReal.le,(θ j).toReal_le_pi⟩
  refine ⟨(lift,l),?_⟩
  have same : (fun j => ((lift j).val : Real.Angle))=θ :=
    funext fun j => Real.Angle.coe_toReal (θ j)
  change Equatorial.markOf A (fun j => ((lift j).val : Real.Angle)) l=_
  rw [same]
  rfl

theorem unitMark_eq_iff (q r : AngleUnitMarks (n/20) V) :
    unitMark A q=unitMark A r ↔
      (fun j => ((q.1 j).val : Real.Angle))=(fun j => ((r.1 j).val : Real.Angle)) ∧
        Submodule.span ℝ {(q.2:V)}=Submodule.span ℝ {(r.2:V)} :=
  Equatorial.mark_eq_iff A _ _ q.2 r.2

/-- Compactness of the lift, rather than a choice of representatives,
makes the quotient map proper after arbitrary parameter products. -/
theorem unitMark_product_proper {P : Type*} [TopologicalSpace P] :
    IsProperMap (Prod.map (id : P → P) (unitMark (V := V) A)) :=
  isProperMap_id.prodMap (continuous_unitMark A).isProperMap

theorem unitMark_product_closed {P : Type*} [TopologicalSpace P] :
    IsClosedMap (Prod.map (id : P → P) (unitMark (V := V) A)) :=
  (unitMark_product_proper A).isClosedMap

end CompactMarks

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance closedProjectiveIncidenceCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (x : M) (pulse : Icc lo hi)

local notation "Mk" => Equatorial.ProjectiveMark (E := Nrm x) z.oldRows
local notation "Units" => AngleUnitMarks (n/20) (Nrm x)
local notation "Root" => fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
  seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
local notation "Compression" => fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
  seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse

/-- The genuine projective root set, defined through all compact lifts.
No choice of angle or sign is made in the topology of this set. -/
def rootSet : Set (Par×Mk) :=
  (Prod.map id (unitMark z.oldRows)) ''
    {t : Par×Units | Root t.1 (angleUnitRepresentative t.2)}

theorem mem_rootSet_iff (a : Par) (k : Mk) :
    (a,k)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse ↔
      ∃ q : Units,Root a (angleUnitRepresentative q) ∧ unitMark z.oldRows q=k := by
  constructor
  · rintro ⟨⟨a',q⟩,hq,h⟩
    have ha : a'=a := congrArg Prod.fst h
    subst a'
    exact ⟨q,hq,congrArg Prod.snd h⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(a,q),hq,rfl⟩

/-- The full projective root graph is closed before deleting exceptions.
Local kernel frames pay continuity on the true moving kernel. -/
theorem rootSet_closed (κ : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ) :
    IsClosed (rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) := by
  apply unitMark_product_closed z.oldRows
  exact (isClosed_fixedSlowRoot_graph (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse κ frames).preimage
    (continuous_fst.prodMk (continuous_angleUnitRepresentative.comp continuous_snd))

/-- The parameter space remaining after the multiple and nonsimple
projective root exceptions are deleted. -/
abbrev Regular :=
  {a : Par // regularProjectiveRoots (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a}

local notation "Reg" => Regular seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse

def remainingRoots : Set (Reg×Mk) :=
  {t | (t.1.val,t.2)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse}

abbrev Incidence := remainingRoots seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse

local notation "Inc" => Incidence seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse

def projection (q : Inc) : Reg := q.val.1

theorem remainingRoots_closed (κ : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ) :
    IsClosed (remainingRoots seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) :=
  (rootSet_closed seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Compact marking makes the actual root projection proper on the
remaining parameter space, even though that space is noncompact. -/
theorem projection_proper (κ : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ) :
    IsProperMap (projection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) :=
  isProperMap_fst_of_compactSpace.restrict
    (remainingRoots_closed seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames)

theorem projection_injective :
    Injective (projection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) := by
  intro q r h
  have first : q.val.1=r.val.1 := h
  obtain ⟨uq,hq,eqQ⟩ := (mem_rootSet_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse _ _).mp q.property
  obtain ⟨ur,hr,eqR⟩ := (mem_rootSet_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse _ _).mp r.property
  have hr' : Root q.val.1.val (angleUnitRepresentative ur) := by rw [first]; exact hr
  have same := (q.val.1.property (angleUnitRepresentative uq) (Equatorial.left_ne_zero uq.2) hq).1
    (angleUnitRepresentative ur) (Equatorial.left_ne_zero ur.2) hr'
  have markeq : unitMark z.oldRows uq=unitMark z.oldRows ur :=
    (unitMark_eq_iff z.oldRows uq ur).mpr same
  exact Subtype.ext (Prod.ext first (eqQ.symm.trans (markeq.trans eqR)))

/-- The remaining discriminant is represented by its actual unique
root incidence as a closed embedded subspace. Smoothness and the normal
quotient are supplied separately by the native derivative calculation. -/
theorem projection_closedEmbedding (κ : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ) :
    Topology.IsClosedEmbedding (projection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (projection_proper seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames).continuous
    (projection_injective seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse)
    (projection_proper seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames).isClosedMap

def discriminant : Set Reg :=
  range (projection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse)

theorem discriminant_closed (κ : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ) :
    IsClosed (discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) :=
  (projection_proper seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames).isClosed_range

theorem compact_root_preimage (κ : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ)
    (K : Set Reg) (hK : IsCompact K) :
    IsCompact ((projection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) ⁻¹' K) :=
  (projection_proper seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames).isCompact_preimage hK

/-- A failed epimorphism has a nonzero left normal in the genuine
reference normal space, using its inherited Euclidean inner product. -/
theorem nononto_has_left_root (a : Par) (v : Ang) (bad : ¬Surjective (Compression a v)) :
    ∃ l : Nrm x,l≠0 ∧ Root a (v,l) := by
  let L := (Compression a v).range
  obtain ⟨y,hy⟩ : ∃ y : Nrm x,y∉L := by
    by_contra! full
    exact bad (fun u => full u)
  let l := y-L.starProjection y
  have hl : l≠0 := fun h => hy (L.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
  have ho : l∈Lᗮ := Submodule.sub_starProjection_mem_orthogonal (K := L) y
  exact ⟨l,hl,fun Q => (L.mem_orthogonal' l).mp ho _ ⟨Q,rfl⟩⟩

/-- Normalization retains the actual root, changing only its real
angular lift and its nonzero scalar representative. -/
theorem normalized_root (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Par) (v : Ang) (l : Nrm x) (hl : l≠0) (hit : Root a (v,l)) :
    ∃ q : Units,Root a (angleUnitRepresentative q) := by
  obtain ⟨q,hangle,hscale⟩ := exists_angleUnitRepresentative (f := f) x v l hl
  have lift : Root a ((angleUnitRepresentative q).1,l) :=
    (fixedSlowRoot_congr_lift (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse hf hs
      (angleUnitRepresentative q).1 hangle.symm).mp hit
  refine ⟨q,?_⟩
  change Root a ((angleUnitRepresentative q).1,(angleUnitRepresentative q).2)
  rw [hscale]
  exact (fixedSlowRoot.rescale_left (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
    (inv_ne_zero (norm_ne_zero_iff.mpr hl))).mpr lift

/-- The descended projective equation detects precisely failure of the
original compression at an original angle. -/
theorem rootSet_nonempty_iff (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Par) :
    (∃ k : Mk,(a,k)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) ↔
      ∃ v : Ang,¬Surjective (Compression a v) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨q,hq,_⟩ := (mem_rootSet_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a k).mp hk
    refine ⟨(angleUnitRepresentative q).1,?_⟩
    intro onto
    obtain ⟨Q,hQ⟩ := onto (q.2:Nrm x)
    have zero := hq Q
    change inner ℝ (q.2:Nrm x) (Compression a (angleUnitRepresentative q).1 Q)=0 at zero
    rw [hQ] at zero
    exact (real_inner_self_pos.mpr (Equatorial.left_ne_zero q.2)).ne' zero
  · rintro ⟨v,bad⟩
    obtain ⟨l,hl,hit⟩ := nononto_has_left_root seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a v bad
    obtain ⟨q,hq⟩ := normalized_root seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs a v l hl hit
    exact ⟨unitMark z.oldRows q,
      (mem_rootSet_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a _).mpr ⟨q,hq,rfl⟩⟩

/-- The complement of the remaining closed discriminant is exactly
the same all-angle surjective compression set. -/
theorem not_mem_discriminant_iff (hf : ∀ i,ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff Iₘ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε))
    (a : Reg) :
    a∉discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse ↔
      ∀ v : Ang,Surjective (Compression a.val v) := by
  have mem : a∈discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse ↔
      ∃ k : Mk,(a.val,k)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse := by
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨q.val.2,?_⟩
      have first : q.val.1=a := hq
      have hroot := q.property
      change (q.val.1.val,q.val.2)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse at hroot
      rw [first] at hroot
      exact hroot
    · rintro ⟨k,hk⟩
      exact ⟨⟨(a,k),hk⟩,rfl⟩
  rw [mem,rootSet_nonempty_iff seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hf hs]
  simp only [not_exists,not_not]

/-- No orientation or representative is needed to read the unique mark
continuously on the discriminant: continuity follows from the closed
embedding into the actual parameter space. -/
def uniqueMark (a : discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) : Mk :=
  (Classical.choose a.property).val.2

theorem uniqueMark_graph (a : discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) :
    (a.val.val,uniqueMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a)∈
      rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse := by
  let q : Inc := Classical.choose a.property
  have hq : projection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse q=a.val :=
    Classical.choose_spec a.property
  change (a.val.val,q.val.2)∈_
  have first : q.val.1=a.val := hq
  rw [← first]
  exact q.property

theorem uniqueMark_unique (a : discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse)
    (k : Mk) (hk : (a.val.val,k)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) :
    k=uniqueMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a := by
  let q : Inc := ⟨(a.val,k),hk⟩
  let r : Inc := Classical.choose a.property
  have hr : projection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse r=a.val :=
    Classical.choose_spec a.property
  have qr : q=r := projection_injective seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse hr.symm
  exact congrArg (fun s : Inc => s.val.2) qr

theorem uniqueMark_continuous (κ : ℝ)
    (frames : NativeOptionalFramesOn
      (E := CriticalEmbedding.E n) (H := CriticalEmbedding.E n) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (D := D) (metric := g) (code := code)
      raw z sf ds b m ρ θ d lo hi δ C ε κ) :
    Continuous (uniqueMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse) := by
  apply continuous_of_isClosed_graph
  have equal : (uniqueMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse).graph =
      {t : (discriminant seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse)×Mk |
        (t.1.val.val,t.2)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse} := by
    ext t
    constructor
    · intro h
      change uniqueMark seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse t.1=t.2 at h
      change (t.1.val.val,t.2)∈rootSet seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
      rw [← h]
      exact uniqueMark_graph seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse t.1
    · intro h
      exact (uniqueMark_unique seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse t.1 t.2 h).symm
  rw [equal]
  exact (rootSet_closed seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse κ frames).preimage
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

#print axioms unitMark_product_proper
#print axioms rootSet_closed
#print axioms projection_closedEmbedding
#print axioms not_mem_discriminant_iff
#print axioms uniqueMark_continuous

end CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

