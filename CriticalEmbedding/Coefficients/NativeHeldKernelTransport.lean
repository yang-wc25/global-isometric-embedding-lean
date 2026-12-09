import CriticalEmbedding.Coefficients.NativeHeldHomotopy
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Transport of the original held kernel to one frozen material kernel

For two surjective maps on the same material stress fiber, the first map
has its prescribed-metric right inverse. If the second map restricted
to that same complement is invertible, projection along the complement
gives an explicit bijection of kernels. The invertibility test lives in
the globally fixed space of named values. Compactness gives one time
mesh for all material points and angle lifts along the elected homotopy.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Set Matrix Function Filter MeasureTheory Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation HeldHomotopy
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section Step

variable {V F Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Projection onto the new kernel along the range of the old solve. -/
def stepMap (B : V →L[ℝ] F) (R : F →L[ℝ] V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - R.comp ((Ring.inverse (B.comp R)).comp B)

theorem stepMap_apply (B : V →L[ℝ] F) (R : F →L[ℝ] V) (v : V) :
    stepMap B R v = v-R (Ring.inverse (B.comp R) (B v)) := rfl

theorem stepMap_zero (B : V →L[ℝ] F) (R : F →L[ℝ] V) (unit : IsUnit (B.comp R)) (v : V) :
    B (stepMap B R v)=0 := by
  obtain ⟨u,hu⟩ := unit
  have right : (B.comp R)*Ring.inverse (B.comp R)=1 := by rw [← hu,Ring.inverse_unit,u.mul_inv]
  change B (v-R (Ring.inverse (B.comp R) (B v)))=0
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun right (B v)).symm

theorem stepMap_fixes (B : V →L[ℝ] F) (R : F →L[ℝ] V) (v : B.ker) :
    stepMap B R v=v.val := by
  rw [stepMap_apply,show B v=0 from v.property,map_zero,map_zero,sub_zero]

theorem stepMap_kills_solve (B : V →L[ℝ] F) (R : F →L[ℝ] V) (unit : IsUnit (B.comp R)) (f : F) :
    stepMap B R (R f)=0 := by
  obtain ⟨u,hu⟩ := unit
  have left : Ring.inverse (B.comp R)*(B.comp R)=1 := by rw [← hu,Ring.inverse_unit,u.inv_mul]
  rw [stepMap_apply]
  exact sub_eq_zero.mpr (congrArg R (DFunLike.congr_fun left f)).symm

/-- The reverse projection along exactly the same complement uses the
original right inverse and the old row, with no second inversion. -/
def kernelStep (A B : V →L[ℝ] F) (R : F →L[ℝ] V)
    (hR : ∀ y, A (R y)=y) (unit : IsUnit (B.comp R)) : A.ker ≃L[ℝ] B.ker :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v => ⟨stepMap B R v,stepMap_zero B R unit v⟩
    invFun := fun v => ⟨v.val-R (A v.val),by change A (v.val-R (A v.val))=0; rw [map_sub,hR,sub_self]⟩
    left_inv := by
      intro v
      apply Subtype.ext
      change stepMap B R v.val-R (A (stepMap B R v.val))=v.val
      rw [stepMap_apply,map_sub,show A v.val=0 from v.property,hR,zero_sub,map_neg]
      abel
    right_inv := by
      intro v
      apply Subtype.ext
      change stepMap B R (v.val-R (A v.val))=v.val
      rw [map_sub,stepMap_fixes,stepMap_kills_solve B R unit,sub_zero]
    map_add' := by intro v w; exact Subtype.ext ((stepMap B R).map_add v.val w.val)
    map_smul' := by intro t w; exact Subtype.ext ((stepMap B R).map_smul t w.val) }

theorem kernelStep_apply (A B : V →L[ℝ] F) (R : F →L[ℝ] V)
    (hR : ∀ y, A (R y)=y) (unit : IsUnit (B.comp R)) (v : A.ker) :
    (kernelStep A B R hR unit v : V) = stepMap B R v.val := rfl

/-- The comparison operator is smooth in the two inputs at every
invertible cross-reading, without a choice of bases in either kernel. -/
theorem stepMap_smoothAt (B : Z → V →L[ℝ] F) (R : Z → F →L[ℝ] V) (z : Z)
    (hB : ContDiffAt ℝ ∞ B z) (hR : ContDiffAt ℝ ∞ R z) (unit : IsUnit ((B z).comp (R z))) :
    ContDiffAt ℝ ∞ (fun y => stepMap (B y) (R y)) z := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨u,hu⟩ := unit
  have inv : ContDiffAt ℝ ∞ Ring.inverse ((B z).comp (R z)) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hinv : ContDiffAt ℝ ∞ (fun y : Z => Ring.inverse ((B y).comp (R y))) z := by
    change ContDiffAt ℝ ∞ ((Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) ∘ fun y : Z => (B y).comp (R y)) z
    exact inv.comp z (hB.clm_comp hR)
  exact contDiffAt_const.sub (hR.clm_comp (hinv.clm_comp hB))

/-- Explicit product, both as an operator on the ambient stress and
as a bijection between kernels. -/
def pathOperator (A : ℕ → V →L[ℝ] F) (R : ℕ → F →L[ℝ] V) : ℕ → V →L[ℝ] V
  | 0 => ContinuousLinearMap.id ℝ V
  | j+1 => (stepMap (A (j+1)) (R j)).comp (pathOperator A R j)

def kernelPath (A : ℕ → V →L[ℝ] F) (R : ℕ → F →L[ℝ] V)
    (right : ∀ j f, A j (R j f)=f) (unit : ∀ j, IsUnit ((A (j+1)).comp (R j))) :
    (N : ℕ) → (A 0).ker ≃L[ℝ] (A N).ker
  | 0 => ContinuousLinearEquiv.refl ℝ _
  | j+1 => (kernelPath A R right unit j).trans (kernelStep _ _ _ (right j) (unit j))

theorem kernelPath_apply (A : ℕ → V →L[ℝ] F) (R : ℕ → F →L[ℝ] V)
    (right : ∀ j f, A j (R j f)=f) (unit : ∀ j, IsUnit ((A (j+1)).comp (R j))) (N : ℕ)
    (v : (A 0).ker) : (kernelPath A R right unit N v : V) = pathOperator A R N v := by
  induction N with
  | zero => rfl
  | succ j ih =>
    change stepMap (A (j+1)) (R j) (kernelPath A R right unit j v) =
      stepMap (A (j+1)) (R j) (pathOperator A R j v)
    rw [ih]

theorem pathOperator_smoothAt (A : ℕ → Z → V →L[ℝ] F) (R : ℕ → Z → F →L[ℝ] V)
    (a : Z) (hA : ∀ j, ContDiffAt ℝ ∞ (A j) a) (hR : ∀ j, ContDiffAt ℝ ∞ (R j) a)
    (unit : ∀ j, IsUnit ((A (j+1) a).comp (R j a))) (N : ℕ) :
    ContDiffAt ℝ ∞ (fun y => pathOperator (fun j => A j y) (fun j => R j y) N) a := by
  induction N with
  | zero => exact contDiffAt_const
  | succ j ih => exact (stepMap_smoothAt _ _ _ (hA (j+1)) (hR j) (unit j)).clm_comp ih

end Step

section Mesh

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- A single finite mesh on a compact base for any good relation
containing a neighborhood of its time diagonal. -/
theorem diagonal_mesh (G : Set ((unitInterval × unitInterval) × K))
    (diagonal : ∀ s x, ((s,s),x)∈interior G) :
    ∃ (t : ℕ → unitInterval) (N : ℕ), t 0=0 ∧ t N=1 ∧ Monotone t ∧
      ∀ j x, ((t j,t (j+1)),x)∈G := by
  let B := (interior G)ᶜ
  let gap (z : (unitInterval × unitInterval) × K) := |(z.1.1:ℝ)-(z.1.2:ℝ)|
  have hc : Continuous gap := ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).abs
  have pos : ∀ z ∈ B, 0<gap z := by
    rintro ⟨⟨s,t⟩,x⟩ bad
    apply abs_pos.mpr
    intro h
    have he : s=t := Subtype.ext (sub_eq_zero.mp h)
    subst t
    exact bad (diagonal s x)
  have comp : IsCompact B := isOpen_interior.isClosed_compl.isCompact
  obtain ⟨δ,hδ,bound⟩ := comp.exists_forall_le' hc.continuousOn pos
  let t : ℕ → unitInterval := Set.Icc.addNSMul zero_le_one (δ/2)
  have hhalf := half_pos hδ
  have monot : Monotone t := Set.Icc.monotone_addNSMul zero_le_one hhalf.le
  obtain ⟨N,hN⟩ := Set.Icc.addNSMul_eq_right (a := (0:ℝ)) (b := 1) zero_le_one hhalf
  refine ⟨t,N,Subtype.ext (Set.Icc.addNSMul_zero zero_le_one),Subtype.ext (hN N le_rfl),monot,?_⟩
  intro j x
  apply interior_subset
  by_contra h
  have tooLarge := bound ((t j,t (j+1)),x) h
  have small := Set.Icc.abs_sub_addNSMul_le (a := (0:ℝ)) (b := 1) zero_le_one hhalf.le j
    (t := t (j+1)) ⟨monot (Nat.le_succ j),le_rfl⟩
  change δ≤|(t j:ℝ)-(t (j+1):ℝ)| at tooLarge
  rw [abs_sub_comm] at tooLarge
  exact (not_le_of_gt (small.trans_lt (half_lt_self hδ))) tooLarge

end Mesh

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {n : ℕ} {pos : 0<n}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "S" => SymmetricSquare E
local notation "Y" => StressCoordinateModel n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup S)
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ S)
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ S)

variable (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ)
  (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) {lo hi : ℝ}

local notation "Values" => (Fin (D.beforePulse+1) → ℝ)
local notation "Lifts" => HeldChartMark E (n/20)
local notation "Marks" => PaidMark n M lo hi
local notation "Param" => ((Probe D.atlas → ℝ) →L[ℝ] Values)
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "L" => originalPath D raw z m ρ θ d ds δ C code ε
local notation "Cpath" => modelPath b D raw z m ρ θ d ds δ C code ε
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (P : (Probe D.atlas → ℝ) →L[ℝ] (Fin (D.beforePulse+1) → ℝ))

def pathSolve (τ : ℝ) (k : Marks) : Values →L[ℝ] Old k.1 :=
  HeldSplitting.lift (stressMetricCLM g k.1) (L P τ k)

local notation "R" => pathSolve g D raw z m ρ θ d ds δ C code ε P

def displayedRead (c : M) (lo : ℝ) (y : Lifts × ℝ) : Y →L[ℝ] Values :=
  Cpath c lo P (y.1,timeClock y.2)

local notation "Display" => displayedRead b D raw z m ρ θ d ds δ C code ε P

def displayedSolve (c : M) (lo : ℝ) (y : Lifts × ℝ) : Values →L[ℝ] Y :=
  HeldSplitting.lift (stressChartMetric b c g y.1.1) (Display c lo y)

local notation "Solve" => displayedSolve b g D raw z m ρ θ d ds δ C code ε P

theorem displayedSolve_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c x : M) (hx : x∈(extChartAt I c).source)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (τ : ℝ)
    (onto : Surjective (L P τ (x,(fun j => (v j : Real.Angle)),s))) (y : Values) :
    originalStressFrame b c x hx (Solve c lo ((extChartAt I c x,v,s.val),τ) y) =
      R τ (x,(fun j => (v j : Real.Angle)),s) y := by
  let frame := originalStressFrame b c x hx
  exact HeldSplitting.lift_natural _ _ _ _ frame (ContinuousLinearEquiv.refl ℝ Values)
    (fun u w => (stressChartMetric_original b c g x hx u w).symm)
    (fun Q => (modelPath_original b D raw z m ρ θ d ds δ C code ε hf hs c x hx v s τ P Q).symm)
    (stressMetricForm_pos g x) onto y

theorem display_smoothAt (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (τ : ℝ)
    (onto : Surjective (L P τ (c,(fun j => (v j : Real.Angle)),s))) :
    let y : Lifts × ℝ := ((extChartAt I c c,v,s.val),τ)
    ContDiffAt ℝ ∞ (Display c lo) y ∧ ContDiffAt ℝ ∞ (Solve c lo) y := by
  let y : Lifts × ℝ := ((extChartAt I c c,v,s.val),τ)
  have hx := mem_extChartAt_source (I := I) c
  have ht := (extChartAt I c).map_source hx
  have hread : ContDiffAt ℝ ∞ (Display c lo) y :=
    (modelPath_clock_smooth b D raw z m ρ θ d ds δ C code ε hf hd hs c lo P).contDiffAt
      ((((isOpen_extChartAt_target (I := I) c).prod isOpen_univ).prod isOpen_univ).mem_nhds
        ⟨⟨ht,mem_univ _⟩,mem_univ _⟩)
  have hg : ContDiffAt ℝ ∞ (fun w : Lifts × ℝ => stressChartMetric b c g w.1.1) y :=
    (stressChartMetric_smoothAt b c g).comp y ((contDiff_fst.comp contDiff_fst).contDiffAt)
  let frame := originalStressFrame b c c hx
  have pos' (u : Y) (hu : u≠0) : 0<stressChartMetric b c g y.1.1 u u := by
    rw [stressChartMetric_original b c g c hx]
    exact stressMetricForm_pos g c _ (fun he => hu (frame.injective (he.trans (map_zero frame).symm)))
  have sur : Surjective (Display c lo y) := by
    intro f
    obtain ⟨Q,hQ⟩ := onto f
    refine ⟨frame.symm Q,?_⟩
    exact (modelPath_original b D raw z m ρ θ d ds δ C code ε hf hs c c hx v s τ P (frame.symm Q)).trans
      ((congrArg _ (frame.apply_symm_apply Q)).trans hQ)
  exact ⟨hread,HeldSplitting.lift_smoothAt _ _ y hg hread pos' sur⟩

/-- The compact interval of angle representatives covers the original
torus. The times found with these representatives work for every angle. -/
abbrev LiftedMark (n : ℕ) (M : Type*) (lo hi : ℝ) :=
  M × ((Fin (n/20) → Icc (-Real.pi) Real.pi) × Icc lo hi)

def toMark (k : LiftedMark n M lo hi) : Marks :=
  (k.1,(fun j => ((k.2.1 j:ℝ):Real.Angle)),k.2.2)

theorem toMark_surjective : Surjective (toMark (n := n) (M := M) (lo := lo) (hi := hi)) := by
  rintro ⟨x,θ,s⟩
  let v (j : Fin (n/20)) : Icc (-Real.pi) Real.pi := ⟨(θ j).toReal,(θ j).neg_pi_lt_toReal.le,(θ j).toReal_le_pi⟩
  refine ⟨(x,v,s),?_⟩
  have angles : (fun j => ((v j:ℝ):Real.Angle))=θ := funext fun _ => Real.Angle.coe_toReal _
  change (x,(fun j => ((v j:ℝ):Real.Angle)),s)=(x,θ,s)
  rw [angles]

local notation "K" => LiftedMark n M lo hi
local notation "Pair" => ((unitInterval × unitInterval) × K)

def cross (u : Pair) : Values →L[ℝ] Values :=
  (L P u.1.2 (toMark u.2)).comp (R u.1.1 (toMark u.2))

local notation "Cross" => cross g D raw z m ρ θ d ds δ C code ε P

private def liftCoords (c : M) (k : K) : Lifts :=
  (extChartAt I c k.1,(fun j => (k.2.1 j:ℝ)),k.2.2.val)

private theorem liftCoords_continuousAt (c : M) (k : K) (hx : k.1∈(extChartAt I c).source) :
    ContinuousAt (liftCoords (I := I) c) k := by
  have hm : ContinuousAt (fun u : K => extChartAt I c u.1) k :=
    ((continuousOn_extChartAt (I := I) c).continuousAt ((isOpen_extChartAt_source c).mem_nhds hx)).comp continuousAt_fst
  have hv : Continuous (fun k : K => fun j => (k.2.1 j:ℝ)) := continuous_pi fun j =>
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
  exact hm.prodMk (hv.continuousAt.prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt))

private theorem cross_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c : M) (u : Pair) (hx : u.2.1∈(extChartAt I c).source)
    (onto : Surjective (L P u.1.1 (toMark u.2))) :
    (Display c lo (liftCoords (I := I) c u.2,u.1.2.val)).comp
      (Solve c lo (liftCoords (I := I) c u.2,u.1.1.val))=Cross u := by
  ext y : 1
  let k := u.2
  let v := fun j => (k.2.1 j:ℝ)
  let coords := liftCoords (I := I) c k
  let w := Solve c lo (coords,u.1.1.val) y
  have read := modelPath_original b D raw z m ρ θ d ds δ C code ε hf hs c k.1 hx v k.2.2 u.1.2 P w
  have lift := displayedSolve_original b g D raw z m ρ θ d ds δ C code ε P hf hs c k.1 hx v k.2.2 u.1.1 onto y
  exact read.trans (congrArg (L P u.1.2 (toMark k)) lift)

include b in
theorem cross_continuous (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (onto : ∀ (τ : ℝ) (k : Marks), Surjective (L P τ k)) :
    Continuous (fun u : Pair => Cross u) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  let c := w.2.1
  let v := fun j => (w.2.2.1 j:ℝ)
  have hco : ContinuousAt (fun u : Pair => liftCoords (I := I) c u.2) w :=
    (liftCoords_continuousAt (I := I) c w.2 (mem_extChartAt_source (I := I) c)).comp continuousAt_snd
  have hs₁ : Continuous (fun u : Pair => u.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hs₂ : Continuous (fun u : Pair => u.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hread : ContinuousAt (Display c lo) (liftCoords (I := I) c w.2,w.1.2.val) :=
    (display_smoothAt b g D raw z m ρ θ d ds δ C code ε P hf hd hs c v w.2.2.2 w.1.2
      (onto _ _)).1.continuousAt
  have hsolve : ContinuousAt (Solve c lo) (liftCoords (I := I) c w.2,w.1.1.val) :=
    (display_smoothAt b g D raw z m ρ θ d ds δ C code ε P hf hd hs c v w.2.2.2 w.1.1
      (onto _ _)).2.continuousAt
  have h₀ := ContinuousAt.comp' (x := w) (g := Display c lo)
    (f := fun u : Pair => (liftCoords (I := I) c u.2,u.1.2.val)) hread (hco.prodMk hs₂.continuousAt)
  have h₁ := ContinuousAt.comp' (x := w) (g := Solve c lo)
    (f := fun u : Pair => (liftCoords (I := I) c u.2,u.1.1.val)) hsolve (hco.prodMk hs₁.continuousAt)
  apply (h₀.clm_comp h₁).congr_of_eventuallyEq
  have hx : ∀ᶠ u : Pair in 𝓝 w, u.2.1∈(extChartAt I c).source :=
    ((isOpen_extChartAt_source (I := I) c).preimage (continuous_fst.comp continuous_snd)).mem_nhds
      (mem_extChartAt_source (I := I) c)
  filter_upwards [hx] with u hu
  exact (cross_original b g D raw z m ρ θ d ds δ C code ε P hf hs c u hu (onto _ _)).symm

include b in
theorem path_mesh (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (onto : ∀ (τ : ℝ) (k : Marks), Surjective (L P τ k)) :
    ∃ (t : ℕ → unitInterval) (N : ℕ), t 0=0 ∧ t N=1 ∧ Monotone t ∧
      ∀ j (k : Marks), IsUnit ((L P (t (j+1)) k).comp (R (t j) k)) := by
  letI : CompleteSpace Values := FiniteDimensional.complete ℝ Values
  let G : Set Pair := {u | IsUnit (Cross u)}
  have hopen : IsOpen G := Units.isOpen.preimage (cross_continuous b g D raw z m ρ θ d ds δ C code ε P hf hd hs onto)
  have diag (s : unitInterval) (x : K) : ((s,s),x)∈interior G := by
    rw [hopen.interior_eq]
    change IsUnit (Cross ((s,s),x))
    have same : Cross ((s,s),x)=1 := by
      ext y : 1
      exact (HeldSplitting.lift_spec _ _ (stressMetricForm_pos g (toMark x).1) (onto s _) y).1
    rw [same]
    exact isUnit_one
  obtain ⟨t,N,h₀,h₁,monot,works⟩ := diagonal_mesh G diag
  refine ⟨t,N,h₀,h₁,monot,?_⟩
  intro j k
  obtain ⟨x,rfl⟩ := toMark_surjective k
  exact works j x

section Natural

variable {U V F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem stepMap_natural (e : U ≃L[ℝ] V) (B : V →L[ℝ] F) (B' : U →L[ℝ] F)
    («R» : F →L[ℝ] V) (R' : F →L[ℝ] U) (read : ∀ v, B' v=B (e v))
    (lift : ∀ f, e (R' f)=«R» f) (v : U) : e (stepMap B' R' v)=stepMap B «R» (e v) := by
  have crossEq : B'.comp R'=B.comp «R» := by
    ext f
    exact (read (R' f)).trans (congrArg B (lift f))
  rw [stepMap_apply,stepMap_apply,map_sub,crossEq,lift,read]

theorem pathOperator_natural (e : U ≃L[ℝ] V) (A : ℕ → V →L[ℝ] F) (A' : ℕ → U →L[ℝ] F)
    («R» : ℕ → F →L[ℝ] V) (R' : ℕ → F →L[ℝ] U) (read : ∀ j v, A' j v=A j (e v))
    (lift : ∀ j f, e (R' j f)=«R» j f) (v : U) (N : ℕ) :
    e (pathOperator A' R' N v)=pathOperator A «R» N (e v) := by
  induction N with
  | zero => rfl
  | succ j ih =>
    change e (stepMap _ _ (pathOperator A' R' j v))=stepMap _ _ (pathOperator A «R» j (e v))
    rw [stepMap_natural e (A (j+1)) (A' (j+1)) («R» j) (R' j) (read (j+1)) (lift j),ih]

end Natural

def originalComparison (t : ℕ → unitInterval) (N : ℕ) (k : Marks) : Old k.1 →L[ℝ] Old k.1 :=
  pathOperator (fun j => L P (t j) k) (fun j => R (t j) k) N

def chartComparison (c : M) (lo : ℝ) (t : ℕ → unitInterval) (N : ℕ) (y : Lifts) : Y →L[ℝ] Y :=
  pathOperator (fun j => Display c lo (y,t j)) (fun j => Solve c lo (y,t j)) N

local notation "OC" => originalComparison g D raw z m ρ θ d ds δ C code ε P
local notation "CC" => chartComparison b g D raw z m ρ θ d ds δ C code ε P

theorem chartComparison_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c x : M) (hx : x∈(extChartAt I c).source)
    (v : Fin (n/20) → ℝ) (s : Icc lo hi) (onto : ∀ τ (k : Marks), Surjective (L P τ k))
    (t : ℕ → unitInterval) (N : ℕ) (Q : Y) :
    originalStressFrame b c x hx (CC c lo t N (extChartAt I c x,v,s.val) Q) =
      OC t N (x,(fun j => (v j : Real.Angle)),s) (originalStressFrame b c x hx Q) :=
  pathOperator_natural (originalStressFrame b c x hx) _ _ _ _
    (fun j u => modelPath_original b D raw z m ρ θ d ds δ C code ε hf hs c x hx v s (t j) P u)
    (fun j y => displayedSolve_original b g D raw z m ρ θ d ds δ C code ε P hf hs c x hx v s (t j) (onto _ _) y) Q N

theorem chartComparison_smoothAt (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (onto : ∀ τ (k : Marks), Surjective (L P τ k))
    (t : ℕ → unitInterval) (N : ℕ) (unit : ∀ j (k : Marks), IsUnit ((L P (t (j+1)) k).comp (R (t j) k))) :
    ContDiffAt ℝ ∞ (CC c lo t N) (extChartAt I c c,v,s.val) := by
  let y : Lifts := (extChartAt I c c,v,s.val)
  let k : Marks := (c,(fun j => (v j : Real.Angle)),s)
  let frame := originalStressFrame b c c (mem_extChartAt_source (I := I) c)
  have smooth (j) := display_smoothAt b g D raw z m ρ θ d ds δ C code ε P hf hd hs c v s (t j) (onto _ k)
  apply pathOperator_smoothAt _ _ y (fun j => (smooth j).1.comp y (contDiffAt_id.prodMk contDiffAt_const))
    (fun j => (smooth j).2.comp y (contDiffAt_id.prodMk contDiffAt_const)) _ N
  intro j
  have eq : (Display c lo (y,t (j+1))).comp (Solve c lo (y,t j)) =
      (L P (t (j+1)) k).comp (R (t j) k) := by
    ext f : 1
    let w := Solve c lo (y,t j) f
    have read := modelPath_original b D raw z m ρ θ d ds δ C code ε hf hs c c (mem_extChartAt_source (I := I) c)
      v s (t (j+1)) P w
    have lift := displayedSolve_original b g D raw z m ρ θ d ds δ C code ε P hf hs c c
      (mem_extChartAt_source (I := I) c) v s (t j) (onto _ k) f
    exact read.trans (congrArg (L P (t (j+1)) k) lift)
  change IsUnit ((Display c lo (y,t (j+1))).comp (Solve c lo (y,t j)))
  rw [eq]
  exact unit j k

theorem originalComparison_iso (onto : ∀ τ (k : Marks), Surjective (L P τ k))
    (t : ℕ → unitInterval) (N : ℕ) (zero : t 0=0) (one : t N=1)
    (unit : ∀ j (k : Marks), IsUnit ((L P (t (j+1)) k).comp (R (t j) k)))
    (k : Marks) :
    let ref := heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1
    ∃ E : (Hold k).ker ≃L[ℝ] (Hold ref).ker, ∀ w, (E w).val=OC t N k w := by
  let A := fun j => L P (t j) k
  let solve := fun j => R (t j) k
  let ref := heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1
  have right (j f) : A j (solve j f)=f :=
    (HeldSplitting.lift_spec _ _ (stressMetricForm_pos g k.1) (onto _ _) f).1
  have eq₀ : A 0=Hold k := by
    change L P (t 0).val k=_
    rw [zero]
    exact originalPath_left D raw z m ρ θ d ds δ C code ε P 0 (by norm_num) k
  have eq₁ : A N=Hold ref := by
    change L P (t N).val k=_
    rw [one]
    exact originalPath_right D raw z m ρ θ d ds δ C code ε P 1 (by norm_num) k
  let kerOf := fun B : Old k.1 →L[ℝ] Values => B.ker
  let dom := (LinearEquiv.ofEq _ _ (congrArg kerOf eq₀.symm)).toContinuousLinearEquiv
  let cod := (LinearEquiv.ofEq _ _ (congrArg kerOf eq₁)).toContinuousLinearEquiv
  let transport := kernelPath A solve right (fun j => unit j k) N
  refine ⟨(dom.trans transport).trans cod,?_⟩
  intro w
  exact kernelPath_apply A solve right (fun j => unit j k) N (dom w)

/-- A smooth ambient extension restricts on every genuine kernel to an
isomorphism with the frozen kernel. The same finite product is used on
every material chart, every pulse, and every lift of the torus angles. -/
def ActualKernelComparison : Prop :=
  ∃ (P : Param) (t : ℕ → unitInterval) (N : ℕ), t 0=0 ∧ t N=1 ∧ Monotone t ∧
    (∀ k : Marks, let ref := heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1
       ∃ E : (Hold k).ker ≃L[ℝ] (Hold ref).ker,
         ∀ w, (E w).val=originalComparison g D raw z m ρ θ d ds δ C code ε P t N k w) ∧
    (∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi), ContDiffAt ℝ ∞
      (chartComparison b g D raw z m ρ θ d ds δ C code ε P c lo t N) (extChartAt I c c,v,s.val)) ∧
    ∀ (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
      originalStressFrame b c x hx
        (chartComparison b g D raw z m ρ θ d ds δ C code ε P c lo t N (extChartAt I c x,v,s.val) Q) =
      originalComparison g D raw z m ρ θ d ds δ C code ε P t N (x,(fun j => (v j:Real.Angle)),s)
        (originalStressFrame b c x hx Q)

/-- The original paid interval supplies the unstabilized bundle
comparison, without any hypothesis on a frame or a homotopy of units. -/
theorem original_kernel_comparison (sf : OldLine n → M → ℝ) (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a,
      ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε := by
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,works,paid⟩ := win
  refine ⟨a,ha,?_⟩
  intro e he
  have solved := (works e (by rw [abs_of_pos he.1]; exact he.2)).1
  have initial (k : Marks) : Surjective (originalIntegerHeld D raw z m ρ θ d ds δ C code e k) :=
    ((paid e he).2.2.2 k).1.1
  obtain ⟨u,onto⟩ := (ae_originalPath_surjective b D raw z m ρ θ d ds δ C code e large hf hd solved initial).exists
  let Q := familyParameter D u
  obtain ⟨t,N,h₀,h₁,mono,unit⟩ := path_mesh b g D raw z m ρ θ d ds δ C code e Q hf hd solved onto
  refine ⟨Q,t,N,h₀,h₁,mono,?_,?_,?_⟩
  · exact originalComparison_iso g D raw z m ρ θ d ds δ C code e Q onto t N h₀ h₁ unit
  · intro c v s
    exact chartComparison_smoothAt b g D raw z m ρ θ d ds δ C code e Q hf hd solved c v s onto t N unit
  · intro c x hx v s w
    exact chartComparison_original b g D raw z m ρ θ d ds δ C code e Q hf solved c x hx v s onto t N w

#print axioms kernelStep
#print axioms path_mesh
#print axioms originalComparison_iso
#print axioms original_kernel_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
