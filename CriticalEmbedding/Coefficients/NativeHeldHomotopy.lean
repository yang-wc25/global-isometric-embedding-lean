import CriticalEmbedding.Coefficients.NativeHeldLineCancellation
import CriticalEmbedding.Coefficients.JointFirstRank
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # An everywhere-surjective homotopy of the original held readings

The two endpoints have the same source, the original material stress
bundle, and the same named target. To interpolate them we use a finite
family of scalar-square readings separating every material stress.
The affine perturbation ranges over all maps of their values to the
named target. At every interior time it is a submersion onto the full
rectangular table. Rank loss costs one more than the held kernel rank.
The endpoint collars use the exact given and frozen held rows.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Set Matrix Function Filter MeasureTheory Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section Clock

private def timeBump : ContDiffBump (0:ℝ) := ⟨1/4,3/4,by norm_num,by norm_num⟩

/-- Use the entire interpolation parameter on a compact subinterval away
from either end. All subsequent evaluations are smooth across the collars. -/
def timeClock (s : ℝ) := 1-timeBump s

theorem timeClock_smooth : ContDiff ℝ ∞ timeClock := contDiff_const.sub timeBump.contDiff

theorem timeClock_mem (s : ℝ) : timeClock s ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr timeBump.le_one,sub_le_self _ timeBump.nonneg⟩

theorem timeClock_left (s : ℝ) (hs : |s|≤1/4) : timeClock s=0 := by
  have h := timeBump.one_of_mem_closedBall (x := s) (by
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,timeBump] using hs)
  simp [timeClock,h]

theorem timeClock_right (s : ℝ) (hs : 3/4≤s) : timeClock s=1 := by
  have h := timeBump.zero_of_le_dist (x := s) (by
    change 3/4≤dist s 0
    rw [Real.dist_eq,sub_zero]
    exact hs.trans (le_abs_self s))
  simp [timeClock,h]

end Clock

section Linear

variable {V G F X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every desired row variation extends across an injective joint
reading. The linear left inverse is used only at the point of the
submersion calculation. -/
theorem comp_read_onto (L : V →L[ℝ] G) (hL : Injective L) :
    Surjective (fun A : G →L[ℝ] F => A.comp L) := by
  intro T
  obtain ⟨R,hr⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  refine ⟨T.comp R.toContinuousLinearMap,?_⟩
  ext v
  exact congrArg T (DFunLike.congr_fun hr v)

def blend (L₀ L₁ : V →L[ℝ] F) (B : V →L[ℝ] G) (A : G →L[ℝ] F) (s : ℝ) : V →L[ℝ] F :=
  (1-s) • L₀+s • L₁+(s*(1-s)) • A.comp B

@[simp] theorem blend_zero (L₀ L₁ : V →L[ℝ] F) (B : V →L[ℝ] G) (A : G →L[ℝ] F) :
    blend L₀ L₁ B A 0=L₀ := by simp [blend]

@[simp] theorem blend_one (L₀ L₁ : V →L[ℝ] F) (B : V →L[ℝ] G) (A : G →L[ℝ] F) :
    blend L₀ L₁ B A 1=L₁ := by simp [blend]

def vertical (B : V →L[ℝ] G) (s : ℝ) : (G →L[ℝ] F) →L[ℝ] (V →L[ℝ] F) :=
  (s*(1-s)) • (ContinuousLinearMap.compL ℝ V G F).flip B

theorem blend_param (L₀ L₁ : V →L[ℝ] F) (B : V →L[ℝ] G) (s : ℝ) (A : G →L[ℝ] F) :
    HasFDerivAt (fun Z => blend L₀ L₁ B Z s) (vertical B s) A := by
  have h := (vertical (F := F) B s).hasFDerivAt (x := A)
  exact h.const_add ((1-s) • L₀+s • L₁)

theorem vertical_onto (B : V →L[ℝ] G) (hB : Injective B) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    Surjective (vertical (F := F) B s) := by
  intro H
  let k := s*(1-s)
  have hk : k≠0 := (mul_pos hs.1 (sub_pos.mpr hs.2)).ne'
  obtain ⟨A,hA⟩ := comp_read_onto B hB (k⁻¹ • H)
  refine ⟨A,?_⟩
  change A.comp B = k⁻¹ • H at hA
  calc
    k • (A.comp B) = k • (k⁻¹ • H) := congrArg (fun T : V →L[ℝ] F => k • T) hA
    _ = H := by rw [smul_smul,mul_inv_cancel₀ hk,one_smul]

theorem blend_smooth {U : Set X} (L₀ L₁ : X → V →L[ℝ] F) (B : X → V →L[ℝ] G)
    (A : X → G →L[ℝ] F) (s : X → ℝ)
    (h₀ : ContDiffOn ℝ ∞ L₀ U) (h₁ : ContDiffOn ℝ ∞ L₁ U)
    (hB : ContDiffOn ℝ ∞ B U) (hA : ContDiffOn ℝ ∞ A U) (hs : ContDiffOn ℝ ∞ s U) :
    ContDiffOn ℝ ∞ (fun x => blend (L₀ x) (L₁ x) (B x) (A x) (s x)) U :=
  (((contDiffOn_const.sub hs).smul h₀).add (hs.smul h₁)).add
    ((hs.mul (contDiffOn_const.sub hs)).smul (hA.clm_comp hB))

end Linear

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] : IsClosed (symmetricSquareRelations A : Set (A ⊗[ℝ] A)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] : NormedAddCommGroup (SymmetricSquare A) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations A)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {n : ℕ} {pos : 0<n}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Y" => StressCoordinateModel n
local notation "S" => SymmetricSquare E
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup S)
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ S)
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ S)

section Probes

variable (A : FiniteJetAtlas I M)

local notation "J" => FiniteJetParameters A Unit
private local instance probeAddGroup : AddCommGroup (FiniteJetParameters A Unit) :=
  (AtlasParameterInstances.group (N := Unit) A).toAddCommGroup
private local instance probeFinite : FiniteDimensional ℝ (FiniteJetParameters A Unit) := finiteJetParameters_finite A
private local instance probeFree : Module.Free ℝ (FiniteJetParameters A Unit) :=
  Module.Free.of_divisionRing ℝ (FiniteJetParameters A Unit)

def jetBasis := Module.finBasis ℝ (FiniteJetParameters A Unit)

abbrev Atom := Fin (Module.finrank ℝ (FiniteJetParameters A Unit))
abbrev Probe := Atom A ⊕ (Atom A × Atom A)

/-- Single basis directions and their pairwise sums all come from the
one finite material scalar family. -/
def jetProbe : Probe A → J
  | .inl i => jetBasis A i
  | .inr (i,j) => jetBasis A i+jetBasis A j

def probeScalar (l : Probe A) : M → ℝ := finiteJetField A (jetProbe A l) ()

theorem probeScalar_smooth (l : Probe A) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (probeScalar A l) :=
  finiteJetField_contMDiff A _ _

def readFirst (x : M) : J →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  let last := ContinuousLinearMap.snd ℝ ℝ (TangentSpace I x →L[ℝ] ℝ)
  let pick : (Unit → ℝ × (TangentSpace I x →L[ℝ] ℝ)) →L[ℝ] (ℝ × (TangentSpace I x →L[ℝ] ℝ)) :=
    ContinuousLinearMap.proj ()
  last.comp (pick.comp (finiteFirstJetCLM A x))

theorem readFirst_onto (x : M) : Surjective (readFirst A x) := by
  intro v
  obtain ⟨t,ht⟩ := finiteJetField_firstJet_surjective (ι := Unit) A x (fun _ => ((0:ℝ),v))
  exact ⟨t,congrArg Prod.snd (congrFun ht ())⟩

def originalProbes (x : M) : Old x →L[ℝ] (Probe A → ℝ) :=
  ContinuousLinearMap.pi (fun l => NativeStress.originalSquare (I := I) x (mvfderiv I (probeScalar A l) x))

/-- Pointwise injectivity uses the original tensor-to-quadratic-form
injection and polarization on the scalar-parameter basis. -/
theorem originalProbes_injective (x : M) : Injective (originalProbes A x) := by
  change Injective (originalProbes A x).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro stress null
  let Q := Stress.referenceNormalSprayStressQuadratic I M x stress
  let T := Q.comp (readFirst A x).toLinearMap
  have test (l : Probe A) : T (jetProbe A l)=0 := congrFun null l
  have pol : T.polarBilin = 0 := by
    apply (jetBasis A).ext
    intro i
    apply (jetBasis A).ext
    intro j
    change T ((jetBasis A i)+(jetBasis A j))-T (jetBasis A i)-T (jetBasis A j)=0
    rw [show T (jetBasis A i+jetBasis A j)=0 from test (.inr (i,j)),
      show T (jetBasis A i)=0 from test (.inl i),show T (jetBasis A j)=0 from test (.inl j)]
    norm_num
  have zero (v : TangentSpace I x →L[ℝ] ℝ) : Q v=0 := by
    obtain ⟨a,rfl⟩ := readFirst_onto A x v
    have h := DFunLike.congr_fun (DFunLike.congr_fun pol a) a
    change T.polarBilin a a=0 at h
    rw [QuadraticMap.polarBilin_apply_apply,T.polar_self,two_smul] at h
    change T a=0
    linarith
  apply (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) x).1
  rw [map_zero]
  ext v
  exact zero v

variable (b : Module.Basis (Fin n) ℝ E) (c : M)

/-- The same scalar probes evaluated on the actual inverse material
stress frame, extended in the entire open material chart. -/
def chartProbes (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E) (c : M) (y : E) :
    Y →L[ℝ] (Probe A → ℝ) :=
  ContinuousLinearMap.pi (fun l : Probe A => heldChartSquare (I := I) b c (probeScalar A l) y)

theorem chartProbes_original (x : M) (hx : x∈(extChartAt I c).source) (v : Y) :
    chartProbes A b c (extChartAt I c x) v = originalProbes A x (originalStressFrame b c x hx v) := by
  funext l
  exact heldChartSquare_original (I := I) b c _ (probeScalar_smooth A l) x hx v

theorem chartProbes_injective (y : E) (hy : y∈(extChartAt I c).target) :
    Injective (chartProbes A b c y) := by
  let e := extChartAt I c
  have hx := e.map_target hy
  have eq (v) : chartProbes A b c y v = originalProbes A (e.symm y) (originalStressFrame b c _ hx v) := by
    conv_lhs => rw [← e.right_inv hy]
    exact chartProbes_original A b c _ hx v
  intro v w h
  exact (originalStressFrame b c (e.symm y) hx).injective (originalProbes_injective A _ ((eq v).symm.trans (h.trans (eq w))))

theorem chartProbes_smooth :
    ContDiffOn ℝ ∞ (chartProbes A b c) (extChartAt I c).target := by
  let L : (Probe A → Y →L[ℝ] ℝ) →L[ℝ] (Y →L[ℝ] (Probe A → ℝ)) :=
    LinearMap.toContinuousLinearMap {
      toFun := ContinuousLinearMap.pi
      map_add' := by intro f g; ext v l; rfl
      map_smul' := by intro t f; ext v l; rfl }
  exact L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun l =>
    heldChartSquare_smooth (I := I) b c _ (probeScalar_smooth A l))

end Probes

section MatrixCharts

variable {X V₀ F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {d q p : ℕ}

/-- A genuine matrix chart for arbitrary operators on the stress model. -/
def table (b : Module.Basis (Fin d) ℝ V₀) : (V₀ →L[ℝ] (Fin q → ℝ)) ≃L[ℝ] RectBlock q d := by
  let entries : Matrix (Fin q) (Fin d) ℝ ≃ₗ[ℝ] RectBlock q d :=
    { toFun := fun A i j => A i j
      invFun := Matrix.of
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let linear := (LinearMap.toContinuousLinearMap :
    (V₀ →ₗ[ℝ] (Fin q → ℝ)) ≃ₗ[ℝ] (V₀ →L[ℝ] (Fin q → ℝ))).symm
  exact ((linear.trans (LinearMap.toMatrix b (Pi.basisFun ℝ (Fin q)))).trans entries).toContinuousLinearEquiv

theorem table_rank (b : Module.Basis (Fin d) ℝ V₀) (L : V₀ →L[ℝ] (Fin q → ℝ)) :
    (Matrix.of (table b L)).rank = Module.finrank ℝ L.toLinearMap.range := by
  change (LinearMap.toMatrix b (Pi.basisFun ℝ (Fin q)) L.toLinearMap).rank = _
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ (Fin q)) b,Matrix.toLin_toMatrix]

theorem table_onto (b : Module.Basis (Fin d) ℝ V₀) (L : V₀ →L[ℝ] (Fin (q+1) → ℝ))
    (h : ¬ (Matrix.of (table b L)).rank≤q) : Surjective L := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun,← table_rank b L]
  have up := Matrix.rank_le_card_height (Matrix.of (table b L))
  rw [Fintype.card_fin] at up
  omega

/-- All simultaneous failures in an interior chart have null parameter
projection. The vertical derivative comes from the global parameter
on the full probe-value space. -/
theorem chart_blend_ae (b : Module.Basis (Fin d) ℝ V₀)
    (coords : (Fin p → ℝ) ≃L[ℝ] (G →L[ℝ] (Fin (q+1) → ℝ)))
    (U : Set X) (hU : IsOpen U) (source frozen : X → V₀ →L[ℝ] (Fin (q+1) → ℝ))
    (B : X → V₀ →L[ℝ] G) (s : X → ℝ)
    (h₀ : ContDiffOn ℝ ∞ source U) (h₁ : ContDiffOn ℝ ∞ frozen U)
    (hB : ContDiffOn ℝ ∞ B U) (hs : ContDiffOn ℝ ∞ s U)
    (inj : ∀ x∈U, Injective (B x)) (interior : ∀ x∈U, s x∈Ioo (0:ℝ) 1)
    (fee : Module.finrank ℝ X < d-q) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ x∈U,
      Surjective (blend (source x) (frozen x) (B x) (coords t) (s x)) := by
  let L := fun (t : Fin p → ℝ) (x : X) => blend (source x) (frozen x) (B x) (coords t) (s x)
  let read := fun z : (Fin p → ℝ) × X => table b (L z.1 z.2)
  have lift (g : X → V₀ →L[ℝ] (Fin (q+1) → ℝ)) (hg : ContDiffOn ℝ ∞ g U) :
      ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × X => g z.2) (univ ×ˢ U) :=
    hg.comp contDiffOn_snd (fun _ hz => hz.2)
  have smooth : ContDiffOn ℝ ∞ read (univ ×ˢ U) := (table b).contDiff.comp_contDiffOn
    (blend_smooth _ _ _ _ _ (lift _ h₀) (lift _ h₁)
      (hB.comp contDiffOn_snd (fun _ hz => hz.2))
      (coords.contDiff.comp contDiff_fst).contDiffOn (hs.comp contDiffOn_snd (fun _ hz => hz.2)))
  have sub (t : Fin p → ℝ) (x : X) (hx : x∈U) :
      Surjective (fderiv ℝ (fun v => read (v,x)) t) := by
    let J := (table b).toContinuousLinearMap.comp ((vertical (B x) (s x)).comp coords.toContinuousLinearMap)
    have h : HasFDerivAt (fun v => read (v,x)) J t :=
      (table b).toContinuousLinearMap.hasFDerivAt.comp t
        ((blend_param (source x) (frozen x) (B x) (s x) (coords t)).comp t coords.toContinuousLinearMap.hasFDerivAt)
    rw [h.fderiv]
    exact (table b).surjective.comp ((vertical_onto (B x) (inj x hx) (s x) (interior x hx)).comp coords.surjective)
  have bound : Module.finrank ℝ X < (q+1-q)*(d-q) := by simpa using fee
  have null := jointFirstRankProjectionNull U hU read smooth sub bound
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with t good
  intro x hx
  exact table_onto b _ (fun low => good ⟨x,hx,low⟩)

end MatrixCharts

section Original

variable (b : Module.Basis (Fin n) ℝ E) (D : NativeInventory I M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) {lo hi : ℝ}

local notation "Values" => (Fin (D.beforePulse+1) → ℝ)
local notation "Lifts" => HeldChartMark E (n/20)
local notation "Marks" => PaidMark n M lo hi
local notation "Param" => ((Probe D.atlas → ℝ) →L[ℝ] Values)
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "Hchart" => fun c => nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

def plainValues (q : ℕ) : EuclideanSpace ℝ (Fin q) ≃L[ℝ] (Fin q → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toContinuousLinearEquiv

def plainChart (c : M) (y : Lifts) : Y →L[ℝ] Values :=
  (plainValues _).toContinuousLinearMap.comp (Hchart c y)

theorem plainChart_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c x : M) (hx : x∈(extChartAt I c).source)
    (angle : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y) :
    plainChart b D raw z m ρ θ d ds δ C code ε c (extChartAt I c x,angle,s.val) Q =
      Hold (x,(fun i => (angle i : Real.Angle)),s) (originalStressFrame b c x hx Q) := by
  funext i
  exact nativeIntegerHeldChart_original b c D raw z m ρ θ d ds δ C code ε hf hs x hx angle s Q i

def familyParameter : (Fin (Module.finrank ℝ Param) → ℝ) ≃L[ℝ] Param :=
  (Module.finBasis ℝ Param).equivFun.symm.toContinuousLinearEquiv

/-- No choice of a pulse from an empty interval is needed: the input
mark itself supplies the two endpoint inequalities. -/
def originalPath (P : Param) (s : ℝ) (k : Marks) : Old k.1 →L[ℝ] Values :=
  let ref := heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1
  blend (Hold k) (Hold ref) (originalProbes D.atlas k.1) P (timeClock s)

theorem originalPath_left (P : Param) (s : ℝ) (hs : |s|≤1/4) (k : Marks) :
    originalPath D raw z m ρ θ d ds δ C code ε P s k = Hold k := by
  simp [originalPath,timeClock_left s hs]

theorem originalPath_right (P : Param) (s : ℝ) (hs : 3/4≤s) (k : Marks) :
    originalPath D raw z m ρ θ d ds δ C code ε P s k =
      Hold (heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1) := by
  simp [originalPath,timeClock_right s hs]

include b in
/-- The complete mark underlying the Schur count includes one real
homotopy time in addition to the full angular torus and the pulse. -/
theorem chart_fee (large : 4≤n) :
    Module.finrank ℝ (Lifts × ℝ) < (n+1).choose 2-D.beforePulse := by
  change Module.finrank ℝ ((E × ((Fin (n/20) → ℝ) × ℝ)) × ℝ) < _
  have dimE : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b
  simp only [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_self,dimE]
  have hD := D.heldCount
  have h := stressHeldCount pos
  omega

def chartDomain (c : M) : Set (Lifts × ℝ) :=
  ((extChartAt I c).target ×ˢ univ) ×ˢ Ioo 0 1

def modelPath (c : M) (lo : ℝ) (P : Param) (w : Lifts × ℝ) : Y →L[ℝ] Values :=
  let f := plainChart b D raw z m ρ θ d ds δ C code ε c
  blend (f w.1) (f (w.1.1,0,lo)) (chartProbes D.atlas b c w.1.1) P w.2

theorem chart_path_ae (large : 4≤n) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (c : M) (lo : ℝ) :
    ∀ᵐ u ∂(volume : Measure (Fin (Module.finrank ℝ Param) → ℝ)), ∀ w∈chartDomain (n := n) (I := I) c,
      Surjective (modelPath b D raw z m ρ θ d ds δ C code ε c lo (familyParameter D u) w) := by
  let U := chartDomain (n := n) (I := I) c
  let f := plainChart b D raw z m ρ θ d ds δ C code ε c
  let fixed (w : Lifts × ℝ) : Lifts := (w.1.1,0,lo)
  have smooth : ContDiffOn ℝ ∞ f ((extChartAt I c).target ×ˢ univ) :=
    contDiffOn_const.clm_comp (nativeIntegerHeldChart_smooth b c D raw z m ρ θ d ds δ C code ε hf hd hs)
  have hfixed : ContDiff ℝ ∞ fixed := (contDiff_fst.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_const)
  let Ybasis := (EuclideanSpace.basisFun (Fin ((n+1).choose 2)) ℝ).toBasis
  exact chart_blend_ae Ybasis (familyParameter D) U
    ((isOpen_extChartAt_target (I := I) c).prod isOpen_univ |>.prod isOpen_Ioo)
    (fun w => f w.1) (fun w => f (fixed w)) (fun w => chartProbes D.atlas b c w.1.1)
    Prod.snd (smooth.comp contDiffOn_fst (fun _ h => h.1))
    (smooth.comp hfixed.contDiffOn (fun _ h => ⟨h.1.1,mem_univ _⟩))
    ((chartProbes_smooth D.atlas b c).comp (contDiff_fst.comp contDiff_fst).contDiffOn (fun _ h => h.1.1))
    contDiffOn_snd (fun w hw => chartProbes_injective D.atlas b c w.1.1 hw.1.1)
    (fun _ hw => hw.2) (chart_fee b D large)

/-- Evaluate the interpolant in a chart, including at the boundary of
the pulse interval. The chart representative and the original reading
apply to the identical tensor. -/
theorem modelPath_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols) (c x : M) (hx : x∈(extChartAt I c).source)
    (angle : Fin (n/20) → ℝ) (s : Icc lo hi) (τ : ℝ) (P : Param) (Q : Y) :
    modelPath b D raw z m ρ θ d ds δ C code ε c lo P ((extChartAt I c x,angle,s.val),timeClock τ) Q =
      originalPath D raw z m ρ θ d ds δ C code ε P τ (x,(fun i => (angle i : Real.Angle)),s)
        (originalStressFrame b c x hx Q) := by
  let left := plainChart b D raw z m ρ θ d ds δ C code ε c
  let t := timeClock τ
  let ref : Icc lo hi := ⟨lo,le_rfl,s.property.1.trans s.property.2⟩
  have start := plainChart_original b D raw z m ρ θ d ds δ C code ε hf hs c x hx angle s Q
  have finish := plainChart_original b D raw z m ρ θ d ds δ C code ε hf hs c x hx 0 ref Q
  have angle0 : (fun j : Fin (n/20) => ((0 : Fin (n/20) → ℝ) j : Real.Angle))=0 := by ext; simp
  rw [angle0] at finish
  have probe := chartProbes_original D.atlas b c x hx Q
  change (1-t) • (left (extChartAt I c x,angle,s.val) Q)+t • (left (extChartAt I c x,0,lo) Q)+
      (t*(1-t)) • P (chartProbes D.atlas b c (extChartAt I c x) Q) = _
  rw [start,finish,probe] <;> rfl

/-- Smoothness of the actual selected homotopy in every full angular,
material and pulse chart, including across the constant endpoint collars. -/
theorem modelPath_clock_smooth (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (c : M) (lo : ℝ) (P : Param) :
    ContDiffOn ℝ ∞ (fun w : Lifts × ℝ => modelPath b D raw z m ρ θ d ds δ C code ε c lo P (w.1,timeClock w.2))
      (((extChartAt I c).target ×ˢ univ) ×ˢ univ) := by
  let f := plainChart b D raw z m ρ θ d ds δ C code ε c
  let fixed (w : Lifts × ℝ) : Lifts := (w.1.1,0,lo)
  have smooth : ContDiffOn ℝ ∞ f ((extChartAt I c).target ×ˢ univ) :=
    contDiffOn_const.clm_comp (nativeIntegerHeldChart_smooth b c D raw z m ρ θ d ds δ C code ε hf hd hs)
  have hfixed : ContDiff ℝ ∞ fixed := (contDiff_fst.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_const)
  exact blend_smooth _ _ _ _ _ (smooth.comp contDiffOn_fst (fun _ h => h.1))
    (smooth.comp hfixed.contDiffOn (fun _ h => ⟨h.1.1,mem_univ _⟩))
    ((chartProbes_smooth D.atlas b c).comp (contDiff_fst.comp contDiff_fst).contDiffOn (fun _ h => h.1.1))
    contDiffOn_const (timeClock_smooth.comp contDiff_snd).contDiffOn

include b in
/-- A single original perturbation works in the entire material family,
for the full torus, the closed pulse interval, and every homotopy time.
Only the two endpoint stacks have to be onto. They are both true marks
of the input family, independently of any transversality selection. -/
theorem ae_originalPath_surjective (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (onto : ∀ k : Marks, Surjective (Hold k)) :
    ∀ᵐ u ∂(volume : Measure (Fin (Module.finrank ℝ Param) → ℝ)), ∀ (τ : ℝ) (k : Marks),
      Surjective (originalPath D raw z m ρ θ d ds δ C code ε (familyParameter D u) τ k) := by
  have hall := (ae_all_iff.mpr (fun c : D.atlas.centers =>
    chart_path_ae b D raw z m ρ θ d ds δ C code ε large hf hd hs c.val lo))
  filter_upwards [hall] with u hu
  intro τ k
  let P := familyParameter D u
  rcases k with ⟨x,angle,s⟩
  let mark : Marks := (x,angle,s)
  let ref := heldReferenceMark n (s.property.1.trans s.property.2) x
  obtain ⟨h0,h1⟩ := timeClock_mem τ
  by_cases zero : timeClock τ=0
  · simpa only [originalPath,zero,blend_zero] using onto mark
  by_cases one : timeClock τ=1
  · simpa only [originalPath,one,blend_one,ref,heldReferenceMark] using onto ref
  let v := fun j => (angle j).toReal
  have angle_eq : (fun j => (v j : Real.Angle))=angle := funext fun _ => Real.Angle.coe_toReal _
  obtain ⟨c,hx,_⟩ := D.atlas.covers x
  let frame := originalStressFrame b c.val x hx
  have ht : timeClock τ∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne h0 (Ne.symm zero),lt_of_le_of_ne h1 one⟩
  have chart := hu c ((extChartAt I c.val x,v,s.val),timeClock τ)
    ⟨⟨(extChartAt I c.val).map_source hx,mem_univ _⟩,ht⟩
  intro y
  obtain ⟨Q,hQ⟩ := chart y
  refine ⟨frame Q,?_⟩
  have read := modelPath_original b D raw z m ρ θ d ds δ C code ε hf hs c.val x hx v s τ P Q
  rw [angle_eq] at read
  exact read.symm.trans hQ

/-- The homotopy and its smooth chart extensions refer to the selected
same integer tuple and coupling. It is a consequence of the paid
window and uses no additional bundle homotopy or rank assumption. -/
theorem original_surjective_homotopy (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (sf : OldLine n → M → ℝ) (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a, ∃ P : Param,
      (∀ (τ : ℝ) (k : Marks), Surjective (originalPath D raw z m ρ θ d ds δ C code ε P τ k)) ∧
      (∀ (τ : ℝ), |τ|≤1/4 → ∀ k : Marks, originalPath D raw z m ρ θ d ds δ C code ε P τ k =
        originalIntegerHeld D raw z m ρ θ d ds δ C code ε k) ∧
      (∀ (τ : ℝ), 3/4≤τ → ∀ k : Marks, originalPath D raw z m ρ θ d ds δ C code ε P τ k =
        originalIntegerHeld D raw z m ρ θ d ds δ C code ε
          (heldReferenceMark n (k.2.2.property.1.trans k.2.2.property.2) k.1)) ∧
      ∀ c : M, ContDiffOn ℝ ∞
        (fun w : Lifts × ℝ => modelPath b D raw z m ρ θ d ds δ C code ε c lo P (w.1,timeClock w.2))
        (((extChartAt I c).target ×ˢ univ) ×ˢ univ) := by
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,works,paid⟩ := win
  refine ⟨a,ha,?_⟩
  intro e he
  have solved := (works e (by rw [abs_of_pos he.1]; exact he.2)).1
  have onto (k : Marks) : Surjective (originalIntegerHeld D raw z m ρ θ d ds δ C code e k) :=
    ((paid e he).2.2.2 k).1.1
  obtain ⟨u,hu⟩ := (ae_originalPath_surjective b D raw z m ρ θ d ds δ C code e large hf hd solved onto).exists
  let P := familyParameter D u
  exact ⟨P,hu,fun s hs k => originalPath_left D raw z m ρ θ d ds δ C code e P s hs k,
    fun s hs k => originalPath_right D raw z m ρ θ d ds δ C code e P s hs k,
    fun c => modelPath_clock_smooth b D raw z m ρ θ d ds δ C code e hf hd solved c lo P⟩

end Original

#print axioms originalProbes_injective
#print axioms chart_blend_ae
#print axioms ae_originalPath_surjective
#print axioms original_surjective_homotopy

end CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
