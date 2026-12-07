import CriticalEmbedding.Coefficients.Continuation.CommonElection
import CriticalEmbedding.Coefficients.Continuation.AncillaryVerticalRank
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Independent ordinary squares in the actual parameter family

The quadratic equations used in C04 and C05 are singular at vectors in the
radical of the witness form.  At those points a coordinate linear equation
contains the singular incidence and has a nonzero derivative.  This file
constructs that finite cover and proves the simultaneous derivative rank and
null parameter projection for the actual family of ordinary firsts.

There is no normal-chart or codimension hypothesis in the projection theorem:
one independent ordinary first supplies one real equation.  The source `X`
includes all material and projective witness coordinates, so its full dimension
must be paid.  The construction of the stress witness charts and the numerical
bound on their dimensions remain separate upstream obligations.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set MeasureTheory Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real continuous bilinear form, without a positivity assumption. -/
abbrev OrdinaryBilinearForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- `none` retains the original square.  `some i` is used only on a
singular part of the incidence and reads the fixed coordinate vector `b i`. -/
def ordinaryQuadricBranch {ι : Type*} (b : ι → E) (mode : Option ι)
    (Q : OrdinaryBilinearForm E) (x : E) : ℝ :=
  match mode with
  | none => Q x x
  | some i => Q x (b i)

/-- The genuine derivative in the ordinary first, including both slots. -/
def ordinaryQuadricBranchDerivative {ι : Type*} (b : ι → E) (mode : Option ι)
    (Q : OrdinaryBilinearForm E) (x : E) : E →L[ℝ] ℝ :=
  match mode with
  | none => Q x + Q.flip x
  | some i => Q.flip (b i)

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_ordinaryQuadricBranch {ι : Type*} (b : ι → E)
    (mode : Option ι) (Q : OrdinaryBilinearForm E) (x : E) :
    HasFDerivAt (ordinaryQuadricBranch b mode Q)
      (ordinaryQuadricBranchDerivative b mode Q x) x := by
  cases mode with
  | none =>
      change HasFDerivAt (fun y => Q y y) (Q x + Q.flip x) x
      have hQ : HasFDerivAt (fun y : E => Q y) Q x := Q.hasFDerivAt
      have hid : HasFDerivAt (id : E → E) (ContinuousLinearMap.id ℝ E) x :=
        hasFDerivAt_id x
      simpa only [ContinuousLinearMap.comp_id, id_eq] using! hQ.clm_apply hid
  | some i =>
      exact (Q.flip (b i)).hasFDerivAt

/-- A nonzero scalar functional is onto; this also covers zero-dimensional
ambient spaces, since in that case the nonzero premise cannot hold. -/
theorem ordinaryFunctional_surjective (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    Function.Surjective L := by
  have hex : ∃ v : E, L v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hL
    ext v
    exact h v
  obtain ⟨v, hv⟩ := hex
  intro t
  refine ⟨(t / L v) • v, ?_⟩
  simp [map_smul, smul_eq_mul, hv]

/-- A finite basis gives a finite menu of linear equations for the radical
part.  No direction is selected separately for every point of the quadric. -/
theorem exists_nonzero_ordinaryCoordinate {ι : Type*} (b : Basis ι ℝ E)
    (Q : OrdinaryBilinearForm E) (hQ : Q ≠ 0) :
    ∃ i : ι, Q.flip (b i) ≠ 0 := by
  by_contra h
  push_neg at h
  apply hQ
  ext x y
  have hx : (Q x).toLinearMap = 0 := by
    apply b.ext
    intro i
    exact DFunLike.congr_fun (h i) x
  exact DFunLike.congr_fun hx y

/-- Every zero of a nonzero symmetric form belongs to at least one member
of the finite menu, with a nonzero genuine derivative in the ordinary first. -/
theorem ordinaryQuadric_zero_has_regular_branch {ι : Type*} (b : Basis ι ℝ E)
    (Q : OrdinaryBilinearForm E) (hQ : Q ≠ 0)
    (hsymm : ∀ u v : E, Q u v = Q v u) (x : E) (hx : Q x x = 0) :
    ∃ mode : Option ι, ordinaryQuadricBranch b mode Q x = 0 ∧
      ordinaryQuadricBranchDerivative b mode Q x ≠ 0 := by
  by_cases hrad : Q x = 0
  · obtain ⟨i, hi⟩ := exists_nonzero_ordinaryCoordinate b Q hQ
    refine ⟨some i, ?_, hi⟩
    change Q x (b i) = 0
    rw [hrad]
    rfl
  · refine ⟨none, hx, ?_⟩
    intro hzero
    apply hrad
    ext v
    change Q x v = 0
    have h : Q x v + Q v x = 0 := DFunLike.congr_fun hzero v
    rw [← hsymm x v] at h
    linarith

section IndependentBlocks

variable {ι J : Type*} [Fintype J]

/-- Each ordinary scalar first has its own input block. -/
def ordinaryQuadricEquations (b : ι → E) (mode : J → Option ι)
    (Q : OrdinaryBilinearForm E) (x : J → E) : J → ℝ :=
  fun j => ordinaryQuadricBranch b (mode j) Q (x j)

def ordinaryQuadricDerivative (b : ι → E) (mode : J → Option ι)
    (Q : OrdinaryBilinearForm E) (x : J → E) : (J → E) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    (ordinaryQuadricBranchDerivative b (mode j) Q (x j)).comp
      (ContinuousLinearMap.proj j)

theorem hasFDerivAt_ordinaryQuadricEquations (b : ι → E) (mode : J → Option ι)
    (Q : OrdinaryBilinearForm E) (x : J → E) :
    HasFDerivAt (ordinaryQuadricEquations b mode Q)
      (ordinaryQuadricDerivative b mode Q x) x := by
  apply hasFDerivAt_pi.mpr
  intro j
  exact (hasFDerivAt_ordinaryQuadricBranch b (mode j) Q (x j)).comp x
    (hasFDerivAt_apply (𝕜 := ℝ) j x)

/-- Independent nonzero rows give all normal directions simultaneously. -/
theorem ordinaryQuadricDerivative_surjective (b : ι → E) (mode : J → Option ι)
    (Q : OrdinaryBilinearForm E) (x : J → E)
    (hregular : ∀ j, ordinaryQuadricBranchDerivative b (mode j) Q (x j) ≠ 0) :
    Function.Surjective (ordinaryQuadricDerivative b mode Q x) := by
  intro t
  choose v hv using fun j =>
    ordinaryFunctional_surjective (ordinaryQuadricBranchDerivative b (mode j) Q (x j))
      (hregular j) (t j)
  refine ⟨v, funext ?_⟩
  intro j
  exact hv j

/-- The whole product of quadrics is covered by a finite list of regular
equation systems.  No common nonzero evaluation direction is assumed. -/
theorem ordinaryQuadrics_zero_has_regular_system (b : Basis ι ℝ E)
    (Q : OrdinaryBilinearForm E) (hQ : Q ≠ 0)
    (hsymm : ∀ u v : E, Q u v = Q v u) (x : J → E)
    (hzero : ∀ j, Q (x j) (x j) = 0) :
    ∃ mode : J → Option ι, ordinaryQuadricEquations b mode Q x = 0 ∧
      (∀ j, ordinaryQuadricBranchDerivative b (mode j) Q (x j) ≠ 0) ∧
      Function.Surjective (fderiv ℝ (ordinaryQuadricEquations b mode Q) x) := by
  choose mode hmode using fun j =>
    ordinaryQuadric_zero_has_regular_branch b Q hQ hsymm (x j) (hzero j)
  have hregular := fun j => (hmode j).2
  refine ⟨mode, funext (fun j => (hmode j).1), hregular, ?_⟩
  rw [(hasFDerivAt_ordinaryQuadricEquations b mode Q x).fderiv]
  exact ordinaryQuadricDerivative_surjective b mode Q x hregular

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The witness form may vary smoothly with all marked-source coordinates. -/
theorem contDiffOn_ordinaryQuadricSystem {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : ι → E) (mode : J → Option ι) (Q : X → OrdinaryBilinearForm E)
    (jet : P × X → J → E) (O : Set X)
    (hQ : ContDiffOn ℝ ∞ Q O)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O)) :
    ContDiffOn ℝ ∞ (fun z => ordinaryQuadricEquations b mode (Q z.2) (jet z))
      (univ ×ˢ O) := by
  have hform : ContDiffOn ℝ ∞ (fun z : P × X => Q z.2) (univ ×ˢ O) :=
    hQ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  apply contDiffOn_pi.mpr
  intro j
  have hfirst := contDiffOn_pi.mp hjet j
  cases hm : mode j with
  | none =>
      simpa only [ordinaryQuadricEquations, hm, ordinaryQuadricBranch] using
        (hform.clm_apply hfirst).clm_apply hfirst
  | some i =>
      simpa only [ordinaryQuadricEquations, hm, ordinaryQuadricBranch] using
        (hform.clm_apply hfirst).clm_apply
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : P × X => b i) (univ ×ˢ O))

/-- Fixed-mark parameter surjectivity pays the full rank of the actual
composed system; the derivative of the witness form need not be inverted. -/
theorem ordinaryQuadricSystem_surjective_fderiv {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : ι → E) (mode : J → Option ι) (Q : X → OrdinaryBilinearForm E)
    (jet : P × X → J → E) (O : Set X) (hO : IsOpen O)
    (hQ : ContDiffOn ℝ ∞ Q O)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O)) (z : P × X) (hz : z.2 ∈ O)
    (hregular : ∀ j, ordinaryQuadricBranchDerivative b (mode j) (Q z.2) (jet z j) ≠ 0)
    (hsub : Function.Surjective (fderiv ℝ (fun p => jet (p, z.2)) z.1)) :
    Function.Surjective (fderiv ℝ
      (fun w => ordinaryQuadricEquations b mode (Q w.2) (jet w)) z) := by
  let D := fun w : P × X => ordinaryQuadricEquations b mode (Q w.2) (jet w)
  have hzU : z ∈ univ ×ˢ O := ⟨mem_univ _, hz⟩
  have hjd := (hjet.contDiffAt ((isOpen_univ.prod hO).mem_nhds hzU)).differentiableAt
    (by simp)
  have hfixedJet := hjd.hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  have hslice := (hasFDerivAt_ordinaryQuadricEquations b mode (Q z.2) (jet z)).comp
    z.1 hfixedJet.differentiableAt.hasFDerivAt
  have hsliceEq : fderiv ℝ (fun p => D (p, z.2)) z.1 =
      (ordinaryQuadricDerivative b mode (Q z.2) (jet z)).comp
        (fderiv ℝ (fun p => jet (p, z.2)) z.1) := hslice.fderiv
  have hsliceSur : Function.Surjective (fderiv ℝ (fun p => D (p, z.2)) z.1) := by
    rw [hsliceEq]
    exact (ordinaryQuadricDerivative_surjective b mode (Q z.2) (jet z) hregular).comp hsub
  have hd := ((contDiffOn_ordinaryQuadricSystem b mode Q jet O hQ hjet).contDiffAt
    ((isOpen_univ.prod hO).mem_nhds hzU)).differentiableAt (by simp)
  have hfreeze := (hd.hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  intro t
  obtain ⟨v, hv⟩ := hsliceSur t
  exact ⟨(v, 0), (DFunLike.congr_fun hfreeze v).symm.trans hv⟩

end IndependentBlocks

section NullProjection

variable {ι J X : Type*} [Fintype ι] [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- One of the finite regular systems has null parameter projection as soon
as its number of independent ordinary blocks exceeds the full source dimension. -/
theorem ordinaryQuadricBranch_projection_null {p : ℕ}
    (b : ι → E) (mode : J → Option ι) (Q : X → OrdinaryBilinearForm E)
    (jet : (Fin p → ℝ) × X → J → E) (O : Set X) (hO : IsOpen O)
    (hQ : ContDiffOn ℝ ∞ Q O)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O)) (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z.2 ∈ O ∧
      ordinaryQuadricEquations b mode (Q z.2) (jet z) = 0 ∧
      ∀ j, ordinaryQuadricBranchDerivative b (mode j) (Q z.2) (jet z j) ≠ 0)
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun q => jet (q, z.2)) z.1))
    (hdim : Module.finrank ℝ X < Fintype.card J) :
    volume (Prod.fst '' R) = 0 := by
  let D := fun z : (Fin p → ℝ) × X => ordinaryQuadricEquations b mode (Q z.2) (jet z)
  have hD : ContDiffOn ℝ ∞ D (univ ×ˢ O) :=
    contDiffOn_ordinaryQuadricSystem b mode Q jet O hQ hjet
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzO, hzero, hregular⟩ := hrelevant z hz
  have hsur := ordinaryQuadricSystem_surjective_fderiv b mode Q jet O hO hQ hjet z
    hzO hregular (hsub z hz)
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ D z).toLinearMap) =
      Fintype.card J := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_pi]
  have hdim' : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ D z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hrank]
    exact Nat.add_lt_add_left hdim p
  obtain ⟨N, hN, hzN, _, hnull⟩ :=
    GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      (isOpen_univ.prod hO) hD contDiff_fst.contDiffOn
      (show z ∈ univ ×ˢ O from ⟨mem_univ _, hzO⟩) hzero hdim'
  refine ⟨N, hN, hzN, measure_mono_null ?_ hnull⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, ⟨hw.2, (hrelevant w hw.1).2.1⟩, rfl⟩

/-- The actual simultaneous vanishing of independent ordinary squares has
null parameter projection.  The singular locus is included, and the source
and zero set need no measurability assumptions. -/
theorem independentOrdinaryQuadrics_projection_null {p : ℕ}
    (b : Basis ι ℝ E) (Q : X → OrdinaryBilinearForm E)
    (jet : (Fin p → ℝ) × X → J → E) (O : Set X) (hO : IsOpen O)
    (hQ : ContDiffOn ℝ ∞ Q O)
    (hjet : ContDiffOn ℝ ∞ jet (univ ×ˢ O)) (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z.2 ∈ O ∧ Q z.2 ≠ 0 ∧
      (∀ u v : E, Q z.2 u v = Q z.2 v u) ∧
      ∀ j, Q z.2 (jet z j) (jet z j) = 0)
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun q => jet (q, z.2)) z.1))
    (hdim : Module.finrank ℝ X < Fintype.card J) :
    volume (Prod.fst '' R) = 0 := by
  classical
  let Rmode (mode : J → Option ι) : Set ((Fin p → ℝ) × X) :=
    {z | z ∈ R ∧ ordinaryQuadricEquations b mode (Q z.2) (jet z) = 0 ∧
      ∀ j, ordinaryQuadricBranchDerivative b (mode j) (Q z.2) (jet z j) ≠ 0}
  have hnull (mode : J → Option ι) : volume (Prod.fst '' Rmode mode) = 0 :=
    ordinaryQuadricBranch_projection_null b mode Q jet O hO hQ hjet (Rmode mode)
      (fun z hz => ⟨(hrelevant z hz.1).1, hz.2⟩)
      (fun z hz => hsub z hz.1) hdim
  have hcover : Prod.fst '' R ⊆ ⋃ mode : J → Option ι, Prod.fst '' Rmode mode := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hne, hsymm, hzero⟩ := hrelevant z hz
    obtain ⟨mode, heq, hregular, _⟩ :=
      ordinaryQuadrics_zero_has_regular_system b (Q z.2) hne hsymm (jet z) hzero
    exact mem_iUnion.mpr ⟨mode, z, ⟨hz, heq, hregular⟩, rfl⟩
  exact measure_mono_null hcover (measure_iUnion_null hnull)

/-- A countable menu of material/projective witness charts can be removed
in one election in the original real parameter space.  Every test uses the
same selected parameter and its own genuine ordinary-first family. -/
theorem exists_avoiding_independentOrdinaryQuadrics {p : ℕ} {T : Type*} [Countable T]
    (b : Basis ι ℝ E) (Q : T → X → OrdinaryBilinearForm E)
    (jet : T → (Fin p → ℝ) × X → J → E) (O : T → Set X)
    (hO : ∀ t, IsOpen (O t)) (hQ : ∀ t, ContDiffOn ℝ ∞ (Q t) (O t))
    (hjet : ∀ t, ContDiffOn ℝ ∞ (jet t) (univ ×ˢ O t))
    (R : T → Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ t z, z ∈ R t → z.2 ∈ O t ∧ Q t z.2 ≠ 0 ∧
      (∀ u v : E, Q t z.2 u v = Q t z.2 v u) ∧
      ∀ j, Q t z.2 (jet t z j) (jet t z j) = 0)
    (hsub : ∀ t z, z ∈ R t → Function.Surjective
      (fderiv ℝ (fun q => jet t (q, z.2)) z.1))
    (hdim : Module.finrank ℝ X < Fintype.card J)
    (region : Set (Fin p → ℝ)) (hregion : 0 < volume region) :
    ∃ q ∈ region, ∀ t x, (q, x) ∉ R t := by
  obtain ⟨q, hq, havoid⟩ := Continuation.existsAvoidingCountableNull region hregion
    (fun t => Prod.fst '' R t) (fun t =>
      independentOrdinaryQuadrics_projection_null b (Q t) (jet t) (O t) (hO t)
        (hQ t) (hjet t) (R t) (hrelevant t) (hsub t) hdim)
  refine ⟨q, hq, ?_⟩
  intro t x hx
  exact havoid t ⟨(q, x), hx, rfl⟩

end NullProjection

section ParameterDependentWitness

variable {ι J X : Type*} [Fintype ι] [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

-- Use the module carried by the existing normed-space product.  The derivative
-- API is stated for topological modules, so fix its algebraic instance here.
local instance : Module ℝ (OrdinaryBilinearForm E × (J → E)) :=
  (inferInstance : NormedSpace ℝ (OrdinaryBilinearForm E × (J → E))).toModule

/-- Smoothness of the actual equations in both the witness form and all
ordinary firsts.  In a special-row kernel chart the form depends on the
original scalar parameters as well as on projective witness coordinates. -/
theorem contDiff_jointOrdinaryQuadricEquations (b : ι → E) (mode : J → Option ι) :
    ContDiff ℝ ∞ (fun z : OrdinaryBilinearForm E × (J → E) =>
      ordinaryQuadricEquations b mode z.1 z.2) := by
  apply contDiff_pi.mpr
  intro j
  have hfirst : ContDiff ℝ ∞
      (fun z : OrdinaryBilinearForm E × (J → E) => z.2 j) :=
    (contDiff_apply ℝ (fun _ : J => E) j).comp contDiff_snd
  cases hm : mode j with
  | none =>
      simpa only [ordinaryQuadricEquations, hm, ordinaryQuadricBranch] using
        (contDiff_fst.clm_apply hfirst).clm_apply hfirst
  | some i =>
      simpa only [ordinaryQuadricEquations, hm, ordinaryQuadricBranch] using
        (contDiff_fst.clm_apply hfirst).clm_apply
          (contDiff_const : ContDiff ℝ ∞
            (fun _ : OrdinaryBilinearForm E × (J → E) => b i))

/-- The derivative in the ordinary blocks is exactly the independently
computed block derivative, even while the form has its own varying inputs. -/
theorem jointOrdinaryQuadric_vertical_derivative (b : ι → E) (mode : J → Option ι)
    (Q : OrdinaryBilinearForm E) (x : J → E) :
    (fderiv ℝ (fun z : OrdinaryBilinearForm E × (J → E) =>
      ordinaryQuadricEquations b mode z.1 z.2) (Q, x)).comp
        (ContinuousLinearMap.inr ℝ (OrdinaryBilinearForm E) (J → E)) =
      ordinaryQuadricDerivative b mode Q x := by
  have hfull := ((contDiff_jointOrdinaryQuadricEquations b mode).differentiable
    (by simp) (Q, x)).hasFDerivAt
  have hfreeze := (hfull.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) Q x)).fderiv
  exact hfreeze.symm.trans (hasFDerivAt_ordinaryQuadricEquations b mode Q x).fderiv

/-- Parameter directions that fix the actual witness form and realize all
ordinary firsts give full row rank on an arbitrary open joint chart.  There
is no requirement that one pivot stay invertible for every raw parameter. -/
theorem ordinaryQuadricSystem_surjective_fderiv_of_fixed_form_lifts {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : ι → E) (mode : J → Option ι)
    (Q : P × X → OrdinaryBilinearForm E) (jet : P × X → J → E)
    (U : Set (P × X)) (hU : IsOpen U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hjet : ContDiffOn ℝ ∞ jet U)
    (z : P × X) (hz : z ∈ U)
    (hregular : ∀ j, ordinaryQuadricBranchDerivative b (mode j) (Q z) (jet z j) ≠ 0)
    (hlift : ∀ u : J → E, ∃ v : P,
      fderiv ℝ Q z (v, 0) = 0 ∧ fderiv ℝ jet z (v, 0) = u) :
    Function.Surjective (fderiv ℝ
      (fun w => ordinaryQuadricEquations b mode (Q w) (jet w)) z) := by
  let eqn := fun y : OrdinaryBilinearForm E × (J → E) =>
    ordinaryQuadricEquations b mode y.1 y.2
  have he : DifferentiableAt ℝ eqn (Q z, jet z) :=
    (contDiff_jointOrdinaryQuadricEquations b mode).differentiable (by simp) _
  have hvertical : Function.Surjective
      (fun u : J → E => fderiv ℝ eqn (Q z, jet z) (0, u)) := by
    intro t
    obtain ⟨u, hu⟩ := ordinaryQuadricDerivative_surjective b mode (Q z) (jet z) hregular t
    refine ⟨u, ?_⟩
    exact (DFunLike.congr_fun
      (jointOrdinaryQuadric_vertical_derivative b mode (Q z) (jet z)) u).trans hu
  exact Continuation.surjective_fderiv_of_ancillaryFixedJetLift Q jet eqn z
    ((hQ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((hjet.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) he hvertical (by
      intro u
      obtain ⟨v, hQv, hjv⟩ := hlift u
      exact ⟨(v, 0), hQv, hjv⟩)

variable [FiniteDimensional ℝ X]

/-- Null projection for one regular branch on a genuine minor domain. -/
theorem ordinaryQuadricBranch_projection_null_of_fixed_form_lifts {p : ℕ}
    (b : ι → E) (mode : J → Option ι)
    (Q : (Fin p → ℝ) × X → OrdinaryBilinearForm E)
    (jet : (Fin p → ℝ) × X → J → E)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hjet : ContDiffOn ℝ ∞ jet U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧
      ordinaryQuadricEquations b mode (Q z) (jet z) = 0 ∧
      ∀ j, ordinaryQuadricBranchDerivative b (mode j) (Q z) (jet z j) ≠ 0)
    (hlift : ∀ z ∈ R, ∀ u : J → E, ∃ v : Fin p → ℝ,
      fderiv ℝ Q z (v, 0) = 0 ∧ fderiv ℝ jet z (v, 0) = u)
    (hdim : Module.finrank ℝ X < Fintype.card J) :
    volume (Prod.fst '' R) = 0 := by
  let D := fun z : (Fin p → ℝ) × X => ordinaryQuadricEquations b mode (Q z) (jet z)
  have hD : ContDiffOn ℝ ∞ D U :=
    (contDiff_jointOrdinaryQuadricEquations b mode).comp_contDiffOn (hQ.prodMk hjet)
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro z hz
  obtain ⟨hzU, hzero, hregular⟩ := hrelevant z hz
  have hsur := ordinaryQuadricSystem_surjective_fderiv_of_fixed_form_lifts
    b mode Q jet U hU hQ hjet z hzU hregular (hlift z hz)
  have hrank : Module.finrank ℝ (LinearMap.range (fderiv ℝ D z).toLinearMap) =
      Fintype.card J := by
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_pi]
  have hdim' : Module.finrank ℝ ((Fin p → ℝ) × X) <
      p + Module.finrank ℝ (LinearMap.range (fderiv ℝ D z).toLinearMap) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, hrank]
    exact Nat.add_lt_add_left hdim p
  obtain ⟨N, hN, hzN, _, hnull⟩ :=
    GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null
      hU hD contDiff_fst.contDiffOn hzU hzero hdim'
  refine ⟨N, hN, hzN, measure_mono_null ?_ hnull⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, ⟨hw.2, (hrelevant w hw.1).2.1⟩, rfl⟩

/-- The raw-parameter version used by the special-stress charts.  The form
is allowed to depend on the same selected raw parameter as the ordinary
firsts.  Only its infinitesimal preservation along independent ordinary
variations is required.  All singular witnesses are covered as well. -/
theorem independentOrdinaryQuadrics_projection_null_of_fixed_form_lifts {p : ℕ}
    (b : Basis ι ℝ E)
    (Q : (Fin p → ℝ) × X → OrdinaryBilinearForm E)
    (jet : (Fin p → ℝ) × X → J → E)
    (U : Set ((Fin p → ℝ) × X)) (hU : IsOpen U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hjet : ContDiffOn ℝ ∞ jet U)
    (R : Set ((Fin p → ℝ) × X))
    (hrelevant : ∀ z ∈ R, z ∈ U ∧ Q z ≠ 0 ∧
      (∀ u v : E, Q z u v = Q z v u) ∧
      ∀ j, Q z (jet z j) (jet z j) = 0)
    (hlift : ∀ z ∈ R, ∀ u : J → E, ∃ v : Fin p → ℝ,
      fderiv ℝ Q z (v, 0) = 0 ∧ fderiv ℝ jet z (v, 0) = u)
    (hdim : Module.finrank ℝ X < Fintype.card J) :
    volume (Prod.fst '' R) = 0 := by
  classical
  let Rmode (mode : J → Option ι) : Set ((Fin p → ℝ) × X) :=
    {z | z ∈ R ∧ ordinaryQuadricEquations b mode (Q z) (jet z) = 0 ∧
      ∀ j, ordinaryQuadricBranchDerivative b (mode j) (Q z) (jet z j) ≠ 0}
  have hnull (mode : J → Option ι) : volume (Prod.fst '' Rmode mode) = 0 :=
    ordinaryQuadricBranch_projection_null_of_fixed_form_lifts b mode Q jet U hU hQ hjet
      (Rmode mode) (fun z hz => ⟨(hrelevant z hz.1).1, hz.2⟩)
      (fun z hz => hlift z hz.1) hdim
  have hcover : Prod.fst '' R ⊆ ⋃ mode : J → Option ι, Prod.fst '' Rmode mode := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hne, hsymm, hzero⟩ := hrelevant z hz
    obtain ⟨mode, heq, hregular, _⟩ :=
      ordinaryQuadrics_zero_has_regular_system b (Q z) hne hsymm (jet z) hzero
    exact mem_iUnion.mpr ⟨mode, z, ⟨hz, heq, hregular⟩, rfl⟩
  exact measure_mono_null hcover (measure_iUnion_null hnull)

end ParameterDependentWitness

end CriticalEmbedding.Coefficients
