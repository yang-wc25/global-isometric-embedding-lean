import CriticalEmbedding.SignedPencils.P03.WeakKernelStratum
import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Continue the actual radical vector on a constant-rank piece

The rectangular held pencil is evaluated in a finite basis only in its
codomain. Its kernel remains the intrinsic earlier-reading radical. A
single Schur pivot continues any chosen radical vector on a constant-rank
piece, and the projective tangent bound can therefore be applied without
assuming that a kernel section has already been supplied.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Filter Topology
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped ContDiff

section Rectangular

variable {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Near the original operator, equal kernel dimensions force the residual
Schur map to vanish on its whole original kernel. -/
theorem schur_zero_of_same_kernel_finrank (B A : V →L[ℝ] H)
    (hA : (rankQBlockA B A).IsInvertible)
    (hnull : finrank ℝ A.ker = finrank ℝ B.ker) : rankQSchur B A = 0 := by
  have he := (rankQSchurKernelEquiv B A hA).finrank_eq
  have hk : (rankQSchur B A).ker = ⊤ :=
    Submodule.eq_top_of_finrank_eq (he.trans hnull)
  apply ContinuousLinearMap.ext
  intro b
  have hb : b ∈ (rankQSchur B A).ker := hk.symm ▸ mem_top
  exact hb

/-- The actual Schur graph, rather than an independently chosen vector in
each kernel, gives the required smooth section. -/
theorem kernelGraph_continues_on_equal_rank (B : V →L[ℝ] H) (b : B.ker) :
    rankQKernelGraph B B b = (b : V) ∧
      ContDiffAt ℝ ∞ (fun A : V →L[ℝ] H => rankQKernelGraph B A b) B ∧
      ∀ᶠ A : V →L[ℝ] H in 𝓝 B,
        finrank ℝ A.ker = finrank ℝ B.ker → A (rankQKernelGraph B A b) = 0 := by
  have hpiv : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hi := hpiv.contDiffAt_map_inverse.comp B (rankQBlockA_contDiff B).contDiffAt
  have hg : ContDiffAt ℝ ∞ (rankQKernelGraph B) B :=
    contDiffAt_const.sub (contDiffAt_const.clm_comp
      (hi.clm_comp (rankQBlockN_contDiff B).contDiffAt))
  refine ⟨by simp [rankQKernelGraph],hg.clm_apply contDiffAt_const,?_⟩
  have hnear : ∀ᶠ A in 𝓝 B, (rankQBlockA B A).IsInvertible :=
    (rankQBlockA_contDiff B).continuous.continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hpiv)
  filter_upwards [hnear] with A hA hnull
  apply (rankQKernelGraph_mem_ker_iff B A hA b).mpr
  rw [schur_zero_of_same_kernel_finrank B A hA hnull]
  simp

end Rectangular

section ActualPencil

variable {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

local instance (S : Submodule ℝ (Module.Dual ℝ E)) :
    AddCommGroup (earlierHeld W C S) :=
  Module.addCommMonoidToAddCommGroup ℝ

abbrev EarlierHeldCoordinates (S : Submodule ℝ (Module.Dual ℝ E)) :=
  EuclideanSpace ℝ (Fin (finrank ℝ (earlierHeld W C S)))

/-- The rows are evaluations on an actual basis of the pulled-back held
space. No frame on a material manifold occurs in this definition. -/
def earlierCoordinateBilinear (S : Submodule ℝ (Module.Dual ℝ E)) :
    X →ₗ[ℝ] X →ₗ[ℝ] EarlierHeldCoordinates W C S where
  toFun u := (WithLp.linearEquiv 2 ℝ
    (Fin (finrank ℝ (earlierHeld W C S)) → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi fun i => earlierHeldForm W C S (Module.finBasis ℝ (earlierHeld W C S) i) u)
  map_add' u v := by ext b i; simp [map_add]
  map_smul' a u := by ext b i; simp [map_smul]

def earlierCoordinatePencil (S : Submodule ℝ (Module.Dual ℝ E)) :
    X →L[ℝ] X →L[ℝ] EarlierHeldCoordinates W C S :=
  ((LinearMap.toContinuousLinearMap :
    (X →ₗ[ℝ] EarlierHeldCoordinates W C S) ≃ₗ[ℝ]
      (X →L[ℝ] EarlierHeldCoordinates W C S)).toLinearMap.comp
        (earlierCoordinateBilinear W C S)).toContinuousLinearMap

@[simp] theorem earlierCoordinatePencil_apply
    (S : Submodule ℝ (Module.Dual ℝ E)) (u b : X)
    (i : Fin (finrank ℝ (earlierHeld W C S))) :
    earlierCoordinatePencil W C S u b i =
      earlierHeldForm W C S (Module.finBasis ℝ (earlierHeld W C S) i) u b := rfl

/-- The coordinate model retains precisely the original radical. -/
theorem earlierCoordinatePencil_ker (S : Submodule ℝ (Module.Dual ℝ E)) (u : X) :
    (earlierCoordinatePencil W C S u).ker = earlierRight W C S u := by
  ext b
  constructor
  · intro hb
    apply (Module.finBasis ℝ (earlierHeld W C S)).ext
    intro i
    exact congrArg (fun z : EarlierHeldCoordinates W C S => z i) hb
  · intro hb
    apply PiLp.ext
    intro i
    exact DFunLike.congr_fun hb (Module.finBasis ℝ (earlierHeld W C S) i)

/-- A radical of dimension at least two contains a vector independent of
the nonzero projective direction, whether or not that direction itself
belongs to the radical. -/
theorem exists_independent_radical_vector (S : Submodule ℝ (Module.Dual ℝ E))
    (u : X) (hu : u ≠ 0) (hbad : 2 ≤ finrank ℝ (earlierRight W C S u)) :
    ∃ b : earlierRight W C S u, LinearIndependent ℝ ![u,(b : X)] := by
  classical
  have hn : ¬ earlierRight W C S u ≤ ℝ ∙ u := by
    intro h
    have hd := Submodule.finrank_mono h
    rw [finrank_span_singleton hu] at hd
    omega
  obtain ⟨b,hb,hnot⟩ := Set.not_subset.mp hn
  refine ⟨⟨b,hb⟩,(LinearIndependent.pair_iff' hu).mpr ?_⟩
  intro a ha
  apply hnot
  change a • u = b at ha
  rw [← ha]
  exact smul_mem _ a (subset_span (Set.mem_singleton u))

/-- On an actual constant-rank chart, the original radical vector has a
single smooth continuation through the original point. -/
theorem exists_smooth_earlier_radical_section
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : P → X) (x : P)
    (hu : ContDiffAt ℝ ∞ u x)
    (hrank : ∀ᶠ y in 𝓝 x,
      finrank ℝ (earlierRight W C S (u y)) = finrank ℝ (earlierRight W C S (u x)))
    (b₀ : earlierRight W C S (u x)) :
    ∃ b : P → X, b x = (b₀ : X) ∧ ContDiffAt ℝ ∞ b x ∧
      ∀ᶠ y in 𝓝 x, b y ∈ earlierRight W C S (u y) := by
  let A := earlierCoordinatePencil W C S
  let B := A (u x)
  let k : B.ker := ⟨b₀,by rw [earlierCoordinatePencil_ker]; exact b₀.property⟩
  obtain ⟨hbase,hsm,hker⟩ := kernelGraph_continues_on_equal_rank B k
  let b : P → X := fun y => rankQKernelGraph B (A (u y)) k
  have hA : ContDiffAt ℝ ∞ (fun y => A (u y)) x := A.contDiff.contDiffAt.comp x hu
  have hbsm : ContDiffAt ℝ ∞ b x :=
    ContDiffAt.comp (f := fun y : P => A (u y))
      (g := fun M : X →L[ℝ] EarlierHeldCoordinates W C S => rankQKernelGraph B M k) x hsm hA
  refine ⟨b,hbase,hbsm,?_⟩
  filter_upwards [hA.continuousAt.tendsto.eventually hker,hrank] with y hy hr
  rw [← earlierCoordinatePencil_ker]
  apply hy
  rw [← earlierCoordinatePencil_ker W C S (u y),
    ← earlierCoordinatePencil_ker W C S (u x)] at hr
  exact hr

/-- The same continuation remains independent of the projective direction
on a neighborhood, supplying the original double-kernel bound there too. -/
theorem exists_smooth_independent_radical_section
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : P → X) (x : P)
    (hu : ContDiffAt ℝ ∞ u x) (hu₀ : u x ≠ 0)
    (hrank : ∀ᶠ y in 𝓝 x,
      finrank ℝ (earlierRight W C S (u y)) = finrank ℝ (earlierRight W C S (u x)))
    (hbad : 2 ≤ finrank ℝ (earlierRight W C S (u x))) :
    ∃ b : P → X, ContDiffAt ℝ ∞ b x ∧
      (∀ᶠ y in 𝓝 x, b y ∈ earlierRight W C S (u y)) ∧
      (∀ᶠ y in 𝓝 x, LinearIndependent ℝ ![u y,b y]) := by
  obtain ⟨b₀,hb₀⟩ := exists_independent_radical_vector W C S (u x) hu₀ hbad
  obtain ⟨b,hb,hsm,hker⟩ := exists_smooth_earlier_radical_section W C S u x hu hrank b₀
  have hpair : ContinuousAt (fun y => ![u y,b y]) x := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact hu.continuousAt
    · exact hsm.continuousAt
  have hb' : ![u x,b x] ∈ {f : Fin 2 → X | LinearIndependent ℝ f} := by
    change LinearIndependent ℝ ![u x,b x]
    rw [hb]
    exact hb₀
  have hind : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ ![u y,b y] :=
    hpair.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hb')
  exact ⟨b,hsm,hker,hind⟩

/-- The manuscript's dimension bound for the weak-failure locus on a
constant-rank projective piece, with the right vector now constructed from
the actual pencil rather than assumed as an input. -/
theorem earlier_radical_constant_rank_projective_bound
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hC : Function.Surjective C)
    (hW : finrank ℝ W = 2 * finrank ℝ X - 1)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : P → X) (x : P)
    (hu : ContDiffAt ℝ ∞ u x) (himm : Function.Injective (fderiv ℝ u x))
    (hrank : ∀ᶠ y in 𝓝 x,
      finrank ℝ (earlierRight W C S (u y)) = finrank ℝ (earlierRight W C S (u x)))
    (hbad : 2 ≤ finrank ℝ (earlierRight W C S (u x)))
    (ell : Module.Dual ℝ X) (hell : ell (u x) ≠ 0)
    (hchart : ∀ᶠ y in 𝓝 x, ell (u y) = ell (u x))
    (J : ℕ) (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] →
      finrank ℝ (doubleStressKernel W v w) ≤ J) :
    finrank ℝ P ≤ finrank ℝ S + J := by
  have hu₀ : u x ≠ 0 := fun hz => hell (by rw [hz,map_zero])
  obtain ⟨b,hb,hker,hind⟩ :=
    exists_smooth_independent_radical_section W C S u x hu hu₀ hrank hbad
  exact earlier_radical_projective_chart_finrank_le W C hC hW hsymm S u b x
    (fderiv ℝ u x) (fderiv ℝ b x)
    (hu.differentiableAt (by simp)).hasFDerivAt
    (hb.differentiableAt (by simp)).hasFDerivAt himm hker ell hell hchart J
    (hdouble (u x) (b x) hind.self_of_nhds)

end ActualPencil
end CriticalEmbedding.SignedPencils.P03
