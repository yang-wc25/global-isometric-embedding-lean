import CriticalEmbedding.SignedPencils.P03.KernelStratumTangent
import CriticalEmbedding.SignedPencils.P03.WeakNormalFamily
import CriticalEmbedding.SignedPencils.P03.WeakNormalGram
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The actual earlier-reading radical and its projective tangent bound

The held space is pulled back from the annihilator of the earlier weak
readings. Its right radical is identified with the kernel of the actual
quotient weak-reading map. Rank-nullity then produces new right vectors;
their physical Gram is the Gram of their actual normal lifts.

On a smooth piece of the radical locus the continued kernel vector gives
the differentiated annihilation equation. The bound on double stress
kernels is used on the same held forms. In an affine projective chart the
radial direction is added explicitly, which pays the one-dimensional
improvement in the manuscript's bound.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Filter Topology
open SignedPencilScratch
open scoped InnerProductSpace

section Algebra

variable {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

/-- The actual held subspace after annihilating all earlier weak readings. -/
def earlierHeld (S : Submodule ℝ (Module.Dual ℝ E)) : Submodule ℝ W :=
  S.dualCoannihilator.comap C

def earlierHeldForm (S : Submodule ℝ (Module.Dual ℝ E)) :
    earlierHeld W C S →ₗ[ℝ] LinearMap.BilinForm ℝ X :=
  W.subtype.comp (earlierHeld W C S).subtype

def earlierRight (S : Submodule ℝ (Module.Dual ℝ E)) (u : X) : Submodule ℝ X :=
  (((earlierHeldForm W C S).flip u).flip).ker

def earlierLeft (S : Submodule ℝ (Module.Dual ℝ E)) (u : X) :
    Submodule ℝ (earlierHeld W C S) :=
  ((earlierHeldForm W C S).flip u).ker

theorem mem_earlierRight_iff (S : Submodule ℝ (Module.Dual ℝ E)) (u b : X) :
    b ∈ earlierRight W C S u ↔
      ∀ q : W, q ∈ earlierHeld W C S → (q : LinearMap.BilinForm ℝ X) u b = 0 := by
  constructor
  · intro hb q hq
    exact DFunLike.congr_fun hb (⟨q,hq⟩ : earlierHeld W C S)
  · intro hb
    apply LinearMap.ext
    intro q
    exact hb q q.property

/-- Every earlier-reading radical vector is a right vector of the original
held pencil, since the original stress kernel is in the pulled-back space. -/
theorem earlierRight_le_rightAt (S : Submodule ℝ (Module.Dual ℝ E)) (u : X) :
    earlierRight W C S u ≤ rightAt W C u := by
  intro b hb
  apply LinearMap.ext
  intro q
  apply (mem_earlierRight_iff W C S u b).mp hb q
  change C (q : W) ∈ S.dualCoannihilator
  rw [q.property]
  exact zero_mem _

/-- This is an isomorphism of actual kernels, not only a dimension bound. -/
def earlierRightQuotientKerEquiv (hC : Function.Surjective C)
    (S : Submodule ℝ (Module.Dual ℝ E)) [FiniteDimensional ℝ S] (u : X) :
    (S.mkQ.comp (weakReading W C hC u)).ker ≃ₗ[ℝ] earlierRight W C S u where
  toFun b := ⟨(b : rightAt W C u), (mem_earlierRight_iff W C S u _).mpr
    ((weakReading_mem_quotientKer_iff W C hC u b S).mp b.property)⟩
  invFun b := ⟨⟨b,earlierRight_le_rightAt W C S u b.property⟩,
    (weakReading_mem_quotientKer_iff W C hC u _ S).mpr
      ((mem_earlierRight_iff W C S u b).mp b.property)⟩
  left_inv b := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv b := by apply Subtype.ext; rfl
  map_add' b c := by apply Subtype.ext; rfl
  map_smul' a b := by apply Subtype.ext; rfl

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

/-- Pulling back an annihilator along the same surjection spends exactly
the dimension of the earlier readings. -/
theorem earlierHeld_finrank (hC : Function.Surjective C)
    (S : Submodule ℝ (Module.Dual ℝ E)) :
    finrank ℝ (earlierHeld W C S) + finrank ℝ S = finrank ℝ W := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  let L := S.dualCoannihilator.mkQ.comp C
  have hL : Function.Surjective L := S.dualCoannihilator.mkQ_surjective.comp hC
  have hk : L.ker = earlierHeld W C S := by
    ext q
    change S.dualCoannihilator.mkQ (C q) = 0 ↔ C q ∈ S.dualCoannihilator
    exact Submodule.Quotient.mk_eq_zero _
  have hnull := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, hk] at hnull
  have hquot := S.dualCoannihilator.finrank_quotient_add_finrank
  have hann := Subspace.finrank_add_finrank_dualCoannihilator_eq S
  omega

/-- The source of the differentiated stress-reading map has the manuscript's
dimension lower bound, using the actual pulled-back held space. -/
theorem earlierLeft_finrank_lower (hC : Function.Surjective C)
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : X)
    (hW : finrank ℝ W = 2 * finrank ℝ X - 1) :
    finrank ℝ X - 1 - finrank ℝ S ≤ finrank ℝ (earlierLeft W C S u) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup (earlierHeld W C S) := Module.addCommMonoidToAddCommGroup ℝ
  have hh := earlierHeld_finrank W C hC S
  let L := (earlierHeldForm W C S).flip u
  have hnull := L.finrank_range_add_finrank_ker
  have hr : finrank ℝ L.range ≤ finrank ℝ X := by
    simpa only [Subspace.dual_finrank_eq] using L.range.finrank_le
  change finrank ℝ L.range + finrank ℝ (earlierLeft W C S u) =
    finrank ℝ (earlierHeld W C S) at hnull
  omega

theorem quotientWeakReading_finrank (hC : Function.Surjective C)
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : X) :
    finrank ℝ (S.mkQ.comp (weakReading W C hC u)).range +
      finrank ℝ (earlierRight W C S u) = finrank ℝ (rightAt W C u) := by
  have h := (S.mkQ.comp (weakReading W C hC u)).finrank_range_add_finrank_ker
  rw [(earlierRightQuotientKerEquiv W C hC S u).finrank_eq] at h
  exact h

/-- The new weak directions are produced from the actual radical bound.
No independent right family is an input. -/
theorem exists_independent_weak_readings (hC : Function.Surjective C)
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : X) (k : ℕ)
    (hk : finrank ℝ (earlierRight W C S u) + k ≤ finrank ℝ (rightAt W C u)) :
    ∃ b : Fin k → rightAt W C u,
      LinearIndependent ℝ (fun i => S.mkQ (weakReading W C hC u (b i))) := by
  classical
  let F := S.mkQ.comp (weakReading W C hC u)
  have hdim : k ≤ finrank ℝ F.range := by
    have h := quotientWeakReading_finrank W C hC S u
    change finrank ℝ F.range + _ = _ at h
    omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hdim
  choose b hb using fun i : Fin k => (v i).property
  refine ⟨b,?_⟩
  have hi := hv.map' F.range.subtype (LinearMap.ker_eq_bot.mpr F.range.subtype_injective)
  convert hi using 1
  funext i
  exact hb i

/-- At corank at least three, the complement of the two-dimensional radical
locus supplies the two weak readings needed at the next group. -/
theorem exists_weak_pair_of_radical_le_one (hC : Function.Surjective C)
    (S : Submodule ℝ (Module.Dual ℝ E)) (u : X)
    (hr : 3 ≤ finrank ℝ (rightAt W C u))
    (hbad : finrank ℝ (earlierRight W C S u) ≤ 1) :
    ∃ b : Fin 2 → rightAt W C u,
      LinearIndependent ℝ (fun i => S.mkQ (weakReading W C hC u (b i))) :=
  exists_independent_weak_readings W C hC S u 2 (by omega)

/-- Append a genuinely produced pair to the earlier readings of all groups. -/
theorem exists_weak_pair_extending_family {ι : Type*} [Fintype ι]
    (hC : Function.Surjective C) (old : ι → Module.Dual ℝ E)
    (hold : LinearIndependent ℝ old) (u : X)
    (hr : 3 ≤ finrank ℝ (rightAt W C u))
    (hbad : finrank ℝ (earlierRight W C (span ℝ (Set.range old)) u) ≤ 1) :
    ∃ b : Fin 2 → rightAt W C u,
      LinearIndependent ℝ (Sum.elim old (fun i => weakReading W C hC u (b i))) := by
  obtain ⟨b,hb⟩ := exists_weak_pair_of_radical_le_one W C hC _ u hr hbad
  exact ⟨b,weakReadingFamily_extend W C hC old hold u b hb⟩

/-- The same elected pair has positive full physical Gram, including its
held components, because its restriction is the actual weak reading. -/
theorem exists_weak_pair_with_physical_gram {N : Type*}
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    (hC : Function.Surjective C) (S : Submodule ℝ (Module.Dual ℝ E)) (u : X)
    (hr : 3 ≤ finrank ℝ (rightAt W C u))
    (hbad : finrank ℝ (earlierRight W C S u) ≤ 1)
    (B : W →ₗ[ℝ] N) (P : rightAt W C u →ₗ[ℝ] N)
    (hP : ∀ b q, ⟪P b,B q⟫_ℝ = (q : LinearMap.BilinForm ℝ X) u b) :
    ∃ b : Fin 2 → rightAt W C u,
      LinearIndependent ℝ (fun i => S.mkQ (weakReading W C hC u (b i))) ∧
      (Matrix.gram ℝ (P ∘ b)).PosDef := by
  obtain ⟨b,hb⟩ := exists_weak_pair_of_radical_le_one W C hC S u hr hbad
  refine ⟨b,hb,?_⟩
  exact physicalNormalFamily_gram_posDef W C hC (fun _ : Fin 2 => u) b S hb B
    (P ∘ b) (fun i => hP (b i))

/-- The original two-direction stress kernel appearing in the P01 bound. -/
def doubleStressKernel (u b : X) : Submodule ℝ W :=
  ((W.subtype.flip u).prod (W.subtype.flip b)).ker

def earlierLeftReading (S : Submodule ℝ (Module.Dual ℝ E)) (u b : X) :
    earlierLeft W C S u →ₗ[ℝ] Module.Dual ℝ X :=
  ((earlierHeldForm W C S).comp (earlierLeft W C S u).subtype).flip b

/-- The kernel of the derivative-reading map is included in the original
double stress kernel by its actual stress, not by a dimension surrogate. -/
def earlierLeftReadingKernelInclusion (S : Submodule ℝ (Module.Dual ℝ E)) (u b : X) :
    (earlierLeftReading W C S u b).ker →ₗ[ℝ] doubleStressKernel W u b where
  toFun q := ⟨q.val.val.val, by
    apply Prod.ext
    · exact q.val.property
    · exact q.property⟩
  map_add' q r := by apply Subtype.ext; rfl
  map_smul' a q := by apply Subtype.ext; rfl

theorem earlierLeftReadingKernelInclusion_injective
    (S : Submodule ℝ (Module.Dual ℝ E)) (u b : X) :
    Function.Injective (earlierLeftReadingKernelInclusion W C S u b) := by
  intro q r h
  have hv : q.val.val.val = r.val.val.val :=
    congrArg (fun z : doubleStressKernel W u b => (z : W)) h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact hv

theorem earlierLeftReading_ker_finrank_le
    (S : Submodule ℝ (Module.Dual ℝ E)) (u b : X) :
    finrank ℝ (earlierLeftReading W C S u b).ker ≤ finrank ℝ (doubleStressKernel W u b) :=
  LinearMap.finrank_le_finrank_of_injective (earlierLeftReadingKernelInclusion_injective W C S u b)

end Algebra

section ProjectiveStratum

variable {X E P : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

private def continuousStress (Q : LinearMap.BilinForm ℝ X) : X →L[ℝ] X →L[ℝ] ℝ :=
  ((LinearMap.toContinuousLinearMap : Module.Dual ℝ X ≃ₗ[ℝ] (X →L[ℝ] ℝ)).toLinearMap.comp Q).toContinuousLinearMap

/-- The sharp projective dimension bound on any actual smooth chart with
a continued right radical vector. Normalization supplies the missing radial
dimension; the caller does not supply a tangent annihilator. -/
theorem earlier_radical_projective_chart_finrank_le
    (hC : Function.Surjective C)
    (hW : finrank ℝ W = 2 * finrank ℝ X - 1)
    (hsymm : ∀ q : W, ∀ v w : X,
      (q : LinearMap.BilinForm ℝ X) v w = (q : LinearMap.BilinForm ℝ X) w v)
    (S : Submodule ℝ (Module.Dual ℝ E))
    (u b : P → X) (x : P) (du db : P →L[ℝ] X)
    (hu : HasFDerivAt u du x) (hb : HasFDerivAt b db x)
    (himm : Function.Injective du)
    (hkernel : ∀ᶠ y in 𝓝 x, b y ∈ earlierRight W C S (u y))
    (ell : Module.Dual ℝ X) (hell : ell (u x) ≠ 0)
    (hchart : ∀ᶠ y in 𝓝 x, ell (u y) = ell (u x))
    (J : ℕ) (hdouble : finrank ℝ (doubleStressKernel W (u x) (b x)) ≤ J) :
    finrank ℝ P ≤ finrank ℝ S + J := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup (earlierHeld W C S) := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup (earlierLeft W C S (u x)) := Module.addCommMonoidToAddCommGroup ℝ
  let F := earlierLeftReading W C S (u x) (b x)
  have hdim := earlierLeft_finrank_lower W C hC S (u x) hW
  have hker : finrank ℝ F.ker ≤ J :=
    (earlierLeftReading_ker_finrank_le W C S (u x) (b x)).trans hdouble
  have hkill (v : P) : ell (du v) = 0 := by
    have hd := ell.toContinuousLinearMap.hasFDerivAt.comp x hu
    have hz : HasFDerivAt (fun y => ell (u y)) 0 x :=
      (hasFDerivAt_const (𝕜 := ℝ) (ell (u x)) x).congr_of_eventuallyEq hchart
    exact congrArg (fun A : P →L[ℝ] ℝ => A v) (hd.unique hz)
  let G : ℝ × P →ₗ[ℝ] X :=
    (LinearMap.fst ℝ ℝ P).smulRight (u x) + du.toLinearMap.comp (LinearMap.snd ℝ ℝ P)
  have hG : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm
    · intro z hz
      have he : z.1 * ell (u x) = 0 := by
        have h := congrArg ell hz
        simpa [G,map_add,map_smul,hkill,smul_eq_mul] using h
      have hz₁ : z.1 = 0 := (mul_eq_zero.mp he).resolve_right hell
      have hz₂ : z.2 = 0 := by
        apply himm
        simpa [G,hz₁] using hz
      exact show z = 0 from Prod.ext hz₁ hz₂
    · exact bot_le
  have hvanish : ∀ v ∈ G.range, ∀ q : earlierLeft W C S (u x), F q v = 0 := by
    rintro v ⟨z,rfl⟩ q
    let Q : LinearMap.BilinForm ℝ X := q.val.val.val
    have hlocal : ∀ᶠ y in 𝓝 x, continuousStress Q (u y) (b y) = 0 := by
      filter_upwards [hkernel] with y hy
      exact (mem_earlierRight_iff W C S (u y) (b y)).mp hy q.val.val q.val.property
    have hleft : continuousStress Q (u x) = 0 := by
      ext v
      exact DFunLike.congr_fun q.property v
    have htan := bilinear_kernel_chart_tangent (continuousStress Q) hu hb hlocal hleft z.2
    have hbase : Q (u x) (b x) = 0 := DFunLike.congr_fun q.property (b x)
    change Q (b x) (z.1 • u x + du z.2) = 0
    calc
      Q (b x) (z.1 • u x + du z.2) = Q (z.1 • u x + du z.2) (b x) := hsymm q.val.val _ _
      _ = z.1 * Q (u x) (b x) + Q (du z.2) (b x) := by
        simp [map_add,map_smul,smul_eq_mul]
      _ = 0 := by
        rw [hbase, show Q (du z.2) (b x) = 0 from htan]
        simp
  have hbound := finrank_tangent_le F G.range (finrank ℝ S) J hdim hker hvanish
  have hrange : finrank ℝ G.range = 1 + finrank ℝ P := by
    rw [← (LinearEquiv.ofInjective G hG).finrank_eq]
    simp
  rw [hrange] at hbound
  omega

end ProjectiveStratum
end CriticalEmbedding.SignedPencils.P03
