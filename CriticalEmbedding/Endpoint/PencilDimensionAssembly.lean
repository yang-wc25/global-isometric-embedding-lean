import CriticalEmbedding.Endpoint.JointMaterialElection
import CriticalEmbedding.SignedPencils.P02.RealPencilCorank
import CriticalEmbedding.Coefficients.MaterialRawScores
import CriticalEmbedding.Stress.KernelSurjectivity
import GlobalEmbedding.Paper.ImmersionNormalRank

/-!
# Signed high-corank directions of the actual held pencil

In lines 1619–1632 and 1907–1921 the projective test is made inside a
chosen sign plane of the material stress.  Its logarithmic dimension
fits on the same absolute tail as the two signature estimates.  The
coefficient-side pencil below acts on the kernel of the original
residual map, which itself is defined on the actual held kernel.
Transport to P02 preserves the evaluated bilinear forms in both entries.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Module Manifold GlobalEmbedding.Paper Coefficients Coefficients.Continuation Incidence
open SignedPencils.P02
open SignedPencilScratch (kernelForm pencilAt leftAt rightAt pencilTestDim)
open scoped ContDiff Classical AtlasParameterInstances

abbrev PencilStressCoordinates (n : ℕ) := Fin ((n+1).choose 2) → ℝ

section TrueRows

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

/-- The symmetric witness in the actual covector basis. The two entries
are evaluated by D's material stress, including the diagonal terms. -/
def pencilStressReading (b : Module.Basis (Fin n) ℝ X) :
    PencilStressCoordinates n →ₗ[ℝ] LinearMap.BilinForm ℝ X where
  toFun t := {
    toFun := fun x => ((materialStress n t (b.equivFun x)).toLinearMap).comp b.equivFun.toLinearMap
    map_add' := by
      intro x y
      ext z
      change materialStress n t (b.equivFun (x+y)) (b.equivFun z) =
        materialStress n t (b.equivFun x) (b.equivFun z) + materialStress n t (b.equivFun y) (b.equivFun z)
      simp
    map_smul' := by
      intro r x
      ext z
      change materialStress n t (b.equivFun (r • x)) (b.equivFun z) =
        r • materialStress n t (b.equivFun x) (b.equivFun z)
      simp }
  map_add' := by
    intro s t
    ext x y
    change materialStress n (s+t) (b.equivFun x) (b.equivFun y) =
      materialStress n s (b.equivFun x) (b.equivFun y) + materialStress n t (b.equivFun x) (b.equivFun y)
    simp
  map_smul' := by
    intro r t
    ext x y
    change materialStress n (r • t) (b.equivFun x) (b.equivFun y) =
      r • materialStress n t (b.equivFun x) (b.equivFun y)
    simp

@[simp] theorem pencilStressReading_apply (b : Module.Basis (Fin n) ℝ X) (t : PencilStressCoordinates n) (x y : X) :
    pencilStressReading b t x y = materialStress n t (b.equivFun x) (b.equivFun y) := rfl

theorem pencilStressReading_injective (b : Module.Basis (Fin n) ℝ X) :
    Function.Injective (pencilStressReading b) := by
  intro s t h
  apply materialStress_injective n
  ext x y
  have hh := congrArg (fun B : LinearMap.BilinForm ℝ X => B (b.equivFun.symm x) (b.equivFun.symm y)) h
  simpa only [pencilStressReading_apply, LinearEquiv.apply_symm_apply] using hh

/-- A nonzero actual stress has a nonzero diagonal quadratic form.
Polarization is used after the original material substitution. -/
theorem pencilStressQuadratic_ne_zero (b : Module.Basis (Fin n) ℝ X)
    {t : PencilStressCoordinates n} (ht : t ≠ 0) : (pencilStressReading b t).toQuadraticMap ≠ 0 := by
  intro h
  have hz (x : X) : pencilStressReading b t x x = 0 :=
    congrArg (fun Q : QuadraticForm ℝ X => Q x) h
  have hB : pencilStressReading b t = 0 := by
    ext x y
    have hsum := hz (x+y)
    simp only [map_add, LinearMap.add_apply, hz, zero_add, add_zero] at hsum
    have hsym : pencilStressReading b t y x = pencilStressReading b t x y :=
      materialStress_symm t _ _
    change pencilStressReading b t x y = 0
    linarith
  exact ht (pencilStressReading_injective b (hB.trans (map_zero _).symm))

variable (b : Module.Basis (Fin n) ℝ X)
  (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))

/-- The held space is the image of the kernel of the measured table in
bilinear forms. Membership retains the actual coefficient vector. -/
def measuredHeldForms : Submodule ℝ (LinearMap.BilinForm ℝ X) :=
  ((pencilStressReading b).comp B.ker.subtype).range

def measuredHeldEquiv : B.ker ≃ₗ[ℝ] measuredHeldForms b B :=
  LinearEquiv.ofInjective ((pencilStressReading b).comp B.ker.subtype)
    ((pencilStressReading_injective b).comp Subtype.val_injective)

@[simp] theorem measuredHeldEquiv_apply (q : B.ker) :
    ((measuredHeldEquiv b B q : measuredHeldForms b B) : LinearMap.BilinForm ℝ X) =
      pencilStressReading b (q : PencilStressCoordinates n) := rfl

/-- Number of independent held forms follows from the reference split
and surjectivity of the true table. -/
theorem measuredHeldForms_finrank (hn : fixedDimensionThreshold ≤ n) (hB : Function.Surjective B) :
    finrank ℝ (measuredHeldForms b B) = 2*n-1 := by
  have h := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hB] at h
  have hdom : finrank ℝ (PencilStressCoordinates n) = criticalDim n := by
    exact (Module.finrank_fin_fun ℝ).trans (stressCoordinateCount n)
  have hcod : finrank ℝ (Fin (verticalSlotCount n) → ℝ) = verticalSlotCount n :=
    Module.finrank_fin_fun ℝ
  rw [finrank_top,hcod,hdom] at h
  have hs := (fixedDimensionNumerics hn).exactTarget
  rw [← (measuredHeldEquiv b B).finrank_eq]
  omega

variable (C : B.ker →ₗ[ℝ] Y)

/-- The given residual operator, transported only through the inclusion
of its held forms. There is no independent choice of its entries. -/
def measuredHeldResidual : measuredHeldForms b B →ₗ[ℝ] Y :=
  C.comp (measuredHeldEquiv b B).symm.toLinearMap

@[simp] theorem measuredHeldResidual_apply (q : B.ker) :
    measuredHeldResidual b B C (measuredHeldEquiv b B q) = C q := by
  simp [measuredHeldResidual]

theorem measuredHeldResidual_surjective (hC : Function.Surjective C) :
    Function.Surjective (measuredHeldResidual b B C) :=
  hC.comp (measuredHeldEquiv b B).symm.surjective

/-- The left index space is exactly the kernel of the given compression
on the held coordinates. -/
def measuredStressKernelEquiv : C.ker ≃ₗ[ℝ] (measuredHeldResidual b B C).ker :=
  (measuredHeldEquiv b B).ofSubmodules _ _ (by
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (measuredHeldResidual_apply b B C a).trans ha
    · intro hq
      exact ⟨(measuredHeldEquiv b B).symm q, hq, (measuredHeldEquiv b B).apply_symm_apply q⟩)

/-- Read the residual kernel in its original coordinate slots. A left
vector first belongs to the held kernel, then to the residual kernel. -/
def measuredKernelReading : C.ker →ₗ[ℝ] LinearMap.BilinForm ℝ X :=
  (pencilStressReading b).comp (B.ker.subtype.comp C.ker.subtype)

@[simp] theorem measuredKernelReading_transport (q : C.ker) :
    kernelForm (measuredHeldForms b B) (measuredHeldResidual b B C) (measuredStressKernelEquiv b B C q) =
      measuredKernelReading b B C q := rfl

def measuredRightKernel (u : X) : Submodule ℝ X :=
  (((measuredKernelReading b B C).flip u).flip).ker

def measuredLeftKernel (u : X) : Submodule ℝ C.ker :=
  ((measuredKernelReading b B C).flip u).ker

theorem mem_measuredRightKernel_iff (u w : X) :
    w ∈ measuredRightKernel b B C u ↔ ∀ q : C.ker, pencilStressReading b q.val.val u w = 0 := by
  constructor
  · intro h q
    exact DFunLike.congr_fun (show ((measuredKernelReading b B C).flip u).flip w = 0 from h) q
  · intro h
    change ((measuredKernelReading b B C).flip u).flip w = 0
    ext q
    exact h q

theorem mem_measuredLeftKernel_iff (u : X) (q : C.ker) :
    q ∈ measuredLeftKernel b B C u ↔ ∀ w : X, pencilStressReading b q.val.val u w = 0 := by
  constructor
  · intro h w
    exact DFunLike.congr_fun (show measuredKernelReading b B C q u = 0 from h) w
  · intro h
    change measuredKernelReading b B C q u = 0
    ext w
    exact h w

/-- All tests on the right quantify over the same installed stresses.
Extending this quantifier by the kernel equivalence gives precisely the
right kernel returned by the projective pencil theorem. -/
theorem measuredRightKernel_eq (u : X) :
    measuredRightKernel b B C u = rightAt (measuredHeldForms b B) (measuredHeldResidual b B C) u := by
  ext w
  rw [mem_measuredRightKernel_iff]
  constructor
  · intro h
    change pencilAt _ _ u w = 0
    ext q
    obtain ⟨a, rfl⟩ := (measuredStressKernelEquiv b B C).surjective q
    exact h a
  · intro h q
    exact DFunLike.congr_fun (show pencilAt _ _ u w = 0 from h) (measuredStressKernelEquiv b B C q)

/-- On the left the ambient types differ by the actual residual kernel
identification. That equivalence restricts to the annihilator at the
same material covector. -/
def measuredLeftKernelEquiv (u : X) :
    measuredLeftKernel b B C u ≃ₗ[ℝ] leftAt (measuredHeldForms b B) (measuredHeldResidual b B C) u :=
  (measuredStressKernelEquiv b B C).ofSubmodules _ _ (by
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro h
      obtain ⟨a, rfl⟩ := (measuredStressKernelEquiv b B C).surjective q
      exact ⟨a, h, rfl⟩)

end TrueRows

section SignedTest

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

/-- A direction on any previously chosen large plane.  Both kernels
refer to the installed compression and to this single nonzero vector.
The fixed dimension pays the entire logarithmic test. -/
theorem measuredPencil_on_plane (hn : fixedDimensionThreshold ≤ n)
    (b : Module.Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : B.ker →ₗ[ℝ] Y) (hB : Function.Surjective B) (hC : Function.Surjective C)
    (hY : finrank ℝ Y = n-1) (D : Submodule ℝ X) (hD : n/9 ≤ finrank ℝ D) :
    ∃ u : D, u ≠ 0 ∧ 96 ≤ finrank ℝ (measuredRightKernel b B C (u : X)) ∧
      96 ≤ finrank ℝ (measuredLeftKernel b B C (u : X)) := by
  have hX : finrank ℝ X = n := b.equivFun.finrank_eq.trans (by simp)
  have hlarge := (fixedDimensionThreshold_covers hn).1
  obtain ⟨u,hu,hR,hL⟩ := heldStressPencil_corank96 (measuredHeldForms b B) (measuredHeldResidual b B C)
    hX (measuredHeldForms_finrank b B hn hB) hY (measuredHeldResidual_surjective b B C hC)
    (by omega) D ((fixed_pencil_obstruction hn).1.trans hD)
  rw [← measuredRightKernel_eq b B C] at hR
  rw [← (measuredLeftKernelEquiv b B C (u : X)).finrank_eq] at hL
  exact ⟨u,hu,hR,hL⟩

/-- Inside a positive spectral subspace one can take a plane of the
manuscript's exact dimension. Its positivity is inherited by inclusion;
no generic-plane or transversality assertion enters this selection. -/
theorem exists_positive_measured_plane (Q : QuadraticForm ℝ X) (k : ℕ) (hk : k ≤ sigPos Q) :
    ∃ D : Submodule ℝ X, finrank ℝ D = k ∧ (Q.restrict D).PosDef := by
  obtain ⟨L, hL, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have hdim : finrank ℝ (Fin k → ℝ) ≤ finrank ℝ L := by simpa only [Module.finrank_fin_fun, hL] using hk
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let inc := L.subtype.comp f
  have hi : Function.Injective inc := Subtype.val_injective.comp hf
  let D := inc.range
  have hD : finrank ℝ D = k := (LinearEquiv.ofInjective inc hi).finrank_eq.symm.trans (by simp)
  refine ⟨D, hD, ?_⟩
  intro x hx
  have hm : (x : X) ∈ L := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact (f y).property
  apply hpos (⟨(x : X), hm⟩ : L)
  intro hz
  have zeroVal : (x : X) = 0 := congrArg (fun q : L => (q : X)) hz
  exact hx (Subtype.ext zeroVal)

/-- A positive node retains the chosen sign plane and the actual original
left and right kernel spaces. For a negative node use the same assertion
with the negative quadratic form. -/
def MeasuredPositiveNode (b : Module.Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : B.ker →ₗ[ℝ] Y) (Q : QuadraticForm ℝ X) : Prop :=
  ∃ D : Submodule ℝ X, finrank ℝ D = n/9 ∧ (Q.restrict D).PosDef ∧
    ∃ u : D, u ≠ 0 ∧ 0 < Q (u : X) ∧
      96 ≤ finrank ℝ (measuredRightKernel b B C (u : X)) ∧
      96 ≤ finrank ℝ (measuredLeftKernel b B C (u : X))

/-- Both signs of the nominated stress are attained by the very same
held and residual operators. The nonzero direction can differ between
signs; within each sign it certifies both kernel dimensions. -/
theorem signedMeasuredNodes_of_indices (hn : fixedDimensionThreshold ≤ n)
    (b : Module.Basis (Fin n) ℝ X) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : B.ker →ₗ[ℝ] Y) (hB : Function.Surjective B) (hC : Function.Surjective C)
    (hY : finrank ℝ Y = n-1) (Q : QuadraticForm ℝ X) (hs : n/8 ≤ sigPos Q ∧ n/8 ≤ sigNeg Q) :
    MeasuredPositiveNode b B C Q ∧ MeasuredPositiveNode b B C (-Q) := by
  have hle := (fixed_pencil_obstruction hn).2.1
  have one (T : QuadraticForm ℝ X) (hT : n/8 ≤ sigPos T) : MeasuredPositiveNode b B C T := by
    obtain ⟨D, hD, hpos⟩ := exists_positive_measured_plane T (n/9) (hle.trans hT)
    obtain ⟨u, hu, hr, hl⟩ := measuredPencil_on_plane hn b B C hB hC hY D hD.ge
    exact ⟨D,hD,hpos,u,hu,hpos u hu,hr,hl⟩
  exact ⟨one Q hs.1, one (-Q) (by simpa only [sigPos_neg] using hs.2)⟩

/-- An unchanged physical square may be rescaled. This says which row
of the installed table realizes that square on every actual stress
coordinate vector, rather than asserting vanishing on its kernel. -/
def IsMeasuredSquare (b : Module.Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (x : X) : Prop :=
  ∃ i : Fin (verticalSlotCount n), ∃ a : ℝ, a ≠ 0 ∧
    ∀ s : PencilStressCoordinates n, B s i = a * pencilStressReading b s x x

theorem IsMeasuredSquare.vanishes {b : Module.Basis (Fin n) ℝ X}
    {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)} {x : X}
    (hx : IsMeasuredSquare b B x) (s : B.ker) :
    (pencilStressReading b s.val).toQuadraticMap x = 0 := by
  obtain ⟨i,a,ha,hrow⟩ := hx
  have hz : B (s : PencilStressCoordinates n) i = 0 :=
    congrFun (show B s.val = 0 from s.property) i
  rw [hrow] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

/-- Ordinary rows described by D's actual square-score formula realize
the above algebraic hypothesis directly, including its off-diagonal terms. -/
theorem isMeasuredSquare_of_materialRow (b : Module.Basis (Fin n) ℝ X)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)) (x : X)
    (i : Fin (verticalSlotCount n)) (a : ℝ) (ha : a ≠ 0)
    (hrow : ∀ s, B s i = a * dotProduct (materialSquareRow (b.equivFun x)) s) :
    IsMeasuredSquare b B x := by
  refine ⟨i,a,ha,?_⟩
  intro s
  rw [hrow, materialSquareRow_apply, pencilStressReading_apply]

end SignedTest

section MaterialFiber

variable {n : ℕ} {E H M N D Site : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Countable D]

/-- The actual normal of the reference horizontal immersion at the mark
has rank n−1. This counts the normal of its manifold derivative. -/
theorem pencil_referenceNormal_finrank (hn : fixedDimensionThreshold ≤ n) (hdim : finrank ℝ E = n)
    (ref : M → EuclideanSpace ℝ (Fin (2*n-1))) (x : M)
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref x)) :
    finrank ℝ (normalSpace (I := I) ref x) = n-1 := by
  have h := immersion_normal_rank (I := I) ref x href
  rw [hdim] at h
  have hp := (fixedAbsoluteDimensionNumerics hn).positive
  omega

/-- Use the elected material frames, the actual reference normal and the
named ordinary, singleton and two-point measurements at this mark. The
stress is any nonzero member of the true held kernel. Neither the
dimension of that kernel nor the dimension of a sign plane is an input. -/
theorem MaterialRankInertia.signedMeasuredNodes
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : D → ℕ} {live : ∀ d, Fin (count d) ↪ N}
    {active : D → Finset Site} {name : Site → Finset (Fin (2*(n/2)))}
    (hreal : MaterialRankInertia I g joint basic color count live active name)
    (hn : fixedDimensionThreshold ≤ n) (hdim : finrank ℝ E = n) (x : M) (d : D)
    (ref : M → EuclideanSpace ℝ (Fin (2*n-1)))
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref x))
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x →L[ℝ] ℝ))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (C : B.ker →ₗ[ℝ] (normalSpace (I := I) ref x))
    (hB : Function.Surjective B) (hC : Function.Surjective C)
    (hord : ∀ i, IsMeasuredSquare b B (mvfderiv I (g (live d i)) x))
    (hsingle : ∀ i, ({i} : Finset _) ∉ (active d).image name →
      IsMeasuredSquare b B (mvfderiv I (g (joint i)) x))
    (hpair : ∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ (active d).image name →
      IsMeasuredSquare b B (mvfderiv I (g (joint i)) x + mvfderiv I (g (joint j)) x))
    (t : B.ker) (ht : t ≠ 0) :
    let τ := (pencilStressReading b t.val).toQuadraticMap
    MeasuredPositiveNode b B C τ ∧ MeasuredPositiveNode b B C (-τ) := by
  have ht' : t.val ≠ 0 := fun hz => ht (Subtype.ext hz)
  have hQ := pencilStressQuadratic_ne_zero b ht'
  have hs := hreal.indices x d _ hQ (fun i => (hord i).vanishes t)
    (fun i hi => (hsingle i hi).vanishes t)
    (fun i j hij hc he => (hpair i j hij hc he).vanishes t)
  exact signedMeasuredNodes_of_indices hn b B C hB hC
    (pencil_referenceNormal_finrank hn hdim ref x href) _ hs

end MaterialFiber

section InstalledCompression

variable {n : ℕ} {E H M N D Site Z ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Countable D] [Fintype ι]

/-- At an actual complete mark use the slow four-harmonic coefficient
field, the full masked row list and its true torus angles. Joint
surjectivity on the original stress coordinates supplies both ranks
needed in P02. The returned kernels and the tested quadratic form
therefore use exactly these installed values. -/
theorem MaterialRankInertia.signedCompressionNodes
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : D → ℕ} {live : ∀ d, Fin (count d) ↪ N}
    {active : D → Finset Site} {name : Site → Finset (Fin (2*(n/2)))}
    (hreal : MaterialRankInertia I g joint basic color count live active name)
    (hn : fixedDimensionThreshold ≤ n) (hdim : finrank ℝ E = n)
    (ref : M → EuclideanSpace ℝ (Fin (2*n-1))) (foot : Z → M)
    (held : Z → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (row : Z → ι → PencilStressCoordinates n →ₗ[ℝ] ℝ)
    (coeff : (x : M) → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (normalSpace (I := I) ref x))
    (angle : Z → ι → Real.Angle) (wave : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))
    (z : Z) (d : D)
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref (foot z)))
    (b : Module.Basis (Fin n) ℝ (TangentSpace I (foot z) →L[ℝ] ℝ))
    (hstack : Function.Surjective ((held z).prod
      (Stress.ambientCompression (V := fun _ : M => PencilStressCoordinates n)
        (E := fun x => normalSpace (I := I) ref x) foot row coeff angle wave z)))
    (hord : ∀ i, IsMeasuredSquare b (held z) (mvfderiv I (g (live d i)) (foot z)))
    (hsingle : ∀ i, ({i} : Finset _) ∉ (active d).image name →
      IsMeasuredSquare b (held z) (mvfderiv I (g (joint i)) (foot z)))
    (hpair : ∀ i j, i ≠ j → color i = color j → ({i,j} : Finset _) ∉ (active d).image name →
      IsMeasuredSquare b (held z) (mvfderiv I (g (joint i)) (foot z) +
        mvfderiv I (g (joint j)) (foot z)))
    (t : (held z).ker) (ht : t ≠ 0) :
    let C := Stress.Phase1.compression (V := fun _ : M => PencilStressCoordinates n)
      (E := fun x => normalSpace (I := I) ref x) foot held row coeff angle wave z
    let τ := (pencilStressReading b t.val).toQuadraticMap
    MeasuredPositiveNode b (held z) C τ ∧ MeasuredPositiveNode b (held z) C (-τ) := by
  obtain ⟨hB,hC⟩ := (Stress.surjective_held_ambientCompression_iff
    (V := fun _ : M => PencilStressCoordinates n) (E := fun x => normalSpace (I := I) ref x)
    foot held row coeff angle wave z).mp hstack
  exact hreal.signedMeasuredNodes hn hdim (foot z) d ref href b (held z) _ hB hC
    hord hsingle hpair t ht

end InstalledCompression

end CriticalEmbedding.Endpoint

