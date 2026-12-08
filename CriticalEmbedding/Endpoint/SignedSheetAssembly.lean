import CriticalEmbedding.Endpoint.PencilDimensionAssembly
import CriticalEmbedding.SignedPencils.P03.PhysicalDefinitePlanes
import CriticalEmbedding.SignedPencils.P04.OpenedMaterialPhase

/-!
# The installed full pencil on its signed sheets

The full divided shape operator acts on the whole symmetric stress
fiber. Its residual on the held kernel has a smaller domain. The
coordinate comparison below preserves both physical rows of the full
operator and the mixed bilinear readings on its kernel. The
projective normal, the local sheet and its physical opening then refer
to the same full operator (lines 1907–1940).
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set Module Manifold Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open Coefficients Coefficients.Continuation Incidence CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open SignedPencilScratch (pencilTestDim)
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances InnerProductSpace Matrix

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev sheetGraphOpen {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (D W : Submodule ℝ A) (U : Set (D →L[ℝ] W)) : Prop := IsOpen U

private abbrev sheetTangentNorm {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    NormedAddCommGroup (TangentSpace I x) := by
  change NormedAddCommGroup F
  infer_instance

private abbrev sheetTangentNormedSpace {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    letI : NormedAddCommGroup (TangentSpace I x) := sheetTangentNorm I x
    NormedSpace ℝ (TangentSpace I x) := by
  letI : NormedAddCommGroup (TangentSpace I x) := sheetTangentNorm I x
  change NormedSpace ℝ F
  infer_instance

attribute [local instance 2200] sheetTangentNorm sheetTangentNormedSpace

private abbrev sheetTangentFiniteDimensional {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    FiniteDimensional ℝ (TangentSpace I x) := by
  change FiniteDimensional ℝ F
  infer_instance

attribute [local instance 2200] sheetTangentFiniteDimensional

/-- Rank of the material tangent model directly from the supplied true
cotangent basis. -/
theorem sheetModelDimension {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (b : Basis (Fin n) ℝ (StrongDual ℝ X)) : finrank ℝ X = n := by
  let d : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  have h : finrank ℝ (StrongDual ℝ X) = finrank ℝ X := d.symm.finrank_eq.trans Subspace.dual_finrank_eq
  exact h.symm.trans (b.equivFun.finrank_eq.trans (by simp))

section Coordinates

variable {n : ℕ} {X S F Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup Y] [Module ℝ Y]

/-- Coordinate identities for a single installed normal table. The
source and target frames may vary with the mark. A mixed reading need
only be checked on the two finite material basis indices. -/
structure InstalledPencilRows (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] F)
    (b : Basis (Fin n) ℝ (StrongDual ℝ X)) (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] Y) where
  source : S ≃ₗ[ℝ] PencilStressCoordinates n
  target : F ≃ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y)
  stack : ∀ z : S, target (C z) = (B (source z), R (source z))
  entry : ∀ (q : C.ker) (i k : Fin n),
    mixedStressPencil j C (b i) (b k) q = pencilStressReading b (source q.val) (b i) (b k)

variable {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
  {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
  {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {R : PencilStressCoordinates n →ₗ[ℝ] Y}
  (a : InstalledPencilRows j C b B R)

private theorem eq_on_stress_basis {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f g : PencilStressCoordinates n →ₗ[ℝ] U)
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply LinearMap.ext
  intro v
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hv]
  simp only [map_sum, map_smul, h]

/-- Construct the comparison from finite component tests on the actual
symmetric tensor basis. Neither the equality of kernels nor any pencil
rank or transversality is among these tests. -/
def InstalledPencilRows.ofTensorBasis
    (source : S ≃ₗ[ℝ] PencilStressCoordinates n)
    (target : F ≃ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y))
    (hstack : ∀ i, target (C (source.symm (Pi.single i 1))) =
      (B (Pi.single i 1), R (Pi.single i 1)))
    (hreading : ∀ h (i k : Fin n),
      (b i) (contractionKernelCovectorEval (j (source.symm (Pi.single h 1))) (b k)) =
        pencilStressReading b (Pi.single h 1) (b i) (b k)) : InstalledPencilRows j C b B R where
  source := source
  target := target
  stack z := by
    let L := (target.toLinearMap.comp C.toLinearMap).comp source.symm.toLinearMap
    have he := eq_on_stress_basis L (B.prod R) hstack
    calc
      target (C z) = L (source z) := by simp [L]
      _ = _ := DFunLike.congr_fun he (source z)
  entry q i k := by
    let read := ((b i).comp ((contractionKernelCovectorOperator j.toLinearMap) (b k))).toLinearMap
    let rhs := ((pencilStressReading b).flip (b i)).flip (b k)
    have he := eq_on_stress_basis (read.comp source.symm.toLinearMap) rhs (fun h => hreading h i k)
    calc
      mixedStressPencil j C (b i) (b k) q = read q.val := rfl
      _ = (read.comp source.symm.toLinearMap) (source q.val) := by simp
      _ = _ := DFunLike.congr_fun he (source q.val)

/-- Equality of the physical form on arbitrary covectors follows from
its entries in the actual material basis, including off-diagonal tests. -/
theorem InstalledPencilRows.form (q : C.ker) :
    physicalStressBilinear j C q = pencilStressReading b (a.source q.val) := by
  apply b.ext
  intro i
  apply b.ext
  intro k
  exact a.entry q i k

theorem InstalledPencilRows.quadratic (q : C.ker) :
    physicalStressQuadratic j C q = (pencilStressReading b (a.source q.val)).toQuadraticMap :=
  congrArg (fun t : LinearMap.BilinForm ℝ (StrongDual ℝ X) => t.toQuadraticMap) (a.form q)

theorem InstalledPencilRows.read (q : C.ker) (u v : StrongDual ℝ X) :
    mixedStressPencil j C u v q = pencilStressReading b (a.source q.val) u v :=
  congrArg (fun t : LinearMap.BilinForm ℝ (StrongDual ℝ X) => t u v) (a.form q)

include a in
/-- Full physical surjectivity and the two original held/compressed
surjectivities are equivalent. No metric preservation is needed of
the coordinates to transport these two equations. -/
theorem InstalledPencilRows.surjective_iff :
    Function.Surjective C ↔ Function.Surjective B ∧ Function.Surjective (R.domRestrict B.ker) := by
  rw [← Stress.surjective_prod_iff_held_kernel]
  constructor
  · intro h y
    obtain ⟨v, hv⟩ := h (a.target.symm y)
    refine ⟨a.source v, ?_⟩
    change (B (a.source v),R (a.source v)) = y
    rw [← a.stack, hv, a.target.apply_symm_apply]
  · intro h y
    obtain ⟨v,hv⟩ := h (a.target y)
    refine ⟨a.source.symm v, a.target.injective ?_⟩
    rw [a.stack, a.source.apply_symm_apply]
    exact hv

private theorem InstalledPencilRows.zero_components (q : C.ker) :
    B (a.source q.val) = 0 ∧ R (a.source q.val) = 0 := by
  have h := (a.stack q.val).symm
  rw [show C q.val = 0 from q.property, map_zero] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Read the two successive original kernels from the single physical
kernel, with no numerical choice of a new nullspace basis. -/
def InstalledPencilRows.kernelEquiv : C.ker ≃ₗ[ℝ] (R.domRestrict B.ker).ker where
  toFun q := ⟨⟨a.source q.val, (a.zero_components q).1⟩, (a.zero_components q).2⟩
  invFun q := ⟨a.source.symm q.val.val, by
    change C (a.source.symm q.val.val) = 0
    apply a.target.injective
    rw [a.stack, a.source.apply_symm_apply, map_zero]
    exact Prod.ext q.val.property q.property⟩
  left_inv q := Subtype.ext (a.source.symm_apply_apply q.val)
  right_inv q := Subtype.ext (Subtype.ext (a.source.apply_symm_apply q.val.val))
  map_add' u v := Subtype.ext (Subtype.ext (a.source.map_add u.val v.val))
  map_smul' r u := Subtype.ext (Subtype.ext (a.source.map_smul r u.val))

include a in
/-- Physical and measured right kernels are equal as subspaces of the
same covectors. This assertion preserves all future restrictions of the
direction or the chosen right vectors. -/
theorem InstalledPencilRows.right (u : StrongDual ℝ X) :
    (mixedStressPencil j C u).ker = measuredRightKernel b B (R.domRestrict B.ker) u := by
  ext v
  rw [mem_measuredRightKernel_iff]
  constructor
  · intro hv q
    obtain ⟨w, rfl⟩ := a.kernelEquiv.surjective q
    exact (a.read w u v).symm.trans (DFunLike.congr_fun
      (show mixedStressPencil j C u v = 0 from hv) w)
  · intro hv
    change mixedStressPencil j C u v = 0
    ext w
    exact (a.read w u v).trans (hv (a.kernelEquiv w))

/-- On the left the physical Riesz cokernel is isomorphic, by the actual
coordinate reader, to the subspace of coefficient stresses with zero
mixed readings. No identification of inner products is implicit here. -/
def InstalledPencilRows.left (u : StrongDual ℝ X) :
    (mixedStressRieszPencil j C u).rangeᗮ ≃ₗ[ℝ] measuredLeftKernel b B (R.domRestrict B.ker) u :=
  a.kernelEquiv.ofSubmodules _ _ (by
    ext w
    rw [mem_measuredLeftKernel_iff]
    constructor
    · rintro ⟨z,hz,rfl⟩ v
      exact (a.read z u v).symm.trans ((mem_mixedRiesz_left_iff j C u z).mp hz v)
    · intro hw
      obtain ⟨z,rfl⟩ := a.kernelEquiv.surjective w
      refine ⟨z,(mem_mixedRiesz_left_iff j C u z).mpr ?_,rfl⟩
      intro v
      exact (a.read z u v).trans (hw v))

include a in
/-- The actual reference splitting pays the physical square-pencil
equality. It is derived from the coordinates of the full target and
the residual normal, not from the dimension of the held domain. -/
theorem InstalledPencilRows.dimension [FiniteDimensional ℝ Y] (hn : fixedDimensionThreshold ≤ n)
    (hY : finrank ℝ Y = n-1) :
    finrank ℝ S = finrank ℝ F + finrank ℝ X := by
  have hX := sheetModelDimension b
  have hs := a.source.finrank_eq
  have ht := a.target.finrank_eq
  simp only [PencilStressCoordinates, Module.finrank_fin_fun, stressCoordinateCount] at hs
  rw [Module.finrank_prod, Module.finrank_fin_fun, hY] at ht
  have href := (fixedDimensionNumerics hn).exactTarget
  have hn' := (fixedDimensionNumerics hn).sourceDimension
  omega

end Coordinates

section Tail

/-- The explicit threshold works simultaneously for every positive
requested opening corank at most the paper's 96. -/
theorem sheetTestDim_le_fixed {n r : ℕ} (hn : fixedDimensionThreshold ≤ n) (hr : r ≤ 96) :
    pencilTestDim r n + 1 ≤ n/9 := by
  have hn' := (fixedAbsoluteDimensionNumerics hn).positive
  have nr : (r : ℝ) ≤ 96 := by exact_mod_cast hr
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hN : 0 ≤ Real.log (3 * (n : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3*n))
  have hR : 0 ≤ Real.log ((r : ℝ)+1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) r; linarith)
  have hmono : Real.log ((r : ℝ)+1) ≤ Real.log ((96 : ℝ)+1) :=
    Real.log_le_log (by positivity) (by linarith)
  have h₃ : 8*(r : ℝ)^3 ≤ 8*(96 : ℝ)^3 := by gcongr
  have h₄ : 8*(r : ℝ)^2 ≤ 8*(96 : ℝ)^2 := by gcongr
  have htest : pencilTestDim r n ≤ pencilTestDim 96 n := by
    unfold SignedPencilScratch.pencilTestDim
    apply Nat.add_le_add_right
    apply Nat.ceil_mono
    exact add_le_add (mul_le_mul_of_nonneg_right h₃ (div_nonneg hN h2))
      (mul_le_mul h₄ (div_le_div_of_nonneg_right hmono h2) (div_nonneg hR h2) (by positivity))
  exact (Nat.add_le_add_right htest 1).trans (fixed_pencil_obstruction hn).1

/-- The signed-coordinate count in P03 and the signature indices in
D's inertia election give exactly the same dimensions, including for
a degenerate quadratic form. -/
theorem elected_signed_indices {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) :
    signedInertiaIndex Q 1 = sigPos Q ∧ signedInertiaIndex Q (-1) = sigNeg Q := by
  have pos (s : ℝ) (P : QuadraticForm ℝ V) (h : ∀ x, s*Q x = P x) : signedInertiaIndex Q s = sigPos P := by
    apply Nat.le_antisymm
    · obtain ⟨D,hD,hpos⟩ := exists_definite_testPlane_of_index Q s (k := signedInertiaIndex Q s) le_rfl
      rw [← hD]
      apply le_sigPos_of_posDef
      intro x hx
      change 0 < P (x : V)
      rw [← h]
      exact hpos x x.property (fun hz => hx (Subtype.ext hz))
    · obtain ⟨D,hD,hpos⟩ := exists_finrank_eq_sigPos_and_posDef P
      rw [← hD]
      apply definite_testPlane_finrank_le_index
      intro x hx hne
      rw [h]
      exact hpos ⟨x,hx⟩ (fun hz => hne (congrArg Subtype.val hz))
  exact ⟨pos 1 Q (fun _ => one_mul _),
    (pos (-1) (-Q) (fun _ => neg_one_mul _)).trans sigPos_neg⟩

end Tail

section MaterialElection

variable {n : ℕ} {V H M N D Site S F Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Countable D]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup Y] [Module ℝ Y]

/-- Read the nominated physical tensor through the full operator at its
true mark, and apply the original single-parameter inertia election.
The resulting signed indices belong to A's physical stress quadratic. -/
theorem MaterialRankInertia.physicalStressIndices
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : D → ℕ} {live : ∀ d, Fin (count d) ↪ N}
    {active : D → Finset Site} {name : Site → Finset (Fin (2*(n/2)))}
    (hreal : MaterialRankInertia I g joint basic color count live active name)
    (x : M) (d : D) (j : S ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x)) (C : S →L[ℝ] F)
    (b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] Y)
    (a : letI : FiniteDimensional ℝ (TangentSpace I x) := sheetTangentFiniteDimensional I x
         InstalledPencilRows j C b B R)
    (q : C.ker) (hq : q ≠ 0)
    (hord : ∀ i, IsMeasuredSquare b B (mvfderiv I (g (live d i)) x))
    (hsingle : ∀ i, ({i} : Finset _) ∉ (active d).image name → IsMeasuredSquare b B (mvfderiv I (g (joint i)) x))
    (hpair : ∀ i k, i ≠ k → color i = color k → ({i,k} : Finset _) ∉ (active d).image name →
      IsMeasuredSquare b B (mvfderiv I (g (joint i)) x + mvfderiv I (g (joint k)) x)) :
    letI : FiniteDimensional ℝ (TangentSpace I x) := sheetTangentFiniteDimensional I x
    n/8 ≤ signedInertiaIndex (physicalStressQuadratic j C q) 1 ∧
    n/8 ≤ signedInertiaIndex (physicalStressQuadratic j C q) (-1) := by
  letI : FiniteDimensional ℝ (TangentSpace I x) := sheetTangentFiniteDimensional I x
  let t := (a.kernelEquiv q).val
  have ht : a.source q.val ≠ 0 := fun hz => hq (Subtype.ext (a.source.injective (hz.trans a.source.map_zero.symm)))
  have hsig := hreal.indices x d _ (pencilStressQuadratic_ne_zero b ht)
    (fun i => (hord i).vanishes t) (fun i hi => (hsingle i hi).vanishes t)
    (fun i k hik hc he => (hpair i k hik hc he).vanishes t)
  rw [(elected_signed_indices _).1, (elected_signed_indices _).2, a.quadratic q]
  exact hsig

end MaterialElection

section Sheets

variable {n : ℕ} {X S F Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
  {j : S ≃ₗ[ℝ] SymmetricSquare X} {C : S →L[ℝ] F}
  {b : Basis (Fin n) ℝ (StrongDual ℝ X)}
  {B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ)}
  {R : PencilStressCoordinates n →ₗ[ℝ] Y}

/-- Sign, normal surjectivity and the two actual exact kernels required
for an ordinary opening from this single material covector. -/
structure PhysicalSheetPoint (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] F)
    (q : C.ker) (s : ℝ) (r : ℕ) (D : Submodule ℝ (StrongDual ℝ X))
    (l : StrongDual ℝ (StrongDual ℝ X)) (ξ : StrongDual ℝ X) : Prop where
  mem_plane : ξ ∈ D
  coordinate : l ξ = 1
  nonzero : ξ ≠ 0
  sign : 0 < s * mixedStressPencil j C ξ ξ q
  right : finrank ℝ (mixedStressPencil j C ξ).ker = r
  left : finrank ℝ (mixedStressRieszPencil j C ξ).rangeᗮ = r
  normal : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ)).comp
    ((mixedStressRieszPencil j C).comp (materialChartTangent D l).subtypeL))

/-- The same patch simultaneously parametrizes the physical and the
original measured exact-r locus. The dimension is that of the signed
projective slice after its r² Schur equations. -/
def InstalledSheetPatch (a : InstalledPencilRows j C b B R) (q : C.ker) (s : ℝ) (r : ℕ)
    (D : Submodule ℝ (StrongDual ℝ X)) (l : StrongDual ℝ (StrongDual ℝ X))
    (ξ : StrongDual ℝ X) : Prop :=
  PhysicalSheetPoint j C q s r D l ξ ∧
  finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) ξ) = r ∧
  finrank ℝ (measuredLeftKernel b B (R.domRestrict B.ker) ξ) = r ∧
  ∃ d : ℕ, d + r*r + 1 = finrank ℝ D ∧
    ∃ (φ : (Fin d → ℝ) → materialChartTangent D l)
      (read : materialChartTangent D l →L[ℝ] (Fin d → ℝ))
      (U : Set (Fin d → ℝ)) (O : Set (materialChartTangent D l)),
      IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ 0 ∈ O ∧ φ 0 = 0 ∧ AnalyticOnNhd ℝ φ U ∧
      BijOn φ U (O ∩ {p | finrank ℝ (mixedStressPencil j C (ξ+p)).ker = r}) ∧
      BijOn φ U (O ∩ {p | finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) (ξ+p)) = r}) ∧
      (∀ y ∈ U, read (φ y) = y) ∧
      ∀ y ∈ U, let v := ξ + (φ y : StrongDual ℝ X)
        PhysicalSheetPoint j C q s r D l v ∧
        finrank ℝ (measuredLeftKernel b B (R.domRestrict B.ker) v) = r

/-- The high direction and analytic exact-r sheets lie in one physical
projective chart of the elected signed plane. -/
def InstalledSheetArc (a : InstalledPencilRows j C b B R) (q : C.ker) (s : ℝ) (r : ℕ)
    (D T : Submodule ℝ (StrongDual ℝ X)) : Prop :=
    ∃ (u : T) (l : StrongDual ℝ (StrongDual ℝ X)),
      ‖u‖ = 1 ∧ ‖l‖ = 1 ∧ l u = 1 ∧ 0 < s*mixedStressPencil j C u u q ∧
      r ≤ finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) (u : StrongDual ℝ X)) ∧
      r ≤ finrank ℝ (measuredLeftKernel b B (R.domRestrict B.ker) (u : StrongDual ℝ X)) ∧
      ∃ γ : ℝ → materialChartTangent D l, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), InstalledSheetPatch a q s r D l ((u : StrongDual ℝ X) + (γ t : StrongDual ℝ X))

/-- The actual test plane is an argument of the geometric normal
condition. A smaller prescribed plane of dimension d+1 and a whole
elected n/9-plane can both be used. -/
theorem InstalledPencilRows.signedSheetOnTest (a : InstalledPencilRows j C b B R)
    (hn : fixedDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1)
    (hB : Function.Surjective B) (hR : Function.Surjective (R.domRestrict B.ker))
    (q : C.ker) (s : ℝ) {r : ℕ} (hr : 1 ≤ r) (hmax : r ≤ 96)
    (D T : Submodule ℝ (StrongDual ℝ X)) (hTD : T ≤ D)
    (hdef : StressDefiniteOn j C q s D) (hT : pencilTestDim r n + 1 ≤ finrank ℝ T)
    (hgood : ∀ u : T, ‖u‖ = 1 → r ≤ finrank ℝ (mixedStressPencil j C u).ker →
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
        ((mixedStressRieszPencil j C).comp T.subtypeL))) :
    InstalledSheetArc a q s r D T := by
  have hC := a.surjective_iff.mpr ⟨hB,hR⟩
  have hX := sheetModelDimension b
  have hdim := a.dimension hn hY
  have hlarge := (fixedDimensionThreshold_covers hn).1
  have hrn : r ≤ finrank ℝ X := by omega
  obtain ⟨u,l,hu,hl,hlu,hsg,high,γ,hγ,han,hnear⟩ :=
    signed_exact_corank_sheet_from_definite_plane j C hC hdim hr hrn q s D T hTD hdef
      (by simpa only [hX] using hT) hgood
  have hpair (v : StrongDual ℝ X) := mixedStress_right_left_finrank j C hC hdim v
  refine ⟨u,l,hu,hl,hlu,hsg,?_,?_,γ,hγ,han,?_⟩
  · rwa [← a.right]
  · rw [← (a.left u).finrank_eq, ← hpair]; exact high
  filter_upwards [hnear] with t ht
  let ξ := (u : StrongDual ℝ X) + (γ t : StrongDual ℝ X)
  obtain ⟨hD, hcoord, hrank, d, hd, φ, read, U, O, hU, hU₀, hO, hO₀,
    hφ, hφan, hbij, hread, _, hguard⟩ := ht
  have guard (p : materialChartTangent D l) (hp : p ∈ O) := hguard p hp
  have hx := guard 0 hO₀
  change ξ + (0 : materialChartTangent D l) ∈ D ∧ _ at hx
  simp only [Submodule.coe_zero, add_zero] at hx
  have hrank' : finrank ℝ (mixedStressPencil j C ξ).ker = r := hrank
  have normalAt (v : StrongDual ℝ X)
      (hv : ξ + ((0 : materialChartTangent D l) : StrongDual ℝ X) = v) :
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C v)).comp
        ((mixedStressRieszPencil j C).comp (materialChartTangent D l).subtypeL)) := by
    subst v
    exact (guard 0 hO₀).2.2.2.2
  have hpt : PhysicalSheetPoint j C q s r D l ξ :=
    ⟨hD,hcoord,hx.2.2.1,hx.2.2.2.1,hrank',(hpair ξ).symm.trans hrank',
      normalAt ξ (by rw [Submodule.coe_zero,add_zero])⟩
  refine ⟨hpt, (congrArg (fun L : Submodule ℝ (StrongDual ℝ X) => finrank ℝ L) (a.right ξ)).symm.trans hrank',
    (a.left ξ).finrank_eq.symm.trans hpt.left, d,hd,φ,read,U,O,hU,hU₀,hO,hO₀,hφ,hφan,hbij,?_,hread,?_⟩
  · have locus : {p : materialChartTangent D l |
          finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) (ξ+p)) = r} =
        {p : materialChartTangent D l | finrank ℝ (mixedStressPencil j C (ξ+p)).ker = r} := by
        ext p
        change (finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) (ξ+p)) = r) ↔
          finrank ℝ (mixedStressPencil j C (ξ+p)).ker = r
        rw [← a.right (ξ+p)]
    rw [locus]
    exact hbij
  · intro y hy
    let v := ξ + (φ y : StrongDual ℝ X)
    obtain ⟨hp,hr'⟩ := hbij.mapsTo hy
    obtain ⟨hv,hv₁,hnz,hs,hsub⟩ := guard (φ y) hp
    have hleft : finrank ℝ (mixedStressRieszPencil j C v).rangeᗮ = r := (hpair v).symm.trans hr'
    exact ⟨⟨hv,hv₁,hnz,hs,hr',hleft,hsub⟩,(a.left v).finrank_eq.symm.trans hleft⟩

/-- The explicit Schur transversality condition to be supplied by the
actual plane election. This is a statement about the material Riesz
operator at its normalized high nodes. -/
def GoodMaterialTest (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] F) (r : ℕ)
    (T : Submodule ℝ (StrongDual ℝ X)) : Prop :=
  ∀ u : T, ‖u‖ = 1 → r ≤ finrank ℝ (mixedStressPencil j C u).ker →
    Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      ((mixedStressRieszPencil j C).comp T.subtypeL))

/-- An open set of signed planes for the same installed map. Every plane
has an unconditional real high node. On a transverse elected test the
additional conclusion is an actual exact-r sheet. -/
def InstalledSignedSheetFamily (a : InstalledPencilRows j C b B R) (q : C.ker) (s : ℝ) (r : ℕ) : Prop :=
  ∃ D W : Submodule ℝ (StrongDual ℝ X), IsCompl D W ∧ finrank ℝ D = n/9 ∧
    ∃ U : Set (D →L[ℝ] W), sheetGraphOpen D W U ∧ 0 ∈ U ∧ ∀ L ∈ U,
      let P := testPlaneGraph D W L
      finrank ℝ P = n/9 ∧ StressDefiniteOn j C q s P ∧
      (∃ u : P, ‖u‖ = 1 ∧ 0 < s*mixedStressPencil j C u u q ∧
        96 ≤ finrank ℝ (measuredRightKernel b B (R.domRestrict B.ker) (u : StrongDual ℝ X)) ∧
        96 ≤ finrank ℝ (measuredLeftKernel b B (R.domRestrict B.ker) (u : StrongDual ℝ X))) ∧
      (GoodMaterialTest j C r P → InstalledSheetArc a q s r P P) ∧
      ∀ T : Submodule ℝ (StrongDual ℝ X), T ≤ P → finrank ℝ T = pencilTestDim r n + 1 →
        GoodMaterialTest j C r T → InstalledSheetArc a q s r P T

/-- Use the literal fixed threshold in the physical graph-family theorem.
No comparison of that expression with an arbitrary classical choice of
a tail threshold is required. -/
theorem InstalledPencilRows.signedSheetFamily (a : InstalledPencilRows j C b B R)
    (hn : fixedDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1)
    (hB : Function.Surjective B) (hR : Function.Surjective (R.domRestrict B.ker))
    (q : C.ker) (s : ℝ) (hs : n/8 ≤ signedInertiaIndex (physicalStressQuadratic j C q) s)
    {r : ℕ} (hr : 1 ≤ r) (hmax : r ≤ 96) : InstalledSignedSheetFamily a q s r := by
  have hX := sheetModelDimension b
  have hC := a.surjective_iff.mpr ⟨hB,hR⟩
  have hdim := a.dimension hn hY
  have hlarge := (fixedDimensionThreshold_covers hn).1
  have h96 : 96 ≤ finrank ℝ X := by omega
  have htest := sheetTestDim_le_fixed hn (le_rfl : 96 ≤ 96)
  have hsmall := sheetTestDim_le_fixed hn hmax
  obtain ⟨D,W,hDW,hD,U,hU,hU₀,hgraphs⟩ := signed_highNodes_in_open_graph_family j C hC hdim q s
    ((fixed_pencil_obstruction hn).2.1.trans hs) (by decide : 1 ≤ 96) h96 (by simpa only [hX] using htest)
  refine ⟨D,W,hDW,hD,U,hU,hU₀,?_⟩
  intro L hL
  let P := testPlaneGraph D W L
  obtain ⟨hP,hdef,_,hall⟩ := hgraphs L hL
  have dimP : finrank ℝ P = n/9 := hP
  have testP : pencilTestDim 96 (finrank ℝ X) + 1 ≤ finrank ℝ P := by
    rw [hX,dimP]
    exact htest
  obtain ⟨u,hu,hsg,hk,hleft⟩ := hall P le_rfl testP
  refine ⟨hP,hdef,⟨u,hu,hsg,?_,?_⟩,?_,?_⟩
  · rwa [← a.right]
  · rwa [← (a.left u).finrank_eq]
  · intro hg
    exact a.signedSheetOnTest hn hY hB hR q s hr hmax P P le_rfl hdef (hsmall.trans hP.ge) hg
  · intro T hTP hT hg
    exact a.signedSheetOnTest hn hY hB hR q s hr hmax P T hTP hdef hT.ge hg

section Opened

open CriticalEmbedding.Correction.Phase1
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Take the material derivative and physical row readings on this
particular exact-sheet point. The P04 result keeps the same scalar
phase, right pair, divisor and Gaussian correction at its opened point. -/
theorem PhysicalSheetPoint.openedPhase (family : X → S →L[ℝ] F) (x₀ : X)
    (hfamily : DifferentiableAt ℝ family x₀) (a : InstalledPencilRows j C b B R)
    (hvalue : family x₀ = C)
    (hn : fixedDimensionThreshold ≤ n) (hY : finrank ℝ Y = n-1)
    (hB : Function.Surjective B) (hR : Function.Surjective (R.domRestrict B.ker))
    {q : C.ker} {s : ℝ} {r : ℕ} {D : Submodule ℝ (StrongDual ℝ X)}
    {l : StrongDual ℝ (StrongDual ℝ X)} {ξ : StrongDual ℝ X}
    (hpoint : PhysicalSheetPoint j C q s r D l ξ)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ X)
    (b₁ b₂ : (mixedStressRieszPencil j C ξ).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C ξ).rangeᗮ)
    (hgood :
      let red := (mixedStressRieszPencil j C ξ).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C (fderiv ℝ family x₀) e ξ b₁ row
      let H := materialShapeTables j metric C (fderiv ℝ family x₀) e ξ b₂ row
      let X₀ := columnsOfRealImag A.1 H.1
      let F₀ := columnsOfRealImag A.2 H.2
      9 ≤ ((phaseRowGram X₀ F₀).map Complex.re).rank ∧
        ∃ g : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X₀ F₀ i g))
    {δ : ℝ} (hδ : 0 < δ) :
    family x₀ = C ∧ HasFDerivAt family (fderiv ℝ family x₀) x₀ ∧
    ∃ v : (mixedStressRieszPencil j C ξ).ker, (v = b₂ ∨ v = -b₂) ∧
      SignedOpenedPhysicalPhaseAt j metric C (fderiv ℝ family x₀) e ξ (materialChartTangent D l).subtypeL q s
        ![(b₁ : StrongDual ℝ X),(v : StrongDual ℝ X)] δ :=
  ⟨hvalue,hfamily.hasFDerivAt,exists_opened_material_phase_of_rank_and_readings j metric C (fderiv ℝ family x₀) e
    (a.surjective_iff.mpr ⟨hB,hR⟩) (a.dimension hn hY) ξ (materialChartTangent D l).subtypeL
    q s hpoint.sign hpoint.normal b₁ b₂ target hgood hδ⟩

end Opened
end Sheets

section ActualNormal

variable {n : ℕ} {V H M N D Site S F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Countable D]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Specialize both signed plane families to the installed material
fiber after the joint election. The numerical bounds precede the reference
immersion, the row table and every angular derivative. The exact-r
conclusions use the stated Schur condition on the actual elected plane. -/
theorem MaterialRankInertia.signedSheetFamilies
    {g : N → M → ℝ} {joint : Fin (2*(n/2)) ↪ N} {basic : Fin (n/20) ↪ N}
    {color : Fin (2*(n/2)) → Bool} {count : D → ℕ} {live : ∀ d, Fin (count d) ↪ N}
    {active : D → Finset Site} {name : Site → Finset (Fin (2*(n/2)))}
    (hreal : MaterialRankInertia I g joint basic color count live active name)
    (hn : fixedDimensionThreshold ≤ n) (hdim : finrank ℝ V = n)
    (x : M) (d : D) (ref : M → EuclideanSpace ℝ (Fin (2*n-1)))
    (href : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2*n-1))) ref x))
    (j : S ≃ₗ[ℝ] SymmetricSquare (TangentSpace I x)) (C : S →L[ℝ] F)
    (b : Basis (Fin n) ℝ (StrongDual ℝ (TangentSpace I x)))
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] (normalSpace (I := I) ref x))
    (a : letI : FiniteDimensional ℝ (TangentSpace I x) := sheetTangentFiniteDimensional I x
         InstalledPencilRows j C b B R) (hC : Function.Surjective C) (q : C.ker) (hq : q ≠ 0)
    (hord : ∀ i, IsMeasuredSquare b B (mvfderiv I (g (live d i)) x))
    (hsingle : ∀ i, ({i} : Finset _) ∉ (active d).image name → IsMeasuredSquare b B (mvfderiv I (g (joint i)) x))
    (hpair : ∀ i k, i ≠ k → color i = color k → ({i,k} : Finset _) ∉ (active d).image name →
      IsMeasuredSquare b B (mvfderiv I (g (joint i)) x + mvfderiv I (g (joint k)) x)) :
    letI : FiniteDimensional ℝ (TangentSpace I x) := sheetTangentFiniteDimensional I x
    ∀ r : ℕ, 1 ≤ r → r ≤ 96 →
      InstalledSignedSheetFamily a q 1 r ∧ InstalledSignedSheetFamily a q (-1) r := by
  letI : FiniteDimensional ℝ (TangentSpace I x) := sheetTangentFiniteDimensional I x
  have hs := hreal.physicalStressIndices x d j C b B R a q hq hord hsingle hpair
  have hy := pencil_referenceNormal_finrank hn hdim ref x href
  obtain ⟨hB,hR⟩ := a.surjective_iff.mp hC
  intro r hr hmax
  exact ⟨a.signedSheetFamily hn hy hB hR q 1 hs.1 hr hmax,
    a.signedSheetFamily hn hy hB hR q (-1) hs.2 hr hmax⟩

end ActualNormal

end CriticalEmbedding.Endpoint
