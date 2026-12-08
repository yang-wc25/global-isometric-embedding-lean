import CriticalEmbedding.SignedPencils.P03.IntrinsicCubicRank
import CriticalEmbedding.SignedPencils.P03.WeakKernelContinuation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Instances.Matrix

/-!
# An open cubic-good set on the real exact-corank sheet

The two kernels of the same held pencil are transported by Schur graphs.
A rank minor at the center uses finitely many actual discrete labels.
Continuing the entire left basis and the two right vectors preserves
that same minor on a neighborhood in the exact-corank locus.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology SignedPencilScratch
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped TensorProduct ContDiff

section KernelCoordinates

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

/-- Hilbert coordinates let the left stresses vary without introducing a
norm or an inner product instance on an algebraic stress space. -/
abbrev CubicKernelCoordinates (Y : Type*) [AddCommGroup Y] [Module ℝ Y] :=
  EuclideanSpace ℝ (Fin (finrank ℝ Y))

def cubicKernelCoordinatesEquiv (Y : Type*) [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ Y] : Y ≃ₗ[ℝ] CubicKernelCoordinates Y :=
  (finBasis ℝ Y).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ Y) → ℝ)).symm

private def coordinateKernelOperator (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (u : X) :
    CubicKernelCoordinates Y →ₗ[ℝ] CubicKernelCoordinates Z :=
  (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ Z) → ℝ)).symm.toLinearMap.comp
    ((LinearMap.pi fun i => ((M u).flip (finBasis ℝ Z i))).comp
      (cubicKernelCoordinatesEquiv Y).symm.toLinearMap)

def coordinateKernelPencil (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) :
    X →L[ℝ] CubicKernelCoordinates Y →L[ℝ] CubicKernelCoordinates Z :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (coordinateKernelOperator M u).toContinuousLinearMap
      map_add' := fun u v => by
        ext y i
        change M (u+v) ((cubicKernelCoordinatesEquiv Y).symm y) (finBasis ℝ Z i) =
          M u ((cubicKernelCoordinatesEquiv Y).symm y) (finBasis ℝ Z i) +
          M v ((cubicKernelCoordinatesEquiv Y).symm y) (finBasis ℝ Z i)
        simp
      map_smul' := fun t u => by
        ext y i
        change M (t • u) ((cubicKernelCoordinatesEquiv Y).symm y) (finBasis ℝ Z i) =
          t * M u ((cubicKernelCoordinatesEquiv Y).symm y) (finBasis ℝ Z i)
        simp }

theorem coordinateKernel_mem (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (u : X) (y : CubicKernelCoordinates Y) :
    y ∈ (coordinateKernelPencil M u).ker ↔ (cubicKernelCoordinatesEquiv Y).symm y ∈ (M u).ker := by
  constructor
  · intro h
    apply (finBasis ℝ Z).ext
    intro i
    exact congrArg (fun z : CubicKernelCoordinates Z => z i) h
  · intro h
    apply PiLp.ext
    intro i
    exact DFunLike.congr_fun h (finBasis ℝ Z i)

def coordinateKernelEquiv (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (u : X) :
    (coordinateKernelPencil M u).ker ≃ₗ[ℝ] (M u).ker where
  toFun y := ⟨(cubicKernelCoordinatesEquiv Y).symm (y : CubicKernelCoordinates Y),
    (coordinateKernel_mem M u _).mp y.property⟩
  invFun y := ⟨cubicKernelCoordinatesEquiv Y (y : Y),
    (coordinateKernel_mem M u _).mpr (by simpa using y.property)⟩
  left_inv y := by apply Subtype.ext; exact (cubicKernelCoordinatesEquiv Y).apply_symm_apply _
  right_inv y := by apply Subtype.ext; exact (cubicKernelCoordinatesEquiv Y).symm_apply_apply _
  map_add' y z := by apply Subtype.ext; exact map_add _ _ _
  map_smul' t y := by apply Subtype.ext; exact map_smul _ _ _

/-- Smooth ambient coordinates for an arbitrary nominated list of kernel
vectors. On the equal-nullity locus they are actual kernel vectors. -/
theorem exists_cubic_kernel_sections {ι : Type*} [Fintype ι]
    (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (u : X) (v : ι → (M u).ker) :
    ∃ z : X → ι → CubicKernelCoordinates Y,
      (∀ i, z u i = cubicKernelCoordinatesEquiv Y (v i : Y)) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun x => z x i) u) ∧
      ∀ᶠ x in 𝓝 u, finrank ℝ (M x).ker = finrank ℝ (M u).ker →
        ∀ i, (cubicKernelCoordinatesEquiv Y).symm (z x i) ∈ (M x).ker := by
  let A := coordinateKernelPencil M
  let B := A u
  let b (i : ι) : B.ker := (coordinateKernelEquiv M u).symm (v i)
  let z (x : X) (i : ι) := rankQKernelGraph B (A x) (b i)
  have h (i : ι) := kernelGraph_continues_on_equal_rank B (b i)
  have smooth (i : ι) : ContDiffAt ℝ ∞ (fun x => z x i) u :=
    ContDiffAt.comp (f := fun x : X => A x)
      (g := fun T : CubicKernelCoordinates Y →L[ℝ] CubicKernelCoordinates Z =>
        rankQKernelGraph B T (b i)) u (h i).2.1 A.contDiff.contDiffAt
  refine ⟨z,fun i => (h i).1,smooth,?_⟩
  have hall : ∀ᶠ x in 𝓝 u, ∀ i : ι, finrank ℝ (A x).ker = finrank ℝ B.ker →
      A x (z x i) = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact A.continuous.continuousAt.tendsto.eventually (h i).2.2
  filter_upwards [hall] with x hx hr i
  apply (coordinateKernel_mem M x _).mp
  apply hx i
  exact (coordinateKernelEquiv M x).finrank_eq.trans
    (hr.trans (coordinateKernelEquiv M u).finrank_eq.symm)

/-- If the original list is a basis, the same continued list is a basis
of the new kernel. Its values are specified in the original ambient
coordinates. -/
theorem exists_cubic_kernel_basis_sections {κ : Type*} [Fintype κ]
    (M : X →ₗ[ℝ] Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (u : X) (b : Basis κ ℝ (M u).ker) :
    ∃ q : X → κ → CubicKernelCoordinates Y,
      (∀ a, q u a = cubicKernelCoordinatesEquiv Y (b a : Y)) ∧
      (∀ a, ContDiffAt ℝ ∞ (fun x => q x a) u) ∧
      ∀ᶠ x in 𝓝 u, finrank ℝ (M x).ker = finrank ℝ (M u).ker →
        ∃ d : Basis κ ℝ (M x).ker, ∀ a, (d a : Y) = (cubicKernelCoordinatesEquiv Y).symm (q x a) := by
  classical
  obtain ⟨q,hq,hs,hker⟩ := exists_cubic_kernel_sections M u (fun a => b a)
  have hc : ContinuousAt q u := continuousAt_pi.mpr fun a => (hs a).continuousAt
  let e := cubicKernelCoordinatesEquiv Y
  have hbase : LinearIndependent ℝ (q u) := by
    have he : q u = fun a => e (b a : Y) := funext hq
    rw [he]
    exact (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (M u).ker.subtype_injective)).map'
      e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hnear := hc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hbase)
  refine ⟨q,hq,hs,?_⟩
  filter_upwards [hker,hnear] with x hx hi hr
  let v : κ → (M x).ker := fun a => ⟨e.symm (q x a),hx hr a⟩
  have hvi : LinearIndependent ℝ v := LinearIndependent.of_comp
    (e.toLinearMap.comp (M x).ker.subtype) (by simpa only [Function.comp_def,v,
      LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Submodule.subtype_apply,e.apply_symm_apply] using hi)
  have hcard : Fintype.card κ = finrank ℝ (M x).ker := (Module.finrank_eq_card_basis b).symm.trans hr.symm
  let d := Basis.mk hvi (hvi.span_eq_top_of_card_eq_finrank' hcard).ge
  exact ⟨d,fun a => by simp [d,v,e]⟩

end KernelCoordinates

section KernelMinor

variable {X E J κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [Fintype κ] [DecidableEq κ]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

local instance : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ

def rightKernelFamily : X →ₗ[ℝ] X →ₗ[ℝ] C.ker →ₗ[ℝ] ℝ where
  toFun := pencilAt W C
  map_add' u v := by
    ext b q
    change kernelForm W C q (u+v) b = kernelForm W C q u b + kernelForm W C q v b
    simp
  map_smul' t u := by
    ext b q
    change kernelForm W C q (t • u) b = t * kernelForm W C q u b
    simp

def fixedLabelReading (β : X) :
    CubicKernelCoordinates C.ker →L[ℝ] CubicKernelCoordinates X →L[ℝ] ℝ :=
  ((LinearMap.toContinuousLinearMap :
      (CubicKernelCoordinates X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (CubicKernelCoordinates X →L[ℝ] ℝ)).toLinearMap.comp
    ({ toFun := fun q => ((kernelForm W C ((cubicKernelCoordinatesEquiv C.ker).symm q)) β).comp
          (cubicKernelCoordinatesEquiv X).symm.toLinearMap
       map_add' := by intro q q'; ext x; simp
       map_smul' := by intro t q; ext x; simp
     } : CubicKernelCoordinates C.ker →ₗ[ℝ] CubicKernelCoordinates X →ₗ[ℝ] ℝ)).toContinuousLinearMap

private theorem fixedLabelReading_apply (β : X) (q : CubicKernelCoordinates C.ker)
    (v : CubicKernelCoordinates X) :
    fixedLabelReading W C β q v =
      kernelForm W C ((cubicKernelCoordinatesEquiv C.ker).symm q) β
        ((cubicKernelCoordinatesEquiv X).symm v) := rfl

/-- A fixed list of actual discrete labels, evaluated against ambient
coordinates for the continued stresses and right vectors. -/
def continuedCubicMatrix (β : J → X) (mask : J → ℝ) (σ : CubicRow κ → J)
    (q : κ → CubicKernelCoordinates C.ker) (v : Fin 2 → CubicKernelCoordinates X) :
    Matrix (CubicRow κ) (CubicRow κ) ℝ :=
  fun i k => mask (σ k) * (fixedLabelReading W C (β (σ k)) (q i.2.1) (v i.1) *
    fixedLabelReading W C (β (σ k)) (q i.2.2) (cubicKernelCoordinatesEquiv X (β (σ k))))

theorem continuedCubicMatrix_entry (β : J → X) (mask : J → ℝ) (σ : CubicRow κ → J)
    (q : κ → CubicKernelCoordinates C.ker) (v : Fin 2 → CubicKernelCoordinates X)
    (i k : CubicRow κ) :
    continuedCubicMatrix W C β mask σ q v i k =
      mask (σ k) * (kernelForm W C ((cubicKernelCoordinatesEquiv C.ker).symm (q i.2.1))
        (β (σ k)) ((cubicKernelCoordinatesEquiv X).symm (v i.1)) *
      kernelForm W C ((cubicKernelCoordinatesEquiv C.ker).symm (q i.2.2)) (β (σ k)) (β (σ k))) := by
  simp only [continuedCubicMatrix,fixedLabelReading_apply,LinearEquiv.symm_apply_apply]

theorem continuousAt_continuedCubicMinor (β : J → X) (mask : J → ℝ) (σ : CubicRow κ → J)
    {T : Type*} [TopologicalSpace T] (x : T)
    (q : T → κ → CubicKernelCoordinates C.ker) (v : T → Fin 2 → CubicKernelCoordinates X)
    (hq : ∀ a, ContinuousAt (fun y => q y a) x) (hv : ∀ ν, ContinuousAt (fun y => v y ν) x) :
    ContinuousAt (fun y => (continuedCubicMatrix W C β mask σ (q y) (v y)).det) x := by
  have hmat : ContinuousAt (fun y => continuedCubicMatrix W C β mask σ (q y) (v y)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro k
    let F := fixedLabelReading W C (β (σ k))
    exact continuousAt_const.mul
      (((F.continuous.continuousAt.comp (hq i.2.1)).clm_apply (hv i.1)).mul
        ((F.continuous.continuousAt.comp (hq i.2.2)).clm_apply continuousAt_const))
  exact (Continuous.matrix_det (continuous_id :
    Continuous (id : Matrix (CubicRow κ) (CubicRow κ) ℝ → _))).continuousAt.comp hmat

theorem continuedCubicMatrix_at_frames (β : J → X) (mask : J → ℝ) (σ : CubicRow κ → J)
    (u : X) (q : κ → CubicKernelCoordinates C.ker) (v : Fin 2 → CubicKernelCoordinates X)
    (d : Basis κ ℝ (leftAt W C u)) (b : Fin 2 → rightAt W C u)
    (hq : ∀ a, (d a : C.ker) = (cubicKernelCoordinatesEquiv C.ker).symm (q a))
    (hv : ∀ ν, (b ν : X) = (cubicKernelCoordinatesEquiv X).symm (v ν)) :
    (continuedCubicMatrix W C β mask σ q v).det =
      MvPolynomial.eval (coordinatesOfRightPair b)
        (maskedCubicMinor (rightAt W C u) (fun a => kernelForm W C (d a : C.ker)) β mask σ) := by
  rw [maskedCubicMinor_eval_real]
  apply congrArg Matrix.det
  ext i k
  rw [continuedCubicMatrix_entry,← hq,← hq,← hv]
  simp only [rightPairOfCoordinates_repr] <;> rfl

private theorem exists_pair_with_prescribed_coordinates {S : Type*}
    [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (x : RightPairCoordinate S → ℝ) :
    ∃ b : Fin 2 → S, coordinatesOfRightPair b = x := by
  let e := (finBasis ℝ S).equivFun
  refine ⟨fun ν => e.symm (fun j => x (ν,j)), ?_⟩
  funext i
  rcases i with ⟨ν,k⟩
  exact congrFun (e.apply_symm_apply (fun j => x (ν,j))) k

private theorem exists_real_cubic_minor_pair
    (β : J → X) (mask : J → ℝ) (u : X) (d : Basis κ ℝ (leftAt W C u))
    (hgood : ¬ allPairsCubicFailure W C u β mask) :
    ∃ (σ : CubicRow κ → J) (b : Fin 2 → rightAt W C u),
      MvPolynomial.eval (coordinatesOfRightPair b)
        (maskedCubicMinor (rightAt W C u)
          (fun a => kernelForm W C (d a : C.ker)) β mask σ) ≠ 0 := by
  classical
  let R := rightAt W C u
  let Q := fun a => kernelForm W C (d a : C.ker)
  obtain ⟨z,hz⟩ := (not_allPairsCubicFailure_iff_in_left_basis W C u β mask d).mp hgood
  obtain ⟨σ,hp⟩ := exists_nonzero_maskedCubicMinor R Q β mask z hz
  let p := maskedCubicMinor R Q β mask σ
  obtain ⟨x,_hx,hn⟩ := dense_iff_inter_open.mp (realPolynomial_nonzero_dense p hp)
    Set.univ isOpen_univ ⟨0,Set.mem_univ _⟩
  obtain ⟨b,hcoords⟩ := exists_pair_with_prescribed_coordinates (S := R) x
  refine ⟨σ,b,?_⟩
  change MvPolynomial.eval (coordinatesOfRightPair b) p ≠ 0
  rw [hcoords]
  exact hn

private theorem cubic_left_basis_sections (u : X) (d : Basis κ ℝ (leftAt W C u)) :
    ∃ q : X → κ → CubicKernelCoordinates C.ker,
      (∀ a, q u a = cubicKernelCoordinatesEquiv C.ker (d a : C.ker)) ∧
      (∀ a, ContDiffAt ℝ ∞ (fun y => q y a) u) ∧
      ∀ᶠ y in 𝓝 u, finrank ℝ (leftAt W C y) = finrank ℝ (leftAt W C u) →
        ∃ d' : Basis κ ℝ (leftAt W C y),
          ∀ a, (d' a : C.ker) = (cubicKernelCoordinatesEquiv C.ker).symm (q y a) :=
  exists_cubic_kernel_basis_sections (kernelForm W C).flip u d

private theorem cubic_right_pair_sections (u : X) (b : Fin 2 → rightAt W C u) :
    ∃ v : X → Fin 2 → CubicKernelCoordinates X,
      (∀ ν, v u ν = cubicKernelCoordinatesEquiv X (b ν : X)) ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => v y ν) u) ∧
      ∀ᶠ y in 𝓝 u, finrank ℝ (rightAt W C y) = finrank ℝ (rightAt W C u) →
        ∀ ν, (cubicKernelCoordinatesEquiv X).symm (v y ν) ∈ rightAt W C y :=
  exists_cubic_kernel_sections (rightKernelFamily W C) u b

private theorem cubic_center_minor_nonzero
    (β : J → X) (mask : J → ℝ) (σ : CubicRow κ → J) (u : X)
    (d : Basis κ ℝ (leftAt W C u)) (b : Fin 2 → rightAt W C u)
    (q : κ → CubicKernelCoordinates C.ker) (v : Fin 2 → CubicKernelCoordinates X)
    (hq : ∀ a, q a = cubicKernelCoordinatesEquiv C.ker (d a : C.ker))
    (hv : ∀ ν, v ν = cubicKernelCoordinatesEquiv X (b ν : X))
    (hminor : MvPolynomial.eval (coordinatesOfRightPair b)
      (maskedCubicMinor (rightAt W C u) (fun a => kernelForm W C (d a : C.ker)) β mask σ) ≠ 0) :
    (continuedCubicMatrix W C β mask σ q v).det ≠ 0 := by
  let e := cubicKernelCoordinatesEquiv C.ker
  let f := cubicKernelCoordinatesEquiv X
  have left (a : κ) : (d a : C.ker) = e.symm (q a) :=
    (e.symm_apply_apply (d a : C.ker)).symm.trans (congrArg (fun t => e.symm t) (hq a).symm)
  have right (ν : Fin 2) : (b ν : X) = f.symm (v ν) :=
    (f.symm_apply_apply (b ν : X)).symm.trans (congrArg (fun t => f.symm t) (hv ν).symm)
  exact (continuedCubicMatrix_at_frames W C β mask σ u q v d b left right).trans_ne hminor

/-- The same finite minor continues at all nearby points on the exact
left and right rank locus. The moving basis and pair are obtained from
the two operators of the actual pencil. -/
theorem exists_persistent_real_cubic_minor
    (β : J → X) (mask : J → ℝ) (u : X) (d : Basis κ ℝ (leftAt W C u))
    (hgood : ¬ allPairsCubicFailure W C u β mask) :
    ∃ (σ : CubicRow κ → J) (q : X → κ → CubicKernelCoordinates C.ker)
      (v : X → Fin 2 → CubicKernelCoordinates X),
      (∀ a, q u a = cubicKernelCoordinatesEquiv C.ker (d a : C.ker)) ∧
      (∀ a, ContDiffAt ℝ ∞ (fun y => q y a) u) ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => v y ν) u) ∧
      ∀ᶠ y in 𝓝 u, (continuedCubicMatrix W C β mask σ (q y) (v y)).det ≠ 0 ∧
        (finrank ℝ (leftAt W C y) = finrank ℝ (leftAt W C u) →
          ∃ d' : Basis κ ℝ (leftAt W C y),
            ∀ a, (d' a : C.ker) = (cubicKernelCoordinatesEquiv C.ker).symm (q y a)) ∧
        (finrank ℝ (rightAt W C y) = finrank ℝ (rightAt W C u) →
          ∀ ν, (cubicKernelCoordinatesEquiv X).symm (v y ν) ∈ rightAt W C y) := by
  classical
  obtain ⟨σ,b,hbdet⟩ := exists_real_cubic_minor_pair W C β mask u d hgood
  obtain ⟨q,hq,hqs,hql⟩ := cubic_left_basis_sections W C u d
  obtain ⟨v,hv,hvs,hvr⟩ := cubic_right_pair_sections W C u b
  have h₀ := cubic_center_minor_nonzero W C β mask σ u d b (q u) (v u) hq hv hbdet
  have hdet := (continuousAt_continuedCubicMinor W C β mask σ u q v
    (fun a => (hqs a).continuousAt) (fun ν => (hvs ν).continuousAt)).eventually (isOpen_compl_singleton.mem_nhds h₀)
  exact ⟨σ,q,v,hq,hqs,hvs,by
    filter_upwards [hdet,hql,hvr] with y hy hl hr
    exact ⟨hy,hl,hr⟩⟩

end KernelMinor

section ExactSheet

variable {X E J T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace T]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)

local instance : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
local instance (u : X) : AddCommGroup (leftAt W C u) := Module.addCommMonoidToAddCommGroup ℝ

/-- Relative openness in the ambient material space with the two actual
kernel dimensions held fixed. -/
theorem eventually_cubic_good_on_equal_corank
    (β : J → X) (mask : J → ℝ) (u : X) (hu : ¬ allPairsCubicFailure W C u β mask) :
    ∀ᶠ y in 𝓝 u,
      finrank ℝ (leftAt W C y) = finrank ℝ (leftAt W C u) →
      finrank ℝ (rightAt W C y) = finrank ℝ (rightAt W C u) →
      ¬ allPairsCubicFailure W C y β mask := by
  classical
  let κ := Fin (finrank ℝ (leftAt W C u))
  let d := finBasis ℝ (leftAt W C u)
  obtain ⟨σ,q,v,_,_,_,h⟩ := exists_persistent_real_cubic_minor W C β mask u d hu
  filter_upwards [h] with y hy hl hr
  obtain ⟨d',hd'⟩ := hy.2.1 hl
  let b : Fin 2 → rightAt W C y := fun ν => ⟨(cubicKernelCoordinatesEquiv X).symm (v y ν),
    hy.2.2 hr ν⟩
  let p := maskedCubicMinor (rightAt W C y) (fun a => kernelForm W C (d' a : C.ker)) β mask σ
  have hp : MvPolynomial.eval (coordinatesOfRightPair b) p ≠ 0 := by
    rw [← continuedCubicMatrix_at_frames W C β mask σ y (q y) (v y) d' b hd' (fun _ => rfl)]
    exact hy.1
  have hn : p ≠ 0 := fun hz => hp (by rw [hz,map_zero])
  exact (not_allPairsCubicFailure_iff_in_left_basis W C y β mask d').mpr
    ((exists_complex_cubic_pair_iff_nonzero_minor (rightAt W C y)
      (fun a => kernelForm W C (d' a : C.ker)) β mask).mpr ⟨σ,hn⟩)

/-- The complement of all-pairs failure is open in the genuine constant
corank sheet chart. Its coordinate map is only required to be continuous. -/
theorem isOpen_cubic_good_on_exact_sheet (β : J → X) (mask : J → ℝ)
    (φ : T → X) (U : Set T) (hU : IsOpen U) (hφ : ContinuousOn φ U)
    {l r : ℕ} (hleft : ∀ x ∈ U, finrank ℝ (leftAt W C (φ x)) = l)
    (hright : ∀ x ∈ U, finrank ℝ (rightAt W C (φ x)) = r) :
    IsOpen {x | x ∈ U ∧ ¬ allPairsCubicFailure W C (φ x) β mask} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hcont := (hφ x hx.1).continuousAt (hU.mem_nhds hx.1)
  have h := hcont.tendsto.eventually (eventually_cubic_good_on_equal_corank W C β mask (φ x) hx.2)
  filter_upwards [hU.mem_nhds hx.1,h] with y hy hg
  exact ⟨hy,hg ((hleft y hy).trans (hleft x hx.1).symm)
    ((hright y hy).trans (hright x hx.1).symm)⟩

private theorem cubic_square_kernel_finrank {u : X} (hK : finrank ℝ C.ker = finrank ℝ X) :
    finrank ℝ (leftAt W C u) = finrank ℝ (rightAt W C u) := by
  classical
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let b := finBasis ℝ X
  let e := finBasis ℝ C.ker
  let left : C.ker →ₗ[ℝ] Module.Dual ℝ X := (kernelForm W C).flip u
  let right : X →ₗ[ℝ] Module.Dual ℝ C.ker := pencilAt W C u
  let A := LinearMap.toMatrix e b.dualBasis left
  let B := LinearMap.toMatrix b e.dualBasis right
  have transpose : A = B.transpose := by
    ext i k
    simp only [A,B,Matrix.transpose_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr] <;> rfl
  have leftRank : A.rank = finrank ℝ left.range := by
    rw [Matrix.rank_eq_finrank_range_toLin _ b.dualBasis e,Matrix.toLin_toMatrix]
  have rightRank : B.rank = finrank ℝ right.range := by
    rw [Matrix.rank_eq_finrank_range_toLin _ e.dualBasis b,Matrix.toLin_toMatrix]
  have rankEq : finrank ℝ left.range = finrank ℝ right.range := by
    rw [← leftRank,← rightRank,transpose,Matrix.rank_transpose]
  change finrank ℝ left.ker = finrank ℝ right.ker
  exact Nat.add_left_cancel (show finrank ℝ left.range + finrank ℝ left.ker =
      finrank ℝ left.range + finrank ℝ right.ker from
    (left.finrank_range_add_finrank_ker.trans hK).trans (by rw [rankEq,right.finrank_range_add_finrank_ker]))

/-- On the square pencil the right corank is the only dimension needed
as data. In particular this applies directly to the projective sign
sheet with its prescribed exact right corank. -/
theorem isOpen_cubic_good_on_square_sheet (β : J → X) (mask : J → ℝ)
    (hK : finrank ℝ C.ker = finrank ℝ X) (φ : T → X) (U : Set T)
    (hU : IsOpen U) (hφ : ContinuousOn φ U) {r : ℕ}
    (hr : ∀ x ∈ U, finrank ℝ (rightAt W C (φ x)) = r) :
    IsOpen {x | x ∈ U ∧ ¬ allPairsCubicFailure W C (φ x) β mask} := by
  apply isOpen_cubic_good_on_exact_sheet W C β mask φ U hU hφ (l := r) _ hr
  intro x hx
  exact (cubic_square_kernel_finrank W C (u := φ x) hK).trans (hr x hx)

/-- The actual intrinsic failure is a closed subset of each exact-corank
stratum, including at points whose omitted minor or frame changes. -/
theorem isClosed_cubic_bad_in_square_corank (β : J → X) (mask : J → ℝ)
    (hK : finrank ℝ C.ker = finrank ℝ X) (r : ℕ) :
    IsClosed {x : {u : X // finrank ℝ (rightAt W C u) = r} |
      allPairsCubicFailure W C (x : X) β mask} := by
  let T' := {u : X // finrank ℝ (rightAt W C u) = r}
  have ho := isOpen_cubic_good_on_square_sheet W C β mask hK (Subtype.val : T' → X)
    univ isOpen_univ continuous_subtype_val.continuousOn (r := r) (fun x _ => x.property)
  simpa only [mem_univ,true_and,Set.compl_setOf,not_not] using ho.isClosed_compl

/-- A single intrinsic good point gives a nonempty open subpatch of the
same signed sheet where each nominated left basis admits a complex
right-pair witness. -/
theorem exists_cubic_good_subpatch (β : J → X) (mask : J → ℝ)
    (hK : finrank ℝ C.ker = finrank ℝ X) (φ : T → X) (U : Set T)
    (hU : IsOpen U) (hφ : ContinuousOn φ U) {r : ℕ}
    (hr : ∀ x ∈ U, finrank ℝ (rightAt W C (φ x)) = r) (x₀ : T)
    (hx₀ : x₀ ∈ U) (hgood : ¬ allPairsCubicFailure W C (φ x₀) β mask) :
    ∃ V : Set T, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∀ x ∈ V,
      ∀ b : Basis (Fin r) ℝ (leftAt W C (φ x)),
      ∃ z : Fin 2 → ℂ ⊗[ℝ] rightAt W C (φ x),
        span ℂ (range (complexMaskedCubicColumn (rightAt W C (φ x))
          (fun a => kernelForm W C (b a : C.ker)) β mask z)) = ⊤ := by
  let V := {x | x ∈ U ∧ ¬ allPairsCubicFailure W C (φ x) β mask}
  exact ⟨V,isOpen_cubic_good_on_square_sheet W C β mask hK φ U hU hφ hr,⟨hx₀,hgood⟩,
    fun _ h => h.1,fun x hx b => (not_allPairsCubicFailure_iff_in_left_basis W C (φ x) β mask b).mp hx.2⟩

end ExactSheet

end CriticalEmbedding.SignedPencils.P03
