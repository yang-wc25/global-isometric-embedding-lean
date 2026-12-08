import CriticalEmbedding.SignedPencils.P03.CubicWitnessCodimension
import Mathlib.LinearAlgebra.Projection

/-! # The actual nonzero Schur witness and its row codimension

The source rows belong to one specified held stress space and annihilate
the nominated direction. A nonzero witness row is a vector in its actual
right kernel. Since the direction itself is outside that kernel, the
two directions are independent. The original double-stress-kernel bound
then controls the kernel of evaluation on this witness row. Restricting
the output to the tested material plane costs only its codimension.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set
open scoped Classical

section Composition

variable {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]

/-- Restriction of a linear output loses at most the dimension of the
kernel of the restricting map. All dimensions are of actual ranges. -/
theorem finrank_range_le_comp_add_kernel (f : A →ₗ[K] B) (g : B →ₗ[K] C) :
    finrank K f.range ≤ finrank K (g.comp f).range + finrank K g.ker := by
  let h := g.domRestrict f.range
  have hr : h.range = (g.comp f).range := by
    ext c
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨a,ha⟩ := b.property
      exact ⟨a,by change g (f a) = g (b:B); rw [ha]⟩
    · rintro ⟨a,rfl⟩
      exact ⟨⟨f a,⟨a,rfl⟩⟩,rfl⟩
  let incl : h.ker →ₗ[K] g.ker :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro t x; apply Subtype.ext; rfl }
  have hi : Function.Injective incl := by
    intro x y hxy
    have hv : x.val.val = y.val.val := congrArg (fun z : g.ker => (z:B)) hxy
    exact Subtype.ext (Subtype.ext hv)
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have hd := h.finrank_range_add_finrank_ker
  rw [hr] at hd
  omega

end Composition

section Rows

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (W : Submodule K (LinearMap.BilinForm K X)) (P : Submodule K X)

def schurDoubleStressKernel (u z : X) : Submodule K W :=
  ((W.subtype.flip u).prod (W.subtype.flip z)).ker

def fullSchurWitnessRow (H : Submodule K W) (z : X) : H →ₗ[K] Module.Dual K X :=
  (W.subtype.flip z).domRestrict H

def restrictedSchurWitnessRow (H : Submodule K W) (z : X) : H →ₗ[K] Module.Dual K P :=
  P.dualRestrict.comp (fullSchurWitnessRow W H z)

@[simp] theorem restrictedSchurWitnessRow_apply (H : Submodule K W) (z : X) (q : H) (p : P) :
    restrictedSchurWitnessRow W P H z q p = ((q:W):LinearMap.BilinForm K X) z p := rfl

private def schurWitnessKernelInclusion (H : Submodule K W) (u z : X)
    (hH : H ≤ (W.subtype.flip u).ker) :
    (fullSchurWitnessRow W H z).ker →ₗ[K] schurDoubleStressKernel W u z where
  toFun q := ⟨q.val.val,by
    apply Prod.ext
    · exact hH q.val.property
    · exact q.property⟩
  map_add' q r := by apply Subtype.ext; rfl
  map_smul' t q := by apply Subtype.ext; rfl

private theorem schurWitnessKernelInclusion_injective (H : Submodule K W) (u z : X)
    (hH : H ≤ (W.subtype.flip u).ker) :
    Function.Injective (schurWitnessKernelInclusion W H u z hH) := by
  intro q r h
  have hv : q.val.val = r.val.val :=
    congrArg (fun v : schurDoubleStressKernel W u z => (v:W)) h
  exact Subtype.ext (Subtype.ext hv)

/-- The source is already inside the original left annihilator. The
only additional kernel is therefore a subspace of the original double
stress kernel; the target restriction spends at most dim X - dim P. -/
theorem restrictedSchurWitnessRow_rank_lower (H : Submodule K W) (u z : X)
    (hH : H ≤ (W.subtype.flip u).ker) (J : ℕ)
    (hdouble : finrank K (schurDoubleStressKernel W u z) ≤ J) :
    finrank K H + finrank K P ≤
      finrank K (restrictedSchurWitnessRow W P H z).range + J + finrank K X := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup K
  let F := fullSchurWitnessRow W H z
  have hk : finrank K F.ker ≤ J :=
    (LinearMap.finrank_le_finrank_of_injective
      (schurWitnessKernelInclusion_injective W H u z hH)).trans hdouble
  have hf := F.finrank_range_add_finrank_ker
  have hr := finrank_range_le_comp_add_kernel F P.dualRestrict
  have hp := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  change finrank K F.range ≤ finrank K (restrictedSchurWitnessRow W P H z).range +
    finrank K P.dualAnnihilator at hr
  omega

variable {ι : Type*} [Fintype ι]

/-- The witness equation is the sum of its actual row evaluations. -/
def schurWitnessVariation (H : Submodule K W) (z : ι → X) :
    (ι → H) →ₗ[K] Module.Dual K P :=
  ∑ i, (restrictedSchurWitnessRow W P H (z i)).comp (LinearMap.proj i)

theorem schurWitnessVariation_apply (H : Submodule K W) (z : ι → X)
    (q : ι → H) (p : P) :
    schurWitnessVariation W P H z q p = ∑ i, ((q i:W):LinearMap.BilinForm K X) (z i) p := by
  simp [schurWitnessVariation,LinearMap.sum_apply]

theorem schurWitnessVariation_single (H : Submodule K W) (z : ι → X) (i : ι) (q : H) :
    schurWitnessVariation W P H z (Pi.single i q) = restrictedSchurWitnessRow W P H (z i) q := by
  classical
  ext p
  rw [schurWitnessVariation_apply,Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same,restrictedSchurWitnessRow_apply]
  · intro j _ hji
    simp [Pi.single_apply,hji]
  · simp

theorem schurWitnessVariation_row_range_le (H : Submodule K W) (z : ι → X) (i : ι) :
    (restrictedSchurWitnessRow W P H (z i)).range ≤ (schurWitnessVariation W P H z).range := by
  classical
  rintro _ ⟨q,rfl⟩
  exact ⟨Pi.single i q,schurWitnessVariation_single W P H z i q⟩

/-- A single nonzero row of the witness pays the full lower bound, even
though the other rows and all their simultaneous variations are kept. -/
theorem schurWitnessVariation_rank_lower (H : Submodule K W) (u : X) (z : ι → X)
    (hH : H ≤ (W.subtype.flip u).ker) (i : ι) (J : ℕ)
    (hdouble : finrank K (schurDoubleStressKernel W u (z i)) ≤ J) :
    finrank K H + finrank K P ≤
      finrank K (schurWitnessVariation W P H z).range + J + finrank K X := by
  have h := restrictedSchurWitnessRow_rank_lower W P H u (z i) hH J hdouble
  have hm := Submodule.finrank_mono (schurWitnessVariation_row_range_le W P H z i)
  omega

end Rows

section ActualWitness

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (W : Submodule K (LinearMap.BilinForm K X)) (P : Submodule K X)

theorem independent_of_mem_right_not_direction (R : Submodule K X) (u z : X)
    (hu : u ∉ R) (hzR : z ∈ R) (hz : z ≠ 0) : LinearIndependent K ![u,z] := by
  have hu₀ : u ≠ 0 := fun h => hu (h ▸ R.zero_mem)
  apply (LinearIndependent.pair_iff' hu₀).mpr
  intro a ha
  by_cases ha₀ : a = 0
  · exact hz (by simpa [ha₀] using ha.symm)
  · apply hu
    have h := R.smul_mem a⁻¹ hzR
    rw [← ha] at h
    simpa [smul_smul,ha₀] using h

/-- A nonzero coordinate witness gives an actual nonzero row in the
same right kernel, with no independently nominated right direction. -/
def schurWitnessRightRows {r : ℕ} (R : Submodule K X) (b : Basis (Fin r) K R)
    (Λ : Matrix (Fin r) (Fin r) K) : Fin r → X :=
  fun a => (b.equivFun.symm (fun t => Λ a t) : X)

theorem schurWitnessRightRows_mem {r : ℕ} (R : Submodule K X) (b : Basis (Fin r) K R)
    (Λ : Matrix (Fin r) (Fin r) K) (a : Fin r) : schurWitnessRightRows R b Λ a ∈ R :=
  (b.equivFun.symm (fun t => Λ a t)).property

theorem exists_nonzero_schurWitnessRightRow {r : ℕ} (R : Submodule K X)
    (b : Basis (Fin r) K R) (Λ : Matrix (Fin r) (Fin r) K) (hΛ : Λ ≠ 0) :
    ∃ a, schurWitnessRightRows R b Λ a ≠ 0 := by
  by_contra! h
  apply hΛ
  ext a t
  have hz : b.equivFun.symm (fun j => Λ a j) = 0 := Subtype.ext (h a)
  have he : (fun j => Λ a j) = (0 : Fin r → K) := by
    calc
      _ = b.equivFun (b.equivFun.symm (fun j => Λ a j)) := (b.equivFun.apply_symm_apply _).symm
      _ = b.equivFun 0 := congrArg b.equivFun hz
      _ = 0 := b.equivFun.map_zero
  exact congrFun he t

/-- This is the fixed-witness rank inequality with its actual right
frame and the original two-direction stress bound. -/
theorem actual_schurWitness_rank_lower {r : ℕ} (H : Submodule K W) (u : X)
    (hH : H ≤ (W.subtype.flip u).ker) (R : Submodule K X) (huR : u ∉ R)
    (b : Basis (Fin r) K R) (Λ : Matrix (Fin r) (Fin r) K) (hΛ : Λ ≠ 0)
    (J : ℕ) (hdouble : ∀ v w : X, LinearIndependent K ![v,w] →
      finrank K (schurDoubleStressKernel W v w) ≤ J) :
    finrank K H + finrank K P ≤
      finrank K (schurWitnessVariation W P H (schurWitnessRightRows R b Λ)).range +
        J + finrank K X := by
  obtain ⟨a,ha⟩ := exists_nonzero_schurWitnessRightRow R b Λ hΛ
  exact schurWitnessVariation_rank_lower W P H u _ hH a J
    (hdouble u _ (independent_of_mem_right_not_direction R u _ huR
      (schurWitnessRightRows_mem R b Λ a) ha))

end ActualWitness

section FailureEquation

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (W : Submodule K (LinearMap.BilinForm K X)) (P : Submodule K X) {r : ℕ}

private def matrixWitnessCoefficients (l : Module.Dual K (Fin r → Fin r → K)) :
    Fin r → Fin r → K := fun a t => l (Pi.single a (Pi.single t 1))

private theorem matrixWitnessCoefficients_evaluate
    (l : Module.Dual K (Fin r → Fin r → K)) (A : Fin r → Fin r → K) :
    l A = ∑ a, ∑ t, matrixWitnessCoefficients l a t * A a t := by
  classical
  let e (a t : Fin r) : Fin r → Fin r → K := Pi.single a (Pi.single t 1)
  have expand : A = ∑ a, ∑ t, A a t • e a t := by
    funext i j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [e]
      · intro t _ ht
        simp [e,Pi.single_apply,ht,Ne.symm ht]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro t _
      simp [e,Pi.single_apply,ha,Ne.symm ha]
    · simp
  calc
    l A = l (∑ a, ∑ t, A a t • e a t) := congrArg l expand
    _ = _ := by
      simp only [map_sum,map_smul,smul_eq_mul,matrixWitnessCoefficients,e,mul_comm]

private theorem matrixWitnessCoefficients_ne_zero
    (l : Module.Dual K (Fin r → Fin r → K)) (hl : l ≠ 0) :
    matrixWitnessCoefficients l ≠ 0 := by
  intro hz
  apply hl
  apply LinearMap.ext
  intro A
  change l A = 0
  rw [matrixWitnessCoefficients_evaluate,hz]
  simp

def schurWitnessEquation (Q : Fin r → W) (R : Submodule K X) (b : Basis (Fin r) K R)
    (Λ : Matrix (Fin r) (Fin r) K) : Module.Dual K P :=
  ∑ a, (((Q a : LinearMap.BilinForm K X) (schurWitnessRightRows R b Λ a))).comp P.subtype

theorem schurWitnessEquation_apply (Q : Fin r → W) (R : Submodule K X)
    (b : Basis (Fin r) K R) (Λ : Matrix (Fin r) (Fin r) K)
    (hsymm : ∀ a v w, (Q a : LinearMap.BilinForm K X) v w =
      (Q a : LinearMap.BilinForm K X) w v) (p : P) :
    schurWitnessEquation W P Q R b Λ p =
      ∑ a, ∑ t, Λ a t * restrictedCubicSchur W P Q (fun t => (b t:X)) p a t := by
  simp only [schurWitnessEquation,LinearMap.sum_apply,LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hz : schurWitnessRightRows R b Λ a = ∑ t, Λ a t • (b t:X) := by
    simp [schurWitnessRightRows,Basis.equivFun_symm_apply]
  rw [hz,map_sum]
  simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro t _
  change Λ a t * (Q a : LinearMap.BilinForm K X) (b t) p =
    Λ a t * (Q a : LinearMap.BilinForm K X) p (b t)
  rw [hsymm]

/-- Failure of the actual restricted Schur derivative supplies the
nonzero matrix witness. It is obtained from the annihilator of that
derivative's range, then expanded in its actual right basis. -/
theorem exists_nonzero_witness_of_schur_failure (Q : Fin r → W) (R : Submodule K X)
    (b : Basis (Fin r) K R)
    (hsymm : ∀ a v w, (Q a : LinearMap.BilinForm K X) v w =
      (Q a : LinearMap.BilinForm K X) w v)
    (hfail : ¬ Function.Surjective (restrictedCubicSchur W P Q (fun t => (b t:X)))) :
    ∃ Λ : Matrix (Fin r) (Fin r) K, Λ ≠ 0 ∧ schurWitnessEquation W P Q R b Λ = 0 := by
  let S : P →ₗ[K] (Fin r → Fin r → K) := restrictedCubicSchur W P Q (fun t => (b t:X))
  have hproper : S.range ≠ ⊤ := fun h => hfail (LinearMap.range_eq_top.mp h)
  let e := finBasis K (Fin r → Fin r → K)
  obtain ⟨i,hi⟩ : ∃ i, e i ∉ S.range := by
    by_contra! h
    exact hproper ((Submodule.eq_top_iff_forall_basis_mem e).mpr h)
  obtain ⟨l,hl,hkill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  have hl₀ : l ≠ 0 := fun h => hl ((DFunLike.congr_fun h (e i)).trans (LinearMap.zero_apply _))
  refine ⟨matrixWitnessCoefficients l,matrixWitnessCoefficients_ne_zero l hl₀,?_⟩
  apply LinearMap.ext
  intro p
  have vanishes : l (S p)=0 := LinearMap.mem_ker.mp
    ((LinearMap.le_ker_iff_map.mpr hkill) (LinearMap.mem_range_self S p))
  calc
    schurWitnessEquation W P Q R b (matrixWitnessCoefficients l) p =
        ∑ a,∑ t,matrixWitnessCoefficients l a t * S p a t :=
      schurWitnessEquation_apply W P Q R b _ hsymm p
    _ = l (S p) := (matrixWitnessCoefficients_evaluate l (S p)).symm
    _ = 0 := vanishes

/-- The frozen row equation is affine with precisely the linear part
whose rank was estimated above. -/
theorem schurWitnessEquation_add_rows (H : Submodule K W) (Q : Fin r → W)
    (R : Submodule K X) (b : Basis (Fin r) K R) (Λ : Matrix (Fin r) (Fin r) K)
    (v : Fin r → H) :
    schurWitnessEquation W P (fun a => Q a + (v a:W)) R b Λ =
      schurWitnessEquation W P Q R b Λ + schurWitnessVariation W P H (schurWitnessRightRows R b Λ) v := by
  ext p
  simp [schurWitnessEquation,schurWitnessVariation_apply,LinearMap.sum_apply,Finset.sum_add_distrib]

/-- Every nonempty actual affine bad fiber is the translate of this
same witness kernel. Its dimension bound therefore comes from the
proved rank estimate, without a surrogate fiber. -/
theorem schurWitness_affine_fiber (H : Submodule K W) (Q : Fin r → W)
    (R : Submodule K X) (b : Basis (Fin r) K R) (Λ : Matrix (Fin r) (Fin r) K)
    (v₀ : Fin r → H)
    (hv₀ : schurWitnessEquation W P (fun a => Q a + (v₀ a:W)) R b Λ = 0) :
    let F := schurWitnessVariation W P H (schurWitnessRightRows R b Λ)
    {v : Fin r → H | schurWitnessEquation W P (fun a => Q a + (v a:W)) R b Λ = 0} =
      (fun v : F.ker => v₀ + (v:Fin r → H)) '' univ := by
  let F := schurWitnessVariation W P H (schurWitnessRightRows R b Λ)
  have hc : schurWitnessEquation W P Q R b Λ + F v₀ = 0 := by
    rwa [schurWitnessEquation_add_rows] at hv₀
  ext v
  constructor
  · intro hv
    change schurWitnessEquation W P (fun a => Q a + (v a:W)) R b Λ = 0 at hv
    have hv' : schurWitnessEquation W P Q R b Λ + F v = 0 :=
      (schurWitnessEquation_add_rows W P H Q R b Λ v).symm.trans hv
    have equal : F v=F v₀ := add_left_cancel (hv'.trans hc.symm)
    have cancelValue : F v₀ + (-1:K) • F v₀=0 := by
      calc
        _ = (1:K) • F v₀ + (-1:K) • F v₀ := by rw [one_smul]
        _ = (1+(-1:K)) • F v₀ := (add_smul _ _ _).symm
        _ = 0 := by simp
    have cancelInput : v₀ + (-1:K) • v₀=0 := by
      calc
        _ = (1:K) • v₀ + (-1:K) • v₀ := by rw [one_smul]
        _ = (1+(-1:K)) • v₀ := (add_smul _ _ _).symm
        _ = 0 := by simp
    let k : F.ker := ⟨v + (-1:K) • v₀,by
      change F (v + (-1:K) • v₀) = 0
      rw [F.map_add,F.map_smul,equal]
      exact cancelValue⟩
    refine ⟨k,mem_univ _,?_⟩
    change v₀ + (v+(-1:K) • v₀)=v
    calc
      _ = (v₀+(-1:K) • v₀)+v := by ac_rfl
      _ = v := by rw [cancelInput,zero_add]
  · rintro ⟨k,_,rfl⟩
    change schurWitnessEquation W P (fun a => Q a + ((v₀ + (k:Fin r → H)) a : W)) R b Λ = 0
    calc
      _ = schurWitnessEquation W P Q R b Λ + F (v₀ + (k:Fin r → H)) :=
        schurWitnessEquation_add_rows W P H Q R b Λ _
      _ = schurWitnessEquation W P Q R b Λ + F v₀ := by rw [F.map_add,k.property,add_zero]
      _ = 0 := hc

end FailureEquation

section OtherDirections

variable {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (W : Submodule K (LinearMap.BilinForm K X)) (P : Submodule K X)

/-- The other nominated right readings are kept in one linear map on
the same held space. Their target dimension is the only extra cost. -/
def schurWitnessRowSpace (other : W →ₗ[K] Y) (u : X) : Submodule K W :=
  other.ker ⊓ (W.subtype.flip u).ker

theorem schurWitnessRowSpace_finrank (other : W →ₗ[K] Y) (u : X) :
    finrank K W ≤ finrank K (schurWitnessRowSpace W other u) + finrank K X + finrank K Y := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  let L := W.subtype.flip u
  have ho := other.finrank_range_add_finrank_ker
  have hl := L.finrank_range_add_finrank_ker
  have hO := other.range.finrank_le
  have hL : finrank K L.range ≤ finrank K X := by
    simpa only [Subspace.dual_finrank_eq] using L.range.finrank_le
  have hsum := (other.ker ⊔ L.ker).finrank_le
  have hi := Submodule.finrank_sup_add_finrank_inf_eq other.ker L.ker
  change finrank K W ≤ finrank K ↥(other.ker ⊓ L.ker : Submodule K W) + finrank K X + finrank K Y
  omega

/-- The manuscript's fixed-direction Schur cost, without natural-number
subtraction: dim P is paid by actual witness rank plus J, the other
right readings, and the single radial dimension. -/
theorem actual_schurWitness_dimension_budget {r : ℕ} (other : W →ₗ[K] Y) (u : X)
    (hW : finrank K W = 2*finrank K X-1) (hn : 1 ≤ finrank K X)
    (R : Submodule K X) (huR : u ∉ R) (b : Basis (Fin r) K R)
    (Λ : Matrix (Fin r) (Fin r) K) (hΛ : Λ ≠ 0)
    (J : ℕ) (hdouble : ∀ v w : X, LinearIndependent K ![v,w] →
      finrank K (schurDoubleStressKernel W v w) ≤ J) :
    finrank K P ≤ finrank K
      (schurWitnessVariation W P (schurWitnessRowSpace W other u) (schurWitnessRightRows R b Λ)).range +
        J + finrank K Y + 1 := by
  have hrows := schurWitnessRowSpace_finrank W other u
  have hwitness := actual_schurWitness_rank_lower W P (schurWitnessRowSpace W other u) u
    inf_le_right R huR b Λ hΛ J hdouble
  omega

/-- Rank-nullity turns the same bound into an upper bound for the true
linear bad fiber. The affine fiber, when nonempty, is its translate. -/
theorem actual_schurWitness_kernel_dimension_budget {r : ℕ} (other : W →ₗ[K] Y) (u : X)
    (hW : finrank K W = 2*finrank K X-1) (hn : 1 ≤ finrank K X)
    (R : Submodule K X) (huR : u ∉ R) (b : Basis (Fin r) K R)
    (Λ : Matrix (Fin r) (Fin r) K) (hΛ : Λ ≠ 0)
    (J : ℕ) (hdouble : ∀ v w : X, LinearIndependent K ![v,w] →
      finrank K (schurDoubleStressKernel W v w) ≤ J) :
    let H := schurWitnessRowSpace W other u
    let F := schurWitnessVariation W P H (schurWitnessRightRows R b Λ)
    finrank K F.ker + finrank K P ≤ r * finrank K H + J + finrank K Y + 1 := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  let H := schurWitnessRowSpace W other u
  letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup K
  let F := schurWitnessVariation W P H (schurWitnessRightRows R b Λ)
  have h : finrank K P ≤ finrank K F.range + J + finrank K Y + 1 :=
    actual_schurWitness_dimension_budget W P other u hW hn R huR b Λ hΛ J hdouble
  have hf := F.finrank_range_add_finrank_ker
  have hp : finrank K (Fin r → H) = r * finrank K H := by
    simpa using (Module.finrank_pi_fintype (R := K) (M := fun _ : Fin r => H))
  rw [hp] at hf
  change finrank K F.ker + finrank K P ≤ r * finrank K H + J + finrank K Y + 1
  omega

end OtherDirections

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.actual_schurWitness_rank_lower
#print axioms CriticalEmbedding.SignedPencils.P03.exists_nonzero_witness_of_schur_failure
#print axioms CriticalEmbedding.SignedPencils.P03.schurWitness_affine_fiber
#print axioms CriticalEmbedding.SignedPencils.P03.actual_schurWitness_dimension_budget
#print axioms CriticalEmbedding.SignedPencils.P03.actual_schurWitness_kernel_dimension_budget
