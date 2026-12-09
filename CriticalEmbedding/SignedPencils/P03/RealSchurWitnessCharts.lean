import CriticalEmbedding.SignedPencils.P03.SchurWitnessCodimension
import CriticalEmbedding.SignedPencils.P03.CubicWitnessCharts
import Mathlib.Topology.Bases

/-! # Real charts for failure of the actual restricted Schur map

The same nonzero matrix witness is normalized in real projective
coordinates. Its row equation has the rank supplied by the original
double stress kernel. The rows may also vary with an arbitrary genuine
linear base parameter; this base is retained in the charts and in their
dimension count. No complex chart is counted as a real chart of the
same dimension.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set Filter Topology
open scoped ContDiff Classical

section LinearWitness

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X) {r : ℕ}

local instance realSchurLinearWitnessHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance realSchurLinearWitnessSubspaceAddCommGroup (H : Submodule ℝ W) : AddCommGroup H :=
  Module.addCommMonoidToAddCommGroup ℝ

theorem schurMatrixWitness_finrank (r : ℕ) :
    finrank ℝ (Matrix (Fin r) (Fin r) ℝ) = r*r := by
  simpa using (Module.finrank_matrix (R := ℝ) (M := ℝ) (Fin r) (Fin r))

/-- Linear dependence on the one matrix witness, using its actual right
basis and all the original stress rows. -/
def schurWitnessEquationLinear (Q : Fin r → W) (R : Submodule ℝ X)
    (b : Basis (Fin r) ℝ R) :
    Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] Module.Dual ℝ P where
  toFun Λ := schurWitnessEquation W P Q R b Λ
  map_add' Λ Γ := by
    ext p
    simp [schurWitnessEquation,schurWitnessRightRows,add_mul,Finset.sum_add_distrib]
  map_smul' t Λ := by
    ext p
    simp [schurWitnessEquation,schurWitnessRightRows,map_smul,Finset.mul_sum,smul_eq_mul,mul_assoc]

/-- For a fixed witness the original row equation is linear in the
actual held rows themselves. -/
def schurWitnessRowsLinear (R : Submodule ℝ X) (b : Basis (Fin r) ℝ R)
    (Λ : Matrix (Fin r) (Fin r) ℝ) : (Fin r → W) →ₗ[ℝ] Module.Dual ℝ P where
  toFun Q := schurWitnessEquation W P Q R b Λ
  map_add' Q Q' := by
    ext p
    simp [schurWitnessEquation,Finset.sum_add_distrib]
  map_smul' t Q := by
    ext p
    simp [schurWitnessEquation,Finset.mul_sum,smul_eq_mul]

variable {S : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]

/-- The base coordinates and the frozen row variations both belong to
the same actual affine family of held stresses. -/
def schurWitnessFreeRows (H : Submodule ℝ W) (D : S →ₗ[ℝ] (Fin r → W)) :
    (S × (Fin r → H)) →ₗ[ℝ] (Fin r → W) where
  toFun z a := D z.1 a + (z.2 a : W)
  map_add' z z' := by ext a; simp; abel
  map_smul' t z := by ext a; simp [smul_add]

def schurWitnessWithFreeBase (H : Submodule ℝ W) (D : S →ₗ[ℝ] (Fin r → W))
    (R : Submodule ℝ X) (b : Basis (Fin r) ℝ R)
    (Λ : Matrix (Fin r) (Fin r) ℝ) :
    (S × (Fin r → H)) →ₗ[ℝ] Module.Dual ℝ P :=
  (schurWitnessRowsLinear W P R b Λ).comp (schurWitnessFreeRows W H D)

def schurWitnessWithFreeBaseLinear (H : Submodule ℝ W) (D : S →ₗ[ℝ] (Fin r → W))
    (R : Submodule ℝ X) (b : Basis (Fin r) ℝ R) :
    Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ]
      (S × (Fin r → H)) →ₗ[ℝ] Module.Dual ℝ P where
  toFun Λ := schurWitnessWithFreeBase W P H D R b Λ
  map_add' Λ Γ := by
    apply LinearMap.ext
    intro z
    exact map_add (schurWitnessEquationLinear W P (schurWitnessFreeRows W H D z) R b) Λ Γ
  map_smul' t Λ := by
    apply LinearMap.ext
    intro z
    exact map_smul (schurWitnessEquationLinear W P (schurWitnessFreeRows W H D z) R b) t Λ

theorem schurWitnessWithFreeBase_zero_base (H : Submodule ℝ W)
    (D : S →ₗ[ℝ] (Fin r → W)) (R : Submodule ℝ X) (b : Basis (Fin r) ℝ R)
    (Λ : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → H) :
    schurWitnessWithFreeBase W P H D R b Λ (0,v) =
      schurWitnessVariation W P H (schurWitnessRightRows R b Λ) v := by
  ext p
  simp [schurWitnessWithFreeBase,schurWitnessRowsLinear,schurWitnessFreeRows,
    schurWitnessEquation,schurWitnessVariation_apply,LinearMap.sum_apply]

/-- Adding free base variables cannot remove any of the genuine frozen
row directions used in the original rank estimate. -/
theorem schurWitnessWithFreeBase_rank (H : Submodule ℝ W)
    (D : S →ₗ[ℝ] (Fin r → W)) (R : Submodule ℝ X) (b : Basis (Fin r) ℝ R)
    (Λ : Matrix (Fin r) (Fin r) ℝ) :
    finrank ℝ (schurWitnessVariation W P H (schurWitnessRightRows R b Λ)).range ≤
      finrank ℝ (schurWitnessWithFreeBase W P H D R b Λ).range := by
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  exact ⟨(0,v),schurWitnessWithFreeBase_zero_base W P H D R b Λ v⟩

theorem schurWitnessWithFreeBase_equation (H : Submodule ℝ W)
    (D : S →ₗ[ℝ] (Fin r → W)) (Q : Fin r → W)
    (R : Submodule ℝ X) (b : Basis (Fin r) ℝ R)
    (Λ : Matrix (Fin r) (Fin r) ℝ) (z : S × (Fin r → H)) :
    schurWitnessEquation W P (Q + schurWitnessFreeRows W H D z) R b Λ =
      schurWitnessWithFreeBase W P H D R b Λ z + schurWitnessEquation W P Q R b Λ := by
  change schurWitnessRowsLinear W P R b Λ (Q + schurWitnessFreeRows W H D z) = _
  rw [map_add]
  exact add_comm _ _

end LinearWitness

section LocalCharts

variable {X S : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (H : Submodule ℝ W) {r : ℕ}
    (D : S →ₗ[ℝ] (Fin r → W)) (Q : Fin r → W)
    (R : Submodule ℝ X) (b : Basis (Fin r) ℝ R)

local instance realSchurLocalChartsHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance realSchurLocalChartsSubspaceAddCommGroup : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℝ

/-- The rank fee is paid on each nonzero actual witness; the remaining
rows and the arbitrary linear base are retained, not selected away. -/
theorem exists_real_schur_projective_chart (d : ℕ)
    (hrank : ∀ Λ ≠ 0, d ≤ finrank ℝ
      (schurWitnessVariation W P H (schurWitnessRightRows R b Λ)).range)
    (Λ₀ : Matrix (Fin r) (Fin r) ℝ) (hΛ₀ : Λ₀ ≠ 0) :
    ∃ (a : CubicWitnessPivot (Matrix (Fin r) (Fin r) ℝ) ℝ)
      (U : Set (ScalarRowCoordinates a.read.ker ℝ)) (k : ℕ)
      (lift : ScalarRowCoordinates a.read.ker ℝ × (Fin k → ℝ) →
        ScalarRowCoordinates (S × (Fin r → H)) ℝ),
      a.read Λ₀ ≠ 0 ∧ a.center = a.normalize Λ₀ ∧ IsOpen U ∧ 0 ∈ U ∧
      ContDiffOn ℝ ∞ lift (U ×ˢ univ) ∧ finrank ℝ a.read.ker + 1 = r*r ∧
      k+d ≤ finrank ℝ S + r*finrank ℝ H ∧
      ∀ Λ, a.read Λ ≠ 0 → ∀ t ∈ U, a.chartFromCoordinates t = a.normalize Λ →
        ∀ z : S × (Fin r → H),
          schurWitnessEquation W P (Q + schurWitnessFreeRows W H D z) R b Λ = 0 →
            ∃ s : Fin k → ℝ, lift (t,s) = scalarRowCoordinates (S × (Fin r → H)) ℝ z := by
  let A := schurWitnessWithFreeBaseLinear W P H D R b
  let c := schurWitnessEquationLinear W P Q R b
  have hA (Λ) (hΛ : Λ ≠ 0) : d ≤ finrank ℝ (A Λ).range :=
    (hrank Λ hΛ).trans (schurWitnessWithFreeBase_rank W P H D R b Λ)
  obtain ⟨a,U,k,f,ha,hcenter,hU,hU₀,hsm,hw,hk,hcover⟩ :=
    exists_projective_row_incidence_chart A c d hA Λ₀ hΛ₀
  refine ⟨a,U,k,f,ha,hcenter,hU,hU₀,hsm,
    hw.trans (schurMatrixWitness_finrank r),?_,?_⟩
  · simpa [Module.finrank_prod,Module.finrank_pi_fintype] using hk
  · intro Λ hΛ t ht htΛ z hz
    apply hcover Λ hΛ t ht htΛ z
    exact (schurWitnessWithFreeBase_equation W P H D Q R b Λ z).symm.trans hz

/-- An open witness neighborhood with one ordinary real coordinate
domain. Every bad affine row sample over every witness in this
neighborhood belongs to the projected image. -/
theorem exists_real_schur_witness_neighborhood (d : ℕ)
    (hrank : ∀ Λ ≠ 0, d ≤ finrank ℝ
      (schurWitnessVariation W P H (schurWitnessRightRows R b Λ)).range)
    (Λ₀ : Matrix (Fin r) (Fin r) ℝ) (hΛ₀ : Λ₀ ≠ 0) :
    ∃ (O : Set (ScalarRowCoordinates (Matrix (Fin r) (Fin r) ℝ) ℝ))
      (m : ℕ) (U : Set (Fin m → ℝ))
      (f : (Fin m → ℝ) → ScalarRowCoordinates (S × (Fin r → H)) ℝ),
      IsOpen O ∧ scalarRowCoordinates (Matrix (Fin r) (Fin r) ℝ) ℝ Λ₀ ∈ O ∧
      IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧
      m+d+1 ≤ finrank ℝ S + r*finrank ℝ H + r*r ∧
      ∀ Λ, scalarRowCoordinates (Matrix (Fin r) (Fin r) ℝ) ℝ Λ ∈ O →
        ∀ z : S × (Fin r → H),
          schurWitnessEquation W P (Q + schurWitnessFreeRows W H D z) R b Λ = 0 →
            scalarRowCoordinates (S × (Fin r → H)) ℝ z ∈ f '' U := by
  obtain ⟨a,U,k,f,ha,hcenter,hU,hU₀,hsm,hw,hk,hcover⟩ :=
    exists_real_schur_projective_chart W P H D Q R b d hrank Λ₀ hΛ₀
  obtain ⟨O,hO,hO₀,hcoord⟩ := exists_witness_coordinate_neighborhood a Λ₀ ha hcenter U hU hU₀
  let Z := ScalarRowCoordinates a.read.ker ℝ × (Fin k → ℝ)
  let N := (scalarRowCoordinates Z ℝ).symm.toContinuousLinearEquiv
  let U' := N ⁻¹' (U ×ˢ univ)
  have hN : finrank ℝ Z = finrank ℝ a.read.ker + k := by
    change finrank ℝ (ScalarRowCoordinates a.read.ker ℝ × (Fin k → ℝ)) = _
    rw [Module.finrank_prod,← (scalarRowCoordinates a.read.ker ℝ).finrank_eq]
    simp
  refine ⟨O,finrank ℝ Z,U',f ∘ N,hO,hO₀,(hU.prod isOpen_univ).preimage N.continuous,
    hsm.comp N.contDiff.contDiffOn (fun _ hx => hx),by omega,?_⟩
  intro Λ hΛ z hz
  obtain ⟨hne,t,ht,he⟩ := hcoord Λ hΛ
  obtain ⟨s,hs⟩ := hcover Λ hne t ht he z hz
  refine ⟨N.symm (t,s),?_,?_⟩
  · change N (N.symm (t,s)) ∈ U ×ˢ univ
    rw [N.apply_symm_apply]
    exact ⟨ht,mem_univ _⟩
  · simpa only [Function.comp_apply,N.apply_symm_apply] using hs

/-- The bad locus here is the failure of the original restricted Schur
map, not an assumed witness set. Separation produces its witness and
second countability supplies the actual countable family of real maps. -/
theorem schur_failure_real_countable_charts
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w =
      (q : LinearMap.BilinForm ℝ X) w v)
    (d : ℕ) (hrank : ∀ Λ ≠ 0, d ≤ finrank ℝ
      (schurWitnessVariation W P H (schurWitnessRightRows R b Λ)).range) :
    ∃ (T : Set {Λ : Matrix (Fin r) (Fin r) ℝ // Λ ≠ 0}) (m : T → ℕ)
      (U : ∀ i, Set (Fin (m i) → ℝ))
      (f : ∀ i, (Fin (m i) → ℝ) → ScalarRowCoordinates (S × (Fin r → H)) ℝ),
      T.Countable ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (f i) (U i) ∧
        m i+d+1 ≤ finrank ℝ S + r*finrank ℝ H + r*r) ∧
      ∀ z : S × (Fin r → H),
        ¬ Function.Surjective (restrictedCubicSchur W P
          (Q + schurWitnessFreeRows W H D z) (fun t => (b t : X))) →
            ∃ i, scalarRowCoordinates (S × (Fin r → H)) ℝ z ∈ f i '' U i := by
  classical
  let Z := {Λ : Matrix (Fin r) (Fin r) ℝ // Λ ≠ 0}
  choose O m U f hO hcenter hU hsm hdim hcover using fun Λ : Z =>
    exists_real_schur_witness_neighborhood W P H D Q R b d hrank Λ.val Λ.property
  obtain ⟨T,hT,hunion⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  refine ⟨T,fun i => m i.val,fun i => U i.val,fun i => f i.val,hT,
    fun i => ⟨hU i.val,hsm i.val,hdim i.val⟩,?_⟩
  intro z hz
  obtain ⟨Λ,hΛ,he⟩ := exists_nonzero_witness_of_schur_failure W P
    (Q + schurWitnessFreeRows W H D z) R b (fun a v w => hsymm _ v w) hz
  let w : Z := ⟨Λ,hΛ⟩
  have hc : scalarRowCoordinates (Matrix (Fin r) (Fin r) ℝ) ℝ Λ ∈ ⋃ i ∈ T, O i := by
    rw [hunion]
    exact mem_iUnion.mpr ⟨w,hcenter w⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  obtain ⟨hiT,hiO⟩ := mem_iUnion.mp hi
  exact ⟨⟨i,hiT⟩,hcover i Λ hiO z he⟩

end LocalCharts

section ActualDirections

variable {X S Y : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)

local instance realSchurActualDirectionsHeldFormsAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
local instance realSchurActualDirectionsSubspaceAddCommGroup (H : Submodule ℝ W) : AddCommGroup H :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- All rank hypotheses on the chart construction are now discharged
from the manuscript's original held-space and double-kernel inputs.
The real projective matrix witness spends r²−1 parameters, and the
radial cost of the row bound cancels that one-dimensional saving. -/
theorem actual_schur_failure_real_charts {r : ℕ}
    (other : W →ₗ[ℝ] Y) (u : X)
    (hW : finrank ℝ W = 2*finrank ℝ X-1) (hn : 1 ≤ finrank ℝ X)
    (hsymm : ∀ q : W, ∀ v w : X, (q : LinearMap.BilinForm ℝ X) v w =
      (q : LinearMap.BilinForm ℝ X) w v)
    (D : S →ₗ[ℝ] (Fin r → W)) (Q : Fin r → W)
    (R : Submodule ℝ X) (huR : u ∉ R) (b : Basis (Fin r) ℝ R)
    (J : ℕ) (hdouble : ∀ v w : X, LinearIndependent ℝ ![v,w] →
      finrank ℝ (schurDoubleStressKernel W v w) ≤ J) :
    let H := schurWitnessRowSpace W other u
    ∃ (T : Set {Λ : Matrix (Fin r) (Fin r) ℝ // Λ ≠ 0}) (m : T → ℕ)
      (U : ∀ i, Set (Fin (m i) → ℝ))
      (f : ∀ i, (Fin (m i) → ℝ) → ScalarRowCoordinates (S × (Fin r → H)) ℝ),
      T.Countable ∧
      (∀ i, IsOpen (U i) ∧ ContDiffOn ℝ ∞ (f i) (U i) ∧
        m i + finrank ℝ P ≤ finrank ℝ S + r*finrank ℝ H + r*r + J + finrank ℝ Y) ∧
      ∀ z : S × (Fin r → H),
        ¬ Function.Surjective (restrictedCubicSchur W P
          (Q + schurWitnessFreeRows W H D z) (fun t => (b t : X))) →
            ∃ i, scalarRowCoordinates (S × (Fin r → H)) ℝ z ∈ f i '' U i := by
  let H := schurWitnessRowSpace W other u
  let d := finrank ℝ P - (J + finrank ℝ Y + 1)
  have hrank (Λ : Matrix (Fin r) (Fin r) ℝ) (hΛ : Λ ≠ 0) :
      d ≤ finrank ℝ (schurWitnessVariation W P H (schurWitnessRightRows R b Λ)).range := by
    have h := actual_schurWitness_dimension_budget W P other u hW hn R huR b Λ hΛ J hdouble
    change finrank ℝ P ≤ finrank ℝ
      (schurWitnessVariation W P H (schurWitnessRightRows R b Λ)).range +
        J + finrank ℝ Y + 1 at h
    omega
  obtain ⟨T,m,U,f,hT,hcharts,hcover⟩ :=
    schur_failure_real_countable_charts W P H D Q R b hsymm d hrank
  refine ⟨T,m,U,f,hT,?_,hcover⟩
  intro i
  obtain ⟨hU,hsm,hd⟩ := hcharts i
  refine ⟨hU,hsm,?_⟩
  have hp : finrank ℝ P ≤ d + J + finrank ℝ Y + 1 := by dsimp [d]; omega
  change m i + finrank ℝ P ≤ finrank ℝ S + r * finrank ℝ H + r * r + J + finrank ℝ Y
  calc
    m i + finrank ℝ P ≤ m i + (d + J + finrank ℝ Y + 1) := Nat.add_le_add_left hp _
    _ = (m i + d + 1) + J + finrank ℝ Y := by ac_rfl
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right hd J) (finrank ℝ Y)

end ActualDirections

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.schur_failure_real_countable_charts
#print axioms CriticalEmbedding.SignedPencils.P03.actual_schur_failure_real_charts
