import CriticalEmbedding.Coefficients.ProjectorTangentChange
import CriticalEmbedding.Coefficients.MarkedDerivativeNaturality

/-!
# Coordinate changes of the physical moving equations

Choose ambient bilinear forms whose readings in the first chart give
the standard basis at the center. Read the very same forms in both
moving frames. A single inverse matrix on the first list expresses the
full transition between readings. Only the actual held vectors and
actual normalized left representatives need to be continuous. The
parameter section being tested may be entirely arbitrary.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.MovingEquationChange

open Set Filter Function Module
open scoped Classical Topology ContDiff BigOperators

variable {w : ℕ}
local notation "R" => (Fin w → ℝ)
local notation "Mat" => Matrix (Fin w) (Fin w) ℝ

def matrixCLM : Mat ≃L[ℝ] (R →L[ℝ] R) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem matrixCLM_apply (D : Mat) (v : R) : matrixCLM D v=D.mulVec v := rfl

section Matrices

variable {X : Type*} [TopologicalSpace X] (M N : X → Matrix (Fin w) (Fin w) ℝ) (p : X)

def readingChange (x : X) : R →L[ℝ] R := matrixCLM (N x*(M x)⁻¹)

theorem readingChange_continuousAt (cm : ContinuousAt M p) (cn : ContinuousAt N p) (unit : M p=1) :
    ContinuousAt (readingChange M N) p := by
  have hi : ContinuousAt Ring.inverse (M p).det := by
    rw [unit,Matrix.det_one]
    have hinv : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
      funext x
      simp only [Ring.inverse_eq_inv]
    rw [hinv]
    exact continuousAt_inv₀ (one_ne_zero : (1:ℝ)≠0)
  exact matrixCLM.continuous.continuousAt.comp (cn.mul ((continuousAt_matrix_inv _ hi).comp cm))

theorem eventually_invertible (cm : ContinuousAt M p) (unit : M p=1) : ∀ᶠ x in 𝓝 p,IsUnit (M x).det := by
  have cd := (show Continuous (Matrix.det : Mat → ℝ) from continuous_id.matrix_det).continuousAt.comp cm
  have nz : (M p).det≠0 := by rw [unit,Matrix.det_one]; exact one_ne_zero
  filter_upwards [cd.preimage_mem_nhds (isOpen_ne.mem_nhds nz)] with x hx
  exact isUnit_iff_ne_zero.mpr hx

variable {D : Type*} [AddCommGroup D] [Module ℝ D]

theorem represented (x : X) (u v : D ≃ₗ[ℝ] R) (samples : Fin w → D)
    (hu : ∀ i k,M x k i=u (samples i) k) (hv : ∀ i k,N x k i=v (samples i) k)
    (unit : IsUnit (M x).det) (z : D) : readingChange M N x (u z)=v z := by
  let T := (u.symm.trans v).toLinearMap
  let C := LinearMap.toMatrix' T
  have comm : C*(M x)=N x := by
    ext k i
    have h := congrFun (LinearMap.toMatrix'_mulVec T (u (samples i))) k
    change ∑ j,C k j * u (samples i) j=T (u (samples i)) k at h
    change ∑ j,C k j * M x j i=N x k i
    simpa only [hu,hv,T,LinearEquiv.coe_toLinearMap,LinearEquiv.trans_apply,u.symm_apply_apply] using h
  have actual : N x*(M x)⁻¹=C := by rw [← comm,Matrix.mul_nonsing_inv_cancel_right _ _ unit]
  change matrixCLM (N x*(M x)⁻¹) (u z)=v z
  rw [actual,matrixCLM_apply,LinearMap.toMatrix'_mulVec]
  exact congrArg v (u.symm_apply_apply z)

end Matrices
end CriticalEmbedding.Coefficients.MovingEquationChange

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Incidence.FundedGraph MovingEquationChange
open scoped Classical Topology ContDiff BigOperators

variable {n h w : ℕ} {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (K : AngularPolynomial.Torus (n/20) → Submodule ℝ V)
local notation "Mod" => ProjectorModel n h
local notation "Marks" => ProjectiveMark (E := E) A
local notation "Out" => (Fin w → ℝ)
local notation "Ambient" => (E →L[ℝ] V →L[ℝ] ℝ)
local notation "Matrices" => Matrix (Fin w) (Fin w) ℝ

def equationAtRecord (b : Basis (Fin h) ℝ E) (j : Fin h) (k : Mod) (m : Marks)
    (eq : chartMark A b j k=m) (wb : Basis (Fin w) ℝ (K m.val.1)) :
    equationFiber A K m ≃ₗ[ℝ] Out := by
  subst m
  exact chartEquationEquiv A b j k K wb

theorem equationAtRecord_probe (b : Basis (Fin h) ℝ E) (j : Fin h) (k : Mod) (m : Marks)
    (eq : chartMark A b j k=m) (wb : Basis (Fin w) ℝ (K m.val.1)) (Q : Ambient) (i : Fin w) :
    equationAtRecord A K b j k m eq wb (equationSection A K m Q) i=
      Q (chartLeft b j k.2) (wb i : V) := by
  subst m
  exact chartEquation_value A b j k K wb _ _

variable (b : Basis (Fin h) ℝ E) (j : Fin h) (b' : Basis (Fin h) ℝ E) (d' : ProjectorChartIndex n h E)
local notation "sw" => switchChart A b j b' d'
local notation:max "rec₁" u:arg => chartMark A b j u
local notation:max "rec₂" u:arg => chartMark A b' (ProjectorChartIndex.pivot d') u

/-- The actual transition on every equation throughout a neighborhood
of the root, with a single continuous operator on the fixed output
coordinates. The lists are allowed to be mere ambient vectors away
from this neighborhood. -/
theorem exists_equation_change (k : Mod) (valid : rec₁ k∈chartMarkTarget A b' d')
    (u v : Mod → Fin w → V)
    (cu : ∀ i,ContinuousAt (fun z => u z i) k)
    (cv : ∀ i,ContinuousAt (fun z => v z i) k)
    (basisAt : ∀ᶠ z in 𝓝 k,
      ∃ a a' : Basis (Fin w) ℝ (K (rec₁ z).val.1),
        (∀ i,(a i : V)=u z i) ∧ (∀ i,(a' i : V)=v z i)) :
    ∃ M : Mod → Out →L[ℝ] Out,ContinuousAt M k ∧
      ∀ᶠ z in 𝓝 k,∃ (eq : rec₂ (sw z)=rec₁ z) (a a' : Basis (Fin w) ℝ (K (rec₁ z).val.1)),
        (∀ i,(a i : V)=u z i) ∧ (∀ i,(a' i : V)=v z i) ∧
          ∀ f : equationFiber A K (rec₁ z), M z (chartEquationEquiv A b j z K a f)=
            equationAtRecord A K b' d'.pivot (sw z) (rec₁ z) eq a' f := by
  obtain ⟨a₀,_,h₀,_⟩ := mem_of_mem_nhds basisAt
  let e₀ := chartEquationEquiv A b j k K a₀
  have sample (i : Fin w) : ∃ Q : Ambient,e₀ (equationSection A K (rec₁ k) Q)=Pi.single i 1 := by
    obtain ⟨Q,hQ⟩ := equationSection_surj A K (rec₁ k) (e₀.symm (Pi.single i 1))
    exact ⟨Q,by rw [hQ,e₀.apply_symm_apply]⟩
  choose probes hp using sample
  let X (z : Mod) : Matrices := fun row col => probes col (chartLeft b j z.2) (u z row)
  let Y (z : Mod) : Matrices := fun row col => probes col (chartLeft b' d'.pivot (sw z).2) (v z row)
  have cx : ContinuousAt X k := by
    apply continuousAt_pi.mpr
    intro row
    apply continuousAt_pi.mpr
    intro col
    exact ((probes col).continuous.continuousAt.comp
      (((chartLeft_smooth b j).continuous.comp continuous_snd).continuousAt)).clm_apply (cu row)
  have cy : ContinuousAt Y k := by
    apply continuousAt_pi.mpr
    intro row
    apply continuousAt_pi.mpr
    intro col
    have ds := (switchChart_smoothAt A b j b' d' k valid).continuousAt
    exact ((probes col).continuous.continuousAt.comp
      ((chartLeft_smooth b' d'.pivot).continuous.continuousAt.comp ds.snd)).clm_apply (cv row)
  have unit : X k=1 := by
    ext row col
    have test := congrFun (hp col) row
    change chartEquationEquiv A b j k K a₀ (equationSection A K (rec₁ k) (probes col)) row=_ at test
    rw [chartEquation_value] at test
    change probes col (chartLeft b j k.2) (a₀ row : V) = _ at test
    change probes col (chartLeft b j k.2) (u k row)=_
    rw [← h₀ row]
    simpa only [Pi.single_apply,Matrix.one_apply,eq_comm] using test
  refine ⟨readingChange X Y,readingChange_continuousAt X Y k cx cy unit,?_⟩
  filter_upwards [switchChart_records_near A b j b' d' k valid,basisAt,eventually_invertible X k cx unit] with z eq bases invert
  obtain ⟨a,a',hu,hv⟩ := bases
  refine ⟨eq,a,a',hu,hv,?_⟩
  intro f
  let e := chartEquationEquiv A b j z K a
  let e' := equationAtRecord A K b' d'.pivot (sw z) (rec₁ z) eq a'
  refine represented X Y z e e' (fun i => equationSection A K (rec₁ z) (probes i)) ?_ ?_ invert f
  · intro i k'
    change probes i (chartLeft b j z.2) (u z k')=_
    rw [← hu k']
    exact (chartEquation_value A b j z K a (equationSection A K (rec₁ z) (probes i)) k').symm
  · intro i k'
    change probes i (chartLeft b' d'.pivot (sw z).2) (v z k')=_
    rw [← hv k']
    exact (equationAtRecord_probe A K b' d'.pivot (sw z) (rec₁ z) eq a' (probes i) k').symm

#print axioms equationAtRecord_probe
#print axioms exists_equation_change

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
