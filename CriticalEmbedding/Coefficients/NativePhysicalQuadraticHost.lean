import CriticalEmbedding.Coefficients.NativeProjectiveQuadraticHost

/-!
# The physical quadratic tests of a signed Schur group

Use the chosen direction and the given cotangent map for both tests.
The strict sign is open by the Riesz reading of the actual pencil. The
right plane at each ordinary point is determined by testing against
every original stress, since the map on stresses is onto.
-/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

variable {X Y E₀ K : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))

private local instance physicalHostFormsGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

variable (C : W →ₗ[ℝ] E₀) (cot : X ≃L[ℝ] Y) (native : C.ker → K)
  (polar : Y → Y → K → ℝ) (sq : Y → K → ℝ)
  (pivot : CubicWitnessPivot X ℝ) (u : X) (τ : C.ker) (sign : ℝ) (n : ℕ)

/-- Ordinary points have both physical nullity two and a jet menu on the
same chart. The mixed quadratic test can use two different open subsets. -/
def physicalQuadraticHost : Prop :=
  ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),
    let chart := (originalAngularChart pivot u gauge).trans cot
    let ang (x : pivot.read.ker) := chart (1,x)
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W C (u+(x:X)))=2}
    IsOpen U ∧ 0∈U ∧ (0:pivot.read.ker)∈closure (U∩ordinary) ∧
      finrank ℝ Y=n ∧
      (∀ x∈U,0<sign*sq (ang x) (native τ)) ∧
      (∀ x∈U∩ordinary,
        let actual := (rightAt W C (u+(x:X))).map cot.toLinearMap
        finrank ℝ actual=2 ∧
        (∀ η,η∈actual ↔ ∀ Q : K,polar (ang x) η Q=0) ∧
        OriginalOrdinaryJetAt 96 chart ordinary U x) ∧
      (∀ O : Set pivot.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ Y,Q≠0 → ∃ x∈O∩(U∩ordinary),Q (ang x)≠0) ∧
      ∀ O O' : Set pivot.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ Y (QuadraticForm ℝ Y),B≠0 →
          ∃ x∈O∩(U∩ordinary),∃ x'∈O'∩(U∩ordinary),B (ang x) (ang x')≠0

private theorem physical_right_iff
    (pair : ∀ Q v v', pencilAt W C v v' Q = polar (cot v) (cot v') (native Q))
    (onto : Surjective native) (ξ : X) (η : Y) :
    η∈(rightAt W C ξ).map cot.toLinearMap ↔ ∀ Q,polar (cot ξ) η Q=0 := by
  obtain ⟨v,rfl⟩ := cot.surjective η
  have mem : cot v∈(rightAt W C ξ).map cot.toLinearMap ↔ v∈rightAt W C ξ := by
    constructor
    · rintro ⟨z,hz,h⟩
      have eq : z=v := cot.injective h
      exact eq ▸ hz
    · exact fun hv => ⟨v,hv,rfl⟩
  refine mem.trans ?_
  constructor
  · intro hv t
    obtain ⟨Q,rfl⟩ := onto t
    exact (pair Q ξ v).symm.trans
      (DFunLike.congr_fun (show pencilAt W C ξ v=0 from hv) Q)
  · intro h
    change pencilAt W C ξ v=0
    apply LinearMap.ext
    intro Q
    exact (pair Q ξ v).trans (h (native Q))

/-- Transfer the projective Schur theorem through the chosen row identities.
No regularity of the external readings is required. -/
theorem physicalQuadraticHost_of_schur
    (pair : ∀ Q v v', pencilAt W C v v' Q = polar (cot v) (cot v') (native Q))
    (onto : Surjective native) (diagonal : ∀ t v,polar v v t=sq v t)
    (dim : finrank ℝ Y=n) (square : finrank ℝ C.ker=finrank ℝ X)
    (gauge : pivot.read u=1) (positive : 0<sign*sq (cot u) (native τ))
    (rank : finrank ℝ (rightAt W C u)=96) (plane : Submodule ℝ X)
    (normal : Surjective (intrinsicTerminalSchur W plane C u)) :
    physicalQuadraticHost W C cot native polar sq pivot u τ sign n := by
  let chart := (originalAngularChart pivot u gauge).trans cot
  let shift : pivot.read.ker → X := fun x => u+(x:X)
  let price : X → ℝ := fun v =>
    sign*⟪originalOpeningRiesz W C τ,originalDirectionOperator W C v v⟫_ℝ
  have read (v : X) : price v=sign*sq (cot v) (native τ) := by
    unfold price
    rw [originalOpeningRiesz_pair,originalDirectionOperator_apply,LinearEquiv.symm_apply_apply]
    exact congrArg (fun z => sign*z) ((pair τ v v).trans (diagonal _ _))
  let region := {x : pivot.read.ker | 0<price (shift x)}
  have opened : IsOpen region := by
    have cs : Continuous price := continuous_const.mul (continuous_const.inner
      ((originalDirectionOperator W C).continuous.clm_apply continuous_id))
    have sh : Continuous shift := continuous_const.add pivot.read.ker.subtypeL.continuous
    exact isOpen_lt continuous_const (cs.comp sh)
  have zero : 0∈region := by
    change 0<price (shift 0)
    rw [show shift 0=u by simp [shift],read]
    exact positive
  obtain ⟨U,oU,zU,inside,acc,jets,single,joined⟩ :=
    original_quadratic_host W C pivot u gauge cot plane square (by decide : 4≤96)
      rank normal region opened zero
  have chartValue (x : pivot.read.ker) : chart (1,x)=cot (shift x) :=
    congrArg cot (originalAngularChart_affine pivot u gauge x)
  refine ⟨gauge,U,oU,zU,acc,dim,?_,?_,single,joined⟩
  · intro x hx
    change 0<sign*sq (chart (1,x)) (native τ)
    rw [chartValue,←read]
    exact inside hx
  · intro x hx
    let R := rightAt W C (shift x)
    have rankTwo : finrank ℝ R=2 := hx.2
    refine ⟨(R.equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.symm.trans rankTwo,
      ?_,jets x hx⟩
    intro η
    change η∈R.map cot.toLinearMap ↔ ∀ Q,polar (chart (1,x)) η Q=0
    rw [chartValue]
    exact physical_right_iff W C cot native polar pair onto (shift x) η

#print axioms physicalQuadraticHost
#print axioms physicalQuadraticHost_of_schur

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
