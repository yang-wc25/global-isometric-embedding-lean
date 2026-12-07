import CriticalEmbedding.SignedPencils.P03.ConicRegularLocus
import CriticalEmbedding.SignedPencils.P03.WeakKernelContinuation
import CriticalEmbedding.NewBatch01.SchurNormalTransport.Transport
import Mathlib.Topology.Bases

/-! # Generic real planes for the actual Schur normal of a pencil

The Schur equation is homogeneous of degree one on its actual invertible
block domain. For each kernel dimension, second countability selects
countably many regular pivot charts. These charts cover every direction
where the original pencil is transverse to its actual rank stratum.
Linear-frame transversality therefore applies to the pencil's true
kernel-to-cokernel maps, with no externally supplied chart atlas.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Module Filter Topology MeasureTheory GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01
open scoped ContDiff

private theorem scalar_operator_inverse {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H →L[ℝ] H) (hF : F.IsInvertible) (t : ℝ) (ht : t ≠ 0) :
    (t • F).IsInvertible ∧ (t • F).inverse = t⁻¹ • F.inverse := by
  have hleft : (t • F).comp (t⁻¹ • F.inverse) = ContinuousLinearMap.id ℝ H := by
    ext v
    simp [ContinuousLinearMap.comp_apply,map_smul,smul_smul,hF.self_apply_inverse,ht]
  have hright : (t⁻¹ • F.inverse).comp (t • F) = ContinuousLinearMap.id ℝ H := by
    ext v
    simp [ContinuousLinearMap.comp_apply,map_smul,smul_smul,hF.inverse_apply_self,ht]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hleft hright,
    ContinuousLinearMap.inverse_eq hleft hright⟩

private theorem scalar_operator_isInvertible_iff {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H →L[ℝ] H) (t : ℝ) (ht : t ≠ 0) : (t • F).IsInvertible ↔ F.IsInvertible := by
  constructor
  · intro hs
    have h := (scalar_operator_inverse (t • F) hs t⁻¹ (inv_ne_zero ht)).1
    simpa [smul_smul,ht] using h
  · intro h
    exact (scalar_operator_inverse F h t ht).1

variable {V W X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem rankQBlockA_smul (B C : V →L[ℝ] W) (t : ℝ) :
    rankQBlockA B (t • C) = t • rankQBlockA B C := by
  ext v
  simp [rankQBlockA]

private theorem rankQBlockN_smul (B C : V →L[ℝ] W) (t : ℝ) :
    rankQBlockN B (t • C) = t • rankQBlockN B C := by
  ext v
  simp [rankQBlockN]

private theorem rankQBlockM_smul (B C : V →L[ℝ] W) (t : ℝ) :
    rankQBlockM B (t • C) = t • rankQBlockM B C := by
  ext v
  simp [rankQBlockM]

private theorem rankQBlockD_smul (B C : V →L[ℝ] W) (t : ℝ) :
    rankQBlockD B (t • C) = t • rankQBlockD B C := by
  ext v
  simp [rankQBlockD]

/-- The inverse block contributes exactly one inverse scalar. Both
nonzero signs are allowed, on the same actual reference split. -/
theorem rankQSchur_smul (B C : V →L[ℝ] W) (hC : (rankQBlockA B C).IsInvertible)
    (t : ℝ) (ht : t ≠ 0) : rankQSchur B (t • C) = t • rankQSchur B C := by
  rw [rankQSchur,rankQBlockD_smul,rankQBlockM_smul,rankQBlockA_smul,rankQBlockN_smul,
    (scalar_operator_inverse (rankQBlockA B C) hC t ht).2]
  ext v
  simp [rankQSchur,ContinuousLinearMap.comp_apply,map_smul,smul_smul,smul_sub,ht]

def pencilSchurDomain (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) : Set X :=
  {x | (rankQBlockA (A b) (A x)).IsInvertible}

def pencilSchurEquation (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) :
    X → ((A b).ker →L[ℝ] (A b).rangeᗮ) := fun x => rankQSchur (A b) (A x)

theorem pencilSchurDomain_isOpen (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) :
    IsOpen (pencilSchurDomain A b) :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff (A b)).continuous.comp A.continuous)

theorem pencilSchurDomain_self (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) :
    b ∈ pencilSchurDomain A b := by
  change (rankQBlockA (A b) (A b)).IsInvertible
  rw [rankQBlockA_self]
  exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩

theorem pencilSchurDomain_smul_iff (A : X →L[ℝ] (V →L[ℝ] W)) (b : X)
    (t : ℝ) (ht : t ≠ 0) (x : X) : t • x ∈ pencilSchurDomain A b ↔ x ∈ pencilSchurDomain A b := by
  change (rankQBlockA (A b) (A (t • x))).IsInvertible ↔ (rankQBlockA (A b) (A x)).IsInvertible
  rw [map_smul,rankQBlockA_smul]
  exact scalar_operator_isInvertible_iff _ t ht

theorem pencilSchurEquation_smooth (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) :
    ContDiffOn ℝ ∞ (pencilSchurEquation A b) (pencilSchurDomain A b) := by
  intro x hx
  exact ((rankQSchur_contDiffAt (A b) (A x) hx).comp x A.contDiff.contDiffAt).contDiffWithinAt

theorem pencilSchurEquation_smul (A : X →L[ℝ] (V →L[ℝ] W)) (b : X)
    (t : ℝ) (ht : t ≠ 0) (x : X) (hx : x ∈ pencilSchurDomain A b) :
    pencilSchurEquation A b (t • x) = t • pencilSchurEquation A b x := by
  change rankQSchur (A b) (A (t • x)) = t • rankQSchur (A b) (A x)
  rw [map_smul]
  exact rankQSchur_smul (A b) (A x) hx t ht

theorem pencilSchurEquation_fderiv_self (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) :
    fderiv ℝ (pencilSchurEquation A b) b = (rankQNormalBlock (A b)).comp A := by
  have h := HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := V →L[ℝ] W)
    (G := (A b).ker →L[ℝ] (A b).rangeᗮ) (f := fun x : X => A x)
    (f' := A) (g := rankQSchur (A b)) (g' := rankQNormalBlock (A b)) b
    (rankQSchur_hasFDerivAt_self (A b)) A.hasFDerivAt
  exact h.fderiv

abbrev RegularPencilPoint (A : X →L[ℝ] (V →L[ℝ] W)) (q : ℕ) :=
  {b : X // finrank ℝ (A b).ker = q ∧ Function.Surjective ((rankQNormalBlock (A b)).comp A)}

private def regularPencilDomain (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) : Set X :=
  regularConicDomain (pencilSchurDomain A b) (pencilSchurEquation A b)

private theorem regularPencilDomain_open (A : X →L[ℝ] (V →L[ℝ] W)) (b : X) :
    IsOpen (regularPencilDomain A b) :=
  isOpen_regularConicDomain _ (pencilSchurDomain_isOpen A b) _ (pencilSchurEquation_smooth A b)

private theorem regularPencilDomain_self (A : X →L[ℝ] (V →L[ℝ] W)) (b : X)
    (hb : Function.Surjective ((rankQNormalBlock (A b)).comp A)) :
    b ∈ regularPencilDomain A b := by
  refine ⟨pencilSchurDomain_self A b,?_⟩
  rw [pencilSchurEquation_fderiv_self]
  exact hb

private theorem countable_regular_pencil_centers (A : X →L[ℝ] (V →L[ℝ] W)) (q : ℕ) :
    ∃ S : Set (RegularPencilPoint A q), S.Countable ∧
      ∀ x : RegularPencilPoint A q, ∃ b : S, x.val ∈ regularPencilDomain A b.val.val := by
  classical
  let O : RegularPencilPoint A q → Set X := fun b => regularPencilDomain A b.val
  obtain ⟨S,hS,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable O
    (fun b => regularPencilDomain_open A b.val)
  refine ⟨S,hS,?_⟩
  intro x
  have hx : x.val ∈ ⋃ b ∈ S,O b := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨x,regularPencilDomain_self A x.val x.property.2⟩
  obtain ⟨b,hbS,hb⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨b,hbS⟩,hb⟩

/-- The countable pivot family is selected separately at each actual
kernel dimension. Thus a point and its covering pivot have equal rank,
which forces their literal Schur residual to be zero. -/
theorem exists_countable_regular_pencil_charts (A : X →L[ℝ] (V →L[ℝ] W)) :
    ∃ S : ∀ q : ℕ, Set (RegularPencilPoint A q), (∀ q, (S q).Countable) ∧
      ∀ x : X, Function.Surjective ((rankQNormalBlock (A x)).comp A) →
        ∃ b : S (finrank ℝ (A x).ker),
          x ∈ regularConicDomain (pencilSchurDomain A b.val.val) (pencilSchurEquation A b.val.val) ∧
          pencilSchurEquation A b.val.val x = 0 := by
  classical
  choose S hS hcover using countable_regular_pencil_centers A
  refine ⟨S,hS,?_⟩
  intro x hx
  let q := finrank ℝ (A x).ker
  let b₀ : RegularPencilPoint A q := ⟨x,rfl,hx⟩
  obtain ⟨b,hbx⟩ := hcover q b₀
  refine ⟨b,hbx,?_⟩
  exact schur_zero_of_same_kernel_finrank (A b.val.val) (A x) hbx.1 b.val.property.1.symm

/-- Restricting a fixed pivot equation to a plane and then transporting
its derivative returns the actual kernel-to-cokernel derivative at the
current pencil value. This uses the original operator and its true
moving kernel, not only the reference pivot's residual. -/
theorem actual_pencil_normal_surjective_of_schur_restriction
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] (V →L[ℝ] W)) (b x : X) (T : Y →L[ℝ] X)
    (hp : x ∈ pencilSchurDomain A b)
    (hs : Function.Surjective ((fderiv ℝ (pencilSchurEquation A b) x).comp T)) :
    Function.Surjective ((rankQNormalBlock (A x)).comp (A.comp T)) := by
  have hdiff := ((rankQSchur_contDiffAt (A b) (A x) hp).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (pencilSchurEquation A b) x = (fderiv ℝ (rankQSchur (A b)) (A x)).comp A :=
    (hdiff.comp x A.hasFDerivAt).fderiv
  apply surjective_normalBlock_comp_of_surjective_schur_fderiv_comp (A b) (A x) (A.comp T) hp
  simpa only [he,ContinuousLinearMap.comp_assoc] using hs

/-- Almost every actual linear frame is transverse at every nonzero
direction where the original pencil has a surjective normal derivative.
The measure is on the one fixed full frame-coordinate space, so this
conclusion can be intersected with other elections for the same frame. -/
theorem ae_linearFrame_transverse_actual_pencil {k : ℕ}
    (A : X →L[ℝ] (V →L[ℝ] W)) :
    ∀ᵐ θ : Fin (finrank ℝ ((Fin k → ℝ) →L[ℝ] X)) → ℝ ∂volume,
      let T := linearFrameCoordinates (Fin k → ℝ) X θ
      ∀ w : Fin k → ℝ, w ≠ 0 →
        Function.Surjective ((rankQNormalBlock (A (T w))).comp A) →
          Function.Surjective ((rankQNormalBlock (A (T w))).comp (A.comp T)) := by
  classical
  obtain ⟨S,hS,hcover⟩ := exists_countable_regular_pencil_charts A
  letI : ∀ q, Countable (S q) := fun q => (hS q).to_subtype
  let I := Σ q : ℕ, S q
  let b : I → X := fun i => i.2.val.val
  let E : I → Type _ := fun i => (A (b i)).ker →L[ℝ] (A (b i)).rangeᗮ
  let U : I → Set X := fun i =>
    regularConicDomain (pencilSchurDomain A (b i)) (pencilSchurEquation A (b i))
  let ρ : ∀ i, X → E i := fun i => pencilSchurEquation A (b i)
  have hopen (i : I) : IsOpen (U i) :=
    isOpen_regularConicDomain _ (pencilSchurDomain_isOpen A (b i)) _
      (pencilSchurEquation_smooth A (b i))
  have hsmooth (i : I) : ContDiffOn ℝ ∞ (ρ i) (U i) :=
    (pencilSchurEquation_smooth A (b i)).mono (fun _ hx => hx.1)
  have hscale (i : I) (t : ℝ) (ht : t ≠ 0) (x : X) (hx : x ∈ pencilSchurDomain A (b i)) :
      ρ i (t • x) = t^1 • ρ i x := by
    simpa only [pow_one] using pencilSchurEquation_smul A (b i) t ht x hx
  have hcone (i : I) (t : ℝ) (ht : t ≠ 0) (x : X) : t • x ∈ U i ↔ x ∈ U i :=
    regularConicDomain_smul_iff _ (pencilSchurDomain_isOpen A (b i)) _
      (pencilSchurEquation_smooth A (b i)) 1 (pencilSchurDomain_smul_iff A (b i)) (hscale i) t ht x
  have hgeneric := ae_linearFrame_transverse_conic_charts (k := k) E U hopen ρ hsmooth
    (fun _ _ hx => hx.2) (fun _ => 1) hcone (fun i t ht x hx => hscale i t ht x hx.1)
  filter_upwards [hgeneric] with θ hθ
  let T := linearFrameCoordinates (Fin k → ℝ) X θ
  change ∀ w : Fin k → ℝ, w ≠ 0 →
    Function.Surjective ((rankQNormalBlock (A (T w))).comp A) →
      Function.Surjective ((rankQNormalBlock (A (T w))).comp (A.comp T))
  intro w hw hn
  obtain ⟨b₀,hb₀,hzero⟩ := hcover (T w) hn
  let i : I := ⟨finrank ℝ (A (T w)).ker,b₀⟩
  have hUi : T w ∈ U i := hb₀
  have hzi : ρ i (T w) = 0 := hzero
  exact actual_pencil_normal_surjective_of_schur_restriction A (b i) (T w) T
    hUi.1 (hθ i w hw hUi hzi)

/-- A prescribed nonempty open family can retain all its geometric
conditions during the actual rank-stratum transversality election. -/
theorem exists_linearFrame_transverse_actual_pencil {k : ℕ}
    (A : X →L[ℝ] (V →L[ℝ] W))
    (O : Set ((Fin k → ℝ) →L[ℝ] X)) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ T ∈ O, ∀ w : Fin k → ℝ, w ≠ 0 →
      Function.Surjective ((rankQNormalBlock (A (T w))).comp A) →
        Function.Surjective ((rankQNormalBlock (A (T w))).comp (A.comp T)) := by
  let κ := linearFrameCoordinates (Fin k → ℝ) X
  have hpos := (hO.preimage κ.continuous).measure_pos volume (hne.preimage κ.surjective)
  obtain ⟨θ,hθ,hgood⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae (ae_linearFrame_transverse_actual_pencil (k := k) A))
  exact ⟨κ θ,hθ,hgood⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.rankQSchur_smul
#print axioms CriticalEmbedding.SignedPencils.P03.exists_countable_regular_pencil_charts
#print axioms CriticalEmbedding.SignedPencils.P03.ae_linearFrame_transverse_actual_pencil
#print axioms CriticalEmbedding.SignedPencils.P03.exists_linearFrame_transverse_actual_pencil
