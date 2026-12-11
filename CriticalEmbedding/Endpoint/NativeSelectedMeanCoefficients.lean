import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Endpoint.NativeAngularGround

/-!
# Actual selected intensities on one original material table

The finite tests for the zeroth mean operator use the original offset
and the original Gram solve. Their scalar coefficients are constructed
from the named projected columns, rather than supplied as smooth solved
intensities. A continuous linear change of coordinates may depend on the
observation; the invariance proof is pointwise and does not ask for a
second smooth frame. The original Gram solve transforms by the adjoint.

One unit-intensity coefficient table supplies every test. Multiplication
changes only its signed density, keeping its raw polynomial mark, center
buffer, source, angular law and native measure. An early cutoff extends
the actual scalar intensities off the material guard. The extension is
identical on the observation domain and is fixed before any future target.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing

section CoordinateTransport

variable {«ι» κ U V : Type*} [Fintype «ι»] [Fintype κ]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Reindexing keeps the whole menu, including repeated numerical columns. -/
theorem mean_moment_isometric_reindex (v : «ι» → U) (e : U ≃ₗᵢ[ℝ] V)
    (r : κ ≃ «ι») (x : U) :
    matrixExponentialMoment (fun j ↦ e (v (r j))) (e x) =
      e (matrixExponentialMoment v x) := by
  calc
    _ = ∑ j : κ, Real.exp (inner ℝ (v (r j)) x) • e (v (r j)) := by
      simp only [matrixExponentialMoment,e.inner_map_map]
    _ = ∑ i : «ι», Real.exp (inner ℝ (v i) x) • e (v i) :=
      r.sum_comp (fun i : «ι» ↦ Real.exp (inner ℝ (v i) x) • e (v i))
    _ = _ := by simp only [matrixExponentialMoment,map_sum,map_smul]

theorem mean_sign_isometric_reindex (v : «ι» → U) (e : U ≃ₗᵢ[ℝ] V)
    (r : κ ≃ «ι») (signed : ∀ u : U, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u) :
    ∀ y : V, y ≠ 0 → ∃ j, 0 < inner ℝ (e (v (r j))) y := by
  intro y hy
  have nonzero : e.symm y ≠ 0 := by
    intro h
    apply hy
    simpa only [e.apply_symm_apply,map_zero] using congrArg e h
  obtain ⟨i,hi⟩ := signed (e.symm y) nonzero
  refine ⟨r.symm i,?_⟩
  rw [r.apply_symm_apply, ← e.apply_symm_apply y, e.inner_map_map]
  exact hi

/-- Uniqueness of the genuine moment equation identifies the actual
chosen inverse in the two coordinate systems. -/
theorem mean_inverse_isometric_reindex [Nonempty «ι»] [Nonempty κ]
    (v : «ι» → U) (e : U ≃ₗᵢ[ℝ] V) (r : κ ≃ «ι»)
    (signed : ∀ u : U, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u) :
    matrixExponentialMomentInverse (fun j ↦ e (v (r j))) 0 =
      e (matrixExponentialMomentInverse v 0) := by
  have newSign := mean_sign_isometric_reindex v e r signed
  apply matrixExponentialMoment_injective (fun j ↦ e (v (r j))) newSign
  rw [matrixExponentialMomentInverse_moment _ newSign,
    mean_moment_isometric_reindex,matrixExponentialMomentInverse_moment _ signed,map_zero]

theorem mean_positive_weight_isometric_reindex [Nonempty «ι»] [Nonempty κ]
    (v : «ι» → U) (e : U ≃ₗᵢ[ℝ] V) (r : κ ≃ «ι»)
    (signed : ∀ u : U, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u) (j : κ) :
    Real.exp (inner ℝ (e (v (r j)))
      (matrixExponentialMomentInverse (fun i ↦ e (v (r i))) 0)) =
    Real.exp (inner ℝ (v (r j)) (matrixExponentialMomentInverse v 0)) := by
  rw [mean_inverse_isometric_reindex v e r signed,e.inner_map_map]

theorem mean_gram_isometric_reindex (v : «ι» → U) (e : U ≃ₗᵢ[ℝ] V)
    (r : κ ≃ «ι») (x : U) :
    matrixExponentialHessian (fun j ↦ e (v (r j))) 0 (e x) =
      e (matrixExponentialHessian v 0 x) := by
  simp only [matrixExponentialHessian,inner_zero_right,Real.exp_zero,one_smul,
    ContinuousLinearMap.sum_apply,InnerProductSpace.rankOne_apply,e.inner_map_map,map_sum,map_smul]
  exact r.sum_comp (fun i : «ι» ↦ inner ℝ (v i) x • e (v i))

theorem mean_gram_inverse_isometric_reindex (v : «ι» → U) (e : U ≃ₗᵢ[ℝ] V)
    (r : κ ≃ «ι») (signed : ∀ u : U, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u) (x : U) :
    (matrixExponentialHessian (fun j ↦ e (v (r j))) 0).inverse (e x) =
      e ((matrixExponentialHessian v 0).inverse x) := by
  have oldInv := matrixExponentialHessian_isInvertible v signed (0:U)
  have newInv := matrixExponentialHessian_isInvertible (fun j ↦ e (v (r j)))
    (mean_sign_isometric_reindex v e r signed) (0:V)
  have inj : Function.Injective (matrixExponentialHessian (fun j ↦ e (v (r j))) 0) := by
    obtain ⟨L,hL⟩ := newInv
    rw [← hL]
    exact L.injective
  apply inj
  rw [newInv.self_apply_inverse,mean_gram_isometric_reindex,oldInv.self_apply_inverse]

theorem mean_gram_coefficient_isometric_reindex (v : «ι» → U) (e : U ≃ₗᵢ[ℝ] V)
    (r : κ ≃ «ι») (signed : ∀ u : U, u ≠ 0 → ∃ i, 0 < inner ℝ (v i) u)
    (x : U) (j : κ) :
    inner ℝ (e (v (r j)))
      ((matrixExponentialHessian (fun i ↦ e (v (r i))) 0).inverse (e x)) =
      inner ℝ (v (r j)) ((matrixExponentialHessian v 0).inverse x) := by
  rw [mean_gram_inverse_isometric_reindex v e r signed,e.inner_map_map]

end CoordinateTransport

section PrimitiveRegularity

variable {Z V C «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup C] [NormedSpace ℝ C] [Fintype «ι»]

/-- The Gram operator is built from the original finite columns. -/
theorem mean_gram_smoothOn (O : Set Z) (v : Z → «ι» → V)
    (sv : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ v z i) O) :
    ContDiffOn ℝ ∞ (fun z ↦ matrixExponentialHessian (v z) 0) O := by
  have row (i : «ι») : ContDiffOn ℝ ∞
      (fun z ↦ InnerProductSpace.rankOne ℝ (v z i) (v z i)) O := by
    have dual := (innerSL ℝ).contDiff.comp_contDiffOn (sv i)
    have h := ((ContinuousLinearMap.smulRightL ℝ V V).contDiff.comp_contDiffOn dual).clm_apply (sv i)
    apply h.congr
    intro z _
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have same (z : Z) : matrixExponentialHessian (v z) 0 =
      ∑ i : «ι», InnerProductSpace.rankOne ℝ (v z i) (v z i) := by
    simp only [matrixExponentialHessian,inner_zero_right,Real.exp_zero,one_smul]
  exact (ContDiffOn.sum (s := Finset.univ)
    (f := fun i z ↦ InnerProductSpace.rankOne ℝ (v z i) (v z i)) (fun i _ ↦ row i)).congr
    fun z _ ↦ same z

theorem mean_gram_inverse_smoothOn (O : Set Z) (op : IsOpen O) (v : Z → «ι» → V)
    (sv : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ v z i) O)
    (signed : ∀ z ∈ O, ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v z i) u) :
    ContDiffOn ℝ ∞ (fun z ↦ (matrixExponentialHessian (v z) 0).inverse) O := by
  intro z hz
  have reg := (mean_gram_smoothOn O v sv).contDiffAt (op.mem_nhds hz)
  have inv := (matrixExponentialHessian_isInvertible (v z) (signed z hz) 0).contDiffAt_map_inverse (n := ∞)
  exact (inv.comp z reg).contDiffWithinAt

def nativeMeanOffset (v : Z → «ι» → V) (guard : Z → ℝ) (j : «ι») (z : Z) : ℝ :=
  (guard z)^2 * Real.exp (inner ℝ (v z j) (matrixExponentialMomentInverse (v z) 0))

def nativeMeanResponse (v : Z → «ι» → V) (mask : Z → ℝ) (read : Z → C →L[ℝ] V)
    (j : «ι») (z : Z) : C →L[ℝ] ℝ :=
  (mask z)^2 • (innerSL ℝ (v z j)).comp
    ((matrixExponentialHessian (v z) 0).inverse.comp (read z))

theorem nativeMeanResponse_apply (v : Z → «ι» → V) (mask : Z → ℝ) (read : Z → C →L[ℝ] V)
    (j : «ι») (z : Z) (u : C) :
    nativeMeanResponse v mask read j z u = (mask z)^2 *
      inner ℝ (v z j) ((matrixExponentialHessian (v z) 0).inverse (read z u)) := rfl

theorem nativeMeanOffset_smoothOn [Nonempty «ι»] (O : Set Z) (op : IsOpen O)
    (v : Z → «ι» → V) (guard : Z → ℝ) (sv : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ v z i) O)
    (sg : ContDiffOn ℝ ∞ guard O)
    (signed : ∀ z ∈ O, ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v z i) u) (j : «ι») :
    ContDiffOn ℝ ∞ (nativeMeanOffset v guard j) O := by
  have root := matrixExponentialMomentInverse_contDiffOn O op v (fun _ ↦ (0:V)) sv contDiffOn_const signed
  exact (sg.pow 2).mul (((sv j).inner ℝ root).exp)

theorem nativeMeanResponse_smoothOn (O : Set Z) (op : IsOpen O)
    (v : Z → «ι» → V) (mask : Z → ℝ) (read : Z → C →L[ℝ] V)
    (sv : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ v z i) O)
    (sm : ContDiffOn ℝ ∞ mask O) (sr : ContDiffOn ℝ ∞ read O)
    (signed : ∀ z ∈ O, ∀ u : V, u ≠ 0 → ∃ i, 0 < inner ℝ (v z i) u) (j : «ι») :
    ContDiffOn ℝ ∞ (nativeMeanResponse v mask read j) O := by
  have inv := mean_gram_inverse_smoothOn O op v sv signed
  have dual := (innerSL ℝ).contDiff.comp_contDiffOn (sv j)
  exact (sm.pow 2).smul (dual.clm_comp (inv.clm_comp sr))

end PrimitiveRegularity

section NamedGeometry

variable {n k : ℕ} {M P I : Type*} {S : Type}
  [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) I n M

variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) I n M} {i : I} {σ : ℝ} {F : M → (E (criticalDim n))}
  {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {L : Type*} [Fintype L]

namespace SpatialGaussianFamily

def namedMeanMenu (G : SpatialGaussianFamily A L) (a : L) (z : «D».domain) :=
  (A z).menu (G.labels z a).1

/-- A fixed coordinate presentation of one actual named patch. Only
primitive columns, projection, masks and guards carry smoothness. The
pointwise linear equivalence identifies the original selected menu. -/
structure SelectedLabelGeometry (G : SpatialGaussianFamily A L) (a : L) where
  dim : ℕ
  count : ℕ
  count_pos : 0 < count
  label : Fin count
  domain : Set X
  openDomain : IsOpen domain
  contains : «D».domain ⊆ domain
  columns : X → Fin count → E dim
  read : X → Cov →L[ℝ] E dim
  mask : X → ℝ
  guard : X → ℝ
  smoothColumns : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ columns z j) domain
  smoothRead : ContDiffOn ℝ ∞ read domain
  smoothMask : ContDiffOn ℝ ∞ mask domain
  smoothGuard : ContDiffOn ℝ ∞ guard domain
  signed : ∀ z ∈ domain, ∀ u : E dim, u ≠ 0 → ∃ j, 0 < inner ℝ (columns z j) u
  enumeration : ∀ z : «D».domain, Fin count ≃ Fin (G.namedMeanMenu a z).count
  coordinates : ∀ z : «D».domain, E (G.namedMeanMenu a z).dim ≃L[ℝ] E dim
  named : ∀ z : «D».domain, enumeration z label = (G.labels z a).2
  sameColumns : ∀ z : «D».domain, ∀ j,
    columns z.1 j = coordinates z ((G.namedMeanMenu a z).vector (enumeration z j))
  sameRead : ∀ z : «D».domain, ∀ H : Cov,
    read z.1 H = coordinates z ((G.namedMeanMenu a z).coordinates («D».projectMean z.1 z.2 H))
  sameMask : ∀ z : «D».domain, mask z.1 = (A z).mask (G.labels z a).1
  sameGuard : ∀ z : «D».domain, guard z.1 = (A z).guard (G.labels z a).1
  cutoff : X → ℝ
  smoothCutoff : ContDiff ℝ ∞ cutoff
  supportCutoff : tsupport cutoff ⊆ domain
  plateau : ∀ z ∈ «D».domain, cutoff z = 1

namespace SelectedLabelGeometry

variable {G : SpatialGaussianFamily A L} {a : L} (B : G.SelectedLabelGeometry a)

def offset : X → ℝ := nativeMeanOffset B.columns B.guard B.label

def response : X → Cov →L[ℝ] ℝ := nativeMeanResponse B.columns B.mask B.read B.label

theorem offset_smooth : ContDiffOn ℝ ∞ B.offset B.domain := by
  letI : Nonempty (Fin B.count) := ⟨B.label⟩
  exact nativeMeanOffset_smoothOn B.domain B.openDomain B.columns B.guard B.smoothColumns
    B.smoothGuard B.signed B.label

theorem response_smooth : ContDiffOn ℝ ∞ B.response B.domain :=
  nativeMeanResponse_smoothOn B.domain B.openDomain B.columns B.mask B.read B.smoothColumns
    B.smoothMask B.smoothRead B.signed B.label

theorem weight_same (z : «D».domain) :
    Real.exp (inner ℝ (B.columns z.1 B.label) (matrixExponentialMomentInverse (B.columns z.1) 0)) =
      (G.namedMeanMenu a z).positiveWeight (G.labels z a).2 := by
  let Q := G.namedMeanMenu a z
  let frame := Q.coordinates.trans (B.coordinates z)
  have eq : (fun j ↦ frame («D».projectMean z.1 z.2 (Q.column (B.enumeration z j)))) =
      B.columns z.1 := funext fun j ↦ (B.sameColumns z j).symm
  have signed : Q.Signed := (A z).signed (G.labels z a).1
  have h := Q.intensity_eq_in_coordinates signed (B.enumeration z) frame 1 0 0 B.label
  dsimp only at h
  rw [eq, show frame («D».projectMean z.1 z.2 (Q.column (B.enumeration z B.label))) =
    B.columns z.1 B.label from congrFun eq B.label, B.named] at h
  simpa only [PhysicalMeanMenu.intensity,one_mul,zero_pow (by decide : (2:ℕ)≠0),
    zero_mul,add_zero] using h.symm

theorem coefficient_same (z : «D».domain) (H : Cov) :
    inner ℝ (B.columns z.1 B.label)
      ((matrixExponentialHessian (B.columns z.1) 0).inverse (B.read z.1 H)) =
    (G.namedMeanMenu a z).gramCoefficient
      ((G.namedMeanMenu a z).coordinates («D».projectMean z.1 z.2 H)) (G.labels z a).2 := by
  let Q := G.namedMeanMenu a z
  let frame := Q.coordinates.trans (B.coordinates z)
  have eq : (fun j ↦ frame («D».projectMean z.1 z.2 (Q.column (B.enumeration z j)))) =
      B.columns z.1 := funext fun j ↦ (B.sameColumns z j).symm
  have read : frame («D».projectMean z.1 z.2 H) = B.read z.1 H := (B.sameRead z H).symm
  have signed : Q.Signed := (A z).signed (G.labels z a).1
  have h := Q.intensity_eq_in_coordinates signed (B.enumeration z) frame 0 1 H B.label
  dsimp only at h
  rw [eq, read, show frame («D».projectMean z.1 z.2 (Q.column (B.enumeration z B.label))) =
    B.columns z.1 B.label from congrFun eq B.label, B.named] at h
  simpa only [PhysicalMeanMenu.intensity,zero_mul,one_pow,one_mul,zero_add,
    PhysicalMeanMenu.gramCoefficient] using h.symm

/-- The literal original selected coefficient is affine in the future
target and the broad positive intensity. No solved scalar is an input. -/
theorem selected_same (z : «D».domain) (q : ℕ) (C : ℝ) (H : Cov) :
    (A z).selected q C H (G.labels z a).1 (G.labels z a).2 =
      (if q=0 then C else 0)*B.offset z.1 + B.response z.1 H := by
  have hw := B.weight_same z
  have hc := B.coefficient_same z H
  change (if q=0 then C*(A z).guard (G.labels z a).1^2 else 0) *
      (G.namedMeanMenu a z).positiveWeight (G.labels z a).2 +
      ((A z).mask (G.labels z a).1)^2 *
        (G.namedMeanMenu a z).gramCoefficient
          ((G.namedMeanMenu a z).coordinates («D».projectMean z.1 z.2 H)) (G.labels z a).2 = _
  rw [show B.offset z.1 = (B.guard z.1)^2 *
      Real.exp (inner ℝ (B.columns z.1 B.label) (matrixExponentialMomentInverse (B.columns z.1) 0)) from rfl,
    show B.response z.1 H = (B.mask z.1)^2 *
      inner ℝ (B.columns z.1 B.label)
        ((matrixExponentialHessian (B.columns z.1) 0).inverse (B.read z.1 H)) from rfl,
    hw,hc,B.sameGuard,B.sameMask]
  split_ifs <;> ring

def extendedOffset : X → ℝ := fun x ↦ B.cutoff x * B.offset x

def extendedResponse : X → Cov →L[ℝ] ℝ := fun x ↦ B.cutoff x • B.response x

theorem extendedOffset_smooth : ContDiff ℝ ∞ B.extendedOffset :=
  ground_cut_extension B.domain B.openDomain B.offset B.offset_smooth B.cutoff
    B.smoothCutoff B.supportCutoff

theorem extendedResponse_smooth : ContDiff ℝ ∞ B.extendedResponse :=
  ground_cut_extension B.domain B.openDomain B.response B.response_smooth B.cutoff
    B.smoothCutoff B.supportCutoff

theorem extendedOffset_same (z : «D».domain) :
    B.extendedOffset z.1 = (A z).selected 0 1 (0:Cov) (G.labels z a).1 (G.labels z a).2 := by
  rw [B.selected_same]
  simp only [extendedOffset,B.plateau z.1 z.2,ite_true,one_mul,map_zero,add_zero]

theorem extendedResponse_same (z : «D».domain) (H : Cov) :
    B.extendedResponse z.1 H = (A z).selected 1 0 H (G.labels z a).1 (G.labels z a).2 := by
  rw [B.selected_same]
  simp only [extendedResponse,B.plateau z.1 z.2,one_smul,
    Nat.one_ne_zero,ite_false,zero_mul,zero_add]

def extendedSelected (q : ℕ) (C : ℝ) (H : X → Cov) : X → ℝ :=
  fun z ↦ (if q=0 then C else 0)*B.extendedOffset z + B.extendedResponse z (H z)

theorem extendedSelected_smooth (q : ℕ) (C : ℝ) (H : X → Cov) (sH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (B.extendedSelected q C H) :=
  (contDiff_const.mul B.extendedOffset_smooth).add (B.extendedResponse_smooth.clm_apply sH)

theorem extendedSelected_same (q : ℕ) (C : ℝ) (H : X → Cov) (z : «D».domain) :
    B.extendedSelected q C H z.1 =
      (A z).selected q C (H z.1) (G.labels z a).1 (G.labels z a).2 := by
  rw [B.selected_same]
  simp only [extendedSelected,extendedOffset,extendedResponse,B.plateau z.1 z.2,one_mul,one_smul]

end SelectedLabelGeometry

end SpatialGaussianFamily

end NamedGeometry

section OriginalDensity

variable {n k : ℕ} {M P I : Type*} {S : Type}
  [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) I n M
local notation "Par" => P × (ℝ × X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) I n M} {i : I} {σ : ℝ} {F : M → (E (criticalDim n))}
  {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {L : Type*} [Fintype L]

namespace SpatialGaussianFamily

def unitIntensity : MeanIntensityField A := fun _ _ _ ↦ 1

namespace Coefficients

variable {G : SpatialGaussianFamily A L} {a : L}

/-- Only the signed scalar density is changed. This operation leaves
the actual mark and its original source placement literally untouched. -/
def of_unit (E₁ : G.Coefficients a unitIntensity) (t : MeanIntensityField A)
    (f : X → ℝ) (sf : ContDiff ℝ ∞ f)
    (same : ∀ z : «D».domain, f z.1 = t z (G.labels z a).1 (G.labels z a).2) :
    G.Coefficients a t where
  buffer := E₁.buffer
  openBuffer := E₁.openBuffer
  centers := E₁.centers
  inside := E₁.inside
  placed := E₁.placed
  raw := E₁.raw
  smooth := E₁.smooth
  marks := E₁.marks
  density p := f p.2.2 * E₁.density p
  smoothDensity := (sf.comp (contDiff_snd.comp contDiff_snd)).mul E₁.smoothDensity
  certified z hz θ := by
    rw [E₁.certified z hz θ,same ⟨z.2,E₁.inside z hz⟩]
    simp only [unitIntensity,one_mul]
    ring
  compactCenters := E₁.compactCenters
  compact := E₁.compact
  contains := E₁.contains
  definite := E₁.definite

theorem of_unit_raw (E₁ : G.Coefficients a unitIntensity) (t : MeanIntensityField A)
    (f : X → ℝ) (sf : ContDiff ℝ ∞ f)
    (same : ∀ z : «D».domain, f z.1 = t z (G.labels z a).1 (G.labels z a).2) :
    (E₁.of_unit t f sf same).raw = E₁.raw := rfl

theorem of_unit_density (E₁ : G.Coefficients a unitIntensity) (t : MeanIntensityField A)
    (f : X → ℝ) (sf : ContDiff ℝ ∞ f)
    (same : ∀ z : «D».domain, f z.1 = t z (G.labels z a).1 (G.labels z a).2) (p : Par) :
    (E₁.of_unit t f sf same).density p = f p.2.2 * E₁.density p := rfl

end Coefficients

variable (G : SpatialGaussianFamily A L)

def selectedOffsetCoefficients (unit : ∀ a : L, G.Coefficients a unitIntensity)
    (geometry : ∀ a : L, G.SelectedLabelGeometry a) (a : L) :
    G.Coefficients a (fun z ↦ (A z).selected 0 1 (0:Cov)) :=
  (unit a).of_unit _ (geometry a).extendedOffset (geometry a).extendedOffset_smooth
    (geometry a).extendedOffset_same

def selectedResponseCoefficients (unit : ∀ a : L, G.Coefficients a unitIntensity)
    (geometry : ∀ a : L, G.SelectedLabelGeometry a) (H : Cov) (a : L) :
    G.Coefficients a (fun z ↦ (A z).selected 1 0 H) :=
  (unit a).of_unit _ (fun x ↦ (geometry a).extendedResponse x H)
    ((geometry a).extendedResponse_smooth.clm_apply contDiff_const)
    (fun z ↦ (geometry a).extendedResponse_same z H)

/-- A target field may be signed or vanish. The actual coefficient is
constructed without taking a square root of its intensity. -/
def selectedCoefficients (unit : ∀ a : L, G.Coefficients a unitIntensity)
    (geometry : ∀ a : L, G.SelectedLabelGeometry a) (q : ℕ) (C : ℝ)
    (H : X → Cov) (sH : ContDiff ℝ ∞ H) (a : L) :
    G.Coefficients a (fun z ↦ (A z).selected q C (H z.1)) :=
  (unit a).of_unit _ ((geometry a).extendedSelected q C H)
    ((geometry a).extendedSelected_smooth q C H sH)
    ((geometry a).extendedSelected_same q C H)

theorem selectedCoefficients_same_mark
    (unit : ∀ a : L, G.Coefficients a unitIntensity)
    (geometry : ∀ a : L, G.SelectedLabelGeometry a) (q : ℕ) (C : ℝ)
    (H : X → Cov) (sH : ContDiff ℝ ∞ H) (a : L) :
    (G.selectedCoefficients unit geometry q C H sH a).raw = (unit a).raw ∧
    (G.selectedCoefficients unit geometry q C H sH a).buffer = (unit a).buffer ∧
    (G.selectedCoefficients unit geometry q C H sH a).compactCenters = (unit a).compactCenters :=
  ⟨rfl,rfl,rfl⟩

/-- The two zero-order geometry prices are purchased from one original
unit table. The actual offset and all fixed basis tests are constructed
here; neither their regularity nor their native integral budget is an
external hypothesis. The resulting constants precede every observation
width, future target tensor and broad amplitude. -/
theorem exists_zeroMean_geometry_prices_of_unit
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (unit : ∀ a : L, G.Coefficients a unitIntensity)
    (geometry : ∀ a : L, G.SelectedLabelGeometry a)
    {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ Cov) (N : ℕ) :
    ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
      ∀ v : {r : ℝ // 0<r}, (v:ℝ) ≤ 1 →
        ForcingJet N v «D».domain «D».domain («D».zeroMeanOffset A) C₀ ∧
        ForcingJet N v «D».domain «D».domain («D».zeroMeanResponse A) Cᵤ := by
  exact G.exists_zeroMean_geometry_prices_of_finite_tests pol b
    (G.selectedOffsetCoefficients unit geometry)
    (fun j ↦ G.selectedResponseCoefficients unit geometry (b j)) N

end SpatialGaussianFamily
end OriginalDensity

end CriticalEmbedding.Endpoint
