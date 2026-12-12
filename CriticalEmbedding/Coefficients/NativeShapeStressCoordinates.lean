import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import CriticalEmbedding.NewBatch07.Sublevel.UniformRadialSublevel
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Operator.Prod
import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import Mathlib.Analysis.Normed.Module.HahnBanach
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.NativeFullShapePencilReadings
import CriticalEmbedding.Coefficients.NativeNormalCoefficientVariation
import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames
import CriticalEmbedding.Coefficients.NativeFullPacketSlowPrice
import CriticalEmbedding.SignedPencils.P04.RegisteredLocalWeakFrame
import CriticalEmbedding.Foundations.Phase1.CoordinatePencil
import CriticalEmbedding.SignedPencils.P04.JointShapeSchurOpening
import CriticalEmbedding.NewBatch06.InnerSpectralBracket

/-! Fixed stress coordinates for the complete shape and the smooth
paid-plus-ambient packet throughout the same material chart. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter Topology GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open SignedPencils.P04 Endpoint
open scoped Classical ContDiff BigOperators TensorProduct InnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup _

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))


open Continuation Stress
open GlobalEmbedding.Upgrade Installation Installation.FiniteInstallationFamily
open NewBatch01 NativeStress

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Y" => StressCoordinateModel n

/-- The model tensor represented by an unordered primitive array uses
both ordered products and the original quotient normalization. -/
theorem originalChartTensorEquiv_primitives (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) {c x : M} (hx : x∈(extChartAt IM c).source) (v : Primitives) :
    originalChartTensorEquiv j hx ((originalStressCoordinates b hx).symm v) =
      ∑ i,∑ k,materialStressEntries n v i k • j.symm (symmetricSquareProduct Model (b i) (b k)) := by
  rw [originalStressCoordinates_synthesis,originalStressSynthesis_apply]
  simp only [map_sum,map_smul,originalChartTensorEquiv_product]

/-- This fixed change of domain is used at every variable point. -/
def chartMaterialStressFrame (j : S ≃ₗ[ℝ] SymmetricSquare Model) (b : Basis (Fin n) ℝ Model) (c : M) :
    Y ≃ₗ[ℝ] S :=
  let hc := mem_extChartAt_source (I := IM) c
  (originalStressFrame b c c hc).toLinearEquiv.trans (originalChartTensorEquiv j hc)

/-- The coordinate change between P04's tensor and the original slow
packet is constant across the chart, including every fast direction. -/
theorem chartMaterialStressFrame_original (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) {c x : M} (hx : x∈(extChartAt IM c).source) (Q : Y) :
    originalChartTensorEquiv j hx (originalStressFrame b c x hx Q)=chartMaterialStressFrame j b c Q := by
  let hc := mem_extChartAt_source (I := IM) c
  let p := modelPrimitiveCoordinates (I := IM) b c Q
  have identify {z : M} (hz : z∈(extChartAt IM c).source) :
      (originalStressCoordinates b hz).symm p=originalStressFrame b c z hz Q := by
    change (originalStressCoordinates b hz).symm (modelPrimitiveCoordinates (I := IM) b c Q)=_
    rw [modelPrimitiveCoordinates_original b hz,(originalStressCoordinates b hz).symm_apply_apply]
  change originalChartTensorEquiv j hx (originalStressFrame b c x hx Q)=
    originalChartTensorEquiv j hc (originalStressFrame b c c hc Q)
  rw [←identify hx,←identify hc,originalChartTensorEquiv_primitives,originalChartTensorEquiv_primitives]

theorem chartMaterialStressFrame_inverse (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) {c x : M} (hx : x∈(extChartAt IM c).source) (T : S) :
    (originalChartTensorEquiv j hx).symm T =
      originalStressFrame b c x hx ((chartMaterialStressFrame j b c).symm T) := by
  apply (originalChartTensorEquiv j hx).injective
  rw [LinearEquiv.apply_symm_apply,chartMaterialStressFrame_original,LinearEquiv.apply_symm_apply]

section Output
variable {N m h r : ℕ}
local notation "Obs" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)

/-- Read the named terminal output on the paid and ambient operators
through the true reference-normal projection. This map is only used at
the marked point. -/
def completeObservationMap (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    Obs →L[ℝ] CriticalEmbedding.E h :=
  let paid := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  (EuclideanSpace.equiv (Fin h) ℝ).symm.toContinuousLinearMap.comp
    (packetStratumRows names b paid weak).toContinuousLinearMap

/-- Evaluate the full normal map on a value of the actual packet;
the orthogonal normal extension fixes this value exactly. -/
theorem completeObservationMap_on_packet {T : Type*} [AddCommGroup T] [Module ℝ T]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : T →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : T →ₗ[ℝ] W) (t : T) :
    completeObservationMap names W b ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G t),(R t).val)=
      (EuclideanSpace.equiv (Fin h) ℝ).symm (packetStratumRows names b G R t) := by
  let value : Obs := ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G t),(R t).val)
  let pay := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  have samePaid : pay value = G t := (EuclideanSpace.equiv (Fin (m+1)) ℝ).apply_symm_apply _
  have sameWeak : weak value = R t := W.orthogonalProjectionOnto_mem_subspace_eq_self (R t)
  apply congrArg (EuclideanSpace.equiv (Fin h) ℝ).symm
  change (packetStratumRows names b pay weak) value=packetStratumRows names b G R t
  funext i
  obtain ⟨k,rfl⟩ := names.symm.surjective i
  rcases k with k | (⟨⟩ | k) <;>
    simp only [packetStratumRows,LinearMap.pi_apply,LinearMap.comp_apply,names.apply_symm_apply,
      LinearMap.proj_apply,samePaid,sameWeak]

/-- The linear reader of any central output measures both components
of the actual packet. Its central value is independent of how the
complete normal frame is extended off the marked point. -/
theorem completeObservationMap_row (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (e : Fin h → ℝ) (z : Obs) :
    chartOutputCovector e (completeObservationMap names W b z) =
      paidNormalCovector names e ((EuclideanSpace.equiv (Fin (m+1)) ℝ) z.1)+
      weakNormalCovector names b e (W.orthogonalProjectionOnto z.2) := by
  let pay := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  rw [chartOutputCovector_apply]
  exact completeNormalCoefficient_split names b pay weak e z

/-- Fixed ordering of the paid coordinates and the coordinates in the
reference normal plane. The coefficient space stays fixed as the plane varies. -/
private def observationAssembly (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) :
    (CriticalEmbedding.E (m+1) × CriticalEmbedding.E r) →L[ℝ] CriticalEmbedding.E h :=
  let pay := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E r))
  (EuclideanSpace.equiv (Fin h) ℝ).symm.toContinuousLinearMap.comp
    (packetStratumRows names (LinearIsometryEquiv.refl ℝ (CriticalEmbedding.E r)) pay
      (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E r))).toContinuousLinearMap

/-- Extend an actual inverse chart from a closed material ball to a smooth
base map on the full parameter space. The extension evaluates the same chart
at every point and agrees on the entire smaller ball. -/
theorem exists_smooth_inverse_chart_on_ball {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (center : M) (point : A → Model) (hpoint : ContDiff ℝ ∞ point)
    (z : Model) (r R : ℝ) (positive : 0<r) (margin : r<R)
    (inside : Metric.ball z R ⊆ (extChartAt IM center).target) :
    ∃ base : A → M, ContMDiff 𝓘(ℝ,A) IM ∞ base ∧
      ∀ a,point a ∈ Metric.closedBall z r → base a = (extChartAt IM center).symm (point a) := by
  let cut : ContDiffBump z := ⟨r,R,positive,margin⟩
  let retract := fun w : Model => z + (cut w) • (w-z)
  have smooth : ContDiff ℝ ∞ retract := contDiff_const.add (cut.contDiff.smul (contDiff_id.sub contDiff_const))
  have safe (w : Model) : retract w ∈ Metric.ball z R := by
    by_cases hw : dist w z<R
    · apply Metric.mem_ball.mpr
      have positiveCut : 0≤cut w := cut.nonneg
      rw [dist_eq_norm]
      change ‖z + cut w • (w-z) - z‖ < R
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg positiveCut]
      have small : cut w * ‖w-z‖ ≤ 1 * ‖w-z‖ :=
        mul_le_mul_of_nonneg_right cut.le_one (norm_nonneg _)
      rw [one_mul] at small
      exact small.trans_lt (by simpa only [dist_eq_norm] using hw)
    · have zero := cut.zero_of_le_dist (show cut.rOut≤dist w z from le_of_not_gt hw)
      change z + cut w • (w-z) ∈ Metric.ball z R
      rw [zero,zero_smul,add_zero]
      exact Metric.mem_ball_self (positive.trans margin)
  let F := retract ∘ point
  refine ⟨(extChartAt IM center).symm ∘ F,?_,?_⟩
  · exact (contMDiffOn_extChartAt_symm (I:=IM) (n:=∞) center).comp_contMDiff
      (smooth.comp hpoint).contMDiff (fun a => inside (safe (point a)))
  · intro a ha
    have eq : cut (point a) = 1 := cut.one_of_mem_closedBall ha
    have fixed : F a = point a := by
      change z + cut (point a) • (point a-z) = point a
      rw [eq,one_smul]
      abel
    exact congrArg (extChartAt IM center).symm fixed

/-- A compact set of marked model points selects finitely many true inverse
chart extensions. Every mark is in a compact core, and each extension agrees
with the actual material point on an open neighborhood of its core. -/
theorem finite_inverse_chart_core_extensions {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (center : M) (point : A → Model) (smooth : ContDiff ℝ ∞ point)
    (B : Set A) (compact : IsCompact B) (inside : MapsTo point B (extChartAt IM center).target) :
    ∃ J : Finset B, ∃ K : J → Set A, ∃ domain : J → Set A, ∃ base : J → A → M,
      (∀ a∈B,∃ i,a∈K i) ∧ ∀ i,IsCompact (K i) ∧ K i ⊆ B ∧ K i ⊆ domain i ∧
        IsOpen (domain i) ∧ ContMDiff 𝓘(ℝ,A) IM ∞ (base i) ∧
        ∀ a∈domain i,base i a = (extChartAt IM center).symm (point a) := by
  classical
  letI : CompactSpace B := isCompact_iff_compactSpace.mp compact
  have neighborhoods (x : B) := (isOpen_extChartAt_target (I:=IM) center).mem_nhds (inside x.property)
  choose R hR ball using fun x : B => Metric.mem_nhds_iff.mp (neighborhoods x)
  let U (x : B) := {a : B | dist (point (a:A)) (point (x:A)) < R x/4}
  have opened (x : B) : IsOpen (U x) :=
    isOpen_lt ((smooth.continuous.comp continuous_subtype_val).dist continuous_const) continuous_const
  have cover : (univ : Set B) ⊆ ⋃ x,U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,by simpa [U] using (by linarith only [hR x] : 0 < R x/4)⟩
  obtain ⟨J,spans⟩ := isCompact_univ.elim_finite_subcover U opened cover
  let K := fun i : J => B ∩ {a : A | dist (point a) (point (i.val:A)) ≤ R i.val/4}
  let domain := fun i : J => {a : A | dist (point a) (point (i.val:A)) < R i.val/2}
  choose base hbase agrees using fun i : J =>
    exists_smooth_inverse_chart_on_ball center point smooth (point (i.val:A))
      (R i.val/2) (R i.val) (half_pos (hR i.val)) (half_lt_self (hR i.val)) (ball i.val)
  refine ⟨J,K,domain,base,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx⟩ := mem_iUnion.mp (spans (mem_univ (⟨a,ha⟩ : B)))
    obtain ⟨mem,hit⟩ := mem_iUnion.mp hx
    change dist (point a) (point (x:A)) < R x/4 at hit
    refine ⟨⟨x,mem⟩,ha,?_⟩
    change dist (point a) (point (x:A)) ≤ R x/4
    exact hit.le
  · intro i
    have cont : Continuous (fun a : A => dist (point a) (point (i.val:A))) :=
      smooth.continuous.dist continuous_const
    refine ⟨compact.inter_right (isClosed_le cont continuous_const),inter_subset_left,?_,
      isOpen_lt cont continuous_const,hbase i,?_⟩
    · intro a ha
      change dist (point a) (point (i.val:A)) < R i.val/2
      exact lt_of_le_of_lt ha.2 (by linarith only [hR i.val])
    · intro a ha
      exact agrees i a (Metric.mem_closedBall.mpr (le_of_lt ha))

private theorem packet_weak_slot {V U : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] U)
    (paid : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (weak : V →ₗ[ℝ] U) (z : V) (i : Fin r) :
    packetStratumRows names b paid weak z (names.symm (.inr (.inr i))) =
      b.symm (weak z) i := by
  simp only [packetStratumRows,LinearMap.pi_apply,names.apply_symm_apply]
  have h := b.inner_map_map ((EuclideanSpace.basisFun (Fin r) ℝ) i) (b.symm (weak z))
  rw [b.apply_symm_apply,EuclideanSpace.basisFun_inner] at h
  exact h

private theorem completeObservationMap_weak_slot (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (z : Obs) (i : Fin r) :
    completeObservationMap names W b z (names.symm (.inr (.inr i))) =
      b.symm (W.orthogonalProjectionOnto z.2) i := by
  let paid := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  exact packet_weak_slot names b paid weak z i

/-- The varying normal projection and inverse normal frame occur together as
the adjoint of the embedded orthonormal frame. -/
theorem completeObservationMap_adjoint (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    completeObservationMap names W b =
      (observationAssembly names).comp ((ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.adjoint (W.subtypeL.comp (b : CriticalEmbedding.E r →L[ℝ] W))).comp
          (ContinuousLinearMap.snd ℝ _ _))) := by
  rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro z
  apply (EuclideanSpace.equiv (Fin h) ℝ).injective
  funext i
  obtain ⟨k,rfl⟩ := names.symm.surjective i
  rcases k with k | (⟨⟩ | k)
  · simp [completeObservationMap,observationAssembly,packetStratumRows,names.apply_symm_apply]
  · simp [completeObservationMap,observationAssembly,packetStratumRows,names.apply_symm_apply]
  · let paid := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
      (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E r))
    exact (completeObservationMap_weak_slot names W b z k).trans
      (packet_weak_slot names (LinearIsometryEquiv.refl ℝ (CriticalEmbedding.E r)) paid
        (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E r))
        (z.1,b.symm (W.orthogonalProjectionOnto z.2)) k).symm

private abbrev paidNormalPair (m r : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin m ⊕ Unit) × CriticalEmbedding.E r)

private def readNamedOutput (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) :
    CriticalEmbedding.E h ≃ₗᵢ[ℝ] paidNormalPair m r :=
  let indices := names.trans (Equiv.sumAssoc (Fin m) Unit (Fin r)).symm
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ indices).trans
    (PiLp.sumPiLpEquivProdLpPiLp (p:=2) (𝕜:=ℝ) (α:=fun _ : (Fin m ⊕ Unit) ⊕ Fin r => ℝ))

/-- Changing the normal coordinates and the order of the same complete list
acts by a Euclidean isometry on the entire physical output. -/
def completeObservationOutputEquiv
    (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (oldB newB : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    CriticalEmbedding.E h ≃ₗᵢ[ℝ] CriticalEmbedding.E h :=
  ((readNamedOutput oldNames).trans
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
      (oldB.trans newB.symm))).trans (readNamedOutput newNames).symm

/-- The Hilbert vector of the named weak entries of a full output. -/
def namedWeakHilbert (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (v : CriticalEmbedding.E h) : CriticalEmbedding.E r :=
  (readNamedOutput names v).snd

theorem namedWeakHilbert_apply (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (v : CriticalEmbedding.E h) (i : Fin r) :
    namedWeakHilbert names v i = v (names.symm (.inr (.inr i))) := rfl

theorem namedWeakHilbert_norm_le (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (v : CriticalEmbedding.E h) : ‖namedWeakHilbert names v‖ ≤ ‖v‖ := by
  calc
    _ ≤ ‖readNamedOutput names v‖ := WithLp.norm_snd_le (α:=EuclideanSpace ℝ (Fin m ⊕ Unit)) _
    _ = _ := (readNamedOutput names).norm_map v

/-- The change of the complete observation sends the weak Hilbert vector
through exactly the orthogonal change between the two bases of the same
reference normal space. -/
theorem completeObservationOutputEquiv_weak (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (oldB newB : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (v : CriticalEmbedding.E h) :
    namedWeakHilbert newNames (completeObservationOutputEquiv oldNames newNames W oldB newB v) =
      newB.symm (oldB (namedWeakHilbert oldNames v)) := by
  let change := LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m ⊕ Unit)))
    (oldB.trans newB.symm)
  change (readNamedOutput newNames ((readNamedOutput newNames).symm (change (readNamedOutput oldNames v)))).snd = _
  rw [LinearIsometryEquiv.apply_symm_apply] <;> rfl

private theorem observation_riesz_pullback
    (T : CriticalEmbedding.E h ≃ₗᵢ[ℝ] CriticalEmbedding.E h) (cov : StrongDual ℝ (CriticalEmbedding.E h)) :
    (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        (cov.comp T.toContinuousLinearEquiv.toContinuousLinearMap) =
      T.symm ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm cov) := by
  let riesz := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)
  let vec := riesz.symm cov
  apply riesz.injective
  apply ContinuousLinearMap.ext
  intro v
  change inner ℝ (riesz.symm (cov.comp T.toContinuousLinearEquiv.toContinuousLinearMap)) v =
    inner ℝ (T.symm vec) v
  let pull : StrongDual ℝ (CriticalEmbedding.E h) := cov.comp T.toContinuousLinearEquiv.toContinuousLinearMap
  calc
    inner ℝ (riesz.symm pull) v = pull v := InnerProductSpace.toDual_symm_apply
    _ = cov (T v) := rfl
    _ = inner ℝ vec (T v) := (InnerProductSpace.toDual_symm_apply).symm
    _ = _ := by simpa only [T.apply_symm_apply] using (T.inner_map_map (T.symm vec) v)

/-- The dual action of the actual output equivalence preserves the full
Euclidean norm of the weak coefficients, including rectangular zero blocks. -/
theorem completeObservationOutputEquiv_weak_dual_norm (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (oldB newB : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (cov : StrongDual ℝ (CriticalEmbedding.E h)) :
    let T := completeObservationOutputEquiv oldNames newNames W oldB newB
    let riesz := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)
    ‖namedWeakHilbert oldNames (riesz.symm (cov.comp T.toContinuousLinearEquiv.toContinuousLinearMap))‖ =
      ‖namedWeakHilbert newNames (riesz.symm cov)‖ := by
  intro T riesz
  have transport : riesz.symm (cov.comp T.toContinuousLinearEquiv.toContinuousLinearMap) =
      T.symm (riesz.symm cov) := observation_riesz_pullback T cov
  rw [transport]
  have coords := completeObservationOutputEquiv_weak oldNames newNames W oldB newB (T.symm (riesz.symm cov))
  change namedWeakHilbert newNames (T (T.symm (riesz.symm cov))) =
    newB.symm (oldB (namedWeakHilbert oldNames (T.symm (riesz.symm cov)))) at coords
  rw [T.apply_symm_apply] at coords
  rw [coords,newB.symm.norm_map,oldB.norm_map]

theorem namedWeakHilbert_dual_coordinate (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (cov : StrongDual ℝ (CriticalEmbedding.E h)) (i : Fin r) :
    cov ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))) =
      namedWeakHilbert names ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm cov) i := by
  rw [namedWeakHilbert_apply]
  let vec := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm cov
  let slot := names.symm (.inr (.inr i))
  change cov ((EuclideanSpace.basisFun (Fin h) ℝ) slot) = vec slot
  calc
    _ = inner ℝ vec ((EuclideanSpace.basisFun (Fin h) ℝ) slot) := (InnerProductSpace.toDual_symm_apply).symm
    _ = _ := EuclideanSpace.inner_basisFun_real (Fin h) vec slot

/-- A weak covector read in the original output frame is bounded by any
late vector with the same entries on the named late weak slots as its Riesz
representative. In particular the late vector may be its projection onto
the unattenuated terminal coordinates. -/
theorem completeObservationOutputEquiv_weak_read_bound (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (oldB newB : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (cov : StrongDual ℝ (CriticalEmbedding.E h)) (z : CriticalEmbedding.E h)
    (agrees : ∀ i : Fin r,z (newNames.symm (.inr (.inr i))) =
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm cov) (newNames.symm (.inr (.inr i)))) :
    let T := (completeObservationOutputEquiv oldNames newNames W oldB newB).toContinuousLinearEquiv.toContinuousLinearMap
    ‖fun i : Fin r => (cov.comp T) ((EuclideanSpace.basisFun (Fin h) ℝ) (oldNames.symm (.inr (.inr i))))‖ ≤ ‖z‖ := by
  intro T
  let riesz := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)
  have same : namedWeakHilbert newNames z = namedWeakHilbert newNames (riesz.symm cov) := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    funext i
    exact agrees i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro i
  change ‖(cov.comp T) ((EuclideanSpace.basisFun (Fin h) ℝ) (oldNames.symm (.inr (.inr i))))‖ ≤ ‖z‖
  rw [namedWeakHilbert_dual_coordinate oldNames (cov.comp T) i]
  calc
    _ ≤ ‖namedWeakHilbert oldNames (riesz.symm (cov.comp T))‖ := PiLp.norm_apply_le _ i
    _ = ‖namedWeakHilbert newNames (riesz.symm cov)‖ :=
      completeObservationOutputEquiv_weak_dual_norm oldNames newNames W oldB newB cov
    _ ≤ ‖z‖ := by rw [← same]; exact namedWeakHilbert_norm_le newNames z

private theorem completeObservation_normal_coordinates
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (W : Submodule ℝ (CriticalEmbedding.E N))
    (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (z : Obs) :
    ((readNamedOutput names) (completeObservationMap names W b z)).snd =
      b.symm (W.orthogonalProjectionOnto z.2) := by
  apply (EuclideanSpace.equiv (Fin r) ℝ).injective
  funext i
  exact completeObservationMap_weak_slot names W b z i

private theorem completeObservation_paid_coordinates
    (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (oldB newB : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (z : Obs) : ((readNamedOutput oldNames) (completeObservationMap oldNames W oldB z)).fst =
      ((readNamedOutput newNames) (completeObservationMap newNames W newB z)).fst := by
  apply (EuclideanSpace.equiv (Fin m ⊕ Unit) ℝ).injective
  funext i
  rcases i with i | ⟨⟩
  · change completeObservationMap oldNames W oldB z (oldNames.symm (.inl i)) =
      completeObservationMap newNames W newB z (newNames.symm (.inl i))
    simp [completeObservationMap,packetStratumRows]
  · change completeObservationMap oldNames W oldB z (oldNames.symm (.inr (.inl ()))) =
      completeObservationMap newNames W newB z (newNames.symm (.inr (.inl ())))
    simp [completeObservationMap,packetStratumRows]

theorem completeObservationMap_output_change
    (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (oldB newB : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    (completeObservationOutputEquiv oldNames newNames W oldB newB).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (completeObservationMap oldNames W oldB) = completeObservationMap newNames W newB := by
  apply ContinuousLinearMap.ext
  intro z
  let x := readNamedOutput oldNames (completeObservationMap oldNames W oldB z)
  let y := readNamedOutput newNames (completeObservationMap newNames W newB z)
  apply (readNamedOutput newNames).injective
  change readNamedOutput newNames ((readNamedOutput newNames).symm
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
      (oldB.trans newB.symm) x)) = y
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact completeObservation_paid_coordinates oldNames newNames W oldB newB z
  · change newB.symm (oldB x.snd) = y.snd
    dsimp only [x,y]
    rw [completeObservation_normal_coordinates,completeObservation_normal_coordinates,oldB.apply_symm_apply]

/-- The same isometry acts on the full shape and on the complete frozen-angle
jet of the same packet. No derivative of a normal frame is taken here. -/
theorem completeObservation_output_pair {K V : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (oldB newB : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (A : K →L[ℝ] Obs) («D» : V →L[ℝ] K →L[ℝ] Obs) :
    let T := (completeObservationOutputEquiv oldNames newNames W oldB newB).toContinuousLinearEquiv.toContinuousLinearMap
    let old := completeObservationMap oldNames W oldB
    let current := completeObservationMap newNames W newB
    T.comp (old.comp A) = current.comp A ∧
      ((ContinuousLinearMap.compL ℝ K _ _) T).comp (((ContinuousLinearMap.compL ℝ K _ _) old).comp «D») =
        ((ContinuousLinearMap.compL ℝ K _ _) current).comp «D» := by
  have same := completeObservationMap_output_change oldNames newNames W oldB newB
  exact ⟨ContinuousLinearMap.ext fun q => DFunLike.congr_fun same (A q),
    ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun q => DFunLike.congr_fun same («D» v q)⟩

/-- One dimension-only bound for every complete row ordering and every
orthonormal frame on a reference-normal subspace. -/
def completeObservationBound (m r h : ℕ) : ℝ :=
  1+∑ names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r),‖observationAssembly names‖

theorem completeObservationBound_pos (m r h : ℕ) : 0<completeObservationBound m r h := by
  unfold completeObservationBound
  positivity

/-- This version of the price uses only the funded paid and normal
counts. The output cardinal can be supplied with its row order later. -/
def completePacketOutputBound (m r : ℕ) : ℝ := completeObservationBound m r (m+(1+r))

theorem completeObservationBound_eq_output (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) :
    completeObservationBound m r h=completePacketOutputBound m r := by
  have eq : h=m+(1+r) := by simpa using Fintype.card_congr names
  exact congrArg (completeObservationBound m r) eq

theorem completePacketOutputBound_pos (m r : ℕ) : 0<completePacketOutputBound m r :=
  completeObservationBound_pos _ _ _

theorem completeObservationMap_norm_le (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    ‖completeObservationMap names W b‖≤completeObservationBound m r h := by
  have assm : ‖observationAssembly names‖≤completeObservationBound m r h := by
    have le := Finset.single_le_sum (f:=fun k : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r) => ‖observationAssembly k‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ names)
    unfold completeObservationBound
    linarith only [le]
  refine (completeObservationMap names W b).opNorm_le_bound (completeObservationBound_pos _ _ _).le ?_
  intro z
  rw [completeObservationMap_adjoint,ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
    LinearIsometryEquiv.adjoint_eq_symm]
  change ‖observationAssembly names (z.1,b.symm (W.orthogonalProjectionOnto z.2))‖≤_
  have short : ‖(z.1,b.symm (W.orthogonalProjectionOnto z.2))‖≤‖z‖ := by
    rw [Prod.norm_def,max_le_iff,b.symm.norm_map]
    exact ⟨norm_fst_le z,(W.norm_orthogonalProjectionOnto_apply_le z.2).trans (norm_snd_le z)⟩
  exact ((observationAssembly names).le_opNorm _).trans
    (mul_le_mul assm short (norm_nonneg _) (completeObservationBound_pos _ _ _).le)

/-- Every continuous functional on the actual output is represented by
its readings on the named real coordinate vectors. -/
theorem chartOutputCovector_surjective (h : ℕ) :
    Surjective (chartOutputCovector : (Fin h→ℝ)→StrongDual ℝ (CriticalEmbedding.E h)) := by
  classical
  intro g
  let b := EuclideanSpace.basisFun (Fin h) ℝ
  let a := fun i => g (b i)
  refine ⟨a,?_⟩
  have same : (chartOutputCovector a).toLinearMap=g.toLinearMap := by
    apply b.toBasis.ext
    intro k
    change chartOutputCovector a (b k)=g (b k)
    rw [chartOutputCovector_apply]
    simp [a,b,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun same x)

/-- Turn the estimates for all central output rows into a norm estimate on
the original Euclidean output. -/
theorem completeObservation_vector_bound (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (p q : CriticalEmbedding.E h) (price : ℝ) (nonneg : 0≤price)
    (rows : ∀ a : Fin h→ℝ,‖chartOutputCovector a p-chartOutputCovector a q‖≤
      ‖(chartOutputCovector a).comp (completeObservationMap names W b)‖*price) :
    ‖p-q‖≤completeObservationBound m r h*price := by
  obtain ⟨g,hg,select⟩ := exists_dual_vector'' ℝ (p-q)
  obtain ⟨a,eq⟩ := chartOutputCovector_surjective h g
  have row := rows a
  have measured : g (p-q) = ‖p-q‖ := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using select
  rw [eq,←g.map_sub,measured,Real.norm_of_nonneg (norm_nonneg (p-q))] at row
  have bound : ‖g.comp (completeObservationMap names W b)‖≤completeObservationBound m r h := by
    calc
      _ ≤ ‖g‖*‖completeObservationMap names W b‖ := g.opNorm_comp_le _
      _ ≤ 1*completeObservationBound m r h :=
        mul_le_mul hg (completeObservationMap_norm_le names W b) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  exact row.trans (mul_le_mul_of_nonneg_right bound nonneg)

/-- Smoothness of the actual carrier in a fixed source chart follows from
smoothness of the embedded normal frame on that chart. -/
theorem completeObservationMap_differentiableAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (W : X → Submodule ℝ (CriticalEmbedding.E N))
    (b : ∀ x,CriticalEmbedding.E r ≃ₗᵢ[ℝ] W x) (x : X)
    (hb : DifferentiableAt ℝ (fun z => (W z).subtypeL.comp
      ((b z) : CriticalEmbedding.E r →L[ℝ] W z)) x) :
    DifferentiableAt ℝ (fun z => completeObservationMap names (W z) (b z)) x := by
  let adj : (CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E N) →ₗ[ℝ]
      (CriticalEmbedding.E N →L[ℝ] CriticalEmbedding.E r) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun a d => map_add _ a d
      map_smul' := fun t a => by simp }
  have hd := adj.toContinuousLinearMap.differentiableAt.comp x hb
  let first := ContinuousLinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N)
  let second := ContinuousLinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N)
  let assemble := ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=Obs)
    (F:=CriticalEmbedding.E (m+1)) (G:=CriticalEmbedding.E r) ℝ
  have right := hd.clm_comp (differentiableAt_const second)
  have both := assemble.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
    ((differentiableAt_const first).prodMk right)
  simp_rw [completeObservationMap_adjoint]
  exact (differentiableAt_const (observationAssembly names)).clm_comp both

/-- On a reference patch where the embedded orthonormal frame is continuous,
the complete **operator** is continuous in operator norm. -/
theorem completeObservationMap_continuousOn {A : Type*} [TopologicalSpace A]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (W : A → Submodule ℝ (CriticalEmbedding.E N))
    (b : ∀ z,CriticalEmbedding.E r ≃ₗᵢ[ℝ] W z) (K : Set A)
    (hb : ContinuousOn (fun z => (W z).subtypeL.comp
      ((b z) : CriticalEmbedding.E r →L[ℝ] W z)) K) :
    ContinuousOn (fun z => completeObservationMap names (W z) (b z)) K := by
  let adj : (CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E N) →ₗ[ℝ]
      (CriticalEmbedding.E N →L[ℝ] CriticalEmbedding.E r) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun a d => map_add _ a d
      map_smul' := fun t a => by simp }
  let first := ContinuousLinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N)
  let second := ContinuousLinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N)
  let assemble := ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=Obs)
    (F:=CriticalEmbedding.E (m+1)) (G:=CriticalEmbedding.E r) ℝ
  let adjoints := fun z => adj ((W z).subtypeL.comp (b z : CriticalEmbedding.E r →L[ℝ] W z))
  have continuousAdj : ContinuousOn adjoints K := adj.toContinuousLinearMap.continuous.comp_continuousOn hb
  have secondRead : ContinuousOn (fun z => (adjoints z).comp second) K :=
    continuousAdj.clm_comp continuousOn_const
  have pair := assemble.toContinuousLinearEquiv.toContinuousLinearMap.continuous.comp_continuousOn
    ((continuousOn_const (s:=K) (c:=first)).prodMk secondRead)
  simp_rw [completeObservationMap_adjoint]
  exact (continuousOn_const (s:=K) (c:=observationAssembly names)).clm_comp pair

/-- Select the finite normal-coordinate cores from the original immersion alone.
Each compact core supports the complete operator on every marked parameter in its
preimage. The immersion's normal planes may vary over the material space. -/
theorem exists_finite_reference_output_cores {A : Type*} [TopologicalSpace A]
    (f : M → CriticalEmbedding.E N) (hf : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞ f)
    (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E N) f x))
    (B : Set A) (compact : IsCompact B) (base : A → M) (continuousBase : Continuous base)
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))) :
    let W := fun x => normalSpace (I:=IM) f x
    ∃ I : Finset M, ∃ K : I → Set A,
      ∃ frame : ∀ (_ : I) (x : M),CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] W x,
        (∀ i,IsCompact (K i) ∧ K i ⊆ B) ∧ (∀ z∈B,∃ i,z∈K i) ∧
        ∀ i,ContinuousOn (fun z => completeObservationMap names (W (base z)) (frame i (base z))) (K i) := by
  classical
  let W := fun x => normalSpace (I:=IM) f x
  let gap := fun a x : M => ‖(W x).starProjection-(W a).starProjection‖
  have cont (a : M) : Continuous (gap a) :=
    ((smooth_immersion_normal_projection (I:=IM) f hf hi).continuous.sub continuous_const).norm
  let U := fun a : M => {x : M | gap a x < (1/2 : ℝ)}
  have cover : (univ : Set M) ⊆ ⋃ a,U a := by
    intro x _
    exact mem_iUnion.mpr ⟨x,by simp [U,gap]⟩
  obtain ⟨I,full⟩ := isCompact_univ.elim_finite_subcover U (fun a => isOpen_lt (cont a) continuous_const) cover
  let K := fun i : I => B ∩ {z | gap i.val (base z) ≤ 1/2}
  choose frame emb hsm identify using fun i : I =>
    (exists_registered_local_weak_frame f hf hi i.val).2.2
  refine ⟨I,K,frame,?_,?_,?_⟩
  · intro i
    exact ⟨compact.inter_right (isClosed_le ((cont i.val).comp continuousBase) continuous_const),inter_subset_left⟩
  · intro z hz
    obtain ⟨a,ha⟩ := mem_iUnion.mp (full (mem_univ (base z)))
    obtain ⟨mem,hit⟩ := mem_iUnion.mp ha
    have small : gap a (base z) < (1/2 : ℝ) := hit
    exact ⟨⟨a,mem⟩,hz,small.le⟩
  · intro i
    apply completeObservationMap_continuousOn names (fun z => W (base z)) (fun z => frame i (base z))
    have into : MapsTo base (K i) {x | gap i.val x < 1} :=
      fun z hz => lt_of_le_of_lt hz.2 (by norm_num : (1/2:ℝ)<1)
    have hcomp := (hsm i).continuousOn.comp continuousBase.continuousOn into
    exact hcomp.congr (fun z hz => (identify i (base z) (into hz)).symm)

/-- Express a nearby frame in the ambient observation space of the fixed
central frame. The paid coordinates are carried identically. -/
def observationReframe (B : CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E N)
    (A : CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E N) : Obs →L[ℝ] Obs :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (B.comp ((ContinuousLinearMap.adjoint A).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- A marked output reader can be kept on the central frame even off its
stress kernel. The identity holds on the entire paid-plus-ambient space. -/
theorem completeObservationMap_reframe (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W₀ W : Submodule ℝ (CriticalEmbedding.E N))
    (b₀ : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W₀) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) :
    completeObservationMap names W b =
      (completeObservationMap names W₀ b₀).comp (observationReframe
        (W₀.subtypeL.comp (b₀ : CriticalEmbedding.E r →L[ℝ] W₀))
        (W.subtypeL.comp (b : CriticalEmbedding.E r →L[ℝ] W))) := by
  rw [completeObservationMap_adjoint names W b,completeObservationMap_adjoint names W₀ b₀]
  have left (v : CriticalEmbedding.E r) :
      ContinuousLinearMap.adjoint (W₀.subtypeL.comp (b₀ : CriticalEmbedding.E r →L[ℝ] W₀))
        ((b₀ v : W₀) : CriticalEmbedding.E N) = v := by
    rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,LinearIsometryEquiv.adjoint_eq_symm]
    change b₀.symm (W₀.orthogonalProjectionOnto ((b₀ v : W₀) : CriticalEmbedding.E N))=v
    rw [W₀.orthogonalProjectionOnto_mem_subspace_eq_self (b₀ v),b₀.symm_apply_apply]
  apply ContinuousLinearMap.ext
  intro z
  apply congrArg (observationAssembly names)
  apply Prod.ext
  · rfl
  · exact (left (ContinuousLinearMap.adjoint
      (W.subtypeL.comp (b : CriticalEmbedding.E r →L[ℝ] W)) z.2)).symm

/-- The material reframe depends smoothly on both embedded bases. -/
theorem observationReframe_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B A : X → CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E N} {x : X}
    (hB : ContDiffAt ℝ ∞ B x) (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun z => observationReframe (m:=m) (B z) (A z)) x := by
  let adj : (CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E N) →ₗ[ℝ]
      (CriticalEmbedding.E N →L[ℝ] CriticalEmbedding.E r) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun v w => map_add _ v w
      map_smul' := fun t v => by simp }
  let fst := ContinuousLinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N)
  let snd := ContinuousLinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N)
  let pack := ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=Obs)
    (F:=CriticalEmbedding.E (m+1)) (G:=CriticalEmbedding.E N) ℝ
  have dr := hB.clm_comp ((adj.toContinuousLinearMap.contDiff.contDiffAt.comp x hA).clm_comp
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : X => snd) x))
  exact pack.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
    ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : X => fst) x).prodMk dr)

/-- One material price bounds the derivative in the moving argument of
every reframe with anchor in the same compact chart. -/
theorem compact_observationReframe_first {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E N) (K : Set X) (compact : IsCompact K)
    (smooth : ∀ x∈K,ContDiffAt ℝ ∞ B x) :
    ∃ L>0,∀ x∈K,DifferentiableAt ℝ (fun z => observationReframe (m:=m) (B x) (B z)) x ∧
      ∀ v : X,‖fderiv ℝ (fun z => observationReframe (m:=m) (B x) (B z)) x v‖≤L*‖v‖ := by
  let joint := fun p : X × X => observationReframe (m:=m) (B p.1) (B p.2)
  have sm (x : X) (hx : x∈K) : ContDiffAt ℝ ∞ joint (x,x) :=
    observationReframe_contDiffAt ((smooth x hx).comp (x,x) contDiffAt_fst)
      ((smooth x hx).comp (x,x) contDiffAt_snd)
  let diag := fun x : X => (x,x)
  have hnorm : ContinuousOn (fun x => ‖fderiv ℝ joint (diag x)‖) K := by
    intro x hx
    have h := (sm x hx).continuousAt_fderiv (by simp)
    have hd : ContinuousAt diag x := continuousAt_id.prodMk continuousAt_id
    have along : ContinuousAt (fun z => fderiv ℝ joint (diag z)) x :=
      ContinuousAt.comp (f := diag) (g := fderiv ℝ joint) (x := x) h hd
    have hn := ContinuousAt.norm (E := (X × X) →L[ℝ] Obs →L[ℝ] Obs) along
    with_unfolding_all exact hn.continuousWithinAt
  obtain ⟨b,hb⟩ := compact.bddAbove_image hnorm
  let L := max 1 b
  refine ⟨L,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx
  let insert := (0 : X →L[ℝ] X).prod (ContinuousLinearMap.id ℝ X)
  have hi : HasFDerivAt (fun z : X => (x,z)) insert x :=
    (hasFDerivAt_const x x).prodMk (hasFDerivAt_id x)
  have hh := ((sm x hx).differentiableAt (by simp)).hasFDerivAt.comp x hi
  refine ⟨hh.differentiableAt,?_⟩
  intro v
  have f : fderiv ℝ (fun z => observationReframe (m:=m) (B x) (B z)) x =
      (fderiv ℝ joint (diag x)).comp insert := hh.fderiv
  rw [f,ContinuousLinearMap.comp_apply]
  have hv : ‖insert v‖=‖v‖ := by simp [insert,Prod.norm_def,norm_nonneg]
  have atx : ‖fderiv ℝ joint (diag x)‖≤L := (hb ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  calc
    _ ≤ ‖fderiv ℝ joint (diag x)‖*‖insert v‖ := (fderiv ℝ joint (diag x)).le_opNorm _
    _ ≤ L*‖v‖ := by rw [hv]; exact mul_le_mul_of_nonneg_right atx (norm_nonneg _)

end Output

section ScaledReader
variable {X₀ S₀ O Y₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [NormedAddCommGroup O] [NormedSpace ℝ O]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]

/-- Moving the output frame contributes the absolute terminal width times
its undilated material derivative. The coefficient norm in both terms is the
same marked paid-plus-ambient reader. -/
theorem scaled_reframe_reading (C : O →L[ℝ] Y₀) (H : X₀ → O →L[ℝ] O)
    (F : X₀ → S₀ →L[ℝ] Y₀) (G : X₀ → S₀ →L[ℝ] O)
    (center y : X₀) (e : ℝ) (nonneg : 0≤e)
    (central : C.comp (H (center+e • y))=C)
    (same : ∀ᶠ z in 𝓝 y,F z=C.comp ((H (center+e • z)).comp (G z)))
    (hd : DifferentiableAt ℝ H (center+e • y)) (hg : DifferentiableAt ℝ G y) :
    ∀ (v : X₀) (Q : S₀) (read : Y₀ →L[ℝ] ℝ) (fast : S₀ →L[ℝ] O),
    ‖read (fderiv ℝ F y v Q)-read (C (fast Q))‖ ≤
      ‖read.comp C‖ * (‖fderiv ℝ G y v-fast‖*‖Q‖ +
        e*‖fderiv ℝ H (center+e • y) v‖*(‖G y‖*‖Q‖)) := by
  let point := fun z : X₀ => center+e • z
  have aff : HasFDerivAt point (e • ContinuousLinearMap.id ℝ X₀) y :=
    ((hasFDerivAt_id y).const_smul e).const_add center
  have h := (hd.hasFDerivAt.comp y aff).clm_comp hg.hasFDerivAt
  let post := ContinuousLinearMap.compL ℝ S₀ O Y₀ C
  have moved := (post.hasFDerivAt.comp y h).congr_of_eventuallyEq same
  have atCenter (w : O) : C (H (point y) w)=C w := DFunLike.congr_fun central w
  intro v Q read fast
  have derivative := congrArg (fun A : X₀ →L[ℝ] S₀ →L[ℝ] Y₀ => A v Q) moved.fderiv
  change fderiv ℝ F y v Q =
    C (H (point y) (fderiv ℝ G y v Q) +
      (fderiv ℝ H (point y) (e • v)) (G y Q)) at derivative
  let err := fderiv ℝ G y v-fast
  let turn := fderiv ℝ H (point y) v
  have scalar : read (fderiv ℝ F y v Q)-read (C (fast Q))=
      (read.comp C) (err Q+e • turn (G y Q)) := by
    rw [derivative]
    simp only [map_add,map_smul,ContinuousLinearMap.smul_apply,atCenter,ContinuousLinearMap.comp_apply,
      err,turn,ContinuousLinearMap.sub_apply,map_sub]
    abel
  rw [scalar]
  apply ((read.comp C).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply add_le_add (err.le_opNorm Q)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nonneg,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ nonneg
  exact (turn.le_opNorm (G y Q)).trans
    (mul_le_mul_of_nonneg_left ((G y).le_opNorm Q) (norm_nonneg _))

end ScaledReader

section ReferenceSampling
open MeasureTheory Measure CriticalEmbedding.NewBatch06
open scoped ContDiff Topology NNReal Matrix.Norms.Elementwise ComplexOrder

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
variable {N m h : ℕ} (f : M → CriticalEmbedding.E N)
local notation "RefNormal" x:arg => normalSpace (I:=IM) f x
local notation "Yout" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)

structure ReferenceOutputRoom (B : Set A) (mat : A → M)
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))) where
  core : Set A
  compact : IsCompact core
  subset : core ⊆ B
  base : A → M
  smooth : ContMDiff 𝓘(ℝ,A) IM ∞ base
  margin : ℝ
  positive : 0<margin
  same : ∀ x∈core,∀ p,dist p x≤margin → base p=mat p
  frame : ∀ x : M,CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal x
  continuousCarrier : ContinuousOn
    (fun z => completeObservationMap names (RefNormal (base z)) (frame (base z))) core

variable {f}

theorem finite_actual_reference_rooms
    (hf : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞ f)
    (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E N) f x))
    (center : M) (point : A → Model) (smooth : ContDiff ℝ ∞ point)
    (B : Set A) (compact : IsCompact B) (inside : MapsTo point B (extChartAt IM center).target)
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))) :
    ∃ J : Finset (ReferenceOutputRoom f B ((extChartAt IM center).symm ∘ point) names),
      ∀ x∈B,∃ i∈J,x∈i.core := by
  classical
  obtain ⟨J,K,O,b,cover,chart⟩ := finite_inverse_chart_core_extensions center point smooth B compact inside
  choose H Hcore frames data using fun i : J =>
    exists_finite_reference_output_cores f hf hi (K i) (chart i).1 (b i) (chart i).2.2.2.2.1.continuous names
  choose δ positive close using fun i : J =>
    (chart i).1.exists_cthickening_subset_open (chart i).2.2.2.1 (chart i).2.2.1
  let mk (ij : (i : J) × H i) :
      ReferenceOutputRoom f B ((extChartAt IM center).symm ∘ point) names :=
    { core := Hcore ij.1 ij.2
      compact := ((data ij.1).1 ij.2).1
      subset := ((data ij.1).1 ij.2).2.trans (chart ij.1).2.1
      base := b ij.1
      smooth := (chart ij.1).2.2.2.2.1
      margin := δ ij.1
      positive := positive ij.1
      same := fun x hx p hp => (chart ij.1).2.2.2.2.2 p (close ij.1
        (Metric.mem_cthickening_of_dist_le p x _ _ (((data ij.1).1 ij.2).2 hx) hp))
      frame := frames ij.1 ij.2
      continuousCarrier := (data ij.1).2.2 ij.2 }
  refine ⟨Finset.univ.image mk,?_⟩
  intro x hx
  obtain ⟨i,hx'⟩ := cover x hx
  obtain ⟨j,hx''⟩ := (data i).2.1 x hx'
  exact ⟨mk ⟨i,j⟩,Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,rfl⟩,hx''⟩

variable {B : Set A} {mat : A → M} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}

def ReferenceOutputRoom.carrier (i : ReferenceOutputRoom f B mat names) (z : A) : RawOut →L[ℝ] Yout :=
  completeObservationMap names (RefNormal (i.base z)) (i.frame (i.base z))

def ReferenceOutputRoom.shape (i : ReferenceOutputRoom f B mat names) (packet : A → S →L[ℝ] RawOut)
    (z : A) : S →L[ℝ] Yout := (i.carrier z).comp (packet z)

def ReferenceOutputRoom.jet (i : ReferenceOutputRoom f B mat names)
    (angular : A → Model →L[ℝ] S →L[ℝ] RawOut) (z : A) : Model →L[ℝ] S →L[ℝ] Yout :=
  ((ContinuousLinearMap.compL ℝ S RawOut Yout) (i.carrier z)).comp (angular z)

def ReferenceOutputRoom.stress (i : ReferenceOutputRoom f B mat names) (packet : A → S →L[ℝ] RawOut)
    (σ : A → S) (null : ∀ z∈i.core,i.shape packet z (σ z)=0) (z : A) : (i.shape packet z).ker := by
  classical
  by_cases hz : z∈i.core
  · exact ⟨σ z,null z hz⟩
  · exact 0

theorem ReferenceOutputRoom.stress_eq (i : ReferenceOutputRoom f B mat names)
    (packet : A → S →L[ℝ] RawOut) (σ : A → S) (null : ∀ z∈i.core,i.shape packet z (σ z)=0) (z : A)
    (hz : z∈i.core) : (i.stress packet σ null z : S)=σ z := by
  classical
  simp only [ReferenceOutputRoom.stress,dif_pos hz]

theorem ReferenceOutputRoom.nominal_data
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ)
    (win : ∀ z∈B,∃ b : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z),
      let T := completeObservationMap names (RefNormal (mat z)) b
      T (packet z (σ z))=0 ∧ InstalledCubicSuccess j metric e (T.comp (packet z))
        (((ContinuousLinearMap.compL ℝ S RawOut Yout) T).comp (angular z)) (σ z) (sg z))
    (i : ReferenceOutputRoom f B mat names) (z : A) (hz : z∈i.core) :
    i.shape packet z (σ z)=0 ∧ InstalledCubicSuccess j metric e (i.shape packet z) (i.jet angular z) (σ z) (sg z) := by
  obtain ⟨b,won⟩ := win z (i.subset hz)
  have atBase : i.base z=mat z := i.same z hz z (by simpa only [dist_self] using i.positive.le)
  have place (x : M) (eq : x=mat z) (b' : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal x) :
      let T := completeObservationMap names (RefNormal x) b'
      T (packet z (σ z))=0 ∧ InstalledCubicSuccess j metric e (T.comp (packet z))
        (((ContinuousLinearMap.compL ℝ S RawOut Yout) T).comp (angular z)) (σ z) (sg z) := by
    subst x
    let U := completeObservationOutputEquiv names names (RefNormal (mat z)) b b'
    have transfer := (installedCubicSuccess_output_change j metric positive e _ _
      U.toContinuousLinearEquiv (σ z) (sg z)).mpr won.2
    obtain ⟨shapeEq,jetEq⟩ := completeObservation_output_pair names names
      (RefNormal (mat z)) b b' (packet z) (angular z)
    unfold outputChangedJet at transfer
    rw [shapeEq,jetEq] at transfer
    refine ⟨?_,transfer⟩
    have nullRead := congrArg (fun R : S →L[ℝ] Yout => R (σ z)) shapeEq
    change U ((completeObservationMap names (RefNormal (mat z)) b) (packet z (σ z))) =
      (completeObservationMap names (RefNormal (mat z)) b') (packet z (σ z)) at nullRead
    rw [won.1,map_zero] at nullRead
    exact nullRead.symm
  exact place (i.base z) atBase (i.frame (i.base z))


/-- The original ordering and a late choice of orthonormal normal coordinates
give exactly one member of the compact output orbit at the material mark. -/
theorem ReferenceOutputRoom.late_pair (i : ReferenceOutputRoom f B mat names)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (z : A) (hz : z∈i.core) (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z)) :
    ∃ T∈orthogonalOutputActions Yout,
      let fr := completeObservationMap late (RefNormal (mat z)) basis
      outputOrbitShape (i.shape packet) (z,T)=fr.comp (packet z) ∧
        outputOrbitJet (i.jet angular) (z,T)=
          ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z) := by
  have atBase := i.same z hz z (by simpa only [dist_self] using i.positive.le)
  have place (x : M) (eq : x=mat z) (ref : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal x) :
      let old := completeObservationMap names (RefNormal x) ref
      let fr := completeObservationMap late (RefNormal (mat z)) basis
      ∃ T∈orthogonalOutputActions Yout,T.comp (old.comp (packet z))=fr.comp (packet z) ∧
        outputChangedJet T (((ContinuousLinearMap.compL ℝ S RawOut Yout) old).comp (angular z))=
          ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z) := by
    subst x
    let U := completeObservationOutputEquiv names late (RefNormal (mat z)) ref basis
    exact ⟨U.toContinuousLinearEquiv.toContinuousLinearMap,U.norm_map,
      completeObservation_output_pair names late (RefNormal (mat z)) ref basis (packet z) (angular z)⟩
  exact place (i.base z) atBase (i.frame (i.base z))

def ReferenceOutputRoom.sampled (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d,Measure (NativeMarkSource 96 d))
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (ρ : ℝ) : Prop :=
    ∃ null : ∀ z∈i.core,i.shape packet z (σ z)=0,
    actualSmoothSamplingAt j metric e (i.core ×ˢ orthogonalOutputActions Yout)
      (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
      (outputOrbitStress (i.shape packet) (i.stress packet σ null)) (fun p => sg p.1)
      (fun p => μ ⟨p.val.1,i.subset p.property.1⟩)
      (fun p => L ⟨p.val.1,i.subset p.property.1⟩) ρ

/-- From the true ambient packet, its angular derivative and the nominated
stress on one compact material chart, buy all original cells before the
terminal row order and normal coordinates are chosen.  The same tolerance
also stays inside the collar where every cell uses the original material
base, including when its guard is evaluated away from its center. -/
theorem compact_original_reference_sampling
    (hf : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞ f)
    (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E N) f x))
    (center : M) (point : A → Model) (smooth : ContDiff ℝ ∞ point)
    (B : Set A) (compact : IsCompact B) (inside : MapsTo point B (extChartAt IM center).target)
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis (Fin n) ℝ Model)
    (dim : finrank ℝ S=finrank ℝ Yout+finrank ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ)
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (hσ : ContinuousOn σ B) (hs : ContinuousOn sg B)
    (win : ∀ z∈B,∃ b : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal ((extChartAt IM center).symm (point z)),
      let T := completeObservationMap names (RefNormal ((extChartAt IM center).symm (point z))) b
      T (packet z (σ z))=0 ∧ InstalledCubicSuccess j metric e (T.comp (packet z))
        (((ContinuousLinearMap.compL ℝ S RawOut Yout) T).comp (angular z)) (σ z) (sg z))
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (μ : B → ∀ d,Measure (NativeMarkSource 96 d)) (haar : ∀ z d,(μ z d).IsAddHaarMeasure)
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (supports : ∀ z d,IsCompact (L z d)) :
    ∃ J : Finset (ReferenceOutputRoom f B ((extChartAt IM center).symm ∘ point) names),
      (∀ z∈B,∃ i∈J,z∈i.core) ∧ ∃ R>0,∀ r,0<r → r≤R → ∀ i∈J,
        r ≤ i.margin ∧ i.sampled j metric e packet angular σ sg μ L r := by
  classical
  obtain ⟨J,cover⟩ := finite_actual_reference_rooms hf hi center point smooth B compact inside names
  refine ⟨J,cover,?_⟩
  have reserve (k : J) : ∃ R>0,∀ r,0<r → r≤R →
      r≤k.val.margin ∧ k.val.sampled j metric e packet angular σ sg μ L r := by
    let i := k.val
    have both (x : A) (hx : x∈i.core) :=
      ReferenceOutputRoom.nominal_data j metric positive e packet angular σ sg win i x hx
    let null := fun x hx => (both x hx).1
    let τ := i.stress packet σ null
    have hc : ContinuousOn (i.shape packet) i.core :=
      i.continuousCarrier.clm_comp (hC.mono i.subset)
    have hpost : ContinuousOn (fun x => (ContinuousLinearMap.compL ℝ S RawOut Yout) (i.carrier x)) i.core :=
      (ContinuousLinearMap.compL ℝ S RawOut Yout).continuous.comp_continuousOn i.continuousCarrier
    have hd : ContinuousOn (i.jet angular) i.core := hpost.clm_comp (hD.mono i.subset)
    have ht : ContinuousOn (fun x => (τ x : S)) i.core :=
      (hσ.mono i.subset).congr (fun x hx => i.stress_eq packet σ null x hx)
    have yes (x : A) (hx : x∈i.core) :
        InstalledCubicSuccess j metric e (i.shape packet x) (i.jet angular x) (τ x) (sg x) := by
      rw [show (τ x : S)=σ x from i.stress_eq packet σ null x hx]
      exact (both x hx).2
    have all := compact_orthogonal_output_sampling j metric positive e dim i.core i.compact
      (i.shape packet) (i.jet angular) hc hd τ sg ht (hs.mono i.subset) yes g i.base i.smooth
      (fun x => μ ⟨x.val,i.subset x.property⟩) (fun x d => haar ⟨x.val,i.subset x.property⟩ d)
      (fun x => L ⟨x.val,i.subset x.property⟩) (fun x d => supports ⟨x.val,i.subset x.property⟩ d)
    obtain ⟨R,hR,small⟩ := smoothNativeSamplingAt_smaller _ _ _ _ _ _ _ _ _ _ all
    exact ⟨min R i.margin,lt_min hR i.positive,fun r hr le =>
      ⟨le.trans (min_le_right _ _),null,small r hr (le.trans (min_le_left _ _))⟩⟩
  choose R positiveR small using reserve
  obtain ⟨r,hr,le⟩ := positive_floor_on_finset R positiveR Finset.univ
  exact ⟨r,hr,fun r' hr' within i hmem =>
    small ⟨i,hmem⟩ r' hr' (within.trans (le ⟨i,hmem⟩ (Finset.mem_univ _)))⟩


/-- All preferred material charts and both physical signs use one radius.
The two signs may nominate different groups, programs, local normal frames,
and sampling cells. Their compact source sets and Haar measures are retained. -/
theorem finite_original_signed_reference_sampling {I : Type*} [Fintype I]
    (hf : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞ f)
    (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E N) f x))
    (center : I → M) (point : I → A → Model) (smooth : ∀ i,ContDiff ℝ ∞ (point i))
    (B : I → Set A) (compact : ∀ i,IsCompact (B i))
    (inside : ∀ i,MapsTo (point i) (B i) (extChartAt IM (center i)).target)
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis (Fin n) ℝ Model)
    (dim : finrank ℝ S=finrank ℝ Yout+finrank ℝ Model)
    (packet : I → A → S →L[ℝ] RawOut) (angular : I → A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : I → A → S) (hC : ∀ i,ContinuousOn (packet i) (B i))
    (hD : ∀ i,ContinuousOn (angular i) (B i)) (hσ : ∀ i,ContinuousOn (σ i) (B i))
    (win : ∀ i,∀ z∈B i, ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      ∃ b : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal ((extChartAt IM (center i)).symm (point i z)),
        let T := completeObservationMap names (RefNormal ((extChartAt IM (center i)).symm (point i z))) b
        T (packet i z (σ i z))=0 ∧ InstalledCubicSuccess j metric e (T.comp (packet i z))
          (((ContinuousLinearMap.compL ℝ S RawOut Yout) T).comp (angular i z)) (σ i z) sg)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (μ : (i : I) → B i → ∀ d,Measure (NativeMarkSource 96 d))
    (haar : ∀ i z d,(μ i z d).IsAddHaarMeasure)
    (L : (i : I) → B i → ∀ d,Set (NativeMarkSource 96 d))
    (supports : ∀ i z d,IsCompact (L i z d)) :
    ∃ R>0,∀ i (sg : ℝ),sg=1 ∨ sg= -1 →
      ∃ J : Finset (ReferenceOutputRoom f (B i) ((extChartAt IM (center i)).symm ∘ point i) names),
        (∀ z∈B i,∃ room∈J,z∈room.core) ∧
        ∀ r,0<r → r≤R → ∀ room∈J,r≤room.margin ∧
          room.sampled j metric e (packet i) (angular i) (σ i) (fun _ => sg) (μ i) (L i) r := by
  classical
  let sign := fun s : Bool => if s then (1:ℝ) else -1
  have both (s : Bool) : sign s=1 ∨ sign s= -1 := by cases s <;> simp [sign]
  have pick (t : I × Bool) := compact_original_reference_sampling (f:=f) hf hi (center t.1)
    (point t.1) (smooth t.1) (B t.1) (compact t.1) (inside t.1) names j metric positive e dim
    (packet t.1) (angular t.1) (σ t.1) (fun _ => sign t.2) (hC t.1) (hD t.1) (hσ t.1)
    continuousOn_const (fun z hz => win t.1 z hz (sign t.2) (both t.2))
    g (μ t.1) (haar t.1) (L t.1) (supports t.1)
  choose J cover R pos room using pick
  obtain ⟨radius,positiveRadius,bound⟩ := positive_floor_on_finset R pos Finset.univ
  refine ⟨radius,positiveRadius,?_⟩
  intro i sg hsg
  obtain ⟨s,hs⟩ : ∃ s : Bool,sign s=sg := by
    rcases hsg with eq|eq
    · exact ⟨true,eq.symm⟩
    · exact ⟨false,eq.symm⟩
  subst sg
  exact ⟨J (i,s),cover (i,s),fun r hr le =>
    room (i,s) r hr (le.trans (bound (i,s) (Finset.mem_univ _)))⟩

/-- At a late physical mark the previously purchased cells apply to the two
complete output operators in the actual row order. The primitive source,
Haar law, compact support and normal Hessian all come from the one cell
selected for the fixed orbit point. -/
theorem ReferenceOutputRoom.sampled_at_late_pair (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d,Measure (NativeMarkSource 96 d))
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (ρ : ℝ)
    (bought : i.sampled j metric e packet angular σ sg μ L ρ)
    (z : A) (hz : z∈i.core) (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z)) :
    let fr := completeObservationMap late (RefNormal (mat z)) basis
    let C := fr.comp (packet z)
    let «D» := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
    let mark := i.core ×ˢ orthogonalOutputActions Yout
    ∃ T∈orthogonalOutputActions Yout,∃ x : mark,∃ l : StrongDual ℝ (StrongDual ℝ Model),
      ∃ s : NativeCubicCenter 96 j metric e (outputOrbitShape (i.shape packet) x)
          (outputOrbitJet (i.jet angular) x) l.ker l.ker (Fin 96),
      ∃ cell : NativeMarkedCell 96 (A × (Yout →L[ℝ] Yout)) l.ker Model S Yout (Fin n),
        (s.stress : S)=σ x.val.1 ∧ s.sign=sg x.val.1 ∧ 0<ρ ∧ ρ≤cell.scale ∧ 0<cell.constant ∧
        IsOpen cell.guard ∧ cell.smoothOnGuard ∧
        ∀ p : A,dist p z≤ρ → ∀ C' : S →L[ℝ] Yout, ‖C'-C‖≤ρ →
          ∀ D' : Model →L[ℝ] S →L[ℝ] Yout,‖D'-«D»‖≤ρ → ∀ q : S,‖q-σ z‖≤ρ →
          ∀ a : ℝ,|a-sg z|≤ρ →
          cell.works j metric e s (μ ⟨x.val.1,i.subset x.property.1⟩ cell.d)
            (L ⟨x.val.1,i.subset x.property.1⟩ cell.d) ((p,T),(C',D')) ∧
            ∀ scale : ℝ,0≤scale → scale≤ρ → ∀ t∈L ⟨x.val.1,i.subset x.property.1⟩ cell.d,
              ρ < cell.sampledStress j s.chart ((p,T),(C',D')) q a scale t := by
  intro fr C «D» mark
  obtain ⟨T,orth,Ceq,Deq⟩ := i.late_pair packet angular z hz late basis
  let m : mark := ⟨(z,T),hz,orth⟩
  obtain ⟨null,l,s,specified,centers,cell,U,positive,cover,props⟩ := bought
  obtain ⟨k,hk⟩ := cover m
  obtain ⟨_,_,scale,pos,opened,smooth,test⟩ := props k
  have atCenter : ((s k.val).stress : S)=σ k.val.val.1 := by
    have eq := congrArg (fun q : (outputOrbitShape (i.shape packet) k.val).ker => (q:S))
      (specified k.val).1
    exact eq.trans (i.stress_eq packet σ null _ k.val.property.1)
  refine ⟨T,orth,k.val,l k.val,s k.val,cell k,atCenter,(specified k.val).2,
    positive,scale,pos,opened,smooth,?_⟩
  intro p hp C' hC D' hD q hq a ha
  have dp : dist (p,T) (m.val) ≤ ρ := by
    change max (dist p z) (dist T T) ≤ ρ
    rw [dist_self]
    exact max_le hp positive.le
  apply test m hk (p,T) dp C' _ D' _ q _ a ha
  · change ‖C'-outputOrbitShape (i.shape packet) (z,T)‖≤ρ
    rwa [Ceq]
  · change ‖D'-outputOrbitJet (i.jet angular) (z,T)‖≤ρ
    rwa [Deq]
  · change ‖q-(i.stress packet σ null z:S)‖≤ρ
    rwa [i.stress_eq packet σ null z hz]


/-- The chosen indexed cell is held fixed while the measured shape, its
entire derivative, the tested stress and the signed Haar samples vary. -/
def ReferenceOutputRoom.serves (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d,Measure (NativeMarkSource 96 d))
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (ρ : ℝ) (z : A)
    (C : S →L[ℝ] Yout) («D» : Model →L[ℝ] S →L[ℝ] Yout) : Prop :=
    let marks := i.core ×ˢ orthogonalOutputActions Yout
    ∃ T∈orthogonalOutputActions Yout,∃ x : marks,∃ l : StrongDual ℝ (StrongDual ℝ Model),
      ∃ s : NativeCubicCenter 96 j metric e (outputOrbitShape (i.shape packet) x)
          (outputOrbitJet (i.jet angular) x) l.ker l.ker (Fin 96),
      ∃ cell : NativeMarkedCell 96 (A × (Yout →L[ℝ] Yout)) l.ker Model S Yout (Fin n),
        (s.stress:S)=σ x.val.1 ∧ s.sign=sg x.val.1 ∧ 0<ρ ∧ ρ≤cell.scale ∧ 0<cell.constant ∧
        IsOpen cell.guard ∧ cell.smoothOnGuard ∧
        ∀ p : A,dist p z≤ρ → ∀ q : S,‖q-σ z‖≤ρ → ∀ a : ℝ,|a-sg z|≤ρ →
          cell.works j metric e s (μ ⟨x.val.1,i.subset x.property.1⟩ cell.d)
            (L ⟨x.val.1,i.subset x.property.1⟩ cell.d) ((p,T),(C,«D»)) ∧
            ∀ scale : ℝ,0≤scale → scale≤ρ → ∀ t∈L ⟨x.val.1,i.subset x.property.1⟩ cell.d,
              ρ<cell.sampledStress j s.chart ((p,T),(C,«D»)) q a scale t

private theorem referenceNormLeOfDist {V : Type*} [NormedAddCommGroup V]
    (u v : V) {r : ℝ} (h : dist u v ≤ r) : ‖u-v‖ ≤ r :=
  (dist_eq_norm u v).symm.le.trans h

theorem ReferenceOutputRoom.serves_late_jet (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d,Measure (NativeMarkSource 96 d))
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (ρ : ℝ)
    (bought : i.sampled j metric e packet angular σ sg μ L ρ)
    (z : A) (hz : z∈i.core) (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z))
    (C : S →L[ℝ] Yout) («D» : Model →L[ℝ] S →L[ℝ] Yout)
    (close : let fr := completeObservationMap late (RefNormal (mat z)) basis
             dist (C,«D») (fr.comp (packet z),((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z))≤ρ) :
    i.serves j metric e packet angular σ sg μ L ρ z C «D» := by
  let fr := completeObservationMap late (RefNormal (mat z)) basis
  let C₀ := fr.comp (packet z)
  let D₀ := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
  have bound : max (dist C C₀) (dist «D» D₀) ≤ ρ := close
  have hC := referenceNormLeOfDist C C₀ (max_le_iff.mp bound).1
  have hD := referenceNormLeOfDist «D» D₀ (max_le_iff.mp bound).2
  obtain ⟨T,orth,x,l,s,c,hσ,hs,pos,scale,hc,opened,smooth,test⟩ :=
    i.sampled_at_late_pair j metric e packet angular σ sg μ L ρ bought z hz late basis
  exact ⟨T,orth,x,l,s,c,hσ,hs,pos,scale,hc,opened,smooth,fun p hp q hq a ha =>
    test p hp C hC «D» hD q hq a ha⟩


/-- At every allowed full jet, the same positive physical spectra and the
same signed stress lower bound hold throughout the original compact Haar
support. Almost every sampled node has the Gaussian correction, with the
small-divisor estimate for its original measure and density. -/
theorem ReferenceOutputRoom.serves.spectral_haar {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Basis (Fin n) ℝ Model}
    {packet : A → S →L[ℝ] RawOut} {angular : A → Model →L[ℝ] S →L[ℝ] RawOut}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ} {z : A}
    {C : S →L[ℝ] Yout} {«D» : Model →L[ℝ] S →L[ℝ] Yout}
    (good : i.serves j metric e packet angular σ sg μ L ρ z C «D»)
    (p : A) (hp : dist p z≤ρ) (q : S) (hq : ‖q-σ z‖≤ρ) (sign : ℝ) (hsign : |sign-sg z|≤ρ) :
    let marks := i.core ×ˢ orthogonalOutputActions Yout
    ∃ T∈orthogonalOutputActions Yout,∃ x : marks,∃ l : StrongDual ℝ (StrongDual ℝ Model),
      ∃ s : NativeCubicCenter 96 j metric e (outputOrbitShape (i.shape packet) x) (outputOrbitJet (i.jet angular) x)
          l.ker l.ker (Fin 96),
      ∃ c : NativeMarkedCell 96 (A × (Yout →L[ℝ] Yout)) l.ker Model S Yout (Fin n),
        let raw₀ := ((p,T),(C,«D»))
        let here : B := ⟨x.val.1,i.subset x.property.1⟩
        let law := μ here c.d
        let support := L here c.d
        0<ρ ∧ ρ≤c.scale ∧ IsOpen c.guard ∧ c.smoothOnGuard ∧ c.works j metric e s law support raw₀ ∧
        ∀ a : ℝ,0<a → a≤ρ →
          let take := fun t : NativeMarkSource 96 c.d => (raw₀,c.sectionPoint raw₀+a • t)
          let angle := fun t => s.chart (1,c.angle (take t))
          let rate := fun t => nativePhysicalRatio j metric e C «D» (angle t) (c.right (take t))
            (c.left (take t)) (c.hessian (take t))
          let pair := fun t => nativePhysicalPair j metric e C «D» (angle t) (c.right (take t)) (c.left (take t))
          (∀ t∈support,ρ<sign*mixedStressCovector j (angle t) (angle t) q ∧
            finrank ℝ (mixedStressPencil j C (angle t)).ker=2 ∧ c.inverse (c.angle (take t))=(take t).2 ∧
            NativePhysicalSampleAt j metric e C «D» (angle t) (c.right (take t)) (c.left (take t)) (c.hessian (take t)) ∧
            (phaseImaginaryWeight (c.hessian (take t))).PosDef ∧ (phaseRowGram (pair t).1 (pair t).2).PosDef) ∧
          ∀ K : Set (NativeMarkSource 96 c.d),MeasurableSet K → K⊆support →
            ∀ (w : NativeMarkSource 96 c.d → ENNReal) (Dens : ℝ≥0),(w≤ᵐ[law.restrict K] fun _ => (Dens:ENNReal)) →
            let ν := (law.restrict K).withDensity w
            AEMeasurable rate ν ∧ ν.map rate≤((Dens:ENNReal)*ENNReal.ofReal (c.constant/a)) • volume ∧
            (∀ᵐ t ∂ν,Irrational (rate t) ∧ OpenedScalarCorrection e (angle t) (c.hessian (take t)) (pair t).1 (pair t).2) ∧
            ∀ δ : ℝ,0≤δ → δ≤1 → ν {t | ∃ k : ℕ,0<k ∧ ∃ b : ℤ,|(k:ℝ)*rate t-(b:ℝ)|<δ/(k:ℝ)^2}≤
              (Dens:ENNReal)*ENNReal.ofReal (c.constant/a)*ENNReal.ofReal (4*(2*(c.cutoff:ℝ)+3)*δ) := by
  intro marks
  obtain ⟨T,orth,x,l,s,c,_,_,positive,scale,_,opened,smooth,serve⟩ := good
  obtain ⟨works,floor⟩ := serve p hp q hq sign hsign
  refine ⟨T,orth,x,l,s,c,positive,scale,opened,smooth,works,?_⟩
  intro a ha le take angle rate pair
  obtain ⟨physical,haar⟩ := c.haar_samples_have_gaussian_correction j metric e s _ _ _ works a ha (le.trans scale)
  refine ⟨?_,haar⟩
  intro t ht
  obtain ⟨rank,inv,atNode⟩ := physical t ht
  obtain ⟨_,_,_,_,imag,_,gram,_⟩ := atNode
  exact ⟨floor a ha.le le t ht,rank,inv,(physical t ht).2.2,imag,gram⟩


def nativeSamplingUnitBall (d : ℕ) : Set (NativeMarkSource 96 d) := Metric.closedBall 0 1

theorem nativeSamplingUnitBall_compact (d : ℕ) : IsCompact (nativeSamplingUnitBall d) :=
  isCompact_closedBall _ _

theorem nativeSamplingUnitBall_pos (d : ℕ) (μ : Measure (NativeMarkSource 96 d)) [μ.IsAddHaarMeasure] :
    0<μ (nativeSamplingUnitBall d) :=
  (Metric.measure_ball_pos μ 0 zero_lt_one).trans_le (measure_mono Metric.ball_subset_closedBall)

/-- A positive compact part of the original source contains a true
irrational, signed physical node.  Its Gram, Hessian and Gaussian
correction are evaluated at precisely the same full shape and derivative. -/
theorem ReferenceOutputRoom.serves.exists_signed_irrational_node {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Basis (Fin n) ℝ Model}
    {packet : A → S →L[ℝ] RawOut} {angular : A → Model →L[ℝ] S →L[ℝ] RawOut}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ} {z : A}
    {C : S →L[ℝ] Yout} {«D» : Model →L[ℝ] S →L[ℝ] Yout}
    (good : i.serves j metric e packet angular σ sg μ L ρ z C «D»)
    (compact : ∀ x d,IsCompact (L x d)) (positiveL : ∀ x d,0<μ x d (L x d))
    (q : S) (hq : ‖q-σ z‖≤ρ) :
    ∃ angle : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→S,
      ∃ H : Matrix (Fin n) (Fin n) ℂ,
      let table := nativePhysicalPair j metric e C «D» angle right left
      let rate := nativePhysicalRatio j metric e C «D» angle right left H
      ρ<sg z*mixedStressCovector j angle angle q ∧ finrank ℝ (mixedStressPencil j C angle).ker=2 ∧
      NativePhysicalSampleAt j metric e C «D» angle right left H ∧ (phaseImaginaryWeight H).PosDef ∧
        (phaseRowGram table.1 table.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection e angle H table.1 table.2 := by
  have posρ : 0<ρ := by
    obtain ⟨_,_,_,_,_,_,_,_,pos,_⟩ := good
    exact pos
  obtain ⟨T,orth,x,l,s,c,_,cap,_,_,works,tests⟩ :=
    good.spectral_haar z (by simpa using posρ.le) q hq (sg z) (by simpa using posρ.le)
  let center : B := ⟨x.val.1,i.subset x.property.1⟩
  let law := μ center c.d
  let support := L center c.d
  let r := ρ/2
  have hr : 0<r := half_pos posρ
  obtain ⟨rows,source⟩ := tests r hr (half_le_self posρ.le)
  have meas : MeasurableSet support := (compact center c.d).measurableSet
  have pos : law support≠0 := (positiveL center c.d).ne'
  letI : (ae (law.restrict support)).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp pos)
  let oneLaw := (law.restrict support).withDensity (fun _ => (1:ENNReal))
  have same : oneLaw=law.restrict support := by simp [oneLaw,withDensity_const]
  have allowed : (fun _ : NativeMarkSource 96 c.d => (1:ENNReal)) ≤ᵐ[law.restrict support]
      fun _ => ((1:ℝ≥0):ENNReal) := Filter.Eventually.of_forall (fun _ => by simp)
  have corrected := (source support meas Subset.rfl (fun _ => 1) 1 allowed).2.2.1
  rw [show (law.restrict support).withDensity (fun _ => (1:ENNReal))=law.restrict support from same] at corrected
  obtain ⟨t,ht,hc⟩ := ((ae_restrict_mem meas).and corrected).exists
  obtain ⟨signed,rank,_,original,imag,gram⟩ := rows t ht
  let raw₀ := ((z,T),(C,«D»))
  let node := (raw₀,c.sectionPoint raw₀+r • t)
  exact ⟨s.chart (1,c.angle node),c.right node,c.left node,c.hessian node,signed,rank,original,imag,gram,hc.1,hc.2⟩

def ReferenceOutputRoom.servesNear (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d,Measure (NativeMarkSource 96 d))
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (ρ : ℝ) (z : A)
    (C : S →L[ℝ] Yout) («D» : Model →L[ℝ] S →L[ℝ] Yout) (v : S) : Prop :=
  let marks := i.core ×ˢ orthogonalOutputActions Yout
  ∃ T∈orthogonalOutputActions Yout,∃ x : marks,∃ l : StrongDual ℝ (StrongDual ℝ Model),
    ∃ s : NativeCubicCenter 96 j metric e (outputOrbitShape (i.shape packet) x)
          (outputOrbitJet (i.jet angular) x) l.ker l.ker (Fin 96),
    ∃ c : NativeMarkedCell 96 (A × (Yout →L[ℝ] Yout)) l.ker Model S Yout (Fin n),
      let here : B := ⟨x.val.1,i.subset x.property.1⟩
      (s.stress:S)=σ x.val.1 ∧ s.sign=sg x.val.1 ∧ 0<ρ ∧ ρ≤c.scale ∧ 0<c.constant ∧
      IsOpen c.guard ∧ c.smoothOnGuard ∧
      ∃ U : Set ((A × ((S→L[ℝ] Yout) × (Model→L[ℝ] S→L[ℝ] Yout))) × (S × ℝ)),
        IsOpen U ∧ ((z,(C,«D»)),(v,sg z))∈U ∧
        ∀ u∈U,let raw₀ := ((u.1.1,T),u.1.2)
          c.works j metric e s (μ here c.d) (L here c.d) raw₀ ∧
          ∀ a : ℝ,0≤a → a≤ρ → ∀ t∈L here c.d,ρ<c.sampledStress j s.chart raw₀ u.2.1 u.2.2 a t

theorem ReferenceOutputRoom.servesNear_late_jet (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d,Measure (NativeMarkSource 96 d))
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (ρ : ℝ)
    (bought : i.sampled j metric e packet angular σ sg μ L ρ)
    (z : A) (hz : z∈i.core) (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z))
    (C : S →L[ℝ] Yout) («D» : Model →L[ℝ] S →L[ℝ] Yout)
    (v : S) (hv : ‖v-σ z‖<ρ)
    (close : let fr := completeObservationMap late (RefNormal (mat z)) basis
             dist (C,«D») (fr.comp (packet z),((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z))<ρ) :
    i.servesNear j metric e packet angular σ sg μ L ρ z C «D» v := by
  let fr := completeObservationMap late (RefNormal (mat z)) basis
  let C₀ := fr.comp (packet z)
  let D₀ := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
  have close' : max (dist C C₀) (dist «D» D₀)<ρ := close
  obtain ⟨T,orth,x,l,s,c,stress,sign,pos,scale,amount,opened,smooth,test⟩ :=
    i.sampled_at_late_pair j metric e packet angular σ sg μ L ρ bought z hz late basis
  let U := (Metric.ball z ρ ×ˢ (Metric.ball C₀ ρ ×ˢ Metric.ball D₀ ρ)) ×ˢ
           (Metric.ball (σ z) ρ ×ˢ Metric.ball (sg z) ρ)
  have openU : IsOpen U := (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).prod
    (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have atPoint : ((z,(C,«D»)),(v,sg z))∈U :=
    ⟨⟨Metric.mem_ball_self pos,(max_lt_iff.mp close').1,(max_lt_iff.mp close').2⟩,
     (show dist v (σ z)<ρ by simpa only [dist_eq_norm] using hv),Metric.mem_ball_self pos⟩
  refine ⟨T,orth,x,l,s,c,stress,sign,pos,scale,amount,opened,smooth,U,openU,atPoint,?_⟩
  intro u hu
  obtain ⟨⟨hp,hC,hD⟩,hq,ha⟩ := hu
  apply test u.1.1 (Metric.mem_ball.mp hp).le u.1.2.1 _ u.1.2.2 _ u.2.1 _ u.2.2 _
  · exact referenceNormLeOfDist u.1.2.1 C₀ (Metric.mem_ball.mp hC).le
  · exact referenceNormLeOfDist u.1.2.2 D₀ (Metric.mem_ball.mp hD).le
  · exact referenceNormLeOfDist u.2.1 (σ z) (Metric.mem_ball.mp hq).le
  · simpa only [Real.dist_eq] using (Metric.mem_ball.mp ha).le

/-- The center and its section work on an open patch of a continuous field of full jets. -/
theorem ReferenceOutputRoom.servesNear.open_patch {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Basis (Fin n) ℝ Model}
    {packet : A → S →L[ℝ] RawOut} {angular : A → Model →L[ℝ] S →L[ℝ] RawOut}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ}
    {X : Type*} [TopologicalSpace X] (x₀ : X) (O : Set X) (openO : IsOpen O) (inside : x₀∈O)
    (p : X→A) (field : X→S→L[ℝ] Yout) (first : X→Model→L[ℝ] S→L[ℝ] Yout) (tested : X→S) (polarity : X→ℝ)
    (sign : polarity x₀=sg (p x₀))
    (cont : ContinuousAt (fun w : X => ((p w,(field w,first w)),(tested w,polarity w))) x₀)
    (cell : i.servesNear j metric e packet angular σ sg μ L ρ (p x₀) (field x₀) (first x₀) (tested x₀)) :
    let marks := i.core ×ˢ orthogonalOutputActions Yout
    ∃ T∈orthogonalOutputActions Yout,∃ x : marks,∃ l : StrongDual ℝ (StrongDual ℝ Model),
    ∃ s : NativeCubicCenter 96 j metric e (outputOrbitShape (i.shape packet) x)
          (outputOrbitJet (i.jet angular) x) l.ker l.ker (Fin 96),
    ∃ c : NativeMarkedCell 96 (A × (Yout →L[ℝ] Yout)) l.ker Model S Yout (Fin n),
      let here : B := ⟨x.val.1,i.subset x.property.1⟩
      (s.stress:S)=σ x.val.1 ∧ s.sign=sg x.val.1 ∧ 0<ρ ∧ ρ≤c.scale ∧ 0<c.constant ∧
      IsOpen c.guard ∧ c.smoothOnGuard ∧
      ∃ V : Set X,IsOpen V ∧ x₀∈V ∧ V⊆O ∧
        ∀ w∈V,let raw₀ := ((p w,T),(field w,first w))
          c.works j metric e s (μ here c.d) (L here c.d) raw₀ ∧
          ∀ a : ℝ,0≤a → a≤ρ → ∀ t∈L here c.d,ρ<c.sampledStress j s.chart raw₀ (tested w) (polarity w) a t := by
  intro marks
  obtain ⟨T,orth,x,l,s,c,stress,sgn,pos,scale,amount,opened,smooth,U,openU,member,same⟩ := cell
  have image : ((p x₀,(field x₀,first x₀)),(tested x₀,polarity x₀))∈U := by rwa [sign]
  have patch := Filter.inter_mem (openO.mem_nhds inside) (cont (openU.mem_nhds image))
  obtain ⟨V,sub,hV,h₀⟩ := mem_nhds_iff.mp patch
  refine ⟨T,orth,x,l,s,c,stress,sgn,pos,scale,amount,opened,smooth,V,hV,h₀,fun w hw => (sub hw).1,?_⟩
  exact fun w hw => same _ (sub hw).2


/-- The finite angular source templates are chosen before any terminal
row order, actual normal basis or perturbed material jet. Every later
selection retains the index in this one original finite collection. -/
structure ReferenceOutputRoom.SamplingTemplate
    (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d, Measure (NativeMarkSource 96 d))
    (L : B → ∀ d, Set (NativeMarkSource 96 d)) (ρ : ℝ) where
  null : ∀ z ∈ i.core, i.shape packet z (σ z) = 0
  covector : (i.core ×ˢ orthogonalOutputActions Yout) → StrongDual ℝ (StrongDual ℝ Model)
  source : ∀ x : (i.core ×ˢ orthogonalOutputActions Yout),
    NativeCubicCenter 96 j metric e
      (outputOrbitShape (i.shape packet) x) (outputOrbitJet (i.jet angular) x)
      (covector x).ker (covector x).ker (Fin 96)
  specified : ∀ x,
    (source x).stress = outputOrbitStress (i.shape packet) (i.stress packet σ null) x ∧
      (source x).sign = sg x.val.1
  centers : Finset (i.core ×ˢ orthogonalOutputActions Yout)
  cell : (k : centers) →
    NativeMarkedCell 96 (A × (Yout →L[ℝ] Yout)) (covector k.val).ker Model S Yout (Fin n)
  window : centers → Set (i.core ×ˢ orthogonalOutputActions Yout)
  positive : 0 < ρ
  cover : ∀ z : (i.core ×ˢ orthogonalOutputActions Yout), ∃ k, z ∈ window k
  paid : ∀ k, IsOpen (window k) ∧ k.val ∈ window k ∧
    ρ ≤ (cell k).scale ∧ 0 < (cell k).constant ∧ IsOpen (cell k).guard ∧
    (cell k).smoothOnGuard ∧
    ∀ z ∈ window k, ∀ p : A × (Yout →L[ℝ] Yout), dist p (z : A × (Yout →L[ℝ] Yout)) ≤ ρ →
      ∀ C : S →L[ℝ] Yout, ‖C - outputOrbitShape (i.shape packet) z‖ ≤ ρ →
      ∀ D₁ : Model →L[ℝ] S →L[ℝ] Yout, ‖D₁ - outputOrbitJet (i.jet angular) z‖ ≤ ρ →
      ∀ q : S, ‖q - (outputOrbitStress (i.shape packet) (i.stress packet σ null) z : S)‖ ≤ ρ →
      ∀ a : ℝ, |a - sg z.val.1| ≤ ρ →
        (cell k).works j metric e (source k.val)
          (μ ⟨k.val.val.1, i.subset k.val.property.1⟩ (cell k).d)
          (L ⟨k.val.val.1, i.subset k.val.property.1⟩ (cell k).d) (p,(C,D₁)) ∧
        ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ →
          ∀ t ∈ L ⟨k.val.val.1, i.subset k.val.property.1⟩ (cell k).d,
            ρ < (cell k).sampledStress j (source k.val).chart (p,(C,D₁)) q a scale t

theorem ReferenceOutputRoom.sampling_template (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis (Fin n) ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (μ : B → ∀ d, Measure (NativeMarkSource 96 d))
    (L : B → ∀ d, Set (NativeMarkSource 96 d)) (ρ : ℝ)
    (bought : i.sampled j metric e packet angular σ sg μ L ρ) :
    Nonempty (ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ) := by
  obtain ⟨null,l,source,specified,centers,cell,U,positive,cover,paid⟩ := bought
  exact ⟨⟨null,l,source,specified,centers,cell,U,positive,cover,paid⟩⟩

namespace ReferenceOutputRoom.SamplingTemplate

variable {i : ReferenceOutputRoom f B mat names}
  {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {e : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {packet : A → S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)} {angular : A → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
  {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d, Measure (NativeMarkSource 96 d)}
  {L : B → ∀ d, Set (NativeMarkSource 96 d)} {ρ : ℝ}
  (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)

theorem source_stress (x : i.core ×ˢ orthogonalOutputActions Yout) :
    ((T.source x).stress : S) = σ x.val.1 := by
  have eq := congrArg
    (fun q : (outputOrbitShape (i.shape packet) x).ker => (q : S)) (T.specified x).1
  exact eq.trans (i.stress_eq packet σ T.null _ x.property.1)

theorem source_sign (x : i.core ×ˢ orthogonalOutputActions Yout) :
    (T.source x).sign = sg x.val.1 := (T.specified x).2

/-- The finite index and the actual output action are both returned.
They identify the original source, angular arity, law and support in
every later call to the template's paid perturbation box. -/
theorem select_late_pair (z : A) (hz : z ∈ i.core)
    (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z)) :
    ∃ O : Yout →L[ℝ] Yout, ∃ orth : O ∈ orthogonalOutputActions Yout,
      ∃ k : T.centers,
        (⟨(z,O),hz,orth⟩ : i.core ×ˢ orthogonalOutputActions Yout) ∈ T.window k ∧
        let fr := completeObservationMap late (RefNormal (mat z)) basis
        outputOrbitShape (i.shape packet) (z,O) = fr.comp (packet z) ∧
          outputOrbitJet (i.jet angular) (z,O) =
            ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z) := by
  obtain ⟨O,orth,Ceq,Deq⟩ := i.late_pair packet angular z hz late basis
  obtain ⟨k,hk⟩ := T.cover ⟨(z,O),hz,orth⟩
  exact ⟨O,orth,k,hk,Ceq,Deq⟩

/-- At a late actual pair, the original finite cell remains fixed for
the complete spatial, row, derivative, stress and sign perturbation
box. In particular the frozen source is indexed by k, not by a new
late stress or a newly chosen angular chart. -/
theorem selected_late_box (z : A) (hz : z ∈ i.core)
    (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z)) :
    let fr := completeObservationMap late (RefNormal (mat z)) basis
    let C₀ := fr.comp (packet z)
    let D₀ := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
    ∃ O : Yout →L[ℝ] Yout, ∃ orth : O ∈ orthogonalOutputActions Yout,
      ∃ k : T.centers,
        (⟨(z,O),hz,orth⟩ : i.core ×ˢ orthogonalOutputActions Yout) ∈ T.window k ∧
        ((T.source k.val).stress : S) = σ k.val.val.1 ∧
        (T.source k.val).sign = sg k.val.val.1 ∧
        ∀ p : A, dist p z ≤ ρ →
          ∀ C : S →L[ℝ] Yout, ‖C-C₀‖ ≤ ρ →
          ∀ D₁ : Model →L[ℝ] S →L[ℝ] Yout, ‖D₁-D₀‖ ≤ ρ →
          ∀ q : S, ‖q-σ z‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
            (T.cell k).works j metric e (T.source k.val)
              (μ ⟨k.val.val.1,i.subset k.val.property.1⟩ (T.cell k).d)
              (L ⟨k.val.val.1,i.subset k.val.property.1⟩ (T.cell k).d) ((p,O),(C,D₁)) ∧
            ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ →
              ∀ t ∈ L ⟨k.val.val.1,i.subset k.val.property.1⟩ (T.cell k).d,
                ρ < (T.cell k).sampledStress j (T.source k.val).chart
                  ((p,O),(C,D₁)) q a scale t := by
  intro fr C₀ D₀
  obtain ⟨O,orth,k,hk,Ceq,Deq⟩ := T.select_late_pair z hz late basis
  let mark : i.core ×ˢ orthogonalOutputActions Yout := ⟨(z,O),hz,orth⟩
  obtain ⟨_,_,_,_,_,_,test⟩ := T.paid k
  refine ⟨O,orth,k,hk,T.source_stress k.val,T.source_sign k.val,?_⟩
  intro p hp C hC D₁ hD q hq a ha
  have dp : dist (p,O) (mark : A × (Yout →L[ℝ] Yout)) ≤ ρ := by
    change max (dist p z) (dist O O) ≤ ρ
    rw [dist_self]
    exact max_le hp T.positive.le
  apply test mark hk (p,O) dp C _ D₁ _ q _ a ha
  · change ‖C-outputOrbitShape (i.shape packet) (z,O)‖ ≤ ρ
    rwa [Ceq]
  · change ‖D₁-outputOrbitJet (i.jet angular) (z,O)‖ ≤ ρ
    rwa [Deq]
  · change ‖q-(i.stress packet σ T.null z:S)‖ ≤ ρ
    rwa [i.stress_eq packet σ T.null z hz]

/-- Shrinking the common tolerance retains the same finite centers,
sources, angular arities, original measures and all sampling windows. -/
def smaller (τ : ℝ) (positive : 0 < τ) (below : τ ≤ ρ) :
    ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L τ where
  null := T.null
  covector := T.covector
  source := T.source
  specified := T.specified
  centers := T.centers
  cell := T.cell
  window := T.window
  positive := positive
  cover := T.cover
  paid k := by
    obtain ⟨opened,center,scale,amount,guard,smooth,test⟩ := T.paid k
    refine ⟨opened,center,below.trans scale,amount,guard,smooth,?_⟩
    intro z hz p hp C hC D₁ hD q hq a ha
    obtain ⟨works,margin⟩ := test z hz p (hp.trans below) C (hC.trans below)
      D₁ (hD.trans below) q (hq.trans below) a (ha.trans below)
    exact ⟨works,fun r hr hrt t ht => below.trans_lt (margin r hr (hrt.trans below) t ht)⟩

@[simp] theorem smaller_centers (τ : ℝ) (positive : 0 < τ) (below : τ ≤ ρ) :
    (T.smaller τ positive below).centers = T.centers := rfl

@[simp] theorem smaller_source (τ : ℝ) (positive : 0 < τ) (below : τ ≤ ρ)
    (x : i.core ×ˢ orthogonalOutputActions Yout) :
    (T.smaller τ positive below).source x = T.source x := rfl

@[simp] theorem smaller_cell (τ : ℝ) (positive : 0 < τ) (below : τ ≤ ρ) (k : T.centers) :
    (T.smaller τ positive below).cell k = T.cell k := rfl


/-- The Gaussian node and Haar conclusions are evaluated on the indexed
original cell, source, angular arity and measure. The physical packet is
allowed to vary throughout its original paid joint perturbation box. -/
theorem haar_box (k : T.centers) (z : i.core ×ˢ orthogonalOutputActions Yout)
    (hz : z ∈ T.window k) (p : A × (Yout →L[ℝ] Yout)) (hp : dist p z.val ≤ ρ)
    (C : S →L[ℝ] Yout) (hC : ‖C-outputOrbitShape (i.shape packet) z‖ ≤ ρ)
    (D₁ : Model →L[ℝ] S →L[ℝ] Yout) (hD : ‖D₁-outputOrbitJet (i.jet angular) z‖ ≤ ρ)
    (q : S) (hq : ‖q-σ z.val.1‖ ≤ ρ) (sign : ℝ) (hsign : |sign-sg z.val.1| ≤ ρ) :
    let c := T.cell k
    let s := T.source k.val
    let raw₀ := (p,(C,D₁))
    let here : B := ⟨k.val.val.1,i.subset k.val.property.1⟩
    let law := μ here c.d
    let support := L here c.d
    c.works j metric e s law support raw₀ ∧
      ∀ a : ℝ, 0 < a → a ≤ ρ →
        let take := fun t : NativeMarkSource 96 c.d => (raw₀,c.sectionPoint raw₀+a • t)
        let angle := fun t => s.chart (1,c.angle (take t))
        let rate := fun t => nativePhysicalRatio j metric e C D₁ (angle t) (c.right (take t))
          (c.left (take t)) (c.hessian (take t))
        let pair := fun t => nativePhysicalPair j metric e C D₁ (angle t) (c.right (take t)) (c.left (take t))
        (∀ t ∈ support, ρ < sign*mixedStressCovector j (angle t) (angle t) q ∧
          finrank ℝ (mixedStressPencil j C (angle t)).ker = 2 ∧
          c.inverse (c.angle (take t)) = (take t).2 ∧
          NativePhysicalSampleAt j metric e C D₁ (angle t) (c.right (take t))
            (c.left (take t)) (c.hessian (take t)) ∧
          (phaseImaginaryWeight (c.hessian (take t))).PosDef ∧
          (phaseRowGram (pair t).1 (pair t).2).PosDef) ∧
        ∀ K : Set (NativeMarkSource 96 c.d), MeasurableSet K → K ⊆ support →
          ∀ (w : NativeMarkSource 96 c.d → ENNReal) (Dens : ℝ≥0),
            (w ≤ᵐ[law.restrict K] fun _ => (Dens:ENNReal)) →
            let ν := (law.restrict K).withDensity w
            AEMeasurable rate ν ∧ ν.map rate ≤
              ((Dens:ENNReal)*ENNReal.ofReal (c.constant/a)) • volume ∧
            (∀ᵐ t ∂ν, Irrational (rate t) ∧
              OpenedScalarCorrection e (angle t) (c.hessian (take t)) (pair t).1 (pair t).2) ∧
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
              ν {t | ∃ v : ℕ, 0 < v ∧ ∃ b : ℤ,
                |(v:ℝ)*rate t-(b:ℝ)| < δ/(v:ℝ)^2} ≤
                (Dens:ENNReal)*ENNReal.ofReal (c.constant/a)*
                  ENNReal.ofReal (4*(2*(c.cutoff:ℝ)+3)*δ) := by
  intro c s raw₀ here law support
  obtain ⟨_,_,scale,_,_,_,test⟩ := T.paid k
  have hq' : ‖q-(outputOrbitStress (i.shape packet) (i.stress packet σ T.null) z:S)‖ ≤ ρ := by
    change ‖q-(i.stress packet σ T.null z.val.1:S)‖ ≤ ρ
    rwa [i.stress_eq packet σ T.null z.val.1 z.property.1]
  obtain ⟨works,floor⟩ := test z hz p hp C hC D₁ hD q hq' sign hsign
  refine ⟨works,?_⟩
  intro a ha le take angle rate pair
  obtain ⟨physical,haar⟩ := c.haar_samples_have_gaussian_correction j metric e s law support raw₀
    works a ha (le.trans scale)
  refine ⟨?_,haar⟩
  intro t ht
  obtain ⟨rank,inv,atNode⟩ := physical t ht
  obtain ⟨_,_,_,_,imag,_,gram,_⟩ := atNode
  exact ⟨floor a ha.le le t ht,rank,inv,(physical t ht).2.2,imag,gram⟩


/-- A second finite refinement keeps the original cell index and also
fixes a material stem before any later row or frame is selected.
Distinct anchors are retained even when their original cell agrees. -/
structure AnchoredFamily where
  count : ℕ
  anchor : Fin count → (i.core ×ˢ orthogonalOutputActions Yout)
  index : Fin count → T.centers
  window : Fin count → Set (i.core ×ˢ orthogonalOutputActions Yout)
  open_window : ∀ l, IsOpen (window l)
  at_anchor : ∀ l, anchor l ∈ window l
  inside : ∀ l, window l ⊆ T.window (index l)
  «near» : ∀ l, ∀ z ∈ window l, dist z (anchor l) < ρ/3
  radius : ℝ
  positive : 0 < radius
  small : radius ≤ ρ/3
  cover : ∀ z, ∃ l, Metric.closedBall z radius ⊆ window l

/-- Both the finite list and its positive common neighborhood size are
chosen solely from the original compact template. The empty original
parameter space is allowed and requires no nonempty index type. -/
theorem anchored_family : Nonempty (T.AnchoredFamily) := by
  classical
  let Z := i.core ×ˢ orthogonalOutputActions Yout
  letI : CompactSpace Z :=
    isCompact_iff_compactSpace.mp (i.compact.prod (isCompact_orthogonalOutputActions (N:=Yout)))
  have hρ : 0 < ρ := T.positive
  choose pick hit using T.cover
  let V (z : Z) := T.window (pick z) ∩ Metric.ball z (ρ/3)
  have openV (z : Z) : IsOpen (V z) := (T.paid (pick z)).1.inter Metric.isOpen_ball
  have center (z : Z) : z ∈ V z := ⟨hit z,Metric.mem_ball_self (by positivity)⟩
  have total : (Set.univ : Set Z) ⊆ ⋃ z : Z,V z :=
    fun z _ => mem_iUnion.mpr ⟨z,center z⟩
  obtain ⟨anchors,covered⟩ := isCompact_univ.elim_finite_subcover V openV total
  let code : Fin (Fintype.card anchors) ≃ anchors := (Fintype.equivFin anchors).symm
  let W (l : Fin (Fintype.card anchors)) := V (code l).val
  have openW (l : Fin (Fintype.card anchors)) : IsOpen (W l) := openV _
  have coverW : (Set.univ : Set Z) ⊆ ⋃ l,W l := by
    intro z _
    obtain ⟨a,ha,hz⟩ := mem_iUnion₂.mp (covered (mem_univ z))
    refine mem_iUnion.mpr ⟨code.symm ⟨a,ha⟩,?_⟩
    change z ∈ V (code (code.symm ⟨a,ha⟩)).val
    simpa only [Equiv.apply_symm_apply] using hz
  obtain ⟨δ,hδ,lebesgue⟩ := lebesgue_number_lemma_of_metric isCompact_univ openW coverW
  let radius := min (δ/2) (ρ/3)
  have radPos : 0 < radius := lt_min (half_pos hδ) (by positivity)
  have radSmall : radius < δ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨
    { count := Fintype.card anchors
      anchor := fun l => (code l).val
      index := fun l => pick (code l).val
      window := W
      open_window := openW
      at_anchor := fun l => center _
      inside := fun l z hz => hz.1
      «near» := fun l z hz => Metric.mem_ball.mp hz.2
      radius := radius
      positive := radPos
      small := min_le_right _ _
      cover := ?_ }⟩
  intro z
  obtain ⟨l,hl⟩ := lebesgue z (mem_univ z)
  refine ⟨l,fun w hw => hl (Metric.mem_ball.mpr ?_)⟩
  exact (Metric.mem_closedBall.mp hw).trans_lt radSmall

namespace AnchoredFamily

variable {T} (R : T.AnchoredFamily)

/-- The law and angular support are still nominated by the original
cell center. The separately frozen material anchor does not rename
that center or its Haar measure. -/
def nomination (l : Fin R.count) : B :=
  ⟨(R.index l).val.val.1,i.subset (R.index l).val.property.1⟩

def stem (l : Fin R.count) : A × (Yout →L[ℝ] Yout) := (R.anchor l).val

def raw (l : Fin R.count) (C : S →L[ℝ] Yout)
    (D₁ : Model →L[ℝ] S →L[ℝ] Yout) :=
  (R.stem l,(C,D₁))

theorem stem_near (l : Fin R.count)
    (z : i.core ×ˢ orthogonalOutputActions Yout) (hz : z ∈ R.window l) :
    dist (R.stem l) z.val < ρ/3 := by
  change dist (R.anchor l) z < ρ/3
  rw [dist_comm]
  exact R.«near» l z hz

theorem window_in_original (l : Fin R.count)
    (z : i.core ×ˢ orthogonalOutputActions Yout) (hz : z ∈ R.window l) :
    z ∈ T.window (R.index l) := R.inside l hz

theorem source_stress (l : Fin R.count) :
    ((T.source (R.index l).val).stress : S) = σ (R.nomination l).val :=
  T.source_stress (R.index l).val

theorem source_sign (l : Fin R.count) :
    (T.source (R.index l).val).sign = sg (R.nomination l).val :=
  T.source_sign (R.index l).val

/-- The frozen stem is inserted into the original full perturbation
box. The entire row, its entire derivative, the tested stress, and the
sign remain free throughout that same paid box. -/
theorem frozen_box (l : Fin R.count)
    (z : i.core ×ˢ orthogonalOutputActions Yout) (hz : z ∈ R.window l)
    (C : S →L[ℝ] Yout) (hC : ‖C-outputOrbitShape (i.shape packet) z‖ ≤ ρ)
    (D₁ : Model →L[ℝ] S →L[ℝ] Yout)
    (hD : ‖D₁-outputOrbitJet (i.jet angular) z‖ ≤ ρ)
    (q : S) (hq : ‖q-σ z.val.1‖ ≤ ρ)
    (sign : ℝ) (hsign : |sign-sg z.val.1| ≤ ρ) :
    let c := T.cell (R.index l)
    let s := T.source (R.index l).val
    c.works j metric e s (μ (R.nomination l) c.d) (L (R.nomination l) c.d)
      (R.raw l C D₁) ∧
      ∀ scale : ℝ,0 ≤ scale → scale ≤ ρ →
        ∀ t ∈ L (R.nomination l) c.d,
          ρ < c.sampledStress j s.chart (R.raw l C D₁) q sign scale t := by
  intro c s
  obtain ⟨_,_,_,_,_,_,test⟩ := T.paid (R.index l)
  have pNear : dist (R.stem l) z.val ≤ ρ :=
    (R.stem_near l z hz).le.trans (by linarith [T.positive])
  have qNear :
      ‖q-(outputOrbitStress (i.shape packet) (i.stress packet σ T.null) z:S)‖ ≤ ρ := by
    change ‖q-(i.stress packet σ T.null z.val.1:S)‖ ≤ ρ
    rwa [i.stress_eq packet σ T.null z.val.1 z.property.1]
  exact test z (R.inside l hz) (R.stem l) pNear C hC D₁ hD q qNear sign hsign

/-- One index works for every mark in a positive common closed ball.
Its material stem, original source, angular dimension, law and support
are the same for every member of that ball. -/
theorem frozen_on_common_ball (z : i.core ×ˢ orthogonalOutputActions Yout) :
    ∃ l : Fin R.count, ∀ w : i.core ×ˢ orthogonalOutputActions Yout,
      dist w z ≤ R.radius →
      w ∈ T.window (R.index l) ∧
      ∀ C : S →L[ℝ] Yout, ‖C-outputOrbitShape (i.shape packet) w‖ ≤ ρ →
        ∀ D₁ : Model →L[ℝ] S →L[ℝ] Yout,
          ‖D₁-outputOrbitJet (i.jet angular) w‖ ≤ ρ →
        ∀ q : S, ‖q-σ w.val.1‖ ≤ ρ →
        ∀ sign : ℝ, |sign-sg w.val.1| ≤ ρ →
          let c := T.cell (R.index l)
          let s := T.source (R.index l).val
          c.works j metric e s (μ (R.nomination l) c.d) (L (R.nomination l) c.d)
            (R.raw l C D₁) ∧
          ∀ scale : ℝ,0 ≤ scale → scale ≤ ρ →
            ∀ t ∈ L (R.nomination l) c.d,
              ρ < c.sampledStress j s.chart (R.raw l C D₁) q sign scale t := by
  obtain ⟨l,covered⟩ := R.cover z
  refine ⟨l,?_⟩
  intro w hw
  have inside := covered (Metric.mem_closedBall.mpr hw)
  exact ⟨R.inside l inside,fun C hC D₁ hD q hq sign hsign =>
    R.frozen_box l w inside C hC D₁ hD q hq sign hsign⟩

/-- A late actual output basis selects only a member of the already
finite anchored family. No additional material anchor is chosen. -/
theorem select_late_pair (z : A) (hz : z ∈ i.core)
    (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z)) :
    ∃ O : Yout →L[ℝ] Yout, ∃ orth : O ∈ orthogonalOutputActions Yout,
      ∃ l : Fin R.count,
        Metric.closedBall (⟨(z,O),hz,orth⟩ : i.core ×ˢ orthogonalOutputActions Yout)
          R.radius ⊆ R.window l ∧
        let fr := completeObservationMap late (RefNormal (mat z)) basis
        outputOrbitShape (i.shape packet) (z,O) = fr.comp (packet z) ∧
          outputOrbitJet (i.jet angular) (z,O) =
            ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z) := by
  obtain ⟨O,orth,Ceq,Deq⟩ := i.late_pair packet angular z hz late basis
  obtain ⟨l,covered⟩ := R.cover ⟨(z,O),hz,orth⟩
  exact ⟨O,orth,l,covered,Ceq,Deq⟩

/-- The physically named complete pair is sampled with an early
anchor. This is a producer for a new family elected from this finite
list; it is not an identity replacing a previously selected stem. -/
theorem selected_late_box (z : A) (hz : z ∈ i.core)
    (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n)))
    (basis : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] RefNormal (mat z)) :
    let fr := completeObservationMap late (RefNormal (mat z)) basis
    let C₀ := fr.comp (packet z)
    let D₀ := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
    ∃ O : Yout →L[ℝ] Yout, ∃ orth : O ∈ orthogonalOutputActions Yout,
      ∃ l : Fin R.count,
        (⟨(z,O),hz,orth⟩ : i.core ×ˢ orthogonalOutputActions Yout) ∈ R.window l ∧
        ((T.source (R.index l).val).stress : S)=σ (R.nomination l).val ∧
        (T.source (R.index l).val).sign=sg (R.nomination l).val ∧
        ∀ C : S →L[ℝ] Yout,‖C-C₀‖≤ρ →
          ∀ D₁ : Model →L[ℝ] S →L[ℝ] Yout,‖D₁-D₀‖≤ρ →
          ∀ q : S,‖q-σ z‖≤ρ → ∀ sign : ℝ,|sign-sg z|≤ρ →
            let c := T.cell (R.index l)
            let s := T.source (R.index l).val
            c.works j metric e s (μ (R.nomination l) c.d) (L (R.nomination l) c.d)
              (R.raw l C D₁) ∧
            ∀ scale : ℝ,0≤scale → scale≤ρ → ∀ t∈L (R.nomination l) c.d,
              ρ<c.sampledStress j s.chart (R.raw l C D₁) q sign scale t := by
  intro fr C₀ D₀
  obtain ⟨O,orth,l,covered,Ceq,Deq⟩ := R.select_late_pair z hz late basis
  let mark : i.core ×ˢ orthogonalOutputActions Yout := ⟨(z,O),hz,orth⟩
  have member : mark∈R.window l :=
    covered (Metric.mem_closedBall_self R.positive.le)
  refine ⟨O,orth,l,member,R.source_stress l,R.source_sign l,?_⟩
  intro C hC D₁ hD q hq sign hsign
  apply R.frozen_box l mark member C _ D₁ _ q hq sign hsign
  · change ‖C-outputOrbitShape (i.shape packet) (z,O)‖≤ρ
    rwa [Ceq]
  · change ‖D₁-outputOrbitJet (i.jet angular) (z,O)‖≤ρ
    rwa [Deq]

/-- The original Haar spectral estimate and the actual Gaussian node
use the same frozen stem and the original cell-nominated measure.
No angular resampling is performed in this conclusion. -/
theorem frozen_haar_box (l : Fin R.count)
    (z : i.core ×ˢ orthogonalOutputActions Yout) (hz : z ∈ R.window l)
    (C : S →L[ℝ] Yout) (hC : ‖C-outputOrbitShape (i.shape packet) z‖ ≤ ρ)
    (D₁ : Model →L[ℝ] S →L[ℝ] Yout)
    (hD : ‖D₁-outputOrbitJet (i.jet angular) z‖ ≤ ρ)
    (q : S) (hq : ‖q-σ z.val.1‖ ≤ ρ)
    (sign : ℝ) (hsign : |sign-sg z.val.1| ≤ ρ) :
    let c := T.cell (R.index l)
    let s := T.source (R.index l).val
    let raw₀ := R.raw l C D₁
    let law := μ (R.nomination l) c.d
    let support := L (R.nomination l) c.d
    c.works j metric e s law support raw₀ ∧
      ∀ a : ℝ,0<a → a≤ρ →
        let take := fun t : NativeMarkSource 96 c.d => (raw₀,c.sectionPoint raw₀+a • t)
        let angle := fun t => s.chart (1,c.angle (take t))
        let rate := fun t => nativePhysicalRatio j metric e C D₁ (angle t) (c.right (take t))
          (c.left (take t)) (c.hessian (take t))
        let pair := fun t => nativePhysicalPair j metric e C D₁ (angle t) (c.right (take t)) (c.left (take t))
        (∀ t∈support,ρ<sign*mixedStressCovector j (angle t) (angle t) q ∧
          finrank ℝ (mixedStressPencil j C (angle t)).ker=2 ∧
          c.inverse (c.angle (take t))=(take t).2 ∧
          NativePhysicalSampleAt j metric e C D₁ (angle t) (c.right (take t))
            (c.left (take t)) (c.hessian (take t)) ∧
          (phaseImaginaryWeight (c.hessian (take t))).PosDef ∧
          (phaseRowGram (pair t).1 (pair t).2).PosDef) ∧
        ∀ K : Set (NativeMarkSource 96 c.d),MeasurableSet K → K⊆support →
          ∀ (w : NativeMarkSource 96 c.d→ENNReal) (Dens : ℝ≥0),
            (w≤ᵐ[law.restrict K] fun _ => (Dens:ENNReal)) →
            let ν := (law.restrict K).withDensity w
            AEMeasurable rate ν ∧ ν.map rate≤
              ((Dens:ENNReal)*ENNReal.ofReal (c.constant/a)) • volume ∧
            (∀ᵐ t ∂ν,Irrational (rate t) ∧
              OpenedScalarCorrection e (angle t) (c.hessian (take t)) (pair t).1 (pair t).2) ∧
            ∀ δ : ℝ,0≤δ → δ≤1 →
              ν {t | ∃ v : ℕ,0<v ∧ ∃ b : ℤ,
                |(v:ℝ)*rate t-(b:ℝ)|<δ/(v:ℝ)^2} ≤
                (Dens:ENNReal)*ENNReal.ofReal (c.constant/a)*
                  ENNReal.ofReal (4*(2*(c.cutoff:ℝ)+3)*δ) := by
  have close : dist (R.stem l) z.val≤ρ :=
    (R.stem_near l z hz).le.trans (by linarith [T.positive])
  exact T.haar_box (R.index l) z (R.inside l hz) (R.stem l) close
    C hC D₁ hD q hq sign hsign

end AnchoredFamily

end ReferenceOutputRoom.SamplingTemplate

#print axioms ReferenceOutputRoom.sampling_template
#print axioms ReferenceOutputRoom.SamplingTemplate.selected_late_box
#print axioms ReferenceOutputRoom.SamplingTemplate.haar_box
#print axioms ReferenceOutputRoom.SamplingTemplate.anchored_family
#print axioms ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.frozen_on_common_ball
#print axioms ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.selected_late_box
#print axioms ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.frozen_haar_box

end ReferenceSampling

#print axioms finite_actual_reference_rooms
#print axioms ReferenceOutputRoom.late_pair
#print axioms compact_original_reference_sampling
#print axioms finite_original_signed_reference_sampling
#print axioms ReferenceOutputRoom.sampled_at_late_pair
#print axioms ReferenceOutputRoom.serves_late_jet
#print axioms ReferenceOutputRoom.servesNear_late_jet
#print axioms ReferenceOutputRoom.servesNear.open_patch
#print axioms ReferenceOutputRoom.serves.spectral_haar
#print axioms ReferenceOutputRoom.serves.exists_signed_irrational_node

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths


namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Module Topology MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise ComplexOrder NNReal ENNReal

section TwoRadialDeterminant

open CriticalEmbedding.NewBatch07.Sublevel
open scoped Polynomial

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The constant interfering covector is the third variable evaluated
at one. The first and second variables carry the two fresh radii. -/
def nativeRadialDetPolynomial (A B K : Matrix J J ℝ) : MvPolynomial (Fin 3) ℝ :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.C (B i j)*MvPolynomial.X (0 : Fin 3)+
    MvPolynomial.C (A i j)*MvPolynomial.X 1+
    MvPolynomial.C (K i j)*MvPolynomial.X 2)

private theorem native_homogeneous_det {ι₀ : Type*} (P : Matrix J J (MvPolynomial ι₀ ℝ))
    (linear : ∀i j,(P i j).IsHomogeneous 1) : P.det.IsHomogeneous (Fintype.card J) := by
  classical
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro perm _
  have prod := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i=>P (perm i) i)
    (fun _ : J => 1) (fun i _=>linear (perm i) i)
  simpa using prod.C_mul ((Equiv.Perm.sign perm : ℤ) : ℝ)

theorem nativeRadialDetPolynomial_homogeneous (A B K : Matrix J J ℝ) :
    (nativeRadialDetPolynomial A B K).IsHomogeneous (Fintype.card J) := by
  unfold nativeRadialDetPolynomial
  apply native_homogeneous_det
  intro i j
  exact ((MvPolynomial.isHomogeneous_C_mul_X _ _).add
    (MvPolynomial.isHomogeneous_C_mul_X _ _)).add (MvPolynomial.isHomogeneous_C_mul_X _ _)

theorem nativeRadialDetPolynomial_eval (A B K : Matrix J J ℝ) (x y k : ℝ) :
    MvPolynomial.eval ![y,x,k] (nativeRadialDetPolynomial A B K)=(x • A+y • B+k • K).det := by
  rw [nativeRadialDetPolynomial,RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply,smul_eq_mul] <;> ring

private theorem native_bivariate_ext {P Q : Polynomial (Polynomial ℝ)}
    (h : ∀x y : ℝ,(P.map (Polynomial.evalRingHom x)).eval y=
      (Q.map (Polynomial.evalRingHom x)).eval y) : P=Q := by
  apply Polynomial.ext
  intro j
  apply Polynomial.funext
  intro x
  have p := congrArg (fun f : ℝ[X] => f.coeff j) (Polynomial.funext (h x))
  simpa only [Polynomial.coeff_map,Polynomial.coe_evalRingHom] using p

private def nativeRadialDetLine (A B : Matrix J J ℝ) : ℝ[X] :=
  Matrix.det (Matrix.of fun i j=>Polynomial.C (A i j)+Polynomial.C (B i j)*Polynomial.X)

private theorem nativeRadialDetLine_eval (A B : Matrix J J ℝ) (t : ℝ) :
    (nativeRadialDetLine A B).eval t=(A+t • B).det := by
  change Polynomial.evalRingHom t _=_
  rw [nativeRadialDetLine,RingHom.map_det]
  congr 1
  ext i j
  change (Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X).eval t =
    A i j + t * B i j
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,
    Polynomial.eval_X,mul_comm]

private theorem native_second_coeff (p : ℝ[X]) :
    p.derivative.derivative.eval 0 = 2 * p.coeff 2 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,Polynomial.coeff_derivative]
  norm_num <;> ring

private theorem nativeRadialDetLine_second (A B : Matrix J J ℝ) :
    deriv (fun t => deriv (fun s : ℝ => (A+s • B).det) t) 0=
      2*(nativeRadialDetLine A B).coeff 2 := by
  let p := nativeRadialDetLine A B
  have f : (fun s : ℝ => (A+s • B).det)=(fun s => p.eval s) := funext (fun s=>(nativeRadialDetLine_eval A B s).symm)
  rw [f,show (fun t => deriv (fun s => p.eval s) t)=(fun t => p.derivative.eval t)
    from funext (fun t=>(p.hasDerivAt t).deriv),(p.derivative.hasDerivAt 0).deriv]
  exact native_second_coeff p

/-- Coefficient with the two outer exponents exhausting the determinant
degree. Specializing the interfering variables has no effect on this
coefficient. The inner direction occurs (n-2) times and the outer
direction twice. -/
theorem nativeRadialDetPolynomial_top (A B K : Matrix J J ℝ) (two : 2≤Fintype.card J)
    (tail : Fin 1→ℝ) :
    (((partialEvalBivariate (nativeRadialDetPolynomial A B K) (RingHom.id ℝ) tail).coeff 2).coeff
      (Fintype.card J-2))=deriv (fun t => deriv (fun s : ℝ => (A+s • B).det) t) 0/2 := by
  classical
  let n₀ := Fintype.card J
  let Q := nativeRadialDetPolynomial A B K
  let line := nativeRadialDetLine A B
  let q : MvPolynomial (Fin 2) ℝ :=
    Matrix.det (Matrix.of fun i j => MvPolynomial.C (B i j)*MvPolynomial.X (0 : Fin 2)+
      MvPolynomial.C (A i j)*MvPolynomial.X 1)
  have degree : Q.totalDegree≤2+(n₀-2) := by
    simpa only [show 2+(n₀-2)=n₀ by dsimp [n₀]; omega] using
      (nativeRadialDetPolynomial_homogeneous A B K).totalDegree_le
  have homog : q.IsHomogeneous n₀ := by
    dsimp only [q,n₀]
    apply native_homogeneous_det
    intro i j
    exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have dehom : MvPolynomial.aeval ![Polynomial.X,(1 : ℝ[X])] q=line := by
    dsimp only [q,line,nativeRadialDetLine]
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply,add_comm]
  have atZero : partialEvalBivariate Q (RingHom.id ℝ) (0 : Fin 1→ℝ)=
      partialEvalBivariate q (RingHom.id ℝ) (0 : Fin 0→ℝ) := by
    apply native_bivariate_ext
    intro x y
    rw [eval_partialEvalBivariate,eval_partialEvalBivariate,
      MvPolynomial.eval₂_id,MvPolynomial.eval₂_id]
    have key : Fin.cons y (Fin.cons x (0 : Fin 1→ℝ))= ![y,x,0] := by
      funext i; fin_cases i <;> rfl
    rw [key,nativeRadialDetPolynomial_eval,zero_smul,add_zero]
    dsimp only [q]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.map_apply,smul_eq_mul] <;> ring
  change ((partialEvalBivariate Q _ tail).coeff 2).coeff (n₀-2)=_
  rw [coeff_partialEvalBivariate_eq_of_totalDegree_le Q 2 (n₀-2) degree _ tail 0,atZero,
    coeff_partialEvalBivariate,MvPolynomial.eval₂_id,MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_eq,MvPolynomial.finSuccEquiv_coeff_coeff,
    MvPolynomial.finSuccEquiv_coeff_coeff,←Polynomial.homogenize_eq_of_isHomogeneous homog dehom,
    Polynomial.coeff_homogenize,nativeRadialDetLine_second]
  have h : 2+(n₀-2)=n₀ := by dsimp [n₀]; omega
  have second : (Finsupp.cons 2 (Finsupp.cons (n₀-2) (0 : Fin 0 →₀ ℕ))) (1 : Fin 2) = n₀-2 := by
    have atSucc {d : ℕ} (v : ℕ) (f : Fin d →₀ ℕ) (i : Fin d) :
        Finsupp.cons v f i.succ = f i := by
      first | rfl | (simp; done) | simp [Finsupp.cons]
    exact (atSucc 2 (Finsupp.cons (n₀-2) (0 : Fin 0 →₀ ℕ)) (0 : Fin 1)).trans (by simp)
  simp [second,h,line]

/-- Rescaling the two surviving letters pays their actual multiplicities
in the top determinant coefficient. The other letters only enter the
tail matrix. -/
theorem nativeRadialDetPolynomial_weighted_top (A B K : Matrix J J ℝ)
    (two : 2≤Fintype.card J) (a b : ℝ) (ha : a≠0) (tail : Fin 1→ℝ) :
    (((partialEvalBivariate (nativeRadialDetPolynomial (a • A) (b • B) K)
        (RingHom.id ℝ) tail).coeff 2).coeff (Fintype.card J-2)) =
      a^(Fintype.card J-2)*b^2*(deriv (fun t => deriv (fun s : ℝ => (A+s • B).det) t) 0/2) := by
  let p := nativeRadialDetLine A B
  let n₀ := Fintype.card J
  let f := fun s : ℝ => (a • A+s • (b • B)).det
  have law (s : ℝ) : f s=a^n₀*p.eval ((b/a)*s) := by
    dsimp only [f,p]
    rw [nativeRadialDetLine_eval,←Matrix.det_smul]
    congr 1
    ext i j
    simp [smul_eq_mul]
    field_simp [ha] <;> ring
  have slope (t : ℝ) : HasDerivAt (fun s : ℝ => (b/a)*s) (b/a) t := by
    simpa using ((hasDerivAt_id t).const_mul (b/a))
  have first (t : ℝ) : deriv f t=a^n₀*(p.derivative.eval ((b/a)*t)*(b/a)) := by
    rw [show f=(fun s => a^n₀*p.eval ((b/a)*s)) from funext law]
    exact (((p.hasDerivAt _).comp t (slope t)).const_mul _).deriv
  have second : deriv (fun t => deriv f t) 0 =
      a^n₀*(p.derivative.derivative.eval 0*(b/a)*(b/a)) := by
    rw [show (fun t=>deriv f t)=(fun t=>a^n₀*(p.derivative.eval ((b/a)*t)*(b/a))) from funext first]
    simpa using ((((p.derivative.hasDerivAt _).comp 0 (slope 0)).mul_const (b/a)).const_mul (a^n₀)).deriv
  rw [nativeRadialDetPolynomial_top _ _ _ two]
  change deriv (fun t=>deriv f t) 0/2=_
  rw [second,nativeRadialDetLine_second]
  have hp := native_second_coeff p
  have power : a^n₀=a^(n₀-2)*a^2 := by rw [←pow_add,Nat.sub_add_cancel two]
  rw [hp,power]
  dsimp only [p,n₀]
  field_simp [ha] <;> ring

private theorem native_line_second_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X→ℝ) (smooth : ContDiff ℝ ∞ F) (u v : X) :
    deriv (fun t => deriv (fun s : ℝ=>F (u+s • v)) t) 0 =
      (fderiv ℝ (fderiv ℝ F) u v) v := by
  let path := fun s : ℝ=>u+s • v
  have hp (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using (((hasDerivAt_id t).smul_const v).const_add u)
  have df (t : ℝ) : deriv (fun s : ℝ=>F (u+s • v)) t = fderiv ℝ F (path t) v :=
    (((smooth.differentiable (by simp) (path t)).hasFDerivAt).comp_hasDerivAt t (hp t)).deriv
  rw [show (fun t=>deriv (fun s : ℝ=>F (u+s • v)) t)=(fun t=>fderiv ℝ F (path t) v) from funext df]
  have step := (((smooth.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (path 0)).hasFDerivAt).comp_hasDerivAt 0 (hp 0)
  let e : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  simpa [path,e,Function.comp_def] using (e.hasFDerivAt.comp_hasDerivAt 0 step).deriv

/-- The matrix in the registered kernel determinant, with the chart
inclusion and the two bases already fixed. A pencil matrix entry is
linear in the observed covector. -/
def nativeRegisteredPencilMatrix {V S : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (β : J→StrongDual ℝ V) (rows : J→S)
    (ξ : StrongDual ℝ V) : Matrix J J ℝ :=
  fun i l => coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S) (β l) (rows i)

private theorem native_smooth_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X → Matrix J J ℝ) (entry : ∀ i l, ContDiff ℝ ∞ (fun z => A z i l)) :
    ContDiff ℝ ∞ (fun z => (A z).det) := by
  have smoothProd (σ : Equiv.Perm J) (s : Finset J) :
      ContDiff ℝ ∞ (fun z => ∏ i ∈ s, A z (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : X => (1 : ℝ)))
    | insert i s hi ih => simpa only [Finset.prod_insert hi] using (entry (σ i) i).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (smoothProd σ Finset.univ)

#print axioms native_smooth_det

/-- Genuine bivariate radial polynomial for the original signed matrix
determinant. Its top coefficient is the Hessian of this same pencil
matrix in the second fresh direction, even in the presence of an
arbitrary fixed covector from the other letters. -/
theorem nativeRegisteredPencilMatrix_two_radii {V S : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (β : J→StrongDual ℝ V) (rows : J→S)
    (two : 2≤Fintype.card J) (u v interference : StrongDual ℝ V) (a b : ℝ) (ha : a≠0) :
    let mat := nativeRegisteredPencilMatrix j β rows
    let p := fun ξ=> (mat ξ).det
    let Q := nativeRadialDetPolynomial (a • mat u) (b • mat v) (mat interference)
    Q.totalDegree≤Fintype.card J ∧
      (∀x y:ℝ,MvPolynomial.eval ![y,x,1] Q=p (interference+(x*a) • u+(y*b) • v)) ∧
      ∀tail:Fin 1→ℝ,((partialEvalBivariate Q (RingHom.id ℝ) tail).coeff 2).coeff (Fintype.card J-2)=
        a^(Fintype.card J-2)*b^2*((fderiv ℝ (fderiv ℝ p) u v) v/2) := by
  intro mat p Q
  have sm : ContDiff ℝ ∞ p := by
    refine native_smooth_det mat ?_
    intro i l
    let col : S →L[ℝ] V := contractionKernelCovectorOperator j.toLinearMap (β l)
    change ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ (col (rows i)))
    have cov : ContDiff ℝ ∞ (fun ξ : StrongDual ℝ V => ξ) := contDiff_id
    exact cov.clm_apply contDiff_const
  have line (s : ℝ) : mat (u+s • v)=mat u+s • mat v := by
    ext i l
    simp [mat,nativeRegisteredPencilMatrix,mixedStressCovector,smul_eq_mul]
  refine ⟨(nativeRadialDetPolynomial_homogeneous _ _ _).totalDegree_le,?_,?_⟩
  · intro x y
    rw [nativeRadialDetPolynomial_eval,one_smul]
    congr 1
    ext i l
    simp [mat,nativeRegisteredPencilMatrix,mixedStressCovector,smul_eq_mul] <;> ring
  · intro tail
    rw [nativeRadialDetPolynomial_weighted_top _ _ _ two a b ha tail,
      ←native_line_second_fderiv p sm u v]
    simp only [p,line]

/-- Factoring the two bottom rows of the actual corank-two matrix
extracts both powers of the radial parameter. Setting it to zero leaves
a block triangular determinant with diagonal blocks `A` and `V`. -/
theorem nativeRadialDetLine_corank_two (A E : Matrix J J ℝ) (F : Matrix J (Fin 2) ℝ)
    (G : Matrix (Fin 2) J ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) :
    let center := Matrix.fromBlocks A (0 : Matrix J (Fin 2) ℝ) (0 : Matrix (Fin 2) J ℝ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ)
    let direction := Matrix.fromBlocks E F G V
    deriv (fun t=>deriv (fun s : ℝ=>(center+s • direction).det) t) 0=2*(A.det*V.det) := by
  classical
  intro center direction
  let top : Matrix (J⊕Fin 2) (J⊕Fin 2) ℝ[X] :=
    Matrix.fromBlocks (fun i j=>Polynomial.C (A i j)+Polynomial.X*Polynomial.C (E i j))
      (fun i j=>Polynomial.X*Polynomial.C (F i j))
      (fun i j=>Polynomial.C (G i j)) (fun i j=>Polynomial.C (V i j))
  let diag : J⊕Fin 2→ℝ[X] := Sum.elim (fun _=>1) (fun _=>Polynomial.X)
  have factor : nativeRadialDetLine center direction=Polynomial.X^2*top.det := by
    have entry : (Matrix.of fun i j => Polynomial.C (center i j) + Polynomial.C (direction i j) * Polynomial.X) =
        Matrix.of (fun i j => diag i * top i j) := by
      apply Matrix.ext
      intro i j
      rcases i with i|i <;> rcases j with j|j
      · change Polynomial.C (A i j) + Polynomial.C (E i j) * Polynomial.X =
          1 * (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (E i j))
        rw [one_mul, mul_comm (Polynomial.C (E i j))]
      · change Polynomial.C (0 : ℝ) + Polynomial.C (F i j) * Polynomial.X =
          1 * (Polynomial.X * Polynomial.C (F i j))
        rw [map_zero, zero_add, one_mul, mul_comm]
      · change Polynomial.C (0 : ℝ) + Polynomial.C (G i j) * Polynomial.X =
          Polynomial.X * Polynomial.C (G i j)
        rw [map_zero, zero_add, mul_comm]
      · change Polynomial.C (0 : ℝ) + Polynomial.C (V i j) * Polynomial.X =
          Polynomial.X * Polynomial.C (V i j)
        rw [map_zero, zero_add, mul_comm]
    rw [nativeRadialDetLine,entry,Matrix.det_mul_column,Fintype.prod_sum_type]
    simp [diag,Fin.prod_univ_two,pow_two]
  have eval : top.det.eval 0=A.det*V.det := by
    change Polynomial.evalRingHom 0 top.det=_
    rw [RingHom.map_det]
    have atZero : (Polynomial.evalRingHom (0:ℝ)).mapMatrix top=Matrix.fromBlocks A (0 : Matrix J (Fin 2) ℝ) G V := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · change Polynomial.eval 0 (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (E i j)) = A i j
        simp
      · change Polynomial.eval 0 (Polynomial.X * Polynomial.C (F i j)) = (0 : ℝ)
        simp
      · change Polynomial.eval 0 (Polynomial.C (G i j)) = G i j
        simp
      · change Polynomial.eval 0 (Polynomial.C (V i j)) = V i j
        simp
    rw [atZero,Matrix.det_fromBlocks_zero₁₂]
  rw [nativeRadialDetLine_second,factor,Polynomial.coeff_X_pow_mul',if_pos le_rfl,
    Nat.sub_self,Polynomial.coeff_zero_eq_eval_zero,eval]

open GlobalEmbedding.Upgrade in
private def nativeSchurSourceCoordinates {X W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (B : X→L[ℝ]W) : (B.range × B.ker) ≃ₗ[ℝ] X where
  toFun p := rankQRangeSection B p.1+(p.2:X)
  invFun x := (B.rangeRestrict x,rankQKernelProjection B x)
  map_add' p q := by simp <;> abel
  map_smul' t p := by simp [smul_add]
  right_inv x := by
    change rankQRangeSection B (B.rangeRestrict x) + (rankQKernelProjection B x : X) = x
    change rankQRangeSection B (B.rangeRestrict x) + (x - rankQRangeSection B (B.rangeRestrict x)) = x
    abel
  left_inv p := by
    have h : B.rangeRestrict (rankQRangeSection B p.1 + (p.2 : X)) = p.1 := by
      apply Subtype.ext
      change B (rankQRangeSection B p.1+(p.2:X))=(p.1:W)
      rw [map_add,rankQRangeSection_apply,show B (p.2:X)=0 from p.2.property,add_zero]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change (rankQRangeSection B p.1 + (p.2 : X)) -
        rankQRangeSection B (B.rangeRestrict (rankQRangeSection B p.1 + (p.2 : X))) = (p.2 : X)
      rw [h]
      abel

private theorem native_det_basis_factor {X W I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup W] [Module ℝ W]
    (b₁ : Basis I ℝ X) (b₂ : Basis I ℝ W) (a₁ : Basis K ℝ X) (a₂ : Basis K ℝ W) :
    ∃ c : ℝ,c≠0 ∧ ∀T:X→ₗ[ℝ]W,(LinearMap.toMatrix b₁ b₂ T).det=
      c*(LinearMap.toMatrix a₁ a₂ T).det := by
  classical
  let link := a₁.equiv a₂ (Equiv.refl K)
  let mat := LinearMap.toMatrix b₁ b₂ link.toLinearMap
  have unit : mat.det≠0 := by
    have inv : mat*LinearMap.toMatrix b₂ b₁ link.symm.toLinearMap=1 := by
      change LinearMap.toMatrix b₁ b₂ link.toLinearMap * _=_
      rw [←LinearMap.toMatrix_comp b₂ b₁ b₂]
      have eqId : link.toLinearMap.comp link.symm.toLinearMap=LinearMap.id := by
        ext w; exact link.apply_symm_apply w
      rw [eqId,LinearMap.toMatrix_id]
    have h := congrArg Matrix.det inv
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact fun hz=>by simp [hz] at h
  refine ⟨mat.det,unit,?_⟩
  intro T
  let H := link.symm.toLinearMap.comp T
  have back : link.toLinearMap.comp H=T := by ext x; exact link.apply_symm_apply _
  rw [←back,LinearMap.toMatrix_comp b₁ b₁ b₂,Matrix.det_mul]
  congr 1
  rw [LinearMap.toMatrix_comp a₁ a₁ a₂]
  have ident : LinearMap.toMatrix a₁ a₂ link.toLinearMap=1 := by
    ext i l
    simp [link,LinearMap.toMatrix_apply,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [ident,one_mul,LinearMap.det_toMatrix,LinearMap.det_toMatrix]

/-- At a two-dimensional kernel a surjective normal differential supplies
an actual direction with nonzero determinant Hessian. Both input and
output bases of the requested determinant are arbitrary. -/
theorem native_pencil_hessian_of_normal_onto {X W E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b₁ : Basis J ℝ X) (b₂ : Basis J ℝ W) (L : E→L[ℝ](X→L[ℝ]W)) (u : E)
    (kernel : finrank ℝ (L u).ker=2)
    (onto : Function.Surjective ((rankQNormalBlock (L u)).comp L)) :
    let p := fun ξ=> (LinearMap.toMatrix b₁ b₂ (L ξ).toLinearMap).det
    ∃v:E,(fderiv ℝ (fderiv ℝ p) u v) v≠0 := by
  classical
  intro p
  let B := L u
  have dim : finrank ℝ X=finrank ℝ W := (Module.finrank_eq_card_basis b₁).trans (Module.finrank_eq_card_basis b₂).symm
  have cokernel : finrank ℝ B.rangeᗮ=2 := by
    have h := B.toLinearMap.finrank_range_add_finrank_ker
    have h' := B.range.finrank_add_finrank_orthogonal
    change finrank ℝ B.range+finrank ℝ B.ker=finrank ℝ X at h
    change finrank ℝ B.ker=2 at kernel
    omega
  let br := Module.finBasis ℝ B.range
  let bk := Module.finBasisOfFinrankEq ℝ B.ker kernel
  let bc := Module.finBasisOfFinrankEq ℝ B.rangeᗮ cokernel
  let src := nativeSchurSourceCoordinates B
  let dst := B.range.prodEquivOfIsCompl B.rangeᗮ B.range.isCompl_orthogonal
  let bs := (br.prod bk).map src
  let bt := (br.prod bc).map dst
  have split (w : W) : dst.symm w=(B.range.orthogonalProjectionOnto w,B.rangeᗮ.orthogonalProjectionOnto w) := by
    apply dst.injective
    rw [dst.apply_symm_apply]
    exact (B.range.starProjection_add_starProjection_orthogonal w).symm
  let V := (bk.equiv bc (Equiv.refl _)).toContinuousLinearEquiv
  obtain ⟨v,hv⟩ := onto V.toContinuousLinearMap
  have normal : rankQBlockD B (L v)=V.toContinuousLinearMap := hv
  let mat := fun T : X→L[ℝ] W => LinearMap.toMatrix bs bt T.toLinearMap
  have blocks (T : X→L[ℝ] W) : mat T=Matrix.fromBlocks
      (LinearMap.toMatrix br br (rankQBlockA B T).toLinearMap)
      (LinearMap.toMatrix bk br (rankQBlockN B T).toLinearMap)
      (LinearMap.toMatrix br bc (rankQBlockM B T).toLinearMap)
      (LinearMap.toMatrix bk bc (rankQBlockD B T).toLinearMap) := by
    ext i l
    rcases i with i|i <;> rcases l with l|l <;>
      simp [mat,bs,bt,LinearMap.toMatrix_apply,Module.Basis.map,Module.Basis.prod_apply,src,
        nativeSchurSourceCoordinates,split,rankQBlockA,rankQBlockN,rankQBlockM,rankQBlockD]
  have initial : mat B=Matrix.fromBlocks 1 0 0 0 := by rw [blocks]; simp [LinearMap.toMatrix_id]
  have identity : LinearMap.toMatrix bk bc V.toLinearMap=1 := by
    ext i l
    simp [V,LinearMap.toMatrix_apply,Matrix.one_apply,Finsupp.single_apply,eq_comm]
  have slope := blocks (L v)
  rw [normal,show V.toContinuousLinearMap.toLinearMap=V.toLinearMap from rfl,identity] at slope
  obtain ⟨c,hc,changeBasis⟩ := native_det_basis_factor b₁ b₂ bs bt
  have eqn (s:ℝ) : p (u+s • v)=c*(mat B+s • mat (L v)).det := by
    change (LinearMap.toMatrix b₁ b₂ (L (u+s • v)).toLinearMap).det=_
    rw [changeBasis]
    congr 2
    ext i l
    simp [mat,B,LinearMap.toMatrix_apply]
  have sm : ContDiff ℝ ∞ p := by
    let coord (i l : J) : (X→L[ℝ]W) →L[ℝ] ℝ :=
      (b₂.coord i).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ W (b₁ l))
    refine native_smooth_det (fun ξ => LinearMap.toMatrix b₁ b₂ (L ξ).toLinearMap) ?_
    intro i l
    simp only [LinearMap.toMatrix_apply]
    change ContDiff ℝ ∞ (fun ξ => coord i l (L ξ))
    exact (coord i l).contDiff.comp L.contDiff
  refine ⟨v,?_⟩
  rw [←native_line_second_fderiv p sm u v]
  have f := nativeRadialDetLine_second (mat B) (mat (L v))
  have hh : deriv (fun t=>deriv (fun s:ℝ=>(mat B+s • mat (L v)).det) t) 0=2 := by
    rw [initial,slope,nativeRadialDetLine_corank_two,Matrix.det_one,Matrix.det_one]
    ring
  let line := nativeRadialDetLine (mat B) (mat (L v))
  have entire : (fun s : ℝ=>p (u+s • v))=(fun s=>c*line.eval s) := by
    funext s
    rw [eqn,nativeRadialDetLine_eval]
  have twice : deriv (fun t=>deriv (fun s=>c*line.eval s) t) 0=
      c*(2*line.coeff 2) := by
    rw [show (fun t=>deriv (fun s=>c*line.eval s) t)=fun t=>c*line.derivative.eval t
      from funext (fun t=>((line.hasDerivAt t).const_mul c).deriv),
      ((line.derivative.hasDerivAt 0).const_mul c).deriv]
    rw [native_second_coeff line]
  rw [entire,twice,show 2*line.coeff 2=2 from f.symm.trans hh]
  exact mul_ne_zero hc (by norm_num)

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- An actual direction detecting the second derivative of the determinant in the stated bases. -/
theorem native_registered_hessian_direction {V S N : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S→L[ℝ] N) (β : Basis J ℝ (StrongDual ℝ V))
    (rows : Basis J ℝ C.ker) (u : StrongDual ℝ V)
    (kernel : finrank ℝ (mixedStressPencil j C u).ker=2)
    (ordinary : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      (mixedStressRieszPencil j C))) :
    let p := fun ξ => (nativeRegisteredPencilMatrix j β (fun i=>(rows i:S)) ξ).det
    ∃v:StrongDual ℝ V,(fderiv ℝ (fderiv ℝ p) u v) v≠0 := by
  intro p
  let dual : Module.Dual ℝ C.ker ≃ₗ[ℝ] StrongDual ℝ C.ker := LinearMap.toContinuousLinearMap
  let sharp := (InnerProductSpace.toDual ℝ C.ker).symm
  let bt := rows.dualBasis.map (dual.trans sharp.toLinearEquiv)
  have table (ξ : StrongDual ℝ V) : LinearMap.toMatrix β bt (mixedStressRieszPencil j C ξ).toLinearMap =
      nativeRegisteredPencilMatrix j β (fun i=>(rows i:S)) ξ := by
    ext i l
    rw [LinearMap.toMatrix_apply]
    change rows.dualBasis.repr (dual.symm (sharp.symm (sharp (mixedStressPencil j C ξ (β l))))) i=_
    rw [sharp.symm_apply_apply,Module.Basis.dualBasis_repr]
    rfl
  obtain ⟨v,hv⟩ := native_pencil_hessian_of_normal_onto β bt (mixedStressRieszPencil j C) u
    ((congrArg (fun K : Submodule ℝ (StrongDual ℝ V) => finrank ℝ K)
      (mixedStressRieszPencil_ker j C u)).trans kernel) ordinary
  change (fderiv ℝ (fderiv ℝ (fun ξ=>(LinearMap.toMatrix β bt (mixedStressRieszPencil j C ξ).toLinearMap).det)) u v) v≠0 at hv
  simp only [table] at hv
  exact ⟨v,hv⟩

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 in
/-- The Hessian quadratic for the registered stress rows and both of
their given bases. Choosing the Riesz image of the dual row basis
makes the physical pencil entries literally the registered contractions. -/
theorem native_registered_hessian_quadratic_visible {V S N P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S→L[ℝ] N) (β : Basis J ℝ (StrongDual ℝ V))
    (rows : Basis J ℝ C.ker) (u : StrongDual ℝ V) (chart : (ℝ×P)≃L[ℝ]StrongDual ℝ V)
    (kernel : finrank ℝ (mixedStressPencil j C u).ker=2)
    (ordinary : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
      (mixedStressRieszPencil j C))) :
    let p := fun ξ => (nativeRegisteredPencilMatrix j β (fun i=>(rows i:S)) ξ).det
    let Q := LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) u).toLinearMap₁₂
    0<homogeneousCoefficientNorm (Q.comp chart.toLinearMap) := by
  intro p Q
  obtain ⟨v,hv⟩ := native_registered_hessian_direction j C β rows u kernel ordinary
  have nz : Q.comp chart.toLinearMap ≠ 0 := by
    intro zero
    have val := congrArg (fun q : QuadraticForm ℝ (ℝ×P) => q (chart.symm v)) zero
    apply hv
    change Q (chart (chart.symm v)) = 0 at val
    rw [chart.apply_symm_apply] at val
    exact val
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt (homogeneousCoefficientNorm_eq_zero_iff _).mp nz))

/-- The directional Hessian varies continuously with every physical row
and with the frequency. The differentiated slots hold the rows fixed. -/
theorem native_registered_hessian_continuous {V S : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (β : J→StrongDual ℝ V) (v : StrongDual ℝ V) :
    Continuous (fun z:(J→S)×StrongDual ℝ V=>
      (fderiv ℝ (fderiv ℝ (fun ξ=>(nativeRegisteredPencilMatrix j β z.1 ξ).det)) z.2 v) v) := by
  let T := (J→S)×StrongDual ℝ V
  let F := fun z:T=>(nativeRegisteredPencilMatrix j β z.1 z.2).det
  let w : T := (0,v)
  have entry (i l:J) : ContDiff ℝ ∞ (fun z:T=>nativeRegisteredPencilMatrix j β z.1 z.2 i l) := by
    let column : S →L[ℝ] V := contractionKernelCovectorOperator j.toLinearMap (β l)
    have row : ContDiff ℝ ∞ (fun z : T => z.1 i) :=
      (ContinuousLinearMap.proj i : (J → S) →L[ℝ] S).contDiff.comp contDiff_fst
    have cov : ContDiff ℝ ∞ (fun z : T => z.2) := contDiff_snd
    change ContDiff ℝ ∞ (fun z : T => z.2 (column (z.1 i)))
    exact cov.clm_apply (column.contDiff.comp row)
  have smooth : ContDiff ℝ ∞ F :=
    native_smooth_det (fun z : T => nativeRegisteredPencilMatrix j β z.1 z.2) entry
  have h := (((smooth.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuous.clm_apply
    (continuous_const (y:=w))).clm_apply (continuous_const (y:=w))
  apply h.congr
  intro z
  have slice : ContDiff ℝ ∞ (fun ξ=>F (z.1,ξ)) := smooth.comp (contDiff_const.prodMk contDiff_id)
  rw [←native_line_second_fderiv F smooth z w,
    ←native_line_second_fderiv (fun ξ=>F (z.1,ξ)) slice z.2 v]
  have line (s:ℝ) : z+s • w=(z.1,z.2+s • v) := by
    apply Prod.ext
    · change z.1 + s • (0 : J → S) = z.1
      rw [smul_zero, add_zero]
    · rfl
  simp only [line]

open CriticalEmbedding.NewBatch01 in
/-- Evaluation in a second frequency chart costs only the norm of the
coordinate outer product of the fixed test vector. -/
theorem native_hessian_chart_evaluation {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (chart : (ℝ×E)≃L[ℝ]V) (v:V) :
    ∃B:ℝ,0<B ∧ ∀Q:QuadraticForm ℝ V, |Q v|≤B*homogeneousCoefficientNorm (Q.comp chart.toLinearMap) := by
  let σ := homogeneousCoordinateEquiv E
  let x := σ (chart.symm v)
  let outer := fun ij:Fin (finrank ℝ (ℝ×E))×Fin (finrank ℝ (ℝ×E))=>x ij.1*x ij.2
  refine ⟨1+‖outer‖,by positivity,?_⟩
  intro Q
  let Q' := (Q.comp chart.toLinearMap).comp σ.symm.toLinearEquiv.toLinearMap
  have h := (quadraticCoefficientFunctional Q').le_opNorm outer
  change |Q v| ≤ (1+‖outer‖)*‖quadraticCoefficientFunctional Q'‖
  calc
    |Q v|=‖quadraticCoefficientFunctional Q' outer‖ := by
      change _=‖quadraticCoefficientFunctional Q' (fun ij=>x ij.1*x ij.2)‖
      rw [quadraticCoefficientFunctional_apply_outer]
      simp [Q',x,Real.norm_eq_abs]
    _ ≤ ‖quadraticCoefficientFunctional Q'‖*‖outer‖ := h
    _ ≤ _ := by nlinarith [norm_nonneg (quadraticCoefficientFunctional Q')]

open CriticalEmbedding.NewBatch01 in
/-- All actual changes of the second material chart with the stated
inverse bound share one evaluation constant in the original second
chart. The determinant and the first test vector stay fixed. -/
theorem native_hessian_chart_evaluation_uniform {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (chart:(ℝ×E)≃L[ℝ]V) (v:V) (A:ℝ) (nonneg:0≤A) :
    ∃B:ℝ,0<B ∧ ∀T:V≃L[ℝ]V,‖T.symm.toContinuousLinearMap‖≤A →
      ∀Q:QuadraticForm ℝ V, |Q v|≤B*homogeneousCoefficientNorm (Q.comp (chart.trans T).toLinearMap) := by
  let e := homogeneousCoordinateEquiv E
  let M := ‖e.toContinuousLinearMap‖*(‖chart.symm.toContinuousLinearMap‖*(A*‖v‖))
  refine ⟨1+M^2,by positivity,?_⟩
  intro T bound Q
  let x := e (chart.symm (T.symm v))
  let outer := fun ij:Fin (finrank ℝ (ℝ×E)) × Fin (finrank ℝ (ℝ×E))=>x ij.1*x ij.2
  let Q' := (Q.comp (chart.trans T).toLinearMap).comp e.symm.toLinearEquiv.toLinearMap
  have normX : ‖x‖≤M :=
    (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((chart.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((T.symm.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right bound (norm_nonneg v))) (norm_nonneg _))) (norm_nonneg _))
  have normOuter : ‖outer‖≤M^2 := by
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg M)).mpr
    intro ij
    change ‖x ij.1*x ij.2‖≤M^2
    rw [norm_mul,pow_two]
    exact mul_le_mul ((norm_le_pi_norm x ij.1).trans normX) ((norm_le_pi_norm x ij.2).trans normX)
      (norm_nonneg _) ((norm_nonneg _).trans normX)
  change |Q v|≤(1+M^2)*‖quadraticCoefficientFunctional Q'‖
  calc
    |Q v|=‖quadraticCoefficientFunctional Q' outer‖ := by
      change _=‖quadraticCoefficientFunctional Q' (fun ij=>x ij.1*x ij.2)‖
      rw [quadraticCoefficientFunctional_apply_outer]
      simp [Q',x,Real.norm_eq_abs]
    _ ≤ ‖quadraticCoefficientFunctional Q'‖*‖outer‖ :=
      (quadraticCoefficientFunctional Q').le_opNorm outer
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left normOuter (norm_nonneg (quadraticCoefficientFunctional Q')),
        norm_nonneg (quadraticCoefficientFunctional Q')]

/-- The determinant multiplier for a second registered kernel frame
and a second dual basis is exact at every frequency. -/
theorem nativeRegisteredPencilMatrix_change {V S:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S≃ₗ[ℝ]SymmetricSquare V) (β β':J→StrongDual ℝ V) (rows rows':J→S)
    (A B:Matrix J J ℝ)
    (changeRows:∀i,rows' i=∑k,A i k • rows k)
    (changeCov:∀l,β' l=∑k,B k l • β k) (ξ:StrongDual ℝ V) :
    (nativeRegisteredPencilMatrix j β' rows' ξ).det=
      (A.det*B.det)*(nativeRegisteredPencilMatrix j β rows ξ).det := by
  classical
  have mat : nativeRegisteredPencilMatrix j β' rows' ξ=A*(nativeRegisteredPencilMatrix j β rows ξ)*B := by
    ext i l
    let read := coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)
    simp only [Matrix.mul_apply]
    change read (β' l) (rows' i) = ∑ t, (∑ k, A i k * read (β t) (rows k)) * B t l
    rw [changeCov l, _root_.map_sum, ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul, ContinuousLinearMap.smul_apply, changeRows i, _root_.map_sum]
    simp only [map_smul, smul_eq_mul]
    exact mul_comm _ _
  rw [mat,Matrix.det_mul,Matrix.det_mul]
  ring

/-- A changed registered basis retains the original coefficient floor
times its actual determinant multiplier. This applies also to a
basis change varying from one observation point to the next. -/
theorem native_registered_hessian_change_price {W V:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (chart:(ℝ×W)≃L[ℝ]V) (p q:V→ℝ) (sm:ContDiff ℝ ∞ p) (L:ℝ)
    (eqn:∀ξ,q ξ=L*p ξ) (u:V) :
    let quat:=fun (f:V→ℝ)=>LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ f) u).toLinearMap₁₂
    homogeneousCoefficientNorm ((quat q).comp chart.toLinearMap)=
      |L| * homogeneousCoefficientNorm ((quat p).comp chart.toLinearMap) := by
  intro quat
  have first : fderiv ℝ q=fun ξ=>L • fderiv ℝ p ξ := by
    funext ξ
    have same : q=fun z=>L • p z := funext eqn
    rw [same]
    exact ((sm.differentiable (by simp) ξ).hasFDerivAt.const_smul L).fderiv
  have second : fderiv ℝ (fderiv ℝ q) u=L • fderiv ℝ (fderiv ℝ p) u := by
    rw [first]
    exact (((sm.fderiv_right (m:=∞) (by simp)).differentiable (by simp) u).hasFDerivAt.const_smul L).fderiv
  have eq : (quat q).comp chart.toLinearMap=L • (quat p).comp chart.toLinearMap := by
    ext z
    change ((fderiv ℝ (fderiv ℝ q) u (chart z)) (chart z))=_
    rw [second]
    rfl
  rw [eq,homogeneousCoefficientNorm_smul,Real.norm_eq_abs]

end TwoRadialDeterminant

section UniformDilatedMarks

private theorem sample_triple_dist_le {A X Y : Type*}
    [PseudoMetricSpace A] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (v o : A × X × Y) (r : ℝ) :
    dist v o ≤ r ↔ dist v.1 o.1 ≤ r ∧ ‖v.2.1 - o.2.1‖ ≤ r ∧ ‖v.2.2 - o.2.2‖ ≤ r := by
  change max (dist v.1 o.1) (max (dist v.2.1 o.2.1) (dist v.2.2 o.2.2)) ≤ r ↔ _
  rw [max_le_iff, max_le_iff, dist_eq_norm v.2.1 o.2.1, dist_eq_norm v.2.2 o.2.2]

private theorem sample_preimage_ball {X Z : Type*} [PseudoMetricSpace X] [TopologicalSpace Z]
    (o : X) (z : X → Z) (ρ : ℝ) (hρ : 0 < ρ) (hc : ContinuousAt z o)
    (U : Set X) (hu : U ∈ 𝓝 o) (W : Set Z) (hw : W ∈ 𝓝 (z o)) :
    ∃ δ > 0, Metric.ball o δ ⊆ {v | v ∈ Metric.ball o ρ ∧ v ∈ U ∧ z v ∈ W} := by
  have good : ∀ᶠ v in 𝓝 o, v ∈ Metric.ball o ρ ∧ v ∈ U ∧ z v ∈ W := by
    filter_upwards [Metric.ball_mem_nhds o hρ, hu, hc.eventually hw] with v hv hU hW
    exact ⟨hv, hU, hW⟩
  exact Metric.mem_nhds_iff.mp good

/-- One product neighborhood controls the entire dilated compact set. The
first-coordinate property also holds when the set of marks is empty. -/
private theorem uniform_dilated_marks {X Z : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (o : X) (z : X → Z) (z₀ : Z) (hz : z o = z₀) (hc : ContinuousAt z o)
    (U : Set X) (hu : U ∈ 𝓝 o) (L : Set Z) (hl : IsCompact L)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (P : X → Prop) (Q : X × Z → Prop)
    (joint : ∀ᶠ w : X × Z in 𝓝 (o, z₀), P w.1 ∧ Q w) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ ∃ b : ℝ,
      Metric.ball o r ⊆ Metric.closedBall o b ∧ Metric.closedBall o b ⊆ U ∧
      (∀ v ∈ Metric.ball o r, ∀ a : ℝ, 0 ≤ a → a ≤ r → ∀ t ∈ L,
        z v + a • t ∈ Metric.closedBall z₀ ε) ∧
      ∀ v ∈ Metric.ball o r, P v ∧
        ∀ a : ℝ, 0 ≤ a → a ≤ r → ∀ t ∈ L, Q (v, z v + a • t) := by
  obtain ⟨ρ, hρ, safe⟩ := Metric.mem_nhds_iff.mp joint
  let d := min ε (ρ / 2)
  have hd : 0 < d := lt_min hε (half_pos hρ)
  have small : d < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have localZ : Metric.ball z₀ (d / 2) ∈ 𝓝 (z o) := by
    rw [hz]
    exact Metric.ball_mem_nhds _ (half_pos hd)
  obtain ⟨b, hb, localBall⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu (hc localZ))
  obtain ⟨M, hM⟩ := hl.bddAbove_image continuous_norm.continuousOn
  let cap := max 1 M
  have hcap : 0 < cap := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let r := min (min δ (b / 2)) (min d ((d / 2) / cap))
  have hr : 0 < r := lt_min (lt_min hδ (half_pos hb)) (lt_min hd (div_pos (half_pos hd) hcap))
  have rb : r ≤ b / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have rd : r ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have rc : r ≤ (d / 2) / cap := (min_le_right _ _).trans (min_le_right _ _)
  have moved (v : X) (hv : v ∈ Metric.ball o r) (a : ℝ) (ha : 0 ≤ a) (har : a ≤ r)
      (t : Z) (ht : t ∈ L) : dist (z v + a • t) z₀ ≤ d := by
    have inside := (localBall (Metric.ball_subset_ball (rb.trans (half_le_self hb.le)) hv)).2
    have size : ‖t‖ ≤ cap := (hM ⟨t, ht, rfl⟩).trans (le_max_right _ _)
    have move : ‖a • t‖ ≤ d / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      exact (mul_le_mul_of_nonneg_left size ha).trans ((le_div_iff₀ hcap).mp (har.trans rc))
    calc
      _ ≤ dist (z v + a • t) (z v) + dist (z v) z₀ := dist_triangle _ _ _
      _ ≤ d / 2 + d / 2 := add_le_add (by simpa [dist_eq_norm] using move) (Metric.mem_ball.mp inside).le
      _ = d := by ring
  have all (v : X) (hv : v ∈ Metric.ball o r) (w : Z) (hw : dist w z₀ ≤ d) : P v ∧ Q (v, w) :=
    safe (show (v, w) ∈ Metric.ball (o, z₀) ρ from Metric.mem_ball.mpr
      (max_lt ((Metric.mem_ball.mp hv).trans (rd.trans_lt small)) (hw.trans_lt small)))
  refine ⟨r, hr, (min_le_left _ _).trans (min_le_left _ _), b / 2,
    (Metric.ball_subset_ball rb).trans Metric.ball_subset_closedBall, ?_, ?_, ?_⟩
  · intro v hv
    exact (localBall (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hb)))).1
  · intro v hv a ha har t ht
    exact Metric.mem_closedBall.mpr ((moved v hv a ha har t ht).trans (min_le_left _ _))
  · intro v hv
    refine ⟨(all v hv z₀ (by simpa only [dist_self] using hd.le)).1, ?_⟩
    intro a ha har t ht
    exact (all v hv _ (moved v hv a ha har t ht)).2

/-- Two continuous tests stay positive along the same source dilation.
The second test may use a separate point in the closed parameter ball. -/
private theorem uniform_two_sample_values {X T A Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace T] [PseudoMetricSpace A] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (o : X) (τ : T) (x : A) (z : X → Z) (hz : ContinuousAt z o)
    (L : Set Z) (hl : IsCompact L) (δ scale : ℝ) (hδ : 0 < δ) (hs : 0 < scale)
    (signed : (X × Z) × T → ℝ) (energy : A × X × Z → ℝ)
    (cs : ContinuousAt signed ((o, z o), τ)) (ce : ContinuousAt energy (x, o, z o))
    (ps : 0 < signed ((o, z o), τ)) (pe : 0 < energy (x, o, z o)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ scale ∧
      ∀ y ∈ Metric.ball (o, τ) η, ∀ a : ℝ, 0 ≤ a → a ≤ η → ∀ t ∈ L,
        η < signed ((y.1, z y.1 + a • t), y.2) ∧
        ∀ q : A, dist q x ≤ η → η < energy (q, y.1, z y.1 + a • t) := by
  let m := min (signed ((o, z o), τ)) (energy (x, o, z o)) / 2
  have hm : 0 < m := half_pos (lt_min ps pe)
  have ms : m < signed ((o, z o), τ) := (half_lt_self (lt_min ps pe)).trans_le (min_le_left _ _)
  have me : m < energy (x, o, z o) := (half_lt_self (lt_min ps pe)).trans_le (min_le_right _ _)
  let state := ((o, τ), x)
  let sectionAt (w : (X × T) × A) := z w.1.1
  have cz : ContinuousAt sectionAt state :=
    ContinuousAt.comp (f := fun w : (X × T) × A => w.1.1) (g := z) hz
      (continuous_fst.comp continuous_fst).continuousAt
  let left (w : ((X × T) × A) × Z) := ((w.1.1.1, w.2), w.1.1.2)
  let right (w : ((X × T) × A) × Z) := (w.1.2, w.1.1.1, w.2)
  have cl : Continuous left :=
    ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst))
  have cr : Continuous right := (continuous_snd.comp continuous_fst).prodMk
    ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have joint : ∀ᶠ w in 𝓝 (state, z o), True ∧ m < signed (left w) ∧ m < energy (right w) := by
    have sl : ContinuousAt (signed ∘ left) (state, z o) :=
      ContinuousAt.comp (f := left) (g := signed) cs cl.continuousAt
    have er : ContinuousAt (energy ∘ right) (state, z o) :=
      ContinuousAt.comp (f := right) (g := energy) ce cr.continuousAt
    filter_upwards [sl.eventually (Ioi_mem_nhds ms), er.eventually (Ioi_mem_nhds me)] with w h₁ h₂
    exact ⟨trivial, h₁, h₂⟩
  obtain ⟨r, hr, cap, _, _, _, _, keep⟩ :=
    uniform_dilated_marks state sectionAt (z o) rfl cz univ Filter.univ_mem L hl
      (min δ (min scale m)) 1 (lt_min hδ (lt_min hs hm)) zero_lt_one (fun _ => True)
      (fun w => m < signed (left w) ∧ m < energy (right w)) joint
  have small := (half_le_self hr.le).trans cap
  have lower : r / 2 ≤ m := small.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r / 2, half_pos hr, small.trans (min_le_left _ _),
    small.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  intro y hy a ha har t ht
  have both (q : A) (hq : dist q x ≤ r / 2) :=
    (keep (y, q) (Metric.mem_ball.mpr (max_lt ((Metric.mem_ball.mp hy).trans (half_lt_self hr))
      (hq.trans_lt (half_lt_self hr))))).2 a ha (har.trans (half_le_self hr.le)) t ht
  have atX := both x (by simpa only [dist_self] using (half_pos hr).le)
  exact ⟨lower.trans_lt atX.1, fun q hq => lower.trans_lt (both q hq).2⟩

end UniformDilatedMarks

section SignedSampleCover

/-- A product-ball cover for local samples. The two sample values may use
different base points, provided both are close to the same covered point. -/
private theorem finite_signed_sample_cover {A X Y T : Type*} [PseudoMetricSpace A]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup T]
    (B : Set A) (hB : IsCompact B) (f : A → X) (g : A → Y) (u : A → T) (s : A → ℝ)
    (hf : ContinuousOn f B) (hg : ContinuousOn g B) (hu : ContinuousOn u B) (hs : ContinuousOn s B)
    (center : B → T × ℝ) (atCenter : ∀ x : B, center x = (u x, s x))
    (Cell : B → Type*) (Mark : ∀ x, Cell x → Type*) (L : ∀ x c, Set (Mark x c))
    (scale cost : ∀ x, Cell x → ℝ) (opened smooth : ∀ x, Cell x → Prop)
    (window : ∀ x, Cell x → Set (A × X × Y) → ℝ → Prop)
    (mono : ∀ x c U W r r', window x c U r → W ⊆ U → r' ≤ r → window x c W r')
    (works : ∀ x, Cell x → (A × X × Y) → Prop)
    (signed : ∀ x c, (A × X × Y) → T → ℝ → ℝ → Mark x c → ℝ)
    (energy : ∀ x c, A → (A × X × Y) → ℝ → Mark x c → ℝ)
    (one : ∀ x : B, ∃ c : Cell x, 0 < cost x c ∧ opened x c ∧ smooth x c ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ scale x c ∧ window x c (Metric.ball ((x : A), f x, g x) δ) δ ∧
        ∀ y ∈ Metric.ball (((x : A), f x, g x), center x) δ, works x c y.1 ∧
          ∀ b : ℝ, 0 ≤ b → b ≤ δ → ∀ t ∈ L x c,
            δ < signed x c y.1 y.2.1 y.2.2 b t ∧
            ∀ q : A, dist q (x : A) ≤ δ → δ < energy x c q y.1 b t) :
    ∃ t : Finset B, ∃ c : (i : t) → Cell i.val, ∃ W : t → Set B, ∃ ρ : ℝ,
      0 < ρ ∧ (∀ z : B, ∃ i, z ∈ W i) ∧ ∀ i, IsOpen (W i) ∧ i.val ∈ W i ∧
      ρ ≤ scale i.val (c i) ∧ 0 < cost i.val (c i) ∧ opened i.val (c i) ∧ smooth i.val (c i) ∧
      window i.val (c i) {v | ∃ z ∈ W i, dist v.1 (z : A) ≤ ρ ∧
        ‖v.2.1 - f z‖ ≤ ρ ∧ ‖v.2.2 - g z‖ ≤ ρ} ρ ∧
      ∀ z ∈ W i, ∀ p : A, dist p (z : A) ≤ ρ → ∀ C : X, ‖C - f z‖ ≤ ρ →
      ∀ J : Y, ‖J - g z‖ ≤ ρ → ∀ σ : T, ‖σ - u z‖ ≤ ρ → ∀ a : ℝ, |a - s z| ≤ ρ →
        works i.val (c i) (p, C, J) ∧ ∀ b : ℝ, 0 ≤ b → b ≤ ρ → ∀ t ∈ L i.val (c i),
          ρ < signed i.val (c i) (p, C, J) σ a b t ∧
          ∀ q : A, dist q (z : A) ≤ ρ → ρ < energy i.val (c i) q (p, C, J) b t := by
  classical
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  choose c hcost hop hsm δ pos cap paid localWork using one
  let raw (z : B) := ((z : A), f z, g z)
  let nom (z : B) := (raw z, (u z, s z))
  have hnom : Continuous nom := (continuous_subtype_val.prodMk
    ((continuousOn_iff_continuous_restrict.mp hf).prodMk (continuousOn_iff_continuous_restrict.mp hg))).prodMk
    ((continuousOn_iff_continuous_restrict.mp hu).prodMk (continuousOn_iff_continuous_restrict.mp hs))
  let W (x : B) := nom ⁻¹' Metric.ball (nom x) (δ x / 2)
  have op (x : B) : IsOpen (W x) := Metric.isOpen_ball.preimage hnom
  have mem (x : B) : x ∈ W x := Metric.mem_ball_self (half_pos (pos x))
  obtain ⟨t, cov⟩ := isCompact_univ.elim_finite_subcover W op
    (show (univ : Set B) ⊆ ⋃ x, W x from fun x _ => mem_iUnion.mpr ⟨x, mem x⟩)
  obtain ⟨ρ, hρ, floor⟩ := positive_floor_on_finset (fun x => δ x / 2) (fun x => half_pos (pos x)) t
  have rawDist (z : B) (p : A) (C : X) (J : Y) (hp : dist p (z : A) ≤ ρ)
      (hC : ‖C - f z‖ ≤ ρ) (hJ : ‖J - g z‖ ≤ ρ) : dist (p, C, J) (raw z) ≤ ρ := by
    exact (sample_triple_dist_le (p, C, J) (raw z) ρ).mpr ⟨hp, hC, hJ⟩
  refine ⟨t, fun i => c i.val, fun i => W i.val, ρ, hρ, ?_, ?_⟩
  · intro z
    obtain ⟨x, h⟩ := mem_iUnion.mp (cov (mem_univ z))
    obtain ⟨hxt, hw⟩ := mem_iUnion.mp h
    exact ⟨⟨x, hxt⟩, hw⟩
  · intro i
    let x := i.val
    have small : ρ ≤ δ x / 2 := floor x i.property
    have le : ρ ≤ δ x := small.trans (half_le_self (pos x).le)
    have budget {d e : ℝ} (hd : d ≤ ρ) (he : e < δ x / 2) : d + e < δ x :=
      (add_lt_add_of_le_of_lt (hd.trans small) he).trans_eq (by ring)
    have rawNear (z : B) (hz : z ∈ W x) : dist (raw z) (raw x) < δ x / 2 :=
      (le_max_left _ _).trans_lt (Metric.mem_ball.mp hz)
    refine ⟨op x, mem x, le.trans (cap x), hcost x, hop x, hsm x, mono x (c x) _ _ _ _ (paid x) ?_ le, ?_⟩
    · rintro ⟨p, C, J⟩ ⟨z, hz, hp, hC, hJ⟩
      exact Metric.mem_ball.mpr ((dist_triangle (p, C, J) (raw z) (raw x)).trans_lt
        (budget (rawDist z p C J hp hC hJ) (rawNear z hz)))
    · intro z hz p hp C hC J hJ σ hσ a ha
      let y := ((p, C, J), (σ, a))
      have dy : dist y (nom z) ≤ ρ := by
        change max (dist (p, C, J) (raw z)) (max (dist σ (u z)) (dist a (s z))) ≤ ρ
        exact max_le (rawDist z p C J hp hC hJ)
          (max_le (by simpa only [dist_eq_norm] using hσ) (by simpa only [Real.dist_eq] using ha))
      have hit : y ∈ Metric.ball (raw x, center x) (δ x) := by
        rw [atCenter x]
        exact Metric.mem_ball.mpr ((dist_triangle y (nom z) (nom x)).trans_lt
          (budget dy (Metric.mem_ball.mp hz)))
      obtain ⟨ok, lower⟩ := localWork x y hit
      refine ⟨ok, ?_⟩
      intro b hb hbρ t ht
      obtain ⟨sign, weak⟩ := lower b hb (hbρ.trans le) t ht
      refine ⟨le.trans_lt sign, ?_⟩
      intro q hq
      have dzx : dist (z : A) (x : A) < δ x / 2 := (le_max_left _ _).trans_lt (rawNear z hz)
      exact le.trans_lt (weak q ((dist_triangle q (z : A) (x : A)).trans_lt (budget hq dzx)).le)

end SignedSampleCover

private theorem native_output_action_lift {N : Type*}
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (O : N →L[ℝ] N) (hO : O ∈ orthogonalOutputActions N) :
    ∃ T : N ≃L[ℝ] N, T.toContinuousLinearMap = O := by
  let U : N →ₗᵢ[ℝ] N := ⟨O.toLinearMap,hO⟩
  have onto : Function.Surjective U :=
    (LinearMap.injective_iff_surjective (f := O.toLinearMap)).mp U.injective
  refine ⟨(LinearIsometryEquiv.ofSurjective U onto).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rfl

section FirstWeakSources

variable {V S N A P K M «ι» κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    [Fintype «ι»] [DecidableEq «ι»] [Fintype κ] [DecidableEq κ]

private def weakSpectralWindow (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis «ι» ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ V)
    («D» : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (b : Fin 2 → StrongDual ℝ V) (δ : ℝ)
    (guard : Set (StrongDual ℝ V)) (keep : Set (StrongDual ℝ V × StrongDual ℝ V)) : Prop :=
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let Y := (J × ℝ) × ℝ
  ∃ p : Y → P, ∃ r : Y → Fin 2 → StrongDual ℝ V, ∃ Q : Y → Fin 2 → S,
    ∃ g : Y → ℂ, ∃ H : Y → Matrix «ι» «ι» ℂ, ∃ τ : J × ℝ → ℝ, ∃ q : ℚ,
    ∃ L R η ρ μ k : ℝ,
    let ξ := fun z => u + «D» (p z)
    let tab := fun z : Y => fun ν => fullShapeJetTable j metric e z.1.1 (ξ z) (r z ν) (Q z)
    let U := fun z => rightChartColumns (openedRightTable (fun ν => (tab z ν).1)) (g z)
    let T := fun z => rightChartColumns (openedRightTable (fun ν => (tab z ν).2)) (g z)
    let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)
    let ratio := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
    (∀ t, ξ (((C₀,d₀),0),t) = u ∧ r (((C₀,d₀),0),t) = b) ∧
    0 < L ∧ L < R ∧ R < δ ∧ 0 < η ∧ 0 < ρ ∧ 0 < μ ∧ 0 < k ∧
    ∀ jet : J, dist jet (C₀,d₀) ≤ ρ → ∀ s : ℝ, 0 < s → s ≤ ρ →
      let y := (jet,s)
      let stress := rankQKernelGraph C₀ jet.1 σ
      Function.Surjective jet.1 ∧ (rankQKernelGraph C₀ jet.1).range = jet.1.ker ∧ stress ∈ jet.1.ker ∧
      ContDiffAt ℝ ∞ τ y ∧ ratio (y,L) + η < quadraticSurd q ∧ quadraticSurd q + η < ratio (y,R) ∧
      (∀ t ∈ Icc L R,
        let z := (y,t)
        let d : ℂ := ((-4 * (phaseRowGram (U z) (T z) 0 1).im : ℝ) : ℂ)
        ContDiffAt ℝ ∞ ξ z ∧ (∀ i, ContDiffAt ℝ ∞ (fun w => r w i) z) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun w => Q w i) z) ∧
        finrank ℝ (mixedStressPencil j jet.1 (ξ z)).ker = 2 ∧
        0 < sign * mixedStressCovector j (ξ z) (ξ z) stress ∧
        (∀ i, mixedStressPencil j jet.1 (ξ z) (r z i) = 0) ∧
        (∀ i, Q z i ∈ jet.1.ker ∧ ∀ β, mixedStressCovector j (ξ z) β (Q z i) = 0) ∧
        ContDiffAt ℝ ∞ g z ∧ ‖g z‖ < 1 ∧ phaseCompatibilityMatrix (U z) (T z) = 0 ∧
        HasDerivAt (physicalCompatibilityCurve (U z) (T z)) d 0 ∧ d ≠ 0 ∧
        ContDiffAt ℝ ∞ H z ∧ (H z).transpose = H z ∧ H z * U z = T z ∧
        (phaseImaginaryWeight (H z)).PosDef ∧ (phaseRowGram (U z) (T z)).PosDef ∧
        ContDiffAt ℝ ∞ ratio z ∧ μ < deriv (fun t => ratio (y,t)) t ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j jet.1 (ξ z))).comp
          ((mixedStressRieszPencil j jet.1).comp «D»)) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j jet.1 (ξ z))).comp
          (mixedStressRieszPencil j jet.1)) ∧ ξ z ∈ guard ∧ (ξ z,realRowsOfChart (r z) (g z) 0) ∈ keep) ∧
      τ y ∈ Ioo L R ∧ ratio (y,τ y) = quadraticSurd q ∧
      (∀ t ∈ Icc L R, ratio (y,t) = quadraticSurd q ↔ t = τ y) ∧
      (∀ t ∈ Icc L R, |t-τ y| ≤ |ratio (y,t)-quadraticSurd q| / μ) ∧
      (∀ n m : ℕ, k / ((n : ℝ)+1)^2 ≤ |((n : ℝ)+1) * spectralPlus (gramCross (Z (y,τ y))) (gramDet (Z (y,τ y))) +
        ((m : ℝ)+1) * spectralMinus (gramCross (Z (y,τ y))) (gramDet (Z (y,τ y)))|) ∧
      OpenedScalarCorrection e (ξ (y,τ y)) (H (y,τ y)) (U (y,τ y)) (T (y,τ y))

private theorem weak_spectral_time_of_crossing (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) («D» : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp «D»)))
    (b : Fin 2 → (mixedStressRieszPencil j C₀ u).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ) (a c₀ c₁ : κ → ℝ)
    (hcross :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
      let X := columnsOfRealImag (ref 0).1 (ref 1).1
      let F := columnsOfRealImag (ref 0).2 (ref 1).2
      0 < physicalRealForm X F a a ∧ 0 < physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀ = 0 ∧
        ∀ t : ℝ, physicalCompatibilityRealForm X F a (c₀ + t • c₁) = 0 ∧
          physicalCompatibilityImagForm X F a (c₀ + t • c₁) = 0 ∧ physicalImagForm X F a (c₀ + t • c₁) = t)
    {δ : ℝ} (hδ : 0 < δ) (guard : Set (StrongDual ℝ V)) (hguard : guard ∈ 𝓝 u) (keep : Set (StrongDual ℝ V × StrongDual ℝ V))
    (hkeep : keep ∈ 𝓝 (u,(b 0 : StrongDual ℝ V))) :
    weakSpectralWindow j metric e C₀ d₀ u «D» σ sign (fun i => (b i : StrongDual ℝ V)) δ guard keep := by
  classical
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let Y := (J × ℝ) × ℝ
  let o : J × ℝ := ((C₀,d₀),0)
  let G := ((S →L[ℝ] N) × ℝ) × ℝ
  let cut : Y → G := fun z => ((z.1.1.1,z.1.2),z.2)
  have hcut : ContDiff ℝ ∞ cut := (((contDiff_fst.comp contDiff_fst).comp contDiff_fst).prodMk
    (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
  let row := fun v : κ → ℝ => (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
  let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
  let X₀ := columnsOfRealImag (ref 0).1 (ref 1).1
  let F₀ := columnsOfRealImag (ref 0).2 (ref 1).2
  let S₀ := physicalRealForm X₀ F₀
  obtain ⟨ha,hc,hac,hread⟩ := hcross
  have hlin : LinearIndependent ℝ ![a,c₀] := by
    apply linearIndependent_fin2.mpr
    change c₀ ≠ 0 ∧ ∀ k : ℝ, k • c₀ ≠ a
    constructor
    · intro hz
      have h' : 0 < S₀ c₀ c₀ := hc
      simp [hz] at h'
    · intro k hk
      have he : S₀ (k • c₀) c₀ = 0 := by rw [hk]; exact hac
      have hk' : k = 0 := (mul_eq_zero.mp (by simpa using he : k * S₀ c₀ c₀ = 0)).resolve_right hc.ne'
      have h₀ : a = 0 := by simpa [hk'] using hk.symm
      have h' : 0 < S₀ a a := ha
      simp [h₀] at h'
  have opening := exists_full_shape_opening_geometry j C₀ hC hdim u «D» σ sign hsign hn
    b hb target a c₀ c₁ hlin
  let p : G → P := opening.choose
  have openingR := opening.choose_spec
  let r : G → Fin 2 → StrongDual ℝ V := openingR.choose
  have openingQ := openingR.choose_spec
  let Q : G → Fin 2 → S := openingQ.choose
  have openingData := openingQ.choose_spec
  have hcenter := openingData.1
  have hQcenter := openingData.2.1
  have hgeom := openingData.2.2
  let ξ := fun z : Y => u + «D» (p (cut z))
  let tab := fun z : Y => fun ν => fullShapeJetTable j metric e z.1.1 (ξ z) (r (cut z) ν) (Q (cut z))
  let X := fun z : Y => Fintype.linearCombination ℝ (fun ν => (tab z ν).1)
  let F := fun z : Y => Fintype.linearCombination ℝ (fun ν => (tab z ν).2)
  let b' (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
  have hx (z : Y) (ν : Fin 2) : X z (b' ν) = (tab z ν).1 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hf (z : Y) (ν : Fin 2) : F z (b' ν) = (tab z ν).2 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hg := (hcut.continuous.continuousAt (x := (o,0))).tendsto.eventually hgeom
  have hguard' : ∀ᶠ z in 𝓝 (o,0), ξ z ∈ guard := by
    have hcont : ContinuousAt ξ (o,0) :=
      (hg.self_of_nhds.2.1.comp (f:=cut) (g:=fun z : G => u+«D» (p z))
        (o,0) hcut.contDiffAt).continuousAt
    have hbase : ξ (o,0) = u := (hcenter 0).1
    have guardAt : guard ∈ 𝓝 (ξ (o,0)) := by rw [hbase]; exact hguard
    exact hcont.eventually guardAt
  obtain ⟨E,hE,hball⟩ := Metric.mem_nhds_iff.mp (hg.and hguard')
  have htab (ν : Fin 2) := hg.mono fun z hz => fullShapeJetTable_smooth j metric hm e
    (fun z : Y => z.1.1.1) (fun z : Y => z.1.1.2) ξ (fun z => r (cut z) ν) (Q ∘ cut) z hz.1
    ((contDiff_fst.comp contDiff_fst).comp contDiff_fst).contDiffAt
    ((contDiff_snd.comp contDiff_fst).comp contDiff_fst).contDiffAt
    (hz.2.1.comp z hcut.contDiffAt) ((hz.2.2.1 ν).comp z hcut.contDiffAt)
    (fun i => (hz.2.2.2.1 i).comp z hcut.contDiffAt)
  have hX (ν : Fin 2) : ∀ᶠ z in 𝓝 (o,0), ContDiffAt ℝ ∞ (fun y => X y (b' ν)) z := by
    rw [show (fun y => X y (b' ν)) = (fun y => (tab y ν).1) from funext fun y => hx y ν]
    exact (htab ν).mono fun _ hz => hz.1
  have hF (ν : Fin 2) : ∀ᶠ z in 𝓝 (o,0), ContDiffAt ℝ ∞ (fun y => F y (b' ν)) z := by
    rw [show (fun y => F y (b' ν)) = (fun y => (tab y ν).2) from funext fun y => hf y ν]
    exact (htab ν).mono fun _ hz => hz.2
  let left := fun t : ℝ => ![row a,row (c₀+t • c₁)]
  have hcentral := fixedMaterial_central_readings_eq_reference_pair j metric C₀ d₀ e target red u
    (fun ν => (b ν : StrongDual ℝ V)) a c₀ c₁ 0 (fun t => ξ (o,t)) (fun t => r (cut (o,t))) left
    (.of_forall fun t => ⟨(hcenter t).1,(hcenter t).2,rfl⟩)
  have hmatch : ∀ᶠ t : ℝ in 𝓝 0, physicalRightColumns (X (o,t)) b' = X₀ * realPairColumns a (c₀+t • c₁) ∧
      physicalRightColumns (F (o,t)) b' = F₀ * realPairColumns a (c₀+t • c₁) := by
    filter_upwards [hcentral] with t ht
    unfold physicalRightColumns
    rw [hx,hx,hf,hf]
    have hq : Q (cut (o,t)) = fun i => ((InnerProductSpace.toDual ℝ C₀.ker).symm (left t i) : S) :=
      funext (hQcenter t)
    simpa only [tab,fullShapeJetTable,fullShapeJetTableFor,hq,o,X₀,F₀,ref,materialShapeTables] using ht
  obtain ⟨q,l,t₀,r₀,μ,hl,hlt,htr,hr,hμ,hXt,hFt,hmt,hzero,hT₀,him₀,hfloor,hctr⟩ :=
    exists_spectral_inputs_of_physical_crossing X F b' o X₀ F₀ a c₀ c₁ (min δ E) (lt_min hδ hE)
      ha hc hac hread hX hF hmatch
  obtain ⟨g,H,hg₀,_,hline,hvalue,L₀,R₀,η₀,c,M,ρ₀,ε,τ,hlL,hLt,htR,hRr,_,hcpos,_,hρ₀,hε,_,hτ₀,hwin⟩ :=
    exists_uniform_physical_shifted_divisor_reserve X F b' o X₀ F₀ a c₀ c₁ q hlt htr hμ
      hXt hFt hmt hzero hT₀ him₀ hfloor hctr
  let U := fun z => rightChartColumns (physicalRightColumns (X z) b') (g z)
  let T := fun z => rightChartColumns (physicalRightColumns (F z) b') (g z)
  let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)
  let ratio := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
  have hbase := hwin o ((dist_self o).le.trans hρ₀.le)
  obtain ⟨hτs,_,_,hpoint₀,_,_,_,_,_⟩ := hbase
  have hw₀ := (hpoint₀ t₀ ⟨hLt.le,htR.le⟩).1
  have hIm₀ : (phaseRowGram (U (o,t₀)) (T (o,t₀)) 0 1).im ≠ 0 := by
    simpa only [U,T,hg₀,rightChartColumns,zero_smul,add_zero,hmt.self_of_nhds.1,hmt.self_of_nhds.2] using him₀
  have hpair : Continuous (fun v : Matrix «ι» (Fin 2) ℂ × Matrix «ι» (Fin 2) ℂ =>
      (phaseRowGram v.1 v.2 0 1).im) := by
    simp only [phaseRowGram,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    fun_prop
  have hops : ∀ᶠ z in 𝓝 (o,t₀), (phaseRowGram (U z) (T z) 0 1).im ≠ 0 :=
    (hpair.continuousAt.comp (hw₀.2.2.2.2.1.continuousAt.prodMk hw₀.2.2.2.2.2.1.continuousAt)).eventually_ne hIm₀
  have hdist : (o,t₀) ∈ Metric.ball (o,(0:ℝ)) E := by
    have hpos := hl.trans hlt
    have hbound := (htr.trans hr).trans_le (min_le_right δ E)
    simpa only [Metric.mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,
      abs_of_pos hpos,max_eq_right hpos.le] using hbound
  obtain ⟨_,hξ,hright,_,_,_,_,_,_,_,_,_⟩ := (hball hdist).1
  have htξ : ContinuousAt ξ (o,t₀) :=
    (hξ.comp (f:=cut) (g:=fun z : G => u+«D» (p z)) (o,t₀) hcut.contDiffAt).continuousAt
  have htrows := realRowsOfChart_continuousAt
    (fun y : Y => r (cut y)) g (o,t₀)
    (fun i => ((hright i).comp (o,t₀) hcut.contDiffAt).continuousAt)
    hw₀.2.2.1.continuousAt 0
  have hcenterRead : (ξ (o,t₀),realRowsOfChart (r (cut (o,t₀))) (g (o,t₀)) 0)
      = (u,(b 0 : StrongDual ℝ V)) := by
    rw [hg₀,realRowsOfChart_zero]
    exact Prod.ext (hcenter t₀).1 (congrFun (hcenter t₀).2 0)
  have keepNear : ∀ᶠ z : Y in 𝓝 (o,t₀), (ξ z,realRowsOfChart (r (cut z)) (g z) 0) ∈ keep :=
    by
      have mem : keep ∈ 𝓝 (ξ (o,t₀),realRowsOfChart (r (cut (o,t₀))) (g (o,t₀)) 0) := by
        rw [hcenterRead]
        exact hkeep
      exact (htξ.prodMk htrows).eventually mem
  have together := hops.and keepNear
  rw [nhds_prod_eq] at together
  obtain ⟨W,hW,I,hI,hrect⟩ := Filter.eventually_prod_iff.mp together
  have hds : ∀ t ∈ Icc L₀ R₀, μ/2 ≤ deriv (fun t => ratio (o,t)) t :=
    fun t ht => (hpoint₀ t ht).1.1.le
  obtain ⟨L,R,η,hL₀,hLt',htR',hR₀,hη,hlo,hhi,hinside⟩ :=
    exists_inner_closed_bracket_at_same_center hLt htR (half_pos hμ) hds hI
  have hLR := hLt'.trans htR'
  have hsub {t : ℝ} (ht : t ∈ Icc L R) : t ∈ Icc L₀ R₀ :=
    ⟨hL₀.le.trans ht.1,ht.2.trans hR₀.le⟩
  have hLs : ContinuousAt (fun y : J × ℝ => ratio (y,L)) o :=
    (hpoint₀ L (hsub (left_mem_Icc.mpr hLR.le))).1.2.1.continuousAt.comp
      (f := fun y : J × ℝ => (y,L)) (continuousAt_id.prodMk continuousAt_const)
  have hRs : ContinuousAt (fun y : J × ℝ => ratio (y,R)) o :=
    (hpoint₀ R (hsub (right_mem_Icc.mpr hLR.le))).1.2.1.continuousAt.comp
      (f := fun y : J × ℝ => (y,R)) (continuousAt_id.prodMk continuousAt_const)
  have hleft : ∀ᶠ y in 𝓝 o, ratio (y,L)+η < quadraticSurd q :=
    (hLs.add continuousAt_const).eventually (Iio_mem_nhds (hlo.trans_eq hvalue))
  have hright : ∀ᶠ y in 𝓝 o, quadraticSurd q+η < ratio (y,R) :=
    hRs.eventually (Ioi_mem_nhds ((congrArg (fun z : ℝ => z+η) hvalue).symm.trans_lt hhi))
  have hτnear : ∀ᶠ y in 𝓝 o, τ y ∈ Ioo L R :=
    hτs.continuousAt.eventually (Ioo_mem_nhds (hτ₀.symm ▸ hLt') (hτ₀.symm ▸ htR'))
  let win : Set (J × ℝ) := {y | W y ∧ ratio (y,L)+η < quadraticSurd q ∧
    quadraticSurd q+η < ratio (y,R) ∧ τ y ∈ Ioo L R}
  have nwin : win ∈ 𝓝 o := hW.and (hleft.and (hright.and hτnear))
  obtain ⟨E',hE',hsmall⟩ := (Metric.mem_nhds_iff (x := o) (s := win)).mp nwin
  let ρ := min E (min ρ₀ E') / 2
  have hmin : 0 < min E (min ρ₀ E') := lt_min hE (lt_min hρ₀ hE')
  have hρ : 0 < ρ := half_pos hmin
  have hrE : ρ < E := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hr' : ρ < min ρ₀ E' := (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨p ∘ cut,r ∘ cut,Q ∘ cut,g,H,τ,q,L,R,η,ρ,μ/2,c*ε,hcenter,hl.trans (hlL.trans hL₀),
    hLR,(hR₀.trans (hRr.trans hr)).trans_le (min_le_left _ _),hη,hρ,half_pos hμ,mul_pos hcpos hε,?_⟩
  intro jet hjet s hs hsr
  let y := (jet,s)
  have hyd : dist y o ≤ ρ := by
    simpa only [y,o,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hs] using max_le hjet hsr
  have hYo := hsmall (Metric.mem_ball.mpr (hyd.trans_lt (hr'.trans_le (min_le_right _ _))))
  obtain ⟨hyW,hyl,hyr,hyτ⟩ := hYo
  obtain ⟨htsmooth,_,_,hpoint,_,hhit,huniq,hinv,hdiv⟩ := hwin y
    (hyd.trans (hr'.le.trans (min_le_left _ _)))
  have hgeo (t : ℝ) (ht : t ∈ Icc L R) := by
    have htpos : 0 < t := (hl.trans (hlL.trans hL₀)).trans_le ht.1
    have htE : t < E := (ht.2.trans_lt (hR₀.trans (hRr.trans hr))).trans_le (min_le_right _ _)
    have hz : (y,t) ∈ Metric.ball (o,(0:ℝ)) E := by
      simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos htpos] using
        max_lt (hyd.trans_lt hrE) htE
    exact hball hz
  obtain ⟨hsur,_,_,_,hgraph,hstress,_,_,_,_⟩ := (hgeo L (left_mem_Icc.mpr hLR.le)).1
  refine ⟨hsur,hgraph,hstress,htsmooth,hyl,hyr,?_,hyτ,hhit,fun t ht => huniq t (hsub ht),
    fun t ht => hinv t (hsub ht),fun n m => (hdiv n m).1,?_⟩
  · intro t ht
    obtain ⟨_,hξ,hr,hQ,_,_,hsign,hrightK,hleftK,hcor,hrestricted,hfull⟩ := (hgeo t ht).1
    obtain ⟨hd,hsr,hg,hgsize,_,_,hΩ,hH,hHt,hX,hpos,_,hG,_⟩ := (hpoint t (hsub ht)).1
    obtain ⟨hroot,hrootne⟩ := simple_root_at_recentered_columns (U (y,t)) (T (y,t)) hΩ
      (hrect hyW (hinside t ht)).1
    exact ⟨hξ.comp (y,t) hcut.contDiffAt,fun i => (hr i).comp (y,t) hcut.contDiffAt,
      fun i => (hQ i).comp (y,t) hcut.contDiffAt,hcor hs.ne',hsign,hrightK,hleftK,
      hg,hgsize,hΩ,hroot,hrootne,hH,hHt,hX,hpos,hG,hsr,hd,hrestricted,hfull,(hgeo t ht).2,(hrect hyW (hinside t ht)).2⟩
  · let z := (y,τ y)
    obtain ⟨_,_,_,_,_,_,_,_,hsym,hXF,hpos,_,hT,hG,_⟩ := (hpoint (τ y) (hsub ⟨hyτ.1.le,hyτ.2.le⟩)).1
    have hzG : (twoColumnGram (Z z)).PosDef := by rw [hG]; exact hT
    have hirr : Irrational (spectralPlus (gramCross (Z z)) (gramDet (Z z)) /
        |spectralMinus (gramCross (Z z)) (gramDet (Z z))|) := by
      have value : spectralRatio (gramCross (Z z)) (gramDet (Z z)) = quadraticSurd q := hhit
      change Irrational (spectralRatio (gramCross (Z z)) (gramDet (Z z)))
      rw [value]
      exact quadraticSurd_irrational q
    let grad := (ξ z).comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨hsm,hgrad,hess,hdec,_⟩ := materialScalarPhase_jet_and_decay grad (H z) hsym hpos
    refine ⟨hsym,hXF,hpos,hsm,hgrad,hess,hdec,?_⟩
    intro n m hm g₁ g₂ hd
    exact (whitened_gaussian_curl_solution (Z z) hzG hirr n m hm g₁ g₂ hd).2

private theorem weak_spectral_time_of_readings (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) («D» : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp «D»)))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ u).ker) (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (hgood :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h))
    {δ : ℝ} (hδ : 0 < δ) (guard : Set (StrongDual ℝ V)) (hguard : guard ∈ 𝓝 u) (keep : Set (StrongDual ℝ V × StrongDual ℝ V))
    (hkeep : keep ∈ 𝓝 (u,(b₁ : StrongDual ℝ V))) :
    ∃ d : (mixedStressRieszPencil j C₀ u).ker, (d = b₂ ∨ d = -b₂) ∧
      weakSpectralWindow j metric e C₀ d₀ u «D» σ sign ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] δ guard keep := by
  let K := (mixedStressRieszPencil j C₀ u).ker
  let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
  let row := fun k => (target.coord k).toContinuousLinearMap.comp red
  let A := (materialShapeTableMap j metric C₀ d₀ e u row).comp K.subtype
  let read := fun b : K => materialShapeTables j metric C₀ d₀ e u b row
  obtain ⟨d,hd,hpair,a,c₀,c₁,hcross⟩ := materialShapeTables_crossing_certificate A read (fun _ => rfl) b₁ b₂ hgood
  have hp : (fun ν => (![b₁,d] ν : StrongDual ℝ V)) = ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] := by
    funext ν
    fin_cases ν <;> rfl
  refine ⟨d,hd,?_⟩
  rw [← hp]
  exact weak_spectral_time_of_crossing j metric hm e C₀ d₀ hC hdim u «D» σ sign hsign hn
    ![b₁,d] hpair target a c₀ c₁ hcross hδ guard hguard keep hkeep

private theorem weak_physical_crossing_trace (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C₀.ker) (sg : ℝ)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ : ℝ) (U : Set P)
    (keep : Set (StrongDual ℝ V × StrongDual ℝ V))
    (win : weakSpectralWindow j metric e C₀ d₀ (chart (1,0)) (affineAngularSlice chart slice) σ sg b₀ δ
      ((fun v => (chart.symm v).2) ⁻¹' U) keep) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    ∃ ρ k : ℝ, ∃ q : ℚ, ∃ τ : J → ℝ, ∃ angle : J × ℝ → P,
    ∃ b : J × ℝ → Fin 2 → StrongDual ℝ V, ∃ Q : J × ℝ → Fin 2 → S, ∃ H : J × ℝ → Matrix «ι» «ι» ℂ,
      0 < ρ ∧ 0 < k ∧ ∀ jet : J, dist jet (C₀,d₀) ≤ ρ →
        let t₀ := τ jet
        let y := fun t => (jet,t)
        let x := fun t => angle (y t)
        let ξ := fun t => chart (1,x t)
        let cols := nativePhysicalPair j metric e jet.1 jet.2 (ξ t₀) (b (y t₀)) (Q (y t₀))
        let Z := sqrtWeightedColumns (phaseImaginaryWeight (H (y t₀))) cols.1
        Function.Surjective jet.1 ∧ ContDiffAt ℝ ∞ τ jet ∧ ContDiffAt ℝ ∞ x t₀ ∧ x t₀ ∈ U ∧ (ξ t₀,b (y t₀) 0) ∈ keep ∧
        0 < sg * mixedStressCovector j (ξ t₀) (ξ t₀) (rankQKernelGraph C₀ jet.1 σ) ∧
        NativePhysicalCrossingTrace j metric e jet.1 jet.2 ξ (b ∘ y) (Q ∘ y) (H ∘ y) t₀ ∧
        nativePhysicalRatio j metric e jet.1 jet.2 (ξ t₀) (b (y t₀)) (Q (y t₀)) (H (y t₀)) = quadraticSurd q ∧
        OpenedScalarCorrection e (ξ t₀) (H (y t₀)) cols.1 cols.2 ∧
        ∀ n m : ℕ, k / ((n:ℝ)+1)^2 ≤ |((n:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z) +
          ((m:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)| := by
  intro J
  obtain ⟨p,r,Q,g,H,τ,q,L,R,η,ρ,μ,k,_,_,_,_,_,hρ,hμ,hk,window⟩ := win
  let s := ρ/2
  let w := fun z : J × ℝ => ((z.1,s),z.2)
  let θ := fun z : J × ℝ => slice (p (w z))
  let ξ := fun z => chart (1,θ z)
  let b := fun z => realRowsOfChart (r (w z)) (g (w z))
  let T := fun z => nativePhysicalPair j metric e z.1.1 z.1.2 (ξ z) (b z) (Q (w z))
  let windowAngle := fun z : (J × ℝ) × ℝ => chart (1,0) + affineAngularSlice chart slice (p z)
  let table := fun (z : (J × ℝ) × ℝ) (i : Fin 2) =>
    fullShapeJetTable j metric e z.1.1 (windowAngle z) (r z i) (Q z)
  let leftCol := fun z => rightChartColumns (openedRightTable (fun i => (table z i).1)) (g z)
  let rightCol := fun z => rightChartColumns (openedRightTable (fun i => (table z i).2)) (g z)
  let weighted := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (leftCol z)
  let windowRate := fun z => spectralRatio (gramCross (weighted z)) (gramDet (weighted z))
  have hang (z : J × ℝ) : chart (1,0) + affineAngularSlice chart slice (p (w z)) = ξ z :=
    affineAngularSlice_add chart slice _
  have col (z : J × ℝ) :=
    opened_fullShapeJetTable_chart j metric z.1.1 z.1.2 e (ξ z) (r (w z)) (Q (w z)) (g (w z))
  have hU (z : J × ℝ) : (T z).1 = leftCol (w z) := by
    dsimp only [leftCol, table, windowAngle]
    rw [hang z]
    exact (col z).1
  have hF (z : J × ℝ) : (T z).2 = rightCol (w z) := by
    dsimp only [rightCol, table, windowAngle]
    rw [hang z]
    exact (col z).2
  refine ⟨ρ,k,q,fun jet => τ (jet,s),θ,b,Q ∘ w,H ∘ w,hρ,hk,?_⟩
  intro jet hj
  let y := fun t : ℝ => (jet,t)
  let wj := w ∘ y
  let t₀ := τ (jet,s)
  have hangj (t : ℝ) : chart (1,0) + affineAngularSlice chart slice (p ((jet,s),t)) = ξ (y t) := hang (y t)
  have hws : ContDiff ℝ ∞ wj := by
    change ContDiff ℝ ∞ (fun t : ℝ => ((jet,s),t))
    have fixed : ContDiff ℝ ∞ (fun _ : ℝ => (jet,s)) := contDiff_const
    exact fixed.prodMk (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))
  obtain ⟨hon,_,_,hτ,_,_,point,ht,hhit,_,_,hdiv,gauss⟩ :=
    window jet hj s (half_pos hρ) (half_le_self hρ.le)
  have he : ∀ᶠ t in 𝓝 t₀, t ∈ Icc L R := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht'
    exact ⟨ht'.1.le,ht'.2.le⟩
  have h₀ := point t₀ ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hangle,hrs,hQs,_,hsg,_,_,hgs,_,_,_,_,_,_,_,_,_,_,hslope,_,_,hguard,hkept⟩ := h₀
  have hangle' : ContDiffAt ℝ ∞ (ξ ∘ y) t₀ := by
    simpa only [Function.comp_def,hangj] using hangle.comp t₀ hws.contDiffAt
  have hθ : ContDiffAt ℝ ∞ (θ ∘ y) t₀ := by
    have h := contDiff_snd.contDiffAt.comp t₀ (chart.symm.contDiff.contDiffAt.comp t₀ hangle')
    simpa only [Function.comp_def,ξ,ContinuousLinearEquiv.symm_apply_apply] using h
  have hmem : θ (y t₀) ∈ U := by
    change (chart.symm (chart (1,0) + affineAngularSlice chart slice (p (w (y t₀))))).2 ∈ U at hguard
    simpa only [hang,ξ,ContinuousLinearEquiv.symm_apply_apply] using hguard
  let rate := fun t => nativePhysicalRatio j metric e jet.1 jet.2 (ξ (y t)) (b (y t)) (Q (wj t)) (H (wj t))
  have hrate : rate = fun t => windowRate ((jet,s),t) := by
    funext t
    exact congrArg (fun M : Matrix «ι» (Fin 2) ℂ =>
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H ((jet,s),t))) M
      spectralRatio (gramCross Z) (gramDet Z)) (hU (y t))
  have hslope' : 0 < deriv rate t₀ := by
    rw [hrate]
    exact lt_trans hμ (show μ < deriv (fun t => windowRate ((jet,s),t)) t₀ from hslope)
  refine ⟨hon,hτ.comp jet (contDiffAt_id.prodMk contDiffAt_const),hθ,hmem,?_,?_,?_,?_,?_,?_⟩
  · change (ξ (y t₀),b (y t₀) 0) ∈ keep
    rw [← hangj t₀]
    exact hkept
  · simpa only [hangj] using hsg
  · refine ⟨fun i => ⟨realRowsOfChart_continuousAt (r ∘ wj) (g ∘ wj) t₀
      (fun k => ContinuousAt.comp (f := wj) (g := fun z => r z k)
        (hrs k).continuousAt hws.continuous.continuousAt)
      (ContinuousAt.comp (f := wj) (g := g) hgs.continuousAt hws.continuous.continuousAt) i,
      ContinuousAt.comp (f := wj) (g := fun z => Q z i)
        (hQs i).continuousAt hws.continuous.continuousAt⟩,hslope',?_⟩
    filter_upwards [he] with t ht
    obtain ⟨_,_,_,hd,_,hr,hQ,_,_,hΩ,_,hdne,_,hH,hHU,hp,hG,_⟩ := point t ht
    have hdim : finrank ℝ (mixedStressPencil j jet.1 (ξ (y t))).ker = 2 :=
      (congrArg (fun u : StrongDual ℝ V => finrank ℝ (mixedStressPencil j jet.1 u).ker)
        (hangj t)).symm.trans hd
    have hb (i) : b (y t) i ∈ (mixedStressPencil j jet.1 (ξ (y t))).ker :=
      realRowsOfChart_mem _ _ _ (fun i => by
        change mixedStressPencil j jet.1 (ξ (y t)) (r ((jet,s),t) i) = 0
        rw [← hangj t]
        exact hr i) i
    have hleft (i : Fin 2) : Q ((jet,s),t) i ∈ jet.1.ker ∧
        ∀ v, mixedStressCovector j (ξ (y t)) v (Q ((jet,s),t) i) = 0 := by
      rw [← hangj t]
      exact hQ i
    change _ ∧ _ ∧ _ ∧ phaseCompatibilityMatrix (T (y t)).1 (T (y t)).2 = 0 ∧ _
    refine ⟨hdim,hb,hleft,?_,?_,?_,hH,?_,hp⟩
    · rw [hU,hF]
      exact hΩ
    · change (phaseRowGram (T (y t)).1 (T (y t)).2 0 1).im ≠ 0
      rw [hU,hF]
      intro hz
      apply hdne
      change (((-4 * (phaseRowGram (leftCol (w (y t))) (rightCol (w (y t))) 0 1).im : ℝ) : ℂ)) = 0
      rw [hz,mul_zero,Complex.ofReal_zero]
    · change (phaseRowGram (T (y t)).1 (T (y t)).2).PosDef
      rw [hU,hF]
      exact hG
    · change H (wj t) * (T (y t)).1 = (T (y t)).2
      rw [hU,hF]
      exact hHU
  · change rate t₀ = quadraticSurd q
    rw [hrate]
    exact hhit
  · change OpenedScalarCorrection e (ξ (y t₀)) (H (wj t₀)) (T (y t₀)).1 (T (y t₀)).2
    rw [hU,hF,← hangj t₀]
    exact gauss
  · intro n m
    let Z := sqrtWeightedColumns (phaseImaginaryWeight (H ((jet,s),t₀))) (T (y t₀)).1
    change k / ((n : ℝ)+1)^2 ≤ |((n : ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z) +
      ((m : ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z)|
    have hz : Z = weighted ((jet,s),t₀) :=
      congrArg (sqrtWeightedColumns (phaseImaginaryWeight (H ((jet,s),t₀)))) (hU (y t₀))
    rw [hz]
    exact hdiv n m

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem native_sampling_preserve_right [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hon : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (p₀ : A) (Ψ : E → Z) (x : ℝ → E) (t₀ : ℝ) (hx : DifferentiableAt ℝ x t₀)
    (hΨ : DifferentiableAt ℝ Ψ (x t₀)) (q : ℚ) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    let P := A × J
    let pstar : P := (p₀,(C₀,d₀))
    let z₀ := Ψ (x t₀)
    ∀ ξ : P × Z → StrongDual ℝ V,
    ∀ G : Set (P × Z), IsOpen G → (pstar,z₀) ∈ G →
    (∀ w ∈ G, ContDiffAt ℝ ∞ ξ w ∧ finrank ℝ (mixedStressPencil j w.1.2.1 (ξ w)).ker = 2) →
    ∀ (b : ℝ → Fin 2 → StrongDual ℝ V) (Q : ℝ → Fin 2 → S) (H : ℝ → Matrix «ι» «ι» ℂ),
    NativePhysicalCrossingTrace j metric e C₀ d₀ (fun t => ξ (pstar,Ψ (x t))) b Q H t₀ →
    nativePhysicalRatio j metric e C₀ d₀ (ξ (pstar,z₀)) (b t₀) (Q t₀) (H t₀) = quadraticSurd q →
    ∃ b' : P × Z → Fin 2 → StrongDual ℝ V, ∃ Q' : P × Z → Fin 2 → S, ∃ H' : P × Z → Matrix «ι» «ι» ℂ,
    ∃ z : P → Z, ∃ U : Set (P × Z), ∃ ρ : ℝ,
      let rate := fun w : P × Z => nativePhysicalRatio j metric e w.1.2.1 w.1.2.2 (ξ w) (b' w) (Q' w) (H' w)
      0 < ρ ∧ IsOpen U ∧ (pstar,z₀) ∈ U ∧ U ⊆ G ∧ z pstar = z₀ ∧ b' (pstar,z₀) = b t₀ ∧ H' (pstar,z₀) = H t₀ ∧
      (∀ w ∈ U, NativePhysicalSampleAt j metric e w.1.2.1 w.1.2.2 (ξ w) (b' w) (Q' w) (H' w) ∧ ContDiffAt ℝ ∞ rate w) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun w => b' w i) U) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun w => Q' w i) U) ∧ ContDiffOn ℝ ∞ H' U ∧
      (∀ K : Set Z, IsCompact K → NativeHaarSampling m rate pstar z₀ U K) ∧
      ∀ p : A, dist p p₀ ≤ ρ → ∀ C : S →L[ℝ] N, ‖C - C₀‖ ≤ ρ →
      ∀ «D» : V →L[ℝ] S →L[ℝ] N, ‖«D» - d₀‖ ≤ ρ →
        let w : P × Z := ((p,(C,«D»)),z (p,(C,«D»)))
        let T := nativePhysicalPair j metric e C «D» (ξ w) (b' w) (Q' w)
        w ∈ U ∧ ContDiffAt ℝ ∞ z (p,(C,«D»)) ∧ rate w = quadraticSurd q ∧
          (∀ i, mixedStressPencil j C (ξ w) (b' w i) = 0) ∧
          (∀ i, Q' w i ∈ C.ker ∧ ∀ v, mixedStressCovector j (ξ w) v (Q' w i) = 0) ∧
          OpenedScalarCorrection e (ξ w) (H' w) T.1 T.2 := by
  intro J P pstar z₀ ξ G hG ho hgeom b Q H trace hit
  letI : CompleteSpace J := FiniteDimensional.complete ℝ J
  let C := fun p : P => p.2.1
  let «D» := fun p : P => p.2.2
  have hc : ContDiff ℝ ∞ (fun w : P × Z => C w.1) := (contDiff_fst.comp contDiff_snd).comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun w : P × Z => «D» w.1) := (contDiff_snd.comp contDiff_snd).comp contDiff_fst
  obtain ⟨b',Q',H',W,hW,hw,hb,hQ,hH,hws,hslope,_,hbSmooth,hQSmooth,hHSmooth⟩ :=
    smooth_joint_native_haar_of_physical_crossing j metric hm e C «D» pstar hon hdim m ξ Ψ x t₀ hx hΨ
      (by
        filter_upwards [hG.mem_nhds ho] with w hw
        exact ⟨hc.contDiffAt,hd.contDiffAt,(hgeom w hw).1,(hgeom w hw).2⟩) b Q H trace
  let rate := fun w : P × Z => nativePhysicalRatio j metric e (C w.1) («D» w.1) (ξ w) (b' w) (Q' w) (H' w)
  let U := W ∩ G
  have hu : IsOpen U := hW.inter hG
  have hcenter : (pstar,z₀) ∈ U := ⟨hw,ho⟩
  have hs (w) (h : w ∈ U) : ContDiffAt ℝ ∞ rate w := (hws w h.1).2.2.2.2.2.2.2
  have h₀ : rate (pstar,z₀) = quadraticSurd q := by
    change nativePhysicalRatio j metric e C₀ d₀ (ξ (pstar,z₀)) (b' (pstar,z₀)) (Q' (pstar,z₀)) (H' (pstar,z₀)) = _
    rw [hb,hQ,hH]
    exact hit
  obtain ⟨z,hz,he⟩ := native_spectral_section rate pstar z₀ (fderiv ℝ Ψ (x t₀) (deriv x t₀))
    (by
      filter_upwards [hu.mem_nhds hcenter] with w hw
      exact hs w hw) hslope
  have hpath : Tendsto (fun p : P => (p,z p)) (𝓝 pstar) (𝓝 (pstar,z₀)) := by
    rw [← hz]
    exact (continuousAt_id.prodMk he.self_of_nhds.1.continuousAt).tendsto
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (he.and (hpath.eventually (hu.mem_nhds hcenter)))
  refine ⟨b',Q',H',z,U,η/2,half_pos hη,hu,hcenter,inter_subset_right,hz,hb,hH,?_,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨hb',hQ',hsym,hf,hp,hcomp,hgram,hsm⟩ := hws w hw.1
    exact ⟨⟨hb',hQ',hsym,hf,hp,hcomp,hgram,
      fun hi => native_gaussian_correction_at_irrational e (ξ w) _ _ (H' w) hsym hf hp hgram hi⟩,hsm⟩
  · intro i
    exact (hbSmooth i).mono inter_subset_left
  · intro i
    exact (hQSmooth i).mono inter_subset_left
  · exact hHSmooth.mono inter_subset_left
  · intro K hK
    have hc₁ : ContDiffAt ℝ 1 rate (pstar,z₀) := (hs _ hcenter).of_le (by simp)
    exact CriticalEmbedding.Correction.SpectralSampling.exists_local_haar_sampling_window
      (P := P) (E := Z) (U := U) (K₀ := K) m rate pstar z₀
      (fderiv ℝ Ψ (x t₀) (deriv x t₀)) hu hcenter hc₁ hslope hK
  · intro p hp C' hC' d' hd'
    let v : P := (p,(C',d'))
    have hv : v ∈ Metric.ball pstar η := Metric.mem_ball.mpr
      (((sample_triple_dist_le v pstar (η / 2)).mpr ⟨hp, hC', hd'⟩).trans_lt (half_lt_self hη))
    obtain ⟨⟨hreg,hh⟩,hbelongs⟩ := hball hv
    obtain ⟨hr,hq,hsym,hmul,hpos,_,hgram,_⟩ := hws (v,z v) hbelongs.1
    have hsurd := hh.trans h₀
    exact ⟨hbelongs,hreg,hsurd,hr,hq,native_gaussian_correction_at_surd e (ξ (v,z v)) _ _ (H' (v,z v))
      hsym hmul hpos hgram q hsurd⟩

/-- Scalar multiplication on both physical rows commutes with their assembly
into the two complex columns. -/
private theorem openedRightTable_real_smul (a : ℝ) (f : Fin 2 → Matrix «ι» (Fin 2) ℝ) :
    openedRightTable (fun i => a • f i) = a • openedRightTable f := by
  classical
  ext i k
  apply Complex.ext <;>
    simp [openedRightTable,physicalRightColumns,columnsOfRealImag,
      Fintype.linearCombination_apply,Fin.sum_univ_two,Complex.smul_re,Complex.smul_im]

/-- Independent radial dilation of the phase and reciprocal rescaling of
the two kernel frames preserve the position table and dilate the forcing
table by the actual radial coordinate. -/
theorem native_pair_radial (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis «ι» ℝ V) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N)
    (u : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S)
    (a c : ℝ) (hc : c ≠ 0) :
    nativePhysicalPair j metric e C dC (a • u) (fun i => c • b i) (fun i => c⁻¹ • Q i) =
      ((nativePhysicalPair j metric e C dC u b Q).1,a • (nativePhysicalPair j metric e C dC u b Q).2) := by
  let f := fun i => fullShapeJetTable j metric e (C,dC) u (b i) Q
  have tab (i : Fin 2) : fullShapeJetTable j metric e (C,dC) (a • u) (c • b i)
      (fun k => c⁻¹ • Q k) = ((f i).1,a • (f i).2) := by
    apply Prod.ext
    · ext t k
      simp [f,fullShapeJetTable,fullShapeJetTableFor,smul_smul,hc]
    · ext t k
      simp [f,fullShapeJetTable,fullShapeJetTableFor,metricRowCoefficient,mixedStressCovector,
        ContinuousLinearMap.comp_apply,smul_smul,hc,mul_assoc,mul_left_comm,mul_comm] <;> rfl
  unfold nativePhysicalPair
  simp only [tab,openedRightTable_real_smul,f]

private theorem phaseImaginaryWeight_radial (a : ℝ) (H : Matrix «ι» «ι» ℂ) :
    phaseImaginaryWeight (a • H) = a • phaseImaginaryWeight H := by
  ext i k
  apply Complex.ext <;> simp [phaseImaginaryWeight,Complex.smul_re,Complex.smul_im]

private theorem native_spectral_ratio_radial (a x d : ℝ) (ha : 0 < a) :
    spectralRatio (a*x) (a^2*d) = spectralRatio x d := by
  have root : Real.sqrt ((a*x)^2+a^2*d) = a*Real.sqrt (x^2+d) := by
    rw [show (a*x)^2+a^2*d = a^2*(x^2+d) by ring,
      Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  unfold spectralRatio spectralPlus spectralMinus
  rw [root,show 2*(a*x+a*Real.sqrt (x^2+d))=a*(2*(x+Real.sqrt (x^2+d))) by ring,
    show 2*(a*x-a*Real.sqrt (x^2+d))=a*(2*(x-Real.sqrt (x^2+d))) by ring,
    abs_mul,abs_of_pos ha]
  exact mul_div_mul_left _ _ ha.ne'

/-- The native corrected phase, including its signed spectral ratio, is
defined at every positive radial frequency on the same ordinary line.
The two real kernel frames may be rescaled reciprocally at each mark. -/
theorem native_sample_radial (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis «ι» ℝ V) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N)
    (u : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix «ι» «ι» ℂ)
    (sample : NativePhysicalSampleAt j metric e C dC u b Q H) (a c : ℝ) (ha : 0 < a) (hc : c ≠ 0) :
    NativePhysicalSampleAt j metric e C dC (a • u) (fun i => c • b i) (fun i => c⁻¹ • Q i) (a • H) ∧
    nativePhysicalRatio j metric e C dC (a • u) (fun i => c • b i) (fun i => c⁻¹ • Q i) (a • H) =
      nativePhysicalRatio j metric e C dC u b Q H := by
  classical
  let X := (nativePhysicalPair j metric e C dC u b Q).1
  let F := (nativePhysicalPair j metric e C dC u b Q).2
  obtain ⟨right,left,sym,prod,pos,_,gram,_⟩ := sample
  change H * X = F at prod
  change (phaseRowGram X F).PosDef at gram
  have pair := native_pair_radial j metric e C dC u b Q a c hc
  have sym' : (a • H).transpose = a • H := by simp [Matrix.transpose_smul,sym]
  have prod' : (a • H) * X = a • F := by rw [Matrix.smul_mul,prod]
  have pos' : (phaseImaginaryWeight (a • H)).PosDef := by
    rw [phaseImaginaryWeight_radial]
    exact pos.smul ha
  have gramEq : phaseRowGram X (a • F) = a • phaseRowGram X F := by
    rw [phaseRowGram_eq_weighted (a • H) X (a • F) sym' prod',
      phaseRowGram_eq_weighted H X F sym prod,phaseImaginaryWeight_radial,
      Matrix.mul_smul,Matrix.smul_mul]
  constructor
  · unfold NativePhysicalSampleAt
    rw [pair]
    refine ⟨?_,?_,sym',prod',pos',isotropic_of_symmetric_phase _ _ _ sym' prod',
      gramEq.symm ▸ gram.smul ha,?_⟩
    · intro i
      apply (mem_mixedStressPencil_ker_iff _ _ _ _).mpr
      intro q hq
      have hz := (mem_mixedStressPencil_ker_iff j C u (b i)).mp (right i) q hq
      simpa [mixedStressCovector,ContinuousLinearMap.comp_apply] using
        congrArg (fun x : ℝ => c * (a * x)) hz
    · intro i
      refine ⟨C.ker.smul_mem _ (left i).1,fun v => ?_⟩
      have hz := (left i).2 v
      simpa [mixedStressCovector,ContinuousLinearMap.comp_apply] using
        congrArg (fun x : ℝ => c⁻¹ * (a * x)) hz
    · intro hirr
      apply native_gaussian_correction_at_irrational e (a • u) X (a • F) (a • H) sym' prod' pos'
        (gramEq.symm ▸ gram.smul ha)
      simpa only [nativePhysicalRatio,pair] using hirr
  · unfold nativePhysicalRatio
    rw [pair]
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
    let Z' := sqrtWeightedColumns (phaseImaginaryWeight (a • H)) X
    have gscale : twoColumnGram Z' = a • twoColumnGram Z := by
      rw [show twoColumnGram Z' = phaseRowGram X (a • F) from
        sqrtWeightedColumns_gram_eq_phaseRowGram _ _ _ sym' prod' pos'.posSemidef,
        show twoColumnGram Z = phaseRowGram X F from
        sqrtWeightedColumns_gram_eq_phaseRowGram _ _ _ sym prod pos.posSemidef,gramEq]
    have cross : gramCross Z' = a * gramCross Z := by
      simp [gramCross,gscale,Complex.smul_im]
    have det : gramDet Z' = a^2 * gramDet Z := by
      simp only [gramDet,gscale,Matrix.det_fin_two,Matrix.smul_apply,Complex.real_smul,
        Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im] <;> ring
    change spectralRatio (gramCross Z') (gramDet Z') = spectralRatio (gramCross Z) (gramDet Z)
    rw [cross,det,native_spectral_ratio_radial a _ _ ha]

/-- The Haar estimate for homogeneous quadratics of the actual affine
frequency on the chosen angular source. The same constant and exponent
work for all raw parameters in each requested compact set. -/
def NativeRawQuadraticSublevels {X Z : Type*} [TopologicalSpace X] [MeasurableSpace Z]
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (angle : X × Z → P)
    (U : Set X) (Kz : Set Z) (μ : Measure Z) : Prop :=
  ∀ T : Set X, IsCompact T → T ⊆ U →
    ∃ C ε : ℝ, ∃ m : ℕ, 0 < C ∧ 0 < ε ∧ 0 < m ∧
      ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
        homogeneousCoefficientNorm (Q.comp chart.toLinearMap) = 1 →
        ∀ t : ℝ, 0 < t → t < ε →
          μ {z ∈ Kz | |Q (chart (1,angle (p,z)))| ≤ t} ≤
            ENNReal.ofReal (C * t ^ ((m : ℝ)⁻¹))

/-- The first coordinate of the normalized covector in the original
affine chart is its radial multiplier. Its square is bounded on the
very compact set used for the angular sublevel estimate. -/
private theorem native_raw_sublevels_of_radial
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MeasurableSpace Z]
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (angle : X × Z → P)
    (U : Set X) (Kz : Set Z) (compact : IsCompact Kz) (μ : Measure Z)
    (rad : X × Z → ℝ)
    (smooth : ContinuousOn (fun w => rad w • chart (1,angle w)) (U ×ˢ Kz))
    (normalized : ∀ T : Set X, IsCompact T → T ⊆ U →
      ∃ C ε : ℝ, ∃ m : ℕ, 0 < C ∧ 0 < ε ∧ 0 < m ∧
        ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
          homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
          ∀ t : ℝ, 0<t → t<ε →
            μ {z ∈ Kz | |Q (rad (p,z) • chart (1,angle (p,z)))| ≤ t} ≤
              ENNReal.ofReal (C * t ^ ((m:ℝ)⁻¹))) :
    NativeRawQuadraticSublevels chart angle U Kz μ := by
  intro T hT hTU
  let square := fun w : X × Z =>
    ((chart.symm (rad w • chart (1,angle w))).1)^2
  have regular : ContinuousOn square (T ×ˢ Kz) :=
    ((continuous_fst.comp chart.symm.continuous).comp_continuousOn
      (smooth.mono (Set.prod_mono hTU Subset.rfl))).pow 2
  obtain ⟨b,hb⟩ := (hT.prod compact).bddAbove_image regular
  let B₁ := max 1 b
  have hB : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bound (p : X) (hp : p∈T) (z : Z) (hz : z∈Kz) : (rad (p,z))^2 ≤ B₁ := by
    have cutoff : square (p,z) ≤ b := hb ⟨(p,z),⟨hp,hz⟩,rfl⟩
    simpa [square,B₁] using cutoff.trans (le_max_right 1 b)
  obtain ⟨C,ε,m,hC,hε,hm,measureBound⟩ := normalized T hT hTU
  let exponent := ((m:ℝ)⁻¹)
  refine ⟨C * B₁ ^ exponent, ε / B₁, m,
    mul_pos hC (Real.rpow_pos_of_pos hB _), div_pos hε hB, hm, ?_⟩
  intro p hp Q unitQ t ht small
  have sSmall : B₁*t < ε := by simpa only [mul_comm t B₁] using (lt_div_iff₀ hB).mp small
  calc
    _ ≤ μ {z ∈ Kz | |Q (rad (p,z) • chart (1,angle (p,z)))| ≤ B₁*t} := by
      apply measure_mono
      rintro z ⟨hz,test⟩
      refine ⟨hz,?_⟩
      calc
        _ = (rad (p,z))^2 * |Q (chart (1,angle (p,z)))| := by
          rw [Q.map_smul,smul_eq_mul,← sq,abs_mul,abs_of_nonneg (sq_nonneg _)]
        _ ≤ B₁*t := mul_le_mul (bound p hp z hz) test (abs_nonneg _) hB.le
    _ ≤ ENNReal.ofReal (C * (B₁*t)^exponent) :=
      measureBound p hp Q unitQ _ (mul_pos hB ht) sSmall
    _ = _ := by rw [Real.mul_rpow hB.le ht.le,mul_assoc]

private theorem weak_surjective_affine_derivative {X₁ X₂ X₃ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup X₃] [NormedSpace ℝ X₃]
    (x : X₁) (f : X₁ → X₂) (L : X₁ →L[ℝ] X₂) (g : X₂ → X₃) (T : X₂ →L[ℝ] X₃)
    (affine : ∀ y, f y = f 0 + L y) (hg : HasFDerivAt g T (f x))
    (onto : Function.Surjective (fderiv ℝ (fun y => g (f y)) x)) :
    Function.Surjective (T.comp L) := by
  have linearPart : HasFDerivAt (fun y : X₁ => f 0 + L y) L x :=
    (hasFDerivAt_const_add_iff (f 0)).2 L.hasFDerivAt
  have hf : HasFDerivAt f L x := linearPart.congr_of_eventuallyEq (Eventually.of_forall affine)
  have hcomp : HasFDerivAt (fun y => g (f y)) (T.comp L) x := hg.comp x hf
  rwa [hcomp.fderiv] at onto

private theorem weak_full_jet_sampling {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hon : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (slice : K →L[ℝ] P) (σ : C₀.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C₀ (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C₀ (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ (chart (1,0)))).comp
      ((mixedStressRieszPencil j C₀).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ a : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i a))
    (keep : Set (StrongDual ℝ V × StrongDual ℝ V))
    (hkeep : keep ∈ 𝓝 (chart (1,0),(b₁ : StrongDual ℝ V)))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (p₀ : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base) :
    let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
    let Raw := A × J
    let v₀ : Raw := (p₀,(C₀,d₀))
    let rank := fun v : Raw => fun y : P => finrank ℝ (mixedStressPencil j v.2.1 (chart (1,y))).ker
    ∃ d : ℕ,
      let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
      ∃ Φ : OpenPartialHomeomorph Z {v : P // rank v₀ v = 2}, ∃ Ψ : P → Z, ∃ z₀ : Z,
      ∃ U : Set Raw, ∃ W : Set Z, ∃ X : Set P, ∃ ψ : Raw × Z → P, ∃ q : ℚ,
        finrank ℝ Z + 5 = finrank ℝ V ∧ z₀ ∈ Φ.source ∧ IsOpen U ∧ v₀ ∈ U ∧ IsOpen W ∧
        z₀ ∈ W ∧ W ⊆ Φ.source ∧ IsOpen X ∧ (Φ z₀).val ∈ X ∧ ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
        (∀ z ∈ W, ψ (v₀,z) = (Φ z).val) ∧
        (∀ v ∈ U, ∀ z ∈ W, ψ (v,z) ∈ X ∧ Ψ (ψ (v,z)) = z ∧ ∀ y ∈ X, (rank v y = 2 ∧ Ψ y = z) ↔ ψ (v,z) = y) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀
          (chart (1,ψ (v₀,z₀))))).comp (mixedStressRieszPencil j C₀)) ∧
        (∃ δ>0, IsCompact (Metric.closedBall z₀ δ) ∧ Metric.closedBall z₀ δ ⊆ W ∧
          ∀ μ : Measure Z, IsAddHaarMeasure μ →
            NativeRawQuadraticSublevels chart ψ U (Metric.closedBall z₀ δ) μ) ∧
        ∀ μ : Measure Z, IsAddHaarMeasure μ →
        ∃ b : Raw × Z → Fin 2 → StrongDual ℝ V, ∃ Q : Raw × Z → Fin 2 → S,
        ∃ H : Raw × Z → Matrix «ι» «ι» ℂ, ∃ z : Raw → Z, ∃ G : Set (Raw × Z), ∃ ρ : ℝ,
          let ξ := fun w => chart (1,ψ w)
          let rate := fun w : Raw × Z => nativePhysicalRatio j metric e w.1.2.1 w.1.2.2 (ξ w) (b w) (Q w) (H w)
          0 < ρ ∧ IsOpen G ∧ (v₀,z₀) ∈ G ∧ G ⊆ U ×ˢ W ∧ z v₀ = z₀ ∧ (ξ (v₀,z₀),b (v₀,z₀) 0) ∈ keep ∧
          (∀ w ∈ G, NativePhysicalSampleAt j metric e w.1.2.1 w.1.2.2 (ξ w) (b w) (Q w) (H w) ∧ ContDiffAt ℝ ∞ rate w) ∧
          (∀ i, ContDiffOn ℝ ∞ (fun w => b w i) G) ∧
          (∀ i, ContDiffOn ℝ ∞ (fun w => Q w i) G) ∧ ContDiffOn ℝ ∞ H G ∧
          (∀ support : Set Z, IsCompact support → NativeHaarSampling μ rate v₀ z₀ G support) ∧
          ∀ p : A, dist p p₀ ≤ ρ → ∀ C : S →L[ℝ] N, ‖C-C₀‖ ≤ ρ → ∀ «D» : V →L[ℝ] S →L[ℝ] N,
          ‖«D»-d₀‖ ≤ ρ →
            let v : Raw := (p,(C,«D»))
            let w := (v,z v)
            let T := nativePhysicalPair j metric e C «D» (ξ w) (b w) (Q w)
            w ∈ G ∧ ContDiffAt ℝ ∞ z v ∧ Ψ (ψ w) = z v ∧ rank v (ψ w) = 2 ∧
            rankQKernelGraph C₀ C σ ∈ C.ker ∧
            0 < sign * mixedStressCovector j (ξ w) (ξ w) (rankQKernelGraph C₀ C σ) ∧
            rate w = quadraticSurd q ∧ (∀ i, mixedStressPencil j C (ξ w) (b w i) = 0) ∧
            (∀ i, Q w i ∈ C.ker ∧ ∀ y, mixedStressCovector j (ξ w) y (Q w i) = 0) ∧
            OpenedScalarCorrection e (ξ w) (H w) T.1 T.2 := by
  intro J Raw v₀ rank
  letI : CompleteSpace J := FiniteDimensional.complete ℝ J
  let B := fun v : Raw => v.2.1
  let u := chart (1,0)
  let cut := affineAngularSlice chart slice
  have hfull : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp (mixedStressRieszPencil j C₀)) := by
    intro L
    obtain ⟨x,hx⟩ := hn L
    exact ⟨cut x,hx⟩
  have hB : ContDiff ℝ ∞ B := contDiff_fst.comp contDiff_snd
  obtain ⟨d,Ubase,hBaseOp,hBase₀,_,hsiz,hosts⟩ := exists_native_ordinary_family_at_elected_mixedStress_angle
    (M := M) hr j B v₀ isOpen_univ (mem_univ _) hB.contDiffOn hon hdim chart hcor hfull
  obtain ⟨Urec,hRecOp,hRec₀,schurAt⟩ :=
    exists_mixedStress_recentered_schur_neighborhood j C₀ chart hfull
  let U₀ := Ubase ∩ Urec
  have hOp : IsOpen U₀ := hBaseOp.inter hRecOp
  have h₀ : (0:P)∈U₀ := ⟨hBase₀,hRec₀⟩
  let guard := (fun v : StrongDual ℝ V => (chart.symm v).2) ⁻¹' U₀
  have hguardOpen : IsOpen guard := hOp.preimage (continuous_snd.comp chart.symm.continuous)
  have hguardMem : u ∈ guard := by
    change (chart.symm (chart (1,0))).2 ∈ U₀
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h₀
  have hguard := hguardOpen.mem_nhds hguardMem
  obtain ⟨b₀,_,win⟩ := weak_spectral_time_of_readings j metric hm e C₀ d₀ hon hdim u cut
    σ sign hsign hn b₁ b₂ target hgood zero_lt_one guard hguard keep hkeep
  obtain ⟨ρ,k,q,τ,X,b,Q,H,hρ,_,witness⟩ := weak_physical_crossing_trace
    j metric e C₀ d₀ chart slice σ sign _ 1 U₀ keep win
  let o : J := (C₀,d₀)
  let t₀ := τ o
  let y := fun t : ℝ => (o,t)
  let x := X ∘ y
  have hoDist : dist o o ≤ ρ := by
    calc
      dist o o = 0 := @dist_self J (@Prod.pseudoMetricSpaceMax (S →L[ℝ] N)
        (V →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toPseudoMetricSpace) o
      _ ≤ ρ := hρ.le
  obtain ⟨_,_,hx,hxU,keepHit,hsg,trace,hit,_,_⟩ := witness o hoDist
  have hnode := trace.2.2.mono fun t ht => ht.1
  obtain ⟨Φ,Ψ,z₀,hzΦ,hΦ,hΨ,host⟩ := hosts (x t₀) hxU.1 hnode.self_of_nhds
  let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
  let material := fun v : Raw => base v.1
  have hpr : ContDiff ℝ ∞ (fun v : Raw => v.1) := contDiff_fst
  have hprM : ContMDiff 𝓘(ℝ,Raw) 𝓘(ℝ,A) ∞ (fun v : Raw => v.1) := hpr.contMDiff
  have hbases : ContMDiff 𝓘(ℝ,Raw) 𝓘(ℝ,V) ∞ material := hbase.comp hprM
  obtain ⟨U,W,E,ψ,δsrc,hU,hvU,_,hW,hzW,hWΦ,hE,hxE,hδsrc,hKsrc,hKsub,hψ,href,hpts,hnormal,hunit,hmeasure⟩ :=
    host g material univ isOpen_univ (mem_univ _) hbases.contMDiffOn
  have hexact (v) (hv : v ∈ U) (z) (hz : z ∈ W) : rank v (ψ (v,z)) = 2 := by
    have h := hunit (v,z) ⟨hv,hz⟩
    have hh := h.2.2
    rw [h.2.1] at hh
    exact hh
  let ξ := fun w : Raw × Z => chart (1,ψ w)
  have hchartCenter : ψ (v₀,z₀) = x t₀ := (href z₀ hzW).trans hΦ
  have hbaseΨ : Ψ (x t₀) = z₀ := (congrArg Ψ hchartCenter).symm.trans (hpts v₀ hvU z₀ hzW).2.1
  have hcΨ : ContinuousAt (Ψ ∘ x) t₀ :=
    ContinuousAt.comp (f := x) (g := Ψ) hΨ.continuousAt hx.continuousAt
  have hΨW : W ∈ 𝓝 ((Ψ ∘ x) t₀) := by
    change W ∈ 𝓝 (Ψ (x t₀))
    rw [hbaseΨ]
    exact hW.mem_nhds hzW
  have hsame : (fun t => ξ (v₀,Ψ (x t))) =ᶠ[𝓝 t₀] (fun t => chart (1,x t)) := by
    filter_upwards [hnode,hx.continuousAt.eventually (hE.mem_nhds hxE),
      hcΨ.eventually hΨW] with t ht he hw
    have hh := ((hpts v₀ hvU _ hw).2.2 _ he).mp ⟨ht,rfl⟩
    exact congrArg (fun v : P => chart (1,v)) hh
  have hcenterAngle : ξ (v₀,Ψ (x t₀)) = chart (1,x t₀) := hsame.self_of_nhds
  have ho : (v₀,Ψ (x t₀)) ∈ U ×ˢ W := ⟨hvU,hbaseΨ.symm ▸ hzW⟩
  have hξ (w : Raw × Z) (hw : w ∈ U ×ˢ W) : ContDiffAt ℝ ∞ ξ w ∧ rank w.1 (ψ w) = 2 := by
    exact ⟨chart.contDiff.contDiffAt.comp w (contDiffAt_const.prodMk
      (hψ.contDiffAt ((hU.prod hW).mem_nhds hw))),hexact w.1 hw.1 w.2 hw.2⟩
  let center := (v₀,Ψ (x t₀))
  let shape := fun w : Raw × Z => w.1.2.1
  let stress := fun w : Raw × Z => rankQKernelGraph C₀ (shape w) σ
  have hCs : ContDiff ℝ ∞ shape := ((contDiff_fst.comp contDiff_snd).comp contDiff_fst)
  have hpivot : (rankQBlockA C₀ C₀).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hσ : ContinuousAt stress center :=
    (((schur_graphs_smooth_at_pivot C₀ C₀ hpivot).1.comp center hCs.contDiffAt).clm_apply contDiffAt_const).continuousAt
  have hσK : ∀ᶠ w in 𝓝 center, stress w ∈ (shape w).ker := by
    have hpi := (ContinuousAt.comp (f := shape) (g := rankQBlockA C₀)
      (rankQBlockA_contDiff C₀).continuous.continuousAt (hCs.continuous.continuousAt (x := center))).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hpivot)
    filter_upwards [hpi] with w hw
    rw [← shape_kernel_graph_range C₀ (shape w) hon hw]
    exact ⟨σ,rfl⟩
  have hξc := (hξ center ho).1.continuousAt
  have hsigned : ContinuousAt (fun w => sign * mixedStressCovector j (ξ w) (ξ w) (stress w)) center :=
    continuousAt_const.mul (((ContinuousAt.comp (f := ξ) (g := ⇑(ambientMixedAngularPencil j))
      (ambientMixedAngularPencil j).continuous.continuousAt hξc).clm_apply hξc).clm_apply hσ)
  have hp₀ : 0 < sign * mixedStressCovector j (ξ center) (ξ center) (stress center) := by
    exact (congrArg (fun u : StrongDual ℝ V =>
      0 < sign * mixedStressCovector j u u (rankQKernelGraph C₀ C₀ σ)) hcenterAngle).mpr hsg
  have hdomain : ∀ᶠ w in 𝓝 center, w ∈ U ×ˢ W := (hU.prod hW).mem_nhds ho
  obtain ⟨V',hV',hoV,hcenter⟩ := mem_nhds_iff.mp
    (hdomain.and (hσK.and (hsigned.eventually (isOpen_Ioi.mem_nhds hp₀))))
  refine ⟨d,Φ,Ψ,z₀,U,W,E,ψ,q,hsiz,hzΦ,hU,hvU,hW,hzW,hWΦ,hE,hΦ.symm ▸ hxE,hψ,href,hpts,?_,?_,?_⟩
  · let pencil := mixedStressRieszPencil j C₀
    let Aθ := fun θ:P => pencil (chart (1,θ))
    let tangent := (pencil.comp chart.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ ℝ P)
    let θ := x t₀
    have equal : ψ (v₀,z₀)=θ := (href z₀ hzW).trans hΦ
    rw [equal]
    have affine (y:P) : Aθ y=Aθ 0+tangent y := by
      change pencil (chart (1,y))=pencil (chart (1,0))+pencil (chart (0,y))
      rw [←map_add,←map_add]
      simp
    have ontoSchur := weak_surjective_affine_derivative θ Aθ tangent
      (rankQSchur (Aθ θ)) (rankQNormalBlock (Aθ θ)) affine
      (rankQSchur_hasFDerivAt_self (Aθ θ)) (schurAt θ hxU.2).1
    intro M₁
    obtain ⟨v,hv⟩ := ontoSchur M₁
    exact ⟨chart (0,v),hv⟩
  · refine ⟨δsrc,hδsrc,hKsrc,hKsub,?_⟩
    intro μ hμ
    apply native_raw_sublevels_of_radial chart ψ U (Metric.closedBall z₀ δsrc) hKsrc μ _
    · exact hnormal.continuousOn.mono (Set.prod_mono Subset.rfl hKsub)
    · exact fun T hT hTU => hmeasure T hT hTU μ hμ
  intro μ hμ
  letI := hμ
  obtain ⟨b',Q',H',z,G,ρ',hr,hG,hoG,hsub,hz₀,hb₀,_,hphase,hbSmooth,hQSmooth,hHSmooth,hHaar,hmarks⟩ :=
    native_sampling_preserve_right μ j metric hm e C₀ d₀ hon hdim p₀ Ψ x t₀
      (hx.differentiableAt (by simp)) hΨ.differentiableAt q ξ V' hoV hcenter (fun w hw => hξ w (hV' hw).1)
      (b ∘ y) (Q ∘ y) (H ∘ y) (trace.congr_angle hsame)
      ((congrArg (fun u : StrongDual ℝ V =>
        nativePhysicalRatio j metric e C₀ d₀ u (b (y t₀)) (Q (y t₀)) (H (y t₀))) hcenterAngle).trans hit)
  refine ⟨b',Q',H',z,G,ρ',hr,hG,hbaseΨ ▸ hoG,(fun w hw => (hV' (hsub hw)).1),hz₀.trans hbaseΨ,?_,hphase,hbSmooth,hQSmooth,hHSmooth,hbaseΨ ▸ hHaar,?_⟩
  · rw [← hbaseΨ,hb₀]
    change (ξ (v₀,Ψ (x t₀)),(b ∘ y) t₀ 0) ∈ keep
    rw [hcenterAngle]
    exact keepHit
  intro p hp C hC «D» hD
  obtain ⟨hg,hreg,hq,hb,hQ,hcorrection⟩ := hmarks p hp C hC «D» hD
  obtain ⟨hdom,hσ',hpos⟩ := hV' (hsub hg)
  exact ⟨hg,hreg,(hpts _ hdom.1 _ hdom.2).2.1,hexact _ hdom.1 _ hdom.2,hσ',hpos,hq,hb,hQ,hcorrection⟩

local notation "Shape" => S →L[ℝ] N
local notation "Jet" => V →L[ℝ] S →L[ℝ] N
local notation "Raw" => A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))
local notation "Cov" => StrongDual ℝ V

/-- The closed ball from the original ordinary host, including every
translated and dilated mark of this particular cell on the named raw domain. -/
def NativeCellQuadraticWindow {r : ℕ} (c : NativeMarkedCell r A P V S N «ι»)
    (chart : (ℝ × P) ≃L[ℝ] Cov) (μ : Measure (NativeMarkSource r c.d))
    (L : Set (NativeMarkSource r c.d)) (domain : Set Raw) (scale : ℝ) : Prop :=
  ∃ center : NativeMarkSource r c.d, ∃ δ>0,
    IsCompact (Metric.closedBall center δ) ∧
    (∀ v ∈ domain, ∀ a : ℝ, 0≤a → a≤scale → ∀ t∈L,
      c.sectionPoint v + a • t ∈ Metric.closedBall center δ) ∧
    (∃ p₀ : Raw, ∃ b : ℝ, domain ⊆ Metric.closedBall p₀ b ∧
      NativeRawQuadraticSublevels chart c.angle (Metric.closedBall p₀ b) (Metric.closedBall center δ) μ)

theorem NativeCellQuadraticWindow.mono {r : ℕ} {c : NativeMarkedCell r A P V S N «ι»}
    {chart : (ℝ × P) ≃L[ℝ] Cov} {μ : Measure (NativeMarkSource r c.d)}
    {L : Set (NativeMarkSource r c.d)} {U U' : Set Raw} {radius radius' : ℝ}
    (paid : NativeCellQuadraticWindow c chart μ L U radius)
    (domain : U' ⊆ U) (small : radius'≤radius) :
    NativeCellQuadraticWindow c chart μ L U' radius' := by
  obtain ⟨center,δ,hδ,compact,inside,p₀,b,inRaw,prices⟩ := paid
  exact ⟨center,δ,hδ,compact,
    fun v hv a ha hs t ht => inside v (domain hv) a ha (hs.trans small) t ht,
    p₀,b,domain.trans inRaw,prices⟩

/-- The same measured sheet, with a fixed physical test direction for
the Hessian of its registered determinant. The rows move by the kernel
graph of the nominated surjective shape. -/
def NativeCellOrdinaryWindow {r : ℕ} (j : S≃ₗ[ℝ]SymmetricSquare V) (C₀:Shape)
    (c : NativeMarkedCell r A P V S N «ι») (chart:(ℝ×P)≃L[ℝ]Cov)
    (μ:Measure (NativeMarkSource r c.d)) (L:Set (NativeMarkSource r c.d))
    (domain:Set Raw) (scale:ℝ) : Prop :=
  NativeCellQuadraticWindow c chart μ L domain scale ∧
  ∃β:Basis «ι» ℝ Cov, ∃rows:Basis «ι» ℝ C₀.ker, ∃v:Cov, ∃κ:ℝ, 0<κ ∧
    ∀w∈domain,(rankQBlockA C₀ w.2.1).IsInvertible ∧
    ∀a:ℝ,0≤a→a≤scale→∀t∈L,
      let p := fun ξ=>(nativeRegisteredPencilMatrix j β
        (fun i=>rankQKernelGraph C₀ w.2.1 (rows i)) ξ).det
      let u := chart (1,c.angle (w,c.sectionPoint w+a • t))
      κ ≤ |(fderiv ℝ (fderiv ℝ p) u v) v|

theorem NativeCellOrdinaryWindow.mono {r:ℕ} {j:S≃ₗ[ℝ]SymmetricSquare V} {C₀:Shape}
    {c:NativeMarkedCell r A P V S N «ι»} {chart:(ℝ×P)≃L[ℝ]Cov}
    {μ:Measure (NativeMarkSource r c.d)} {L:Set (NativeMarkSource r c.d)}
    {U U':Set Raw} {radius radius':ℝ}
    (paid:NativeCellOrdinaryWindow j C₀ c chart μ L U radius) (sub:U'⊆U) (le:radius'≤radius) :
    NativeCellOrdinaryWindow j C₀ c chart μ L U' radius' := by
  obtain ⟨measure,β,rows,v,κ,pos,price⟩:=paid
  exact ⟨measure.mono sub le,β,rows,v,κ,pos,fun w hw=>
    ⟨(price w (sub hw)).1,fun a ha small t ht=>(price w (sub hw)).2 a ha (small.trans le) t ht⟩⟩

private abbrev nativeSecondChartNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (other : (ℝ × X) ≃L[ℝ] Y) (Q : QuadraticForm ℝ Y) : ℝ :=
  homogeneousCoefficientNorm (Q.comp other.toLinearMap)

/-- The second fresh angle may come from another named chart. For each
such chart a single coefficient floor works on the entire first box. -/
theorem NativeCellOrdinaryWindow.second_chart {r:ℕ} {j:S≃ₗ[ℝ]SymmetricSquare V} {C₀:Shape}
    {c:NativeMarkedCell r A P V S N «ι»} {chart:(ℝ×P)≃L[ℝ]Cov}
    {μ:Measure (NativeMarkSource r c.d)} {L:Set (NativeMarkSource r c.d)} {U:Set Raw} {radius:ℝ}
    (paid:NativeCellOrdinaryWindow j C₀ c chart μ L U radius) :
    ∃β:Basis «ι» ℝ Cov,∃rows:Basis «ι» ℝ C₀.ker,
    ∀{P':Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'],
      ∀other:(ℝ×P')≃L[ℝ]Cov,∃floorValue:ℝ,0<floorValue ∧
      ∀w∈U,(rankQBlockA C₀ w.2.1).IsInvertible ∧ ∀a:ℝ,0≤a→a≤radius→∀t∈L,
        let p := fun ξ=>(nativeRegisteredPencilMatrix j β (fun i=>rankQKernelGraph C₀ w.2.1 (rows i)) ξ).det
        let u := chart (1,c.angle (w,c.sectionPoint w+a • t))
        let Q := LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) u).toLinearMap₁₂
        floorValue ≤ nativeSecondChartNorm other Q := by
  obtain ⟨_,β,rows,v,κ,hκ,paid⟩:=paid
  refine ⟨β,rows,?_⟩
  intro P' _ _ _ other
  obtain ⟨B,hB,bound⟩:=native_hessian_chart_evaluation other v
  refine ⟨κ/B,div_pos hκ hB,?_⟩
  intro w hw
  refine ⟨(paid w hw).1,?_⟩
  intro a ha small t ht p u Q
  exact (div_le_iff₀ hB).mpr ((paid w hw).2 a ha small t ht |>.trans
    ((bound Q).trans_eq (mul_comm _ _)))

/-- Price the same scaled sheet. Haar translation removes the moving
section point. Dilation contributes the reciprocal of the determinant
in the full dimension of this native source. -/
theorem NativeCellQuadraticWindow.scaled_prices {r : ℕ}
    {c : NativeMarkedCell r A P V S N «ι»}
    {chart : (ℝ × P) ≃L[ℝ] Cov} {μ : Measure (NativeMarkSource r c.d)}
    [IsAddHaarMeasure μ] [FiniteDimensional ℝ A]
    {L : Set (NativeMarkSource r c.d)} {domain : Set Raw} {scale : ℝ}
    (paid : NativeCellQuadraticWindow c chart μ L domain scale) :
    ∃ C ε : ℝ, ∃ m : ℕ, 0<C ∧ 0<ε ∧ 0<m ∧
      ∀ v∈domain, ∀ a : ℝ, 0<a → a≤scale →
      ∀ Q : QuadraticForm ℝ Cov, homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
      ∀ t : ℝ, 0<t → t<ε →
        μ {u∈L | |Q (chart (1,c.angle (v,c.sectionPoint v+a • u)))|≤t} ≤
          ENNReal.ofReal ((a ^ finrank ℝ (NativeMarkSource r c.d))⁻¹) *
          ENNReal.ofReal (C*t^((m:ℝ)⁻¹)) := by
  obtain ⟨center,δ,_,_,inside,p₀,b,inRaw,prices⟩ := paid
  have compact : IsCompact (Metric.closedBall p₀ b) := by
    letI : NormedAddCommGroup Shape := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedAddCommGroup Jet := ContinuousLinearMap.toNormedAddCommGroup
    letI : ProperSpace A := FiniteDimensional.proper ℝ A
    letI : ProperSpace Shape := FiniteDimensional.proper ℝ Shape
    letI : ProperSpace Jet := FiniteDimensional.proper ℝ Jet
    letI : ProperSpace (Shape × Jet) := prod_properSpace
    letI : ProperSpace Raw := prod_properSpace
    exact isCompact_closedBall p₀ b
  obtain ⟨C,ε,m,hC,hε,hm,price⟩ := prices _ compact Subset.rfl
  refine ⟨C,ε,m,hC,hε,hm,?_⟩
  intro v hv a ha small Q unitQ t ht hεt
  let bad := {z ∈ Metric.closedBall center δ | |Q (chart (1,c.angle (v,z)))|≤t}
  calc
    _ ≤ μ ((fun u : NativeMarkSource r c.d => a • u) ⁻¹'
        ((fun z => c.sectionPoint v+z) ⁻¹' bad)) := by
      apply measure_mono
      rintro u ⟨hul,hq⟩
      exact ⟨inside v hv a ha.le small u hul,hq⟩
    _ = ENNReal.ofReal ((a ^ finrank ℝ (NativeMarkSource r c.d))⁻¹) * μ bad := by
      letI : MeasurableAdd (NativeMarkSource r c.d) := by
        constructor <;> intro u <;> apply Continuous.measurable <;>
          first | exact continuous_const.add continuous_id | exact continuous_id.add continuous_const
      rw [Measure.addHaar_preimage_smul μ ha.ne',measure_preimage_add,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _))]
    _ ≤ _ := mul_le_mul_right (price v (inRaw hv) Q unitQ t ht hεt) _

private theorem marked_cell_in_right_neighborhood {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C₀ : Shape) (D₀ : Jet) (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    (keep : Set (Cov × Cov)) (hkeep : keep ∈ 𝓝 (s.chart (1,0),(s.right 0 : Cov)))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N «ι», 0 < c.scale ∧ 0 < c.constant ∧ IsOpen c.guard ∧ c.smoothOnGuard ∧
      (let o : Raw := (x,(C₀,D₀))
       let w := (o,c.sectionPoint o)
       (s.chart (1,c.angle w),c.right w 0) ∈ keep) ∧
      ∃ δ : ℝ, 0 < δ ∧ NativeCellOrdinaryWindow j C₀ c s.chart (μ c.d) (L c.d) (Metric.ball (x,(C₀,D₀)) δ) δ ∧
        ∀ v ∈ Metric.ball (x,(C₀,D₀)) δ, c.works j metric e s (μ c.d) (L c.d) v := by
  obtain ⟨d,Φ,Ψ,z₀,U,W,E,ψ,q,_,_,hU,hoU,hW,_,_,_,_,hψ,_,hpts,centerNormal,rawHost,h⟩ :=
    weak_full_jet_sampling hr j metric hm e C₀ D₀ s.onto hdim s.chart s.slice s.stress s.sign
      s.positive s.corank s.normal (s.right 0) (s.right 1) s.target s.readings keep hkeep g x base hbase
  let o : Raw := (x,(C₀,D₀))
  obtain ⟨b,Q,H,z,G,ρ,hρ,hG,_,hsub,hz,keepAt,hsample,hbSmooth,hQSmooth,hHSmooth,hH,hmarks⟩ := h (μ d) (haar d)
  obtain ⟨Op,Wb,a₀,C,n,ho,hp,hw,hb,ha,hC,hs⟩ := hH (L d) (hL d)
  let c : NativeMarkedCell r A P V S N «ι» := ⟨d,Ψ,ψ,z,G,E,b,Q,H,q,a₀,C,n⟩
  have marks (v : Raw) (hv : v ∈ Metric.ball o ρ) :=
    let bounds := (sample_triple_dist_le v o ρ).mp (Metric.mem_ball.mp hv).le
    hmarks v.1 bounds.1 v.2.1 bounds.2.1 v.2.2 bounds.2.2
  have hreg := (marks o (Metric.mem_ball_self hρ)).2.1
  obtain ⟨δ, hδ, hball⟩ :=
    sample_preimage_ball o z ρ hρ hreg.continuousAt Op (ho.mem_nhds hp) Wb (by rw [hz]; exact hw.mem_nhds hb)
  have hsmooth : c.smoothOnGuard := ⟨hbSmooth,hQSmooth,hHSmooth,hψ.mono hsub⟩
  obtain ⟨δsrc,hδsrc,hcompact,hinside,sublevel⟩ := rawHost
  let β : Basis «ι» ℝ Cov := e.dualBasis.map LinearMap.toContinuousLinearMap
  have rank := C₀.toLinearMap.finrank_range_add_finrank_ker
  have full : C₀.toLinearMap.range=⊤ := LinearMap.range_eq_top.mpr s.onto
  rw [full,finrank_top] at rank
  have size : finrank ℝ C₀.ker=Fintype.card «ι» := by
    have eqdim:=Module.finrank_eq_card_basis e
    change finrank ℝ N+finrank ℝ C₀.ker=finrank ℝ S at rank
    omega
  let rows : Basis «ι» ℝ C₀.ker := (Module.finBasisOfFinrankEq ℝ C₀.ker size).reindex
    (Fintype.equivFin «ι»).symm
  let cur := fun w:Raw=>fun i=>rankQKernelGraph C₀ w.2.1 (rows i)
  let freq := fun w:Raw×NativeMarkSource r d=>s.chart (1,ψ w)
  have reg₀ := marks o (Metric.mem_ball_self hρ)
  have hcenter : (o,z₀)∈G := hz ▸ reg₀.1
  have corank : finrank ℝ (mixedStressPencil j C₀ (freq (o,z₀))).ker=2 := by
    change finrank ℝ (mixedStressPencil j C₀ (s.chart (1,ψ (o,z₀)))).ker=2
    rw [←hz]; exact reg₀.2.2.2.1
  obtain ⟨v,hv⟩:=native_registered_hessian_direction j C₀ β rows (freq (o,z₀)) corank centerNormal
  let H₂ := fun w:Raw×NativeMarkSource r d=>
    (fderiv ℝ (fderiv ℝ (fun ξ=>(nativeRegisteredPencilMatrix j β (cur w.1) ξ).det))
      (freq w) v) v
  have atCenter : H₂ (o,z₀)≠0 := by
    simpa only [H₂,cur,o,openedKernelGraph_self] using hv
  let κ₀ := |H₂ (o,z₀)|/2
  have posκ : 0<κ₀ := half_pos (abs_pos.mpr atCenter)
  have strict : κ₀ < |H₂ (o,z₀)| := half_lt_self (abs_pos.mpr atCenter)
  have pivot : (rankQBlockA C₀ C₀).IsInvertible := by
    rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let readShape := fun w : Raw × NativeMarkSource r d => w.1.2.1
  have readCont : ContinuousAt readShape (o,z₀) :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt
  have pivots : ∀ᶠ w:Raw×NativeMarkSource r d in 𝓝 (o,z₀),(rankQBlockA C₀ w.1.2.1).IsInvertible :=
    (ContinuousAt.comp (f := readShape) (g := rankQBlockA C₀) (x := (o,z₀))
      (rankQBlockA_contDiff C₀).continuous.continuousAt readCont).eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds pivot)
  have graph : ContinuousAt (fun w:Raw×NativeMarkSource r d=>cur w.1) (o,z₀) := by
    have graphCont := ContinuousAt.comp (f := readShape) (g := rankQKernelGraph C₀) (x := (o,z₀))
      (schur_graphs_smooth_at_pivot C₀ C₀ pivot).1.continuousAt readCont
    apply continuousAt_pi.mpr
    intro l
    exact graphCont.clm_apply
      (show ContinuousAt (fun _ : Raw × NativeMarkSource r d => rows l) (o,z₀) from continuousAt_const)
  have fcont : ContinuousAt freq (o,z₀) := s.chart.continuous.continuousAt.comp
    (continuousAt_const.prodMk (hψ.contDiffAt ((hU.prod hW).mem_nhds (hsub hcenter))).continuousAt)
  have nearPrice : ∀ᶠ w:Raw×NativeMarkSource r d in 𝓝 (o,z₀),
      (rankQBlockA C₀ w.1.2.1).IsInvertible ∧ κ₀ < |H₂ w| :=
    pivots.and (((native_registered_hessian_continuous j β v).continuousAt.comp
      (graph.prodMk fcont)).abs.eventually (Ioi_mem_nhds strict))
  obtain ⟨finalRadius, posRadius, small, bound, contained, inU, stays, prices⟩ :=
    uniform_dilated_marks o z z₀ hz hreg.continuousAt U (hU.mem_nhds hoU) (L d) (hL d) δ δsrc hδ hδsrc
      (fun w => (rankQBlockA C₀ w.2.1).IsInvertible) (fun w => κ₀ < |H₂ w|) nearPrice
  have sourcePrice : NativeCellQuadraticWindow c s.chart (μ d) (L d) (Metric.ball o finalRadius) finalRadius :=
    ⟨z₀, δsrc, hδsrc, hcompact, stays, o, bound, contained,
      fun T hT hsubT => sublevel (μ d) (haar d) T hT (hsubT.trans inU)⟩
  have finalPrice : NativeCellOrdinaryWindow j C₀ c s.chart (μ d) (L d) (Metric.ball o finalRadius) finalRadius :=
    ⟨sourcePrice, β, rows, v, κ₀, posκ, fun w hw =>
      ⟨(prices w hw).1, fun a ha hs t ht => ((prices w hw).2 a ha hs t ht).le⟩⟩
  refine ⟨c,ha,hC,hG,hsmooth,?_,finalRadius,posRadius,finalPrice,?_⟩
  · change (s.chart (1,ψ (o,z o)),b (o,z o) 0) ∈ keep
    have atOrigin : z o = z₀ := hz
    rw [atOrigin]
    exact keepAt
  intro v hv
  obtain ⟨hρv,hop,hzv⟩ := hball (Metric.ball_subset_ball small hv)
  obtain ⟨hGv,hsm,hinv,h₂,hker,hpos,hq,hb,hQ,hGauss⟩ := marks v hρv
  exact ⟨hGv,hsm,hinv,h₂,hker,hpos,hq,hb,hQ,hGauss,hψ.contDiffAt ((hU.prod hW).mem_nhds (hsub hGv)),hsample,fun t ht => hpts t.1 (hsub ht).1 t.2 (hsub ht).2,hs v hop (z v) hzv⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual coefficient of the first right vector, read in the fixed
weak output coordinates. The projection can move with the material point. -/
def nativeWeakRightRead (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (weak : StrongDual ℝ N →L[ℝ] F)
    (C : Shape) (ξ β : Cov) : F :=
  weak (metricRowCoefficient metric C (mixedStressCovector j ξ β))

private theorem weakRightRead_continuousAt {X : Type*} [TopologicalSpace X]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S,q≠0 → 0<metric q q) {x : X}
    {weak : X → StrongDual ℝ N →L[ℝ] F} {C : X → Shape} {ξ β : X → Cov}
    (sur : Function.Surjective (C x)) (hw : ContinuousAt weak x)
    (hC : ContinuousAt C x) (hξ : ContinuousAt ξ x) (hβ : ContinuousAt β x) :
    ContinuousAt (fun z => nativeWeakRightRead j metric (weak z) (C z) (ξ z) (β z)) x := by
  have read := (ContinuousAt.comp (f := ξ) (g := ⇑(ambientMixedAngularPencil j))
    (ambientMixedAngularPencil j).continuous.continuousAt hξ).clm_apply hβ
  exact hw.clm_apply (read.clm_comp (ContinuousAt.comp (f := C) (g := metricRowRightInverse metric)
    (metricRowRightInverse_smooth metric hm _ sur).continuousAt hC))

def nativeSampledWeakRight {r : ℕ} (c : NativeMarkedCell r A P V S N «ι»)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (weak : A → StrongDual ℝ N →L[ℝ] F) (chart : (ℝ × P) ≃L[ℝ] Cov)
    (v : Raw) (a : ℝ) (t : NativeMarkSource r c.d) : F :=
  let w := (v,c.sectionPoint v+a • t)
  nativeWeakRightRead j metric (weak v.1) v.2.1 (chart (1,c.angle w)) (c.right w 0)

/-- Both strict inequalities hold for the same native source, including
its zero angular scale. The measure and support are chosen as in the
ordinary Gaussian correction. -/
theorem weak_native_sampled_stress_window_with_quadratics {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S,q≠0 → 0<metric q q) (e : Basis «ι» ℝ V)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C : Shape) («D» : Jet) (s : NativeCubicCenter r j metric e C «D» P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (weak : A → StrongDual ℝ N →L[ℝ] F) (hw : ContinuousAt weak x)
    (visible : nativeWeakRightRead j metric (weak x) C (s.chart (1,0)) (s.right 0) ≠ 0)
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N «ι», 0<c.constant ∧ IsOpen c.guard ∧ c.smoothOnGuard ∧
      ∃ η : ℝ, 0<η ∧ η≤c.scale ∧
      NativeCellOrdinaryWindow j C c s.chart (μ c.d) (L c.d) (Metric.ball (x,(C,«D»)) η) η ∧
      ∀ y ∈ Metric.ball (((x,(C,«D»)) : Raw),((s.stress : S),s.sign)) η,
        c.works j metric e s (μ c.d) (L c.d) y.1 ∧
        ∀ a : ℝ, 0≤a → a≤η → ∀ t∈L c.d,
          η<c.sampledStress j s.chart y.1 y.2.1 y.2.2 a t ∧
          ∀ p' : A,dist p' x≤η →
            η<‖nativeSampledWeakRight c j metric (fun _ => weak p') s.chart y.1 a t‖ := by
  let keep := {q : Cov × Cov | nativeWeakRightRead j metric (weak x) C q.1 q.2 ≠ 0}
  have allowed : keep ∈ 𝓝 (s.chart (1,0),(s.right 0 : Cov)) :=
    (weakRightRead_continuousAt (X := Cov × Cov) (x := (s.chart (1,0),(s.right 0 : Cov)))
      (C := fun _ => C) (weak := fun _ => weak x) (ξ := Prod.fst) (β := Prod.snd)
      j metric hm s.onto continuousAt_const continuousAt_const
      continuous_fst.continuousAt continuous_snd.continuousAt).eventually_ne visible
  obtain ⟨c,hscale,hc,hG,hsmooth,centerWeak,δ,hδ,sublevel,works⟩ :=
    marked_cell_in_right_neighborhood hr j metric hm e hdim C «D» s keep allowed g x base hbase μ haar L hL
  let o : Raw := (x,(C,«D»))
  let Z := NativeMarkSource r c.d
  let w₀ := (o, c.sectionPoint o)
  let ξ (w : Raw × Z) := s.chart (1, c.angle w)
  let signAt (w : (Raw × Z) × (S × ℝ)) := w.2.2 * mixedStressCovector j (ξ w.1) (ξ w.1) w.2.1
  let readAt (w : A × Raw × Z) :=
    ‖nativeWeakRightRead j metric (weak w.1) w.2.1.2.1 (ξ w.2) (c.right w.2 0)‖
  obtain ⟨on,hz,_,_,_,sg,_,_,_,_,hang,_,_,_⟩ := works o (Metric.mem_ball_self hδ)
  have centerSign : 0 < c.stressValue j s.chart o (s.stress : S) s.sign := by
    simpa only [NativeMarkedCell.stressValue,o,openedKernelGraph_self] using sg
  have centerNorm : 0 < readAt (x, w₀) := norm_pos_iff.mpr (show
    nativeWeakRightRead j metric (weak x) C (s.chart (1,c.angle w₀)) (c.right w₀ 0) ≠ 0 from centerWeak)
  have hξ : ContinuousAt ξ w₀ :=
    ContinuousAt.comp (f := fun w : Raw × Z => ((1 : ℝ), c.angle w)) (g := ⇑s.chart)
      s.chart.continuous.continuousAt (continuousAt_const.prodMk hang.continuousAt)
  have hb : ContinuousAt (fun w : Raw × Z => c.right w 0) w₀ :=
    ((hsmooth.1 0).contDiffAt (hG.mem_nhds on)).continuousAt
  have hsign : ContinuousAt signAt (w₀, ((s.stress : S), s.sign)) := by
    let pt := (w₀, ((s.stress : S), s.sign))
    have hv : ContinuousAt (fun w : (Raw × Z) × (S × ℝ) => ξ w.1) pt :=
      ContinuousAt.comp (f := Prod.fst) (g := ξ) hξ continuous_fst.continuousAt
    have ht : ContinuousAt (fun w : (Raw × Z) × (S × ℝ) => w.2.1) pt :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hs : ContinuousAt (fun w : (Raw × Z) × (S × ℝ) => w.2.2) pt :=
      (continuous_snd.comp continuous_snd).continuousAt
    exact hs.mul (((ContinuousAt.comp (f := fun w : (Raw × Z) × (S × ℝ) => ξ w.1)
      (g := ⇑(ambientMixedAngularPencil j)) (ambientMixedAngularPencil j).continuous.continuousAt hv).clm_apply hv).clm_apply ht)
  have hread : ContinuousAt readAt (x, w₀) :=
    (weakRightRead_continuousAt (X := A × Raw × Z) (x := (x, w₀))
      (weak := fun w => weak w.1) (C := fun w => w.2.1.2.1) (ξ := fun w => ξ w.2)
      (β := fun w => c.right w.2 0) j metric hm s.onto
      (ContinuousAt.comp (f := Prod.fst) (g := weak) hw continuous_fst.continuousAt)
      (continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousAt
      (ContinuousAt.comp (f := Prod.snd) (g := ξ) hξ continuous_snd.continuousAt)
      (ContinuousAt.comp (f := Prod.snd) (g := fun w => c.right w 0) hb continuous_snd.continuousAt)).norm
  obtain ⟨η,hη,small,cap,prices⟩ :=
    uniform_two_sample_values o ((s.stress : S), s.sign) x c.sectionPoint hz.continuousAt
      (L c.d) (hL c.d) δ c.scale hδ hscale signAt readAt hsign hread centerSign centerNorm
  refine ⟨c,hc,hG,hsmooth,η,hη,cap,sublevel.mono (Metric.ball_subset_ball small) small,?_⟩
  intro y hy
  have hraw : y.1 ∈ Metric.ball o δ :=
    Metric.mem_ball.mpr ((le_max_left _ _).trans_lt ((Metric.mem_ball.mp hy).trans_le small))
  exact ⟨works _ hraw, prices y hy⟩

theorem weak_native_sampled_stress_window {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S,q≠0 → 0<metric q q) (e : Basis «ι» ℝ V)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C : Shape) («D» : Jet) (s : NativeCubicCenter r j metric e C «D» P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (weak : A → StrongDual ℝ N →L[ℝ] F) (hw : ContinuousAt weak x)
    (visible : nativeWeakRightRead j metric (weak x) C (s.chart (1,0)) (s.right 0) ≠ 0)
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N «ι», 0<c.constant ∧ IsOpen c.guard ∧ c.smoothOnGuard ∧
      ∃ η : ℝ, 0<η ∧ η≤c.scale ∧
      ∀ y ∈ Metric.ball (((x,(C,«D»)) : Raw),((s.stress : S),s.sign)) η,
        c.works j metric e s (μ c.d) (L c.d) y.1 ∧
        ∀ a : ℝ, 0≤a → a≤η → ∀ t∈L c.d,
          η<c.sampledStress j s.chart y.1 y.2.1 y.2.2 a t ∧
          ∀ p' : A,dist p' x≤η →
            η<‖nativeSampledWeakRight c j metric (fun _ => weak p') s.chart y.1 a t‖ := by
  obtain ⟨c,hc,op,smooth,η,positive,scale,_,works⟩ :=
    weak_native_sampled_stress_window_with_quadratics hr j metric hm e hdim C «D» s g x weak hw visible base hbase μ haar L hL
  exact ⟨c,hc,op,smooth,η,positive,scale,works⟩

def WeakNativeSignedSamplingCover (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis «ι» ℝ V) (B : Set A) (C₀ : A → Shape) (D₀ : A → Jet) (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ)
    (weak : A → StrongDual ℝ N →L[ℝ] F)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (L : B → ∀ d, Set (NativeMarkSource 96 d)) : Prop :=
    ∃ l : B → StrongDual ℝ Cov, ∃ s : ∀ x : B, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
      (∀ x : B, (s x).stress = τ x ∧ (s x).sign = sg x ∧
        nativeWeakRightRead j metric (weak x) (C₀ x) ((s x).chart (1,0)) ((s x).right 0) ≠ 0) ∧
      ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell 96 A (l i.val).ker V S N «ι»,
      ∃ U : centers → Set B, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
        ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
        (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ «D» : Jet, ‖«D»-D₀ z‖ ≤ ρ →
        ∀ σ : S, ‖σ-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
          (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,«D»)) ∧
            ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ t ∈ L i.val (c i).d,
              ρ < (c i).sampledStress j (s i.val).chart (p,(C,«D»)) σ a scale t ∧
              ∀ p' : A, dist p' (z:A)≤ρ →
                ρ < ‖nativeSampledWeakRight (c i) j metric (fun _ => weak p') (s i.val).chart (p,(C,«D»)) scale t‖

/-- The raw triples admitted by one sheet of the compact source cover. -/
def nativeRawCoverBody {B : Set A} (C : A → Shape) (D₁ : A → Jet)
    (W : Set B) (r : ℝ) : Set Raw :=
  {v | ∃ z∈W, dist v.1 (z:A)≤r ∧ ‖v.2.1-C z‖≤r ∧ ‖v.2.2-D₁ z‖≤r}

def WeakNativeSignedQuadraticCover (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis «ι» ℝ V) (B : Set A) (C₀ : A → Shape) (D₀ : A → Jet) (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ)
    (weak : A → StrongDual ℝ N →L[ℝ] F)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (L : B → ∀ d, Set (NativeMarkSource 96 d)) : Prop :=
    ∃ l : B → StrongDual ℝ Cov, ∃ s : ∀ x : B, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
      (∀ x : B, (s x).stress = τ x ∧ (s x).sign = sg x ∧
        nativeWeakRightRead j metric (weak x) (C₀ x) ((s x).chart (1,0)) ((s x).right 0) ≠ 0) ∧
      ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell 96 A (l i.val).ker V S N «ι»,
      ∃ U : centers → Set B, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
        ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
        (c i).smoothOnGuard ∧
        NativeCellOrdinaryWindow j (C₀ i.val) (c i) (s i.val).chart (μ i.val (c i).d) (L i.val (c i).d)
          (nativeRawCoverBody C₀ D₀ (U i) ρ) ρ ∧ ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ «D» : Jet, ‖«D»-D₀ z‖ ≤ ρ →
        ∀ σ : S, ‖σ-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
          (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,«D»)) ∧
            ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ t ∈ L i.val (c i).d,
              ρ < (c i).sampledStress j (s i.val).chart (p,(C,«D»)) σ a scale t ∧
              ∀ p' : A, dist p' (z:A)≤ρ →
                ρ < ‖nativeSampledWeakRight (c i) j metric (fun _ => weak p') (s i.val).chart (p,(C,«D»)) scale t‖


/-- First choose the native source retaining its original weak right, then take the finite uniform material subcover. -/
theorem compact_weak_native_quadratic_cover
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (B : Set A) (hB : IsCompact B) (C₀ : A → Shape) (D₀ : A → Jet)
    (hc : ContinuousOn C₀ B) (hd : ContinuousOn D₀ B)
    (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ) (ht : ContinuousOn (fun x => ((τ x : (C₀ x).ker) : S)) B) (hs : ContinuousOn sg B)
    (weak : A → StrongDual ℝ N →L[ℝ] F) (hweak : ∀ x∈B,ContinuousAt weak x)
    (elect : ∀ x∈B, ∃ l : StrongDual ℝ Cov,
      ∃ s : NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) l.ker l.ker (Fin 96),
        s.stress=τ x ∧ s.sign=sg x ∧
          nativeWeakRightRead j metric (weak x) (C₀ x) (s.chart (1,0)) (s.right 0) ≠ 0)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : B → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    WeakNativeSignedQuadraticCover j metric e B C₀ D₀ τ sg weak μ L := by
  classical
  choose l s hτ hsg kept using fun x : B => elect x.val x.property
  refine ⟨l, s, fun x => ⟨hτ x, hsg x, kept x⟩, ?_⟩
  exact finite_signed_sample_cover B hB C₀ D₀ (fun x => (τ x : S)) sg hc hd ht hs
    (fun x => (((s x).stress : S), (s x).sign)) (fun x => Prod.ext (congrArg Subtype.val (hτ x)) (hsg x))
    (fun x => NativeMarkedCell 96 A (l x).ker V S N «ι»)
    (fun _ c => NativeMarkSource 96 c.d) (fun x c => L x c.d)
    (fun _ c => c.scale) (fun _ c => c.constant) (fun _ c => IsOpen c.guard) (fun _ c => c.smoothOnGuard)
    (fun x c => NativeCellOrdinaryWindow j (C₀ x) c (s x).chart (μ x c.d) (L x c.d))
    (fun _ _ _ _ _ _ paid sub le => NativeCellOrdinaryWindow.mono paid sub le)
    (fun x c => c.works j metric e (s x) (μ x c.d) (L x c.d))
    (fun x c => c.sampledStress j (s x).chart)
    (fun x c q v a t => ‖nativeSampledWeakRight c j metric (fun _ => weak q) (s x).chart v a t‖)
    (fun x => weak_native_sampled_stress_window_with_quadratics (by decide) j metric hm e hdim (C₀ x) (D₀ x)
      (s x) g x.val weak (hweak _ x.property) (kept x) base hbase (μ x) (haar x) (L x) (hL x))

theorem compact_weak_native_sampled_stress_cover
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (B : Set A) (hB : IsCompact B) (C₀ : A → Shape) (D₀ : A → Jet)
    (hc : ContinuousOn C₀ B) (hd : ContinuousOn D₀ B)
    (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ) (ht : ContinuousOn (fun x => ((τ x : (C₀ x).ker) : S)) B) (hs : ContinuousOn sg B)
    (weak : A → StrongDual ℝ N →L[ℝ] F) (hweak : ∀ x∈B,ContinuousAt weak x)
    (elect : ∀ x∈B, ∃ l : StrongDual ℝ Cov,
      ∃ s : NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) l.ker l.ker (Fin 96),
        s.stress=τ x ∧ s.sign=sg x ∧
          nativeWeakRightRead j metric (weak x) (C₀ x) (s.chart (1,0)) (s.right 0) ≠ 0)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : B → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    WeakNativeSignedSamplingCover j metric e B C₀ D₀ τ sg weak μ L := by
  obtain ⟨l,s,spec,centers,c,U,ρ,pos,cover,work⟩ :=
    compact_weak_native_quadratic_cover j metric hm e hdim B hB C₀ D₀ hc hd τ sg ht hs weak hweak elect g base hbase μ haar L hL
  refine ⟨l,s,spec,centers,c,U,ρ,pos,cover,?_⟩
  intro i
  obtain ⟨op,mem,scale,fee,guard,smooth,_,rest⟩ := work i
  exact ⟨op,mem,scale,fee,guard,smooth,rest⟩

theorem WeakNativeSignedSamplingCover.toSmooth
    {j : S ≃ₗ[ℝ] SymmetricSquare V} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis «ι» ℝ V} {B : Set A} {C₀ : A → Shape} {D₀ : A → Jet}
    {τ : ∀ x,(C₀ x).ker} {sg : A → ℝ} {weak : A → StrongDual ℝ N →L[ℝ] F}
    {μ : B → ∀ d,Measure (NativeMarkSource 96 d)} {L : B → ∀ d,Set (NativeMarkSource 96 d)}
    (cover : WeakNativeSignedSamplingCover j metric e B C₀ D₀ τ sg weak μ L) :
    SmoothNativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L := by
  obtain ⟨l,s,centers,t,c,U,ρ,pos,spans,boxes⟩ := cover
  refine ⟨l,s,fun x => ⟨(centers x).1,(centers x).2.1⟩,t,c,U,ρ,pos,spans,?_⟩
  intro i
  obtain ⟨opened,here,scale,constant,guard,smooth,paid⟩ := boxes i
  refine ⟨opened,here,scale,constant,guard,smooth,?_⟩
  intro z hz p hp C hC «D» hD σ hσ a ha
  obtain ⟨works,sample⟩ := paid z hz p hp C hC «D» hD σ hσ a ha
  exact ⟨works,fun b hb small t ht => (sample b hb small t ht).1⟩

/-- A covector in a changed output frame reads the original weak coordinates
after precomposition by that frame. This is continuous on all ambient
operators, including perturbations of a nominated orthogonal action. -/
def weakOutputOrbitRead (weak : StrongDual ℝ N →L[ℝ] F) :
    (N →L[ℝ] N) →L[ℝ] (StrongDual ℝ N →L[ℝ] F) :=
  ((ContinuousLinearMap.compL ℝ (StrongDual ℝ N) (StrongDual ℝ N) F) weak).comp
    (ContinuousLinearMap.compL ℝ N N ℝ).flip

@[simp] theorem weakOutputOrbitRead_apply (weak : StrongDual ℝ N →L[ℝ] F)
    (O : N →L[ℝ] N) (l : StrongDual ℝ N) :
    weakOutputOrbitRead weak O l = weak (l.comp O) := rfl

theorem compact_weak_quadratic_output_sampling
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis «ι» ℝ V)
    (dim : finrank ℝ S=finrank ℝ N+finrank ℝ V) (B : Set A) (compact : IsCompact B)
    (C : A → Shape) (D₁ : A → Jet) (hc : ContinuousOn C B) (hd : ContinuousOn D₁ B)
    (τ : ∀ x,(C x).ker) (sg : A → ℝ)
    (ht : ContinuousOn (fun x => (τ x:S)) B) (hs : ContinuousOn sg B)
    (weak : StrongDual ℝ N →L[ℝ] F)
    (elect : ∀ x∈B,∀ T : N ≃L[ℝ] N, ∃ l : StrongDual ℝ Cov,
      ∃ s : NativeCubicCenter 96 j metric e (T.toContinuousLinearMap.comp (C x))
        (outputChangedJet T.toContinuousLinearMap (D₁ x)) l.ker l.ker (Fin 96),
        (s.stress:S)=(τ x:S) ∧ s.sign=sg x ∧
          weak ((metricRowCoefficient metric (T.toContinuousLinearMap.comp (C x))
            (mixedStressCovector j (s.chart (1,0)) (s.right 0))).comp T.toContinuousLinearMap)≠0)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d,Measure (NativeMarkSource 96 d)) (haar : ∀ x d,(μ x d).IsAddHaarMeasure)
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (hL : ∀ x d,IsCompact (L x d)) :
    WeakNativeSignedQuadraticCover j metric e (B ×ˢ orthogonalOutputActions N)
      (outputOrbitShape C) (outputOrbitJet D₁) (outputOrbitStress C τ) (fun z => sg z.1)
      (fun z => weakOutputOrbitRead weak z.2)
      (fun z => μ ⟨z.val.1,z.property.1⟩) (fun z => L ⟨z.val.1,z.property.1⟩) := by
  let marks := B ×ˢ orthogonalOutputActions N
  have proj : MapsTo (Prod.fst : A × (N →L[ℝ] N) → A) marks B := fun _ hz => hz.1
  have hc' : ContinuousOn (outputOrbitShape C) marks :=
    continuous_snd.continuousOn.clm_comp (hc.comp continuous_fst.continuousOn proj)
  have hd' : ContinuousOn (outputOrbitJet D₁) marks := by
    have post : Continuous (fun z : A × (N →L[ℝ] N) => (ContinuousLinearMap.compL ℝ S N N) z.2) :=
      (ContinuousLinearMap.compL ℝ S N N).continuous.comp continuous_snd
    exact post.continuousOn.clm_comp (hd.comp continuous_fst.continuousOn proj)
  refine compact_weak_native_quadratic_cover j metric positive e dim marks
    (compact.prod (isCompact_orthogonalOutputActions (N := N))) (outputOrbitShape C) (outputOrbitJet D₁)
    hc' hd' (outputOrbitStress C τ) (fun z => sg z.1) (ht.comp continuous_fst.continuousOn proj)
    (hs.comp continuous_fst.continuousOn proj) (fun z => weakOutputOrbitRead weak z.2)
    (fun _ _ => ((weakOutputOrbitRead weak).continuous.comp continuous_snd).continuousAt) ?_ g
    (fun z => base z.1) (hbase.comp (ContinuousLinearMap.fst ℝ A (N →L[ℝ] N)).contDiff.contMDiff)
    (fun z => μ ⟨z.val.1,z.property.1⟩) (fun z d => haar ⟨z.val.1,z.property.1⟩ d)
    (fun z => L ⟨z.val.1,z.property.1⟩) (fun z d => hL ⟨z.val.1,z.property.1⟩ d)
  rintro ⟨x,O⟩ hz
  obtain ⟨T,rfl⟩ := native_output_action_lift O hz.2
  obtain ⟨l,s,stress,sign,seen⟩ := elect x hz.1 T
  exact ⟨l,s,Subtype.ext stress,sign,seen⟩

theorem compact_weak_orthogonal_output_sampling
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis «ι» ℝ V)
    (dim : finrank ℝ S=finrank ℝ N+finrank ℝ V) (B : Set A) (compact : IsCompact B)
    (C : A → Shape) (D₁ : A → Jet) (hc : ContinuousOn C B) (hd : ContinuousOn D₁ B)
    (τ : ∀ x,(C x).ker) (sg : A → ℝ)
    (ht : ContinuousOn (fun x => (τ x:S)) B) (hs : ContinuousOn sg B)
    (weak : StrongDual ℝ N →L[ℝ] F)
    (elect : ∀ x∈B,∀ T : N ≃L[ℝ] N, ∃ l : StrongDual ℝ Cov,
      ∃ s : NativeCubicCenter 96 j metric e (T.toContinuousLinearMap.comp (C x))
        (outputChangedJet T.toContinuousLinearMap (D₁ x)) l.ker l.ker (Fin 96),
        (s.stress:S)=(τ x:S) ∧ s.sign=sg x ∧
          weak ((metricRowCoefficient metric (T.toContinuousLinearMap.comp (C x))
            (mixedStressCovector j (s.chart (1,0)) (s.right 0))).comp T.toContinuousLinearMap)≠0)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d,Measure (NativeMarkSource 96 d)) (haar : ∀ x d,(μ x d).IsAddHaarMeasure)
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (hL : ∀ x d,IsCompact (L x d)) :
    WeakNativeSignedSamplingCover j metric e (B ×ˢ orthogonalOutputActions N)
      (outputOrbitShape C) (outputOrbitJet D₁) (outputOrbitStress C τ) (fun z => sg z.1)
      (fun z => weakOutputOrbitRead weak z.2)
      (fun z => μ ⟨z.val.1,z.property.1⟩) (fun z => L ⟨z.val.1,z.property.1⟩) := by
  obtain ⟨l,s,spec,centers,c,U,ρ,pos,cover,work⟩ :=
    compact_weak_quadratic_output_sampling j metric positive e dim B compact C D₁ hc hd τ sg ht hs weak elect g base hbase μ haar L hL
  refine ⟨l,s,spec,centers,c,U,ρ,pos,cover,?_⟩
  intro i
  obtain ⟨op,mem,scale,fee,guard,smooth,_,rest⟩ := work i
  exact ⟨op,mem,scale,fee,guard,smooth,rest⟩

end FirstWeakSources

section FirstWeakReferenceTemplate

open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
variable {n h m N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
variable {A S F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Yout" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)
variable {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}

namespace ReferenceOutputRoom.SamplingTemplate

variable {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {packet : A → S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {angular : A → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)

/-- The coefficient is evaluated at the actual native mark of the frozen
stem. Its output coordinates may independently be any other action in
the same material box, in particular the late observed action. -/
def WeakFloor (weak : StrongDual ℝ Yout →L[ℝ] F) : Prop :=
  ∀ k : T.centers, ∀ z∈T.window k,
    ∀ p : A × (Yout →L[ℝ] Yout), dist p (z:A×(Yout→L[ℝ]Yout))≤ρ →
    ∀ C : S →L[ℝ] Yout, ‖C-outputOrbitShape (i.shape packet) z‖≤ρ →
    ∀ D₁ : Model →L[ℝ] S →L[ℝ] Yout, ‖D₁-outputOrbitJet (i.jet angular) z‖≤ρ →
    ∀ scale : ℝ,0≤scale → scale≤ρ →
    ∀ t∈L ⟨k.val.val.1,i.subset k.val.property.1⟩ (T.cell k).d,
    ∀ w : A × (Yout →L[ℝ] Yout), dist w (z:A×(Yout→L[ℝ]Yout))≤ρ →
      ρ<‖nativeSampledWeakRight (T.cell k) j metric (fun _ => weakOutputOrbitRead weak w.2)
        (T.source k.val).chart (p,(C,D₁)) scale t‖

/-- Each original marked cell carries a quadratic sublevel bound on
the whole box of named shapes and their first derivatives. -/
def QuadraticWindows : Prop :=
  ∀ k : T.centers, NativeCellOrdinaryWindow j (outputOrbitShape (i.shape packet) k.val) (T.cell k) (T.source k.val).chart
    (μ ⟨k.val.val.1,i.subset k.val.property.1⟩ (T.cell k).d)
    (L ⟨k.val.val.1,i.subset k.val.property.1⟩ (T.cell k).d)
    (nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
      (T.window k) ρ) ρ

/-- The measured directional event on one frozen cell. Its Jacobian is
charged in the angular dimension. The radial variable will be integrated
independently on its own interval. -/
def QuadraticCellPrice (k : T.centers) (C ε : ℝ) (order : ℕ) : Prop :=
  let cell := T.cell k
  let chart := (T.source k.val).chart
  let key : B := ⟨k.val.val.1,i.subset k.val.property.1⟩
  let domain := nativeRawCoverBody (outputOrbitShape (i.shape packet))
    (outputOrbitJet (i.jet angular)) (T.window k) ρ
  ∀ v∈domain, ∀ a : ℝ, 0<a → a≤ρ →
    ∀ Q : QuadraticForm ℝ (StrongDual ℝ Model), homogeneousCoefficientNorm (Q.comp chart.toLinearMap)=1 →
    ∀ t : ℝ, 0<t → t<ε →
      μ key cell.d {u∈L key cell.d | |Q (chart (1,cell.angle (v,cell.sectionPoint v+a • u)))|≤t} ≤
        ENNReal.ofReal ((a ^ finrank ℝ (NativeMarkSource 96 cell.d))⁻¹) *
        ENNReal.ofReal (C*t^((order:ℝ)⁻¹))

def nominatedShape (k:T.centers) := outputOrbitShape (i.shape packet) k.val

/-- The matrix and two covector arguments are those of the native raw
pair. The factor of two matches the quadratic Taylor coefficient. -/
def RegisteredHessianPrice (k:T.centers) (β:Basis (Fin n) ℝ (StrongDual ℝ Model))
    (rows:Basis (Fin n) ℝ (T.nominatedShape k).ker)
    {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (other:(ℝ×W)≃L[ℝ]StrongDual ℝ Model) (κ:ℝ) : Prop :=
  let C₀ := T.nominatedShape k
  let key : B := ⟨k.val.val.1,i.subset k.val.property.1⟩
  let c := T.cell k
  ∀w∈nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
    (T.window k) ρ,(rankQBlockA C₀ w.2.1).IsInvertible ∧ ∀a:ℝ,0≤a→a≤ρ→∀t∈L key c.d,
      let p := fun ξ=>(nativeRegisteredPencilMatrix j β (fun l=>rankQKernelGraph C₀ w.2.1 (rows l)) ξ).det
      let u := (T.source k.val).chart (1,c.angle (w,c.sectionPoint w+a • t))
      let Q := LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) u).toLinearMap₁₂
      2*κ≤nativeSecondChartNorm other Q

/-- The first chosen angular sheet gives a uniform Hessian coefficient
floor in each second chart, for the determinant in its actual moving
kernel rows. Both charts can be fixed before sampling their marks. -/
theorem registered_hessian_window (paid:T.QuadraticWindows) (k:T.centers) :
    let C₀ := outputOrbitShape (i.shape packet) k.val
    let sheet := T.cell k
    let orig := T.source k.val
    let key : B := ⟨k.val.val.1,i.subset k.val.property.1⟩
    ∃β:Basis (Fin n) ℝ (StrongDual ℝ Model),∃rows:Basis (Fin n) ℝ C₀.ker,
    ∀{P':Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P'],
      ∀other:(ℝ×P')≃L[ℝ]StrongDual ℝ Model,∃floorValue:ℝ,0<floorValue ∧
      ∀w∈nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
        (T.window k) ρ,(rankQBlockA C₀ w.2.1).IsInvertible ∧
        ∀a:ℝ,0≤a→a≤ρ→∀t∈L key sheet.d,
          let p := fun ξ=>(nativeRegisteredPencilMatrix j β (fun m=>rankQKernelGraph C₀ w.2.1 (rows m)) ξ).det
          let u := orig.chart (1,sheet.angle (w,sheet.sectionPoint w+a • t))
          let Q := LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ p) u).toLinearMap₁₂
          floorValue ≤ nativeSecondChartNorm other Q := by
  exact (paid k).second_chart

theorem registered_hessian_prices (paid:T.QuadraticWindows) (k:T.centers) :
    ∃β:Basis (Fin n) ℝ (StrongDual ℝ Model),∃rows:Basis (Fin n) ℝ (T.nominatedShape k).ker,
    ∀{W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
      ∀other:(ℝ×W)≃L[ℝ]StrongDual ℝ Model,∃κ>0,T.RegisteredHessianPrice k β rows other κ := by
  obtain ⟨β,rows,window⟩ := T.registered_hessian_window paid k
  refine ⟨β,rows,?_⟩
  intro W _ _ _ other
  obtain ⟨floorValue,floorPos,fit⟩:=window other
  refine ⟨floorValue/2,half_pos floorPos,?_⟩
  intro w hw
  refine ⟨(fit w hw).1,?_⟩
  intro a ha small t ht
  rw [show 2*(floorValue/2)=floorValue by ring]
  exact (fit w hw).2 a ha small t ht

/-- The first test direction and both registered bases are fixed once.
Every derivative of a change of the other material chart is admitted
under the same bound on its inverse. -/
theorem registered_hessian_prices_transport (paid:T.QuadraticWindows) (k:T.centers) :
    ∃β:Basis (Fin n) ℝ (StrongDual ℝ Model),∃rows:Basis (Fin n) ℝ (T.nominatedShape k).ker,
    ∀{W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
      ∀other:(ℝ×W)≃L[ℝ]StrongDual ℝ Model,∀A:ℝ,0≤A→∃κ>0,
        ∀L₀:StrongDual ℝ Model≃L[ℝ]StrongDual ℝ Model, ‖L₀.symm.toContinuousLinearMap‖≤A →
          T.RegisteredHessianPrice k β rows (other.trans L₀) κ := by
  obtain ⟨_,β,rows,v,δ,hδ,test⟩ := paid k
  refine ⟨β,rows,?_⟩
  intro W _ _ _ other A ha
  obtain ⟨B,hB,bound⟩ := native_hessian_chart_evaluation_uniform other v A ha
  refine ⟨(δ/B)/2,half_pos (div_pos hδ hB),?_⟩
  intro L₀ hL w hw
  refine ⟨(test w hw).1,?_⟩
  intro a hpos small θ hθ p u Q
  rw [show 2*((δ/B)/2)=δ/B by ring]
  apply (div_le_iff₀ hB).mpr
  calc
    δ ≤ |Q v| := (test w hw).2 a hpos small θ hθ
    _ ≤ B*homogeneousCoefficientNorm (Q.comp (other.trans L₀).toLinearMap) := bound L₀ hL Q
    _ = _ := mul_comm _ _

variable {T} in
theorem RegisteredHessianPrice.weaken {k:T.centers} {β:Basis (Fin n) ℝ (StrongDual ℝ Model)}
    {rows:Basis (Fin n) ℝ (T.nominatedShape k).ker} {W:Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {other:(ℝ×W)≃L[ℝ]StrongDual ℝ Model}
    {κ κ':ℝ} (paid:T.RegisteredHessianPrice k β rows other κ) (le:κ'≤κ) :
    T.RegisteredHessianPrice k β rows other κ' := by
  intro w hw
  refine ⟨(paid w hw).1,?_⟩
  intro a ha small t ht
  exact (mul_le_mul_of_nonneg_left le (by norm_num)).trans ((paid w hw).2 a ha small t ht)

theorem quadratic_cell_price [FiniteDimensional ℝ A] (paid : T.QuadraticWindows)
    (haar : ∀ w k,(μ w k).IsAddHaarMeasure) (k : T.centers) :
    ∃ C ε : ℝ, ∃ m : ℕ, 0<C ∧ 0<ε ∧ 0<m ∧ T.QuadraticCellPrice k C ε m := by
  letI (w : B) (k : ℕ) : (μ w k).IsAddHaarMeasure := haar w k
  exact (paid k).1.scaled_prices

theorem QuadraticCellPrice.weaken {T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ}
    {k : T.centers} {C ε C' ε' : ℝ} {m m' : ℕ} (paid : T.QuadraticCellPrice k C ε m)
    (positive : 0<m) (nonneg : 0≤C) (cost : C≤C') (cap : ε'≤ε) (unit : ε'≤1) (order : m≤m') :
    T.QuadraticCellPrice k C' ε' m' := by
  intro v hv a ha small Q hQ t ht lt
  apply (paid v hv a ha small Q hQ t ht (lt.trans_le cap)).trans
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  calc
    C * t^((m:ℝ)⁻¹) ≤ C * t^((m':ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ nonneg
      apply Real.rpow_le_rpow_of_exponent_ge ht (lt.le.trans unit)
      exact inv_anti₀ (by exact_mod_cast positive) (by exact_mod_cast order)
    _ ≤ C' * t^((m':ℝ)⁻¹) := mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg ht.le _)

/-- A pivot bound with its own radius. It is independent of the smaller
sampling scale used for the angular and radial variables. -/
def ShapePivotRadius (R : ℝ) : Prop :=
  ∀ k : T.centers, ∀ z ∈ T.window k, ∀ B₁ : S →L[ℝ] Yout,
    ‖B₁ - outputOrbitShape (i.shape packet) z‖ ≤ R →
    (rankQBlockA (T.nominatedShape k) B₁).IsInvertible

private theorem jet_self_sub_le {X : Type*} [NormedAddCommGroup X] (u : X)
    {r : ℝ} (hr : 0 ≤ r) : ‖u - u‖ ≤ r := by
  rw [sub_self, norm_zero]
  exact hr

/-- The original jet at the same window point witnesses the pivot test.
Shrinking the sampling scale keeps both that point and its nominated cell. -/
theorem shapePivotRadius_smaller (paid : T.QuadraticWindows)
    (r : ℝ) (positive : 0 < r) (small : r ≤ ρ) :
    (T.smaller r positive small).ShapePivotRadius ρ := by
  change T.ShapePivotRadius ρ
  intro k z hz B₁ close
  obtain ⟨_,_,_,_,_,_,pivot⟩ := paid k
  let jet := outputOrbitJet (i.jet angular)
  exact (pivot (z.val,(B₁,jet z.val)) ⟨z,hz,by simp [T.positive.le],
    close,by
      change ‖jet z.val - jet z.val‖ ≤ ρ
      with_unfolding_all exact jet_self_sub_le (jet z.val) T.positive.le⟩).1

#print axioms ShapePivotRadius
#print axioms shapePivotRadius_smaller

theorem quadraticWindows_smaller (paid : T.QuadraticWindows)
    (r : ℝ) (positive : 0<r) (small : r≤ρ) :
    (T.smaller r positive small).QuadraticWindows := by
  intro k
  apply (paid k).mono _ small
  rintro v ⟨z,hz,hp,hC,hD⟩
  exact ⟨z,hz,hp.trans small,hC.trans small,hD.trans small⟩

theorem weakFloor_smaller (weak : StrongDual ℝ Yout →L[ℝ] F) (floor : T.WeakFloor weak)
    (r : ℝ) (positive : 0<r) (le : r≤ρ) :
    (T.smaller r positive le).WeakFloor weak := by
  intro k z hz p «near» C hc D₁ hd a ha small t ht w close
  exact le.trans_lt (floor k z hz p («near».trans le) C (hc.trans le) D₁ (hd.trans le)
    a ha (small.trans le) t ht w (close.trans le))

theorem AnchoredFamily.weak_floor_at_observer {T : ReferenceOutputRoom.SamplingTemplate i j metric e
    packet angular σ sg μ L ρ} (R : T.AnchoredFamily) (weak : StrongDual ℝ Yout →L[ℝ] F)
    (floor : T.WeakFloor weak) (l : Fin R.count)
    (z : i.core ×ˢ orthogonalOutputActions Yout) (hz : z∈R.window l)
    (C : S →L[ℝ] Yout) (hc : ‖C-outputOrbitShape (i.shape packet) z‖≤ρ)
    (D₁ : Model →L[ℝ] S →L[ℝ] Yout) (hd : ‖D₁-outputOrbitJet (i.jet angular) z‖≤ρ)
    (a : ℝ) (ha : 0≤a) (small : a≤ρ)
    (t : NativeMarkSource 96 (T.cell (R.index l)).d) (ht : t∈L (R.nomination l) (T.cell (R.index l)).d) :
    ρ<‖nativeSampledWeakRight (T.cell (R.index l)) j metric
      (fun _ => weakOutputOrbitRead weak z.val.2) (T.source (R.index l).val).chart
      (R.raw l C D₁) a t‖ := by
  have «near» : dist (R.stem l) z.val≤ρ :=
    (R.stem_near l z hz).le.trans (by linarith [T.positive])
  exact floor (R.index l) z (R.inside l hz) (R.stem l) «near» C hc D₁ hd a ha small t ht
    z.val (by simpa only [dist_self] using T.positive.le)

end ReferenceOutputRoom.SamplingTemplate

/-- Buy a genuine native template on the entire output orbit of this
reference room. Both the witness and its lower bound survive decreasing
the common radius and freezing the material anchors. -/
theorem ReferenceOutputRoom.weak_sampling_template_with_quadratics (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis (Fin n) ℝ Model)
    (dim : finrank ℝ S=finrank ℝ Yout+finrank ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (hc : ContinuousOn packet B) (hd : ContinuousOn angular B)
    (hσ : ContinuousOn σ B) (hs : ContinuousOn sg B)
    (weak : StrongDual ℝ Yout →L[ℝ] F)
    (elect : ∀ z∈B,∀ b : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM) f (mat z),
      let fr := completeObservationMap names (normalSpace (I:=IM) f (mat z)) b
      let C := fr.comp (packet z)
      let D₁ := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
      C (σ z)=0 ∧ ∀ O : Yout ≃L[ℝ] Yout,∃ l : StrongDual ℝ (StrongDual ℝ Model),
      ∃ s : NativeCubicCenter 96 j metric e (O.toContinuousLinearMap.comp C)
        (outputChangedJet O.toContinuousLinearMap D₁) l.ker l.ker (Fin 96),
        (s.stress:S)=σ z ∧ s.sign=sg z ∧
          weak ((metricRowCoefficient metric (O.toContinuousLinearMap.comp C)
            (mixedStressCovector j (s.chart (1,0)) (s.right 0))).comp O.toContinuousLinearMap)≠0)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (μ : B → ∀ d,Measure (NativeMarkSource 96 d)) (haar : ∀ z d,(μ z d).IsAddHaarMeasure)
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (supports : ∀ z d,IsCompact (L z d)) :
    ∃ R>0, ∃ T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L R,
      T.WeakFloor weak ∧ T.QuadraticWindows := by
  have atRoom (z : A) (hz : z∈i.core) :
      i.shape packet z (σ z)=0 ∧ ∀ O : Yout ≃L[ℝ] Yout,∃ l : StrongDual ℝ (StrongDual ℝ Model),
      ∃ s : NativeCubicCenter 96 j metric e (O.toContinuousLinearMap.comp (i.shape packet z))
        (outputChangedJet O.toContinuousLinearMap (i.jet angular z)) l.ker l.ker (Fin 96),
        (s.stress:S)=σ z ∧ s.sign=sg z ∧
          weak ((metricRowCoefficient metric (O.toContinuousLinearMap.comp (i.shape packet z))
            (mixedStressCovector j (s.chart (1,0)) (s.right 0))).comp O.toContinuousLinearMap)≠0 := by
    have same := i.same z hz z (by simpa only [dist_self] using i.positive.le)
    let test (fr : RawOut →L[ℝ] Yout) : Prop :=
      let C := fr.comp (packet z)
      let D₁ := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
      C (σ z)=0 ∧ ∀ O : Yout ≃L[ℝ] Yout,∃ l : StrongDual ℝ (StrongDual ℝ Model),
        ∃ s : NativeCubicCenter 96 j metric e (O.toContinuousLinearMap.comp C)
          (outputChangedJet O.toContinuousLinearMap D₁) l.ker l.ker (Fin 96),
          (s.stress:S)=σ z ∧ s.sign=sg z ∧
            weak ((metricRowCoefficient metric (O.toContinuousLinearMap.comp C)
              (mixedStressCovector j (s.chart (1,0)) (s.right 0))).comp O.toContinuousLinearMap)≠0
    have place (x : M) (eq : x=mat z) (b : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM) f x) :
        test (completeObservationMap names (normalSpace (I:=IM) f x) b) := by
      subst x
      exact elect z (i.subset hz) b
    exact place (i.base z) same (i.frame (i.base z))
  let null := fun z hz => (atRoom z hz).1
  let τ := i.stress packet σ null
  have shapeSmooth : ContinuousOn (i.shape packet) i.core :=
    i.continuousCarrier.clm_comp (hc.mono i.subset)
  have post : ContinuousOn (fun x => (ContinuousLinearMap.compL ℝ S RawOut Yout) (i.carrier x)) i.core :=
    (ContinuousLinearMap.compL ℝ S RawOut Yout).continuous.comp_continuousOn i.continuousCarrier
  have jetSmooth : ContinuousOn (i.jet angular) i.core := post.clm_comp (hd.mono i.subset)
  have stressSmooth : ContinuousOn (fun z => (τ z:S)) i.core :=
    (hσ.mono i.subset).congr (fun z hz => i.stress_eq packet σ null z hz)
  have purchase := compact_weak_quadratic_output_sampling j metric positive e dim i.core i.compact
    (i.shape packet) (i.jet angular) shapeSmooth jetSmooth τ sg stressSmooth (hs.mono i.subset) weak
    (fun z hz => by rw [show (τ z:S)=σ z from i.stress_eq packet σ null z hz]; exact (atRoom z hz).2)
    g i.base i.smooth (fun z => μ ⟨z.val,i.subset z.property⟩)
    (fun z d => haar ⟨z.val,i.subset z.property⟩ d) (fun z => L ⟨z.val,i.subset z.property⟩)
    (fun z d => supports ⟨z.val,i.subset z.property⟩ d)
  obtain ⟨l,s,spec,t,c,U,R,pos,span,boxes⟩ := purchase
  let T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L R :=
    { null := null
      covector := l
      source := s
      specified := fun z => ⟨(spec z).1,(spec z).2.1⟩
      centers := t
      cell := c
      window := U
      positive := pos
      cover := span
      paid k := by
        obtain ⟨op,mem,scale,amount,guard,smooth,_,test⟩ := boxes k
        refine ⟨op,mem,scale,amount,guard,smooth,?_⟩
        intro z hz p hp C hC D₁ hD' q hq a ha
        obtain ⟨works,margin⟩ := test z hz p hp C hC D₁ hD' q hq a ha
        exact ⟨works,fun v hv small t ht => (margin v hv small t ht).1⟩ }
  refine ⟨R,pos,T,?_,fun k => (boxes k).2.2.2.2.2.2.1⟩
  intro k z hz p hp C hC D₁ hD' a ha small t ht w hw
  obtain ⟨_,_,_,_,_,_,_,test⟩ := boxes k
  have kept := (test z hz p hp C hC D₁ hD' (outputOrbitStress (i.shape packet) τ z)
    (by simpa only [sub_self,norm_zero] using pos.le) (sg z.val.1)
    (by simpa only [sub_self,abs_zero] using pos.le)).2
  exact (kept a ha small t ht).2 w hw

theorem ReferenceOutputRoom.weak_sampling_template (i : ReferenceOutputRoom f B mat names)
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ q : S,q≠0 → 0<metric q q) (e : Basis (Fin n) ℝ Model)
    (dim : finrank ℝ S=finrank ℝ Yout+finrank ℝ Model)
    (packet : A → S →L[ℝ] RawOut) (angular : A → Model →L[ℝ] S →L[ℝ] RawOut)
    (σ : A → S) (sg : A → ℝ) (hc : ContinuousOn packet B) (hd : ContinuousOn angular B)
    (hσ : ContinuousOn σ B) (hs : ContinuousOn sg B)
    (weak : StrongDual ℝ Yout →L[ℝ] F)
    (elect : ∀ z∈B,∀ b : CriticalEmbedding.E (N-n) ≃ₗᵢ[ℝ] normalSpace (I:=IM) f (mat z),
      let fr := completeObservationMap names (normalSpace (I:=IM) f (mat z)) b
      let C := fr.comp (packet z)
      let D₁ := ((ContinuousLinearMap.compL ℝ S RawOut Yout) fr).comp (angular z)
      C (σ z)=0 ∧ ∀ O : Yout ≃L[ℝ] Yout,∃ l : StrongDual ℝ (StrongDual ℝ Model),
      ∃ s : NativeCubicCenter 96 j metric e (O.toContinuousLinearMap.comp C)
        (outputChangedJet O.toContinuousLinearMap D₁) l.ker l.ker (Fin 96),
        (s.stress:S)=σ z ∧ s.sign=sg z ∧
          weak ((metricRowCoefficient metric (O.toContinuousLinearMap.comp C)
            (mixedStressCovector j (s.chart (1,0)) (s.right 0))).comp O.toContinuousLinearMap)≠0)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (μ : B → ∀ d,Measure (NativeMarkSource 96 d)) (haar : ∀ z d,(μ z d).IsAddHaarMeasure)
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (supports : ∀ z d,IsCompact (L z d)) :
    ∃ R>0, ∃ T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L R,
      T.WeakFloor weak := by
  obtain ⟨R,positive,T,weakFloor,_⟩ := i.weak_sampling_template_with_quadratics
    j metric positive e dim packet angular σ sg hc hd hσ hs weak elect g μ haar L supports
  exact ⟨R,positive,T,weakFloor⟩

end FirstWeakReferenceTemplate



#print axioms weak_native_sampled_stress_window
#print axioms compact_weak_native_sampled_stress_cover
#print axioms compact_weak_orthogonal_output_sampling
#print axioms ReferenceOutputRoom.weak_sampling_template
#print axioms ReferenceOutputRoom.SamplingTemplate.AnchoredFamily.weak_floor_at_observer

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

#print axioms CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.weak_sampling_template_with_quadratics
