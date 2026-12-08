import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Operator.Prod
import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import Mathlib.Analysis.Normed.Module.HahnBanach
import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames
import CriticalEmbedding.Coefficients.NativeFullPacketSlowPrice
import CriticalEmbedding.SignedPencils.P04.RegisteredLocalWeakFrame

/-! Fixed stress coordinates for the complete shape and the smooth
paid-plus-ambient packet throughout the same material chart. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter Topology GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open SignedPencils.P04 Endpoint
open scoped Classical BigOperators TensorProduct InnerProductSpace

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


open Equatorial SmallEndpoint FrozenNormal ProbeRetraction Continuation Stress
open GlobalEmbedding.Upgrade Installation Installation.FiniteInstallationFamily
open NewBatch01 NativeStress

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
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
    (completePacketOperator names b paid weak).toContinuousLinearMap

/-- Evaluate the full normal map on a value of the actual packet;
the orthogonal normal extension fixes this value exactly. -/
theorem completeObservationMap_on_packet {T : Type*} [AddCommGroup T] [Module ℝ T]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : T →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : T →ₗ[ℝ] W) (t : T) :
    completeObservationMap names W b ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G t),(R t).val)=
      (EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator names b G R t) := by
  let value : Obs := ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G t),(R t).val)
  let pay := (EuclideanSpace.equiv (Fin (m+1)) ℝ).toLinearEquiv.toLinearMap.comp
    (LinearMap.fst ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  let weak := W.orthogonalProjectionOnto.toLinearMap.comp
    (LinearMap.snd ℝ (CriticalEmbedding.E (m+1)) (CriticalEmbedding.E N))
  have samePaid : pay value = G t := (EuclideanSpace.equiv (Fin (m+1)) ℝ).apply_symm_apply _
  have sameWeak : weak value = R t := W.orthogonalProjectionOnto_mem_subspace_eq_self (R t)
  apply congrArg (EuclideanSpace.equiv (Fin h) ℝ).symm
  change (completePacketOperator names b pay weak) value=completePacketOperator names b G R t
  funext i
  obtain ⟨k,rfl⟩ := names.symm.surjective i
  rcases k with k | (⟨⟩ | k) <;>
    simp only [completePacketOperator,LinearMap.pi_apply,LinearMap.comp_apply,names.apply_symm_apply,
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
    (completePacketOperator names (LinearIsometryEquiv.refl ℝ (CriticalEmbedding.E r)) pay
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
    exact ⟨⟨x,mem⟩,ha,le_of_lt hit⟩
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
  · simp [completeObservationMap,observationAssembly,completePacketOperator,names.apply_symm_apply]
  · simp [completeObservationMap,observationAssembly,completePacketOperator,names.apply_symm_apply]
  · simpa [completeObservationMap,observationAssembly,completePacketOperator,names.apply_symm_apply]
      using (b.symm.inner_map_map (b ((EuclideanSpace.basisFun (Fin r) ℝ) k))
        (W.orthogonalProjectionOnto z.2)).symm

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

private theorem completeObservation_normal_coordinates
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (W : Submodule ℝ (CriticalEmbedding.E N))
    (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (z : Obs) :
    ((readNamedOutput names) (completeObservationMap names W b z)).snd =
      b.symm (W.orthogonalProjectionOnto z.2) := by
  apply (EuclideanSpace.equiv (Fin r) ℝ).injective
  funext i
  change completeObservationMap names W b z (names.symm (.inr (.inr i))) = _
  simpa [completeObservationMap,completePacketOperator,names.apply_symm_apply,EuclideanSpace.basisFun_inner] using
    (b.symm.inner_map_map (b ((EuclideanSpace.basisFun (Fin r) ℝ) i)) (W.orthogonalProjectionOnto z.2)).symm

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
    simp [completeObservationMap,completePacketOperator]
  · change completeObservationMap oldNames W oldB z (oldNames.symm (.inr (.inl ()))) =
      completeObservationMap newNames W newB z (newNames.symm (.inr (.inl ())))
    simp [completeObservationMap,completePacketOperator]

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
  rw [eq,←g.map_sub,select,Real.norm_of_nonneg (norm_nonneg _)] at row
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
    exact ⟨⟨a,mem⟩,hz,le_of_lt hit⟩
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
    exact ((h.comp (continuousAt_id.prodMk continuousAt_id)).norm).continuousWithinAt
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
open scoped ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
variable {N m h : ℕ} (f : M → CriticalEmbedding.E N)
local notation "RefNormal" x => normalSpace (I:=IM) f x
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
        r≤i.margin ∧ i.sampled j metric e packet angular σ sg μ L r := by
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
  have bound : max ‖C-C₀‖ ‖«D»-D₀‖≤ρ := by
    simpa only [Prod.dist_eq,dist_eq_norm] using close
  obtain ⟨T,orth,x,l,s,c,hσ,hs,pos,scale,hc,opened,smooth,test⟩ :=
    i.sampled_at_late_pair j metric e packet angular σ sg μ L ρ bought z hz late basis
  exact ⟨T,orth,x,l,s,c,hσ,hs,pos,scale,hc,opened,smooth,fun p hp q hq a ha =>
    test p hp C ((le_max_left _ _).trans bound) «D» ((le_max_right _ _).trans bound) q hq a ha⟩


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
            ∀ (w : NativeMarkSource 96 c.d → ℝ≥0∞) (Dens : ℝ≥0),(w≤ᵐ[law.restrict K] fun _ => (Dens:ℝ≥0∞)) →
            let ν := (law.restrict K).withDensity w
            AEMeasurable rate ν ∧ ν.map rate≤((Dens:ℝ≥0∞)*ENNReal.ofReal (c.constant/a)) • volume ∧
            (∀ᵐ t ∂ν,Irrational (rate t) ∧ OpenedScalarCorrection e (angle t) (c.hessian (take t)) (pair t).1 (pair t).2) ∧
            ∀ δ : ℝ,0≤δ → δ≤1 → ν {t | ∃ k : ℕ,0<k ∧ ∃ b : ℤ,|(k:ℝ)*rate t-(b:ℝ)|<δ/(k:ℝ)^2}≤
              (Dens:ℝ≥0∞)*ENNReal.ofReal (c.constant/a)*ENNReal.ofReal (4*(2*(c.cutoff:ℝ)+3)*δ) := by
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
  let oneLaw := (law.restrict support).withDensity (fun _ => (1:ℝ≥0∞))
  have same : oneLaw=law.restrict support := by simp [oneLaw,withDensity_const]
  have allowed : (fun _ : NativeMarkSource 96 c.d => (1:ℝ≥0∞)) ≤ᵐ[law.restrict support]
      fun _ => ((1:ℝ≥0):ℝ≥0∞) := Filter.Eventually.of_forall (fun _ => by simp)
  have corrected := (source support meas Subset.rfl (fun _ => 1) 1 allowed).2.2.1
  rw [show (law.restrict support).withDensity (fun _ => (1:ℝ≥0∞))=law.restrict support from same] at corrected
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
  · simpa only [dist_eq_norm] using (Metric.mem_ball.mp hC).le
  · simpa only [dist_eq_norm] using (Metric.mem_ball.mp hD).le
  · simpa only [dist_eq_norm] using (Metric.mem_ball.mp hq).le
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
  have patch := (openO.mem_nhds inside).inter (cont (openU.mem_nhds image))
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
  {j : S ≃ₗ[ℝ] SymmetricSquare Model} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {e : Basis (Fin n) ℝ Model}
  {packet : A → S →L[ℝ] RawOut} {angular : A → Model →L[ℝ] S →L[ℝ] RawOut}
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
          ∀ (w : NativeMarkSource 96 c.d → ℝ≥0∞) (Dens : ℝ≥0),
            (w ≤ᵐ[law.restrict K] fun _ => (Dens:ℝ≥0∞)) →
            let ν := (law.restrict K).withDensity w
            AEMeasurable rate ν ∧ ν.map rate ≤
              ((Dens:ℝ≥0∞)*ENNReal.ofReal (c.constant/a)) • volume ∧
            (∀ᵐ t ∂ν, Irrational (rate t) ∧
              OpenedScalarCorrection e (angle t) (c.hessian (take t)) (pair t).1 (pair t).2) ∧
            ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
              ν {t | ∃ v : ℕ, 0 < v ∧ ∃ b : ℤ,
                |(v:ℝ)*rate t-(b:ℝ)| < δ/(v:ℝ)^2} ≤
                (Dens:ℝ≥0∞)*ENNReal.ofReal (c.constant/a)*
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
  near : ∀ l, ∀ z ∈ window l, dist z (anchor l) < ρ/3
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
      near := fun l z hz => Metric.mem_ball.mp hz.2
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
  exact R.near l z hz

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
          ∀ (w : NativeMarkSource 96 c.d→ℝ≥0∞) (Dens : ℝ≥0),
            (w≤ᵐ[law.restrict K] fun _ => (Dens:ℝ≥0∞)) →
            let ν := (law.restrict K).withDensity w
            AEMeasurable rate ν ∧ ν.map rate≤
              ((Dens:ℝ≥0∞)*ENNReal.ofReal (c.constant/a)) • volume ∧
            (∀ᵐ t ∂ν,Irrational (rate t) ∧
              OpenedScalarCorrection e (angle t) (c.hessian (take t)) (pair t).1 (pair t).2) ∧
            ∀ δ : ℝ,0≤δ → δ≤1 →
              ν {t | ∃ v : ℕ,0<v ∧ ∃ b : ℤ,
                |(v:ℝ)*rate t-(b:ℝ)|<δ/(v:ℝ)^2} ≤
                (Dens:ℝ≥0∞)*ENNReal.ofReal (c.constant/a)*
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
