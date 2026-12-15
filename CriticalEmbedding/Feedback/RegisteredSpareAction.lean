import CriticalEmbedding.Feedback.RegisteredFrozenPalette

/-! The same late frame fixes both row and fast observation, and the same
frozen cell yields signed stress and nonvanishing physical energy. Its
lower bound uses only the spare components; the held factor need not
have been selected when this radius was bought. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open NativeStress Bundle Stress Continuation
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise
open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000


variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n

variable {m dim : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,(CriticalEmbedding.E n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,(CriticalEmbedding.E n)) M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {f : M → CriticalEmbedding.E dim}
  {B : Set A} {mat : A → M} {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (dim-n))}
  {room : ReferenceOutputRoom (n:=n) (M:=M) f B mat names}
local notation "JOut" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E dim)
local notation "Stem" => A × (JOut →L[ℝ] JOut)
local notation "FamilyRaw" => Stem × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut))
variable {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {packet : A → Fibre →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E dim)} {angular : A → (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E dim)}
    {σ₀ : A → Fibre} {sg : A → ℝ} {μ : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate (n:=n) (M:=M) room tensor metric basis packet angular σ₀ sg μ L r)



local notation "Index" => Fin (dim-n)
local notation "Charge" => StrongDual ℝ JOut
local notation "Base" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" x:arg => normalSpace (I:=Base) f x

/-- Choose the same action for the complete old pair and the designated
spare entries of its dual. The evaluation is at the real output ordering,
even though the shape template has an earlier one. -/
theorem ReferenceOutputRoom.SamplingTemplate.registered_spare_action
    (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index))
    (frames : ∀ x : M, CriticalEmbedding.E (dim-n) ≃ₗᵢ[ℝ] Nrm x)
    {s : ℝ} {hs : 0<s} {le : s ≤ r} (family : (T.smaller s hs le).AnchoredFamily)
    (z : A) (hz : z∈room.core) :
    let fr := completeObservationMap late (Nrm (mat z)) (frames (mat z))
    ∃ (live : room.core ×ˢ orthogonalOutputActions JOut) (ℓ : Fin family.count),
      live.val.1 = z ∧ closedBall live family.radius ⊆ family.window ℓ ∧
      outputOrbitShape (room.shape packet) live.val = fr.comp (packet z) ∧
      outputOrbitJet (room.jet angular) live.val =
        ((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular z) ∧
      ∀ (cov : Charge) (lifted : JOut),
      (∀ i : Index, lifted (late.symm (.inr (.inr i))) =
        ((InnerProductSpace.toDual ℝ JOut).symm cov) (late.symm (.inr (.inr i)))) →
      ‖fun i : Index => (cov.comp live.val.2)
        ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i))))‖ ≤ ‖lifted‖ := by
  intro fr
  let x := room.base z
  let equiv := completeObservationOutputEquiv names late (Nrm x) (room.frame x) (frames x)
  let live : room.core ×ˢ orthogonalOutputActions JOut :=
    ⟨(z,equiv.toContinuousLinearEquiv.toContinuousLinearMap),hz,equiv.norm_map⟩
  obtain ⟨ℓ,covered⟩ := family.cover live
  have eqn : x = mat z := room.same z hz z (by simpa only [dist_self] using room.positive.le)
  have chart : completeObservationMap late (Nrm x) (frames x) = fr := by
    dsimp only [fr]
    rw [eqn]
  obtain ⟨shape,jet⟩ := completeObservation_output_pair names late (Nrm x)
    (room.frame x) (frames x) (packet z) (angular z)
  rw [chart] at shape jet
  refine ⟨live,ℓ,rfl,covered,shape,jet,?_⟩
  intro cov lifted agree
  exact completeObservationOutputEquiv_weak_read_bound names late (Nrm x)
    (room.frame x) (frames x) cov lifted agree

private theorem registered_weak_distance {Y : Type*} [NormedAddCommGroup Y]
    (x y : Y) : dist x y = ‖x-y‖ := dist_eq_norm _ _

theorem ReferenceOutputRoom.SamplingTemplate.registered_signed_spare
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : T.WeakFloor weak)
    (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index))
    {s : ℝ} {hs : 0<s} {le : s ≤ r} (family : (T.smaller s hs le).AnchoredFamily)
    (ℓ : Fin family.count) (live : room.core ×ˢ orthogonalOutputActions JOut)
    (hit : live ∈ family.window ℓ)
    (visible : ∀ (cov : Charge) (lifted : JOut),
      (∀ i : Index, lifted (late.symm (.inr (.inr i))) =
        ((InnerProductSpace.toDual ℝ JOut).symm cov) (late.symm (.inr (.inr i)))) →
      ‖fun i : Index => (cov.comp live.val.2)
        ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i))))‖ ≤ ‖lifted‖)
    {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Fibre h F e σ) (y : Model)
    (stress : N.stress = tensor) (met : N.metric y = metric)
    (dom : ∀ v : JOut, ∃ lifted : JOut, ‖lifted‖ ≤ ‖N.frame y v‖ ∧
      ∀ i : Index, lifted (late.symm (.inr (.inr i))) = v (late.symm (.inr (.inr i))))
    (close : dist (N.row y,fderiv ℝ N.row y)
      (outputOrbitShape (room.shape packet) live.val,outputOrbitJet (room.jet angular) live.val) ≤ r)
    (q : Fibre) (nearQ : ‖q-σ₀ live.val.1‖ ≤ r) (sign : sg live.val.1 = 1) :
    let c := family.index ℓ
    let cell := T.cell c
    let src := T.source c.val
    let raw := family.raw ℓ (N.row y) (fderiv ℝ N.row y)
    ∀ a ∈ Icc (0:ℝ) r, ∀ θ ∈ L (family.nomination ℓ) cell.d,
      let point := (raw,cell.sectionPoint raw + a • θ)
      let ξ := src.chart (1,cell.angle point)
      let pair := cell.right point
      r < mixedStressCovector N.stress ξ ξ q ∧
      r^2 ≤ N.groundEnergy y ξ (pair 0) (pair 1) := by
  intro c cell src raw a ha θ hθ point ξ pair
  have positive := T.positive
  have stem : dist (family.stem ℓ) live.val ≤ r :=
    (family.stem_near ℓ live hit).le.trans (by linarith)
  have member : live ∈ T.window c := family.inside ℓ hit
  rw [Prod.dist_eq] at close
  obtain ⟨first,second⟩ := max_le_iff.mp close
  rw [dist_eq_norm] at first
  rw [@registered_weak_distance (Model →L[ℝ] Fibre →L[ℝ] JOut)
    ContinuousLinearMap.toNormedAddCommGroup _ _] at second
  have qcost :
      ‖q-(outputOrbitStress (room.shape packet) (room.stress packet σ₀ T.null) live:Fibre)‖ ≤ r := by
    change ‖q-(room.stress packet σ₀ T.null live.val.1:Fibre)‖ ≤ r
    rwa [room.stress_eq packet σ₀ T.null live.val.1 live.property.1]
  have stressHit := ((T.paid c).2.2.2.2.2.2 live member (family.stem ℓ) stem
    _ first _ second q qcost 1 (by rw [sign,sub_self,abs_zero];exact positive.le)).2 a ha.1 ha.2 θ hθ
  have coeff := floor c live member (family.stem ℓ) stem _ first _ second a ha.1 ha.2 θ hθ
    live.val (by simpa only [dist_self] using positive.le)
  let cov := metricRowCoefficient metric (N.row y) (mixedStressCovector tensor ξ (pair 0))
  change r < ‖weak (cov.comp live.val.2)‖ at coeff
  change r < 1 * mixedStressCovector tensor ξ ξ q at stressHit
  rw [one_mul] at stressHit
  rw [read] at coeff
  obtain ⟨lifted,cost,agree⟩ := dom ((InnerProductSpace.toDual ℝ JOut).symm cov)
  have good := coeff.le.trans ((visible cov lifted agree).trans cost)
  refine ⟨by rw [stress]; exact stressHit,?_⟩
  have lower : r ≤ ‖N.groundVector y ξ (pair 0)‖ := by
    unfold NormalMeanChart.groundVector
    rw [stress,met]
    exact good
  exact (pow_le_pow_left₀ positive.le lower 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_spare_action
#print axioms ReferenceOutputRoom.SamplingTemplate.registered_signed_spare
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
