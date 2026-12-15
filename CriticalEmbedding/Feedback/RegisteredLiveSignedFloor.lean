import CriticalEmbedding.Feedback.RegisteredSpareAction
import CriticalEmbedding.Feedback.RegisteredCellMassFloor

/-! Simultaneous lower payment at the actual spare slots. A single positive
minimum is booked on the original template before the anchor table, frame,
radial scale, and selected physical direction are chosen. -/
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

open Endpoint.GaussianPrimary

private theorem registered_live_jet_distance {Y : Type*} [NormedAddCommGroup Y]
    (x y : Y) : dist x y = ‖x-y‖ := dist_eq_norm _ _

theorem ReferenceOutputRoom.SamplingTemplate.registered_live_signed_floor
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d))
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : T.WeakFloor weak) :
    ∃ price > (0:ℝ), ∀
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
      (outputOrbitShape (room.shape packet) live.val,outputOrbitJet (room.jet angular) live.val) ≤ r/2)
    (q : Fibre) (nearQ : ‖q-σ₀ live.val.1‖ ≤ r) (sign : sg live.val.1 = 1),
    let c := family.index ℓ
    let cell := T.cell c
    let src := T.source c.val
    let raw := family.raw ℓ (N.row y) (fderiv ℝ N.row y)
    ∀ a ∈ Icc (0:ℝ) r, ∀ θ ∈ L (family.nomination ℓ) cell.d,
      let point := (raw,cell.sectionPoint raw + a • θ)
      let ξ := src.chart (1,cell.angle point)
      let pair := cell.right point
      price ≤ nativeGaussianMass (markHessianForm (cell.hessian point)
        (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM) ∧
      r < mixedStressCovector N.stress ξ ξ q ∧
      r^2 ≤ N.groundEnergy y ξ (pair 0) (pair 1) := by
  let field := fun z : Stem =>
    (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
  let store := field '' (room.core ×ˢ orthogonalOutputActions JOut)
  have ready : IsCompact store := by
    let carrier := room.core ×ˢ orthogonalOutputActions JOut
    have fst : MapsTo (Prod.fst : Stem → A) carrier room.core := fun _ h' => h'.1
    have hc : ContinuousOn (room.shape packet) room.core :=
      room.continuousCarrier.clm_comp (hC.mono room.subset)
    have op : ContinuousOn (room.jet angular) room.core :=
      ((ContinuousLinearMap.compL ℝ Fibre RawOut JOut).continuous.comp_continuousOn
        room.continuousCarrier).clm_comp (hD.mono room.subset)
    have lifted : Continuous (fun z : Stem => (ContinuousLinearMap.compL ℝ Fibre JOut JOut) z.2) :=
      (ContinuousLinearMap.compL ℝ Fibre JOut JOut).continuous.comp continuous_snd
    have left : ContinuousOn (outputOrbitShape (room.shape packet)) carrier :=
      continuous_snd.continuousOn.clm_comp (hc.comp continuous_fst.continuousOn fst)
    have right : ContinuousOn (outputOrbitJet (room.jet angular)) carrier :=
      lifted.continuousOn.clm_comp (op.comp continuous_fst.continuousOn fst)
    exact (room.compact.prod (isCompact_orthogonalOutputActions (N:=JOut))).image_of_continuousOn
      (continuousOn_id.prodMk (left.prodMk right))
  let sheet := fun c : T.centers => (⟨c.val.val.1,room.subset c.val.property.1⟩ : B)
  let V := fun c : T.centers => (fun z : room.core ×ˢ orthogonalOutputActions JOut => field z.val) '' T.window c
  have sub (c : T.centers) : V c ⊆ store := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val,z.property,rfl⟩
  have works (c : T.centers) : ∀ v ∈ V c, ∀ w : FamilyRaw, dist w v ≤ r →
      (T.cell c).works tensor metric basis (T.source c.val)
        (μ (sheet c) (T.cell c).d) (L (sheet c) (T.cell c).d) w := by
    rintro _ ⟨z,hz,rfl⟩ w hw
    obtain ⟨p,lo,hi⟩ := w
    change max (dist p z.val) (max (dist lo (outputOrbitShape (room.shape packet) z.val))
      (dist hi (outputOrbitJet (room.jet angular) z.val))) ≤ r at hw
    obtain ⟨hp,hlo,hhi⟩ : dist p z.val ≤ r ∧
        dist lo (outputOrbitShape (room.shape packet) z.val) ≤ r ∧
        dist hi (outputOrbitJet (room.jet angular) z.val) ≤ r := by
      simpa only [max_le_iff] using hw
    rw [dist_eq_norm] at hlo
    rw [@registered_live_jet_distance (Model →L[ℝ] Fibre →L[ℝ] JOut)
      ContinuousLinearMap.toNormedAddCommGroup hi (outputOrbitJet (room.jet angular) z.val)] at hhi
    exact ((T.paid c).2.2.2.2.2.2 z hz p hp lo hlo hi hhi
      (outputOrbitStress (room.shape packet) (room.stress packet σ₀ T.null) z : Fibre)
      (by rw [sub_self,norm_zero];exact T.positive.le)
      (sg z.val.1) (by rw [sub_self,abs_zero];exact T.positive.le)).1
  choose amount amountPos valid using fun c : T.centers =>
    registered_cell_floor tensor metric basis (T.source c.val) (T.cell c)
      (L (sheet c) (T.cell c).d) (μ (sheet c) (T.cell c).d)
      (T.paid c).2.2.2.2.1 (T.paid c).2.2.2.2.2.1 T.positive (T.paid c).2.2.1
      store (V c) ready (sub c) (compact _ _) (works c)
  obtain ⟨price,positive,paid⟩ := positive_floor_on_finset amount amountPos Finset.univ
  refine ⟨price,positive,?_⟩
  intro late s hs le family ℓ live hit visible F e σ N y stress met dom close q nearQ sign
    c cell src raw a ha θ hθ point ξ pair
  have here : live ∈ T.window c := family.inside ℓ hit
  have nearby : dist raw (field live.val) ≤ r/2 := by
    change max (dist (family.stem ℓ) live.val)
      (dist (N.row y,fderiv ℝ N.row y)
        (outputOrbitShape (room.shape packet) live.val,outputOrbitJet (room.jet angular) live.val)) ≤ r/2
    exact max_le ((family.stem_near ℓ live hit).le.trans (by linarith [T.positive])) close
  exact ⟨(paid c (Finset.mem_univ _)).trans (valid c (field live.val) ⟨live,here,rfl⟩
    raw nearby a ha θ hθ), T.registered_signed_spare weak read floor late family ℓ live hit
      visible N y stress met dom (close.trans (half_le_self T.positive.le)) q nearQ sign a ha θ hθ⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_live_signed_floor
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
