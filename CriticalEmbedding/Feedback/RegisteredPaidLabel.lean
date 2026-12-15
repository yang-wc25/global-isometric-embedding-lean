import CriticalEmbedding.Feedback.RegisteredAnchorPrice
import CriticalEmbedding.Feedback.RegisteredLiveSignedFloor

/-! Spend the spare-coordinate payment on the very same measured mark.
The label is elected from the actual old frame at the source point. The
two prices are fixed before the live mark and before the failed iterate. -/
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
local notation "Pay" => {t:ℝ//0<t}

theorem ReferenceOutputRoom.SamplingTemplate.registered_paid_label_with_orbit
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (A₀ tol : ℝ) (small : tol ≤ r/2)
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : T.WeakFloor weak) :
    ∃ fee > (0:ℝ), ∃ mass > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε ∧
    ∀ (s : ℝ) (hs : 0<s) (le : s≤r) (family : (T.smaller s hs le).AnchoredFamily)
      (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index)) (z : A), z ∈ room.core → sg z = 1 →
    ∀ (unit : CriticalEmbedding.E (dim-n) ≃ₗᵢ[ℝ] Nrm (mat z)),
    let fr := completeObservationMap late (Nrm (mat z)) unit
    let ref := (fr.comp (packet z),((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular z))
    ∃ (live : room.core ×ˢ orthogonalOutputActions JOut) (ℓ : Fin family.count),
      live.val.1 = z ∧ closedBall live family.radius ⊆ family.window ℓ ∧
      (outputOrbitShape (room.shape packet) live.val,outputOrbitJet (room.jet angular) live.val) = ref ∧
    let c : T.centers := family.index ℓ
    let cell := T.cell c
    let src := T.source c.val
    let stem := family.stem ℓ
    let support := L (family.nomination ℓ) cell.d
    ∀ {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (R N : NormalMeanChart Fibre h F e σ) (y : R.domain),
    let jet := fun z => (N.row z,fderiv ℝ N.row z)
    let raw := fun z => (stem,jet z)
    let addr := fun p : Model × NativeMarkSource 96 cell.d => (raw p.1,p.2)
    let face := fun p => src.chart (1,cell.angle (addr p))
    let shift := fun z => cell.sectionPoint (raw z)
    ∀ (J : ℕ) (t : Pay) (η : ℝ), η ≤ δ →
    let V := closedBall y.val (t:ℝ)
    N.stress = tensor → N.metric = (fun _ => metric) →
    R.row = N.row → R.frame = N.frame → V ⊆ N.domain →
    dist (jet y.val) ref < tol/2 →
    (∀ z ∈ V, ‖N.row z - N.row y.val‖ ≤ η ∧
      ‖fderiv ℝ N.row z - fderiv ℝ N.row y.val‖ ≤ η ∧ ‖N.frame z - N.frame y.val‖ ≤ η) →
    WeightedJetBound J t V N.row (tol/2+A₀+η) → WeightedJetBound J t V N.frame (1+η) →
    (∀ v : JOut, ∃ lifted : JOut, ‖lifted‖ ≤ ‖N.frame y.val v‖ ∧
      ∀ i : Index, lifted (late.symm (.inr (.inr i))) = v (late.symm (.inr (.inr i)))) →
    R.domain ⊆ V →
    ∃ (G : NativeAngularField (Z:=NativeMarkSource 96 cell.d) N basis (fderiv ℝ N.row)
        face (y.val,shift y.val)),
      (∀ p, G.right p = cell.right (addr p)) ∧ (∀ p, G.left p = cell.left (addr p)) ∧
      (∀ p, G.hessian p = cell.hessian (addr p)) ∧
      (∀ p, p ∈ G.guard ↔ p.1 ∈ N.domain ∧ addr p ∈ cell.guard) ∧
      (∀ a ∈ Icc (0:ℝ) r, ∀ θ : support,
        let pt := (y.val,shift y.val + a • θ.val)
        let ξ := face pt
        let pair := G.right pt
        pt ∈ G.guard ∧ ‖(((N.row y.val,N.frame y.val),ξ,pair,G.gaussianMass pt) :
          RegisteredGroundSlot Fibre n h)‖ ≤ fee ∧ mass ≤ G.gaussianMass pt ∧
        ∀ q : Fibre, ‖q-σ₀ z‖ ≤ r → r < mixedStressCovector N.stress ξ ξ q ∧
          r^2 ≤ N.groundEnergy y.val ξ (pair 0) (pair 1)) ∧
      ∀ window : Set Model, R.domain ⊆ window → window ⊆ V →
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      [MeasurableSpace Z] [BorelSpace Z] (body : Set Z)
      (read : Z →L[ℝ] NativeMarkSource 96 cell.d), MapsTo read body support →
      ∀ a ∈ Icc (0:ℝ) r,
      let slot : Model → body → RegisteredGroundSlot Fibre n h :=
        registeredAngularSlot R N G shift read a
      ContDiffOn ℝ ∞ shift window ∧
      (∀ z ∈ window, ∀ θ : body, (z,shift z + a • read θ.val) ∈ G.guard) ∧
      ∀ z ∈ R.domain, ∀ θ : body,
        ‖slot z θ‖ ≤ fee ∧ ‖slot z θ-slot y.val θ‖ ≤ ε := by
  obtain ⟨fee,hfee,priced⟩ := T.registered_anchor_price hC hD compact A₀ tol small
  obtain ⟨mass,hmass,lower⟩ := T.registered_live_signed_floor hC hD compact weak read floor
  refine ⟨fee,hfee,mass,hmass,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,bounded,thin,buy⟩ := priced ε hε
  refine ⟨δ,hδ,bounded,thin,?_⟩
  intro s hs le family late z hz sign unit fr ref
  let frames := Function.update room.frame (mat z) unit
  have agree : frames (mat z) = unit := by simp only [frames,Function.update_self]
  obtain ⟨live,ℓ,first,cover,hitRow,hitFast,visible⟩ :=
    T.registered_spare_action late frames family z hz
  have hit := cover (mem_closedBall_self family.positive.le)
  have witnessed : (outputOrbitShape (room.shape packet) live.val,
      outputOrbitJet (room.jet angular) live.val) = ref := by
    rw [hitRow,hitFast,agree] <;> rfl
  refine ⟨live,ℓ,first,cover,witnessed,?_⟩
  intro c cell src stem support F e σ R N y jet raw addr face shift J t η fits V
    stress met row frame inside center moved rows framesPaid dom outer
  have center' : dist (jet y.val)
      (outputOrbitShape (room.shape packet) live.val,outputOrbitJet (room.jet angular) live.val) < tol/2 := by
    rw [witnessed]
    exact center
  obtain ⟨G,Gright,Gleft,Ghess,Gguard,serve⟩ :=
    buy s hs le family ℓ live hit R N y J t η fits stress met row frame inside center' moved rows framesPaid
  refine ⟨G,Gright,Gleft,Ghess,Gguard,?_,serve⟩
  intro a ha θ pt ξ pair
  let straight := ContinuousLinearMap.id ℝ (NativeMarkSource 96 cell.d)
  obtain ⟨_,livePt,invoice⟩ :=
    serve V outer Subset.rfl support straight (fun _ h => h) a ha
  have charge := (invoice y.val y.property θ).1
  dsimp only [registeredAngularSlot] at charge
  rw [row,frame] at charge
  have cost (q : Fibre) (close : ‖q-σ₀ z‖ ≤ r) :
      mass ≤ G.gaussianMass pt ∧ r < mixedStressCovector N.stress ξ ξ q ∧
      r^2 ≤ N.groundEnergy y.val ξ (pair 0) (pair 1) := by
    have paid := lower late family ℓ live hit visible N y.val stress
      (by rw [met]) dom (center'.le.trans (by linarith [T.positive])) q
      (by rw [first];exact close) (by rw [first];exact sign) a ha θ.val θ.property
    dsimp only [NativeAngularField.gaussianMass,pair]
    rw [Gright,Ghess]
    exact paid
  exact ⟨livePt y.val (outer y.property) θ,charge,
    (cost (σ₀ z) (by rw [sub_self,norm_zero];exact T.positive.le)).1,
    fun q hq => (cost q hq).2⟩

theorem ReferenceOutputRoom.SamplingTemplate.registered_paid_label
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (A₀ tol : ℝ) (small : tol ≤ r/2)
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : T.WeakFloor weak) :
    ∃ fee > (0:ℝ), ∃ mass > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε ∧
    ∀ (s : ℝ) (hs : 0<s) (le : s≤r) (family : (T.smaller s hs le).AnchoredFamily)
      (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index)) (z : A), z ∈ room.core → sg z = 1 →
    ∀ (unit : CriticalEmbedding.E (dim-n) ≃ₗᵢ[ℝ] Nrm (mat z)),
    let fr := completeObservationMap late (Nrm (mat z)) unit
    let ref := (fr.comp (packet z),((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular z))
    ∃ (live : room.core ×ˢ orthogonalOutputActions JOut) (ℓ : Fin family.count),
      live.val.1 = z ∧ closedBall live family.radius ⊆ family.window ℓ ∧
    let c : T.centers := family.index ℓ
    let cell := T.cell c
    let src := T.source c.val
    let stem := family.stem ℓ
    let support := L (family.nomination ℓ) cell.d
    ∀ {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (R N : NormalMeanChart Fibre h F e σ) (y : R.domain),
    let jet := fun z => (N.row z,fderiv ℝ N.row z)
    let raw := fun z => (stem,jet z)
    let addr := fun p : Model × NativeMarkSource 96 cell.d => (raw p.1,p.2)
    let face := fun p => src.chart (1,cell.angle (addr p))
    let shift := fun z => cell.sectionPoint (raw z)
    ∀ (J : ℕ) (t : Pay) (η : ℝ), η ≤ δ →
    let V := closedBall y.val (t:ℝ)
    N.stress = tensor → N.metric = (fun _ => metric) →
    R.row = N.row → R.frame = N.frame → V ⊆ N.domain →
    dist (jet y.val) ref < tol/2 →
    (∀ z ∈ V, ‖N.row z - N.row y.val‖ ≤ η ∧
      ‖fderiv ℝ N.row z - fderiv ℝ N.row y.val‖ ≤ η ∧ ‖N.frame z - N.frame y.val‖ ≤ η) →
    WeightedJetBound J t V N.row (tol/2+A₀+η) → WeightedJetBound J t V N.frame (1+η) →
    (∀ v : JOut, ∃ lifted : JOut, ‖lifted‖ ≤ ‖N.frame y.val v‖ ∧
      ∀ i : Index, lifted (late.symm (.inr (.inr i))) = v (late.symm (.inr (.inr i)))) →
    R.domain ⊆ V →
    ∃ (G : NativeAngularField (Z:=NativeMarkSource 96 cell.d) N basis (fderiv ℝ N.row)
        face (y.val,shift y.val)),
      (∀ p, G.right p = cell.right (addr p)) ∧ (∀ p, G.left p = cell.left (addr p)) ∧
      (∀ p, G.hessian p = cell.hessian (addr p)) ∧
      (∀ p, p ∈ G.guard ↔ p.1 ∈ N.domain ∧ addr p ∈ cell.guard) ∧
      (∀ a ∈ Icc (0:ℝ) r, ∀ θ : support,
        let pt := (y.val,shift y.val + a • θ.val)
        let ξ := face pt
        let pair := G.right pt
        pt ∈ G.guard ∧ ‖(((N.row y.val,N.frame y.val),ξ,pair,G.gaussianMass pt) :
          RegisteredGroundSlot Fibre n h)‖ ≤ fee ∧ mass ≤ G.gaussianMass pt ∧
        ∀ q : Fibre, ‖q-σ₀ z‖ ≤ r → r < mixedStressCovector N.stress ξ ξ q ∧
          r^2 ≤ N.groundEnergy y.val ξ (pair 0) (pair 1)) ∧
      ∀ window : Set Model, R.domain ⊆ window → window ⊆ V →
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      [MeasurableSpace Z] [BorelSpace Z] (body : Set Z)
      (read : Z →L[ℝ] NativeMarkSource 96 cell.d), MapsTo read body support →
      ∀ a ∈ Icc (0:ℝ) r,
      let slot : Model → body → RegisteredGroundSlot Fibre n h :=
        registeredAngularSlot R N G shift read a
      ContDiffOn ℝ ∞ shift window ∧
      (∀ z ∈ window, ∀ θ : body, (z,shift z + a • read θ.val) ∈ G.guard) ∧
      ∀ z ∈ R.domain, ∀ θ : body,
        ‖slot z θ‖ ≤ fee ∧ ‖slot z θ-slot y.val θ‖ ≤ ε := by

  obtain ⟨fee,hfee,mass,hmass,prepare⟩ :=
    T.registered_paid_label_with_orbit hC hD compact A₀ tol small weak read floor
  refine ⟨fee,hfee,mass,hmass,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,tiny,thin,buy⟩ := prepare ε hε
  refine ⟨δ,hδ,tiny,thin,?_⟩
  intro s hs le family late z hz sign unit fr ref
  obtain ⟨live,ℓ,first,cover,_,paid⟩ := buy s hs le family late z hz sign unit
  exact ⟨live,ℓ,first,cover,paid⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_paid_label_with_orbit
#print axioms ReferenceOutputRoom.SamplingTemplate.registered_paid_label
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
