import CriticalEmbedding.Feedback.RegisteredPaidLabel

/-! Uniform prices for the finite book of actual reference rooms.
The common floor is taken over the original tagged centers, before any
late refinement, never over the (possibly repeated) occupied labels. -/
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
  {I : Type*} [Fintype I] {rooms : I → ReferenceOutputRoom (n:=n) (M:=M) f B mat names}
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
    (templates : ∀ i, ReferenceOutputRoom.SamplingTemplate (n:=n) (M:=M) (rooms i)
      tensor metric basis packet angular σ₀ sg μ L r)
local notation "Index" => Fin (dim-n)
local notation "Charge" => StrongDual ℝ JOut
local notation "Base" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" x:arg => normalSpace (I:=Base) f x
local notation "Pay" => {t:ℝ//0<t}
open scoped ENNReal

private theorem registered_haar_room_lower
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (ν : Measure W) [ν.IsAddHaarMeasure] (K : Set W)
    (compact : IsCompact K) (inside : (0:W) ∈ interior K) :
    0 < (compactMaterialHaar K ν).real univ := by
  have occupied : 0 < ν K :=
    (isOpen_interior.measure_pos ν ⟨0,inside⟩).trans_le
      (measure_mono (interior_subset : interior K ⊆ K))
  have raw : compactMaterialHaar K ν univ = ν K := by
    have atAll := congrArg (fun v : Measure W => v univ) (compactMaterialHaar_spec K ν compact).2
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] using atAll
  change 0 < (compactMaterialHaar K ν univ).toReal
  rw [raw]
  exact ENNReal.toReal_pos occupied.ne' compact.measure_lt_top.ne

private theorem registered_room_bills {Index₀ : Type*} [Fintype Index₀] (cost : Index₀ → ℝ)
    (pos : ∀ i, 0 < cost i) :
    ∃ low > (0:ℝ), ∃ high > (0:ℝ), ∀ i, low ≤ cost i ∧ cost i ≤ high := by
  obtain ⟨low,hlo,get⟩ := positive_floor_on_finset cost pos Finset.univ
  refine ⟨low,hlo,max 1 (∑ i, cost i),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro i
  exact ⟨get i (Finset.mem_univ _),(Finset.single_le_sum
    (f:=cost) (fun j _ => (pos j).le) (Finset.mem_univ i)).trans (le_max_right _ _)⟩

theorem registered_metered_rooms_with_orbit
    (haar : ∀ w d,(μ w d).IsAddHaarMeasure)
    (inside : ∀ w d, (0:NativeMarkSource 96 d) ∈ interior (L w d))
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (A₀ tol : ℝ) (small : tol ≤ r/2)
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : ∀ i, (templates i).WeakFloor weak) :
    ∃ volumeFloor > (0:ℝ), ∃ volumeFee > (0:ℝ),
    ∃ fee > (0:ℝ), (tol/2+A₀+1) ≤ fee ∧ ∃ mass > (0:ℝ), ∀ ε > (0:ℝ),
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε ∧ ∀ i:I,
    let T := templates i
    ∀ (s : ℝ) (hs : 0<s) (le : s≤r) (family : (T.smaller s hs le).AnchoredFamily)
      (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index)) (z : A), z ∈ (rooms i).core → sg z = 1 →
    ∀ (unit : CriticalEmbedding.E (dim-n) ≃ₗᵢ[ℝ] Nrm (mat z)),
    let fr := completeObservationMap late (Nrm (mat z)) unit
    let ref := (fr.comp (packet z),((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular z))
    ∃ (live : (rooms i).core ×ˢ orthogonalOutputActions JOut) (ℓ : Fin family.count),
      live.val.1 = z ∧ closedBall live family.radius ⊆ family.window ℓ ∧
      (outputOrbitShape ((rooms i).shape packet) live.val,outputOrbitJet ((rooms i).jet angular) live.val) = ref ∧
    let c : T.centers := family.index ℓ
    let cell := T.cell c
    let src := T.source c.val
    let stem := family.stem ℓ
    let support := L (family.nomination ℓ) cell.d
    let law := compactMaterialHaar support (μ (family.nomination ℓ) cell.d)
    volumeFloor ≤ law.real univ ∧ law.real univ ≤ volumeFee ∧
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
  let Addr := Σ i, (templates i).centers
  let sheet := fun c : Addr => (⟨c.2.val.val.1,(rooms c.1).subset c.2.val.property.1⟩ : B)
  let dimAt := fun c : Addr => ((templates c.1).cell c.2).d
  let size := fun c : Addr => (compactMaterialHaar (L (sheet c) (dimAt c))
    (μ (sheet c) (dimAt c))).real univ
  have sizePos (c : Addr) : 0 < size c := by
    letI := haar (sheet c) (dimAt c)
    exact registered_haar_room_lower _ _ (compact _ _) (inside _ _)
  obtain ⟨volumeFloor,hv,volumeFee,hV,spread⟩ := registered_room_bills size sizePos
  choose fees feesPos masses massPos prepare using fun i =>
    (templates i).registered_paid_label_with_orbit hC hD compact A₀ tol small weak read (floor i)
  obtain ⟨_,_,limit,alive,cap⟩ := registered_room_bills fees feesPos
  obtain ⟨mass,hm,_,_,lower⟩ := registered_room_bills masses massPos
  let fee := max (tol/2+A₀+1) limit
  refine ⟨volumeFloor,hv,volumeFee,hV,fee,alive.trans_le (le_max_right _ _),le_max_left _ _,mass,hm,?_⟩
  intro ε hε
  choose aperture paid tiny thin purchase using fun i => prepare i ε hε
  obtain ⟨δ,hδ,get⟩ := positive_floor_on_finset aperture paid Finset.univ
  refine ⟨min δ (min 1 ε),lt_min hδ (lt_min one_pos hε),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro i T s hs le family late z hz sign unit fr ref
  obtain ⟨live,ℓ,mark,window,orbit,serve⟩ := purchase i s hs le family late z hz sign unit
  refine ⟨live,ℓ,mark,window,orbit,?_⟩
  intro c cell src stem support law
  have volume := spread ⟨i,c⟩
  refine ⟨volume.1,volume.2,?_⟩
  intro F e σ R N y jet raw addr face shift J t η fits V stress met row frame funded center
    moved rows frames dom outer
  have allow : fees i ≤ fee := (cap i).2.trans (le_max_right _ _)
  obtain ⟨G,right,left,hess,guard,slots,onWindow⟩ :=
    serve R N y J t η (fits.trans ((min_le_left _ _).trans (get i (Finset.mem_univ _))))
      stress met row frame funded center moved rows frames dom outer
  refine ⟨G,right,left,hess,guard,?_,?_⟩
  · intro a ha θ pt ξ pair
    obtain ⟨hit,norm,price,pay⟩ := slots a ha θ
    exact ⟨hit,norm.trans allow,(lower i).1.trans price,pay⟩
  · intro W smallW largeW Z _ _ _ _ _ body project maps a ha slot
    obtain ⟨smooth,guarded,bounds⟩ := onWindow W smallW largeW body project maps a ha
    refine ⟨smooth,guarded,?_⟩
    intro v hv θ
    obtain ⟨norm,osc⟩ := bounds v hv θ
    exact ⟨norm.trans allow,osc⟩

theorem registered_metered_rooms
    (haar : ∀ w d,(μ w d).IsAddHaarMeasure)
    (inside : ∀ w d, (0:NativeMarkSource 96 d) ∈ interior (L w d))
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (A₀ tol : ℝ) (small : tol ≤ r/2)
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : ∀ i, (templates i).WeakFloor weak) :
    ∃ volumeFloor > (0:ℝ), ∃ volumeFee > (0:ℝ),
    ∃ fee > (0:ℝ), (tol/2+A₀+1) ≤ fee ∧ ∃ mass > (0:ℝ), ∀ ε > (0:ℝ),
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε ∧ ∀ i:I,
    let T := templates i
    ∀ (s : ℝ) (hs : 0<s) (le : s≤r) (family : (T.smaller s hs le).AnchoredFamily)
      (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index)) (z : A), z ∈ (rooms i).core → sg z = 1 →
    ∀ (unit : CriticalEmbedding.E (dim-n) ≃ₗᵢ[ℝ] Nrm (mat z)),
    let fr := completeObservationMap late (Nrm (mat z)) unit
    let ref := (fr.comp (packet z),((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular z))
    ∃ (live : (rooms i).core ×ˢ orthogonalOutputActions JOut) (ℓ : Fin family.count),
      live.val.1 = z ∧ closedBall live family.radius ⊆ family.window ℓ ∧
    let c : T.centers := family.index ℓ
    let cell := T.cell c
    let src := T.source c.val
    let stem := family.stem ℓ
    let support := L (family.nomination ℓ) cell.d
    let law := compactMaterialHaar support (μ (family.nomination ℓ) cell.d)
    volumeFloor ≤ law.real univ ∧ law.real univ ≤ volumeFee ∧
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

  obtain ⟨vol,hvol,upper,hupper,fee,hfee,covers,mass,hmass,prepare⟩ :=
    registered_metered_rooms_with_orbit templates haar inside hC hD compact A₀ tol small weak read floor
  refine ⟨vol,hvol,upper,hupper,fee,hfee,covers,mass,hmass,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,tiny,thin,buy⟩ := prepare ε hε
  refine ⟨δ,hδ,tiny,thin,?_⟩
  intro i T s hs le family late z hz sign unit fr ref
  obtain ⟨live,ℓ,first,cover,_,paid⟩ := buy i s hs le family late z hz sign unit
  exact ⟨live,ℓ,first,cover,paid⟩

#print axioms registered_metered_rooms_with_orbit
#print axioms registered_metered_rooms
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
