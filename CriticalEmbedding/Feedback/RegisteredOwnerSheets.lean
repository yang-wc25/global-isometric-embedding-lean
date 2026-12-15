import CriticalEmbedding.Feedback.RegisteredMeteredRooms
import CriticalEmbedding.Feedback.RegisteredSelectedTemplate

/-! The original nominal directions, the retained columns and the radial
material reader use the very same paid address. The pressure slot,
its motion and the signed Haar integral are selected together. -/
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
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096

theorem registered_owner_sheets_with_orbit
    (haar : ∀ w d,(μ w d).IsAddHaarMeasure)
    (inside : ∀ w d, (0:NativeMarkSource 96 d) ∈ interior (L w d))
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (A₀ tol : ℝ) (small : tol ≤ r/2)
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : ∀ i, (templates i).WeakFloor weak)
    (core : IsCompact (σ₀ '' B)) (hr : 0<r)
    (positive : ∀ v:Fibre, v≠0 → 0<metric v v) (bound : ℝ) :
    ∃ volumeFloor > (0:ℝ), ∃ volumeFee > (0:ℝ),
    ∃ fee > (0:ℝ), ∃ minMass > (0:ℝ),
    ∃ count : ℕ, ∃ price > (0:ℝ), ∃ margin > (0:ℝ),
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε ∧
    ∀ (s : ℝ) (hs : 0<s) (le : s≤r)
      (family : ∀ i, ((templates i).smaller s hs le).AnchoredFamily)
      (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index))
      {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (R N : NormalMeanChart Fibre h F e σ) (y : R.domain),
    let jet := fun z => (N.row z,fderiv ℝ N.row z)
    ∀ (J : ℕ) (t : Pay) (η : ℝ), η ≤ δ →
    let V := closedBall y.val (t:ℝ)
    N.stress = tensor → N.metric = (fun _ => metric) →
    R.row = N.row → R.frame = N.frame → V ⊆ N.domain →
    (∀ z ∈ V, ‖N.row z - N.row y.val‖ ≤ η ∧
      ‖fderiv ℝ N.row z - fderiv ℝ N.row y.val‖ ≤ η ∧ ‖N.frame z - N.frame y.val‖ ≤ η) →
    WeightedJetBound J t V N.row (tol/2+A₀+η) → WeightedJetBound J t V N.frame (1+η) →
    (∀ v : JOut, ∃ lifted : JOut, ‖lifted‖ ≤ ‖N.frame y.val v‖ ∧
      ∀ i : Index, lifted (late.symm (.inr (.inr i))) = v (late.symm (.inr (.inr i)))) →
    R.domain ⊆ V → N.stress = R.stress → N.groundVector y.val = R.groundVector y.val →
    (∃ D₀ : JOut →L[ℝ] Fibre, (N.row y.val).comp D₀ = ContinuousLinearMap.id ℝ JOut ∧ ‖D₀‖ ≤ bound) →
    (∃ v ∈ (N.row y.val).ker, v ≠ (0:Fibre)) →
    ∀ {Y Label : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (b : Fibre ≃ₗ[ℝ] Y) (form : Y →L[ℝ] StrongDual ℝ Y),
    (∀ v:Y,v ≠ 0 → 0 < form v v) →
    ∀ (owner : Label → I) (z : Label → A),
    (∀ i, z i ∈ (rooms (owner i)).core) → (∀ i, sg (z i) = 1) →
    ∀ (unit : ∀ i, CriticalEmbedding.E (dim-n) ≃ₗᵢ[ℝ] Nrm (mat (z i))),
    (∀ i, let fr := completeObservationMap late (Nrm (mat (z i))) (unit i); dist (jet y.val) (fr.comp (packet (z i)),
            ((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular (z i))) < tol/2) →
    (∀ v∈(N.row y.val).ker, form (b v) (b v) = 1 → ∃ i, ‖v-σ₀ (z i)‖ ≤ r/4) →
    ∃ live : ∀ i,(rooms (owner i)).core ×ˢ orthogonalOutputActions JOut,
    ∃ picks : ∀ i, Fin (family (owner i)).count,
    (∀ i, (live i).val.1 = z i ∧ closedBall (live i) (family (owner i)).radius ⊆
      (family (owner i)).window (picks i)) ∧
    (∀ i, let nominal := (outputOrbitShape ((rooms (owner i)).shape packet) (live i).val,
                          outputOrbitJet ((rooms (owner i)).jet angular) (live i).val)
          let fr := completeObservationMap late (Nrm (mat (z i))) (unit i)
          nominal = (fr.comp (packet (z i)),
            ((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular (z i))) ∧
          dist (jet y.val) nominal < tol/2) ∧
    let c := fun i => (family (owner i)).index (picks i)
    let cell := fun i => (templates (owner i)).cell (c i)
    let src := fun i => (templates (owner i)).source (c i).val
    let stem := fun i => (family (owner i)).stem (picks i)
    let nom := fun i => (family (owner i)).nomination (picks i)
    let W := fun i => NativeMarkSource 96 (cell i).d
    let support := fun i => L (nom i) (cell i).d
    let baseLaw := fun i => μ (nom i) (cell i).d
    let law := fun i => compactMaterialHaar (support i) (baseLaw i)
    let addr := fun i (p : Model × W i) => ((stem i,jet p.1),p.2)
    let face := fun i p => (src i).chart (1,(cell i).angle (addr i p))
    let shift := fun i x => (cell i).sectionPoint (stem i,jet x)
    ∃ G : ∀ i, NativeAngularField (Z:=W i) N basis (fderiv ℝ N.row)
      (face i) (y.val,shift i y.val),
    (∀ i, volumeFloor ≤ (law i).real univ ∧ (law i).real univ ≤ volumeFee ∧
      (∀ p, (G i).right p = (cell i).right (addr i p)) ∧
      (∀ p, (G i).left p = (cell i).left (addr i p)) ∧
      (∀ p, (G i).hessian p = (cell i).hessian (addr i p)) ∧
      (∀ p, p ∈ (G i).guard ↔ p.1 ∈ N.domain ∧ addr i p ∈ (cell i).guard) ∧
      ∀ window : Set Model, R.domain ⊆ window → window ⊆ V →
      ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
        [MeasurableSpace Z] [BorelSpace Z] (body : Set Z)
        (proj : Z →L[ℝ] W i), MapsTo proj body (support i) →
        ∀ a ∈ Icc (0:ℝ) r,
        let slot : Model → body → RegisteredGroundSlot Fibre n h :=
          registeredAngularSlot R N (G i) (shift i) proj a
        ContDiffOn ℝ ∞ (shift i) window ∧
        (∀ x ∈ window, ∀ θ : body, (x,shift i x + a • proj θ.val) ∈ (G i).guard) ∧
        ∀ x ∈ R.domain, ∀ θ : body,
          ‖slot x θ‖ ≤ fee ∧ ‖slot x θ-slot y.val θ‖ ≤ ε) ∧
    ∀ ρ ∈ Icc (0:ℝ) r,
    let pt := fun i (θ : support i) => (y.val,shift i y.val + ρ • θ.val)
    let original := fun i θ => N.complexColumnMark y.val (face i (pt i θ))
      ((G i).right (pt i θ) 0) ((G i).right (pt i θ) 1) ((G i).gaussianMass (pt i θ))
    ∃ size:ℕ, 0<size ∧ size ≤ count ∧ ∃ address : Fin size → Label,
      Injective address ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        [MeasurableSpace P] [BorelSpace P] {body : Set P}
        (weights : Fin size → Measure body)
        (key : ∀ j, body → support (address j))
        (ξ : Fin size → body → StrongDual ℝ Model)
        (β : Fin size → body → Fin 2 → StrongDual ℝ Model)
        (mass : Fin size → body → ℝ),
      (∀ j,MeasurePreserving (key j) (weights j) (law (address j))) →
      (∀ j θ, N.primaryIntegrand y.val
        (N.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)) =
        N.primaryIntegrand y.val (original (address j) (key j θ))) →
      let live := fun j θ => R.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)
      let H := fun j => R.primaryColumn y.val (weights j) (live j)
      (∀ j, H j = N.primaryColumn y.val (law (address j)) (original (address j))) ∧
      ∃ (chart : KernelAtlasChart N.row (N.row y.val).ker y.val)
        (_ : y.val ∈ chart.domain) (d : ℕ) (reader : (N.row y.val).ker ≃L[ℝ] CriticalEmbedding.E d),
      let raw₀ := fun _ : Fin size ↦ (H,nativeMeanGraphRead N chart reader y.val,(1:ℝ),(1:ℝ))
      ‖raw₀‖ ≤ price ∧ ∀ i : Fin size, ∀ u : CriticalEmbedding.E d, ‖u‖ = 1 →
        let p := raw₀ i
        ∃ j, margin ≤ inner ℝ (p.2.1 (p.1 j)) u := by
  obtain ⟨volumeFloor,hfloor,volumeFee,hvolume,fee,hfee,covers,minMass,hmass,prepare⟩ :=
    registered_metered_rooms_with_orbit templates haar inside hC hD compact A₀ tol small weak read floor
  obtain ⟨count,price,hprice,margin,hmargin,select⟩ :=
    registered_selected_template (k:=h) tensor metric positive (σ₀ '' B) core
      r minMass volumeFloor volumeFee fee bound hr hmass hfloor
  refine ⟨volumeFloor,hfloor,volumeFee,hvolume,fee,hfee,minMass,hmass,count,price,hprice,margin,hmargin,?_⟩
  intro ε ep
  obtain ⟨δ,hδ,tiny,thin,get⟩ := prepare ε ep
  refine ⟨δ,hδ,tiny,thin,?_⟩
  intro s hs le family late F e σ R N y jet J t η fits V stress met row frame funded
    moved rows frames spare outer same ground right nonzero Y Label _ _ b form pos owner z member
    sign unit center recover
  let o : N.domain := ⟨y.val,funded (outer y.property)⟩
  have rowCost : ‖N.row y.val‖ ≤ fee := by
    have p : ‖N.row y.val‖ ≤ tol/2+A₀+η := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        rows.2 0 (Nat.zero_le _) y.val (outer y.property)
    linarith only [p,fits,tiny,covers]
  choose live picks here window orbit supply using fun i =>
    get (owner i) s hs le (family (owner i)) late (z i) (member i) (sign i) (unit i)
  refine ⟨live,picks,fun i => ⟨here i,window i⟩,?_,?_⟩
  · intro i nominal fr
    refine ⟨orbit i,?_⟩
    dsimp only [nominal]
    rw [orbit i]
    exact center i
  intro c cell src stem nom W support baseLaw law addr face shift
  have purchase (i : Label) := (supply i).2.2 R N y J t η fits stress met row frame funded
    (center i) moved rows frames spare outer
  let G := fun i => (purchase i).choose
  refine ⟨G,?_,?_⟩
  · intro i
    obtain ⟨rightAt,leftAt,hess,region,_,priceAt⟩ := (purchase i).choose_spec
    exact ⟨(supply i).1,(supply i).2.1,rightAt,leftAt,hess,region,priceAt⟩
  intro ρ rangeρ pt original
  letI laws : ∀ i, (baseLaw i).IsAddHaarMeasure := fun i => haar (nom i) (cell i).d
  have bought := select N o stress (congrFun met y.val) rowCost right nonzero b form pos
    (fun i => σ₀ (z i)) (fun _ : Label => True) (W:=W) support
    (fun i => compact _ _) baseLaw (basis:=basis) (freq:=face)
    (anchor:=fun i => (y.val,shift i y.val)) G (fun i => shift i y.val) ρ
  have chosen := bought (by
      intro v hv
      obtain ⟨i,nearby⟩ := recover v hv.1 hv.2
      exact ⟨i,trivial,⟨z i,(rooms (owner i)).subset (member i),rfl⟩,nearby⟩)
    (fun i _ => ⟨(supply i).1,(supply i).2.1⟩)
    (by
      intro i _ θ
      obtain ⟨point,norm,mass,_⟩ := (purchase i).choose_spec.2.2.2.2.1 ρ rangeρ θ
      exact ⟨point,norm,mass⟩)
    (fun i _ v _ d θ => ((purchase i).choose_spec.2.2.2.2.1 ρ rangeρ θ).2.2.2 v d)
  obtain ⟨size,hsize,ceiling,address,distinct,_,reader⟩ := chosen
  exact ⟨size,hsize,ceiling,address,distinct,reader R same ground⟩

theorem registered_owner_sheets
    (haar : ∀ w d,(μ w d).IsAddHaarMeasure)
    (inside : ∀ w d, (0:NativeMarkSource 96 d) ∈ interior (L w d))
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (A₀ tol : ℝ) (small : tol ≤ r/2)
    (weak : Charge →L[ℝ] (Index → ℝ))
    (read : ∀ cov, weak cov = fun i : Index => cov
      ((EuclideanSpace.basisFun (Fin h) ℝ) (names.symm (.inr (.inr i)))))
    (floor : ∀ i, (templates i).WeakFloor weak)
    (core : IsCompact (σ₀ '' B)) (hr : 0<r)
    (positive : ∀ v:Fibre, v≠0 → 0<metric v v) (bound : ℝ) :
    ∃ volumeFloor > (0:ℝ), ∃ volumeFee > (0:ℝ),
    ∃ fee > (0:ℝ), ∃ minMass > (0:ℝ),
    ∃ count : ℕ, ∃ price > (0:ℝ), ∃ margin > (0:ℝ),
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε ∧
    ∀ (s : ℝ) (hs : 0<s) (le : s≤r)
      (family : ∀ i, ((templates i).smaller s hs le).AnchoredFamily)
      (late : Fin h ≃ Fin m ⊕ (Unit ⊕ Index))
      {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (R N : NormalMeanChart Fibre h F e σ) (y : R.domain),
    let jet := fun z => (N.row z,fderiv ℝ N.row z)
    ∀ (J : ℕ) (t : Pay) (η : ℝ), η ≤ δ →
    let V := closedBall y.val (t:ℝ)
    N.stress = tensor → N.metric = (fun _ => metric) →
    R.row = N.row → R.frame = N.frame → V ⊆ N.domain →
    (∀ z ∈ V, ‖N.row z - N.row y.val‖ ≤ η ∧
      ‖fderiv ℝ N.row z - fderiv ℝ N.row y.val‖ ≤ η ∧ ‖N.frame z - N.frame y.val‖ ≤ η) →
    WeightedJetBound J t V N.row (tol/2+A₀+η) → WeightedJetBound J t V N.frame (1+η) →
    (∀ v : JOut, ∃ lifted : JOut, ‖lifted‖ ≤ ‖N.frame y.val v‖ ∧
      ∀ i : Index, lifted (late.symm (.inr (.inr i))) = v (late.symm (.inr (.inr i)))) →
    R.domain ⊆ V → N.stress = R.stress → N.groundVector y.val = R.groundVector y.val →
    (∃ D₀ : JOut →L[ℝ] Fibre, (N.row y.val).comp D₀ = ContinuousLinearMap.id ℝ JOut ∧ ‖D₀‖ ≤ bound) →
    (∃ v ∈ (N.row y.val).ker, v ≠ (0:Fibre)) →
    ∀ {Y Label : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (b : Fibre ≃ₗ[ℝ] Y) (form : Y →L[ℝ] StrongDual ℝ Y),
    (∀ v:Y,v ≠ 0 → 0 < form v v) →
    ∀ (owner : Label → I) (z : Label → A),
    (∀ i, z i ∈ (rooms (owner i)).core) → (∀ i, sg (z i) = 1) →
    ∀ (unit : ∀ i, CriticalEmbedding.E (dim-n) ≃ₗᵢ[ℝ] Nrm (mat (z i))),
    (∀ i, let fr := completeObservationMap late (Nrm (mat (z i))) (unit i); dist (jet y.val) (fr.comp (packet (z i)),
            ((ContinuousLinearMap.compL ℝ Fibre RawOut JOut) fr).comp (angular (z i))) < tol/2) →
    (∀ v∈(N.row y.val).ker, form (b v) (b v) = 1 → ∃ i, ‖v-σ₀ (z i)‖ ≤ r/4) →
    ∃ live : ∀ i,(rooms (owner i)).core ×ˢ orthogonalOutputActions JOut,
    ∃ picks : ∀ i, Fin (family (owner i)).count,
    (∀ i, (live i).val.1 = z i ∧ closedBall (live i) (family (owner i)).radius ⊆
      (family (owner i)).window (picks i)) ∧
    let c := fun i => (family (owner i)).index (picks i)
    let cell := fun i => (templates (owner i)).cell (c i)
    let src := fun i => (templates (owner i)).source (c i).val
    let stem := fun i => (family (owner i)).stem (picks i)
    let nom := fun i => (family (owner i)).nomination (picks i)
    let W := fun i => NativeMarkSource 96 (cell i).d
    let support := fun i => L (nom i) (cell i).d
    let baseLaw := fun i => μ (nom i) (cell i).d
    let law := fun i => compactMaterialHaar (support i) (baseLaw i)
    let addr := fun i (p : Model × W i) => ((stem i,jet p.1),p.2)
    let face := fun i p => (src i).chart (1,(cell i).angle (addr i p))
    let shift := fun i x => (cell i).sectionPoint (stem i,jet x)
    ∃ G : ∀ i, NativeAngularField (Z:=W i) N basis (fderiv ℝ N.row)
      (face i) (y.val,shift i y.val),
    (∀ i, volumeFloor ≤ (law i).real univ ∧ (law i).real univ ≤ volumeFee ∧
      (∀ p, (G i).right p = (cell i).right (addr i p)) ∧
      (∀ p, (G i).left p = (cell i).left (addr i p)) ∧
      (∀ p, (G i).hessian p = (cell i).hessian (addr i p)) ∧
      (∀ p, p ∈ (G i).guard ↔ p.1 ∈ N.domain ∧ addr i p ∈ (cell i).guard) ∧
      ∀ window : Set Model, R.domain ⊆ window → window ⊆ V →
      ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
        [MeasurableSpace Z] [BorelSpace Z] (body : Set Z)
        (proj : Z →L[ℝ] W i), MapsTo proj body (support i) →
        ∀ a ∈ Icc (0:ℝ) r,
        let slot : Model → body → RegisteredGroundSlot Fibre n h :=
          registeredAngularSlot R N (G i) (shift i) proj a
        ContDiffOn ℝ ∞ (shift i) window ∧
        (∀ x ∈ window, ∀ θ : body, (x,shift i x + a • proj θ.val) ∈ (G i).guard) ∧
        ∀ x ∈ R.domain, ∀ θ : body,
          ‖slot x θ‖ ≤ fee ∧ ‖slot x θ-slot y.val θ‖ ≤ ε) ∧
    ∀ ρ ∈ Icc (0:ℝ) r,
    let pt := fun i (θ : support i) => (y.val,shift i y.val + ρ • θ.val)
    let original := fun i θ => N.complexColumnMark y.val (face i (pt i θ))
      ((G i).right (pt i θ) 0) ((G i).right (pt i θ) 1) ((G i).gaussianMass (pt i θ))
    ∃ size:ℕ, 0<size ∧ size ≤ count ∧ ∃ address : Fin size → Label,
      Injective address ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
        [MeasurableSpace P] [BorelSpace P] {body : Set P}
        (weights : Fin size → Measure body)
        (key : ∀ j, body → support (address j))
        (ξ : Fin size → body → StrongDual ℝ Model)
        (β : Fin size → body → Fin 2 → StrongDual ℝ Model)
        (mass : Fin size → body → ℝ),
      (∀ j,MeasurePreserving (key j) (weights j) (law (address j))) →
      (∀ j θ, N.primaryIntegrand y.val
        (N.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)) =
        N.primaryIntegrand y.val (original (address j) (key j θ))) →
      let live := fun j θ => R.complexColumnMark y.val (ξ j θ) (β j θ 0) (β j θ 1) (mass j θ)
      let H := fun j => R.primaryColumn y.val (weights j) (live j)
      (∀ j, H j = N.primaryColumn y.val (law (address j)) (original (address j))) ∧
      ∃ (chart : KernelAtlasChart N.row (N.row y.val).ker y.val)
        (_ : y.val ∈ chart.domain) (d : ℕ) (reader : (N.row y.val).ker ≃L[ℝ] CriticalEmbedding.E d),
      let raw₀ := fun _ : Fin size ↦ (H,nativeMeanGraphRead N chart reader y.val,(1:ℝ),(1:ℝ))
      ‖raw₀‖ ≤ price ∧ ∀ i : Fin size, ∀ u : CriticalEmbedding.E d, ‖u‖ = 1 →
        let p := raw₀ i
        ∃ j, margin ≤ inner ℝ (p.2.1 (p.1 j)) u := by

  obtain ⟨vol,hvol,upper,hupper,fee,hfee,mass,hmass,count,price,hprice,margin,hmargin,prepare⟩ :=
    registered_owner_sheets_with_orbit templates haar inside hC hD compact A₀ tol small
      weak read floor core hr positive bound
  refine ⟨vol,hvol,upper,hupper,fee,hfee,mass,hmass,count,price,hprice,margin,hmargin,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,tiny,thin,buy⟩ := prepare ε hε
  refine ⟨δ,hδ,tiny,thin,?_⟩
  intro s hs le family late F e σ R N y jet J t η fits V stress met row frame funded
    moved rows frames spare outer same ground right nonzero Y Label _ _ b form pos owner z member
    sign unit center recover
  obtain ⟨live,picks,here,_,supply⟩ := buy s hs le family late R N y J t η fits
    stress met row frame funded moved rows frames spare outer same ground right nonzero b form pos
    owner z member sign unit center recover
  exact ⟨live,picks,here,supply⟩

#print axioms registered_owner_sheets_with_orbit
#print axioms registered_owner_sheets
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
