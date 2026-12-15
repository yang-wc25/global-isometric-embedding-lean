import CriticalEmbedding.Feedback.RegisteredFrozenSlotPrice
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! Buy the full angular family before a physical frame, a stage or a
  contracted radius is chosen.  A center is the actual nominated sheet,
  not an angle arity; the live point and the frozen stem may be different. -/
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

private theorem registered_jet_distance {Y : Type*} [NormedAddCommGroup Y]
    (x y : Y) : dist x y = ‖x-y‖ := dist_eq_norm _ _

private theorem registered_template_store
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B) :
    let field := fun z : Stem =>
      (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
    IsCompact (field '' (room.core ×ˢ orthogonalOutputActions JOut)) := by
  intro field
  let H := room.core ×ˢ orthogonalOutputActions JOut
  have proj : MapsTo (Prod.fst : Stem → A) H room.core := fun _ h' => h'.1
  have hc : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (hC.mono room.subset)
  have hpost : ContinuousOn (fun x => (ContinuousLinearMap.compL ℝ Fibre RawOut JOut)
      (room.carrier x)) room.core :=
    (ContinuousLinearMap.compL ℝ Fibre RawOut JOut).continuous.comp_continuousOn
      room.continuousCarrier
  have hd : ContinuousOn (room.jet angular) room.core := hpost.clm_comp (hD.mono room.subset)
  have shape : ContinuousOn (outputOrbitShape (room.shape packet)) H :=
    continuous_snd.continuousOn.clm_comp (hc.comp continuous_fst.continuousOn proj)
  have jet : ContinuousOn (outputOrbitJet (room.jet angular)) H := by
    have post : Continuous (fun z : Stem => (ContinuousLinearMap.compL ℝ Fibre JOut JOut) z.2) :=
      (ContinuousLinearMap.compL ℝ Fibre JOut JOut).continuous.comp continuous_snd
    exact post.continuousOn.clm_comp (hd.comp continuous_fst.continuousOn proj)
  exact (room.compact.prod (isCompact_orthogonalOutputActions (N:=JOut))).image_of_continuousOn
    (continuousOn_id.prodMk (shape.prodMk jet))

theorem ReferenceOutputRoom.SamplingTemplate.registered_frozen_palette
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (fee : ℝ) :
    ∃ price > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ ε ∧ δ ≤ r/4 ∧
    ∀ (c : T.centers) (z₀ : room.core ×ˢ orthogonalOutputActions JOut), z₀ ∈ T.window c →
    let cell := T.cell c
    let src := T.source c.val
    let support := L ⟨c.val.val.1,room.subset c.val.property.1⟩ cell.d
    let ref := (outputOrbitShape (room.shape packet) z₀.val,outputOrbitJet (room.jet angular) z₀.val)
    ∀ {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (R N : NormalMeanChart Fibre h F e σ) (stem : Stem) (y : R.domain),
    let jet := fun z => (N.row z,fderiv ℝ N.row z)
    let raw := fun z => (stem,jet z)
    let addr := fun p : Model × NativeMarkSource 96 cell.d => (raw p.1,p.2)
    let face := fun p => src.chart (1,cell.angle (addr p))
    let shift := fun z => cell.sectionPoint (raw z)
    ∀ (G : NativeAngularField (Z:=NativeMarkSource 96 cell.d) N basis (fderiv ℝ N.row)
        face (y.val,shift y.val)),
      (∀ p, G.right p = cell.right (addr p)) → (∀ p, G.hessian p = cell.hessian (addr p)) →
      (∀ p, p.1 ∈ N.domain → addr p ∈ cell.guard → p ∈ G.guard) →
      ∀ window : Set Model, R.domain ⊆ window → window ⊆ N.domain → R.row = N.row →
      dist stem z₀.val ≤ r/3 → dist (jet y.val) ref ≤ r/4 →
      (∀ z ∈ window, dist (jet z) (jet y.val) ≤ δ) →
      (∀ z ∈ R.domain, ‖N.row z‖ ≤ fee ∧ ‖R.frame z‖ ≤ fee) →
      (∀ z ∈ R.domain, dist (R.frame z) (R.frame y.val) ≤ δ) →
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      [MeasurableSpace Z] [BorelSpace Z] (body : Set Z)
      (read : Z →L[ℝ] NativeMarkSource 96 cell.d), MapsTo read body support →
      ∀ a ∈ Icc (0:ℝ) r,
      let slot : Model → body → RegisteredGroundSlot Fibre n h :=
        registeredAngularSlot R N G shift read a
      ContDiffOn ℝ ∞ shift window ∧
      (∀ z ∈ window, ∀ θ : body, (z,shift z + a • read θ.val) ∈ G.guard) ∧
      ∀ z ∈ R.domain, ∀ θ : body,
        ‖slot z θ‖ ≤ price ∧ ‖slot z θ-slot y.val θ‖ ≤ ε := by
  let field := fun z : Stem =>
    (z,(outputOrbitShape (room.shape packet) z,outputOrbitJet (room.jet angular) z))
  let store := field '' (room.core ×ˢ orthogonalOutputActions JOut)
  have ready : IsCompact store := registered_template_store (room:=room) hC hD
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
    rw [@registered_jet_distance (Model →L[ℝ] Fibre →L[ℝ] JOut)
      ContinuousLinearMap.toNormedAddCommGroup hi (outputOrbitJet (room.jet angular) z.val)] at hhi
    exact ((T.paid c).2.2.2.2.2.2 z hz p hp lo hlo hi hhi
      (outputOrbitStress (room.shape packet) (room.stress packet σ₀ T.null) z : Fibre)
      (by rw [sub_self,norm_zero];exact T.positive.le)
      (sg z.val.1) (by rw [sub_self,abs_zero];exact T.positive.le)).1
  choose price hprice paid using fun c : T.centers =>
    registered_frozen_slot_price tensor metric basis (T.source c.val) (T.cell c)
      (L (sheet c) (T.cell c).d) (μ (sheet c) (T.cell c).d)
      (T.paid c).2.2.2.2.1 (T.paid c).2.2.2.2.2.1 T.positive (T.paid c).2.2.1
      store (V c) ready (sub c) (compact _ _) (works c) fee
  let total := ∑ c, price c
  refine ⟨max 1 total,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ε hε
  choose δ pos smallAt useAt using fun c => paid c ε hε
  obtain ⟨d,hd,below⟩ := positive_floor_on_finset δ pos Finset.univ
  let radius := min (min d ε) (r/4)
  have dsmall : radius ≤ r/4 := min_le_right _ _
  have hr : 0 < r := T.positive
  refine ⟨radius,lt_min (lt_min hd hε) (by positivity),
    (min_le_left _ _).trans (min_le_right _ _),dsmall,?_⟩
  intro c z₀ hz cell src support ref F e σ R N stem y jet raw addr face shift G right hessian
    guard window cover subW eqn narrow center drift cash frame Z _ _ _ _ _ body read labels a ha slot
  have close (z : Model) (hz' : z ∈ window) : dist (raw z) (field z₀.val) ≤ r/2 := by
    change dist (stem,jet z) (z₀.val,ref) ≤ _
    rw [Prod.dist_eq]
    refine max_le (narrow.trans (by linarith)) ?_
    exact (dist_triangle _ (jet y.val) _).trans
      ((add_le_add ((drift z hz').trans dsmall) center).trans (by linarith))
  have small : radius ≤ δ c := (min_le_left _ _).trans
    ((min_le_left _ _).trans (below c (Finset.mem_univ _)))
  obtain ⟨shifted,valid,bound⟩ :=
    useAt c R N (field z₀.val) ⟨z₀,hz,rfl⟩ stem y G right hessian guard window cover subW eqn
      close cash (fun z h' => ⟨(drift z (cover h')).trans small,(frame z h').trans small⟩)
      body read labels a ha
  refine ⟨shifted,valid,?_⟩
  intro z hz' θ
  have fits : price c ≤ total :=
    Finset.single_le_sum (fun i _ => (hprice i).le) (Finset.mem_univ c)
  exact ⟨(bound z hz' θ).1.trans (fits.trans (le_max_right _ _)),(bound z hz' θ).2⟩

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_frozen_palette
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
