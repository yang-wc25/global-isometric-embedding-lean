import CriticalEmbedding.Feedback.RegisteredFrozenPalette

/-! Reuse the elected material anchor on the entire owner ball.  The
same old column, fast derivative and original test chart determine the
unprojected angular field, including its left columns and Hessian. -/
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


local notation "RawMap" => Fibre →L[ℝ] JOut
local notation "Pay" => {t:ℝ//0<t}

private theorem registered_anchor_jet_distance {Y : Type*} [NormedAddCommGroup Y]
    (x y : Y) : dist x y = ‖x-y‖ := dist_eq_norm _ _

private theorem registered_initial_norm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {J : ℕ} {t : Pay} {V : Set Model}
    {f₀ : Model → Y} {fee : ℝ} (jets : WeightedJetBound J t V f₀ fee)
    {x : Model} (hx : x ∈ V) : ‖f₀ x‖ ≤ fee := by
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using jets.2 0 (Nat.zero_le _) x hx

private theorem registered_chart_pair
    {P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : (ℝ × P) ≃L[ℝ] Y) {U : Set Z} (f : Z → P) (smooth : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun p => L (1,f p)) U := by
  have outer : ContDiff ℝ ∞ (fun x : ℝ × P => L x) := L.contDiff
  have pair : ContDiffOn ℝ ∞ (fun p => ((1:ℝ),f p)) U := contDiffOn_const.prodMk smooth
  exact outer.comp_contDiffOn pair

/-- The selector has no field input. Only the radius of the actual
observation center and the joint jet inequalities survive. -/
theorem ReferenceOutputRoom.SamplingTemplate.registered_anchor_price
    (hC : ContinuousOn packet B) (hD : ContinuousOn angular B)
    (compact : ∀ i d, IsCompact (L i d)) (A₀ tol : ℝ) (small : tol ≤ r/2) :
    ∃ price > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1 ∧ δ ≤ ε ∧
    ∀ (s : ℝ) (hs : 0 < s) (le : s ≤ r) (family : (T.smaller s hs le).AnchoredFamily)
      (ℓ : Fin family.count) (live : room.core ×ˢ orthogonalOutputActions JOut),
      live ∈ family.window ℓ →
    let c : T.centers := family.index ℓ
    let cell := T.cell c
    let src := T.source c.val
    let stem := family.stem ℓ
    let support := L (family.nomination ℓ) cell.d
    let ref := (outputOrbitShape (room.shape packet) live.val,outputOrbitJet (room.jet angular) live.val)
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
    ∃ (G : NativeAngularField (Z:=NativeMarkSource 96 cell.d) N basis (fderiv ℝ N.row)
        face (y.val,shift y.val)),
      (∀ p, G.right p = cell.right (addr p)) ∧ (∀ p, G.left p = cell.left (addr p)) ∧
      (∀ p, G.hessian p = cell.hessian (addr p)) ∧
      (∀ p, p ∈ G.guard ↔ p.1 ∈ N.domain ∧ addr p ∈ cell.guard) ∧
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
        ‖slot z θ‖ ≤ price ∧ ‖slot z θ-slot y.val θ‖ ≤ ε := by
  let fee := max (tol/2+A₀+1) 2
  obtain ⟨price,hprice,paid⟩ := T.registered_frozen_palette hC hD compact fee
  refine ⟨price,hprice,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,thin,_,all⟩ := paid ε hε
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,min_le_left _ _,(min_le_right _ _).trans thin,?_⟩
  intro s hs le family ℓ live hit c cell src stem support ref F e σ R N y
    jet raw addr face shift J t η fits V stress met row frame inside center moved rows frames
  have unit := fits.trans (min_le_left _ _)
  have covered : live ∈ T.window c := family.inside ℓ hit
  have nearStem : dist stem live.val ≤ r/3 :=
    (family.stem_near ℓ live hit).le.trans (by linarith)
  have narrow : dist (jet y.val) ref ≤ r/4 := center.le.trans (by linarith)
  have each := (T.paid c).2.2.2.2.2.2 live covered stem (nearStem.trans (by linarith [T.positive]))
  have here : dist (jet y.val) ref ≤ r := narrow.trans (by linarith [T.positive])
  change max (dist (N.row y.val) (outputOrbitShape (room.shape packet) live.val))
    (dist (fderiv ℝ N.row y.val) (outputOrbitJet (room.jet angular) live.val)) ≤ r at here
  obtain ⟨p₀,p₁⟩ := max_le_iff.mp here
  rw [dist_eq_norm] at p₀
  rw [@registered_anchor_jet_distance (Model →L[ℝ] Fibre →L[ℝ] JOut)
    ContinuousLinearMap.toNormedAddCommGroup _ _] at p₁
  have bought := (each _ p₀ _ p₁
    (outputOrbitStress (room.shape packet) (room.stress packet σ₀ T.null) live : Fibre)
    (by rw [sub_self,norm_zero];exact T.positive.le)
    (sg live.val.1) (by rw [sub_self,abs_zero];exact T.positive.le)).1
  have opened := (T.paid c).2.2.2.2.1
  have smooth := (T.paid c).2.2.2.2.2.1
  let U := (Prod.fst : Model × NativeMarkSource 96 cell.d → Model) ⁻¹' N.domain
  let guard := U ∩ addr ⁻¹' cell.guard
  have op : IsOpen U := N.openDomain.preimage continuous_fst
  have rawSmooth : ContDiffOn ℝ ∞ raw N.domain :=
    contDiffOn_const.prodMk (N.rowSmooth.prodMk
      (N.rowSmooth.fderiv_of_isOpen N.openDomain (m:=∞) (by simp)))
  have addrSmooth : ContDiffOn ℝ ∞ addr U :=
    (rawSmooth.comp contDiffOn_fst (fun _ h' => h')).prodMk contDiffOn_snd
  have og : IsOpen guard := addrSmooth.continuousOn.isOpen_inter_preimage op opened
  have track := addrSmooth.mono (show guard ⊆ U from inter_subset_left)
  have maps : MapsTo addr guard cell.guard := fun _ h' => h'.2
  have trueSample (p : Model × NativeMarkSource 96 cell.d) (hp : p ∈ guard) :
      NativePhysicalSampleAt N.stress (N.metric p.1) basis (N.row p.1) (fderiv ℝ N.row p.1)
        (face p) (cell.right (addr p)) (cell.left (addr p)) (cell.hessian (addr p)) := by
    rw [stress,met]
    exact (bought.2.2.2.2.2.2.2.2.2.2.2.1 (addr p) hp.2).1
  have hy : y.val ∈ N.domain := inside (mem_closedBall_self t.2.le)
  have angle : ContDiffOn ℝ ∞ (fun p => src.chart (1,cell.angle (addr p))) guard :=
    registered_chart_pair src.chart (cell.angle ∘ addr) (smooth.2.2.2.comp track maps)
  let G : NativeAngularField (Z:=NativeMarkSource 96 cell.d) N basis (fderiv ℝ N.row)
      face (y.val,shift y.val) :=
    ⟨guard,og,⟨hy,bought.1⟩,fun _ h' => h'.1,fun p => cell.right (addr p),
      fun p => cell.left (addr p),fun p => cell.hessian (addr p),
      angle,
      fun i => (smooth.1 i).comp track maps,fun i => (smooth.2.1 i).comp track maps,
      smooth.2.2.1.comp track maps,trueSample⟩
  refine ⟨G,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => Iff.rfl,?_⟩
  intro window cover sub Z _ _ _ _ _ body read mapping a ha
  have cheap := fits.trans (min_le_right _ _)
  refine all c live covered R N stem y G (fun _ => rfl) (fun _ => rfl) (fun _ a b => ⟨a,b⟩)
    window cover (sub.trans inside) row nearStem narrow ?_ ?_ ?_ body read mapping a ha
  · intro z hz
    obtain ⟨lo,hi,_⟩ := moved z (sub hz)
    change max (dist (N.row z) (N.row y.val)) (dist (fderiv ℝ N.row z) (fderiv ℝ N.row y.val)) ≤ δ
    rw [dist_eq_norm,@registered_anchor_jet_distance (Model →L[ℝ] Fibre →L[ℝ] JOut)
      ContinuousLinearMap.toNormedAddCommGroup _ _]
    exact (max_le lo hi).trans cheap
  · intro z hz
    rw [frame]
    have inBall := sub (cover hz)
    exact ⟨(registered_initial_norm rows inBall).trans
      ((add_le_add le_rfl unit).trans (le_max_left _ _)),
      (registered_initial_norm frames inBall).trans
        ((show 1+η ≤ 2 by linarith).trans (le_max_right _ _))⟩
  · intro z hz
    rw [frame,dist_eq_norm]
    exact (moved z (sub (cover hz))).2.2.trans cheap

#print axioms ReferenceOutputRoom.SamplingTemplate.registered_anchor_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
