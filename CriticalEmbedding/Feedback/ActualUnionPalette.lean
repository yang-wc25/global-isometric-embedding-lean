import CriticalEmbedding.Feedback.KeptPaletteObstruction
import CriticalEmbedding.Feedback.ActualRenewedFirst
import CriticalEmbedding.Feedback.ActualAngularPrimary

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredUnionPalette
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open scoped Classical NNReal MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Letter" => (ℕ⊕ℕ)

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 80000000 in
/-- Keep the original spatial loss before paying for the spectral calibration. -/
theorem ReachedGaussianPartition.registered_actual_lattice_price_spatial [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (np : 0<n) (box : ℕ) (cp : 1≤box)
    (B : Set M) (anchor : L → X)
    (spread : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤
        (step:ℝ)*((box:ℝ)*site.amplitude^(-(par.β+par.β))))
    (wide : ∀ i : ↥E₀.labels, ∀ v ∈ B, v ∈ tsupport (E₀.amplitude R i) →
      dist (anchor (owner i.val)) (site.chart (owner i.val) v) ≤ (box:ℝ)*(w:ℝ)) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let tags := registeredCoarseCount n box M L sheets*angles
    ∃ K : ℕ, (K:ℝ) ≤ (tags:ℝ)*9^n*site.amplitude^(-((n:ℝ)*2*par.β)) ∧
      (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K := by
  classical
  intro d prim U tags
  let kept := Finset.univ.filter fun i : ↥E₀.labels => ∃ v ∈ B, v ∈ tsupport (E₀.amplitude R i)
  let T := site.amplitude^(-(par.β+par.β))
  have ht : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show -(par.β+par.β) ≤ (0:ℝ) by linarith only [par.beta_pos])
  have tp := zero_lt_one.trans_le ht
  have paid : ((U.occupiedModes B).card:ℝ) ≤
      ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n :=
    E₀.registered_actual_band_box R order p sheets angles C par band small step spacing w within bumps siteSmall
      sheetBound cut rate value positive early admitted atoms raw F grid gain ha right floor angleBound box B anchor spread
  have pack := E₀.registered_wide_room_bound R box w bumps B anchor wide
  have funded : (box+1)^n*kept.card*sheets*angles ≤ tags :=
    Nat.mul_le_mul_right angles ((Nat.mul_le_mul_right sheets
      (Nat.mul_le_mul_left ((box+1)^n) pack)).trans (Nat.le_add_left _ (registeredReturnCount n M L sheets)))
  have ord : U.hasLetterOrder 1 := by
    intro l
    refine ⟨{Sum.inl l.val},integerPrimaryWords_of_letter ?_⟩
    exact (mem_integerPrimaryLetters _ _).mpr (Or.inr ⟨_,Finset.mem_singleton_self _,Or.inl rfl⟩)
  refine ⟨(U.occupiedModes B).card,?_,le_rfl,?_⟩
  · have exactCost : (tags:ℝ)*(9*T)^n = (tags:ℝ)*9^n*site.amplitude^(-((n:ℝ)*2*par.β)) := by
      dsimp only [T]
      rw [mul_pow,← Real.rpow_mul_natCast site.positive.le,
        show -(par.β+par.β)*(n:ℝ) = -((n:ℝ)*2*par.β) by ring]
      ring
    calc
      _ ≤ ((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n := paid
      _ ≤ 2*(((kept.card*sheets*angles:ℕ):ℝ) * (2*(2*T+(box:ℝ)*T)+1)^n) :=
        le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := (registered_band_box_sum ht box kept.card sheets angles np cp).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr funded) (by positivity)).trans
          exactCost.le)
  · simpa only [mul_one] using U.occupiedLetters_bound ord B

#print axioms ReachedGaussianPartition.registered_actual_lattice_price_spatial

set_option maxHeartbeats 110000000 in
/-- The single-letter palette of this very cell, charged directly to the
occupied letters of the old reweighted field before the spectral loss. -/
theorem ReachedGaussianPartition.registered_actual_cell_palette [DecidableEq L]
    (order p sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (nPos : 0<n)
    (same : x = site.exponent)
    {spectral detPrice : Pos}
    (funded : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*par.β)
    (chart : L → M)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    {phase : Letter → M → ℝ} {wave : Letter → ℝ} :
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let tags := registeredCoarseCount n cap M L sheets*angles
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ∀ (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
      (o : L → X) (idx : Cut → Fin n → ℤ),
      (∀ c, (G.partition c : M → ℝ) =
        physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c)) →
      (∀ c, G.palette c = occupiedFeedbackPalette U U U 0 (tsupport (G.partition c))) →
      ∀ c, (tsupport (G.partition c)).Nonempty →
        ((G.palette c).card:ℝ) ≤ (tags:ℝ)*9^n*site.amplitude^(-((n:ℝ)*2*par.β)) := by
  classical
  intro cap tags d prim U b G o idx masks palette c active
  obtain ⟨twelve,coarse,_⟩ := registered_paid_palette_scale site par nPos funded w hw
  have spacing₀ : (step:ℝ) = Real.sqrt site.δ*site.amplitude^par.β := by
    rw [same] at spacing
    exact spacing
  have carry (a : L) : tsupport (site.atlas.part a) ⊆ site.window a :=
    (registered_part_carried site.atlas chart charted a).trans ((covering a).trans interior_subset)
  let room := tsupport (G.partition c)
  let window := (site.chart (G.origin c)).symm ''
    (nativeGridPaletteWindow site o b (G.origin c) (idx c) ∪
      Metric.closedBall (nativeGridCenter (o (G.origin c)) b (idx c)) (materialGridRadius n b))
  have sub : room ⊆ window := by
    intro p hp
    have mem : p ∈ (site.chart (G.origin c)).symm ''
        physicalGridSourceBody site.atlas site.center site.scale o b (G.origin c) (idx c) := by
      rw [physicalGridSourceBody_inverse_image site o b (G.origin c) (idx c),← masks c]
      exact hp
    obtain ⟨z,hz,rfl⟩ := mem
    exact ⟨z,Or.inl ((nativeGridPaletteWindow_spec site o b (G.origin c) (idx c)).2.2 hz),rfl⟩
  have fired : (tsupport
      (physicalGridMask site.atlas site.center site.scale o b (G.origin c) (idx c))).Nonempty := by
    rw [← masks c]
    exact active
  obtain ⟨z,hz⟩ := active
  let rad := (2*((n:ℝ)+1))*(b:ℝ)
  have reach : ∀ p ∈ room, RegisteredMeshPath site rad 3 p z := by
    intro p hp
    have leg : RegisteredMeshLeg site rad p z :=
      registered_harmonic_grid_leg site carry o b (G.origin c) (idx c)
        funded.2.2.2.1 fired p (sub hp) z (sub hz)
    exact ⟨z,leg,z,Or.inl rfl,z,Or.inl rfl,rfl⟩
  have spread := E₀.registered_mesh_spread R par funded w bumps hw wide fine step spacing₀
    (k:=3) (by decide) reach
  have tight (i : ↥E₀.labels) (v : M) (hv : v ∈ room) (hit : v ∈ tsupport (E₀.amplitude R i)) :=
    (spread i v hv hit).2.2.trans_eq
      (registered_site_step_mul_scaled_return par site fine step spacing₀ (cap:ℝ))
  obtain ⟨N,cost,_,letters⟩ := E₀.registered_actual_lattice_price_spatial R order p sheets angles C
    par band small step spacing w within bumps siteSmall sheetBound cut rate value positive early
    admitted atoms raw F grid gain ha right floor angleBound nPos cap (le_trans (by decide : 1≤12) twelve)
    room (fun a => site.chart a z) (fun i v hv hit => (spread i v hv hit).2.2)
    (fun i v hv hit => (tight i v hv hit).trans
      (mul_le_mul_of_nonneg_left coarse (Nat.cast_nonneg _)))
  have eq : G.palette c = U.occupiedLetters room := by
    rw [palette c]
    simp [occupiedFeedbackPalette,room]
  rw [eq]
  exact (Nat.cast_le.mpr letters).trans cost

#print axioms ReachedGaussianPartition.registered_actual_cell_palette

end RegisteredUnionPalette

section RegisteredAngularColumnSupport
open GlobalEmbedding.Upgrade
open scoped Classical NNReal
local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {L : Type*} [Fintype L] [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}

section RegisteredColumnCells
open Metric Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}

/-- Project the actual ticket to its column. Membership in the
angular fibre, even through another copy of the same mark, gives this
exact projection. -/
theorem registered_column_cell_address
    {I Θ : Type*} {D : I → Type*} [∀ i, Fintype (D i)] {slots : ℕ}
    (number : (Σ i : I, D i × Fin slots) ≃ Fin W.weight.count)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (i : I) (l : Fin (Fintype.card (D i))) (point : Fin slots → Θ) (θ : Θ) (q : Cut) :
    let book := fun k : Fin W.weight.count =>
      let u := number.symm k
      (⟨u.1,(Fintype.equivFin (D u.1)) u.2.1⟩ : Σ j : I, Fin (Fintype.card (D j)))
    (∃ a, point a = θ ∧ ∃ p : registeredFineSlotsUsed G, p.val.1 = q ∧
      p.val.2 = number ⟨i,(Fintype.equivFin (D i)).symm l,a⟩) →
    ∃ p : registeredFineSlotsUsed G, p.val.1 = q ∧ book p.val.2 = ⟨i,l⟩ := by
  intro book
  rintro ⟨a,_,p,cell,key⟩
  refine ⟨p,cell,?_⟩
  simp only [book,key,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

#print axioms registered_column_cell_address

/-- A site in the raw support of a changed column has a witness in a
cell with exactly that column address. Repeated marks use the same
column address, even when another angular slot was used in the cell. -/
theorem registered_column_cell_witness
    {I : Type*} (book : Fin W.weight.count → I) (j : I)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (live : Cut → Prop) (o : L) (c : X) (ξ : StrongDual ℝ X)
    (J : ℕ) (err v : Pos) (count : ℝ) :
    let D := {q : Cut // live q}
    ∀ (guard : D → Set X) (U V : D → M → Y),
    (∀ q : D, ∃ p : registeredFineSlotsUsed G, p.val.1 = q.val ∧ book p.val.2 = j) →
    (∀ q : D, (tsupport (G.partition q.val)).Nonempty ∧
      RegisteredFineContribution site o (G.origin q.val)
        (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val)) (materialGridRadius n mesh)
        J err count v c ξ (guard q) (U q) (V q)) →
    ∀ (a : ℝ) (F H : M → Y), F = a • (∑ q, U q) → H = a • (∑ q, V q) →
    ∀ b ∈ tsupport F ∪ tsupport H, ∃ p : registeredFineSlotsUsed G,
      book p.val.2 = j ∧ (tsupport (G.partition p.val.1)).Nonempty ∧
      site.chart (G.origin p.val.1) b ∈ closedBall
        (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1)) (materialGridRadius n mesh) := by
  intro D guard U V address each a F H re im
  let Z := {b : M | ∃ p : registeredFineSlotsUsed G,
    book p.val.2 = j ∧ (tsupport (G.partition p.val.1)).Nonempty ∧
    site.chart (G.origin p.val.1) b ∈ closedBall
      (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1)) (materialGridRadius n mesh)}
  have held (q : D) : tsupport (U q) ∪ tsupport (V q) ⊆ Z := by
    intro b hb
    obtain ⟨p,cell,column⟩ := address q
    obtain ⟨_,_,ku,kv,_,placed,_⟩ := (each q).2
    refine ⟨p,column,?_⟩
    rw [cell]
    exact ⟨(each q).1,(placed.2 b (union_subset ku kv hb)).2⟩
  change tsupport F ∪ tsupport H ⊆ Z
  rw [re,im]
  exact union_subset
    ((tsupport_smul_subset_right (fun _ : M => a) _).trans
      (registered_fine_slot_sum_support U (fun q => subset_union_left.trans (held q))))
    ((tsupport_smul_subset_right (fun _ : M => a) _).trans
      (registered_fine_slot_sum_support V (fun q => subset_union_right.trans (held q))))

#print axioms registered_column_cell_witness

/-- Count the changed columns directly. The image is in sheet and
lattice addresses, so there is no factor for the angular count. -/
theorem registered_column_cell_count
    {I : Type*} [Fintype I] (book : Fin W.weight.count → I)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (tags : ℕ) (loss : ℝ)
    (paid : ∀ c, (tsupport (G.partition c)).Nonempty →
      ((G.palette c).card:ℝ) ≤ (tags:ℝ)*9^n*site.amplitude^(-loss))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun q => (G.origin q,idx q)))
    (b : M) (live : I → Prop)
    (hit : ∀ j, live j → ∃ p : registeredFineSlotsUsed G,
      book p.val.2 = j ∧ (tsupport (G.partition p.val.1)).Nonempty ∧
      site.chart (G.origin p.val.1) b ∈ closedBall
        (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1)) (materialGridRadius n mesh)) :
    ((Finset.univ.filter live).card:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      ((tags:ℝ)*9^n)*site.amplitude^(-loss) := by
  let occupied := Finset.univ.filter fun p : registeredFineSlotsUsed G =>
    (tsupport (G.partition p.val.1)).Nonempty ∧
      site.chart (G.origin p.val.1) b ∈ closedBall
        (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1)) (materialGridRadius n mesh)
  have incl : Finset.univ.filter live ⊆ occupied.image (fun p => book p.val.2) := by
    intro j hj
    obtain ⟨p,eq,hp⟩ := hit j (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,eq⟩
  have size : (Finset.univ.filter live).card ≤ occupied.card :=
    (Finset.card_le_card incl).trans Finset.card_image_le
  refine (show ((Finset.univ.filter live).card:ℝ) ≤ (occupied.card:ℝ) by exact_mod_cast size).trans ?_
  rw [← Finset.card_image_of_injective occupied (registered_fine_slot_entry_injective G)]
  let A := occupied.image (registeredFineSlotEntry G)
  let cells := A.image (mixedGridCell G.labels)
  have single : ∀ a ∈ A, (mixedGridLabel G.labels a).support.card ≤ 1 := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    exact registered_fine_slot_entry_single G p
  have placed : ∀ a ∈ A, mixedGridCell G.labels a ∈ cells :=
    fun _ ha => Finset.mem_image_of_mem _ ha
  have active : ∀ c ∈ cells, (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) b ∈ closedBall (nativeGridCenter (origins (G.origin c)) mesh (idx c))
        (materialGridRadius n mesh) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    rw [(registered_fine_slot_entry_spec G p).1]
    exact (Finset.mem_filter.mp hp).2
  let coord := fun l : L => (fun j => ((mesh:ℝ)⁻¹ • (site.chart l b - origins l)) j)
  have cards : (cells.card:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L) := by
    apply primary_grid_card_of_real_coordinate_bounds cells G.origin idx distinct coord
      (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity)
    intro c hc
    apply primaryGrid_coordinate_bound (origins (G.origin c)) (site.chart (G.origin c) b) mesh (idx c)
    intro j
    have h := (active c hc).2
    rw [mem_closedBall,dist_eq_norm,materialGridRadius,mul_comm (Real.sqrt (n:ℝ)+1)] at h
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (site.chart (G.origin c) b - nativeGridCenter (origins (G.origin c)) mesh (idx c)) j).trans h
  let fee := (tags:ℝ)*9^n*site.amplitude^(-loss)
  have hp := site.positive
  have nn : 0 ≤ fee := by dsimp only [fee]; positivity
  calc
    (A.card:ℝ) ≤ ∑ c ∈ cells, (8:ℝ)*((G.palette c).card:ℝ) := by
      exact_mod_cast G.harmonic_count A cells single placed
    _ ≤ ∑ _c ∈ cells, (8:ℝ)*fee := Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (paid c (active c hc).1) (by norm_num)
    _ = (cells.card:ℝ)*(8*fee) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ registeredClosedMultiplicity n (Fintype.card L)*(8*fee) :=
      mul_le_mul_of_nonneg_right cards (by positivity)
    _ = _ := by unfold fee; ring

#print axioms registered_column_cell_count


/-- Apply the actual atom weight and the old density factor to the very
same cell sum. A repeated angular mark may have a different angular
witness but cannot have a different column address. -/
theorem registered_column_weighted_slot
    {I Θ : Type*} {D : I → Type*} [∀ i, Fintype (D i)] {slots : ℕ}
    (number : (Σ i : I, D i × Fin slots) ≃ Fin W.weight.count)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (i : I) (l : Fin (Fintype.card (D i))) (point : Fin slots → Θ) (θ : Θ)
    (o : L) (c : X) (ξ : StrongDual ℝ X)
    (J : ℕ) (err v : Pos) (count : ℝ) (F H : M → Y) (weight scale : ℝ) :
    let book := fun k : Fin W.weight.count =>
      let u := number.symm k
      (⟨u.1,(Fintype.equivFin (D u.1)) u.2.1⟩ : Σ j : I, Fin (Fintype.card (D j)))
    let live := fun q : Cut =>
      ∃ a, point a = θ ∧ ∃ p : registeredFineSlotsUsed G, p.val.1 = q ∧
        p.val.2 = number ⟨i,(Fintype.equivFin (D i)).symm l,a⟩
    let R := {q : Cut // live q}
    ∀ (guard : R → Set X) (U V : R → M → Y),
      F = ∑ q, U q → H = ∑ q, V q →
      (∀ q : R, (tsupport (G.partition q.val)).Nonempty ∧
        RegisteredFineContribution site o (G.origin q.val)
          (nativeGridCenter (origins (G.origin q.val)) mesh (idx q.val))
          (materialGridRadius n mesh) J err count v c ξ (guard q) (U q) (V q)) →
      ∀ b ∈ tsupport (Real.sqrt weight • (Real.sqrt scale • F)) ∪
          tsupport (Real.sqrt weight • (Real.sqrt scale • H)),
        ∃ p : registeredFineSlotsUsed G, book p.val.2 = ⟨i,l⟩ ∧ (tsupport (G.partition p.val.1)).Nonempty ∧
          site.chart (G.origin p.val.1) b ∈ closedBall
            (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1)) (materialGridRadius n mesh) := by
  intro book live R guard U V re im cells
  have address (q : R) : ∃ p : registeredFineSlotsUsed G, p.val.1 = q.val ∧ book p.val.2 = ⟨i,l⟩ :=
    registered_column_cell_address (site:=site) (phase:=phase) (wave:=wave)
      number G i l point θ q.val q.property
  exact registered_column_cell_witness (site:=site) (phase:=phase) (wave:=wave)
    book ⟨i,l⟩ G origins mesh idx live o c ξ J err v count guard U V address cells
    (Real.sqrt weight * Real.sqrt scale) (Real.sqrt weight • (Real.sqrt scale • F))
    (Real.sqrt weight • (Real.sqrt scale • H)) (by rw [re,smul_smul]) (by rw [im,smul_smul])

#print axioms registered_column_weighted_slot

/-- All data of the entry are fixed before the amplitude and fine mesh. -/
def registeredUnionCoefficient (n charts tags : ℕ) : ℝ :=
  registeredClosedMultiplicity n charts*8*((tags:ℝ)*9^n)

theorem registered_union_coefficient_nonneg (n charts tags : ℕ) :
    0 ≤ registeredUnionCoefficient n charts tags := by
  unfold registeredUnionCoefficient registeredClosedMultiplicity
  positivity

#print axioms registered_union_coefficient_nonneg

def registeredUnionThreshold {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (charts tags : ℕ) : Pos :=
  (registered_union_entry par (registeredUnionCoefficient n charts tags) ((n:ℝ)*2*par.β)
    (registered_union_coefficient_nonneg n charts tags) (registered_spatial_union_loss par)).choose

end RegisteredColumnCells

section RegisteredColumnUnion
variable {h : ℕ} {owner : M → L}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
open Metric Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000000
set_option synthInstance.maxSize 4096
variable {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
  {phase : (ℕ⊕ℕ) → M → ℝ} {wave : (ℕ⊕ℕ) → ℝ}
  {W : MixedPhysicalWeight (ℕ⊕ℕ) n M}

/-- An unchanged sum over the angular fibre need not be localized to
the original Gaussian body. Use its true closed support together with
the old live set and state the extra multiplicity separately. -/
theorem ReachedGaussianPartition.registered_column_union
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (sheets : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (book : Fin W.weight.count → E₀.registeredSheetIndex R step)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (tags : ℕ) (loss : ℝ)
    (paid : ∀ c, (tsupport (G.partition c)).Nonempty →
      ((G.palette c).card:ℝ) ≤ (tags:ℝ)*9^n*site.amplitude^(-loss))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun q => (G.origin q,idx q))) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let A := fun (j : E₀.registeredSheetIndex R step) =>
      (atoms j.1 j.2).positions (nextGrid j.1 j.2)
    let D := fun (j : E₀.registeredSheetIndex R step) (o : L) =>
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
        (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)
    let seen := fun j => ⋃ a, (tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a))
    let Z := fun j => {b | E₀.registeredFeedbackLive R step d par.β b j} ∪ seen j
    (step:ℝ) = (d:ℝ)*site.amplitude^par.β →
    (∀ j a, ∀ b ∈ tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a),
      ∃ u : registeredFineSlotsUsed G, book u.val.2 = j ∧ (tsupport (G.partition u.val.1)).Nonempty ∧
        site.chart (G.origin u.val.1) b ∈ closedBall
          (nativeGridCenter (origins (G.origin u.val.1)) mesh (idx u.val.1)) (materialGridRadius n mesh)) →
    (∀ j, IsClosed (Z j)) ∧
    (∀ j o z, z ∈ (site.chart o).target → (site.chart o).symm z ∉ Z j → D j o z = 0) ∧
    ∀ b, ((Finset.univ.filter (fun j => b ∈ Z j)).card:ℝ) ≤
      (registeredReturnCount n M L sheets:ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(par.β+par.β))+5)^n +
      registeredClosedMultiplicity n (Fintype.card L)*8*
        ((tags:ℝ)*9^n)*site.amplitude^(-loss) := by
  intro d frozen A D seen Z spacing witness
  have closed (j) : IsClosed (Z j) :=
    (E₀.registered_live_closed R step d par.β j).union
      (isClosed_iUnion_of_finite fun a => (isClosed_tsupport ((A j).realPosition a)).union
        (isClosed_tsupport ((A j).imagPosition a)))
  refine ⟨closed,E₀.registered_measured_exterior R order p C step atoms par band admitted nextGrid
    Z closed (fun _ => subset_union_left) (fun j a => (subset_iUnion
      (fun l => tsupport ((A j).realPosition l) ∪ tsupport ((A j).imagPosition l)) a).trans
        subset_union_right),?_⟩
  intro b
  let original := E₀.registeredFeedbackLive R step d par.β b
  let extra := fun j => b ∈ seen j
  have bound := registered_column_cell_count (site:=site) (phase:=phase) (wave:=wave)
    book G tags loss paid origins mesh idx distinct b extra (by
      intro j hj
      obtain ⟨a,hit⟩ := mem_iUnion.mp hj
      exact witness j a b hit)
  have eq : Finset.univ.filter (fun j => b ∈ Z j) =
      (Finset.univ.filter original) ∪ (Finset.univ.filter extra) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Z,mem_union,original,extra,
      mem_setOf_eq]
  rw [eq]
  have old := E₀.registered_feedback_box R par sheets w bumps sheetCap step d spacing b
  refine le_trans ?_ (add_le_add old bound)
  exact_mod_cast Finset.card_union_le (Finset.univ.filter original) (Finset.univ.filter extra)

#print axioms ReachedGaussianPartition.registered_column_union
theorem ReachedGaussianPartition.registered_column_union_paid
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (admitted : ∀ i a, E₀.admitsBand R order par x site.amplitude i a)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (book : Fin W.weight.count → E₀.registeredSheetIndex R step)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cut)
    (tags : ℕ)
    (entered : site.amplitude ≤ (registeredUnionThreshold par (Fintype.card L) tags:ℝ))
    (paid : ∀ c, (tsupport (G.partition c)).Nonempty →
      ((G.palette c).card:ℝ) ≤ (tags:ℝ)*9^n*site.amplitude^(-((n:ℝ)*2*par.β)))
    (origins : L → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (distinct : Function.Injective (fun q => (G.origin q,idx q))) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let A := fun (j : E₀.registeredSheetIndex R step) =>
      (atoms j.1 j.2).positions (nextGrid j.1 j.2)
    let D := fun (j : E₀.registeredSheetIndex R step) (o : L) =>
      (atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
        (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)
    let seen := fun j => ⋃ a, (tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a))
    let Z := fun j => {b | E₀.registeredFeedbackLive R step d par.β b j} ∪ seen j
    (step:ℝ) = (d:ℝ)*site.amplitude^par.β →
    (∀ j a, ∀ b ∈ tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a),
      ∃ u : registeredFineSlotsUsed G, book u.val.2 = j ∧ (tsupport (G.partition u.val.1)).Nonempty ∧
        site.chart (G.origin u.val.1) b ∈ closedBall
          (nativeGridCenter (origins (G.origin u.val.1)) mesh (idx u.val.1)) (materialGridRadius n mesh)) →
    (∀ j, IsClosed (Z j)) ∧
    (∀ size : ℕ, (∀ i : ↥E₀.labels, (R i.val).packet.count ≤ size) →
      ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Z j)).card:ℝ) ≤
        (registeredReturnCount n M L size:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))) ∧
    ∀ (m : ℕ) (fee : ℝ),
      E₀.RegisteredMeasuredColumnsOn R order step d par.β atoms frozen nextGrid Z m fee ↔
      ∀ j (i : ↥E₀.labels), registeredWindowCost m d (E₀.equation R i).domain
        (fun z => integerFeedbackStressRead (E₀.equation R i).stress (D j (owner i.val) z)) ≤
          (d:ℝ)^2*(fee/(site.amplitude^par.β)^2) := by
  intro d frozen A D seen Z spacing witness
  have test (size : ℕ) (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ size) :=
    E₀.registered_column_union R order p C step atoms par band admitted nextGrid size w bumps
      sheetCap book G tags ((n:ℝ)*2*par.β) paid origins mesh idx distinct spacing witness
  let total := ∑ i : ↥E₀.labels, (R i.val).packet.count
  have cap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ total := fun i =>
    Finset.single_le_sum (f:=fun j : ↥E₀.labels => (R j.val).packet.count)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have closed := (test total cap).1
  have outside := (test total cap).2.1
  refine ⟨closed,?_,fun _ _ => ⟨fun h j => (h j).2,fun h j => ⟨outside j,h j⟩⟩⟩
  intro size sheetCap
  let B := registeredUnionCoefficient n (Fintype.card L) tags
  let σ := (n:ℝ)*2*par.β
  have bn := registered_union_coefficient_nonneg n (Fintype.card L) tags
  exact E₀.registered_union_count R par step w bumps Z B σ bn (registered_spatial_union_loss par)
    entered B σ bn le_rfl le_rfl size sheetCap (test size sheetCap).2.2

#print axioms ReachedGaussianPartition.registered_column_union_paid

end RegisteredColumnUnion
end RegisteredAngularColumnSupport

section RegisteredFineUnionFields
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}


section RegisteredFineUnionContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 164000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance registeredWeightedLiveFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredWeightedLiveFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

set_option maxHeartbeats 310000000 in
/-- The old gain defines the precise source W, including all
its angular marks. The same raw sum supplies every changed column
and the entire later family of gains. No injectivity of the marks or
localization to the old Gaussian body is needed. -/
theorem OriginalTerminalTemplates.registered_fine_angular_live [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    {stage dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (grade tags : ℕ) (seed : NativeGridSeedCosts) (request : RegisteredPhysicalQuote)
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {a₀ material : ℕ}
    (budget : RegisteredHermiteBudget ids 7
      (quarticFeedbackBase grade (nativeGridFeedbackDepth n stage) 0+3)
      (2*nativeGridFeedbackDepth n stage+1) par dim pow₀ a₀ material degree) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackBase grade depth 0+3
    let L₀ := 2*depth+1
    ∀ (floor freq : ℝ) (fee solution : Fin (L₀+1) → ℝ)
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms) (positionPrice : ℝ)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (width : site.exponent = blockExponent stage+2*par.β)
    (bought : OriginalTerminalTemplates.registeredFineGridFieldsWith
      (parameter:=parameter) cbk (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
      (pow₀:=pow₀) par floor freq (registeredFineTransitionTolerance atlas geometry J (⟨1,one_pos⟩ : Pos))
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true)
    (order : ℕ) (step : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {slots : ℕ}
    (packets : ∀ _b : Fin 2, ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    {halo : ℝ} (haloNN : 0 ≤ halo),
    let Node := Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots
    let Key := Σ _b : Fin 2, Node
    let center := fun a : Key => physicalLatticeSite (step:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ (old : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
      (u : part.registeredSheetIndex rooms step → ℝ)
      (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
    let fresh := fun i l => (old i l).reweight (fun _ => u ⟨i,l⟩)
    let h₀ := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (h₀^blockExponent stage),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let v : Pos := ⟨Real.sqrt (h₀^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let count := h₀^(-(4*C₀*(par.β+par.η)))
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets 0 ⟨i,index i l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let wave := chargedWaveRegister W.weight.count v later
    ∀ src : Fin W.weight.count → FixedGaussianMaterial site,
    let phase := chargedPhaseRegister src other
    let actual := site.withMaterialPhases phase wave
    let groups := part.chargedGridRoom rooms order step atoms
    let number : Node ≃ Fin W.weight.count :=
      registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
    ∀ cover : MixedPrimaryCover actual W,
    part.ChargedBufferedLayout rooms cover src (part.chargedGridPhaseData rooms order step v atoms) groups →
    (∀ a, groups (number a) = a.1) →
    ∀ {Cut : Type*} [Fintype Cut] [DecidableEq Cut] (G : RegisteredGridSpectrum actual W W W 0 Cut)
      (origins : L → X) (idx : Cut → Fin n → ℤ),
    (∀ q, G.body q = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin q) (idx q)) →
    (∀ q, (G.partition q : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin q) (idx q)) →
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover →
    Function.Injective (fun q => (G.origin q,idx q)) →
    ∀ (degree₀ J₁ : ℕ) (scalar : ℝ) (fees : ℕ → ℝ × ℝ) (M₀ : ℝ≥0)
      (w : Pos), (v:ℝ) ≤ w → (step:ℝ) = (v:ℝ)*h₀^par.β →
    part.PhysicalBumps rooms w →
    (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
    ∀ lower : 0 < floor, 0 ≤ freq →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
    ∀ Kright α : ℝ, 0 < Kright → 0 < α →
    (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
    (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
    (∀ (i : ↥part.labels) a j, j ≤ degree₀ →
      WeightedJetBound (J₁-j) w (part.equation rooms i).domain
        (fun z => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead
          rooms part order j scalar i a z) (fees j).2) →
    let mass : ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee degree₀ 0 fees),
      Real.sqrt_nonneg _⟩
    let N := quarticFeedbackOrder grade depth
    let signal := (2:ℝ)^(N+1) * materialNativeAmplitudePrice atlas geometry (N+1) *
      ((groundParameterMenu n floor freq lower).positionPrice (N+1):ℝ)
    let shape := (registeredReturnTariff N signal freq (Kright/α)).toNNReal
    let reply := { request with mass := mass, intensity := intensity, shape := shape,
      frequency := freq.toNNReal }
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots seed dim pow₀ request.pre mass intensity shape freq.toNNReal)
    let rate := cost.primaryCount.coefficient
    RegisteredFineQuotePaid geometry par grade tags slots dim pow₀ seed reply positionPrice h₀ →
    cover.countRate = rate →
    (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) →
    (∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) → (q:ℝ) ≤ count) →
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    let live := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (q : Cut) =>
      ∃ j : Fin slots, (atoms i l).point j = θ ∧
        ∃ p : Used, p.val.1 = q ∧ p.val.2 = number ⟨i,index i l,j⟩
    let receipt := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (F H : M → Y) =>
      let D := {q : Cut // live i l θ q}
      let loc := index i l
      let a := loc.1
      let c := physicalLatticeSite (step:ℝ) loc.2.val
      let P := (rooms i.val).packet
      let field := P.original a
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
      let o := owner i.val
      let ob := site.chart o
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
      ∃ (guard : D → Set X) (U V : D → M → Y),
        F = ∑ q, U q ∧ H = ∑ q, V q ∧
        ∀ q : D,
          let b := G.origin q.val
          let mask := physicalGridMask site.atlas site.center site.scale origins mesh b (idx q.val)
          let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
          (tsupport (G.partition q.val)).Nonempty ∧
          RegisteredFineContribution site o b
            (nativeGridCenter (origins b) mesh (idx q.val)) (materialGridRadius n mesh)
            J (⟨1,one_pos⟩ : Pos) count v c ξ (guard q) (U q) (V q) ∧
          (rooms i.val).RegisteredFineVisits a θ c v L₀ source (guard q) (U q) (V q) ∧
          guard q ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
          RegisteredFineSharpClock ob (J+registeredFineMoments par) d₀ carrier (U q) (V q) (guard q) (positionPrice*h₀^(-par.η))
    let centre := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
    let jac := ((step:ℝ)/(v:ℝ))^n
    let strength := fun (i : ↥part.labels) l => ((rooms i.val).packet.density (index i l).1:ℝ) *
      max 0 (part.actualStrength rooms order degree₀ scalar i (index i l).1 v (centre i l))
    ∀ (sheets : ℕ) (F₀ : ℕ → ℝ),
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let cap := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let unionTags := registeredCoarseCount n cap M L sheets * slots
    (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ sheets) →
    (∀ i a, part.admitsBand rooms order par x h₀ i a) →
    part.RegisteredMaskedGrid rooms order degree₀ scalar step atoms par band old F₀ →
    ∀ weightL Ksupport : ℝ,
    (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice Ksupport) →
    (∀ (i : ↥part.labels) z, z ∈ (part.equation rooms i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weightL α) →
    ∀ {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice h₀ site.positive →
    (w:ℝ) = 33*h₀^(blockExponent stage/2-blockExponent stage/640)/128 →
    (∀ i : ↥part.labels, 16*(w:ℝ) ≤ part.width i.val) →
    (∀ o, (site.atlas.chart o).toPartialEquiv = extChartAt IM (chart o)) →
    (∀ o, originalCutoffBody site.atlas chart o ⊆ interior (site.window o)) →
    (∀ c, G.palette c = occupiedFeedbackPalette W W W 0 (tsupport (G.partition c))) →
    h₀ ≤ (registeredUnionThreshold par (Fintype.card L) unionTags:ℝ) →
    ∃ raw : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M,
      (∀ i l, ∀ θ ∈ range (atoms i l).point,
        receipt i l θ ((raw i l).realPosition θ) ((raw i l).imagPosition θ)) ∧
      let nextGrid := fun i l => (raw i l).reweight (fun _ => jac*strength i l)
      let frozen := fun i => part.chargedGridPrimary rooms order degree₀ scalar par band i v step
      let A := fun j : part.registeredSheetIndex rooms step =>
        (atoms j.1 j.2).positions (nextGrid j.1 j.2)
      let D := fun (j : part.registeredSheetIndex rooms step) (o : L) =>
        (atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
          (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)
      let seen := fun j => ⋃ a, (tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a))
      let Live := fun j => {b | part.registeredFeedbackLive rooms step v par.β b j} ∪ seen j
      ((∀ j, IsClosed (Live j)) ∧
       (∀ j o z, z ∈ (site.chart o).target → (site.chart o).symm z ∉ Live j → D j o z = 0) ∧
       (∀ size : ℕ, (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ size) →
         ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
           (registeredReturnCount n M L size:ℝ)*(9^n*h₀^(-(blockExponent stage/1024)))) ∧
       ∀ (m : ℕ) (fee₀ : ℝ),
         part.RegisteredMeasuredColumnsOn rooms order step v par.β atoms frozen nextGrid Live m fee₀ ↔
         ∀ j (i : ↥part.labels), registeredWindowCost m v (part.equation rooms i).domain
           (fun z => integerFeedbackStressRead (part.equation rooms i).stress (D j (owner i.val) z)) ≤
             (v:ℝ)^2*(fee₀/(h₀^par.β)^2)) ∧
      ∀ gain : part.registeredSheetIndex rooms step → ℝ, (∀ i, gain i ≤ 2) →
      let base := nextGrid
      let revised := fun i l => (base i l).reweight (fun _ => gain ⟨i,l⟩)
      let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms revised (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      let F : Fin W.weight.count → M → Y := R.weight.realField
      let H : Fin W.weight.count → M → Y := R.weight.imagField
      let layout₁ := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        Fin 1 × Fin (atoms a.1 a.2).count
      let enum : Fin W.weight.count ≃ layout₁ := (Fintype.equivFin layout₁).symm
      let source := fun s => owner (enum s).1.1.val
      let mag := fun s =>
        let i := (enum s).1.1
        let l := (enum s).1.2
        let j := (enum s).2.2
        Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt ((atoms i l).weight j * strength i l))
      let full := J+registeredFineMoments par
      let price := |positionPrice|*h₀^(-par.η)
      let B := registeredClosedMultiplicity n (Fintype.card L)
      (∀ s,
        let i := (enum s).1.1
        let l := (enum s).1.2
        let θ := (atoms i l).point (enum s).2.2
        (0 ≤ mag s ∧ mag s ≤ h₀^((n:ℝ)*par.β/2)*((mass*intensity:ℝ≥0):ℝ) ∧
          mag s ≤ ((mass*intensity:ℝ≥0):ℝ)) ∧
        F s = mag s • (raw i l).realPosition θ ∧ H s = mag s • (raw i l).imagPosition θ) ∧
      (∀ s, ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) ∧
        RegisteredFineWeightedSlot site (F s) (H s) J (⟨1,one_pos⟩ : Pos) count (mag s)) ∧
      (∀ s, |mag s|*B*((slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ≤ count) ∧
      (∀ s, ∀ x ∈ tsupport (F s) ∪ tsupport (H s), Nonempty Used) ∧
      let bill := ((mass*intensity:ℝ≥0):ℝ)*(B*price)
      registeredFineReplace W Finset.univ F H R.weight.realSmooth = R ∧
      RegisteredFineReplacementRows site phase wave W source F H R.weight.realSmooth full v bill ∧
      (∀ x : M, ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
        (slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ∧
      (∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ s, F s) (∑ s, H s) (m+2) (⟨1,one_pos⟩ : Pos)) ∧
      (∃ P : PrimaryFeedbackComponents actual grade 1 1, P.selected = R ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable actual P.selected o).phase) ∧
      ∀ j : Fin 3,
      let k := quarticFeedbackSourceOrder grade depth j
      ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
      let width₁ : Pos := ⟨Real.sqrt (h₀^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ o : L, ∀ z ∈ site.obs o,
      let active := registeredFineReplaceActive Finset.univ F H ((site.chart o).symm z)
      let charge := (active.card:ℝ)*registeredFineObserverFee site k v width₁ bill
      cost.primary.Pays h₀ site.δ (par.β+par.η) 0 charge ∧
        actual.observedVelocityWindow R o k width₁ cost.primary (par.β+par.η) 0 z := by
  classical
  intro depth J L₀ floor freq fee solution radius site owner rooms part positionPrice same
    windows width bought order step arity selected slots packets halo haloNN
    Node Key center zone ratio draw tested old u other later fresh h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    palette distinct degree₀ J₁ scalar fees M₀ w within spacing bumps cut lower high early
    Kright α kpos hα lawBound sheetMass density mass intensity N signal shape reply cost rate
    entryQuote amount loss ticket Used live receipt centre jac strength
    sheets F₀ x band cap unionTags sheetBound admitted masked weightL Ksupport right floorBound
    spectral detPrice funded hw wide charted covering alphabet enteredUnion
  obtain ⟨raw,paid,table⟩ :=
    OriginalTerminalTemplates.registered_fine_angular_primary
      (parameter:=parameter) (cbk:=cbk) (dim:=dim) (degree:=degree) (pow₀:=pow₀)
      (site:=site) (owner:=owner) (radius:=radius)
      geometry par grade tags seed request budget floor freq fee solution
      rooms part positionPrice same windows width bought order step arity selected packets haloNN
      tested fresh other later src cover layout read G origins idx body masks palette distinct
      degree₀ J₁ scalar fees M₀ w within spacing bumps cut lower high early Kright α kpos hα
      lawBound sheetMass density entryQuote amount loss ticket
  refine ⟨raw,paid,?_⟩
  intro nextGrid frozen A D seen Live
  refine ⟨?_,table⟩
  have singleCell : ∀ c, (tsupport (G.partition c)).Nonempty →
      ((G.palette c).card:ℝ) ≤ (unionTags:ℝ)*9^n*h₀^(-((n:ℝ)*2*par.β)) :=
    part.registered_actual_cell_palette rooms order degree₀ sheets slots scalar par band
      site.small step spacing w within bumps site.smallScale sheetBound cut floor freq lower
      early admitted atoms old F₀ masked u (weight:=weightL) (K:=Ksupport) hα right floorBound
      (fun _ _ => le_rfl) pos width.symm funded hw wide width chart charted covering
      (Cut:=Cut) (phase:=phase) (wave:=wave) G origins idx masks alphabet
  let book := fun k : Fin W.weight.count =>
    let y := number.symm k
    (⟨y.1,Fintype.equivFin (part.chargedGridIndex rooms y.1 step) y.2.1⟩ :
      part.registeredSheetIndex rooms step)
  have witness : ∀ j a, ∀ b ∈ tsupport ((A j).realPosition a) ∪ tsupport ((A j).imagPosition a),
      ∃ p : Used, book p.val.2 = j ∧ (tsupport (G.partition p.val.1)).Nonempty ∧
        site.chart (G.origin p.val.1) b ∈ closedBall
          (nativeGridCenter (origins (G.origin p.val.1)) mesh (idx p.val.1))
          (materialGridRadius n mesh) := by
    rintro ⟨i,l⟩ a
    let mark := (atoms i l).point a
    obtain ⟨guard,U,V,re,im,cells⟩ := paid i l mark ⟨a,rfl⟩
    let loc := index i l
    let c := centre i l
    let P := (rooms i.val).packet
    let field := P.original loc.1
    let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key loc.1 mark).val)
    exact registered_column_weighted_slot
      (site:=site) (phase:=phase) (wave:=wave) (W:=W)
      (I:=↥part.labels) (D:=fun t => part.chargedGridIndex rooms t step)
      (slots:=slots) (Θ:=(rooms i.val).packet.commonBody)
      number G origins mesh idx i l (atoms i l).point mark (owner i.val) c ξ
      J ⟨1,one_pos⟩ v count ((raw i l).realPosition mark) ((raw i l).imagPosition mark)
      ((atoms i l).weight a) (jac*strength i l) guard U V re im
      (fun q => ⟨(cells q).1,(cells q).2.1⟩)
  obtain ⟨closed,counted,tests⟩ := part.registered_column_union_paid rooms
    (site:=site) (phase:=phase) (wave:=wave) (W:=W) order degree₀ scalar step atoms
    par band admitted nextGrid w bumps book G unionTags enteredUnion singleCell origins mesh idx
    distinct spacing witness
  have outside : ∀ j o z, z ∈ (site.chart o).target →
      (site.chart o).symm z ∉ Live j → D j o z = 0 :=
    part.registered_measured_exterior rooms order degree₀ scalar step atoms par band admitted nextGrid
      Live closed (fun _ => subset_union_left) (fun j a => (subset_iUnion
        (fun l => tsupport ((A j).realPosition l) ∪ tsupport ((A j).imagPosition l)) a).trans
          subset_union_right)
  exact ⟨closed,outside,counted,tests⟩

#print axioms OriginalTerminalTemplates.registered_fine_angular_live

end RegisteredFineUnionContributions
end RegisteredFineUnionFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
