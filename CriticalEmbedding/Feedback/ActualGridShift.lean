import CriticalEmbedding.Feedback.ActualLiveColumns

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section RegisteredIntegralDepth
open Metric Installation.NativeAccelerationJets
open Filter
section RegisteredCombinedReturn
open Metric Filter Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms

section RegisteredShiftSlots

set_option maxHeartbeats 12000000 in
/-- With mark, center and chart fixed, the prescribed gauge field
depends on the old material only through its cutoff. This comparison
uses both physical positions, so it applies to every observer. -/
theorem ReachedGaussianPartition.registered_shift_fixed_pair
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (d : Pos) (θ : (R i.val).packet.commonBody)
    (T U P V : FixedGaussianMaterial site)
    (first : E₀.RegisteredActualStrain R order i a z d θ T U)
    (second : E₀.RegisteredActualStrain R order i a z d θ P V)
    (same : T.source = P.source) (cut : T.cutoff = P.cutoff) :
    U.onManifold U.nativeReal = V.onManifold V.nativeReal ∧
      U.onManifold U.nativeImag = V.onManifold V.nativeImag := by
  obtain ⟨us,_,_,_,_,_,re₁,im₁,_⟩ := first
  obtain ⟨vs,_,_,_,_,_,re₂,im₂,_⟩ := second
  have src : U.source = V.source := us.trans (same.trans vs.symm)
  have re : U.nativeReal = V.nativeReal := by rw [re₁,re₂,cut]
  have im : U.nativeImag = V.nativeImag := by rw [im₁,im₂,cut]
  constructor <;> simp only [FixedGaussianMaterial.onManifold,FixedGaussianMaterial.chart,src,re,im]

#print axioms ReachedGaussianPartition.registered_shift_fixed_pair

set_option maxHeartbeats 18000000 in
/-- A second masked grid on the identical angular table cannot change
any sampled slot. The two displayed price functions can be unrelated. -/
theorem ReachedGaussianPartition.registered_shift_masked_slot
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {left right : ℕ → ℝ}
    (hf : E₀.RegisteredMaskedGrid R order p C step atoms par band F left)
    (hg : E₀.RegisteredMaskedGrid R order p C step atoms par band G right)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count) :
    let old := (atoms i l).positions (F i l)
    let fresh := (atoms i l).positions (G i l)
    old.realPosition j = fresh.realPosition j ∧ old.imagPosition j = fresh.imagPosition j := by
  intro old fresh
  obtain ⟨T,U,tc,_,first,fx⟩ := hf i l
  obtain ⟨P,V,pc,_,second,gx⟩ := hg i l
  obtain ⟨_,_,ts,_,_,_,_,ur,ui,_⟩ := first j
  obtain ⟨_,_,ps,_,_,_,_,vr,vi,_⟩ := second j
  have same := E₀.registered_shift_fixed_pair R order i _ _ _ ((atoms i l).point j)
    (T j) (U j) (P j) (V j) (fx j) (gx j) (ts.trans ps.symm) ((tc j).trans (pc j).symm)
  dsimp only [old,fresh]
  exact ⟨by rw [ur,vr,same.1],by rw [ui,vi,same.2]⟩

#print axioms ReachedGaussianPartition.registered_shift_masked_slot

set_option maxHeartbeats 22000000 in
/-- Under the two original masked-grid predicates the complete physical
difference vanishes identically, at both q and last and at all widths. -/
theorem ReachedGaussianPartition.registered_shift_masked_zero
    (order p : ℕ) (C : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {left right : ℕ → ℝ}
    (hf : E₀.RegisteredMaskedGrid R order p C step atoms par band F left)
    (hg : E₀.RegisteredMaskedGrid R order p C step atoms par band G right)
    (u : E₀.registeredSheetIndex R step → ℝ) (i : ↥E₀.labels) :
    let field := E₀.registeredShiftRead R order step atoms F G u i
    field = 0 ∧ ∀ (m : ℕ) (v : Pos) (Z : Set X), registeredWindowCost m v Z field = 0 := by
  intro field
  have eq : field = 0 := by
    funext y
    let e := site.chart (owner i.val)
    have diag (j : E₀.registeredSheetIndex R step) :
        (atoms j.1 j.2).diagonal (F j.1 j.2) e y =
          (atoms j.1 j.2).diagonal (G j.1 j.2) e y := by
      unfold OriginalAngularAtoms.diagonal
      apply Finset.sum_congr rfl
      intro l _
      obtain ⟨re,im⟩ := E₀.registered_shift_masked_slot R order p C step atoms par band
        F G hf hg j.1 j.2 l
      unfold GlobalSamplingPrimary.chartMean
      rw [re,im]
    change integerFeedbackStressRead (E₀.equation R i).stress
      (∑ j : E₀.registeredSheetIndex R step, u j •
        ((atoms j.1 j.2).diagonal (F j.1 j.2) e y -
         (atoms j.1 j.2).diagonal (G j.1 j.2) e y)) = 0
    simp only [diag,sub_self,smul_zero,Finset.sum_const_zero,map_zero]
  refine ⟨eq,?_⟩
  intro m v Z
  refine le_antisymm ?_ (registered_window_cost_nonneg _ _ _ _)
  rw [eq]
  have free : ForcingJet m v univ Z (0 : X → StrongDual ℝ S) 0 := ForcingJet.zero
  unfold registeredWindowCost
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro t ht
  rcases ht with rfl | ⟨k,hk,z,hz,rfl⟩
  · exact le_rfl
  exact free.budget.2.2 k hk z hz

#print axioms ReachedGaussianPartition.registered_shift_masked_zero

set_option maxHeartbeats 23000000 in
/-- The index is the actual flat index of originalSiteLatticeWeight,
including its singleton site coordinate. The two old-gain schedules use
the same index before any further retuning of the gains. -/
theorem ReachedGaussianPartition.registered_shift_flat_slots
    (order : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (nn : ∀ j, 0 ≤ u j)
    (i : ↥E₀.labels) :
    let Family := ∀ j : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R j step)) →
      GlobalSamplingPrimary ((R j.val).packet.commonBody) n M
    let flat := fun U : Family => originalSiteLatticeWeight atoms
      (fun j l => (U j l).reweight (fun _ => u ⟨j,l⟩)) (fun _ => (d:ℝ)^2)
    let e := site.chart (owner i.val)
    let pair := fun (W : QuarticWeight n M) (l : Fin W.count) =>
      chartTensorField e (physicalHermitianMeanTensor (W.realField l) (W.imagField l)).val
    E₀.registeredShiftRead R order step atoms F G u i = fun y =>
      integerFeedbackStressRead (E₀.equation R i).stress
        (∑ l : Fin (flat F).count, (pair (flat F) l y - pair (flat G) l y)) := by
  intro Family flat e pair
  funext y
  let I₀ := E₀.registeredSheetIndex R step
  let layout := Σ j : I₀, Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin layout).symm
  have sum (U : Family) :
      (∑ l : Fin (flat F).count, pair (flat U) l y) =
        ∑ j : I₀, u j • (atoms j.1 j.2).diagonal (U j.1 j.2) e y := by
    let pos := fun j : I₀ => (atoms j.1 j.2).positions
      ((U j.1 j.2).reweight (fun _ => u j))
    let value := fun l : layout => (pos l.1).chartMean e l.2.2 y
    change (∑ l : Fin (Fintype.card layout), value (enum l)) = _
    rw [enum.sum_comp,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type,Fin.sum_univ_one]
    exact (atoms j.1 j.2).registered_gain (U j.1 j.2) (u j) (nn j) e y
  rw [Finset.sum_sub_distrib,sum F,sum G,← Finset.sum_sub_distrib]
  change integerFeedbackStressRead (E₀.equation R i).stress (∑ j : I₀, u j •
    ((atoms j.1 j.2).diagonal (F j.1 j.2) e y - (atoms j.1 j.2).diagonal (G j.1 j.2) e y)) = _
  simp only [smul_sub]

#print axioms ReachedGaussianPartition.registered_shift_flat_slots

end RegisteredShiftSlots

section RegisteredShiftOrder

/-- One fine-width receipt prices the two observer orders simultaneously.
The last derivatives lose last powers of the mesh ratio. The q derivatives
lose only q powers, leaving all last powers for the gain estimate. -/
theorem registered_shift_two_orders {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X → V) (O : Set X) (d v : Pos) (q last : ℕ) (fit : q ≤ last)
    {τ η input cost κ : ℝ} (tp : 0 < τ) (toOne : τ ≤ 1) (fine : (d:ℝ) = (v:ℝ)*τ)
    (ep : 0 < η) (nn : 0 ≤ cost) (kn : 0 ≤ κ) (half : κ ≤ 1/2)
    (reserve : 8*η*cost*κ ≤ input)
    (raw : WeightedJetBound last d O f (τ^(last+q)*κ)) :
    let wide := ((v:ℝ)/(d:ℝ))^last
    let factor := 8*η*wide*cost
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (input/factor)
    WeightedJetBound q v O f target ∧ WeightedJetBound last v O f (1/2) := by
  intro wide factor target
  let cap := (v:ℝ)/(d:ℝ)
  have one : 1 ≤ cap := (one_le_div d.property).mpr
    (fine.le.trans (mul_le_of_le_one_right v.property.le toOne))
  have eq : (v:ℝ) ≤ cap*(d:ℝ) := (div_mul_cancel₀ _ d.property.ne').symm.le
  have cancel (k : ℕ) : cap^k*τ^k = 1 := by
    have vpos := v.property.ne'
    have norm : cap*τ = 1 := by
      dsimp only [cap]
      rw [fine]
      field_simp [tp.ne',vpos] <;> ring
    rw [← mul_pow,norm,one_pow]
  have widen (k : ℕ) (hk : k ≤ last) :
      WeightedJetBound k v O f (cap^k*(τ^(last+q)*κ)) :=
    weighted_jet_scale_comparison f O d v k
      ⟨raw.1,fun j hj => raw.2 j (hj.trans hk)⟩ one eq
  have small (k : ℕ) : τ^k*κ ≤ 1/2 :=
    (mul_le_of_le_one_left kn (pow_le_one₀ tp.le toOne)).trans half
  have head : cap^q*(τ^(last+q)*κ) = τ^last*κ := by
    rw [Nat.add_comm last q,pow_add,← mul_assoc,← mul_assoc,cancel,one_mul]
  have tail : cap^last*(τ^(last+q)*κ) = τ^q*κ := by
    rw [pow_add,← mul_assoc,← mul_assoc,cancel,one_mul]
  have price : τ^last*κ ≤ target := by
    dsimp only [target]
    split
    · exact small last
    next hz =>
      have fp : 0 < factor := lt_of_le_of_ne
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ep.le)
          (pow_nonneg (zero_le_one.trans one) _)) nn) (Ne.symm hz)
      refine le_min (small last) ((le_div_iff₀ fp).mpr ?_)
      calc
        _ = (cap^last*τ^last)*(8*η*cost*κ) := by
          change τ^last*κ*(8*η*cap^last*cost) = _
          ring
        _ ≤ input := by rw [cancel,one_mul]; exact reserve
  have low := widen q fit
  have high := widen last le_rfl
  rw [head] at low
  rw [tail] at high
  exact ⟨⟨low.1.trans price, fun j hj z hz => (low.2 j hj z hz).trans price⟩,
    ⟨high.1.trans (small q),fun j hj z hz => (high.2 j hj z hz).trans (small q)⟩⟩

#print axioms registered_shift_two_orders

set_option maxHeartbeats 22000000 in
/-- Here d is the actual fine packet width, v the coarser mesh width.
The single checked scalar is the jet of a signed Gram sum on the open
receiver room before division by d². Both widths use the same fields. -/
theorem ReachedGaussianPartition.registered_shift_hbeta
    (order : ℕ) (step d v : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (i : ↥E₀.labels)
    (q last : ℕ) (fit : q ≤ last) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (fine : (d:ℝ) = (v:ℝ)*site.amplitude^par.β)
    (input cost κ : ℝ) (nn : 0 ≤ cost) (kn : 0 ≤ κ) (half : κ ≤ 1/2) :
    let τ := site.amplitude^par.β
    let η := site.amplitude^(blockExponent stage/2)
    let wide := ((v:ℝ)/(d:ℝ))^last
    let factor := 8*η*wide*cost
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (input/factor)
    let O := (E₀.equation R i).domain
    let field := E₀.registeredShiftRead R order step atoms F G u i
    8*η*cost*κ ≤ input →
    registeredWindowCost last d O field ≤ (d:ℝ)^2 * (τ^(last+q)*κ) →
    registeredWindowCost q v O field ≤ (d:ℝ)^2*target ∧
      registeredWindowCost last v O field ≤ (d:ℝ)^2*(1/2) := by
  intro τ η wide factor target O field reserve small
  have paid := (E₀.registered_shift_read_iff R order step d d atoms F G u i last
    (τ^(last+q)*κ)).mp small
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have toOne : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have ep : 0 < η := Real.rpow_pos_of_pos site.positive _
  have both := registered_shift_two_orders _ O d v q last fit tp toOne fine ep nn kn half reserve paid
  exact ⟨(E₀.registered_shift_read_iff R order step d v atoms F G u i q target).mpr both.1,
    (E₀.registered_shift_read_iff R order step d v atoms F G u i last (1/2)).mpr both.2⟩

#print axioms ReachedGaussianPartition.registered_shift_hbeta

end RegisteredShiftOrder

section RegisteredShiftRepresentatives

set_option maxHeartbeats 6000000 in
/-- Cancel the common physical Gram before any read. The increments
are the actual differences of the two real and imaginary positions.
All four remaining terms carry at least one of these increments. -/
theorem registered_shift_slot_remainder
    (P Q U V : M → Y)
    (sp : ContMDiff IM 𝓘(ℝ,Y) ∞ P) (sq : ContMDiff IM 𝓘(ℝ,Y) ∞ Q)
    (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ V) :
    (physicalHermitianMeanTensor P Q).val - (physicalHermitianMeanTensor U V).val =
      (-1/2 : ℝ) •
        (metricCrossTerm (I:=IM) P (U-P) + inducedMetric (I:=IM) (U-P) +
         metricCrossTerm (I:=IM) Q (V-Q) + inducedMetric (I:=IM) (V-Q)) := by
  have expand (A B : M → Y) (sa : ContMDiff IM 𝓘(ℝ,Y) ∞ A) (sb : ContMDiff IM 𝓘(ℝ,Y) ∞ B) :
      inducedMetric (I:=IM) B = inducedMetric (I:=IM) A +
        metricCrossTerm (I:=IM) A (B-A) + inducedMetric (I:=IM) (B-A) := by
    funext x
    have eq : inducedMetric (I:=IM) (A+(B-A)) x =
        inducedMetric (I:=IM) A x + metricCrossTerm (I:=IM) A (B-A) x +
          inducedMetric (I:=IM) (B-A) x :=
      GlobalEmbedding.Offline.inducedMetric_add A (B-A) sa (sb.sub sa) x
    rw [add_comm A (B-A),sub_add_cancel] at eq
    exact eq
  change (1/2:ℝ) • (inducedMetric (I:=IM) P + inducedMetric (I:=IM) Q) -
    (1/2:ℝ) • (inducedMetric (I:=IM) U + inducedMetric (I:=IM) V) = _
  rw [expand P U sp su,expand Q V sq sv]
  module

#print axioms registered_shift_slot_remainder

set_option maxHeartbeats 8000000 in
/-- Repeated marks are possible. A pair of fields on the actual slots
can be represented on the old rule exactly when fields divided by both
positive square roots agree on each fibre. The construction works for
the empty angular rule as well. -/
theorem OriginalAngularAtoms.registered_shift_lift {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (u : ℝ) (hu : 0 < u)
    (P H : Fin Q.count → M → Y)
    (sp : ∀ j, ContMDiff IM 𝓘(ℝ,Y) ∞ (P j))
    (sh : ∀ j, ContMDiff IM 𝓘(ℝ,Y) ∞ (H j)) :
    let mass := fun j => Real.sqrt (Q.weight j) * Real.sqrt u
    let agrees := fun A : Fin Q.count → M → Y => ∀ j k, Q.point j = Q.point k →
      (mass j)⁻¹ • A j = (mass k)⁻¹ • A k
    (∃ G : GlobalSamplingPrimary Θ n M,
      let actual := Q.positions (G.reweight (fun _ => u))
      (∀ j, actual.realPosition j = P j) ∧ (∀ j, actual.imagPosition j = H j)) ↔
      agrees P ∧ agrees H := by
  classical
  intro mass agrees
  have pos (j) : 0 < mass j :=
    mul_pos (Real.sqrt_pos.mpr (Q.positive j)) (Real.sqrt_pos.mpr hu)
  have onlyIf (A : Fin Q.count → M → Y) (V : Θ → M → Y)
      (eq : ∀ j, Real.sqrt (Q.weight j) • (Real.sqrt u • V (Q.point j)) = A j) :
      agrees A := by
    have cancel (j) : (mass j)⁻¹ • A j = V (Q.point j) := by
      rw [← eq j,smul_smul (Real.sqrt (Q.weight j)) (Real.sqrt u)]
      exact inv_smul_smul₀ (pos j).ne' _
    intro j k e
    rw [cancel j,cancel k,e]
  constructor
  · rintro ⟨G,re,im⟩
    exact ⟨onlyIf P G.realPosition re,onlyIf H G.imagPosition im⟩
  rintro ⟨re,im⟩
  have lift (A : Fin Q.count → M → Y) (s : ∀ j, ContMDiff IM 𝓘(ℝ,Y) ∞ (A j))
      (eq : agrees A) :
      ∃ V : Θ → M → Y, (∀ θ, ContMDiff IM 𝓘(ℝ,Y) ∞ (V θ)) ∧
        ∀ j, Real.sqrt (Q.weight j) • (Real.sqrt u • V (Q.point j)) = A j := by
    let V := fun θ => if h : ∃ j, Q.point j = θ then
      (mass h.choose)⁻¹ • A h.choose else 0
    refine ⟨V,?_,?_⟩
    · intro θ
      dsimp only [V]
      split
      next h =>
        exact (show ContDiff ℝ ∞ (fun x : Y => (mass h.choose)⁻¹ • x) from
          contDiff_id.const_smul _).contMDiff.comp (s h.choose)
      exact contMDiff_const
    intro j
    have hit : ∃ k, Q.point k = Q.point j := ⟨j,rfl⟩
    dsimp only [V]
    rw [dif_pos hit,eq hit.choose j hit.choose_spec,
      smul_smul (Real.sqrt (Q.weight j)) (Real.sqrt u)]
    exact smul_inv_smul₀ (pos j).ne' _
  obtain ⟨A,sa,pa⟩ := lift P sp re
  obtain ⟨B,sb,pb⟩ := lift H sh im
  exact ⟨⟨A,B,sa,sb⟩,pa,pb⟩

#print axioms OriginalAngularAtoms.registered_shift_lift

end RegisteredShiftRepresentatives

section RegisteredPaidShift

set_option maxHeartbeats 15000000 in
/-- The two remaining measured Gram tests on the installed grid. A
window proof may be supplied directly by the same reserved election. -/
abbrev ReachedGaussianPartition.RegisteredPaidShiftWindow
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (last : ℕ) (v : Pos) (signal : ℕ → ℝ) (value right mass entry total : ℝ) : Prop :=
    ∀ window : E₀.RegisteredReplacementWindow R order step atoms prim p q C par band
      (site.amplitude^(blockExponent stage/2)) u,
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let τ := h₁^par.β
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := fun k => registeredGaugeNodePrice k 1 (signal (k+1)) value right
    let column := fun k => ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k))
    let wide := ((v:ℝ)/d)^last
    let factor := 8*η*wide*column last
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (column q/factor)
    ∀ nextGrid : Family,
    (E₀.RegisteredMaskedGrid R order p C step atoms par band nextGrid F ∨
      (E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid q (column q) ∧
       E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid last (column last)) ∨
      (∃ Live : I₀ → Set M, (∀ j, IsClosed (Live j)) ∧
        (∀ size : ℕ, (∀ i : ↥E₀.labels, (R i.val).packet.count ≤ size) →
          ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
            (registeredReturnCount n M L size:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))) ∧
        E₀.RegisteredMeasuredColumnsOn R order step width par.β atoms frozen nextGrid Live q (column q) ∧
        E₀.RegisteredMeasuredColumnsOn R order step width par.β atoms frozen nextGrid Live last (column last))) →
    let Δ := response prim nextGrid
    let physical := E₀.registeredShiftRead R order step atoms prim nextGrid u
    (((∀ i, registeredWindowCost q v (O i) (physical i) ≤ a*target) ∧
      (∀ i, registeredWindowCost last v (O i) (physical i) ≤ a*(1/2))) ∨
      (q ≤ last ∧ ∀ i, registeredWindowCost last width (O i) (physical i) ≤
        a * (τ^(last+q) * min (1/2) (column q/(1+8*η*column last))))) →
    let new := response frozen nextGrid
    let balanced := fun fresh : I₀ → ℝ => ∀ i, fresh i*B i = B i - ∑ j, fresh j*new i j
    let result := fun fresh : I₀ → ℝ =>
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total
    (∀ i, ∑ j, |new i j| ≤ η*B i) ∧
    (∃ fresh : I₀ → ℝ, (∀ i, 0 < fresh i) ∧ (∀ i, fresh i ≤ 2) ∧
      (∀ i, |fresh i-1| ≤ η/(1-η)) ∧ balanced fresh ∧ result fresh ∧
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      let W := fun m => T.registeredWeightedStage R E₀ order d m
      ∃ P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j i, tsupport (P j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j, E₀.PlacedMaterialGerms R order 1 0
          (T.registeredSignedStage R E₀ order j.val).tensorField (P j)) ∧
        let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
          registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j)))
        let applied := fun i l => (nextGrid i l).reweight (fun _ => fresh ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms applied).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
            (registeredSignedMeanScale a normal).field)
          let residual := fun z => a • ∑ m : Fin (q+1), ∑ i : ↥E₀.labels,
            (W m.val).registeredOwnerDifference R E₀ order p (q-m.val) C par band step i (atoms i) ob z
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
    ∀ (γ : ℝ) (small : η+γ < 1/2) (rows : ∀ i, ∑ j, |Δ i j| ≤ γ*B i),
    let purchase := (window nextGrid).2.2 γ small rows
    let fresh := purchase.2.choose
    let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
    ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total

#print axioms ReachedGaussianPartition.RegisteredPaidShiftWindow

set_option maxHeartbeats 130000000 in
/-- Use the threshold of the original table once, at its actual q-grade
input. The old aggregate has the reserved three quarters. The two
physical tests involve the same change in measured diagonal Grams,
with the old weights. The new absolute row and the signed response are
both deduced. The last clause also covers a separately purchased window. -/
theorem ReachedGaussianPartition.registered_paid_shift
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (window : E₀.RegisteredReplacementWindow R order step atoms prim p q C par band
      (site.amplitude^(blockExponent stage/2)) u)
    (last count : ℕ) (w v : Pos) (within : (v:ℝ) ≤ w)
    (baseEq : (v:ℝ) = Real.sqrt (site.amplitude^blockExponent stage))
    (bumps : E₀.PhysicalBumps R w)
    (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (rate value mass joint bound margin slow : ℝ)
    (rp : 0 < rate) (mp : 1 ≤ mass) (mg : 0 < margin) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (right entry total : ℝ) :
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let h₁ := site.amplitude
    let η := h₁^(blockExponent stage/2)
    let τ := h₁^par.β
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let signal := registeredNodeSignalPrice site rate value rp
    let F := fun k => registeredGaugeNodePrice k τ (signal (k+1)) value right
    let unitPrice := fun k => registeredGaugeNodePrice k 1 (signal (k+1)) value right
    let column := fun k => ‖integerFeedbackStressRead tensor‖ * (mass *
      (mass * |entry| * unitPrice k * registeredNodeObserverPrice site k))
    let A := fun k => registeredNodeTransition site k
    let ampFee := fun k => materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count bound margin mg k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value rp
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let hist := materialFeedbackPrice (column q) mass reader sheet tensorFee 0 q
    let K := ∑ m : Fin (q+1), |sheet (q-m.val)*max ‖(0:ℝ)‖ (hist m.val)|
    let countPrice := (registeredReturnCount n M L count:ℝ)*9^n
    let cn : 0 ≤ countPrice := by dsimp only [countPrice]; positivity
    let kn : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let columnNN : ∀ k, 0 ≤ column k := fun k =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (zero_le_one.trans mp)
        (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans mp) (abs_nonneg _))
          (registeredGaugeNodePrice_nonneg _ _ _ _ _)) (registered_node_observer_nonneg site k)))
    let wide := ((v:ℝ)/d)^last
    let factor := 8*η*wide*column last
    let target := if factor = 0 then (1/2:ℝ) else min (1/2) (column q/factor)
    let prior := E₀.registeredAggregateTarget R (seed frozen prim) u
    (step:ℝ) = d*τ → d = (v:ℝ)*τ →
    h₁ ≤ ((registered_tail_threshold stage last par.β countPrice K (column last)
      cn kn (columnNN last)).choose:ℝ) →
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ bound) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ l : Fin (m₀ i), ∀ y : X, ‖y‖ = 1 →
      let z₀ := (R i.val).packet.templateRaw (slots i) z l
      ∃ t, margin ≤ inner ℝ (z₀.2.1 (z₀.1 t)) y) →
    (∀ i, WeightedJetBound q w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) Z, Z ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice q w Z joint) →
    (∀ i, 1/2 ≤ B i ∧ |B i| ≤ entry) →
    (∀ i, u i*B i = B i - ∑ j, u j*response frozen prim i j) →
    (∀ i, WeightedJetBound last v (O i) (prior.chartRead i) (total-3/4)) →
    ∀ nextGrid : Family,
    (E₀.RegisteredMaskedGrid R order p C step atoms par band nextGrid F ∨
      (E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid q (column q) ∧
       E₀.RegisteredMeasuredColumns R order step width par.β atoms frozen nextGrid last (column last)) ∨
      (∃ Live : I₀ → Set M, (∀ j, IsClosed (Live j)) ∧
        (∀ size : ℕ, (∀ i : ↥E₀.labels, (R i.val).packet.count ≤ size) →
          ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
            (registeredReturnCount n M L size:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))) ∧
        E₀.RegisteredMeasuredColumnsOn R order step width par.β atoms frozen nextGrid Live q (column q) ∧
        E₀.RegisteredMeasuredColumnsOn R order step width par.β atoms frozen nextGrid Live last (column last))) →
    let Δ := response prim nextGrid
    let physical := E₀.registeredShiftRead R order step atoms prim nextGrid u
    (((∀ i, registeredWindowCost q v (O i) (physical i) ≤ a*target) ∧
      (∀ i, registeredWindowCost last v (O i) (physical i) ≤ a*(1/2))) ∨
      (q ≤ last ∧ ∀ i, registeredWindowCost last width (O i) (physical i) ≤
        a * (τ^(last+q) * min (1/2) (column q/(1+8*η*column last))))) →
    let new := response frozen nextGrid
    let balanced := fun fresh : I₀ → ℝ => ∀ i, fresh i*B i = B i - ∑ j, fresh j*new i j
    let result := fun fresh : I₀ → ℝ =>
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total
    (∀ i, ∑ j, |new i j| ≤ η*B i) ∧
    (∃ fresh : I₀ → ℝ, (∀ i, 0 < fresh i) ∧ (∀ i, fresh i ≤ 2) ∧
      (∀ i, |fresh i-1| ≤ η/(1-η)) ∧ balanced fresh ∧ result fresh ∧
      let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
      let W := fun m => T.registeredWeightedStage R E₀ order d m
      ∃ P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j i, tsupport (P j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j, E₀.PlacedMaterialGerms R order 1 0
          (T.registeredSignedStage R E₀ order j.val).tensorField (P j)) ∧
        let normal := finiteNormalMean Finset.univ (fun j : Fin (q+1) =>
          registeredSignedMeanScale (d^j.val) (finiteNormalMean Finset.univ (P j)))
        let applied := fun i l => (nextGrid i l).reweight (fun _ => fresh ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms applied).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
            (registeredSignedMeanScale a normal).field)
          let residual := fun z => a • ∑ m : Fin (q+1), ∑ i : ↥E₀.labels,
            (W m.val).registeredOwnerDifference R E₀ order p (q-m.val) C par band step i (atoms i) ob z
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
    ∀ (γ : ℝ) (small : η+γ < 1/2) (rows : ∀ i, ∑ j, |Δ i j| ≤ γ*B i),
    let purchase := (window nextGrid).2.2 γ small rows
    let fresh := purchase.2.choose
    let T := E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh
    ∀ i, WeightedJetBound last v (O i) (T.chartRead i) total := by
  classical
  intro width d a frozen I₀ loc c B Family seed Hⱼ density response h₁ η τ O
    signal F unitPrice column A ampFee sheet tensorFee reader hist K countPrice cn kn columnNN
    wide factor target prior spacing fine entered law masses full «hull» ordinary gaussian
    bounds solve tight nextGrid masked Δ physical measured new balanced result
  have hp : 0 < h₁ := site.positive
  have tp : 0 < τ := Real.rpow_pos_of_pos hp _
  have dp : 0 < d := width.property
  have wp : 0 < wide := pow_pos (div_pos v.property dp) _
  have narrow : d ≤ v := by
    rw [fine]
    exact mul_le_of_le_one_right v.property.le (Real.rpow_le_one hp.le site.small par.beta_pos.le)
  have one : (v:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  obtain ⟨ep,smallEta,rowCap,_⟩ := (registered_tail_threshold stage last par.β countPrice K (column last)
    cn kn (columnNN last)).choose_spec h₁ hp site.small entered
  obtain ⟨paidQ,paidLast⟩ :
      (∀ i, registeredWindowCost q v (O i) (physical i) ≤ a*target) ∧
      (∀ i, registeredWindowCost last v (O i) (physical i) ≤ a*(1/2)) := by
    rcases measured with both | ⟨orderOK,rawShift⟩
    · exact both
    let c := 8*η*column last
    have cn₀ : 0 ≤ c :=
      mul_nonneg (mul_nonneg (by norm_num) ep.le) (columnNN last)
    have denom : 0 < 1+c := add_pos_of_pos_of_nonneg one_pos cn₀
    let κ := min (1/2) (column q/(1+c))
    have posκ : 0 ≤ κ := le_min (by norm_num) (div_nonneg (columnNN q) denom.le)
    have reserve : c*κ ≤ column q := by
      calc
        c*κ ≤ (1+c)*κ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) posκ
        _ ≤ column q := by
          rw [mul_comm]
          exact (le_div_iff₀ denom).mp (min_le_right _ _)
    have both (i : ↥E₀.labels) :=
      E₀.registered_shift_hbeta R order step width v atoms prim nextGrid u i q last orderOK par
        fine (column q) (column last) κ (columnNN last) posκ (min_le_left _ _) reserve (rawShift i)
    exact ⟨fun i => (both i).1,fun i => (both i).2⟩
  let active := (registeredReturnCount n M L count:ℝ)*(9^n*h₁^(-(blockExponent stage/1024)))
  have ac : 0 ≤ active := by dsimp only [active]; positivity
  have cash : active * ((v:ℝ)^2*K) ≤ η*(1/2) := by
    rw [baseEq]
    simpa only [active,countPrice,h₁,η,mul_assoc] using rowCap (1/2) le_rfl
  let expected := fun (Live : I₀ → Set M) k =>
    (∀ j, (seed frozen nextGrid j).registeredVanish R E₀ (Live j)ᶜ) ∧
    ∀ j i, WeightedJetBound k width (O i) (τ^2 • (seed frozen nextGrid j).chartRead i) (column k)
  have tested : ∃ Live : I₀ → Set M, (∀ j, IsClosed (Live j)) ∧
      (∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤ active) ∧
      expected Live last ∧ expected Live q := by
    let base := fun j : I₀ => {z | E₀.registeredFeedbackLive R step width par.β z j}
    have oldClosed : ∀ j, IsClosed (base j) := E₀.registered_live_closed R step width par.β
    have oldCount : ∀ b : M, ((Finset.univ.filter (fun j => b ∈ base j)).card:ℝ) ≤ active :=
      E₀.registered_feedback_count R par count w bumps sheets step width spacing
    rcases masked with grid | ⟨testQ,testLast⟩ | ⟨live,cl,price,testQ,testLast⟩
    · have atOrder (k) : expected base k :=
        E₀.registered_masked_retune_columns R order p k C step atoms
          par band nextGrid signal value right mass entry (zero_le_one.trans mp) law masses
          grid spacing (narrow.trans one) (fun j => (bounds j).2)
      exact ⟨base,oldClosed,oldCount,atOrder last,atOrder q⟩
    · exact ⟨base,oldClosed,oldCount,
        E₀.registered_measured_columns R order step width par.β atoms frozen nextGrid last
          (column last) testLast,
        E₀.registered_measured_columns R order step width par.β atoms frozen nextGrid q
          (column q) testQ⟩
    exact ⟨live,cl,price count sheets,
      E₀.registered_measured_columns_on R order step width par.β atoms frozen nextGrid live last
        (column last) testLast,
      E₀.registered_measured_columns_on R order step width par.β atoms frozen nextGrid live q
        (column q) testQ⟩
  obtain ⟨Live,liveClosed,liveCount,nextBought,nextQ⟩ := tested
  have newRow := E₀.registered_tail_history_live R order q q le_rfl par step width (column q)
    (seed frozen nextGrid) w v within one bumps count rate value mass joint bound margin slow
    rp mp mg oneSlow m₀ slots number cut damping narrow law masses full «hull» ordinary gaussian
    fine Live liveClosed active liveCount nextQ.1 nextQ.2
  have rows (i) : ∑ j, |new i j| ≤ η * B i := by
    refine (newRow i).trans ?_
    rw [baseEq]
    simpa only [active,countPrice,h₁,η,mul_assoc] using rowCap (B i) (bounds i).1
  have ordinaryV (i) : WeightedJetBound q v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    ⟨(ordinary i).1,fun k hk z hz =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le within k)
        (norm_nonneg _)).trans ((ordinary i).2 k hk z hz)⟩
  have gaussianV (i : ↥E₀.labels) (Z) (sub : Z ⊆ (R i.val).packet.window) :
      (R i.val).packet.JointCoefficientPrice q v Z joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ «marks» j l coeff germ b
    have paid := gaussian i Z sub j l coeff germ b
    exact ⟨paid.1,fun k hk z hz => (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ v.property.le within k) (norm_nonneg _)).trans (paid.2 k hk z hz)⟩
  let shift := E₀.registeredAggregateTarget R (seed prim nextGrid) u
  have qJet (i) : WeightedJetBound q v (O i) (shift.chartRead i) target :=
    (E₀.registered_shift_read_iff R order step width v atoms prim nextGrid u i q target).mp (paidQ i)
  have lastJet (i) : WeightedJetBound last v (O i) (shift.chartRead i) (1/2) :=
    (E₀.registered_shift_read_iff R order step width v atoms prim nextGrid u i last (1/2)).mp
      (paidLast i)
  have fn : 0 ≤ factor := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ep.le) wp.le)
    (columnNN last)
  have charge : factor*target ≤ column q :=
    (registered_rebalance_allowance ep wp (columnNN q) (columnNN last)).2.2
  have paid := E₀.registered_rebalance_history R shift order q q le_rfl
    (column q) factor target fn charge width w v narrow within one bumps
    count rate value mass joint bound margin slow rp mp mg oneSlow m₀ slots number cut damping
    law masses full «hull» ordinaryV gaussianV qJet
  let signed := fun i : I₀ => -(a * ∑ m : Fin (q+1),
    (shift.registeredWeightedStage R E₀ order d m.val).densityRead
      R E₀ order 1 0 i.1 (loc i).1 (c i))
  have history (i : I₀) : factor*|signed i| ≤ a*K := by
    have room : c i ∈ O i.1 :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    exact paid i.1 (loc i).1 (c i) room
  obtain ⟨ε,en,estimate,quarter⟩ := registered_rebalance_spend B signed (fun i => (bounds i).1)
    width v (τ:=τ) (active:=active) (cost:=column last) (η:=η) (wide:=wide) (K:=K)
    fine tp ac (columnNN last) ep wp smallEta cash history
  let gap := ε/(1-η)
  have gp : 0 ≤ gap := div_nonneg en (by linarith only [smallEta])
  have floor (i) : 0 < B i := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (bounds i).1
  have diff (i j) : new i j - response frozen prim i j = Δ i j := (window nextGrid).1 i j
  have defect (i) : (∑ j, u j*Δ i j) = signed i := (window nextGrid).2.1 i
  have estimate' (i) : |∑ j, u j*(new i j-response frozen prim i j)| ≤ ε * B i := by
    simp only [diff,defect]
    exact estimate i
  have changed := E₀.registered_aggregate_change_read R (seed frozen prim) (seed frozen nextGrid)
    (seed prim nextGrid) u (fun j i z hz => E₀.registered_column_change R width
      (atoms j.1 j.2) (frozen j.1 j.2) (prim j.1 j.2) (nextGrid j.1 j.2) i z hz)
    last v lastJet
  have bill : total-3/4 + 1/2 + wide * (gap * (active*(column last/τ^2))) ≤ total := by
    refine (add_le_add le_rfl quarter).trans ?_
    exact le_of_eq (by ring)
  have paidFresh (fresh : I₀ → ℝ) (bal : balanced fresh) : result fresh := by
    have moved : ∀ j, |fresh j-u j| ≤ gap :=
      registered_gain_displacement B floor (response frozen prim) new u fresh
        (θ:=η) (by linarith only [smallEta]) rows solve bal ε estimate'
    have repriced := E₀.registered_aggregate_retune_live R last par step width v
      narrow Live liveClosed active liveCount (seed frozen prim) (seed frozen nextGrid)
      u fresh nextBought.1 gp (columnNN last) moved tight changed nextBought.2
    change ∀ i, WeightedJetBound last v (O i)
      ((E₀.registeredAggregateTarget R (seed frozen nextGrid) fresh).chartRead i) total
    intro i
    have actual := (repriced i).2
    exact ⟨actual.1.trans bill,fun k hk y hy => (actual.2 k hk y hy).trans bill⟩
  refine ⟨rows,?_,?_⟩
  · obtain ⟨fresh,pos,close,bal,_⟩ := registered_slot_feedback B floor new smallEta rows
    refine ⟨fresh,pos,?_,close,bal,paidFresh fresh bal,
      E₀.registered_aggregate_correction R order step atoms nextGrid p q C par band
        fresh floor pos bal⟩
    intro i
    have cap : η/(1-η) ≤ 1 := by
      rw [div_le_iff₀ (by linarith only [smallEta] : 0 < 1-η)]
      linarith only [smallEta]
    linarith only [(le_abs_self _).trans ((close i).trans cap)]
  intro γ small deltaRows purchase fresh T
  exact paidFresh fresh purchase.2.choose_spec.2.2.2.1

#print axioms ReachedGaussianPartition.registered_paid_shift

end RegisteredPaidShift

section RegisteredFreshResidual
open Metric MeasureTheory Installation.NativeAccelerationJets
open scoped Classical NNReal MeasureTheory
set_option maxHeartbeats 135000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 30000

/-- Once the original room, quadrature and grid are fixed, the signed
remainder estimate uses only the aggregate jet at the reserved price.
The input can be the new aggregate from the measured shift. The floor
on every point of each closed ball still comes from the original
physical mean price and its original density threshold. -/
theorem registered_renewed_residual {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner y)) site (owner y)
      tensor metric
      (nativeRadialLaws (H:=H (owner y)) (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (H:=H (owner y)) (fun _ k => nativeSamplingUnitBall k)) (r*site.amplitude^par.β) y)
    (part : ReachedGaussianPartition rooms)
    (order p q N trunc budget : ℕ) (fit : registeredIntegralDepth n q (N+q+5) trunc+p ≤ budget)
    (degree count₀ : ℕ) (scalar fee rate value cost coord : ℝ)
    (rp : 0 < rate) (M₀ : ℝ≥0) (mpos : 1 ≤ (M₀:ℝ)) (rn : 0 ≤ r)
    (higher : 9/8 < par.β*((q:ℝ)+1))
    (angleFits : ((blockExponent stage/2+2*par.β)*(n:ℝ)) + par.β*((q:ℝ)+1) ≤ par.β*((degree:ℝ)+1))
    (v : Pos) (bumps : part.PhysicalBumps rooms v)
    (widthEq : part.width = (fun y => (rooms y).radius/2))
    (roomEq : ∀ y, (rooms y).radius = 32*(v:ℝ))
    (seen : ∀ y, (rooms y).active ⊆ site.obs (owner y))
    (counted : ∀ i : ↥part.labels, (rooms i.val).packet.count ≤ count₀)
    (law : ∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀)
    (masses : ∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀)
    (cut : ∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n)
    (early : ∀ i : ↥part.labels,
      (rooms i.val).packet.PolynomialGaussianBounds (r*site.amplitude^par.β) rate value)
    (joint : ∀ i : ↥part.labels, ∀ K ⊆ (rooms i.val).packet.window,
      (rooms i.val).packet.JointCoefficientPrice budget v K fee)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    (paid : ∀ i : ↥part.labels, ∀ k ≤ budget, (rooms i.val).packet.FrozenAngularJets (degree+1+k) cost)
    (one : 1 ≤ coord)
    (forward : ∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖ ≤ coord)
    (backward : ∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord)
    (bound γ slow demandFee : ℝ) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥part.labels → ℕ) (name : ∀ i, Fin (m₀ i) ≃ Fin (rooms i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count₀)
    (total : ℝ) :
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let w : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude^x),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let step : Pos := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
    let Ngrid := q+1
    let last := N+q+5
    let O := fun i : ↥part.labels => (part.equation rooms i).domain
    (w:ℝ) ≤ v →
    (∀ i a, part.admitsBand rooms order par x site.amplitude i a) →
    ∀ (slots : ℕ) (rules : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      RadialFixedMomentPacket (arity i) degree slots),
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i) (rules i l)
    (∀ i z, z ∈ O i → ‖(rooms i.val).packet.templateRaw (name i) z‖ ≤ bound) →
    (∀ i z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖=1 →
      let template := (rooms i.val).packet.templateRaw (name i) z a
      ∃ b, γ ≤ inner ℝ (template.2.1 (template.1 b)) u) →
    (∀ i, WeightedJetBound budget v (O i) ((rooms i.val).packet.templateRaw (name i)) slow) →
    (∀ o, ForcingJet budget w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) demandFee) →
    ∀ (nativeWidth : Pos) (unit : ℝ) (meanOrder : ℕ),
    (∀ i : ↥part.labels, (rooms i.val).packet.PhysicalMeanPrice (name i) site (owner i.val)
      meanOrder nativeWidth scalar unit (keepFloor:=true)) →
    let A := fun k => registeredNodeTransition site k
    let ampFee := fun k => materialNativeAmplitudePrice site.atlas
      ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
      materialSheetPrice (StrongDual ℝ S) n count₀ bound γ hγ k*slow^k)
    let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count₀ k b (ampFee k) M₀ fee rate value rp
    let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let depth := registeredIntegralDepth n q last (trunc-0)+p
    let price := materialFeedbackPrice (‖integerFeedbackStressRead tensor‖*demandFee)
      M₀ reader sheet tensorFee scalar depth
    let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
    let tick := materialFeedbackPrice total M₀ reader sheet tensorFee 0 last
    let denFee := fun m => sheet (last-m)*max ‖(0:ℝ)‖ (tick m)
    let uniform := fun (m : Fin (q+1)) (b : Fin n × Fin n) =>
      registeredOwnerLimit N (q-m.val) Ngrid count₀ rate value rp par band degree cost coord
        b.1 b.2 M₀ (denFee m.val) fee (ampFee N) r
    let transFee := site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let chargeAt := fun m => (physicalMaterialOverlap (n:=n) M L:ℝ) *
      (materialTensorPullbackPrice N transFee *
        (registeredRoomAssemblyPrice n * registeredOwnerCap (uniform m)))
    site.amplitude ≤ ((registered_return_threshold higher (∑ m, |chargeAt m|)).choose:ℝ) →
    site.amplitude ≤ ((registered_iterate_density_threshold par.beta_pos p fees).choose:ℝ) →
    ∀ (T : ReachedGaussianTarget rooms part),
    (∀ i, WeightedJetBound last w (O i) (T.chartRead i) total) →
    ∀ o : L, let ob := site.chart o
      let W := fun m => T.registeredWeightedStage rooms part order d₀ m
      let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin (q+1), ∑ i : ↥part.labels,
        (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar
          par band step i (atoms i) ob z
      ForcingJet N δ ob.target (site.obs o) residual (site.amplitude^(9/8:ℝ)) := by
  classical
  intro x band w d₀ τ step δ Ngrid last O within admitted slots rules atoms full «hull» ordinary demand
    nativeWidth unit meanOrder mtj A ampFee sheet tensorFee reader depth price fees tick denFee uniform
    transFee chargeAt ready under T initialJet
  have fine : (d₀:ℝ) = (w:ℝ)*τ := by
    dsimp only [d₀,w,x,τ]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
      ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
    congr 1
    ring
  have narrow : (d₀:ℝ) ≤ w := by
    rw [fine]
    exact mul_le_of_le_one_right w.property.le (Real.rpow_le_one site.positive.le site.small par.beta_pos.le)
  have cash : (d₀:ℝ)/(w:ℝ)*physicalSharedTailPrice p fees ≤ 1/2 := by
    rw [fine,mul_div_cancel_left₀ _ w.property.ne']
    exact (registered_iterate_density_threshold par.beta_pos p fees).choose_spec
      site.amplitude site.positive under
  have enough : last ≤ budget :=
    (registered_tail_depth n q last trunc).trans ((Nat.le_add_right _ _).trans fit)
  have oneW : (w:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have smallD := narrow.trans oneW
  have oneδ : (δ:ℝ) ≤ 1 := pow_le_one₀ d₀.property.le smallD
  let U := fun m => T.registeredWeightedStage rooms part order w m
  have floor := part.registered_return_floor rooms order p q last trunc budget fit step d₀ scalar
    demandFee v w within oneW bumps count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow
    m₀ name number cut early narrow law masses full «hull» ordinary joint (fun i => seen i.val)
    demand nativeWidth unit meanOrder mtj cash
  have narrowJoint (j : ℕ) (hj : j ≤ budget) (i : ↥part.labels) (Z)
      (hz : Z ⊆ (rooms i.val).packet.window) :
      (rooms i.val).packet.JointCoefficientPrice j w Z fee := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ B₀ k l coeff germ b
    exact registered_integral_reduce hj within (joint i Z hz k l coeff germ b)
  have jets := T.registered_signed_source_jets rooms part order last total v w within oneW bumps
    site.smallScale count₀ rate value M₀ fee bound γ slow rp mpos hγ oneSlow m₀ name number cut early
    law masses full «hull» (fun i => registered_integral_reduce enough within (ordinary i))
    (narrowJoint last enough) (by
      intro i
      rw [T.registered_signed_zero rooms part order]
      exact initialJet i)
  have localPaid : (∀ (m : Fin (q+1)) (i : ↥part.labels) (p₀ p₁ : Fin n),
            let Z := Metric.ball (rooms i.val).center (part.width i.val/2)
            let diff := (U m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar
              par band step i (atoms i) (site.chart (owner i.val))
            JetBudget N δ Z Z (fun z => diff z (nativeSlotBasis n p₀) (nativeSlotBasis n p₁))
              (part.registeredOwnerFee rooms i N (q-m.val) Ngrid count₀ rate value rp (arity i)
                par band degree cost coord p₀ p₁ w v step M₀ (denFee m.val) fee)) := by
    intro m i p₀ p₁ Z diff
    have ord : N+(q-m.val)+5 = last-m.val := by dsimp only [last]; omega
    have capN : N ≤ budget := by dsimp only [last] at enough; omega
    have ratio : (step:ℝ) ≤ d₀ := mul_le_of_le_one_right d₀.property.le
      (Real.rpow_le_one site.positive.le site.small par.beta_pos.le)
    refine (U m.val).registered_owner_remainder rooms part order p (q-m.val) N Ngrid scalar i count₀
      (counted i) (cut i) rate value rp (early i) (arity i) (selected i) par band (admitted i)
      degree slots cost coord (fun j hj => paid i j (hj.trans capN)) one (forward i) (backward i)
      p₀ p₁ w v step oneW within bumps M₀ (denFee m.val) fee mpos (rules i) (law i) (masses i)
      ?_ (narrowJoint _ (ord.le.trans ((Nat.sub_le _ _).trans enough)) i) narrow ratio (floor i)
    intro a
    rw [ord]
    simpa only [div_self w.property.ne',one_pow,one_mul] using
      T.registered_weighted_stage_price rooms part order m.val (last-m.val) i a w w le_rfl _
        ((jets m.val (by dsimp only [last]; omega) i).2 a)
  intro o ob W residual
  have obs : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  let rowField := fun (m : Fin (q+1)) z => ∑ i : ↥part.labels,
    (W m.val).registeredOwnerDifference rooms part order p (q-m.val) scalar par band step i (atoms i) ob z

  let localFee := fun (m : Fin (q+1)) (b : ↥part.labels × Fin n × Fin n) =>
    part.registeredOwnerFee rooms b.1 N (q-m.val) Ngrid count₀ rate value rp (arity b.1)
      par band degree cost coord b.2.1 b.2.2 w v step M₀ (denFee m.val) fee
  let pay := fun m => τ^(q+1)*|chargeAt m|
  have tn : 0 ≤ τ := (Real.rpow_pos_of_pos site.positive _).le
  have rowJet (m : Fin (q+1)) :
      ForcingJet N δ ob.target (site.obs o) (rowField m) (pay m) := by
    have fits : ((blockExponent stage/2+2*par.β)*(n:ℝ)) + par.β*(((q-m.val:ℕ):ℝ)+1) ≤
        par.β*((degree:ℝ)+1) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.cast_le.mpr (Nat.sub_le q m.val)) le_rfl) par.beta_pos.le)).trans angleFits
    have bound : registeredOwnerCap (localFee m) ≤ τ^(q-m.val+1)*registeredOwnerCap (uniform m) := by
      refine registered_owner_cap_compare _ _ Prod.snd (pow_nonneg tn _) ?_
      intro b
      exact part.registered_owner_small rooms b.1 N (q-m.val) Ngrid count₀ rate value rp (arity b.1)
        par band degree cost coord b.2.1 b.2.2 w v step M₀ (denFee m.val) fee order (selected b.1)
        (law b.1) (masses b.1) (counted b.1)
        (part.registered_angle_radius rooms (v:ℝ) widthEq roomEq bumps b.1)
        (Nat.succ_le_succ (Nat.sub_le q m.val)) r rn rfl fits smallD (narrow.trans within)
        (show (d₀:ℝ)/(w:ℝ) = τ by rw [fine,mul_div_cancel_left₀ _ w.property.ne']) rfl
    have incoming := (U m.val).registered_owner_transfer rooms part order p (q-m.val) N scalar par band
      step v δ bumps oneδ atoms (localFee m) (localPaid m) o
    have rowScaled := ForcingJet.scale ob.open_target obs (τ^m.val) incoming
    have rowPrice := registered_weighted_row_price (Nat.le_of_lt_succ m.isLt) tn
      (registered_owner_cap (localFee m)).1 bound (physicalMaterialOverlap (n:=n) M L:ℝ)
      (materialTensorPullbackPrice N transFee) (registeredRoomAssemblyPrice n)
    apply ForcingJet.congr ob.open_target obs (rowScaled.increase rowPrice)
    intro z hz
    dsimp only [rowField,Pi.smul_apply,W,U,ob]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [T.registered_weighted_difference rooms part order p (q-m.val) scalar par band step i (atoms i)
      o z hz m.val d₀,T.registered_weighted_difference rooms part order p (q-m.val) scalar par band step i
      (atoms i) o z hz m.val w,smul_smul,fine,mul_pow,mul_comm ((w:ℝ)^m.val)]
  have sum := ForcingJet.sum ob.open_target obs Finset.univ rowField pay (fun m _ => rowJet m)
  have scaled := ForcingJet.scale ob.open_target obs ((d₀:ℝ)^2) sum
  rw [abs_of_nonneg (sq_nonneg _)] at scaled
  have paidTotal : (d₀:ℝ)^2 * ∑ m, pay m ≤ site.amplitude^(9/8:ℝ) := by
    refine (mul_le_of_le_one_left sum.budget.2.1 oneδ).trans ?_
    dsimp only [pay]
    rw [← Finset.mul_sum]
    exact (registered_return_threshold higher (∑ m, |chargeAt m|)).choose_spec site.amplitude site.positive ready
  exact scaled.increase paidTotal

#print axioms registered_renewed_residual

end RegisteredFreshResidual


end RegisteredCombinedReturn

end RegisteredIntegralDepth

end UniformCore


end RegisteredCoreCost
end TransitionPrice


end FailedRadialRoom

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
