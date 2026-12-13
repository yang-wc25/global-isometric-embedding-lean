import CriticalEmbedding.Feedback.SmallResidual
import CriticalEmbedding.Feedback.RollGrid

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
variable (H₁ : ReachedGaussianTarget R E₀)
variable (Rᵣ:∀xm:M,OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner xm)) site (owner xm) tensor metric
    (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) r xm)
    (Eᵣ:ReachedGaussianPartition Rᵣ)
variable (Hᵣ : ReachedGaussianTarget Rᵣ Eᵣ)
open scoped NNReal

/-- For a term of order m the history only needs J+m derivatives. Costs
above J are charged at the packet width s. -/
def ReachedGaussianPartition.RegisteredRollBand {I : Type*} [Fintype I]
    (seed : I → ReachedGaussianTarget R E₀) (t : I → ℝ)
    (J p : ℕ) (w s : Pos) (gain cost : ℝ) : Prop :=
  ∀ m ≤ p, ∀ i : ↥E₀.labels, WeightedJetBound (J+m) w (E₀.equation R i).domain
    (fun z => ∑ j, t j • (seed j).chartRead i z) (gain * (((w:ℝ)/(s:ℝ))^m * cost))

def registeredRollMassLayer
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (A₀ : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry A₀)
    (J count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (hγ : 0 < γ) (initial : ℝ) (m : ℕ) : ℝ :=
  let A := fun k => (compact_material_native_transition_price A₀.chart
    A₀.smoothChart geo.window (fun l => (geo.closed l).isCompact) geo.inside (k+1)).choose
  let ampFee := fun k => materialNativeAmplitudePrice A₀ geo (k+1)
  let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice
    (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
  let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
    nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
  let reader := ‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
  let price := fun m => materialFeedbackPrice initial mass reader sheet tensorFee 0 (J+m) m
  sheet J * max ‖(0:ℝ)‖ (price m)

def registeredRollMassPrice
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (A₀ : BufferedScalarAtlas L n M) (geo : MixedPriceGeometry A₀)
    (J p count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (hγ : 0 < γ) (initial : ℝ) : ℝ :=
  ∑ m : Fin (p+1), registeredRollMassLayer tensor A₀ geo J count rate value mass joint M₀ γ
    slow positive hγ initial m.val

def ReachedGaussianPartition.registeredRollMass {I : Type*} [Fintype I]
    (seed : I → ReachedGaussianTarget R E₀) (t : I → ℝ)
    (order p : ℕ) (s : Pos) (gain : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (z : X) : ℝ :=
  ∑ m : Fin (p+1), gain⁻¹ * ((s:ℝ)^m.val *
    ∑ j, t j * ((seed j).registeredSignedStage R E₀ order m.val).densityRead R E₀ order 1 0 i a z)

set_option maxHeartbeats 12000000 in
/-- Normalize each actual signed history separately, cancelling the
width loss before summing. The next continuous mass again costs only
J slow derivatives, independently of the number of iterations. -/
theorem ReachedGaussianPartition.registered_roll_mass_price {I : Type*} [Fintype I]
    (seed : I → ReachedGaussianTarget R E₀) (t : I → ℝ)
    (order J p : ℕ) (w s : Pos) (gain cost : ℝ) (gp : 0 < gain)
    (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (rate value mass joint M₀ γ slow : ℝ)
    (positive : 0 < rate) (mpos : 1 ≤ mass) (hγ : 0 < γ) (oneSlow : 1 ≤ slow)
    (m₀ : ↥E₀.labels → ℕ) (slots : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (number : ∀ i, m₀ i ≤ count)
    (cut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (damping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let geo : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let price := registeredRollMassPrice tensor site.atlas geo J p count rate value mass joint
      M₀ γ slow positive hγ cost
    (∀ i, (E₀.gaussian R order i).law₀.real univ ≤ mass) →
    (∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ‖(R i.val).packet.templateRaw (slots i) z‖ ≤ M₀) →
    (∀ (i : ↥E₀.labels) z, z ∈ O i → ∀ a : Fin (m₀ i), ∀ u : X, ‖u‖ = 1 →
      let q := (R i.val).packet.templateRaw (slots i) z a
      ∃ j, γ ≤ inner ℝ (q.2.1 (q.1 j)) u) →
    (∀ i, WeightedJetBound (J+p) w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀ (i : ↥E₀.labels) Z, Z ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice (J+p) w Z joint) →
    E₀.RegisteredRollBand R seed t J p w s gain cost →
    ∀ i a, ForcingJet J w (O i) (O i) (E₀.registeredRollMass R seed t order p s gain i a) price := by
  intro O geo price angular masses full «hull» ordinary gaussian estimate i a
  let op := (E₀.equation R i).openDomain
  let atom := fun (m : Fin (p+1)) (z : X) => gain⁻¹ * ((s:ℝ)^m.val *
    ∑ j, t j * ((seed j).registeredSignedStage R E₀ order m.val).densityRead R E₀ order 1 0 i a z)
  let fees := fun m : Fin (p+1) => registeredRollMassLayer tensor site.atlas geo J count
    rate value mass joint M₀ γ slow positive hγ cost m.val
  refine ForcingJet.sum op (Subset.rfl : O i ⊆ O i) Finset.univ atom fees ?_
  intro m _
  let ρ := (s:ℝ)/(w:ℝ)
  let b := gain⁻¹ * ρ^m.val
  let coeff := fun j => b * t j
  have bp : 0 < b := mul_pos (inv_pos.mpr gp) (pow_pos (div_pos s.property w.property) _)
  have cancel : |b| * (gain * (((w:ℝ)/(s:ℝ))^m.val * cost)) = cost := by
    rw [abs_of_pos bp]
    have rev : (w:ℝ)/(s:ℝ) = ρ⁻¹ := (inv_div (s:ℝ) (w:ℝ)).symm
    rw [rev,inv_pow]
    have nz := (pow_pos (div_pos s.property w.property) m.val).ne'
    dsimp only [b,ρ]
    field_simp [gp.ne',nz,s.property.ne',w.property.ne'] <;> ring
  have input (o : ↥E₀.labels) : WeightedJetBound (J+m.val) w (O o)
      (fun z => ∑ j, coeff j • (seed j).chartRead o z) cost := by
    let f := fun z => ∑ j, t j • (seed j).chartRead o z
    have sm : ContDiffOn ℝ ∞ f (O o) := ((E₀.registeredAggregateTarget R seed t).smooth o).contDiffOn
    have jet : ForcingJet (J+m.val) w (O o) (O o) f
        (gain * (((w:ℝ)/(s:ℝ))^m.val * cost)) :=
      ⟨sm,sm.of_le (by simp),estimate m.val (Nat.le_of_lt_succ m.isLt) o⟩
    have eq : (fun z => ∑ j, coeff j • (seed j).chartRead o z) = b • f := by
      funext z
      simp only [coeff,f,Pi.smul_apply,Finset.smul_sum,mul_smul]
    rw [eq]
    exact ((ForcingJet.scale (E₀.equation R o).openDomain Subset.rfl b jet).increase cancel.le).budget.2
  have low : J+m.val ≤ J+p := Nat.add_le_add_left (Nat.le_of_lt_succ m.isLt) J
  have ordinary' (o) : WeightedJetBound (J+m.val) w (O o)
      ((R o.val).packet.templateRaw (slots o)) slow :=
    registered_integral_reduce low le_rfl (ordinary o)
  have gaussian' (o : ↥E₀.labels) (Z) (hz : Z ⊆ (R o.val).packet.window) :
      (R o.val).packet.JointCoefficientPrice (J+m.val) w Z joint := by
    unfold MaterialHaarRoom.JointCoefficientPrice
    intro Θ Y₀ j n₀ c germ l
    exact registered_integral_reduce low le_rfl (gaussian o Z hz j n₀ c germ l)
  have jets := E₀.registered_history_price R seed coeff order (J+m.val) cost w w le_rfl
    bumps.choose_spec.1 bumps site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping angular masses full «hull» ordinary' gaussian' input
  have jet := (jets m.val (Nat.le_add_left _ _) i).2 a
  rw [Nat.add_sub_cancel] at jet
  refine ForcingJet.congr op Subset.rfl jet ?_
  intro z _
  have factor : (w:ℝ)^m.val * b = gain⁻¹ * (s:ℝ)^m.val := by
    dsimp only [b,ρ]
    rw [mul_left_comm,← mul_pow,mul_div_cancel₀ _ w.property.ne']
  dsimp only [atom,coeff]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [← mul_assoc,factor]

#print axioms ReachedGaussianPartition.registered_roll_mass_price

/-- The original density polynomial is a sum of slow terms. The k-th
term only needs J-k derivatives because it carries (s/w)^k. -/
theorem ReachedGaussianPartition.registered_roll_base_mass
    (order J p : ℕ) (w s : Pos) (gain scalar : ℝ) (gp : 0 < gain)
    (prices : ℝ × (ℕ → ℝ) × (ℕ → ℝ))
    (paid : ∀ (i : ↥E₀.labels) j k, k ≤ p →
      WeightedJetBound (J-k) w (E₀.equation R i).domain (fun z => (w:ℝ)^k •
        (E₀.sharedTargets R order scalar k).densityRead R E₀ order k scalar i j z)
        (registeredJointSignedFees gain prices k).2) :
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    ∃ f : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → Fin (p+1) → X → ℝ,
      (∀ i a k, ForcingJet (J-k.val) w (O i) (O i) (f i a k) (prices.2.2 k.val)) ∧
      ∀ i a z, E₀.actualStrength R order p scalar i a (s:ℝ) z =
        gain * ∑ k : Fin (p+1), ((s:ℝ)/(w:ℝ))^k.val * f i a k z := by
  intro O
  let row := fun (i : ↥E₀.labels) a (k : Fin (p+1)) =>
    (E₀.sharedTargets R order scalar k.val).densityRead R E₀ order k.val scalar i a
  let f := fun (i : ↥E₀.labels) a (k : Fin (p+1)) z => gain⁻¹ * ((w:ℝ)^k.val * row i a k z)
  refine ⟨f,?_,?_⟩
  · intro i a k
    have reg : ContDiffOn ℝ ∞ (fun z => (w:ℝ)^k.val • row i a k z) (O i) :=
      ((((E₀.sharedTargets R order scalar k.val).densityRead_spec R E₀ order k.val scalar i a).1).const_smul _).contDiffOn
    have jet : ForcingJet (J-k.val) w (O i) (O i)
        (fun z => (w:ℝ)^k.val • row i a k z) (gain * prices.2.2 k.val) :=
      ⟨reg,reg.of_le (by simp),paid i a k.val (Nat.le_of_lt_succ k.isLt)⟩
    apply (ForcingJet.scale (E₀.equation R i).openDomain Subset.rfl gain⁻¹ jet).increase
    rw [abs_of_pos (inv_pos.mpr gp),← mul_assoc,inv_mul_cancel₀ gp.ne',one_mul]
  intro i a z
  change (∑ k : Fin (p+1), (s:ℝ)^k.val * row i a k z) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  dsimp only [f]
  rw [div_pow]
  field_simp [gp.ne',w.property.ne'] <;> ring

#print axioms ReachedGaussianPartition.registered_roll_base_mass

theorem ReachedGaussianPartition.registered_roll_band_sum
    {I K₁ : Type*} [Fintype I] [Fintype K₁]
    (seed : I → ReachedGaussianTarget R E₀) (J p : ℕ) (w s : Pos) (gain : ℝ)
    (t : K₁ → I → ℝ) (fee : K₁ → ℝ)
    (paid : ∀ k, E₀.RegisteredRollBand R seed (t k) J p w s gain (fee k)) :
    E₀.RegisteredRollBand R seed (fun j => ∑ k, t k j) J p w s gain (∑ k, fee k) := by
  intro m hm i
  let O := (E₀.equation R i).domain
  let F := fun (k : K₁) z => ∑ j, t k j • (seed j).chartRead i z
  let bill := fun k => gain*(((w:ℝ)/(s:ℝ))^m*fee k)
  have one (k : K₁) : ForcingJet (J+m) w O O (F k) (bill k) := by
    have sm : ContDiffOn ℝ ∞ (F k) O :=
      ((E₀.registeredAggregateTarget R seed (t k)).smooth i).contDiffOn
    exact ⟨sm,sm.of_le (by simp),paid k m hm i⟩
  have all := ForcingJet.sum (E₀.equation R i).openDomain (Subset.rfl : O ⊆ O)
    Finset.univ F bill (fun k _ => one k)
  have eq : (fun z => ∑ j, (∑ k, t k j) • (seed j).chartRead i z) =
      fun z => ∑ k, F k z := by
    funext z
    simp only [Finset.sum_smul,F]
    exact Finset.sum_comm
  rw [eq,Finset.mul_sum,Finset.mul_sum]
  exact all.budget.2

theorem ReachedGaussianPartition.registered_roll_band_add {I : Type*} [Fintype I]
    (seed : I → ReachedGaussianTarget R E₀) (J p : ℕ) (w s : Pos) (gain : ℝ)
    (u v : I → ℝ) (A B : ℝ)
    (left : E₀.RegisteredRollBand R seed u J p w s gain A)
    (right : E₀.RegisteredRollBand R seed v J p w s gain B) :
    E₀.RegisteredRollBand R seed (fun j => u j + v j) J p w s gain (A+B) := by
  intro m hm i
  let O := (E₀.equation R i).domain
  let F := fun (t : I → ℝ) z => ∑ j, t j • (seed j).chartRead i z
  have one (t : I → ℝ) (C : ℝ) (paid : E₀.RegisteredRollBand R seed t J p w s gain C) :
      ForcingJet (J+m) w O O (F t) (gain*(((w:ℝ)/(s:ℝ))^m*C)) := by
    have sm : ContDiffOn ℝ ∞ (F t) O :=
      ((E₀.registeredAggregateTarget R seed t).smooth i).contDiffOn
    exact ⟨sm,sm.of_le (by simp),paid m hm i⟩
  have eq : (fun z => ∑ j, (u j+v j) • (seed j).chartRead i z) = F u + F v := by
    funext z
    simp only [F,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  rw [eq,mul_add,mul_add]
  exact (ForcingJet.add (E₀.equation R i).openDomain (Subset.rfl : O ⊆ O)
    (one u A left) (one v B right)).budget.2

def registeredRollIterationCost (base : ℝ) (response : ℝ → ℝ) : ℕ → ℝ
  | 0 => base
  | k+1 => base + response (registeredRollIterationCost base response k)

/-- The exact grid test for a single continuous mass. In degree l
the mass is sampled with the factor (s/w)^l, so J-l derivatives suffice. -/
def ReachedGaussianPartition.RegisteredRollSampling
    (step w s : Pos) (J p : ℕ) (gain : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (B : E₀.registeredSheetIndex R step → ℝ) (charge : ℕ → ℝ → ℝ) : Prop :=
  let I₀ := E₀.registeredSheetIndex R step
  let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
  let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
  ∀ l ≤ p, ∀ (C : ℝ) (f : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → X → ℝ),
    (∀ i a, ForcingJet (J-l) w (E₀.equation R i).domain (E₀.equation R i).domain (f i a) C) →
    E₀.RegisteredRollBand R seed
      (fun i => gain * (((s:ℝ)/(w:ℝ))^l * f i.1 (loc i).1 (c i)) / B i)
      J p w s gain (charge l C)

/-- The two-width iteration fits the existing fourth-order purchase. -/
theorem registered_roll_purchased_order (n stage N : ℕ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth-520
    let J := N+p+5
    let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
      depth (0:Fin 2).castSucc+3
    J+p ≤ J₀ := by
  intro depth p J J₀
  change N+p+5+p ≤ N+p+3+2*(depth+1)+3
  dsimp only [p]
  omega

#print axioms registered_roll_purchased_order

end RegisteredCombinedReturn

end RegisteredIntegralDepth

end UniformCore


end RegisteredCoreCost
end TransitionPrice


end FailedRadialRoom

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
