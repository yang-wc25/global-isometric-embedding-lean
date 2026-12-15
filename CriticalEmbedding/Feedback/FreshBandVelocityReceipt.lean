import CriticalEmbedding.Feedback.FreshBandVelocityInput

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "IM₀" => 𝓘(ℝ,X₀)
local notation "Pos₀" => {t:ℝ//0<t}


private local instance bandWindowFin (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])


/-- The exact broad-band U, its occupied bodies, and the two required
observer radii at the old primary tariff. The same cap works for
the whole preordered finite list of requested grades. -/
theorem broad_occupied_velocity (par:PhysicalFeedbackParameters n stage) (pn:0<n)
    (depth order:ℕ) (rate sample shape freq chart:ℝ≥0)
    (book:ForcingSeedRate) (one:1≤order)
    (paid:0<(book.coefficient:ℝ)) (reserved:2*(n:ℝ)+order≤(book.loss:ℝ)) :
    ∃ cap>(0:ℝ),∀ (site:Site₀),site.amplitude≤cap →
      let h:=site.amplitude
      let a:=blockExponent stage
      let loss:ℝ≥0:=⟨2*(n:ℝ)*par.β,by have := par.beta_pos; positivity⟩
      ∀ (family:Fin depth→PhysicalBand n M)
        (owner:∀i,Fin (family i).count→idx)
        (body:∀i,Fin (family i).count→Set M),
      let scales:=fun i:Fin depth=>(h^(a/4096))^i.val
      ∀ (closed:∀i t,IsClosed (body i t))
        (inside:∀i t,body i t⊆site.window (owner i t))
        (re:∀i t,tsupport ((family i).primary.realPosition t)⊆body i t)
        (im:∀i t,tsupport ((family i).primary.imagPosition t)⊆body i t)
        (few:∀i x,((Finset.univ.filter (fun t=>x∈body i t)).card:ℝ)≤(rate:ℝ)*h^(-(loss:ℝ)))
        (φ:Key₀→M→ℝ) (tune:Key₀→ℝ),
      let reg:=site.withMaterialPhases φ tune
      let pos:∀ i,0≤scales i:=fun i=>pow_nonneg (Real.rpow_nonneg site.positive.le _) _
      let W:=total family scales
      let cover:=broad_primary_cover reg family scales pos owner body closed inside re im rate loss few
      (∀ i:Fin (Fintype.card (Label family)),
        let b:=cover.source i
        BroadVelocityInput (reg.chart b) (cover.body i) ((raw family).realPosition i)
          ((raw family).imagPosition i) (reg.phase b (.inl i.val)) (reg.wavelength b (.inl i.val))
          h a par.β par.η order sample shape freq) →
      ∀ N≤order,returnedVelocityChartPrice
        (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N≤chart →
      ∀ y:ℝ,y=a ∨ y=a+2*par.β → ∀b z,z∈reg.obs b →
        let v:Pos₀:=⟨Real.sqrt (h^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        reg.observedVelocityWindow W b N v book (par.β+par.η) 0 z := by
  classical
  obtain ⟨cap,cp,purchase⟩:=broad_velocity_to_book par pn (depth*rate) sample shape freq chart
    order book paid reserved
  refine ⟨cap,cp,?_⟩
  intro site small h a loss family owner body scales closed inside re im few φ tune reg pos W cover
    source N grade transition y band b z hz v
  have hp:0<h:=site.positive
  have ap:0<a:=blockExponent_pos stage
  have units:∀i,scales i≤1:=fun i=>pow_le_one₀ (Real.rpow_nonneg hp.le _)
    (Real.rpow_le_one hp.le site.small (div_nonneg ap.le (by norm_num)))
  have win (i:Fin (Fintype.card (Label family))) :
      (reg.chart (cover.source i)).symm '' cover.body i⊆site.window (cover.source i):=by
    let j:=read family i
    let e:=site.chart (owner j.1 j.2)
    change e.symm '' (e '' body j.1 j.2)⊆site.window (owner j.1 j.2)
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rw [e.left_inv (site.inside _ (inside _ _ hp))]
    exact inside _ _ hp
  refine purchase reg small W b N v z ?_
  refine broad_observed_velocity site φ tune family scales pos units cover win order N grade one
    a par.β par.η ap.le par.beta_pos.le par.eta_pos.le y band
    (broadVelocityCount par (depth*rate)) sample shape freq chart le_rfl ?_
    transition source b z hz
  exact (broad_velocity_count par (depth*rate)).symm.le

/-- Purchased Velocity input of the genuine pointwise quadratic solve,
and both inherited U-window inputs for the later mixed stages. All
three grades use one retained U. This proves no higher-stage mean. -/
theorem broad_registered_velocity
    {q:ℕ} {J F:Type*} {S:Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j:S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual:Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis:Module.Basis J ℝ F)
    (par:PhysicalFeedbackParameters n stage) (pn:0<n)
    (depth m:ℕ) (rate sample shape freq chart:ℝ≥0)
    (cost:NativeGridSeedCosts) (rates:Fin 3→MixedInverseRates)
    (pr:0<(cost.primaryCount.coefficient:ℝ))
    (ct:2*(n:ℝ)≤(cost.primaryCount.loss:ℝ))
    (paid:0<(cost.primary.coefficient:ℝ)) :
    let levels:=nativeGridFeedbackDepth n stage
    let order:=quarticFeedbackOrder m levels
    2*(n:ℝ)+order≤(cost.primary.loss:ℝ) →
    ∃ cap>(0:ℝ),∀ (site:Site₀),site.amplitude≤cap →
      let h:=site.amplitude
      let a:=blockExponent stage
      let loss:ℝ≥0:=⟨2*(n:ℝ)*par.β,by have := par.beta_pos; positivity⟩
      ∀ (family:Fin depth→PhysicalBand n M)
        (owner:∀i,Fin (family i).count→idx)
        (body:∀i,Fin (family i).count→Set M),
      let scales:=fun i:Fin depth=>(h^(a/4096))^i.val
      ∀ (closed:∀i t,IsClosed (body i t))
        (inside:∀i t,body i t⊆site.window (owner i t))
        (re:∀i t,tsupport ((family i).primary.realPosition t)⊆body i t)
        (im:∀i t,tsupport ((family i).primary.imagPosition t)⊆body i t)
        (few:∀i x,((Finset.univ.filter (fun t=>x∈body i t)).card:ℝ)≤(rate:ℝ)*h^(-(loss:ℝ)))
        (φ:Key₀→M→ℝ) (tune:Key₀→ℝ),
      let reg:=site.withMaterialPhases φ tune
      let pos:∀ i,0≤scales i:=fun i=>pow_nonneg (Real.rpow_nonneg site.positive.le _) _
      let W:=total family scales
      let cover:=broad_primary_cover reg family scales pos owner body closed inside re im rate loss few
      (∀ i:Fin (Fintype.card (Label family)),
        let b:=cover.source i
        BroadVelocityInput (reg.chart b) (cover.body i) ((raw family).realPosition i)
          ((raw family).imagPosition i) (reg.phase b (.inl i.val)) (reg.wavelength b (.inl i.val))
          h a par.β par.η order sample shape freq) →
      returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m levels≤chart →
      let K:=cost.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m
      let book:=prepaidGridBook (κ:=Key₀) («ι»:=idx) (q:=q) (M:=M) j dual basis
        m levels (fun i=>(rates i).buffered) K (nativeGridCountRate idx n)
      ∃ live:MixedPrimaryCover reg W,live.source=cover.source ∧ live.body=cover.body ∧
        live.primary=cover.primary ∧ live.countRate≤cost.primaryCount.coefficient ∧
        (live.loss:ℝ)≤(cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
        ∀i:Fin 3,∀ y:ℝ,y=a ∨ y=a+2*par.β → ∀b z,z∈reg.obs b →
          let v:Pos₀:=⟨Real.sqrt (h^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
          reg.observedVelocityWindow W b (quarticFeedbackSourceOrder m levels i) v
            (book.2 0) (par.β+par.η) 0 z := by
  classical
  intro levels order reserved
  have one:1≤order:=by dsimp only [order,quarticFeedbackOrder];omega
  obtain ⟨bin,pb,buy⟩:=broad_cover_release (idx:=idx) (M:=M) par pn (depth*rate)
    cost.primaryCount pr ct
  obtain ⟨baseCap,pw,direct⟩:=broad_occupied_velocity (idx:=idx) (M:=M) par pn depth order
    rate sample shape freq chart cost.primary one paid reserved
  refine ⟨min bin baseCap,lt_min pb pw,?_⟩
  intro site small h a loss family owner body scales closed inside re im few φ tune reg pos W cover
    source atlas K book
  obtain ⟨low,top⟩:=le_min_iff.mp small
  obtain ⟨live,own,bodyEq,label,price,budget⟩:=buy reg low W cover le_rfl le_rfl
  refine ⟨live,own,bodyEq,label,price.le,budget.le,?_⟩
  intro i y band b z hz v
  exact direct site top family owner body closed inside re im few φ tune source
    (quarticFeedbackSourceOrder m levels i) (quarticFeedbackSourceOrder_le m levels i)
    ((returnedVelocityAtlasBudget_covers reg m levels i).trans atlas)
    y band b z hz

#print axioms broad_registered_velocity
#print axioms broad_occupied_velocity
end CriticalEmbedding.Feedback.PhysicalBand
end
