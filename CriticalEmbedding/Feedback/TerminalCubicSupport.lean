import CriticalEmbedding.Feedback.RadialFourthCells
import CriticalEmbedding.Feedback.SplitModeAssembly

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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

open Installation.PolarGap

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)

universe uRadialCut

/-- Choose the radial mean before choosing any fourth-mode solver.
The observing charts, the selected rows and both debit sums refer to
the two extended weights. Only the nonzero modes start at the old width. -/
def RadialTerminal (baseSite : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (stage m : ℕ) (U V Z W C : Weight) : Prop :=
  let base := baseSite.fourthExit stage
  let live := base.withMaterialPhases phase wave
  let V' := V.appendModes W
  let Z' := Z.appendModes C
  ∃ P : QuarticMeanField n M, ∀ {Cut : Type uRadialCut} [Fintype Cut]
    (G : RegisteredGridSpectrum live U V' Z' 2 Cut)
    (data : QuarticComponentData n L G.count), (∀ a, G.reads data a) →
    ∀ modes : Fin G.count → QuarticModeField n M,
    (∀ a, data.ModeReady baseSite.chart baseSite.obs baseSite.reference baseSite.σ
      baseSite.δ m a (modes a)) →
    quarticModeBill live 3 m (data.exitPrices baseSite.δ base.δ)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    quarticModeBill live 3 m (data.exitPrices baseSite.δ base.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) →
    let Y₄ : Weight := ⟨QuarticWeight.fromComponents data.wavelength P modes,mixedGridLabel G.labels⟩
    QuarticComponentSolve baseSite.chart baseSite.obs 3
      (quarticFourthForcing U.weight V'.weight Z'.weight)
      baseSite.reference m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude base.δ 5 5
      {Y₄.weight} ∧
    ∀ (block : TransferBlock) (K : ℝ), 5 ≤ K →
    (4*K ≤ block.velocityPrice ∧ 4*K + 2^m*(10*K^2) ≤ block.comparisonPrice) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight
      baseSite.reference (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ
        baseSite.amplitude baseSite.δ 1 1)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 1
      (quarticSecondForcing baseSite.demand U.weight) V.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude baseSite.δ 5 5)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight V.weight) Z.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude baseSite.δ 5 5)) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      baseSite.reference (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ
        baseSite.amplitude base.δ (K-5) (K-5))) →
    (∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticWeightPrices 2
      (quarticThirdForcing U.weight W.weight) C.weight baseSite.reference
      (baseSite.chart b) z m (Real.sqrt baseSite.amplitude) baseSite.σ baseSite.amplitude base.δ (K-5) (K-5))) →
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,V'.weight,Z'.weight,Y₄.weight]
    ∀ b z, z ∈ baseSite.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
      baseSite.demand baseSite.reference (baseSite.chart b) z block m (Real.sqrt baseSite.amplitude)
      baseSite.σ baseSite.amplitude base.δ)

set_option maxHeartbeats 3000000 in
theorem radialTerminal_of_exit_mean (baseSite : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (stage m : ℕ) (U V Z W C : Weight) (w0 : W.weight.mean = 0) (c0 : C.weight.mean = 0)
    (fit : (baseSite.fourthExit stage).δ ≤ baseSite.δ)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) ≤ 3)
    (mov : (seed.meanMovement 2:ℝ) ≤ 3)
    (receipt : CommonGridFourthNormalMeans seed (baseSite.fourthExit stage) phase wave stage m
      U (V.appendModes W) (Z.appendModes C)) :
    RadialTerminal baseSite phase wave stage m U V Z W C := by
  unfold RadialTerminal
  intro base live V' Z'
  refine ⟨finiteNormalMean Finset.univ receipt.means,?_⟩
  intro Cut inst G data read modes ready one many Y₄
  have fourth := RegisteredGridSpectrum.solve_terminal_normal_with_earlier_modes
    base phase wave G receipt mov err baseSite.δ fit data read modes ready one many
  refine ⟨fourth,?_⟩
  intro block K enough budget primary second third secondary mixed
  have positive : 0 < base.δ := Real.rpow_pos_of_pos base.positive _
  refine quarticPacketPrices_of_splitStages baseSite m block U V Z W C Y₄ w0 c0
    base.δ positive fit K enough second third budget primary secondary mixed ?_
  obtain ⟨out,selected,price⟩ := QuarticComponentSolve.exists_weight fourth
  have equal : out = Y₄.weight := selected
  subst out
  intro b z hz
  exact ⟨(price b z hz).some.enlarge baseSite.positive.le positive.le enough enough⟩

#print axioms radialTerminal_of_exit_mean

set_option maxHeartbeats 4500000 in
/-- Assemble the final solve directly from the radial placements. The
normalized fourth tensor is observed before adding the secondary modes.
Its local jets already imply regularity on every maximal chart. -/
theorem registered_radial_terminal [DecidableEq L] {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (N deg count J₀ : ℕ)
    (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β)
    (enough : N+(nativeGridFeedbackDepth n stage-520)+5 ≤ J₀)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow)
    (radius cost coord : ℝ) (nn : 0 ≤ r) (radius_eq : r = radius*site.amplitude^par.β)
    (oneCoord : 1 ≤ coord)
    (inside : ∀ o, site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o)
    (t : ℝ) (ht : 0 < t/128)
    (thin : Real.sqrt (site.amplitude^blockExponent stage) ≤ t/128)
    (counts : ∀ x : M, (R x).packet.count ≤ count)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J₀ (R x).packet.window t B K)
    (raw : ∀ x : M, (R x).FourthReceipt J₀ count ⟨t/128,ht⟩ t cap γ slow)
    (rooms : ∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ Z joint)
    (frozen : ∀ x : M, ∀ k ≤ N, (R x).packet.FrozenAngularJets (deg+1+k) cost)
    (seed : NativeGridSeedCosts) (err : (seed.meanError 2:ℝ) = 3)
    (mov : (seed.meanMovement 2:ℝ) = 3)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
    (width : site.exponent = blockExponent stage + 2*par.β)
    (uLabel : U.label = sampledPrimaryLabel) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N (deg+1) count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    a ≤ (exists_registered_fourth_angular_threshold tensor site.atlas geometry p N deg count par
      mass joint rate value cap γ slow radius cost coord hr hγ).choose →
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) T.val) bill) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    ∀ (order : ℕ) (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1),
    (∀ i, ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).toContinuousLinearMap‖ ≤ coord ∧
      ‖(nativeMomentEuclidean (fun j ↦ arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
    ∀ (slots : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slots),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    ∀ (waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step))),
        Fin (atoms j.1 j.2).count) → ℝ),
    let W := secondarySiteLatticeWeight atoms prim waves
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    RadialTerminal site phase wave stage N U V Z W B := by
  intro a e p J w gain h₀ d geometry prices scalar step entry early base live T bill cheap paid prior
  have smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob T.val) ob.target := by
    intro ob ho
    refine mixed_fourth_zero_tensor_regular live U V Z gain⁻¹ ?_ ob ho
    intro o z hz
    obtain ⟨O,opened,hit,_,jet⟩ := paid o z hz
    exact ⟨O,opened,hit,jet.smooth⟩
  obtain ⟨reg,fit,E₀,kept,bumps,normal⟩ := registered_fourth_from_radial_cells R par N deg count J₀
    degree enough mass joint rate value cap γ slow hr hγ B K mpos oneSlow radius cost coord nn
    radius_eq oneCoord inside t ht thin counts rows raw rooms frozen seed err mov phase wave U V Z
    uLabel entry early bill cheap paid smooth prior
  refine ⟨reg,fit,E₀,kept,bumps,?_⟩
  intro order arity layout coordinates slots packets prim atoms waves W C zero mixed
  obtain ⟨receipt⟩ := normal order arity layout coordinates slots packets waves C zero mixed
  exact radialTerminal_of_exit_mean site phase wave stage N U V Z W C rfl zero
    (site.fourthExit_width par width).2 seed err.le mov.le receipt

#print axioms registered_radial_terminal

private theorem radial_append_order (A B : Weight) (k : ℕ)
    (ha : A.hasLetterOrder k) (hb : B.hasLetterOrder k) :
    (A.appendModes B).hasLetterOrder k := by
  intro i
  let J := Fin A.weight.count ⊕ Fin B.weight.count
  change ∃ P : Finset Key,
    Sum.elim A.label B.label ((Fintype.equivFin J).symm i) ∈ integerPrimaryWords P k
  cases (Fintype.equivFin J).symm i with
  | inl l => exact ha l
  | inr l => exact hb l

/-- Keep the installed partition. The original cubic labels and the
mixed cubic labels come from different quadratic inputs. -/
def radialFourthGrid (live : Site) (U V Z W C : Weight)
    (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (quadratic : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b))
    (cubic : Z.hasLetterOrder 3)
    (mixed : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      C.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) :
    RegisteredGridSpectrum live U (V.appendModes W) (Z.appendModes C) 2 L := by
  have first : U.hasLetterOrder 1 := by
    intro i
    rw [primary]
    let a : Key := .inl i.val
    exact ⟨{a},integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
      (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))⟩
  have second : V.hasLetterOrder 2 := by
    intro i
    obtain ⟨b,P,O,hit⟩ := quadratic i
    obtain ⟨word,_⟩ := Finset.mem_filter.mp (orientIntegerRows_subset _ hit)
    exact ⟨P,word⟩
  have extra : W.hasLetterOrder 2 := by
    intro i
    rw [fresh]
    let a : Key := .inr i.val
    have one : secondaryRegisterLabel i ∈ integerPrimaryWords {a} 1 :=
      integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
        (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))
    refine ⟨{a},?_⟩
    simpa only [add_zero] using integerPrimaryWords_add one (integerPrimaryWords_zero_mem {a} 1)
  have third : C.hasLetterOrder 3 := by
    intro i
    obtain ⟨b,P,O,hit⟩ := mixed i
    obtain ⟨word,_⟩ := Finset.mem_filter.mp (orientIntegerRows_subset _ hit)
    exact ⟨P,word⟩
  exact RegisteredGridSpectrum.on_rooms live U (V.appendModes W) (Z.appendModes C) 2 first
    (fun _ ↦ radial_append_order V W 2 second extra)
    (fun _ ↦ radial_append_order Z C 3 cubic third) id live.atlas.part
    (fun c ↦ live.atlas.subordinate c)

#print axioms radialFourthGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Row" => (Key →₀ ℤ)

private theorem secondary_two_coordinates {m : Row} (small : m.support.card ≤ 1)
    {a b : Key} (ne : a ≠ b) :
    m ≠ Finsupp.single a 1 - Finsupp.single b 1 ∧
    m ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
  constructor
  · intro eq
    subst m
    exact ne (Finset.card_le_one.mp small
      (show a ∈ _ from Finsupp.mem_support_iff.mpr (by simp [ne.symm]))
      (show b ∈ _ from Finsupp.mem_support_iff.mpr (by simp [ne])))
  · intro eq
    subst m
    exact ne (Finset.card_le_one.mp small
      (show a ∈ _ from Finsupp.mem_support_iff.mpr (by simp [ne.symm]))
      (show b ∈ _ from Finsupp.mem_support_iff.mpr (by simp [ne])))

variable {M «ι» : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key «ι» n M

/-- A secondary cubic frequency has exactly one old and one fresh
coordinate before folding, so no one-letter harmonic can be selected. -/
theorem secondary_cubic_support (L : Site) (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (zu : U.weight.mean = 0) (zw : W.weight.mean = 0)
    (b : «ι») (P : Finset Key) (O : Set X) (m : Row)
    (selected : m ∈ selectedReturnWordSet P 3 O (L.forcing U W U 1 b)) :
    2 ≤ m.support.card := by
  by_contra! tiny
  obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec selected
  let k := fun A : Weight ↦ A.carriers (L.phase b) (L.wavelength b)
  let g := fun A B : Weight ↦ physicalGramCoefficients (k A) (k B) (L.chart b) z u v
  have gone (l : Row) (small : l.support.card ≤ 1) :
      (g U W).1 l = 0 ∧ (g U W).2 l = 0 ∧ (g W U).1 l = 0 ∧ (g W U).2 l = 0 := by
    have left : (g U W).1 l = 0 ∧ (g U W).2 l = 0 := by
      refine physicalGram_zero_of_no_resonance (k U) (k W) (L.chart b) z u v l ?_
      rintro (_|i) (_|j) hu hw
      · exact (hu (realVelocityCoefficients_none_of_zero_mean _ zu (L.chart b) z u)).elim
      · exact (hu (realVelocityCoefficients_none_of_zero_mean _ zu (L.chart b) z u)).elim
      · exact (hw (realVelocityCoefficients_none_of_zero_mean _ zw (L.chart b) z v)).elim
      · change l ≠ U.label i - W.label j ∧ l ≠ U.label i + W.label j
        rw [old,fresh]
        exact secondary_two_coordinates small (a:=.inl i.val) (b:=.inr j.val) (by simp)
    refine ⟨left.1,left.2,physicalGram_zero_of_no_resonance (k W) (k U) (L.chart b) z u v l ?_⟩
    rintro (_|i) (_|j) hw hu
    · exact (hw (realVelocityCoefficients_none_of_zero_mean _ zw (L.chart b) z u)).elim
    · exact (hw (realVelocityCoefficients_none_of_zero_mean _ zw (L.chart b) z u)).elim
    · exact (hu (realVelocityCoefficients_none_of_zero_mean _ zu (L.chart b) z v)).elim
    · change l ≠ W.label i - U.label j ∧ l ≠ W.label i + U.label j
      rw [old,fresh]
      exact secondary_two_coordinates small (a:=.inr i.val) (b:=.inl j.val) (by simp)
  obtain ⟨a,c,d,f⟩ := gone m (by omega)
  have opp : (-m).support ⊆ m.support := by
    intro a ha
    simpa only [Finsupp.mem_support_iff,Finsupp.neg_apply,neg_ne_zero] using ha
  obtain ⟨p,q,r,s⟩ := gone (-m) ((Finset.card_le_card opp).trans (by omega))
  change foldedIntegerSource (-(g U W + g W U)) m ≠ 0 at active
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [a,c,d,f,p,q,r,s] at present

theorem secondary_cubic_zero (L : Site) (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (zw : W.weight.mean = 0) (b : «ι») (u v z : X) :
    (mixedChartLift L U W U 1).formalMean b (L.chart b) u v z = 0 := by
  let A := U.carriers (L.phase b) (L.wavelength b)
  let B := W.carriers (L.phase b) (L.wavelength b)
  have cross (x y : X) : (physicalGramCoefficients A B (L.chart b) z x y).1 0 = 0 := by
    refine (secondary_gram_misses U W (L.phase b) (L.wavelength b) (L.chart b) z x y 0 ?_).1
    intro i j _ active
    have left : secondaryRegisterCharge (A.slotLabel i) = 0 :=
      primary_slot_uncharged U (by rw [old]; exact secondaryRegisterCharge_primary)
        (L.phase b) (L.wavelength b) i
    have right : secondaryRegisterCharge (B.slotLabel j) = 1 := by
      cases j with
      | none => exact (active (realVelocityCoefficients_none_of_zero_mean _ zw (L.chart b) z y)).elim
      | some a =>
        change secondaryRegisterCharge (W.label a) = 1
        rw [fresh]
        exact secondaryRegisterCharge_secondary a
    change secondaryRegisterCharge 0 ≠ secondaryRegisterCharge (A.slotLabel i) -
      secondaryRegisterCharge (B.slotLabel j) ∧ secondaryRegisterCharge 0 ≠
      secondaryRegisterCharge (A.slotLabel i) + secondaryRegisterCharge (B.slotLabel j)
    norm_num [left,right]
  have right := (physicalGram_zero_transpose B A (L.chart b) z u v).trans (cross v u)
  change -((physicalGramCoefficients A B (L.chart b) z u v).1 0+
    (physicalGramCoefficients B A (L.chart b) z u v).1 0) = 0
  rw [cross u v,right]
  simp

variable {J S F : Type*} {q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J] [T2Space M] [CompactSpace M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite Key «ι» n M)) (phase : Key → M → ℝ) (wave : Key → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "R" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "grade" => quarticFeedbackBase m d

/-- The auxiliary cubic response has an empty physical mean list. -/
def secondaryCubicMeanData (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (zw : W.weight.mean = 0) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U W U 1 := by
  let means : Fin 0 → QuarticMeanField n M := fun a ↦ Fin.elim0 a
  have field : (finiteNormalMean Finset.univ means).field = (0 : M → Y) := by simp [finiteNormalMean]
  have formal := secondary_cubic_zero L U W old fresh zw
  have zeroJet (z : X) (k : ℕ) :
      Nonempty (QuarticComponentJet (fun _ : X ↦ (0:ℝ)) z k (L).δ 0) := by
    refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
    cases k with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ k => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
  refine { count := 0, summands := means, value := fun _ _ ↦ 0, error := fun _ _ _ ↦ 0,
           movement := ?_, remaining := ?_, paidPosition := ?_, paidError := ?_, jets := ?_ }
  · intro a z hz
    rw [field]
    have jets (k : ℕ) : ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : X →L[ℝ] Y)) z‖ = 0 := by
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    have free : meanObservationPrice (fun _ : X ↦ (0:Y)) z (grade 1) (L).δ = 0 := by
      simp [meanObservationPrice,jets]
    simpa only [Function.comp_def,Pi.zero_apply] using free.le
  · intro a z hz k hk u v
    refine ⟨univ,(fun t ↦ Fin.elim0 t),(fun _ ↦ (0:ℝ)),0,0,isOpen_univ,mem_univ _,?_,by simp,?_,?_⟩
    · intro t
      exact Fin.elim0 t
    · simpa only [formal,sub_zero] using zeroJet z k
    · simpa using zeroJet z k
  · intro a z hz
    simp only [mul_zero]
    exact mul_nonneg (rawCost.meanMovement 1).property
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  · intro a z hz k hk
    simp only [mul_zero]
    exact mul_nonneg (rawCost.meanError 1).property (Real.rpow_nonneg site.positive.le _)
  · intro l hl a z hz
    refine ⟨fun _ ↦ (0:ℝ),⟨by simp,?_⟩,?_⟩
    · simp only [Finset.sum_const_zero]
      have hδ : 0 ≤ (L).δ := Real.rpow_nonneg site.positive.le _
      exact (rawCost.mean l).value_nonneg site.positive.le hδ τ (l.val+1)
    · intro t
      exact Fin.elim0 t

@[simp] theorem secondaryCubicMeanData_count (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (zw : W.weight.mean = 0) :
    (secondaryCubicMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U W old fresh zw).count = 0 := rfl

#print axioms secondary_cubic_support
#print axioms secondary_cubic_zero
#print axioms secondaryCubicMeanData_count

section SecondaryExit

set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

include q j β basis r rawRates rawCost in
/-- The mixed cubic response needs no normal solve or one-letter
budget. A single total over the actual mixed slots suffices at grade m.
The returned labels identify the very same response in the radial rule. -/
theorem secondary_cubic_exit_prices {Cut : Type*} [Fintype Cut] (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (zu : U.weight.mean = 0) (zw : W.weight.mean = 0)
    (G : RegisteredGridSpectrum (L) U W U 1 Cut)
    (data : QuarticComponentData n «ι» G.count) (read : ∀ a, G.reads data a)
    (modes : Fin G.count → QuarticModeField n M)
    (ready : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a))
    (bill : ∀ b z, z ∈ site.obs b →
      (Real.sqrt site.amplitude)^3*(∑ a, data.packetValue b z a) ≤
        11*(site.amplitude^((((2:Fin 4).val:ℝ)+1)/2-1/40)*site.δ^(-3*((2:Fin 4).val:ℝ)/2)) ∧
      ∀ k ≤ m, (Real.sqrt site.amplitude)^3*(∑ a, data.packetError b z k a) ≤
        11*site.amplitude^(2+1/8:ℝ)) :
    ∃ C : Weight, C.weight.mean = 0 ∧ C.hasLetterOrder 3 ∧
      (∀ a, ∃ (b : «ι») (palette : Finset Key) (O : Set X),
        C.label a ∈ selectedReturnWordSet palette 3 O ((L).forcing U W U 1 b)) ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
        (quarticThirdForcing U.weight W.weight) C.weight site.reference (site.chart b) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 11 11) := by
  let mean := secondaryCubicMeanData (q:=q) j β basis site phase wave r m rawRates rawCost U W old fresh zw
  let normalField := finiteNormalMean Finset.univ mean.summands
  let priced := {data with meanValue := fun _ _ ↦ 0, meanError := fun _ _ _ ↦ 0}
  let C : Weight := ⟨QuarticWeight.fromComponents data.wavelength normalField modes,mixedGridLabel G.labels⟩
  have labels (a : Fin G.count) :
      ∃ (b : «ι») (palette : Finset Key) (O : Set X),
        mixedGridLabel G.labels a ∈ selectedReturnWordSet palette 3 O ((L).forcing U W U 1 b) := by
    let c := mixedGridCell G.labels a
    exact ⟨G.origin c,G.palette c,G.body c,(mixedGridIndex G.labels a).2.property⟩
  refine ⟨C,?_,G.hasLetterOrder data.wavelength normalField modes,labels,?_⟩
  · let empty : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
    change (finiteNormalMean Finset.univ empty).field = 0
    simp [finiteNormalMean]
  have full := RegisteredGridSpectrum.physical_mean (q:=q) site phase wave G j β basis
    r m rawRates rawCost mean priced read rfl rfl
  have enough := quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 1
  have normal : priced.MeanReady site.chart site.obs (quarticThirdForcing U.weight W.weight)
      site.reference site.σ site.δ m normalField := by
    intro b z hz
    obtain ⟨v,jet⟩ := full b z hz
    exact ⟨⟨v.1,fun k hk ↦ v.2 k (hk.trans (Nat.add_le_add_right enough 2))⟩,
      fun k hk ↦ jet k (hk.trans enough)⟩
  have all (a : Fin G.count) : priced.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a) := by
    obtain ⟨b,p,O,selected⟩ := labels a
    exact ready a (secondary_cubic_support L U W old fresh zu zw b p O _ selected)
  intro b z hz
  refine ⟨priced.weightPricesOfComponents (i:=2) normalField modes normal all ?_ b z hz⟩
  intro o y hy
  simpa only [priced,zero_add,abs_of_nonneg (Real.sqrt_nonneg _)] using bill o y hy

#print axioms secondary_cubic_exit_prices

include q j β basis r rawRates rawCost in
/-- All retained secondary cubic words are genuinely mixed. The
single mixed bill at exit therefore pays for the entire response,
even if the individual germs were constructed at the earlier width. -/
theorem secondary_cubic_of_mixed_exit_bill {Cut : Type*} [Fintype Cut] (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (zu : U.weight.mean = 0) (zw : W.weight.mean = 0)
    (G : RegisteredGridSpectrum (L) U W U 1 Cut)
    (data : QuarticComponentData n «ι» G.count) (read : ∀ a, G.reads data a)
    (modes : Fin G.count → QuarticModeField n M) (δ : ℝ) (fit : site.δ ≤ δ)
    (ready : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      data.ModeReady site.chart site.obs site.reference site.σ δ m a (modes a))
    (bill : quarticModeBill (L) 2 m (data.exitPrices δ site.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card)) :
    ∃ C : Weight, C.weight.mean = 0 ∧ C.hasLetterOrder 3 ∧
      (∀ a, ∃ (b : «ι») (palette : Finset Key) (O : Set X),
        C.label a ∈ selectedReturnWordSet palette 3 O ((L).forcing U W U 1 b)) ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
        (quarticThirdForcing U.weight W.weight) C.weight site.reference (site.chart b) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 11 11) := by
  have hp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδ := hp.trans_le fit
  let priced := data.exitPrices δ site.δ
  have all (a : Fin G.count) : 2 ≤ (mixedGridLabel G.labels a).support.card := by
    let cell := mixedGridCell G.labels a
    exact secondary_cubic_support L U W old fresh zu zw (G.origin cell) (G.palette cell)
      (G.body cell) _ (mixedGridIndex G.labels a).2.property
  have kept : (Finset.univ.filter fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) =
      (Finset.univ : Finset (Fin G.count)) := by
    ext a
    simp [all a]
  refine secondary_cubic_exit_prices (q:=q) j β basis site phase wave r m rawRates rawCost
    U W old fresh zu zw G priced read modes ?_ ?_
  · intro a ha b z hz
    obtain ⟨native,terms⟩ := ready a ha b z hz
    refine ⟨⟨native.1,fun i hi ↦
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le fit i) (norm_nonneg _)).trans
        (native.2 i hi)⟩,?_⟩
    intro k hk u v
    obtain ⟨g⟩ := terms k hk u v
    refine ⟨⟨g.transport,⟨g.jet.window,g.jet.isOpen,g.jet.mem,g.jet.reg,?_⟩,
      g.nonzero,g.demodulated⟩⟩
    have bound := mul_le_mul_of_nonneg_left g.jet.bound (pow_nonneg (div_nonneg hp.le hδ.le) k)
    rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ hδ.ne',← mul_assoc] at bound
    exact bound
  · intro b z hz
    have paid := bill b z hz
    rw [kept] at paid
    have large (x : ℝ) (hx : 0 ≤ x) : x ≤ 11*x :=
      le_mul_of_one_le_left hx (by norm_num)
    exact ⟨paid.1.trans (large _ (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_nonneg hp.le _))),fun k hk ↦ (paid.2 k hk).trans
        (large _ (Real.rpow_nonneg site.positive.le _))⟩

#print axioms secondary_cubic_of_mixed_exit_bill

/-- The cubic response can also be paid before exit.  If the split stage
was built with the empty secondary mean, keep its actual output (including
the indexing of its modes).  The observation at exit needs neither a second
inverse nor another choice of labels. -/
theorem RegisteredSplitStage.secondary_at_fourth_exit {Cut : Type*} [Fintype Cut]
    {U W : Weight} (par : PhysicalFeedbackParameters n r)
    (width : site.exponent = blockExponent r + 2*par.β)
    (A : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost U W U 1 Cut)
    (noMean : A.mean.count = 0) :
    let exitSite := (site.fourthExit r).withMaterialPhases phase wave
    A.output.weight.mean = 0 ∧ A.output.hasLetterOrder 3 ∧
      (∀ a, ∃ (b : «ι») (palette : Finset Key) (O : Set X),
        A.output.label a ∈ selectedReturnWordSet palette 3 O (exitSite.forcing U W U 1 b)) ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
        (quarticThirdForcing U.weight W.weight) A.output.weight site.reference
        (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude exitSite.δ 11 11) := by
  intro exitSite
  refine ⟨?_,A.spectrum.hasLetterOrder A.data.wavelength
    (finiteNormalMean Finset.univ A.mean.summands) A.modes,?_,?_⟩
  · have empty : (Finset.univ : Finset (Fin A.mean.count)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i _
      exact (Nat.not_lt_zero i.val) (i.isLt.trans_eq noMean)
    change (finiteNormalMean Finset.univ A.mean.summands).field = 0
    simp only [finiteNormalMean,empty,Finset.sum_empty]
  · intro a
    let t := mixedGridCell A.spectrum.labels a
    exact ⟨A.spectrum.origin t,A.spectrum.palette t,A.spectrum.body t,
      (mixedGridIndex A.spectrum.labels a).2.property⟩
  · obtain ⟨V,hV,priced⟩ := QuarticComponentSolve.exists_weight A.solve
    have fixed : V = A.output.weight := hV
    subst V
    have pos : 0 < exitSite.δ := Real.rpow_pos_of_pos site.positive _
    have fit : exitSite.δ ≤ site.δ := (site.fourthExit_width par width).2
    intro b z hz
    obtain ⟨before⟩ := priced b z hz
    exact ⟨(before.atNarrowerWidth site.positive pos fit (by norm_num)).enlarge
      site.positive.le pos.le (by norm_num) (by norm_num)⟩

#print axioms RegisteredSplitStage.secondary_at_fourth_exit
end SecondaryExit
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

private theorem registered_width_jet {x y C B : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (j : ℕ) (hC : 0 ≤ C) (bound : y^j * C ≤ B) : x^j * C ≤ B :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy j) hC).trans bound

private theorem registered_width_fee {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (j : ℕ) :
    y^(-3*(j:ℝ)/2) ≤ x^(-3*(j:ℝ)/2) := by
  rw [neg_mul, neg_div, Real.rpow_neg hx.le, Real.rpow_neg (hx.le.trans hxy)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (by positivity))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

/-- Reuse each carrier and the very same demodulation on its original
window. Only the weight of the k-th derivative has decreased. -/
private def registeredSlotAtWidth
    {Q : QuarticPacketFamily n M} {T : SymmetricTensorSection (I:=IM) (M:=M)}
    {F : M → Y} {μ x y : ℝ} {e : OpenPartialHomeomorph M X} {i : Fin 4}
    {a d z : X} {k : ℕ} {price : ℝ} (slot : QuarticPacketSlot Q T F μ y e i a d z k price)
    (hx : 0 ≤ x) (hxy : x ≤ y) : QuarticPacketSlot Q T F μ x e i a d z k price :=
  ⟨slot.window,slot.isOpen,slot.mem,slot.carrier,slot.principal,slot.transport,
    slot.nonzero,slot.demodulated,slot.meanFee,slot.transportFee,slot.meanRegular,
    slot.transportRegular,registered_width_jet hx hxy k (norm_nonneg _) slot.meanBound,
    fun j => registered_width_jet hx hxy k (norm_nonneg _) (slot.transportBound j),slot.total⟩

/-- All four velocity prices still fit after reducing the derivative
width. The scale in the degree bound occurs with a nonpositive power. -/
def QuarticPacketPrices.atSmallerWidth
    {Q : QuarticPacketFamily n M} {T : SymmetricTensorSection (I:=IM) (M:=M)}
    {F : M → Y} {e : OpenPartialHomeomorph M X} {z : X} {b : TransferBlock}
    {m : ℕ} {t μ h x y : ℝ} (prices : QuarticPacketPrices Q T F e z b m t μ h y)
    (hh : 0 ≤ h) (hx : 0 < x) (hxy : x ≤ y) : QuarticPacketPrices Q T F e z b m t μ h x := by
  have narrow {f : M → Y} {C : ℝ} (bound : NativePacketBound e z (m+2) y f C) :
      NativePacketBound e z (m+2) x f C :=
    ⟨bound.1,fun j hj => registered_width_jet hx.le hxy j (norm_nonneg _) (bound.2 j hj)⟩
  refine ⟨prices.K,prices.L,prices.nonnegative,prices.meanPrice,prices.packetPrice,prices.errorPrice,
    prices.velocityPrice,prices.comparisonPrice,fun i => narrow (prices.mean i),
    fun i j => narrow (prices.packet i j),?_,prices.error,?_⟩
  · intro i
    exact (prices.degree i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (registered_width_fee hx hxy i.val)
        (Real.rpow_nonneg hh _)) prices.nonnegative)
  · intro k hk i a d
    obtain ⟨slot⟩ := prices.slot k hk i a d
    exact ⟨registeredSlotAtWidth slot hx.le hxy⟩

/-- Changing the exit exponent preserves the whole physical family.
In particular its smoothing, reference and incident metric are unchanged. -/
theorem PhysicalQuarticPacketSolve.atFourthExit
    {«ι» : Type*} [Fintype «ι»] {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {b : ℕ → TransferBlock}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} {σ : ℝ} {r : ℕ}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (P : PhysicalFeedbackParameters n r)
    (solve : PhysicalQuarticPacketSolve A c s hs b g Fstar σ r P.β p) :
    PhysicalQuarticPacketSolve A c s hs b g Fstar σ r (fourthExitSlope r) p := by
  obtain ⟨Q,localPrices⟩ := solve
  refine ⟨Q,?_⟩
  intro a z hz
  obtain ⟨prices⟩ := localPrices a z hz
  exact ⟨prices.atSmallerWidth p.positive.le (Real.rpow_pos_of_pos p.positive _)
    (fourthExitSlope_width P p.positive p.small.le)⟩

#print axioms QuarticPacketPrices.atSmallerWidth
#print axioms PhysicalQuarticPacketSolve.atFourthExit

end CriticalEmbedding.Convergence
end
