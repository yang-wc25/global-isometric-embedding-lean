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

private theorem radial_transfer_mode_bill
    (live : Site) {N m : ℕ} (δ : ℝ)
    {A B : QuarticComponentData n L N} {keep : Fin N → Prop} [DecidablePred keep]
    (bill : quarticModeBill live 3 m (A.exitPrices δ live.δ) keep)
    (values : ∀ b z a, keep a → B.packetValue b z a = A.packetValue b z a)
    (errors : ∀ b z k a, keep a → B.packetError b z k a = A.packetError b z k a) :
    quarticModeBill live 3 m (B.exitPrices δ live.δ) keep := by
  intro b z hz
  constructor
  · refine le_trans (le_of_eq (congrArg (fun s : ℝ ↦
      (Real.sqrt live.amplitude)^((3:Fin 4).val+1)*s) ?_)) (bill b z hz).1
    exact Finset.sum_congr rfl fun a ha ↦ values b z a (Finset.mem_filter.mp ha).2
  · intro k hk
    refine le_trans (le_of_eq (congrArg (fun s : ℝ ↦
      (Real.sqrt live.amplitude)^((3:Fin 4).val+1)*s) ?_)) ((bill b z hz).2 k hk)
    exact Finset.sum_congr rfl fun a ha ↦
      congrArg (fun t : ℝ ↦ (live.δ/δ)^k*t) (errors b z k a (Finset.mem_filter.mp ha).2)

set_option maxHeartbeats 8000000 in
/-- Join the two independently solved parts of the fourth spectrum. Each
field, phase and price is read from the table for its actual support. The
exit changes the derivative prices but preserves the installed partition. -/
theorem radialFourthGrid_of_paid_modes (live : Site) (stage m : ℕ) (U V Z W C : Weight)
    (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (quadratic : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b))
    (cubic : Z.hasLetterOrder 3)
    (mixed : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      C.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) :
    let G := radialFourthGrid live U V Z W C primary fresh quadratic cubic mixed
    let exitSite := live.fourthExit stage
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    let many := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    ∀ harm mix : QuarticComponentData n L G.count,
    (∀ a, single a → G.reads harm a ∧ ∃ P : QuarticModeField n M,
      harm.ModeReady live.chart live.obs live.reference live.σ live.δ m a P) →
    (∀ a, many a → G.reads mix a ∧ ∃ P : QuarticModeField n M,
      mix.ModeReady live.chart live.obs live.reference live.σ live.δ m a P) →
    quarticModeBill exitSite 3 m (harm.exitPrices live.δ exitSite.δ) single →
    quarticModeBill exitSite 3 m (mix.exitPrices live.δ exitSite.δ) many →
    ∃ G₄ : RegisteredGridSpectrum exitSite U (V.appendModes W) (Z.appendModes C) 2 L,
    ∃ data : QuarticComponentData n L G₄.count, (∀ a, G₄.reads data a) ∧
    ∃ modes : Fin G₄.count → QuarticModeField n M,
      (∀ a, data.ModeReady live.chart live.obs live.reference live.σ live.δ m a (modes a)) ∧
      quarticModeBill exitSite 3 m (data.exitPrices live.δ exitSite.δ)
        (fun a ↦ (mixedGridLabel G₄.labels a).support.card ≤ 1) ∧
      quarticModeBill exitSite 3 m (data.exitPrices live.δ exitSite.δ)
        (fun a ↦ 2 ≤ (mixedGridLabel G₄.labels a).support.card) := by
  intro G exitSite single many harm mix small large one rest
  let G₄ : RegisteredGridSpectrum exitSite U (V.appendModes W) (Z.appendModes C) 2 L :=
    ⟨G.origin,G.palette,G.body,G.partition,G.support,G.carries⟩
  let data : QuarticComponentData n L G.count := {
    wavelength := fun a ↦ if many a then mix.wavelength a else harm.wavelength a
    carrier := fun b a ↦ if many a then mix.carrier b a else harm.carrier b a
    principal := fun b a ↦ if many a then mix.principal b a else harm.principal b a
    meanValue := harm.meanValue
    meanError := harm.meanError
    packetValue := fun b z a ↦ if many a then mix.packetValue b z a else harm.packetValue b z a
    packetError := fun b z k a ↦ if many a then mix.packetError b z k a else harm.packetError b z k a }
  have short (a : Fin G.count) (h : ¬ many a) : single a := by
    change ¬ 2 ≤ (mixedGridLabel G.labels a).support.card at h
    change (mixedGridLabel G.labels a).support.card ≤ 1
    omega
  have apart (a : Fin G.count) (h : single a) : ¬ many a :=
    Nat.not_le.mpr (Nat.lt_succ_of_le h)
  have point (a : Fin G.count) :
      G.reads data a ∧ ∃ P : QuarticModeField n M,
        data.ModeReady live.chart live.obs live.reference live.σ live.δ m a P := by
    by_cases h : many a
    · simpa only [RegisteredGridSpectrum.reads,QuarticComponentData.ModeReady,data,if_pos h]
        using large a h
    · simpa only [RegisteredGridSpectrum.reads,QuarticComponentData.ModeReady,data,if_neg h]
        using small a (short a h)
  refine ⟨G₄,data,fun a ↦ (point a).1,fun a ↦ (point a).2.choose,
    fun a ↦ (point a).2.choose_spec,?_,?_⟩
  · exact radial_transfer_mode_bill exitSite (B:=data) live.δ one
      (fun _ _ a h ↦ if_neg (apart a h)) (fun _ _ _ a h ↦ if_neg (apart a h))
  · exact radial_transfer_mode_bill exitSite (B:=data) live.δ rest
      (fun _ _ _ h ↦ if_pos h) (fun _ _ _ _ h ↦ if_pos h)

#print axioms radialFourthGrid_of_paid_modes

set_option maxHeartbeats 8000000 in
/-- Earlier mode bills suffice for the same assembled fourth grid. -/
theorem radialFourthGrid_of_earlier_modes (live : Site) (stage m : ℕ) (U V Z W C : Weight)
    (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (quadratic : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b))
    (cubic : Z.hasLetterOrder 3)
    (mixed : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      C.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) :
    let G := radialFourthGrid live U V Z W C primary fresh quadratic cubic mixed
    let exitSite := live.fourthExit stage
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    let many := fun a : Fin G.count ↦ 2 ≤ (mixedGridLabel G.labels a).support.card
    ∀ harm mix : QuarticComponentData n L G.count,
    (∀ a, single a → G.reads harm a ∧ ∃ P : QuarticModeField n M,
      harm.ModeReady live.chart live.obs live.reference live.σ live.δ m a P) →
    (∀ a, many a → G.reads mix a ∧ ∃ P : QuarticModeField n M,
      mix.ModeReady live.chart live.obs live.reference live.σ live.δ m a P) →
    quarticModeBill live 3 m harm single →
    quarticModeBill live 3 m mix many →
    exitSite.δ ≤ live.δ →
    ∃ G₄ : RegisteredGridSpectrum exitSite U (V.appendModes W) (Z.appendModes C) 2 L,
    ∃ data : QuarticComponentData n L G₄.count, (∀ a, G₄.reads data a) ∧
    ∃ modes : Fin G₄.count → QuarticModeField n M,
      (∀ a, data.ModeReady live.chart live.obs live.reference live.σ live.δ m a (modes a)) ∧
      quarticModeBill exitSite 3 m (data.exitPrices live.δ exitSite.δ)
        (fun a ↦ (mixedGridLabel G₄.labels a).support.card ≤ 1) ∧
      quarticModeBill exitSite 3 m (data.exitPrices live.δ exitSite.δ)
        (fun a ↦ 2 ≤ (mixedGridLabel G₄.labels a).support.card) := by
  intro G exitSite single many harm mix small large one rest fit
  exact radialFourthGrid_of_paid_modes live stage m U V Z W C primary fresh quadratic cubic mixed
    harm mix small large (one.radial_exit (stage:=stage) fit le_rfl)
    (rest.radial_exit (stage:=stage) fit le_rfl)

#print axioms radialFourthGrid_of_earlier_modes

/-- A finite list of closed supports cannot introduce a new letter
arbitrarily near a set that misses every carrier of that letter. -/
private theorem radial_occupied_near (A : Weight) (B : Set M) :
    ∃ O : Set M, IsOpen O ∧ B ⊆ O ∧ A.occupiedLetters O ⊆ A.occupiedLetters B := by
  let body := fun a ↦ tsupport (A.weight.realField a) ∪ tsupport (A.weight.imagField a)
  let keep := fun a ↦ {y : M | y ∈ body a → ∃ x ∈ B, x ∈ body a}
  have opened (a : Fin A.weight.count) : IsOpen (keep a) := by
    by_cases hit : ∃ x ∈ B, x ∈ body a
    · have eq : keep a = univ := Set.eq_univ_of_forall (fun _ _ ↦ hit)
      rw [eq]
      exact isOpen_univ
    · have eq : keep a = (body a)ᶜ := by
        ext y
        exact ⟨fun h hy ↦ hit (h hy),fun h hy ↦ (h hy).elim⟩
      rw [eq]
      exact ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl
  refine ⟨⋂ a, keep a,isOpen_iInter_of_finite opened,?_,?_⟩
  · intro x hx
    exact Set.mem_iInter.mpr fun _ hit ↦ ⟨x,hx,hit⟩
  · intro l hl
    obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨_,y,hy,active⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Set.mem_iInter.mp hy a) active⟩,letter⟩

/-- The cross term uses exactly the two inputs at the point of observation.
Shrink the chart to exclude all missing carriers before reading the actual
folded source. This also covers a zero source value on the boundary. -/
theorem radial_cross_occupied_letters (live : Site) (U W C : Weight)
    (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (uses : live.uses C (live.forcing U W U 1)) (B : Set M) :
    C.occupiedLetters B ⊆ U.occupiedLetters B ∪ W.occupiedLetters B := by
  have first : U.hasLetterOrder 1 := by
    intro i
    rw [primary]
    let a : Key := .inl i.val
    exact ⟨{a},integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
      (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))⟩
  have second : W.hasLetterOrder 2 := by
    intro i
    rw [fresh]
    let a : Key := .inr i.val
    have one : secondaryRegisterLabel i ∈ integerPrimaryWords {a} 1 :=
      integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
        (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))
    refine ⟨{a},?_⟩
    simpa only [add_zero] using integerPrimaryWords_add one (integerPrimaryWords_zero_mem {a} 1)
  obtain ⟨R,opR,subR,old⟩ := radial_occupied_near U B
  obtain ⟨T,opT,subT,freshLetters⟩ := radial_occupied_near W B
  let p := U.occupiedLetters B ∪ W.occupiedLetters B
  have left : U.occupiedLetters R ⊆ p := fun _ h ↦ Finset.mem_union.mpr (Or.inl (old h))
  have right : W.occupiedLetters T ⊆ p := fun _ h ↦ Finset.mem_union.mpr (Or.inr (freshLetters h))
  intro l hl
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_,x,hx,active⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,pos⟩ := live.atlas.part.exists_pos_of_mem (mem_univ x)
  let e := live.chart b
  have hit : x ∈ e.source := live.atlas.subordinate b (subset_tsupport (live.atlas.part b) pos.ne')
  let O := e.target ∩ (e.symm : X → M) ⁻¹' (R ∩ T)
  have op : IsOpen O := e.isOpen_inter_preimage_symm (opR.inter opT)
  have here : e x ∈ O := ⟨e.map_source hit,by
    change e.symm (e x) ∈ R ∩ T
    rw [e.left_inv hit]
    exact ⟨subR hx,subT hx⟩⟩
  have word := grid_returned_label live C U W U 1 p b O (uses b O op inter_subset_left)
    (fun y hy u ↦ U.velocity_of_occupiedLetters first live b y u R hy.2.1 left)
    (fun _ y hy u ↦ W.velocity_of_occupiedLetters second live b y u T hy.2.2 right)
    (fun bad ↦ by omega) (e x) here a (by
      change e.symm (e x) ∈ _
      rw [e.left_inv hit]
      exact active)
  exact (integerPrimaryWords_support_mass word).1 letter

#print axioms radial_cross_occupied_letters

private theorem radial_append_letters (A D : Weight) (B : Set M) :
    (A.appendModes D).occupiedLetters B ⊆ A.occupiedLetters B ∪ D.occupiedLetters B := by
  intro l hl
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_,x,hx,active⟩ := Finset.mem_filter.mp ha
  refine Convergence.appended_label_at A D x
    (fun row ↦ l ∈ row.support → l ∈ A.occupiedLetters B ∪ D.occupiedLetters B) ?_ ?_ a active letter
  · intro t h ht
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,h⟩,ht⟩))
  · intro t h ht
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,h⟩,ht⟩))

/-- Follow the already placed quadratic and cubic fields through their
original two windows. The fresh letters of the mixed cubic use the
unexpanded observation region, even if the cubic grid was different. -/
theorem radial_fourth_palette_pullback {I : Type*} (live : Site) (U V Z W C : Weight)
    (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (room w₂ w₃ : I → Set M)
    (second : V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (uses : live.uses C (live.forcing U W U 1)) (B : Set M) :
    occupiedFeedbackPalette U (V.appendModes W) (Z.appendModes C) 2 B ⊆
      U.occupiedLetters (returnSourceRegion room w₂ (returnSourceRegion room w₃ B)) ∪
        W.occupiedLetters B := by
  have old := occupiedFeedbackPalette_pullback U V Z room w₂ w₃ second third B 2
  have cross := radial_cross_occupied_letters live U W C primary fresh uses B
  change U.occupiedLetters B ∪ (if 1 ≤ (2:ℕ) then V.occupiedLetters B else ∅) ∪
    (if 2 ≤ (2:ℕ) then Z.occupiedLetters B else ∅) ⊆ _ at old
  change U.occupiedLetters B ∪ (if 1 ≤ (2:ℕ) then (V.appendModes W).occupiedLetters B else ∅) ∪
    (if 2 ≤ (2:ℕ) then (Z.appendModes C).occupiedLetters B else ∅) ⊆ _
  rw [if_pos (by decide : 1 ≤ (2:ℕ)),if_pos le_rfl] at old ⊢
  intro l hl
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hl with first | last
  · rcases Finset.mem_union.mp first with hu | hv
    · exact Or.inl (old (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hu)))))
    · rcases Finset.mem_union.mp (radial_append_letters V W B hv) with h | h
      · exact Or.inl (old (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))))
      · exact Or.inr h
  · rcases Finset.mem_union.mp (radial_append_letters Z C B last) with h | h
    · exact Or.inl (old (Finset.mem_union.mpr (Or.inr h)))
    · rcases Finset.mem_union.mp (cross h) with hu | hw
      · exact Or.inl (old (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hu)))))
      · exact Or.inr hw

#print axioms radial_fourth_palette_pullback

set_option maxHeartbeats 8000000 in
/-- Count the installed fourth slots from the two actual alphabets.
The old price pays for two changes of support, the fresh price for the
current cell. Repeated labels in distinct cells still count separately. -/
theorem radialFourthGrid_slot_count {I : Type*} (live : Site) (U V Z W C : Weight)
    (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (quadratic : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b))
    (cubic : Z.hasLetterOrder 3)
    (mixed : ∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      C.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b))
    (room w₂ w₃ : I → Set M)
    (second : V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (uses : live.uses C (live.forcing U W U 1))
    (cells : Finset L) (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let G := radialFourthGrid live U V Z W C primary fresh quadratic cubic mixed
    let B := fun c ↦ tsupport (live.atlas.part c)
    let price := (a+b)*live.amplitude^(-max u v)
    (∀ c ∈ cells, ((U.occupiedLetters
      (returnSourceRegion room w₂ (returnSourceRegion room w₃ (B c)))).card:ℝ) ≤
      a*live.amplitude^(-u)) →
    (∀ c ∈ cells, ((W.occupiedLetters (B c)).card:ℝ) ≤ b*live.amplitude^(-v)) →
    (∀ c ∈ cells, ((G.palette c).card:ℝ) ≤ price) ∧
    ∀ slots : Finset (Fin G.count), (∀ t ∈ slots, mixedGridCell G.labels t ∈ cells) →
      slots.card ≤ cells.card * (1+2*⌊price⌋₊)^4 ∧
      ((∀ t ∈ slots, (mixedGridLabel G.labels t).support.card ≤ 1) →
        slots.card ≤ cells.card * (8*⌊price⌋₊)) := by
  intro G B price old extra
  have alphabet (c : L) :
      G.palette c = occupiedFeedbackPalette U (V.appendModes W) (Z.appendModes C) 2 (B c) := by
    let e := live.chart c
    have back : e.symm '' (e '' B c) = B c := by
      ext x
      constructor
      · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
        rw [e.left_inv (live.atlas.subordinate c hz)]
        exact hz
      · exact fun hx ↦ ⟨e x,⟨x,hx,rfl⟩,e.left_inv (live.atlas.subordinate c hx)⟩
    exact congrArg (occupiedFeedbackPalette U (V.appendModes W) (Z.appendModes C) 2) back
  have cap (c : L) (hc : c ∈ cells) : ((G.palette c).card:ℝ) ≤ price := by
    rw [alphabet c]
    have sub := radial_fourth_palette_pullback live U V Z W C primary fresh room w₂ w₃
      second third uses (B c)
    exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans
      (Convergence.marked_union_count _ _ live.positive live.small ha hb (old c hc) (extra c hc))
  have floorCap (c : L) (hc : c ∈ cells) : (G.palette c).card ≤ ⌊price⌋₊ :=
    Nat.le_floor (cap c hc)
  refine ⟨cap,?_⟩
  intro slots used
  refine ⟨G.count_over_rooms slots cells used floorCap,?_⟩
  intro one
  calc
    _ ≤ ∑ c ∈ cells, 8*(G.palette c).card := G.harmonic_count slots cells one used
    _ ≤ ∑ _c ∈ cells, 8*⌊price⌋₊ :=
      Finset.sum_le_sum fun c hc ↦ Nat.mul_le_mul_left _ (floorCap c hc)
    _ = _ := by simp [Finset.sum_const]

#print axioms radialFourthGrid_slot_count

section RadialFourthMixedCells

set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {q : ℕ} {J F S₄ : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S₄] [InnerProductSpace ℝ S₄] [FiniteDimensional ℝ S₄]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (live : MixedPhysicalSite (ℕ ⊕ ℕ) L n M) (m : ℕ) (U V Z W C : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
  (primary : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
  (quadratic : ∀ i, ∃ (b : L) (palette : Finset (ℕ ⊕ ℕ)) (O : Set (CriticalEmbedding.E n)),
    V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b))
  (cubic : Z.hasLetterOrder 3)
  (mixed : ∀ i, ∃ (b : L) (palette : Finset (ℕ ⊕ ℕ)) (O : Set (CriticalEmbedding.E n)),
    C.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b))
  (j : S₄ ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (shape : L → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) L S₄ F n q)
  (inverse : MixedInverseRates) (depth : ℕ)

local notation "grid₄" => (radialFourthGrid live U V Z W C primary fresh quadratic cubic mixed)
local notation "cell₄" => (mixedGridCell (grid₄).labels)
local notation "many₄" => (fun a : Fin (grid₄).count ↦ 2 ≤ (mixedGridLabel (grid₄).labels a).support.card)
local notation "single₄" => (fun a : Fin (grid₄).count ↦ (mixedGridLabel (grid₄).labels a).support.card ≤ 1)
local notation "raw₄" => (mixedGridWord live (grid₄).labels (grid₄).origin shape)
local notation "mask₄" => (fun (a : Fin (grid₄).count) (y : X) ↦
  (grid₄).partition (cell₄ a) ((live.chart (raw₄ a).source).symm y))
local notation "words₄" => (fun a : Fin (grid₄).count ↦
  (raw₄ a).withFoldedSource j live U (V.appendModes W) (Z.appendModes C) 2 (mask₄ a))
local notation "fees₄" => (mixedUnitFees (κ:=Key) («ι»:=L) (q:=q) (M:=M) j dual basis inverse m depth)
local notation "data₄" => (mixedComponentData words₄ j live.chart depth m live.slope live.amplitude
  (fees₄).1 (fees₄).2 (live.transition m) live.δ (fun _ _ ↦ 0) (fun _ _ _ ↦ 0))

/-- Purchase only the mixed labels on the installed fourth grid. Both
quadratures are supported in the actual partition cell, with the same
native price. The forcing includes the two appended lists. -/
theorem radialFourthGrid_mixed_entries
    (geom : ∀ a, many₄ a → inverse.words j dual basis (words₄ a) (live.chart (words₄ a).source)
      live.G live.slope live.amplitude (m+3+depth))
    (inside : ∀ a, many₄ a → (grid₄).body (cell₄ a) ⊆ (words₄ a).domain)
    (inWindow : ∀ a, many₄ a → (live.chart (words₄ a).source).symm '' (words₄ a).outerBody ⊆
      live.window (words₄ a).source)
    (band : ∀ a, many₄ a → 0 < (words₄ a).determinant ∧ live.amplitude^(words₄ a).exponent ≤ 1) :
    ∀ a, many₄ a → (grid₄).reads data₄ a ∧ ∃ P : QuarticModeField n M,
      (data₄).ModeReady live.chart live.obs live.reference live.σ live.δ m a P ∧
      (∀ b z, z ∈ live.obs b → NativePacketBound (live.chart b) z (m+2) live.δ P.imagField
        ((data₄).packetValue b z a)) ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ tsupport ((grid₄).partition (cell₄ a)) := by
  intro a ha
  let G := grid₄
  let words := words₄
  let D₀ := words a
  let fees := fees₄
  have geo := geom a ha
  constructor
  · intro b z hz u v
    refine mixedGrid_observed_principal live j U (V.appendModes W) (Z.appendModes C) 2
      G.partition G.labels G.origin shape a ?_ b z u v hz
    intro x hx
    obtain ⟨target,body⟩ := G.carries (cell₄ a) x hx
    exact ⟨target,inside a ha body⟩
  have outer : D₀.body ⊆ D₀.outerBody :=
    mixedWordBody_subset D₀.forcing geo.compact.isClosed geo.input.2.2.1
  have target : D₀.body ⊆ (live.chart D₀.source).target :=
    outer.trans (geo.sampledBody.trans (geo.sample.trans geo.inChart))
  have carried : (live.chart D₀.source).symm '' D₀.body ⊆ tsupport (G.partition (cell₄ a)) :=
    mixedFoldedBody_subset_partition (raw₄ a) j live U (V.appendModes W) (Z.appendModes C) 2
      G.partition (cell₄ a) (mask₄ a) (fun _ _ h ↦ h) target
  have buy := mixedUnitFees_spec (κ:=Key) («ι»:=L) (q:=q) (M:=M) j dual basis inverse m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans buy.1
  have kk : 0 ≤ fees.2 := buy.2.1
  have hw : 0 < live.amplitude^D₀.exponent := Real.rpow_pos_of_pos live.positive _
  have hd : 0 < D₀.determinant := (band a ha).1
  have hs : 0 ≤ D₀.seed := geo.seed_pos.le
  have hv : 0 ≤ D₀.velocity depth live.slope live.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.velocity,integerReturnRawVelocity]
    positivity
  have he : 0 ≤ D₀.error depth live.amplitude fees.1 fees.2 := by
    dsimp [MixedIntegerWord.error,integerReturnRawError]
    positivity
  have paid := buy.2.2 D₀ (live.chart D₀.source)
    (nativeChart_mem_maximalAtlas (live.atlas.smoothChart _) _ _) live.G
    (contMDiff_const_rescale live.reference live.smooth (live.scale:ℝ)⁻¹) live.slope live.amplitude
    live.slope_ne live.positive hd (band a ha).2 geo
  have ready := mixedPurchasedPiece_ready words j live.atlas live.window live.closed live.inside
    live.center live.scale live.smallScale live.reference live.smooth m depth live.slope live.amplitude
    fees.1 fees.2 live.δ (Real.rpow_pos_of_pos live.positive _)
    (Real.rpow_le_one live.positive.le live.small live.exponent_nonneg)
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) a geo.openDomain geo.inChart
    (geo.compact.of_isClosed_subset isClosed_closure outer) (outer.trans geo.sampledBody) geo.sample
    ((Set.image_mono outer).trans (inWindow a ha)) hv he paid
  exact ⟨paid.some.mode,ready.1,fun b z hz ↦ (ready.2 b z hz).2,
    (union_subset paid.some.realSupport paid.some.imagSupport).trans carried⟩

#print axioms radialFourthGrid_mixed_entries

/-- Keep the harmonic data on their own slots and obtain all of the
mixed fields from the fourth source. The terminal mean remains the one
already selected by the radial return. -/
theorem radialFourthGrid_of_purchased_mixed (stage : ℕ)
    (geom : ∀ a, many₄ a → inverse.words j dual basis (words₄ a) (live.chart (words₄ a).source)
      live.G live.slope live.amplitude (m+3+depth))
    (inside : ∀ a, many₄ a → (grid₄).body (cell₄ a) ⊆ (words₄ a).domain)
    (inWindow : ∀ a, many₄ a → (live.chart (words₄ a).source).symm '' (words₄ a).outerBody ⊆
      live.window (words₄ a).source)
    (band : ∀ a, many₄ a → 0 < (words₄ a).determinant ∧ live.amplitude^(words₄ a).exponent ≤ 1)
    (harm : QuarticComponentData n L (grid₄).count)
    (one : ∀ a, single₄ a → (grid₄).reads harm a ∧ ∃ P : QuarticModeField n M,
      harm.ModeReady live.chart live.obs live.reference live.σ live.δ m a P) :
    let exitSite := live.fourthExit stage
    quarticModeBill exitSite 3 m (harm.exitPrices live.δ exitSite.δ) single₄ →
    quarticModeBill exitSite 3 m ((data₄).exitPrices live.δ exitSite.δ) many₄ →
    ∃ G₄ : RegisteredGridSpectrum exitSite U (V.appendModes W) (Z.appendModes C) 2 L,
    ∃ data : QuarticComponentData n L G₄.count, (∀ a, G₄.reads data a) ∧
    ∃ modes : Fin G₄.count → QuarticModeField n M,
      (∀ a, data.ModeReady live.chart live.obs live.reference live.σ live.δ m a (modes a)) ∧
      quarticModeBill exitSite 3 m (data.exitPrices live.δ exitSite.δ)
        (fun a ↦ (mixedGridLabel G₄.labels a).support.card ≤ 1) ∧
      quarticModeBill exitSite 3 m (data.exitPrices live.δ exitSite.δ)
        (fun a ↦ 2 ≤ (mixedGridLabel G₄.labels a).support.card) := by
  intro exitSite small large
  have purchase := radialFourthGrid_mixed_entries live m U V Z W C primary fresh quadratic cubic
    mixed j dual basis shape inverse depth geom inside inWindow band
  refine radialFourthGrid_of_paid_modes live stage m U V Z W C primary fresh quadratic cubic mixed
    harm data₄ one ?_ small large
  intro a ha
  obtain ⟨read,P,ready,_,_⟩ := purchase a ha
  exact ⟨read,P,ready⟩

#print axioms radialFourthGrid_of_purchased_mixed

private theorem radial_fourth_active_count {h A B p t : ℝ} {N R : ℕ}
    (hh : 0 < h) (one : h ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0 ≤ p)
    (cuts : (R:ℝ) ≤ B*h^(-t)) (size : N ≤ R*(1+2*⌊A*h^(-p)⌋₊)^4) :
    (N:ℝ) ≤ B*(1+2*A)^4*h^(-(t+((4:ℕ):ℝ)*p)) := by
  let K := ⌊A*h^(-p)⌋₊
  have floor : (K:ℝ) ≤ A*h^(-p) := Nat.floor_le (mul_nonneg ha (Real.rpow_nonneg hh.le _))
  have enlarge : 1 ≤ h^(-p) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh one (show -p ≤ (0:ℝ) by linarith)
  have linear : 1+2*(K:ℝ) ≤ (1+2*A)*h^(-p) := by linarith only [floor,enlarge]
  have fourth : (1+2*(K:ℝ))^4 ≤ (1+2*A)^4*h^(-(((4:ℕ):ℝ)*p)) := by
    apply (pow_le_pow_left₀ (by positivity) linear 4).trans_eq
    rw [mul_pow,← Real.rpow_natCast (h^(-p)) 4,← Real.rpow_mul hh.le]
    congr 2 <;> ring
  have base : (N:ℝ) ≤ (R:ℝ)*(1+2*(K:ℝ))^4 := by exact_mod_cast size
  apply (base.trans (mul_le_mul cuts fourth (by positivity)
    (mul_nonneg hb (Real.rpow_nonneg hh.le _)))).trans_eq
  rw [show -(t+((4:ℕ):ℝ)*p) = -t + -(((4:ℕ):ℝ)*p) by ring,Real.rpow_add hh]
  ring

/-- Price the fourth mixed sum using exactly the nonsingleton slots.
Reindexing both ledgers by this finite set allows the ordinary mixed
inverse estimates to be used without requiring a determinant or a
velocity estimate for any discarded slot. -/
theorem radialFourthGrid_mixed_bill_of_rates {I : Type*}
    (room w₂ w₃ : I → Set M)
    (second : V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (uses : live.uses C (live.forcing U W U 1))
    (a b u v : ℝ≥0) (c : MixedStageRates)
    (old : ∀ t, ((U.occupiedLetters (returnSourceRegion room w₂
      (returnSourceRegion room w₃ (tsupport (live.atlas.part t))))).card:ℝ) ≤
        (a:ℝ)*live.amplitude^(-(u:ℝ)))
    (extra : ∀ t, ((W.occupiedLetters (tsupport (live.atlas.part t))).card:ℝ) ≤
      (b:ℝ)*live.amplitude^(-(v:ℝ)))
    (cuts : ∀ x, (((grid₄).partition.fintsupport x).card:ℝ) ≤
      (c.cut:ℝ)*live.amplitude^(-c.cutLoss))
    (geom : ∀ t, many₄ t → inverse.words j dual basis (words₄ t) (live.chart (words₄ t).source)
      live.G live.slope live.amplitude (m+3+depth))
    (band : ∀ t, many₄ t → let w := live.amplitude^(words₄ t).exponent
      live.δ ≤ w ∧ w ≤ 1 ∧ 0 < (words₄ t).determinant ∧
      live.δ^(1/2:ℝ) ≤ c.determinant*(words₄ t).determinant ∧
      w/(Real.sqrt w*(words₄ t).determinant) ≤ c.determinant*live.amplitude^c.gap)
    (seed : ∀ t, many₄ t → (words₄ t).seed ≤
      (c.seed:ℝ)*live.amplitude^(-c.seedLoss)*live.δ^(-3*((2:Fin 3).val:ℝ)/2))
    (long : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (small : (fees₄).1*((c.determinant:ℝ)*live.amplitude^c.gap) ≤ 1)
    (price : mixedReturnFitsFour (q:=q) j dual basis live inverse c m depth 2
      ((a:ℝ)+b) (max (u:ℝ) (v:ℝ))) :
    quarticModeBill live 3 m data₄ many₄ := by
  classical
  let G := grid₄
  let kept := Finset.univ.filter many₄
  let e := (Fintype.equivFin ↥kept).symm
  let pick := fun t ↦ (e t).val
  let family := fun t ↦ words₄ (pick t)
  let fees := fees₄
  have injective : Function.Injective pick := fun _ _ h ↦ e.injective (Subtype.ext h)
  have valid (t) : many₄ (pick t) := (Finset.mem_filter.mp (e t).property).2
  have reindex (f : Fin G.count → ℝ) : (∑ t ∈ kept, f t) = ∑ t, f (pick t) := by
    rw [← Finset.sum_attach kept f]
    exact (e.sum_comp (fun t : ↥kept ↦ f t.val)).symm
  have supports (t) :
      (live.chart (family t).source).symm '' (family t).body ⊆
        tsupport (G.partition (cell₄ (pick t))) := by
    have geo := geom _ (valid t)
    have outer : (family t).body ⊆ (family t).outerBody :=
      mixedWordBody_subset (family t).forcing geo.compact.isClosed geo.input.2.2.1
    exact mixedFoldedBody_subset_partition (raw₄ (pick t)) j live U (V.appendModes W)
      (Z.appendModes C) 2 G.partition (cell₄ (pick t)) (mask₄ (pick t)) (fun _ _ h ↦ h)
      (outer.trans (geo.sampledBody.trans (geo.sample.trans geo.inChart)))
  have unit := mixedUnitFees_spec (κ:=Key) («ι»:=L) (q:=q) (M:=M) j dual basis inverse m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans unit.1
  have kk : 0 ≤ fees.2 := unit.2.1
  have hT : 0 ≤ live.transition m :=
    zero_le_one.trans (live.atlas.integerPacketTransitionCost_spec live.window live.closed live.inside m).1
  have hv : 0 < live.δ := Real.rpow_pos_of_pos live.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (live.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice,packetTransitionPrice]
    positivity
  have nonnegE : 0 ≤ mixedLastPrice (live.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice,packetTransportPrice]
    positivity
  let B := (c.cut:ℝ)*(1+2*((a:ℝ)+b))^4*c.seed
  obtain ⟨tight,_,_,discount⟩ := price
  have discounted (x y : ℝ) (hx : 0 ≤ x) (hf : (x+y)*live.amplitude^(3/160:ℝ) ≤ 1) :
      y*live.amplitude^(3/160:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hx) (Real.rpow_nonneg live.positive.le _)).trans hf
  intro o z hz
  let active := activeIntegerPacketModes live.chart (fun t ↦ (family t).source)
    (fun t ↦ (family t).body) o z
  let cells := G.partition.fintsupport ((live.chart o).symm z)
  have used : ∀ t ∈ active.image pick, cell₄ t ∈ cells := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact (G.partition.mem_fintsupport_iff _ _).mpr (supports s (Finset.mem_filter.mp hs).2)
  have size := ((radialFourthGrid_slot_count live U V Z W C primary fresh quadratic cubic mixed
    room w₂ w₃ second third uses cells a b u v a.2 b.2
    (fun t _ ↦ old t) (fun t _ ↦ extra t)).2 (active.image pick) used).1
  rw [Finset.card_image_of_injective _ injective] at size
  have count := radial_fourth_active_count live.positive live.small (add_nonneg a.2 b.2) c.cut.2
    (le_max_of_le_left u.2) (cuts ((live.chart o).symm z)) size
  have total := integerReturn_active_forcing active (fun t ↦ (family t).seed)
    live.positive hv c.seed.2 (2:Fin 3).val count (fun t _ ↦ seed _ (valid t))
  have bound := mixedComponentData_charges family j live.chart depth m live.positive live.slope_le hv
    unit.1 kk c.determinant.2 hT small (fun t ↦ (geom _ (valid t)).seed_pos.le)
    (fun t ↦ band _ (valid t)) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) o z
  have pay (k : ℕ) (hk : k ≤ m) := Convergence.registered_mode_sums (r:=2) (L:=depth)
    live.positive live.small live.exponent_nonneg live.exponent_small (by decide)
    (show 0 ≤ B by dsimp only [B]; positivity) nonnegM nonnegE tight long
    (discounted _ _ c.meanMovement.property discount.1) (discounted _ _ c.meanError.property discount.2)
    total bound.1 (bound.2 k hk)
  constructor
  · rw [reindex ((data₄).packetValue o z)]
    exact (pay 0 (Nat.zero_le m)).1.trans_eq (one_mul _)
  · intro k hk
    rw [reindex ((data₄).packetError o z k)]
    exact (pay k hk).2.trans_eq (one_mul _)

#print axioms radialFourthGrid_mixed_bill_of_rates

end RadialFourthMixedCells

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

/-- The cubic cross term is read on the installed partition.  The new
letter is padded by zero, so no ancestry in the old quadratic solve is
needed. -/
def secondaryCubicGrid (live : Site) (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel) :
    RegisteredGridSpectrum live U W U 1 «ι» := by
  have first : U.hasLetterOrder 1 := by
    intro i
    rw [old]
    let a : Key := .inl i.val
    exact ⟨{a},integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
      (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))⟩
  have second : W.hasLetterOrder 2 := by
    intro i
    rw [fresh]
    let a : Key := .inr i.val
    have one : secondaryRegisterLabel i ∈ integerPrimaryWords {a} 1 :=
      integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
        (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))
    refine ⟨{a},?_⟩
    simpa only [add_zero] using integerPrimaryWords_add one (integerPrimaryWords_zero_mem {a} 1)
  exact RegisteredGridSpectrum.on_rooms live U W U 1 first (fun _ ↦ second)
    (fun bad ↦ by omega) id live.atlas.part (fun c ↦ live.atlas.subordinate c)

theorem secondaryCubicGrid_support (live : Site) (U W : Weight)
    (old : U.label = sampledPrimaryLabel) (fresh : W.label = secondaryRegisterLabel)
    (zu : U.weight.mean = 0) (zw : W.weight.mean = 0) :
    let H := secondaryCubicGrid live U W old fresh
    ∀ a : Fin H.count, 2 ≤ (mixedGridLabel H.labels a).support.card := by
  intro H a
  let c := mixedGridCell H.labels a
  exact secondary_cubic_support live U W old fresh zu zw (H.origin c) (H.palette c) (H.body c)
    _ (mixedGridIndex H.labels a).2.property

#print axioms secondaryCubicGrid
#print axioms secondaryCubicGrid_support

section SecondaryCrossCells

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (U W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (old : U.label = sampledPrimaryLabel)
  (fresh : W.label = secondaryRegisterLabel)
  (shape : «ι» → ((ℕ ⊕ ℕ) →₀ ℤ) → MixedIntegerWord (ℕ ⊕ ℕ) «ι» S F n q)
  (inverse : MixedInverseRates) (depth : ℕ)
local notation "crossExit" => ((site.fourthExit r).withMaterialPhases phase wave)
local notation "crossGrid" => (secondaryCubicGrid crossExit U W old fresh)
local notation "crossCell" => (mixedGridCell (crossGrid).labels)
local notation "crossBase" => (mixedGridWord crossExit (crossGrid).labels (crossGrid).origin shape)
local notation "crossMask" => (fun (a : Fin (crossGrid).count) (y : X) ↦
  (crossGrid).partition (crossCell a) ((site.chart (crossBase a).source).symm y))
local notation "crossWords" => (fun a : Fin (crossGrid).count ↦
  (crossBase a).withFoldedSource j crossExit U W U 1 (crossMask a))
local notation "crossFees" => (mixedUnitFees (κ:=Key) («ι»:=«ι») (q:=q) (M:=M) j β basis inverse m depth)
local notation "crossData" => (mixedComponentData crossWords j site.chart depth m site.slope site.amplitude
  (crossFees).1 (crossFees).2 (site.transition m) site.δ (fun _ _ ↦ 0) (fun _ _ _ ↦ 0))
local notation "crossKeep" => (fun a : Fin (crossGrid).count ↦ 2 ≤ (mixedGridLabel (crossGrid).labels a).support.card)

include rawRates rawCost in
/-- Assemble the response on the actual atlas of the cross term. The
old observation width is used for the modes and only the discounted
exit bill is consumed. Both quadratures come from the same purchase. -/
theorem secondaryCubicGrid_of_exit_bill
    (zu : U.weight.mean = 0) (zw : W.weight.mean = 0)
    (fit : (site.fourthExit r).δ ≤ site.δ)
    (geom : ∀ a, inverse.words j β basis (crossWords a) (site.chart (crossWords a).source)
      site.G site.slope site.amplitude (m+3+depth))
    (inside : ∀ a, (crossGrid).body (crossCell a) ⊆ (crossWords a).domain)
    (inWindow : ∀ a, (site.chart (crossWords a).source).symm '' (crossWords a).outerBody ⊆
      site.window (crossWords a).source)
    (band : ∀ a, 0 < (crossWords a).determinant ∧ site.amplitude^(crossWords a).exponent ≤ 1)
    (bill : quarticModeBill crossExit 2 m ((crossData).exitPrices site.δ (site.fourthExit r).δ) crossKeep) :
    ∃ C : Weight, C.weight.mean = 0 ∧ C.hasLetterOrder 3 ∧
      (∀ a, ∃ (b : «ι») (palette : Finset Key) (O : Set X),
        C.label a ∈ selectedReturnWordSet palette 3 O ((crossExit).forcing U W U 1 b)) ∧
      (crossExit).uses C ((crossExit).forcing U W U 1) ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
        (quarticThirdForcing U.weight W.weight) C.weight site.reference (site.chart b) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude (site.fourthExit r).δ 11 11) := by
  classical
  let H := crossGrid
  let cells := crossWords
  let fees := crossFees
  let data := crossData
  have reads (a : Fin H.count) : H.reads data a := by
    intro b z hz u v
    refine mixedGrid_observed_principal crossExit j U W U 1 H.partition H.labels H.origin
      shape a ?_ b z u v hz
    intro x hx
    obtain ⟨target,body⟩ := H.carries (mixedGridCell H.labels a) x hx
    exact ⟨target,inside a body⟩
  have buy := mixedUnitFees_spec (κ:=Key) («ι»:=«ι») (q:=q) (M:=M) j β basis inverse m depth
  have supply (a : Fin H.count) : ∃ mode : QuarticModeField n M,
      data.ModeReady site.chart site.obs site.reference site.σ site.δ m a mode ∧
      tsupport mode.realField ⊆ (site.chart (cells a).source).symm '' (cells a).body ∧
      tsupport mode.imagField ⊆ (site.chart (cells a).source).symm '' (cells a).body := by
    let word := cells a
    have outer : word.body ⊆ word.outerBody :=
      mixedWordBody_subset word.forcing (geom a).compact.isClosed (geom a).input.2.2.1
    have cc : 0 ≤ fees.1 := zero_le_one.trans buy.1
    have kk : 0 ≤ fees.2 := buy.2.1
    have hw : 0 < site.amplitude^word.exponent := Real.rpow_pos_of_pos site.positive _
    have hd : 0 < word.determinant := (band a).1
    have hs : 0 ≤ word.seed := (geom a).seed_pos.le
    have hv : 0 ≤ word.velocity depth site.slope site.amplitude fees.1 fees.2 := by
      dsimp [MixedIntegerWord.velocity,integerReturnRawVelocity]
      positivity
    have he : 0 ≤ word.error depth site.amplitude fees.1 fees.2 := by
      dsimp [MixedIntegerWord.error,integerReturnRawError]
      positivity
    have paid := buy.2.2 word (site.chart word.source)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart _) _ _) site.G
      (contMDiff_const_rescale site.reference site.smooth (site.scale:ℝ)⁻¹) site.slope site.amplitude
      site.slope_ne site.positive hd (band a).2 (geom a)
    have ready := mixedPurchasedPiece_ready cells j site.atlas site.window site.closed site.inside
      site.center site.scale site.smallScale site.reference site.smooth m depth site.slope site.amplitude
      fees.1 fees.2 site.δ (Real.rpow_pos_of_pos site.positive _)
      (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg)
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) a (geom a).openDomain (geom a).inChart
      ((geom a).compact.of_isClosed_subset isClosed_closure outer)
      (outer.trans (geom a).sampledBody) (geom a).sample
      ((Set.image_mono outer).trans (inWindow a)) hv he paid
    exact ⟨paid.some.mode,ready.1,paid.some.realSupport,paid.some.imagSupport⟩
  choose responses ready realBody imagBody using supply
  let base := site.fourthExit r
  let live := crossExit
  let mean := secondaryCubicMeanData (q:=q) j β basis base phase wave r m rawRates rawCost U W old fresh zw
  let normalField := finiteNormalMean Finset.univ mean.summands
  let C : Weight := ⟨QuarticWeight.fromComponents data.wavelength normalField responses,mixedGridLabel H.labels⟩
  refine ⟨C,?_,H.hasLetterOrder data.wavelength normalField responses,?_,?_,?_⟩
  · let empty : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
    change (finiteNormalMean Finset.univ empty).field = 0
    simp [finiteNormalMean]
  · intro a
    let c := mixedGridCell H.labels a
    exact ⟨H.origin c,H.palette c,H.body c,(mixedGridIndex H.labels a).2.property⟩
  · intro b O op within
    have body (a : Fin H.count) : (cells a).body ⊆ (site.chart (cells a).source).target :=
      (mixedWordBody_subset (cells a).forcing (geom a).compact.isClosed (geom a).input.2.2.1).trans
        ((geom a).sampledBody.trans ((geom a).sample.trans (geom a).inChart))
    exact mixedReturn_uses_forcing j cells live.chart b (live.phase b) (live.wavelength b)
      normalField responses live.amplitude (live.forcing U W U 1 b) crossMask
      (fun a ↦ (geom a).inChart) body realBody imagBody
      (fun a ↦ (crossBase a).withFoldedSource_reads j base phase wave U W U 1
        (crossMask a) (geom a).inChart b) O op within
  let exit := data.exitPrices site.δ base.δ
  let priced := {exit with meanValue := fun _ _ ↦ 0, meanError := fun _ _ _ ↦ 0}
  have full := RegisteredGridSpectrum.physical_mean (q:=q) base phase wave H j β basis
    r m rawRates rawCost mean priced reads rfl rfl
  have enough := quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 1
  have normal : priced.MeanReady site.chart site.obs (quarticThirdForcing U.weight W.weight)
      site.reference site.σ base.δ m normalField := by
    intro b z hz
    obtain ⟨v,jet⟩ := full b z hz
    exact ⟨⟨v.1,fun k hk ↦ v.2 k (hk.trans (Nat.add_le_add_right enough 2))⟩,
      fun k hk ↦ jet k (hk.trans enough)⟩
  have hp : 0 < base.δ := Real.rpow_pos_of_pos site.positive _
  have hδ := hp.trans_le fit
  have narrowed (a : Fin H.count) :
      priced.ModeReady site.chart site.obs site.reference site.σ base.δ m a (responses a) := by
    intro b z hz
    obtain ⟨native,terms⟩ := ready a b z hz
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
  have kept : (Finset.univ.filter crossKeep) = (Finset.univ : Finset (Fin H.count)) := by
    ext a
    exact ⟨fun _ ↦ Finset.mem_univ _,fun ha ↦ Finset.mem_filter.mpr
      ⟨ha,secondaryCubicGrid_support live U W old fresh zu zw a⟩⟩
  intro b z hz
  refine ⟨priced.weightPricesOfComponents (i:=2) normalField responses normal narrowed ?_ b z hz⟩
  intro o y hy
  have paid := bill o y hy
  rw [kept] at paid
  have large (x : ℝ) (hx : 0 ≤ x) : x ≤ 11*x :=
    le_mul_of_one_le_left hx (by norm_num)
  simp only [priced,zero_add,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨paid.1.trans (large _ (mul_nonneg (Real.rpow_nonneg site.positive.le _)
    (Real.rpow_nonneg hp.le _))),fun k hk ↦ (paid.2 k hk).trans
      (large _ (Real.rpow_nonneg site.positive.le _))⟩

#print axioms secondaryCubicGrid_of_exit_bill

/-- At the crossing, the active palette is the union of the old and
fresh letters. Both inputs are single letters. Counting the two
Gram factors before padding keeps the palette price quadratic. -/
private theorem secondaryCubicGrid_seed_sum
    (first : MixedPrimaryCover (L) U) (second : MixedPrimaryCover (L) W)
    (tariff : MixedStageRates)
    (geom : ∀ a, inverse.words j β basis (crossWords a) (site.chart (crossWords a).source)
      site.G site.slope site.amplitude (m+3+depth))
    (seed : ∀ a, (crossWords a).seed ≤ (tariff.seed:ℝ)*site.amplitude^(-tariff.seedLoss)*
      site.δ^(-3*((1:Fin 3).val:ℝ)/2))
    (cuts : (Fintype.card «ι»:ℝ) ≤ (tariff.cut:ℝ)*site.amplitude^(-tariff.cutLoss))
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let active := activeIntegerPacketModes site.chart (fun a ↦ (crossWords a).source)
      (fun a ↦ (crossWords a).body) b z
    (∑ a ∈ active, (crossWords a).seed) ≤
      ((tariff.cut:ℝ)*(1+2*((first.countRate:ℝ)+second.countRate))^(2:ℕ)*tariff.seed)*
      site.amplitude^(-(tariff.cutLoss+((2:ℕ):ℝ)*max (first.loss:ℝ) (second.loss:ℝ)+tariff.seedLoss))*
      site.δ^(-3*((1:Fin 3).val:ℝ)/2) := by
  classical
  intro active
  let observed := L
  let H := crossGrid
  let cells := crossWords
  have ht : z ∈ (observed.chart b).target :=
    nativeOuterCutoff_support_in_chart (observed.atlas.supportCutoff b) _ _ hz
  let alphabet := secondaryObservedPalette observed first second b z
  obtain ⟨O,op,inside,zo,left,right⟩ := secondary_palette_at observed first second b z ht
  have one := palette_letter_at observed U first b O alphabet left
  have two := palette_letter_at observed W second b O alphabet right
  have count {A : Weight} (cover : MixedPrimaryCover observed A) :
      ((integerObservedPrimaries observed.chart cover.source cover.body cover.primary b z).card:ℝ) ≤
        (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ)) := by
    apply le_trans _ (cover.count b z hz)
    exact_mod_cast integerObservedPrimaries_card observed.chart cover.source cover.body cover.primary b z
  have many : (alphabet.card:ℝ) ≤ ((first.countRate:ℝ)+second.countRate)*
      site.amplitude^(-max (first.loss:ℝ) (second.loss:ℝ)) :=
    marked_union_count _ _ site.positive site.small first.countRate.2 second.countRate.2 (count first) (count second)
  have pieces : ((Finset.univ : Finset «ι»).card:ℝ) ≤ (tariff.cut:ℝ)*site.amplitude^(-tariff.cutLoss) := by
    simpa only [Finset.card_univ] using cuts
  refine mixedWord_active_source_price active Finset.univ crossCell (fun a ↦ (cells a).label)
    alphabet (2:ℕ) (1:Fin 3).val (fun a ↦ (cells a).seed) site.positive site.small
    (Real.rpow_pos_of_pos site.positive _) (add_nonneg first.countRate.2 second.countRate.2)
    tariff.seed.2 tariff.cut.2 (le_max_of_le_left first.loss.2) many pieces
    (fun _ _ ↦ Finset.mem_univ _) ?_ (mixedGridCell_label_injective H.labels).injOn (fun a _ ↦ seed a)
  intro a ha
  have outer : (cells a).body ⊆ (cells a).outerBody :=
    mixedWordBody_subset (cells a).forcing (geom a).compact.isClosed (geom a).input.2.2.1
  have body := outer.trans ((geom a).sampledBody.trans ((geom a).sample.trans (geom a).inChart))
  let e := observed.chart (cells a).source
  let ob := observed.chart b
  have read : (cells a).reads j e ob (crossMask a) (observed.forcing U W U 1 b) :=
    (crossBase a).withFoldedSource_reads j site phase wave U W U 1 (crossMask a) (geom a).inChart b
  obtain ⟨y,hy,hit,near,nz⟩ := mixedWordBody_overlap e ob op ht zo (geom a).inChart
    (cells a).forcing body (Finset.mem_filter.mp ha).2
  refine Classical.byContradiction ?_
  intro outside
  have opp : -(cells a).label ∉ integerPrimaryWords alphabet 2 :=
    fun yes ↦ outside (by simpa using integerPrimaryWords_neg yes)
  let x := ob (e.symm y)
  have vanish (u v : X) :
      foldedIntegerSource (observed.forcing U W U 1 b u v x) (cells a).label = 0 := by
    let k := fun T : Weight ↦ T.carriers (observed.phase b) (observed.wavelength b)
    have lo := grid_velocities observed U alphabet 1 b x (one x near)
    have hi := grid_velocities observed W alphabet 1 b x (two x near)
    have table : IntegerTableOn alphabet 2 (observed.forcing U W U 1 b u v x) :=
      ((physicalGram_integerTableOn (k U) (k W) alphabet 1 1 ob x u v (lo u) (hi v)).add
       (physicalGram_integerTableOn (k W) (k U) alphabet 1 1 ob x u v (hi u) (lo v))).neg
    obtain ⟨p₁,p₂⟩ := table _ outside
    obtain ⟨q₁,q₂⟩ := table _ opp
    refine Classical.byContradiction ?_
    intro present
    have nonzero := (foldedIntegerSource_ne_zero_iff _ _).1 present
    exact nonzero.elim (fun re ↦ re (by rw [p₁,q₁,add_zero]))
      (fun im ↦ im (by rw [p₂,q₂,sub_zero]))
  dsimp only [x] at vanish
  have zero := integerReturnPrincipal_zero_at j (cells a).forcing y (fun u v ↦ by
    rw [read y hy hit u v]
    simp only [Function.comp_apply,vanish,add_zero,mul_zero,zero_div])
  exact nz.elim (fun bad ↦ bad zero.1) (fun bad ↦ bad zero.2)

/-- A uniform square allowance for the two chain prices suffices to
purchase the whole crossing. The price depends on the two covers and
the unit inverse, without any assumed sum over returned modes. -/
theorem secondaryCubicGrid_exit_bill_of_rates
    (zu : U.weight.mean = 0) (zw : W.weight.mean = 0)
    (fit : (site.fourthExit r).δ ≤ site.δ)
    (first : MixedPrimaryCover (L) U) (second : MixedPrimaryCover (L) W)
    (tariff : MixedStageRates)
    (geom : ∀ a, inverse.words j β basis (crossWords a) (site.chart (crossWords a).source)
      site.G site.slope site.amplitude (m+3+depth))
    (seed : ∀ a, (crossWords a).seed ≤ (tariff.seed:ℝ)*site.amplitude^(-tariff.seedLoss)*
      site.δ^(-3*((1:Fin 3).val:ℝ)/2))
    (cuts : (Fintype.card «ι»:ℝ) ≤ (tariff.cut:ℝ)*site.amplitude^(-tariff.cutLoss))
    (band : ∀ a, let w := site.amplitude^(crossWords a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (crossWords a).determinant ∧
      site.δ^(1/2:ℝ) ≤ tariff.determinant*(crossWords a).determinant ∧
      w/(Real.sqrt w*(crossWords a).determinant) ≤ tariff.determinant*site.amplitude^tariff.gap)
    (tight : tariff.cutLoss+((2:ℕ):ℝ)*max (first.loss:ℝ) (second.loss:ℝ)+tariff.seedLoss ≤ 1/160)
    (long : 3 ≤ tariff.gap*((depth+1:ℕ):ℝ))
    (small : (crossFees).1*((tariff.determinant:ℝ)*site.amplitude^tariff.gap) ≤ 1)
    {cap u : ℝ} (hu : u ≤ 1)
    (schedule : ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*site.amplitude^gain ≤ u)
    (fits : let quote := mixedChainPrices (q:=q) j β basis (L) inverse tariff m depth
        (2:ℕ) ((first.countRate:ℝ)+second.countRate)
      quote.1^2 ≤ cap ∧ quote.2^2 ≤ cap) :
    quarticModeBill crossExit 2 m ((crossData).exitPrices site.δ (site.fourthExit r).δ) crossKeep := by
  classical
  let cells := crossWords
  let fees := crossFees
  have unit := mixedUnitFees_spec (κ:=Key) («ι»:=«ι») (q:=q) (M:=M) j β basis inverse m depth
  have cc : 0 ≤ fees.1 := zero_le_one.trans unit.1
  have kk : 0 ≤ fees.2 := unit.2.1
  have hT : 0 ≤ site.transition m :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m).1
  have hv : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (site.transition m) tariff.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice,packetTransitionPrice]
    positivity
  have nonnegE : 0 ≤ mixedLastPrice (site.transition m) fees.1 tariff.determinant fees.2 m depth := by
    dsimp [mixedLastPrice,packetTransportPrice]
    positivity
  let B := (tariff.cut:ℝ)*(1+2*((first.countRate:ℝ)+second.countRate))^(2:ℕ)*tariff.seed
  have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a+x)^2 ≤ cap) :
      x*site.amplitude^(3/160:ℝ) ≤ 1 := by
    have sq := (schedule ((a+x)^2) (3/160+3/160) hf (by norm_num)).trans hu
    rw [Real.rpow_add site.positive,← pow_two,← mul_pow] at sq
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
      (Real.rpow_nonneg site.positive.le _)).trans ?_
    nlinarith only [sq,sq_nonneg ((a+x)*site.amplitude^(3/160:ℝ)-1)]
  have kept : (Finset.univ.filter crossKeep) = (Finset.univ : Finset (Fin (crossGrid).count)) := by
    ext a
    exact ⟨fun _ ↦ Finset.mem_univ _,fun ha ↦ Finset.mem_filter.mpr
      ⟨ha,secondaryCubicGrid_support crossExit U W old fresh zu zw a⟩⟩
  have paid : quarticModeBill (L) 2 m crossData crossKeep := by
    intro b z hz
    rw [kept]
    have total := secondaryCubicGrid_seed_sum (q:=q) j β basis site phase wave r m U W old fresh
      shape inverse depth first second tariff geom seed cuts b z hz
    have bound := mixedComponentData_charges cells j site.chart depth m site.positive site.slope_le hv unit.1 kk
      tariff.determinant.2 hT small (fun a ↦ (geom a).seed_pos.le) band (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) b z
    have pay (k : ℕ) (hk : k ≤ m) := registered_mode_sums (r:=1) («L»:=depth) site.positive site.small
      site.exponent_nonneg site.exponent_small (by decide)
      (show 0 ≤ B by dsimp only [B]; positivity) nonnegM nonnegE tight long
      (discounted _ _ tariff.meanMovement.property fits.1)
      (discounted _ _ tariff.meanError.property fits.2) total bound.1 (bound.2 k hk)
    exact ⟨(pay 0 (Nat.zero_le m)).1.trans_eq (one_mul _),
      fun k hk ↦ (pay k hk).2.trans_eq (one_mul _)⟩
  exact paid.radial_exit (stage:=r) fit le_rfl

#print axioms secondaryCubicGrid_exit_bill_of_rates

include rawRates rawCost in
/-- Pay the crossing at the wavelength of the fresh register. The
position and error use the same depth and determinant floor. The
inverse is read at the fresh width throughout. -/
theorem secondaryCubicGrid_at_exit
    (zu : U.weight.mean = 0) (zw : W.weight.mean = 0)
    (first : MixedPrimaryCover crossExit U) (second : MixedPrimaryCover crossExit W)
    (source det : ℝ≥0) (loss : ℝ) (pos : 0 < (det:ℝ))
    (blank : ∀ a, inverse.words j β basis (crossBase a).blank (site.chart (crossBase a).source)
      site.G site.slope site.amplitude (m+3+d))
    (slow : ∀ a, MixedWordNativeSource j (crossBase a) crossExit U W U 1 (m+3+d) (crossMask a))
    (inside : ∀ a, (crossGrid).body (crossCell a) ⊆ (crossBase a).domain)
    (inWindow : ∀ a, (site.chart (crossBase a).source).symm '' (crossBase a).outerBody ⊆
      site.window (crossBase a).source)
    (kind : ∀ a, (crossBase a).exponent = (site.fourthExit r).exponent)
    (floor : ∀ a, site.amplitude^(physicalFeedbackMargin r/4) ≤ (det:ℝ)*(crossBase a).determinant)
    (seed : ∀ a, (crossBase a).seed ≤ (source:ℝ)*site.amplitude^(-loss)*
      (site.fourthExit r).δ^(-3*((1:Fin 3).val:ℝ)/2))
    (tight : ((2:ℕ):ℝ)*max (first.loss:ℝ) (second.loss:ℝ)+loss ≤ 1/160)
    (entered : site.amplitude ≤ physicalFeedbackEntryCap r det
      (mixedUnitFees (κ:=Key) («ι»:=«ι») (q:=q) (M:=M) j β basis inverse m d).1)
    {cap u : ℝ} (hu : u ≤ 1)
    (schedule : ∀ coeff gain : ℝ, coeff ≤ cap → 1/40 ≤ gain → coeff*site.amplitude^gain ≤ u)
    (fits :
      let tariff : MixedStageRates := ⟨Fintype.card «ι»,source,det,0,loss,physicalFeedbackGain r,0,0⟩
      let quote := mixedChainPrices (q:=q) j β basis crossExit inverse tariff m d
        (2:ℕ) ((first.countRate:ℝ)+second.countRate)
      quote.1^2 ≤ cap ∧ quote.2^2 ≤ cap) :
    ∃ C : Weight, C.weight.mean = 0 ∧ C.hasLetterOrder 3 ∧
      (∀ a, ∃ (b : «ι») (palette : Finset Key) (O : Set X),
        C.label a ∈ selectedReturnWordSet palette 3 O ((crossExit).forcing U W U 1 b)) ∧
      (crossExit).uses C ((crossExit).forcing U W U 1) ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
        (quarticThirdForcing U.weight W.weight) C.weight site.reference (site.chart b) z m
        (Real.sqrt site.amplitude) site.σ site.amplitude (site.fourthExit r).δ 11 11) := by
  let base := site.fourthExit r
  let tariff : MixedStageRates := ⟨Fintype.card «ι»,source,det,0,loss,physicalFeedbackGain r,0,0⟩
  have margin : physicalFeedbackMargin r ≤ blockExponent r/2 := by
    unfold physicalFeedbackMargin
    linarith only [blockExponent_pos r]
  have gap : physicalFeedbackGain r ≤ blockExponent r/2-physicalFeedbackMargin r/4 := by
    unfold physicalFeedbackGain
    linarith only [margin]
  have half : physicalFeedbackMargin r/4 ≤ (blockExponent r+2*fourthExitSlope r)/2 := by
    linarith only [margin,physicalFeedbackMargin_pos r,(fourthExitSlope_spec r).1]
  have band (a : Fin (crossGrid).count) :
      let w := site.amplitude^(crossBase a).exponent
      base.δ ≤ w ∧ w ≤ 1 ∧ 0 < (crossBase a).determinant ∧
      base.δ^(1/2:ℝ) ≤ (det:ℝ)*(crossBase a).determinant ∧
      w/(Real.sqrt w*(crossBase a).determinant) ≤ (det:ℝ)*site.amplitude^(physicalFeedbackGain r) := by
    intro w
    have hd : 0 < (crossBase a).determinant :=
      pos_of_mul_pos_right ((Real.rpow_pos_of_pos site.positive _).trans_le (floor a)) pos.le
    have windows := integerReturn_paper_windows site.positive site.small (blockExponent_pos r).le
      (fourthExitSlope_spec r).1.le hd (floor a) gap half (Or.inr (kind a))
    have root : Real.sqrt w = site.amplitude^((crossBase a).exponent/2) := by
      dsimp only [w]
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le]
      congr 1 <;> ring
    exact ⟨windows.1,windows.2.1,hd,windows.2.2.1,by rw [root]; exact windows.2.2.2⟩
  have geom (a : Fin (crossGrid).count) :
      inverse.words j β basis (crossWords a) (site.chart (crossWords a).source)
        site.G site.slope site.amplitude (m+3+d) := by
    obtain ⟨cutoff,off,one,two,three,paid⟩ := (slow a).bounds
    exact (crossBase a).withFoldedSource_geometry j β basis crossExit U W U 1 inverse (m+3+d)
      (crossMask a) (slow a).cutoffPrice (band a).2.1 (blank a)
      (slow a).first (slow a).second (slow a).third cutoff off one two three paid
  have cuts : (Fintype.card «ι»:ℝ) ≤ (tariff.cut:ℝ)*site.amplitude^(-tariff.cutLoss) := by
    simp [tariff]
  have held : tariff.cutLoss+((2:ℕ):ℝ)*max (first.loss:ℝ) (second.loss:ℝ)+tariff.seedLoss ≤ 1/160 := by
    simpa only [tariff,zero_add] using tight
  have unit := mixedUnitFees_spec (κ:=Key) («ι»:=«ι») (q:=q) (M:=M) j β basis inverse m d
  have small := ((physicalFeedbackEntryCap_spec (r:=r) pos unit.1).2.2 site.amplitude site.positive entered).1
  have bill := secondaryCubicGrid_exit_bill_of_rates (q:=q) j β basis base phase wave r m U W old fresh
    shape inverse d zu zw le_rfl first second tariff geom seed cuts band held (nativeGridFeedbackDepth_spec n r).2
    small hu schedule fits
  exact secondaryCubicGrid_of_exit_bill (q:=q) j β basis base phase wave r m rawRates rawCost U W old fresh
    shape inverse d zu zw le_rfl geom inside inWindow (fun a ↦ ⟨(band a).2.2.1,(band a).2.1⟩) bill

#print axioms secondaryCubicGrid_at_exit

end SecondaryCrossCells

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
