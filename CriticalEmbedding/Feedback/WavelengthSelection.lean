import CriticalEmbedding.Feedback.JoinedReference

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 18000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredSelectedRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

/-- Pay the row cutoff, the motion of the same anchor and the deterministic
normalization before assigning the labels of the observed spectrum. -/
theorem registered_selected_entry {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (B δ radius K R₀ : ℝ) (one : 1 ≤ B) (hd : 0 < δ) (hr : 0 < radius) (C : Pos) :
    ∃ ε > 0, ∀ h₀ : ℝ, 0 < h₀ → h₀ ≤ ε →
      h₀ ≤ originalChargedGridRowCap par C ∧ h₀^par.detLoss ≤ (C:ℝ) ∧
      h₀ ≤ (registered_anchor_entry par B δ radius K R₀ one hd hr).choose := by
  have loss : 0 < par.detLoss := by
    dsimp only [PhysicalFeedbackParameters.detLoss]
    exact add_pos_of_pos_of_nonneg par.eta_pos
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)
  let gate := registered_anchor_entry par B δ radius K R₀ one hd hr
  refine ⟨min (originalChargedGridRowCap par C) (min ((C:ℝ)^(par.detLoss⁻¹)) gate.choose),
    lt_min (originalChargedGridRowCap_spec par C).1
      (lt_min (Real.rpow_pos_of_pos C.property _) gate.choose_spec.1),?_⟩
  intro h₀ hp low
  obtain ⟨row,cost,move⟩ := (show h₀ ≤ originalChargedGridRowCap par C ∧
      h₀ ≤ (C:ℝ)^(par.detLoss⁻¹) ∧ h₀ ≤ gate.choose from
    ⟨(le_min_iff.mp low).1,le_min_iff.mp (le_min_iff.mp low).2⟩)
  refine ⟨row,?_,move⟩
  have fit := Real.rpow_le_rpow hp.le cost loss.le
  rw [← Real.rpow_mul C.property.le,inv_mul_cancel₀ loss.ne',Real.rpow_one] at fit
  exact fit

#print axioms registered_selected_entry

/-- The selected wavelength table reads the square of the actual physical width. -/
theorem registered_actual_wavelength (k : ℕ) (h : ℝ) (pos : 0 < h) (x : ℝ) (later : Letter → ℝ) :
    chargedWaveRegister k (Real.sqrt (h^x)) later =
      chargedWavelengthRegister (fun _ : Fin k => h^x) later := by
  funext l
  cases l with
  | inl j =>
    by_cases hj : j < k <;>
      simp [chargedWaveRegister,chargedWavelengthRegister,hj,Real.sq_sqrt (Real.rpow_pos_of_pos pos x).le]
  | inr j => rfl

#print axioms registered_actual_wavelength

/-- Pull the common election back to the actual primary. The occupied
letters of the two later weights use the same enlarged observation room. -/
theorem registered_actual_selected
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (site : MixedPhysicalSite Letter L₁ n M) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
    (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
    (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
    (E₀:ReachedGaussianPartition R) (U:Weight) (src:Fin U.weight.count→FixedGaussianMaterial site)
    (other:Letter→M→ℝ) (color:Bool) (later:Letter→ℝ) (charge:ℝ) :
    let exp₀ := blockExponent stage
    let fine := fun _ : Fin U.weight.count => color
    let wave₀ := fun t : Bool => if t then site.amplitude^(exp₀+2*par.β) else site.amplitude^exp₀
    let waves := chargedWavelengthRegister (fun a => wave₀ (fine a)) later
    let installed := site.withMaterialPhases (chargedPhaseRegister src other) waves
    ∀ (cover : MixedPrimaryCover installed U) (geometry : Fin U.weight.count→L₁×Model×StrongDual ℝ Model),
    (∀ a, U.label a = Finsupp.single (Sum.inl a.val) 1) →
    ∀ {Node Key : Type*} [Fintype Node] [DecidableEq Node] [Fintype Key] [DecidableEq Key]
      (number : Node ≃ Fin U.weight.count) (emb : Node → Key), Function.Injective emb →
    ∀ (bank : Key → Finset Key) (base : Key → Model) (label₀ : Key → ↥E₀.labels)
      (ref : Key → Key → Model) (read : Key → Key → StrongDual ℝ Model),
    let zone := registeredActualZone emb bank
    let center := fun a => base (emb a)
    let tag := fun a => label₀ (emb a)
    let own := fun a => owner (tag a).val
    let field := fun a k => read (emb a) (emb k)
    (∀ a,(geometry (number a)).1 = own a) →
    (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key), (some sg,letters) ∈ registeredClusterTests bank →
       let word := quarticOccurrenceWord sg letters
       let fast := decide (∃ _k ∈ word.support, color = true)
       ∃ a ∈ word.support, ∃ visible : ref a a ∈ (R (label₀ a).val).packet.window,
          let frame := (R (label₀ a).val).packet.actualKernelCoordinates (ref a a) visible
          charge*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
            ((R (label₀ a).val).normal.row (ref a a)) frame
            (∑ k ∈ word.support, ((word k:ℝ)*(wave₀ fast/wave₀ color)) • read a k)).det|) →
    ∀ (b large : Pos) (δ A : ℝ), 1 ≤ A →
      ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A →
      (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
      2*materialGridRadius n b ≤ site.atlas.radius →
      (large:ℝ) = (4*((n:ℝ)+1)*(1+A*(A*2+2)))*(b:ℝ) →
    let radius := ((n:ℝ)+1)*(b:ℝ)
    (site.scale:ℝ)*(A*(2*radius)+2*radius) ≤ δ →
    (∀ (origins:L₁→Model) (o:L₁) (idx:Fin n→ℤ),
        (physicalGridSourceBody site.atlas site.center site.scale origins large o idx).Nonempty →
        let z₀ := nativeGridCenter (origins o) large idx
        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins large o idx,
          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
        let J := fun a : Node => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
        ∀ a k, hit a → hit k →
          emb k ∈ bank (emb a) ∧ ref (emb a) (emb a) = center a ∧
          ‖(geometry (number k)).2.2.comp (J k) - (field a k).comp (J a)‖ ≤ site.amplitude^par.detLoss/4) →
    ∀ (origins : L₁ → Model) (V Z : Weight) (i : Fin 3) {Cut : Type*} [Fintype Cut]
      (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
      let room := fun c => tsupport (physicalGridMask site.atlas site.center site.scale origins b (G.origin c) (index c))
      let window := fun c => (site.chart (G.origin c)).symm ''
        (nativeGridPaletteWindow site origins b (G.origin c) (index c) ∪
          Metric.closedBall (nativeGridCenter (origins (G.origin c)) b (index c)) (materialGridRadius n b))
      (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins b (G.origin c) (index c)) →
      (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) →
      (1 ≤ i.val → V.carriedByRooms window (fun c => U.occupiedLetters (room c))) →
      (2 ≤ i.val → Z.carriedByRooms window (fun c => U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          (∀ t : Fin G.count,
           let o := ownerAt t
           let idx := index (cell t)
           let word := label t
          let z := nativeGridCenter (origins o) b idx
          let shifted := fun _ : L₁ => z
          let zero := fun _ : Fin n => (0:ℤ)
          let O := nativeGridPaletteWindow installed shifted large o zero
          nativeGridCenter (shifted o) large zero = z ∧
          (physicalGridSourceBody site.atlas site.center site.scale shifted large o zero).Nonempty ∧
          word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) (i.val+2) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (o)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart geometry other (site.chart (o)) z
                  let key := fun k : Node => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Node => ∃ y ∈ O, (site.chart (o)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then site.amplitude^(exp₀+2*par.β) else site.amplitude^exp₀
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = site.amplitude^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(site.amplitude^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ site.amplitude^par.detLoss ∧
                      ∃ visible : center a ∈ (R (tag a).val).packet.window,
                        let frame := (R (tag a).val).packet.actualKernelCoordinates (center a) visible
                        charge*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
                          ((R (tag a).val).normal.row (center a)) frame reference).det|)) := by
  classical
  intro exp₀ fine wave₀ waves installed cover geometry named Node Key _ _ _ _ number emb inj bank base
    label₀ ref read zone center tag own field home passed b large δ A one compare carry fits scale
    radius collar comparisonRows origins V Z i Cut _ G index room window domain alphabet second third
    label cell many ownerAt t o idx word z shifted zero O
  have roomFit : 4*(radius+A*(A*(2*radius)+2*radius)) ≤ (large:ℝ) := by
    rw [scale]
    dsimp only [radius]
    exact le_of_eq (by ring)
  have selected : word ∈ selectedReturnWordSet (G.palette (cell t)) (i.val+2)
      (G.body (cell t)) (installed.forcing U V Z i (G.origin (cell t))) :=
    (mixedGridIndex G.labels t).2.property
  rw [alphabet,domain] at selected
  obtain ⟨originEq,nonempty,member,_⟩ := registered_selected_word_window installed U V Z cover named
    carry origins b G.origin index fits δ A one compare large i (cell t) collar roomFit
    second third word selected
  refine ⟨originEq,nonempty,member,?_⟩
  intro mixed J₀ ξ key hit wave y
  have bound : i.val+2 ≤ 4 := by omega
  let valid := fun (k:Key) (frequency : StrongDual ℝ Model) =>
    ∃ visible : ref k k ∈ (R (label₀ k).val).packet.window,
      let frame := (R (label₀ k).val).packet.actualKernelCoordinates (ref k k) visible
      charge*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
        ((R (label₀ k).val).normal.row (ref k k)) frame frequency).det|
  have accepted := registered_actual_restrict emb inj bank (fun _ => color) wave₀ read valid passed
  have comparison := comparisonRows shifted o zero nonempty
  rw [show nativeGridCenter (shifted o) large zero = z from originEq] at comparison
  have certified := registered_chosen_frequency_receipt cover named number zone o O (i.val+2)
    bound word mixed member fine later exp₀ par.β par.detLoss par.beta_pos.le geometry other z own
    field home (fun a => valid (emb a)) accepted (fun j k hj hk => by
      obtain ⟨withinZone,_,err⟩ := comparison j k hj hk
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,withinZone⟩,err⟩)
  obtain ⟨sg,letters,test,rows⟩ := certified
  refine ⟨sg,letters,test,?_⟩
  intro u fast
  obtain ⟨same,active,exactWave,k,hk,separation,error,_⟩ := rows
  refine ⟨same,active,exactWave,k,hk,?_⟩
  intro reference actual
  refine ⟨error,?_⟩
  have self : ref (emb k) (emb k) = center k :=
    (comparison k k (active k hk) (active k hk)).2.1
  change valid (emb k) reference at separation
  dsimp only [valid] at separation
  rw [self] at separation
  exact separation

#print axioms registered_actual_selected

/-- Read only the selected mixed entries, retaining the all-singleton alternative.
The quadratic blank uses the shortened depth. Later blanks also carry their
masked point tables from the same three observation windows. -/
theorem registered_selected_joined_blanks_higher
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J h:ℕ) (i:Fin 3) (orderPos:1≤J)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T (i.val+2)
      ∃ gain : ℝ, 0 ≤ gain ∧
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        ∀ Dsrc : ℕ, J ≤ Dsrc → PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage Dsrc state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ),
          let exp₀:=blockExponent stage
          let waves:=chargedWavelengthRegister (fun a=>if fine a then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀) later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →


          state.amplitude ≤ (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose →
          ∀ (charge : ℝ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
            (book : NativeGridSeedCosts),
          inverse i = rates → kernel i = budget → (C:ℝ) ≤ (book.det i:ℝ) → gain ≤ charge →
          let angles := fun j => (kernel j).spectralFraction tensor dual basis (inverse j)
          OriginalChargedRadialMeshAt atlas windows par (commonMaterialSpectralFraction angles)
            (commonMaterialDeterminantPrice book.determinant) state.amplitude state.positive →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
          ∀ {Node : Type*} [Fintype Node] [DecidableEq Node]
            (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
            (center : Node → Model) (tag : Node → ↥E₀.labels)
            (band : Node → ℝ) (field : Node → Node → StrongDual ℝ Model),
          (∀ a, band a = exp₀ ∨ band a = exp₀+2*par.β) →
          let own := fun a => owner (tag a).val
          (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
            cover.body (number a) ⊆ Metric.closedBall (center a)
              (Real.sqrt (n:ℝ)*(Real.sqrt (state.amplitude^(band a))*(2/state.amplitude^par.β))) ∧
            center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
            (geometry (number a)).1 = own a) →
          let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
          ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →

          ∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
            (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
          (∀ t, G.body t = physicalGridSourceBody atlas c s origins b (G.origin t) (index t)) →
          (∀ t, (G.partition t : M → ℝ) = physicalGridMask atlas c s origins b (G.origin t) (index t)) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          (∀ t : Fin G.count,
           let o := ownerAt t
           let idx := index (cell t)
           let word := label t
          let z := nativeGridCenter (origins o) b idx
          let shifted := fun _ : L₁ => z
          let zero := fun _ : Fin n => (0:ℤ)
          let O := nativeGridPaletteWindow installed shifted large o zero
          nativeGridCenter (shifted o) large zero = z ∧
          (physicalGridSourceBody atlas c s shifted large o zero).Nonempty ∧
          word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) (i.val+2) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (o)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart geometry other (site.chart (o)) z
                  let key := fun k : Node => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Node => ∃ y ∈ O, (site.chart (o)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = state.amplitude^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ state.amplitude^par.detLoss ∧
                      ∃ visible : center a ∈ (R (tag a).val).packet.window,
                        let frame := (R (tag a).val).packet.actualKernelCoordinates (center a) visible
                        charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
                          ((R (tag a).val).normal.row (center a)) frame reference).det|)) →

          ∀ grade : ℕ,
          let depth := nativeGridFeedbackDepth n stage
          J = quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
            depth (0:Fin 2).castSucc + 3 →
          let N := quarticFeedbackSourceOrder grade depth i
          let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
          (∀ a, (label a).support.card ≤ 1) ∨
          ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
            let base := mixedGridWord installed G.labels G.origin shape
            let maskAt := fun (a : Fin G.count) (y : Model) =>
              G.partition (cell a) ((installed.chart (ownerAt a)).symm y)
            (∀ a, many a →
              let W := base a
              (MaterialGridKernelCosts.rates basis (inverse i)).buffered.words tensor dual basis
                ({W.blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
                (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows ∧
              W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧
              G.body (cell a) ⊆ W.domain ∧ (installed.chart (ownerAt a)).symm '' W.outerBody ⊆ installed.window (ownerAt a) ∧
              (W.exponent = exp₀ ∨ W.exponent = exp₀+2*par.β) ∧
              installed.amplitude^par.detLoss ≤ (book.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cell a)) ∧
            ∀ (primary second third : ForcingSeedRate) (τ : ℝ),
            let velocity := fun (Y : Weight) (rate : ForcingSeedRate) (prior : ℕ) =>
              ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β → ∀ o z, z ∈ installed.obs o →
                let v : Pos := ⟨Real.sqrt (installed.amplitude^y), Real.sqrt_pos.mpr
                  (Real.rpow_pos_of_pos installed.positive _)⟩
                installed.observedVelocityWindow Y o N v rate τ prior z
            velocity U primary 0 → (1 ≤ i.val → velocity V second 1) → (2 ≤ i.val → velocity Z third 2) →
            ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
              Nonempty (MixedCellPointTables (base a) installed U V Z i N (maskAt a)
                (ForcingSeedRate.fixed (carrierObservationCutoffPrice atlas N)) primary second third τ z) := by
  intro T
  obtain ⟨A,hA,P₀,hP,main⟩ := registered_joined_mixed_inverse_higher tensor metric dual basis
    atlas windows J (i.val+2) h orderPos (by omega) C α₀ L₀ R₀ K value nonneg
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget
  obtain ⟨gain,gainNN,go⟩ := main
  refine ⟨gain,gainNN,?_⟩
  intro stage par c s small blocks g₁ F regular μ low hμ one state Dsrc fitsOrder source std exp ph wv site owner H
    laws bodies r R E₀ U src other fine later exp₀ waves phase installed cover geometry room layout named bounded
    w width bumps wide δ B hB hd compare carried early charge inverse kernel book invEq kerEq detLe hg angles
    funded prices Node finite dec number zone center tag band field bands own matched b large big origins V Z
    Cut fint G index body mask label cell many ownerAt selected grade depth orderEq N rows
  obtain ⟨cap,floorCap,move⟩ :=
    (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose_spec.2
      state.amplitude state.positive early
  have hs : (commonMaterialSpectralFraction angles:ℝ) ≤ (budget.spectralFraction tensor dual basis rates:ℝ) := by
    have raw := commonMaterialSpectralFraction_le angles i
    unfold angles at raw
    rw [kerEq,invEq] at raw
    exact raw
  have hc := detLe.trans (le_commonMaterialDeterminantPrice book.determinant i)
  have buy := go stage par c s small blocks g₁ F regular μ low hμ one state Dsrc fitsOrder source std exp cap floorCap ph wv
    owner H laws bodies r R E₀ U src other fine later cover geometry room layout named bounded w width bumps wide
    δ B hB hd compare carried move (commonMaterialSpectralFraction angles)
    (commonMaterialDeterminantPrice book.determinant) charge hs hc hg funded prices number zone center tag
    band field bands matched large big origins
  have lower : rows ≤ J := by
    have orders := registered_quadratic_orders n stage grade
    have aux (j : Fin 3) :
        (if j = 0 then quarticFeedbackBase grade depth 0+3+(depth-520)
          else quarticFeedbackSourceOrder grade depth j) ≤ J := by
      rw [orderEq]
      fin_cases j
      · exact orders.1
      · exact orders.2.2.1
      · exact orders.2.2.2.1
    exact aux i
  have blanks := G.exists_mixed_unit_blanks (q:=h) tensor dual basis inverse kernel book par
    origins b index body mask carried funded.2.2.2.1 (fun Δ hΔ => (funded.2.2.2.2.2 Δ hΔ).2) lower
  have obtained : (∀ a, (label a).support.card ≤ 1) ∨
      ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
        ∀ a, many a →
          let W := mixedGridWord installed G.labels G.origin shape a
          (MaterialGridKernelCosts.rates basis (inverse i)).buffered.words tensor dual basis
            ({W.blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
            (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows ∧
          W.domain ∩ tsupport (fun y => G.partition (cell a) ((installed.chart (ownerAt a)).symm y)) ⊆ W.outerBody ∧
          G.body (cell a) ⊆ W.domain ∧ (installed.chart (ownerAt a)).symm '' W.outerBody ⊆ installed.window (ownerAt a) ∧
          (W.exponent = exp₀ ∨ W.exponent = exp₀+2*par.β) ∧
          installed.amplitude^par.detLoss ≤ (book.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cell a) := by
    apply blanks
    intro a mixed _
    obtain ⟨eqZ,occupied,member,tests⟩ := selected a
    obtain ⟨_,unit,_,data,_⟩ := buy (ownerAt a) (index (cell a)) (label a)
      eqZ occupied member mixed tests
    let x := if ∃ l ∈ (label a).support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
    let Δ := state.amplitude^par.detLoss/(C:ℝ)
    refine ⟨x,Δ,?_,unit,?_,?_⟩
    · unfold x
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · have eq : state.amplitude^par.detLoss = (C:ℝ)*Δ := by
        unfold Δ
        field_simp [C.property.ne']
      exact eq.le.trans (mul_le_mul_of_nonneg_right detLe
        (div_nonneg (Real.rpow_pos_of_pos state.positive _).le C.property.le))
    · rw [invEq,kerEq]
      exact ⟨data⟩
  rcases obtained with all | ⟨shape,raw⟩
  · exact Or.inl all
  refine Or.inr ⟨shape,?_⟩
  intro base maskAt
  refine ⟨raw,?_⟩
  intro primary second third τ velocity pa pb pc a ha z hz
  obtain ⟨geom,_,_,_,kind,_,samples⟩ := raw a ha
  have live : z ∈ G.body (cell a) := by rw [← samples]; exact hz.1
  have inBody : z ∈ physicalGridSourceBody atlas c s origins b (ownerAt a) (index (cell a)) := by
    rw [body] at live
    exact live
  have seen := (physicalGridSourceBody_spec atlas c s origins b (ownerAt a) (index (cell a)) small).2.1 inBody
  have native : maskAt a = physicalGridMask atlas c s origins b (ownerAt a) (index (cell a)) ∘
      ((installed.chart (ownerAt a)).symm : Model → M) := by
    funext y
    exact congrFun (mask (cell a)) ((installed.chart (ownerAt a)).symm y)
  rw [native]
  exact (base a).observedGridPointTable installed origins b (index (cell a)) N funded.1
    (funded.2.2.2.2.1 _ kind) geom.openDomain geom.inChart z (geom.sample hz.1) inBody U V Z i
    primary second third τ (pa _ kind _ z seen)
    (fun h => pb h _ kind _ z seen) (fun h => pc h _ kind _ z seen)

#print axioms registered_selected_joined_blanks_higher

theorem registered_selected_joined_blanks
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J h:ℕ) (i:Fin 3) (orderPos:1≤J)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ A:ℝ,1≤A ∧ ∃ P₀:ℝ,0≤P₀ ∧
      let cost:=fun j:ℕ ↦ ∑l:Fin h,materialTensorPullbackPrice j A*(‖physicalNormalColumnRead tensor l‖*R₀)
      let rates:=measuredGridInverseRates α₀ L₀ (cost J) (1+P₀*K) (((J.factorial:ℝ)*A^J)*2) value T J
      let budget:=measuredGridKernelCosts (cost 1) value T (i.val+2)
      ∃ gain : ℝ, 0 ≤ gain ∧
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage J state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ),
          let exp₀:=blockExponent stage
          let waves:=chargedWavelengthRegister (fun a=>if fine a then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀) later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →


          state.amplitude ≤ (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose →
          ∀ (charge : ℝ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
            (book : NativeGridSeedCosts),
          inverse i = rates → kernel i = budget → (C:ℝ) ≤ (book.det i:ℝ) → gain ≤ charge →
          let angles := fun j => (kernel j).spectralFraction tensor dual basis (inverse j)
          OriginalChargedRadialMeshAt atlas windows par (commonMaterialSpectralFraction angles)
            (commonMaterialDeterminantPrice book.determinant) state.amplitude state.positive →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
          ∀ {Node : Type*} [Fintype Node] [DecidableEq Node]
            (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
            (center : Node → Model) (tag : Node → ↥E₀.labels)
            (band : Node → ℝ) (field : Node → Node → StrongDual ℝ Model),
          (∀ a, band a = exp₀ ∨ band a = exp₀+2*par.β) →
          let own := fun a => owner (tag a).val
          (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
            cover.body (number a) ⊆ Metric.closedBall (center a)
              (Real.sqrt (n:ℝ)*(Real.sqrt (state.amplitude^(band a))*(2/state.amplitude^par.β))) ∧
            center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
            (geometry (number a)).1 = own a) →
          let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
          ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →

          ∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
            (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
          (∀ t, G.body t = physicalGridSourceBody atlas c s origins b (G.origin t) (index t)) →
          (∀ t, (G.partition t : M → ℝ) = physicalGridMask atlas c s origins b (G.origin t) (index t)) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          (∀ t : Fin G.count,
           let o := ownerAt t
           let idx := index (cell t)
           let word := label t
          let z := nativeGridCenter (origins o) b idx
          let shifted := fun _ : L₁ => z
          let zero := fun _ : Fin n => (0:ℤ)
          let O := nativeGridPaletteWindow installed shifted large o zero
          nativeGridCenter (shifted o) large zero = z ∧
          (physicalGridSourceBody atlas c s shifted large o zero).Nonempty ∧
          word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) (i.val+2) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (o)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart geometry other (site.chart (o)) z
                  let key := fun k : Node => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Node => ∃ y ∈ O, (site.chart (o)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = state.amplitude^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ state.amplitude^par.detLoss ∧
                      ∃ visible : center a ∈ (R (tag a).val).packet.window,
                        let frame := (R (tag a).val).packet.actualKernelCoordinates (center a) visible
                        charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
                          ((R (tag a).val).normal.row (center a)) frame reference).det|)) →

          ∀ grade : ℕ,
          let depth := nativeGridFeedbackDepth n stage
          J = quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
            depth (0:Fin 2).castSucc + 3 →
          let N := quarticFeedbackSourceOrder grade depth i
          let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
          (∀ a, (label a).support.card ≤ 1) ∨
          ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
            let base := mixedGridWord installed G.labels G.origin shape
            let maskAt := fun (a : Fin G.count) (y : Model) =>
              G.partition (cell a) ((installed.chart (ownerAt a)).symm y)
            (∀ a, many a →
              let W := base a
              (MaterialGridKernelCosts.rates basis (inverse i)).buffered.words tensor dual basis
                ({W.blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
                (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows ∧
              W.domain ∩ tsupport (maskAt a) ⊆ W.outerBody ∧
              G.body (cell a) ⊆ W.domain ∧ (installed.chart (ownerAt a)).symm '' W.outerBody ⊆ installed.window (ownerAt a) ∧
              (W.exponent = exp₀ ∨ W.exponent = exp₀+2*par.β) ∧
              installed.amplitude^par.detLoss ≤ (book.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cell a)) ∧
            ∀ (primary second third : ForcingSeedRate) (τ : ℝ),
            let velocity := fun (Y : Weight) (rate : ForcingSeedRate) (prior : ℕ) =>
              ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β → ∀ o z, z ∈ installed.obs o →
                let v : Pos := ⟨Real.sqrt (installed.amplitude^y), Real.sqrt_pos.mpr
                  (Real.rpow_pos_of_pos installed.positive _)⟩
                installed.observedVelocityWindow Y o N v rate τ prior z
            velocity U primary 0 → (1 ≤ i.val → velocity V second 1) → (2 ≤ i.val → velocity Z third 2) →
            ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
              Nonempty (MixedCellPointTables (base a) installed U V Z i N (maskAt a)
                (ForcingSeedRate.fixed (carrierObservationCutoffPrice atlas N)) primary second third τ z) := by
  intro T
  obtain ⟨A,hA,P₀,hP,useHigher⟩ := registered_selected_joined_blanks_higher tensor metric dual basis
    atlas windows J h i orderPos C α₀ L₀ R₀ K value nonneg
  refine ⟨A,hA,P₀,hP,?_⟩
  intro cost rates budget
  obtain ⟨gain,nn,buy⟩ := useHigher
  refine ⟨gain,nn,?_⟩
  intro stage par c s small blocks g₁ F regular μ low hμ one state
  exact buy stage par c s small blocks g₁ F regular μ low hμ one state J le_rfl

#print axioms registered_selected_joined_blanks

section RegisteredKeep
open CriticalEmbedding.Phase1

/-- Constant kernel chart used only at indices outside the mixed filter.
Its kernel is the one at a real room center. -/
private def registered_idle_word
    {L₁ : Type*} {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
    [FiniteDimensional ℝ S₁] {h : ℕ} (o : L₁)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (B : S₁ →L[ℝ] CriticalEmbedding.E h)
    (e : B.ker ≃ₗᵢ[ℝ] Model) :
    MixedIntegerWord Letter L₁ S₁ Model n h :=
  let i := e.symm.toContinuousLinearEquiv
  let ker : KernelAtlasChart (fun _ : Model => B) Model 0 :=
    { domain := univ
      isOpen_domain := isOpen_univ
      center_mem := mem_univ _
      inclusion := fun _ => B.ker.subtypeL.comp i.toContinuousLinearMap
      smooth_inclusion := contDiffOn_const
      coordinates := i.symm.toContinuousLinearMap.comp B.ker.orthogonalProjectionOnto
      fiberEquiv := fun _ _ => i
      inclusion_eq := fun _ _ _ => rfl
      coordinates_eq := by
        intro x hx v
        change i.symm (B.ker.orthogonalProjectionOnto (v : S₁)) = i.symm v
        simp }
  ⟨o,0,0,0,0,0,0,∅,∅,∅,fun _ => metric,fun _ => B,0,0,0,ker,0⟩

set_option maxHeartbeats 145000000 in
/-- Elect all three charges before the sampling parameters. The same
maximum budget buys every selected mixed cell. The remaining indices
are never read by the mixed solver. -/
theorem registered_prepaid_joined_kept_higher
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J h:ℕ) (orderPos:1≤J)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ inverse : Fin 3 → MixedInverseRates, ∃ kernel : Fin 3 → MaterialGridKernelCosts,
    ∃ charge : ℝ, 0 ≤ charge ∧
      let rates := fun t => MaterialGridKernelCosts.rates basis (inverse t)
      let angles := fun j => (kernel j).spectralFraction tensor dual basis (inverse j)
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        ∀ Dsrc : ℕ, J ≤ Dsrc → PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage Dsrc state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ),
          let exp₀:=blockExponent stage
          let waves:=chargedWavelengthRegister (fun a=>if fine a then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀) later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →


          state.amplitude ≤ (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose →
          ∀ (book : NativeGridSeedCosts) (i : Fin 3), (C:ℝ) ≤ (book.det i:ℝ) →
          OriginalChargedRadialMeshAt atlas windows par (commonMaterialSpectralFraction angles)
            (commonMaterialDeterminantPrice book.determinant) state.amplitude state.positive →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
          ∀ {Node : Type*} [Fintype Node] [DecidableEq Node]
            (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
            (center : Node → Model) (tag : Node → ↥E₀.labels)
            (band : Node → ℝ) (field : Node → Node → StrongDual ℝ Model),
          (∀ a, band a = exp₀ ∨ band a = exp₀+2*par.β) →
          let own := fun a => owner (tag a).val
          (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
            cover.body (number a) ⊆ Metric.closedBall (center a)
              (Real.sqrt (n:ℝ)*(Real.sqrt (state.amplitude^(band a))*(2/state.amplitude^par.β))) ∧
            center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
            (geometry (number a)).1 = own a) →
          let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
          ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →

          ∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
            (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
          (∀ t, G.body t = physicalGridSourceBody atlas c s origins b (G.origin t) (index t)) →
          (∀ t, (G.partition t : M → ℝ) = physicalGridMask atlas c s origins b (G.origin t) (index t)) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          (∀ t : Fin G.count,
           let o := ownerAt t
           let idx := index (cell t)
           let word := label t
          let z := nativeGridCenter (origins o) b idx
          let shifted := fun _ : L₁ => z
          let zero := fun _ : Fin n => (0:ℤ)
          let O := nativeGridPaletteWindow installed shifted large o zero
          nativeGridCenter (shifted o) large zero = z ∧
          (physicalGridSourceBody atlas c s shifted large o zero).Nonempty ∧
          word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) (i.val+2) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (o)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart geometry other (site.chart (o)) z
                  let key := fun k : Node => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Node => ∃ y ∈ O, (site.chart (o)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = state.amplitude^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ state.amplitude^par.detLoss ∧
                      ∃ visible : center a ∈ (R (tag a).val).packet.window,
                        let frame := (R (tag a).val).packet.actualKernelCoordinates (center a) visible
                        charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
                          ((R (tag a).val).normal.row (center a)) frame reference).det|)) →

          ∀ grade : ℕ,
          let depth := nativeGridFeedbackDepth n stage
          J = quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
            depth (0:Fin 2).castSucc + 3 →
          let N := quarticFeedbackSourceOrder grade depth i
          let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
          let prices := book.physicalAtlasPrices atlas windows.window windows.closed windows.inside
            stage grade
          let amounts := prepaidGridBook (κ:=Letter) («ι»:=L₁) (q:=h) (M:=M) tensor dual basis
            grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate L₁ n)
          let τ := par.β+par.η
          let velocity := fun (Y : Weight) (rate : ForcingSeedRate) (prior : ℕ) =>
            ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β → ∀ o z, z ∈ installed.obs o →
              let v : Pos := ⟨Real.sqrt (installed.amplitude^y), Real.sqrt_pos.mpr
                (Real.rpow_pos_of_pos installed.positive _)⟩
              installed.observedVelocityWindow Y o N v rate τ prior z
          ∀ _point : M,
          ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
            let base := mixedGridWord installed G.labels G.origin shape
            let maskAt := fun (a : Fin G.count) (y : Model) =>
              G.partition (cell a) ((installed.chart (ownerAt a)).symm y)
            (∀ a, many a →
              (rates i).buffered.words tensor dual basis
                ({(base a).blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
                (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows) ∧
            (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
            (∀ a, many a → (base a).samples = G.body (cell a)) ∧
            (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
            (∀ a, many a → (installed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ installed.window (ownerAt a)) ∧
            (∀ a, many a → (base a).exponent = exp₀ ∨ (base a).exponent = exp₀+2*par.β) ∧
            (∀ a, many a → installed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
            (velocity U (amounts.2 0) 0 → (1 ≤ i.val → velocity V (amounts.2 1) 1) →
             (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
             ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
               Nonempty (MixedCellPointTables (base a) installed U V Z i N (maskAt a)
                 (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z)) := by
  classical
  intro T
  have elect (i : Fin 3) := registered_selected_joined_blanks_higher tensor metric dual basis atlas windows
    J h i orderPos C α₀ L₀ R₀ K value nonneg
  choose A hA P₀ hP gain nn pay using elect
  let cost := fun (i : Fin 3) (j : ℕ) => ∑ l : Fin h,
    materialTensorPullbackPrice j (A i)*(‖physicalNormalColumnRead tensor l‖*R₀)
  let inverse := fun i => measuredGridInverseRates α₀ L₀ (cost i J) (1+P₀ i*K)
    (((J.factorial:ℝ)*(A i)^J)*2) value T J
  let kernel := fun i => measuredGridKernelCosts (cost i 1) value T (i.val+2)
  let charge := ∑ i, gain i
  have bound (i : Fin 3) : gain i ≤ charge :=
    Finset.single_le_sum (f:=gain) (fun j _ => nn j) (Finset.mem_univ i)
  refine ⟨inverse,kernel,charge,Finset.sum_nonneg (fun i _ => nn i),?_⟩
  intro rates angles stage par c s small blocks g₁ F regular μ low hμ one state Dsrc fitsOrder source std exp ph wv
    site owner H laws bodies r R E₀ U src other fine later exp₀ waves phase installed cover geometry room
    layout named bounded w width bumps wide δ B hB hd compare carried early book i detLe funded prices
    Node finite dec number zone center tag band field bands own matched b large big origins V Z Cut fint G
    index body mask label cell many ownerAt selected grade depth orderEq N rows atlasPrices amounts τ velocity point
  have available := pay i stage par c s small blocks g₁ F regular μ low hμ one state Dsrc fitsOrder source std exp ph wv
    owner H laws bodies r R E₀ U src other fine later cover geometry room layout named bounded
    w width bumps wide δ B hB hd compare carried early charge inverse kernel book rfl rfl detLe (bound i)
    funded prices number zone center tag band field bands matched large big origins V Z G index body mask
    selected grade orderEq
  rcases available with onlySingles | ⟨shape,purchased⟩
  · let A₀ := R point
    let idle := registered_idle_word (owner point) metric (A₀.normal.row A₀.center)
      (A₀.packet.actualKernelCoordinates A₀.center (A₀.subset (Metric.mem_ball_self A₀.positive)))
    refine ⟨fun _ _ => idle,?_⟩
    intro base maskAt
    have empty (a) (ha : many a) : False := (Nat.not_lt_of_ge ha) (Nat.lt_succ_of_le (onlySingles a))
    exact ⟨fun a ha => (empty a ha).elim,fun a ha => (empty a ha).elim,
      fun a ha => (empty a ha).elim,fun a ha => (empty a ha).elim,
      fun a ha => (empty a ha).elim,fun a ha => (empty a ha).elim,
      fun a ha => (empty a ha).elim,fun _ _ _ a ha => (empty a ha).elim⟩
  refine ⟨shape,?_⟩
  intro base maskAt
  obtain ⟨raw,tables⟩ := purchased
  exact ⟨fun a ha => (raw a ha).1,fun a ha => (raw a ha).2.1,
    fun a ha => (raw a ha).2.2.2.2.2.2,fun a ha => (raw a ha).2.2.1,
    fun a ha => (raw a ha).2.2.2.1,fun a ha => (raw a ha).2.2.2.2.1,
    fun a ha => (raw a ha).2.2.2.2.2.1,
    tables (amounts.2 0) (amounts.2 1) (amounts.2 2) τ⟩

#print axioms registered_prepaid_joined_kept_higher

theorem registered_prepaid_joined_kept
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (J h:ℕ) (orderPos:1≤J)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let T:ℝ:=atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
    ∃ inverse : Fin 3 → MixedInverseRates, ∃ kernel : Fin 3 → MaterialGridKernelCosts,
    ∃ charge : ℝ, 0 ≤ charge ∧
      let rates := fun t => MaterialGridKernelCosts.rates basis (inverse t)
      let angles := fun j => (kernel j).spectralFraction tensor dual basis (inverse j)
      ∀ (stage:ℕ) (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage J state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (fine:Fin U.weight.count→Bool) (later:(ℕ⊕ℕ)→ℝ),
          let exp₀:=blockExponent stage
          let waves:=chargedWavelengthRegister (fun a=>if fine a then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀) later
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase waves
          ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) → (∀a,‖(geometry a).2.2‖≤value) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →


          state.amplitude ≤ (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose →
          ∀ (book : NativeGridSeedCosts) (i : Fin 3), (C:ℝ) ≤ (book.det i:ℝ) →
          OriginalChargedRadialMeshAt atlas windows par (commonMaterialSpectralFraction angles)
            (commonMaterialDeterminantPrice book.determinant) state.amplitude state.positive →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
          ∀ {Node : Type*} [Fintype Node] [DecidableEq Node]
            (number : Node ≃ Fin U.weight.count) (zone : Node → Finset Node)
            (center : Node → Model) (tag : Node → ↥E₀.labels)
            (band : Node → ℝ) (field : Node → Node → StrongDual ℝ Model),
          (∀ a, band a = exp₀ ∨ band a = exp₀+2*par.β) →
          let own := fun a => owner (tag a).val
          (∀ a, room (number a) = tag a ∧ (src (number a)).center = center a ∧
            cover.body (number a) ⊆ Metric.closedBall (center a)
              (Real.sqrt (n:ℝ)*(Real.sqrt (state.amplitude^(band a))*(2/state.amplitude^par.β))) ∧
            center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
            (geometry (number a)).1 = own a) →
          let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
          ∀ large : Pos, (large:ℝ) = 4*((n:ℝ)+1)*(1+B*(B*2+2))*(b:ℝ) →

          ∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
            (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
          (∀ t, G.body t = physicalGridSourceBody atlas c s origins b (G.origin t) (index t)) →
          (∀ t, (G.partition t : M → ℝ) = physicalGridMask atlas c s origins b (G.origin t) (index t)) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          (∀ t : Fin G.count,
           let o := ownerAt t
           let idx := index (cell t)
           let word := label t
          let z := nativeGridCenter (origins o) b idx
          let shifted := fun _ : L₁ => z
          let zero := fun _ : Fin n => (0:ℤ)
          let O := nativeGridPaletteWindow installed shifted large o zero
          nativeGridCenter (shifted o) large zero = z ∧
          (physicalGridSourceBody atlas c s shifted large o zero).Nonempty ∧
          word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) (i.val+2) ∧
                 (2 ≤ word.support.card →
                  let J₀ := fun a => fderiv ℝ (((site.chart (own a)):M→Model) ∘
                    ((site.chart (o)).symm:Model→M)) z
                  let ξ := chargedObservedFrequency site.chart geometry other (site.chart (o)) z
                  let key := fun k : Node => (Sum.inl (number k).val : ℕ⊕ℕ)
                  let hit := fun k : Node => ∃ y ∈ O, (site.chart (o)).symm y ∈
                    (site.chart (cover.source (number k))).symm '' cover.body (number k)
                  let wave := fun t : Bool => if t then state.amplitude^(exp₀+2*par.β) else state.amplitude^exp₀
                  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
                  ∃ sg : Fin 4 → Fin 3, ∃ letters : Fin 4 → Node,
                    (some sg,letters) ∈ registeredClusterTests zone ∧
                    let u := quarticOccurrenceWord sg letters
                    let fast := decide (∃ k ∈ u.support, fine (number k) = true)
                    u.support.image key = word.support ∧ (∀ k ∈ u.support, hit k) ∧
                    wave fast = state.amplitude^y ∧
                    ∃ a ∈ u.support,
                      let reference := ∑ k ∈ u.support,
                        ((u k:ℝ)*(wave fast/wave (fine (number k)))) • field a k
                      let actual := ∑ l ∈ word.support, ((word l:ℝ)*(state.amplitude^y/waves l)) • ξ l
                      ‖reference.comp (J₀ a) - actual‖ ≤ state.amplitude^par.detLoss ∧
                      ∃ visible : center a ∈ (R (tag a).val).packet.window,
                        let frame := (R (tag a).val).packet.actualKernelCoordinates (center a) visible
                        charge*state.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
                          ((R (tag a).val).normal.row (center a)) frame reference).det|)) →

          ∀ grade : ℕ,
          let depth := nativeGridFeedbackDepth n stage
          J = quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
            depth (0:Fin 2).castSucc + 3 →
          let N := quarticFeedbackSourceOrder grade depth i
          let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
          let prices := book.physicalAtlasPrices atlas windows.window windows.closed windows.inside
            stage grade
          let amounts := prepaidGridBook (κ:=Letter) («ι»:=L₁) (q:=h) (M:=M) tensor dual basis
            grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate L₁ n)
          let τ := par.β+par.η
          let velocity := fun (Y : Weight) (rate : ForcingSeedRate) (prior : ℕ) =>
            ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β → ∀ o z, z ∈ installed.obs o →
              let v : Pos := ⟨Real.sqrt (installed.amplitude^y), Real.sqrt_pos.mpr
                (Real.rpow_pos_of_pos installed.positive _)⟩
              installed.observedVelocityWindow Y o N v rate τ prior z
          ∀ _point : M,
          ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
            let base := mixedGridWord installed G.labels G.origin shape
            let maskAt := fun (a : Fin G.count) (y : Model) =>
              G.partition (cell a) ((installed.chart (ownerAt a)).symm y)
            (∀ a, many a →
              (rates i).buffered.words tensor dual basis
                ({(base a).blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
                (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows) ∧
            (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
            (∀ a, many a → (base a).samples = G.body (cell a)) ∧
            (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
            (∀ a, many a → (installed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ installed.window (ownerAt a)) ∧
            (∀ a, many a → (base a).exponent = exp₀ ∨ (base a).exponent = exp₀+2*par.β) ∧
            (∀ a, many a → installed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
            (velocity U (amounts.2 0) 0 → (1 ≤ i.val → velocity V (amounts.2 1) 1) →
             (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
             ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
               Nonempty (MixedCellPointTables (base a) installed U V Z i N (maskAt a)
                 (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z)) := by
  intro T
  obtain ⟨inverse,kernel,charge,nn,all⟩ := registered_prepaid_joined_kept_higher tensor metric dual basis
    atlas windows J h orderPos C α₀ L₀ R₀ K value nonneg
  refine ⟨inverse,kernel,charge,nn,?_⟩
  intro rates angles stage par c s small blocks g₁ F regular μ low hμ one state
  exact all stage par c s small blocks g₁ F regular μ low hμ one state J le_rfl

#print axioms registered_prepaid_joined_kept

set_option maxHeartbeats 180000000 in
/-- Simultaneous purchase from one elected band and its measured primary.
The precision of the source is the actual feedback order. Row tariffs use
only the shorter order already available for the normal rows. -/
theorem registered_actual_kept
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (stage grade h:ℕ)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
      depth (0:Fin 2).castSucc + 3
    ∃ inverse : Fin 3 → MixedInverseRates, ∃ kernel : Fin 3 → MaterialGridKernelCosts,
    ∃ charge : ℝ, 0 ≤ charge ∧
      let rates := fun t => MaterialGridKernelCosts.rates basis (inverse t)
      let angles := fun j => (kernel j).spectralFraction tensor dual basis (inverse j)
      ∀ (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:{u:ℝ//0<u}) (small:(s:ℝ)≤1) (blocks:ℕ→TransferBlock)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage (quarticFeedbackOrder grade depth) state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (color:Bool) (later:(ℕ⊕ℕ)→ℝ),
    let exp₀ := blockExponent stage
    let fine := fun _ : Fin U.weight.count => color
    let wave₀ := fun t : Bool => if t then site.amplitude^(exp₀+2*par.β) else site.amplitude^exp₀
    let x := if color then exp₀+2*par.β else exp₀
    let waves := chargedWaveRegister U.weight.count (Real.sqrt (site.amplitude^x)) later
    let phase:=chargedPhaseRegister src other
    let installed:=site.withMaterialPhases phase waves
    ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →


          state.amplitude ≤ (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose →
          ∀ (book : NativeGridSeedCosts) (i : Fin 3), (C:ℝ) ≤ (book.det i:ℝ) →
          OriginalChargedRadialMeshAt atlas windows par (commonMaterialSpectralFraction angles)
            (commonMaterialDeterminantPrice book.determinant) state.amplitude state.positive →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
    ∀ {Node Key : Type*} [Fintype Node] [DecidableEq Node] [Fintype Key] [DecidableEq Key]
      (number : Node ≃ Fin U.weight.count) (emb : Node → Key), Function.Injective emb →
    ∀ (bank : Key → Finset Key) (base : Key → Model) (label₀ : Key → ↥E₀.labels)
      (ref : Key → Key → Model) (read : Key → Key → StrongDual ℝ Model),
    let zone := registeredActualZone emb bank
    let center := fun a => base (emb a)
    let tag := fun a => label₀ (emb a)
    let own := fun a => owner (tag a).val
    let field := fun a k => read (emb a) (emb k)
    let reach := Real.sqrt (n:ℝ)*(Real.sqrt (site.amplitude^x)*(2/site.amplitude^par.β))
    (∀ a : Node,
      room (number a) = tag a ∧ (src (number a)).center = center a ∧
      cover.body (number a) ⊆ Metric.closedBall (center a) reach ∧
      center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
      (geometry (number a)).1 = own a ∧ ‖(geometry (number a)).2.2‖ ≤ value) →
    (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key), (some sg,letters) ∈ registeredClusterTests bank →
       let word := quarticOccurrenceWord sg letters
       let fast := decide (∃ _k ∈ word.support, color = true)
       ∃ a ∈ word.support, ∃ visible : ref a a ∈ (R (label₀ a).val).packet.window,
          let frame := (R (label₀ a).val).packet.actualKernelCoordinates (ref a a) visible
          charge*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
            ((R (label₀ a).val).normal.row (ref a a)) frame
            (∑ k ∈ word.support, ((word k:ℝ)*(wave₀ fast/wave₀ color)) • read a k)).det|) →
    let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
    ∀ large : Pos,
      (large:ℝ) = (4*((n:ℝ)+1)*(1+B*(B*2+2)))*(b:ℝ) →
    let radius := ((n:ℝ)+1)*(b:ℝ)
    (site.scale:ℝ)*(B*(2*radius)+2*radius) ≤ δ →
    (∀ (origins:L₁→Model) (o:L₁) (idx:Fin n→ℤ),
        (physicalGridSourceBody site.atlas site.center site.scale origins large o idx).Nonempty →
        let z₀ := nativeGridCenter (origins o) large idx
        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins large o idx,
          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
        let J := fun a : Node => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
        ∀ a k, hit a → hit k →
          emb k ∈ bank (emb a) ∧ ref (emb a) (emb a) = center a ∧
          ‖(geometry (number k)).2.2.comp (J k) - (field a k).comp (J a)‖ ≤ site.amplitude^par.detLoss/4) →
    ∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
      (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
      let room := fun c => tsupport (physicalGridMask site.atlas site.center site.scale origins b (G.origin c) (index c))
      let window := fun c => (site.chart (G.origin c)).symm ''
        (nativeGridPaletteWindow site origins b (G.origin c) (index c) ∪
          Metric.closedBall (nativeGridCenter (origins (G.origin c)) b (index c)) (materialGridRadius n b))
      (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins b (G.origin c) (index c)) →
      (∀ t, (G.partition t : M → ℝ) = physicalGridMask atlas c s origins b (G.origin t) (index t)) →
      (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) →
      (1 ≤ i.val → V.carriedByRooms window (fun c => U.occupiedLetters (room c))) →
      (2 ≤ i.val → Z.carriedByRooms window (fun c => U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          let N := quarticFeedbackSourceOrder grade depth i
          let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
          let prices := book.physicalAtlasPrices atlas windows.window windows.closed windows.inside
            stage grade
          let amounts := prepaidGridBook (κ:=Letter) («ι»:=L₁) (q:=h) (M:=M) tensor dual basis
            grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate L₁ n)
          let τ := par.β+par.η
          let velocity := fun (Y : Weight) (rate : ForcingSeedRate) (prior : ℕ) =>
            ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β → ∀ o z, z ∈ installed.obs o →
              let v : Pos := ⟨Real.sqrt (installed.amplitude^y), Real.sqrt_pos.mpr
                (Real.rpow_pos_of_pos installed.positive _)⟩
              installed.observedVelocityWindow Y o N v rate τ prior z
          ∀ _point : M,
          ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
            let base := mixedGridWord installed G.labels G.origin shape
            let maskAt := fun (a : Fin G.count) (y : Model) =>
              G.partition (cell a) ((installed.chart (ownerAt a)).symm y)
            (∀ a, many a →
              (rates i).buffered.words tensor dual basis
                ({(base a).blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
                (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows) ∧
            (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
            (∀ a, many a → (base a).samples = G.body (cell a)) ∧
            (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
            (∀ a, many a → (installed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ installed.window (ownerAt a)) ∧
            (∀ a, many a → (base a).exponent = exp₀ ∨ (base a).exponent = exp₀+2*par.β) ∧
            (∀ a, many a → installed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
            (velocity U (amounts.2 0) 0 → (1 ≤ i.val → velocity V (amounts.2 1) 1) →
             (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
             ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
               Nonempty (MixedCellPointTables (base a) installed U V Z i N (maskAt a)
                 (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z)) := by
  classical
  intro depth J
  have grades := (PaidMaterialGrades.fixedFlight n).orders stage grade
  have high : J ≤ quarticFeedbackOrder grade depth :=
    (Nat.le_add_right J 514).trans grades.2
  obtain ⟨inverse,kernel,charge,nn,pay⟩ := registered_prepaid_joined_kept_higher tensor metric
    dual basis atlas windows J h grades.1 C α₀ L₀ R₀ K value nonneg
  refine ⟨inverse,kernel,charge,nn,?_⟩
  intro rates angles par c s small blocks g₁ F regular μ low hμ one state source std exp ph wv
    site owner H laws bodies r R E₀ U src other color later exp₀ fine wave₀ x
  rw [registered_actual_wavelength _ _ site.positive x]
  intro waves phase installed cover geometry room layout named w width bumps wide δ B hB hd compare carried
    early book i detLe funded prices Node Key _ _ _ _ number emb inj bank base label₀ ref read zone center tag
    own field reach nodes passed b large big radius path comparisonRows origins V Z Cut _ G index cells window
    body mask alphabet second third label cell many ownerAt
  have bounded (l : Fin U.weight.count) : ‖(geometry l).2.2‖ ≤ value := by
    obtain ⟨a,rfl⟩ := number.surjective l
    exact (nodes a).2.2.2.2.2
  have band : x = exp₀ ∨ x = exp₀+2*par.β := by
    dsimp only [x]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have selected := registered_actual_selected tensor metric dual basis site par owner H laws bodies r R
    E₀ U src other color later charge cover geometry named number emb inj bank base label₀ ref read
    (fun a => (nodes a).2.2.2.2.1) passed b large δ B hB compare carried funded.2.2.2.1 big path
    comparisonRows origins V Z i G index body alphabet second third
  exact pay stage par c s small blocks g₁ F regular μ low hμ one state (quarticFeedbackOrder grade depth)
    high source std exp ph wv owner H laws bodies r R E₀ U src other fine later cover geometry room
    layout named bounded w width bumps wide δ B hB hd compare carried early book i detLe funded prices
    number zone center tag (fun _ => x) field (fun _ => band)
    (fun a => ⟨(nodes a).1,(nodes a).2.1,(nodes a).2.2.1,(nodes a).2.2.2.1,(nodes a).2.2.2.2.1⟩)
    large big origins V Z G index body mask selected grade rfl

#print axioms registered_actual_kept

set_option maxHeartbeats 180000000 in
/-- Use the paid failed state itself to cover all kept cells. Changing
the returned means leaves the determinant and primary rates unchanged. -/
theorem registered_actual_failed_kept_reserved
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (chosen:PhysicalTransferBlocks atlas) (stage h:ℕ)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value)
    (spatialLoss : ℕ) :
    let grade := (chosen.block (stage+1)).grade
    let blocks := chosen.block
    let det := fun _ : Fin 3 => C
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
      depth (0:Fin 2).castSucc + 3
    ∃ inverse : Fin 3 → MixedInverseRates, ∃ kernel : Fin 3 → MaterialGridKernelCosts,
    ∃ charge : ℝ, 0 ≤ charge ∧
      let rates := fun t => MaterialGridKernelCosts.rates basis (inverse t)
      let angles := fun j => (kernel j).spectralFraction tensor dual basis (inverse j)
      ∀ (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:Pos) (small:(s:ℝ)≤1)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
      ∀ (count slots dv:ℕ) (power:Pos) (u:ℝ) (reply:RegisteredPhysicalQuote),
        reply.inverse = inverse → reply.kernel = kernel →
        reply.PaidFailure (q:=h) tensor dual basis windows stage grade count slots det dv power par
          R₀ K u chosen c s small g₁ F regular μ hμ one state spatialLoss →
        let cost := registeredFirstMovement (registeredPhysicalAtomsFrom windows stage grade count slots
          (registeredReservedSeed det spatialLoss) dv power reply.pre reply.mass reply.intensity reply.shape reply.frequency)
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage (quarticFeedbackOrder grade depth) state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (color:Bool) (later:(ℕ⊕ℕ)→ℝ),
    let exp₀ := blockExponent stage
    let fine := fun _ : Fin U.weight.count => color
    let wave₀ := fun t : Bool => if t then site.amplitude^(exp₀+2*par.β) else site.amplitude^exp₀
    let x := if color then exp₀+2*par.β else exp₀
    let waves := chargedWaveRegister U.weight.count (Real.sqrt (site.amplitude^x)) later
    let phase:=chargedPhaseRegister src other
    let installed:=site.withMaterialPhases phase waves
    ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →


          state.amplitude ≤ (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
    ∀ {Node Key : Type*} [Fintype Node] [DecidableEq Node] [Fintype Key] [DecidableEq Key]
      (number : Node ≃ Fin U.weight.count) (emb : Node → Key), Function.Injective emb →
    ∀ (bank : Key → Finset Key) (base : Key → Model) (label₀ : Key → ↥E₀.labels)
      (ref : Key → Key → Model) (read : Key → Key → StrongDual ℝ Model),
    let zone := registeredActualZone emb bank
    let center := fun a => base (emb a)
    let tag := fun a => label₀ (emb a)
    let own := fun a => owner (tag a).val
    let field := fun a k => read (emb a) (emb k)
    let reach := Real.sqrt (n:ℝ)*(Real.sqrt (site.amplitude^x)*(2/site.amplitude^par.β))
    (∀ a : Node,
      room (number a) = tag a ∧ (src (number a)).center = center a ∧
      cover.body (number a) ⊆ Metric.closedBall (center a) reach ∧
      center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
      (geometry (number a)).1 = own a ∧ ‖(geometry (number a)).2.2‖ ≤ value) →
    (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key), (some sg,letters) ∈ registeredClusterTests bank →
       let word := quarticOccurrenceWord sg letters
       let fast := decide (∃ _k ∈ word.support, color = true)
       ∃ a ∈ word.support, ∃ visible : ref a a ∈ (R (label₀ a).val).packet.window,
          let frame := (R (label₀ a).val).packet.actualKernelCoordinates (ref a a) visible
          charge*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
            ((R (label₀ a).val).normal.row (ref a a)) frame
            (∑ k ∈ word.support, ((word k:ℝ)*(wave₀ fast/wave₀ color)) • read a k)).det|) →
    let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
    ∀ large : Pos,
      (large:ℝ) = (4*((n:ℝ)+1)*(1+B*(B*2+2)))*(b:ℝ) →
    let radius := ((n:ℝ)+1)*(b:ℝ)
    (site.scale:ℝ)*(B*(2*radius)+2*radius) ≤ δ →
    (∀ (origins:L₁→Model) (o:L₁) (idx:Fin n→ℤ),
        (physicalGridSourceBody site.atlas site.center site.scale origins large o idx).Nonempty →
        let z₀ := nativeGridCenter (origins o) large idx
        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins large o idx,
          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
        let J := fun a : Node => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
        ∀ a k, hit a → hit k →
          emb k ∈ bank (emb a) ∧ ref (emb a) (emb a) = center a ∧
          ‖(geometry (number k)).2.2.comp (J k) - (field a k).comp (J a)‖ ≤ site.amplitude^par.detLoss/4) →
    ∀ (i:Fin 3) (reserve:Fin 2→ForcingSeedRate),
    let book : NativeGridSeedCosts := {cost with mean := reserve}
    ∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
      (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
      let room := fun c => tsupport (physicalGridMask site.atlas site.center site.scale origins b (G.origin c) (index c))
      let window := fun c => (site.chart (G.origin c)).symm ''
        (nativeGridPaletteWindow site origins b (G.origin c) (index c) ∪
          Metric.closedBall (nativeGridCenter (origins (G.origin c)) b (index c)) (materialGridRadius n b))
      (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins b (G.origin c) (index c)) →
      (∀ t, (G.partition t : M → ℝ) = physicalGridMask atlas c s origins b (G.origin t) (index t)) →
      (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) →
      (1 ≤ i.val → V.carriedByRooms window (fun c => U.occupiedLetters (room c))) →
      (2 ≤ i.val → Z.carriedByRooms window (fun c => U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          let N := quarticFeedbackSourceOrder grade depth i
          let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
          let prices := book.physicalAtlasPrices atlas windows.window windows.closed windows.inside
            stage grade
          let amounts := prepaidGridBook (κ:=Letter) («ι»:=L₁) (q:=h) (M:=M) tensor dual basis
            grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate L₁ n)
          let τ := par.β+par.η
          let velocity := fun (Y : Weight) (rate : ForcingSeedRate) (prior : ℕ) =>
            ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β → ∀ o z, z ∈ installed.obs o →
              let v : Pos := ⟨Real.sqrt (installed.amplitude^y), Real.sqrt_pos.mpr
                (Real.rpow_pos_of_pos installed.positive _)⟩
              installed.observedVelocityWindow Y o N v rate τ prior z
          velocity U cost.primary 0 →
          (1 ≤ i.val → velocity V (amounts.2 1) 1) →
          (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
          ∀ _point : M,
          ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
            let base := mixedGridWord installed G.labels G.origin shape
            let maskAt := fun (a : Fin G.count) (y : Model) =>
              G.partition (cell a) ((installed.chart (ownerAt a)).symm y)
            (∀ a, many a →
              (rates i).buffered.words tensor dual basis
                ({(base a).blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
                (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows) ∧
            (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
            (∀ a, many a → (base a).samples = G.body (cell a)) ∧
            (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
            (∀ a, many a → (installed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ installed.window (ownerAt a)) ∧
            (∀ a, many a → (base a).exponent = exp₀ ∨ (base a).exponent = exp₀+2*par.β) ∧
            (∀ a, many a → installed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
             ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
               Nonempty (MixedCellPointTables (base a) installed U V Z i N (maskAt a)
                 (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z) := by
  classical
  intro grade blocks det depth J
  obtain ⟨inverse,kernel,charge,nn,buy⟩ := registered_actual_kept tensor metric dual basis atlas windows
    stage grade h C α₀ L₀ R₀ K value nonneg
  refine ⟨inverse,kernel,charge,nn,?_⟩
  intro rates angles par c s small g₁ F regular μ low hμ one state count slots dv power u reply
    inverseEq kernelEq paid cost source std exp ph wv site owner H laws bodies r R E₀ U src other
    color later exp₀ fine wave₀ x waves phase installed cover geometry room layout named w width bumps wide
    δ B hB hd compare carried early prices Node Key _ _ _ _ number emb inj bank base label₀ ref read zone
    center tag own field reach nodes passed b large big radius path comparisonRows i reserve book
    origins V Z Cut _ G index cells window body mask alphabet second third label cell many ownerAt N rows
    atlasPrices amounts τ velocity primary previous last point
  have funded : OriginalChargedRadialMeshAt atlas windows par (commonMaterialSpectralFraction angles)
      (commonMaterialDeterminantPrice book.determinant) state.amplitude state.positive := by
    dsimp only [angles]
    rw [← inverseEq,← kernelEq]
    exact paid.2.2.1
  obtain ⟨shape,fields⟩ := buy par c s small blocks g₁ F regular μ low hμ one state source std exp ph wv
    owner H laws bodies r R E₀ U src other color later cover geometry room layout named w width bumps wide
    δ B hB hd compare carried early book i le_rfl funded prices number emb inj bank base label₀ ref read
    nodes passed large big path comparisonRows origins V Z G index body mask alphabet second third point
  refine ⟨shape,?_⟩
  intro baseWord maskAt
  obtain ⟨words,outer,samples,domain,visible,band,margin,tables⟩ := fields
  exact ⟨words,outer,samples,domain,visible,band,margin,tables primary previous last⟩

#print axioms registered_actual_failed_kept_reserved

set_option maxHeartbeats 180000000 in
theorem registered_actual_failed_kept
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model) (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (atlas:BufferedScalarAtlas L₁ n M) (windows:MixedPriceGeometry atlas)
    (chosen:PhysicalTransferBlocks atlas) (stage h:ℕ)
    (C:{z:ℝ//0<z}) (α₀:{z:ℝ//0<z}) (L₀ R₀ K value:ℝ) (nonneg:0≤value) :
    let grade := (chosen.block (stage+1)).grade
    let blocks := chosen.block
    let det := fun _ : Fin 3 => C
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
      depth (0:Fin 2).castSucc + 3
    ∃ inverse : Fin 3 → MixedInverseRates, ∃ kernel : Fin 3 → MaterialGridKernelCosts,
    ∃ charge : ℝ, 0 ≤ charge ∧
      let rates := fun t => MaterialGridKernelCosts.rates basis (inverse t)
      let angles := fun j => (kernel j).spectralFraction tensor dual basis (inverse j)
      ∀ (par:PhysicalFeedbackParameters n stage) (c:L₁→Model) (s:Pos) (small:(s:ℝ)≤1)
        (g₁:Reference.Draft.Metric n M) (F:M→Target) (regular:ContMDiff IM 𝓘(ℝ,Target) ∞ F)
        (μ low:ℝ) (hμ:0<μ) (one:μ≤1) (state:PhysicalIterationState (n:=n) (M:=M)),
      ∀ (count slots dv:ℕ) (power:Pos) (u:ℝ) (reply:RegisteredPhysicalQuote),
        reply.inverse = inverse → reply.kernel = kernel →
        reply.PaidFailure (q:=h) tensor dual basis windows stage grade count slots det dv power par
          R₀ K u chosen c s small g₁ F regular μ hμ one state →
        let cost := registeredFirstMovement (registeredPhysicalAtoms windows stage grade count slots
          det dv power reply.pre reply.mass reply.intensity reply.shape reply.frequency)
        PhysicalCorrectionOrderAt atlas c s blocks g₁ F μ L₀ α₀ low stage (quarticFeedbackOrder grade depth) state →
        PhysicalIterationStandard atlas c s small blocks g₁ F ((s:ℝ)*μ) stage state →
        (blocks stage).ε=blockExponent stage/2048 →
      ∀(ph:L₁→(ℕ⊕ℕ)→Model→ℝ) (wv:L₁→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
          stage par.β par.beta_pos.le par.fine_width state ph wv
        ∀ (owner:M→L₁) (H:L₁→Type*) (laws:∀i,H i→∀k,Measure (NativeMarkSource 96 k))
          (bodies:∀i,H i→∀k,Set (NativeMarkSource 96 k)) (r:ℝ)
          (R:∀x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (laws (owner x)) (bodies (owner x)) r x)
          (E₀:ReachedGaussianPartition R) (U:MixedPhysicalWeight (ℕ⊕ℕ) n M)
          (src:Fin U.weight.count→FixedGaussianMaterial site) (other:(ℕ⊕ℕ)→M→ℝ) (color:Bool) (later:(ℕ⊕ℕ)→ℝ),
    let exp₀ := blockExponent stage
    let fine := fun _ : Fin U.weight.count => color
    let wave₀ := fun t : Bool => if t then site.amplitude^(exp₀+2*par.β) else site.amplitude^exp₀
    let x := if color then exp₀+2*par.β else exp₀
    let waves := chargedWaveRegister U.weight.count (Real.sqrt (site.amplitude^x)) later
    let phase:=chargedPhaseRegister src other
    let installed:=site.withMaterialPhases phase waves
    ∀ (cover:MixedPrimaryCover installed U) (geometry:Fin U.weight.count→L₁×Model×StrongDual ℝ Model)
            (room:Fin U.weight.count→↥E₀.labels),E₀.ChargedBufferedLayout R cover src geometry room →
            (∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) →
          ∀(w:{u:ℝ//0<u}), (w:ℝ)=33*state.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 →
            E₀.PhysicalBumps R w → (∀i:↥E₀.labels,16*(w:ℝ)≤E₀.width i.val) →
          ∀(δ B:ℝ), ∀ (hB:1≤B) (hd:0<δ), ChargedAtlasComparisonNear atlas windows δ B →
            (∀o:L₁,tsupport (atlas.part o)⊆windows.window o) →


          state.amplitude ≤ (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose →
          (∀ i : ↥E₀.labels,
            PurchasedNormalRowBounds (R i.val).normal metric J (R i.val).packet.window
              (128*(w:ℝ)) R₀ K) →
    ∀ {Node Key : Type*} [Fintype Node] [DecidableEq Node] [Fintype Key] [DecidableEq Key]
      (number : Node ≃ Fin U.weight.count) (emb : Node → Key), Function.Injective emb →
    ∀ (bank : Key → Finset Key) (base : Key → Model) (label₀ : Key → ↥E₀.labels)
      (ref : Key → Key → Model) (read : Key → Key → StrongDual ℝ Model),
    let zone := registeredActualZone emb bank
    let center := fun a => base (emb a)
    let tag := fun a => label₀ (emb a)
    let own := fun a => owner (tag a).val
    let field := fun a k => read (emb a) (emb k)
    let reach := Real.sqrt (n:ℝ)*(Real.sqrt (site.amplitude^x)*(2/site.amplitude^par.β))
    (∀ a : Node,
      room (number a) = tag a ∧ (src (number a)).center = center a ∧
      cover.body (number a) ⊆ Metric.closedBall (center a) reach ∧
      center a ∈ Metric.closedBall (R (tag a).val).center (E₀.width (tag a).val) ∧
      (geometry (number a)).1 = own a ∧ ‖(geometry (number a)).2.2‖ ≤ value) →
    (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key), (some sg,letters) ∈ registeredClusterTests bank →
       let word := quarticOccurrenceWord sg letters
       let fast := decide (∃ _k ∈ word.support, color = true)
       ∃ a ∈ word.support, ∃ visible : ref a a ∈ (R (label₀ a).val).packet.window,
          let frame := (R (label₀ a).val).packet.actualKernelCoordinates (ref a a) visible
          charge*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
            ((R (label₀ a).val).normal.row (ref a a)) frame
            (∑ k ∈ word.support, ((word k:ℝ)*(wave₀ fast/wave₀ color)) • read a k)).det|) →
    let b : Pos := ⟨Real.sqrt (state.amplitude^exp₀),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
    ∀ large : Pos,
      (large:ℝ) = (4*((n:ℝ)+1)*(1+B*(B*2+2)))*(b:ℝ) →
    let radius := ((n:ℝ)+1)*(b:ℝ)
    (site.scale:ℝ)*(B*(2*radius)+2*radius) ≤ δ →
    (∀ (origins:L₁→Model) (o:L₁) (idx:Fin n→ℤ),
        (physicalGridSourceBody site.atlas site.center site.scale origins large o idx).Nonempty →
        let z₀ := nativeGridCenter (origins o) large idx
        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins large o idx,
          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
        let J := fun a : Node => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
        ∀ a k, hit a → hit k →
          emb k ∈ bank (emb a) ∧ ref (emb a) (emb a) = center a ∧
          ‖(geometry (number k)).2.2.comp (J k) - (field a k).comp (J a)‖ ≤ site.amplitude^par.detLoss/4) →
    ∀ (i:Fin 3) (reserve:Fin 2→ForcingSeedRate),
    let book : NativeGridSeedCosts := {cost with mean := reserve}
    ∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
      (G : RegisteredGridSpectrum installed U V Z i Cut) (index : Cut → Fin n → ℤ),
      let room := fun c => tsupport (physicalGridMask site.atlas site.center site.scale origins b (G.origin c) (index c))
      let window := fun c => (site.chart (G.origin c)).symm ''
        (nativeGridPaletteWindow site origins b (G.origin c) (index c) ∪
          Metric.closedBall (nativeGridCenter (origins (G.origin c)) b (index c)) (materialGridRadius n b))
      (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origins b (G.origin c) (index c)) →
      (∀ t, (G.partition t : M → ℝ) = physicalGridMask atlas c s origins b (G.origin t) (index t)) →
      (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) →
      (1 ≤ i.val → V.carriedByRooms window (fun c => U.occupiedLetters (room c))) →
      (2 ≤ i.val → Z.carriedByRooms window (fun c => U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
          let label := mixedGridLabel G.labels
          let cell := mixedGridCell G.labels
          let many := fun a : Fin G.count => 2 ≤ (label a).support.card
          let ownerAt := fun a => G.origin (cell a)
          let N := quarticFeedbackSourceOrder grade depth i
          let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
          let prices := book.physicalAtlasPrices atlas windows.window windows.closed windows.inside
            stage grade
          let amounts := prepaidGridBook (κ:=Letter) («ι»:=L₁) (q:=h) (M:=M) tensor dual basis
            grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate L₁ n)
          let τ := par.β+par.η
          let velocity := fun (Y : Weight) (rate : ForcingSeedRate) (prior : ℕ) =>
            ∀ y : ℝ, y = exp₀ ∨ y = exp₀+2*par.β → ∀ o z, z ∈ installed.obs o →
              let v : Pos := ⟨Real.sqrt (installed.amplitude^y), Real.sqrt_pos.mpr
                (Real.rpow_pos_of_pos installed.positive _)⟩
              installed.observedVelocityWindow Y o N v rate τ prior z
          velocity U cost.primary 0 →
          (1 ≤ i.val → velocity V (amounts.2 1) 1) →
          (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
          ∀ _point : M,
          ∃ shape : Cut → (Letter →₀ ℤ) → MixedIntegerWord Letter L₁ S₁ Model n h,
            let base := mixedGridWord installed G.labels G.origin shape
            let maskAt := fun (a : Fin G.count) (y : Model) =>
              G.partition (cell a) ((installed.chart (ownerAt a)).symm y)
            (∀ a, many a →
              (rates i).buffered.words tensor dual basis
                ({(base a).blank with seed := 1} : MixedIntegerWord Letter L₁ S₁ Model n h)
                (installed.chart (ownerAt a)) installed.G installed.slope installed.amplitude rows) ∧
            (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
            (∀ a, many a → (base a).samples = G.body (cell a)) ∧
            (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
            (∀ a, many a → (installed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ installed.window (ownerAt a)) ∧
            (∀ a, many a → (base a).exponent = exp₀ ∨ (base a).exponent = exp₀+2*par.β) ∧
            (∀ a, many a → installed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
             ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
               Nonempty (MixedCellPointTables (base a) installed U V Z i N (maskAt a)
                 (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z) := by
  exact registered_actual_failed_kept_reserved tensor metric dual basis atlas windows chosen stage h
    C α₀ L₀ R₀ K value nonneg 0

#print axioms registered_actual_failed_kept
end RegisteredKeep

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
