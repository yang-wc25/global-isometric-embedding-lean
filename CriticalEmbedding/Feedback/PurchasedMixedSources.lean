import CriticalEmbedding.Feedback.WavelengthSelection
import CriticalEmbedding.Feedback.QuadraticVelocity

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

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) purchasedSourceRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

local notation "Pos" => {s:ℝ // 0<s}
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Letter" => (ℕ⊕ℕ)

/-- One pre-state purchase for all three orders.  The determinant is tested
on the original enlarged cell.  The word may come from *any* forcing
registered there, including the one after the Hermite replacement. -/
theorem purchased_mixed_sources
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
    (∀ (origins:L₁→Model) (o:L₁) (idx:Fin n→ℤ),
        (physicalGridSourceBody site.atlas site.center site.scale origins large o idx).Nonempty →
        let z₀ := nativeGridCenter (origins o) large idx
        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins large o idx,
          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
        let J := fun a : Node => fderiv ℝ ((site.chart (own a):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
        ∀ a k, hit a → hit k →
          emb k ∈ bank (emb a) ∧ ref (emb a) (emb a) = center a ∧
          ‖(geometry (number k)).2.2.comp (J k) - (field a k).comp (J a)‖ ≤ site.amplitude^par.detLoss/4) →
    ∀ (origins : L₁ → Model) (o : L₁) (idx : Fin n → ℤ) (word : Letter →₀ ℤ),
      let z := nativeGridCenter (origins o) b idx
      let shifted := fun _ : L₁ => z
      let zero := fun _ : Fin n => (0:ℤ)
      let O := nativeGridPaletteWindow installed shifted large o zero
      nativeGridCenter (shifted o) large zero = z →
      (physicalGridSourceBody atlas c s shifted large o zero).Nonempty →
      word ∈ integerPrimaryWords (fourierCellPrimaryPalette installed U cover o O) (i.val+2) →
      2 ≤ word.support.card →
      let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520)
        else quarticFeedbackSourceOrder grade depth i
      ∃ y Δ : ℝ, (y = exp₀ ∨ y = exp₀+2*par.β) ∧ Δ ≤ 1 ∧
        installed.amplitude^par.detLoss ≤ (book.det i:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=h) installed tensor dual basis
          (inverse i) (kernel i) rows o word z (materialGridRadius n b) y Δ) := by
  classical
  intro depth J
  have grades := (PaidMaterialGrades.fixedFlight n).orders stage grade
  have high : J ≤ quarticFeedbackOrder grade depth :=
    (Nat.le_add_right J 514).trans grades.2
  let T := atlas.integerPacketTransitionCost windows.window windows.closed windows.inside J
  have elect (i : Fin 3) := registered_joined_mixed_inverse_higher tensor metric dual basis atlas windows
    J (i.val+2) h grades.1 (by omega) C α₀ L₀ R₀ K value nonneg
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
  intro angles par c s small blocks g₁ F regular μ low hμ one state source std exp ph wv
    site owner H laws bodies r R E₀ U src other color later exp₀ fine wave₀ x
  rw [registered_actual_wavelength _ _ site.positive x]
  intro waves phase installed cover geometry room layout named w width bumps wide δ B hB hd compare carried
    early book i detLe funded prices Node Key _ _ _ _ number emb inj bank base label₀ ref read zone center tag
    own field reach nodes passed b large big comparisonRows origins o idx word
    z shifted zero O originEq nonempty member mixed rows
  have bounded (l : Fin U.weight.count) : ‖(geometry l).2.2‖ ≤ value := by
    obtain ⟨a,rfl⟩ := number.surjective l
    exact (nodes a).2.2.2.2.2
  have band : x = exp₀ ∨ x = exp₀+2*par.β := by
    dsimp only [x]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨cap,floorCap,move⟩ :=
    (registered_selected_entry par B δ atlas.radius K R₀ hB hd atlas.radius_pos C).choose_spec.2
      state.amplitude state.positive early
  have buy := pay i stage par c s small blocks g₁ F regular μ low hμ one state
    (quarticFeedbackOrder grade depth) high source std exp cap floorCap ph wv
    owner H laws bodies r R E₀ U src other fine later cover geometry room layout named bounded
    w width bumps wide δ B hB hd compare carried move (commonMaterialSpectralFraction angles)
    (commonMaterialDeterminantPrice book.determinant) charge (commonMaterialSpectralFraction_le angles i)
    (detLe.trans (le_commonMaterialDeterminantPrice book.determinant i)) (bound i) funded prices
    number zone center tag (fun _ => x) field (fun _ => band)
    (fun a => ⟨(nodes a).1,(nodes a).2.1,(nodes a).2.2.1,(nodes a).2.2.2.1,(nodes a).2.2.2.2.1⟩)
    large big origins o idx word originEq nonempty member mixed
  have lower : rows ≤ J := by
    have orders := registered_quadratic_orders n stage grade
    have aux (j : Fin 3) :
        (if j = 0 then quarticFeedbackBase grade depth 0+3+(depth-520)
          else quarticFeedbackSourceOrder grade depth j) ≤ J := by
      fin_cases j
      · exact orders.1
      · exact orders.2.2.1
      · exact orders.2.2.2.1
    exact aux i
  let y := if ∃ l ∈ word.support, chargedBandAt fine l = true then exp₀+2*par.β else exp₀
  let Δ := state.amplitude^par.detLoss/(C:ℝ)
  have receipt := buy (by
    intro mixed₀ J₀ ξ key hit wave y₀
    have home (a : Node) : (geometry (number a)).1 = own a := (nodes a).2.2.2.2.1
    have limit : i.val+2 ≤ 4 := by omega
    let valid := fun (k:Key) (frequency : StrongDual ℝ Model) =>
      ∃ visible : ref k k ∈ (R (label₀ k).val).packet.window,
        let frame := (R (label₀ k).val).packet.actualKernelCoordinates (ref k k) visible
        charge*site.amplitude^par.detLoss < |(materialGridCenterMatrix tensor dual basis
          ((R (label₀ k).val).normal.row (ref k k)) frame frequency).det|
    have accepted := registered_actual_restrict emb inj bank (fun _ => color) wave₀ read valid passed
    have comparison := comparisonRows shifted o zero nonempty
    rw [show nativeGridCenter (shifted o) large zero = z from originEq] at comparison
    have certified := registered_chosen_frequency_receipt cover named number zone o O (i.val+2)
      limit word mixed₀ member fine later exp₀ par.β par.detLoss par.beta_pos.le geometry other z own
      field home (fun a => valid (emb a)) accepted (fun j k hj hk => by
        obtain ⟨withinZone,_,err⟩ := comparison j k hj hk
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,withinZone⟩,err⟩)
    obtain ⟨sg,letters,test,encoded⟩ := certified
    refine ⟨sg,letters,test,?_⟩
    intro u fast
    obtain ⟨same,active,exactWave,k,hk,separation,error,_⟩ := encoded
    refine ⟨same,active,exactWave,k,hk,?_⟩
    intro reference actual
    refine ⟨error,?_⟩
    have self : ref (emb k) (emb k) = center k :=
      (comparison k k (active k hk) (active k hk)).2.1
    change valid (emb k) reference at separation
    dsimp only [valid] at separation
    rw [self] at separation
    exact separation)
  obtain ⟨hp,unit,_,data,_⟩ := receipt
  refine ⟨y,Δ,?_,unit,?_,⟨data.atLowerOrder lower⟩⟩
  · unfold y
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have eq : state.amplitude^par.detLoss = (C:ℝ)*Δ := by
      unfold Δ
      field_simp [C.property.ne']
    exact eq.le.trans (mul_le_mul_of_nonneg_right detLe hp.le)

#print axioms purchased_mixed_sources

/-- Constant kernel chart used only at indices outside the mixed filter.
Its kernel is the one at a real room center. -/
private def purchased_inactive_word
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

#print axioms purchased_inactive_word


/-- The added receipt in the original grid.  The prices, phases, and
wavelengths are fixed.  The new weight and both later weights are free
to depend on the same chosen material. -/
abbrev PurchasedMixedCarrierWindows
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {h stage : ℕ} (tensor : S₁ ≃ₗ[ℝ] SymmetricSquare Model)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
    (par : PhysicalFeedbackParameters n stage) (grade : ℕ)
    (installed : MixedPhysicalSite Letter L₁ n M) (U : Weight) (cover : MixedPrimaryCover installed U)
    (b large : Pos) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (book : NativeGridSeedCosts) (i : Fin 3) : Prop :=
    let depth := nativeGridFeedbackDepth n stage
    let exp₀ := blockExponent stage
    ∀ (origins : L₁ → Model) (elected V Z : MixedPhysicalWeight Letter n M)
      {Cut : Type*} [Fintype Cut]
      (G : RegisteredGridSpectrum installed elected V Z i Cut) (index : Cut → Fin n → ℤ),
      (∀ a : Fin G.count,
        let cell := mixedGridCell G.labels a
        let word := mixedGridLabel G.labels a
        let o := G.origin cell
        let z := nativeGridCenter (origins o) b (index cell)
        let shifted := fun _ : L₁ => z
        let zero := fun _ : Fin n => (0:ℤ)
        nativeGridCenter (shifted o) large zero = z ∧
        (physicalGridSourceBody installed.atlas installed.center installed.scale shifted large o zero).Nonempty ∧
        word ∈ integerPrimaryWords
          (fourierCellPrimaryPalette installed U cover o
            (nativeGridPaletteWindow installed shifted large o zero)) (i.val+2)) →
      ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
        let cell := mixedGridCell G.labels a
        let o := G.origin cell
        let z := nativeGridCenter (origins o) b (index cell)
        let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520)
          else quarticFeedbackSourceOrder grade depth i
        ∃ y Δ : ℝ, (y = exp₀ ∨ y = exp₀+2*par.β) ∧ Δ ≤ 1 ∧
          installed.amplitude^par.detLoss ≤ (book.det i:ℝ)*Δ ∧
          Nonempty (MaterialGridCarrierSource (q:=h) installed tensor dual basis
            (inverse i) (kernel i) rows o (mixedGridLabel G.labels a) z (materialGridRadius n b) y Δ)

#print axioms PurchasedMixedCarrierWindows

/-- Use exactly the failed physical quote, and then read the modes of the
chosen primary.  In particular no mode of the chosen primary needs to be
a nonzero Fourier coefficient of the old forcing.  The mean reserves may
change after buying the quadratic stage. -/
theorem purchased_failed_mixed_sources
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

    (∀ (origins : L₁ → Model) (V Z : Weight) {Cut : Type*} [Fintype Cut]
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
                 (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z)) ∧
    PurchasedMixedCarrierWindows (h:=h) tensor dual basis par grade installed U cover
      b large inverse kernel book i := by
  classical
  intro grade blocks det depth J
  obtain ⟨inverse,kernel,charge,nn,buy⟩ := purchased_mixed_sources tensor metric dual basis atlas windows
    stage grade h C α₀ L₀ R₀ K value nonneg
  refine ⟨inverse,kernel,charge,nn,?_⟩
  intro rates angles par c s small g₁ F regular μ low hμ one state count slots dv power u reply
    inverseEq kernelEq paid cost source std exp ph wv site owner H laws bodies r R E₀ U src other
    color later exp₀ fine wave₀ x waves phase installed cover geometry room layout named w width bumps wide
    δ B hB hd compare carried early prices Node Key _ _ _ _ number emb inj bank base label₀ ref read zone
    center tag own field reach nodes passed b large big radius path comparisonRows i reserve book
  have funded : OriginalChargedRadialMeshAt atlas windows par (commonMaterialSpectralFraction angles)
      (commonMaterialDeterminantPrice book.determinant) state.amplitude state.positive := by
    dsimp only [angles]
    rw [← inverseEq,← kernelEq]
    exact paid.2.2.1
  have buyHere := buy par c s small blocks g₁ F regular μ low hμ one state source std exp ph wv
    owner H laws bodies r R E₀ U src other color later cover geometry room layout named w width bumps wide
    δ B hB hd compare carried early book i le_rfl funded prices number emb inj bank base label₀ ref read
    nodes passed large big comparisonRows
  refine ⟨?_,?_⟩
  · intro origins V Z Cut _ G index cells window body mask alphabet second third label cell many
      ownerAt N rows atlasPrices amounts τ velocity primary previous last point
    have roomFit : 4*(radius+B*(B*(2*radius)+2*radius)) ≤ (large:ℝ) := by
      rw [big]
      dsimp only [radius]
      exact le_of_eq (by ring)
    have blanks := G.exists_mixed_unit_blanks (q:=h) tensor dual basis inverse kernel book par
      origins b index body mask carried funded.2.2.2.1 (fun Δ hΔ => (funded.2.2.2.2.2 Δ hΔ).2)
      (N:=rows) (high:=rows) le_rfl
    have kept := blanks (by
      intro a mixed _
      have selected : label a ∈ selectedReturnWordSet (G.palette (cell a)) (i.val+2)
          (G.body (cell a)) (installed.forcing U V Z i (ownerAt a)) :=
        (mixedGridIndex G.labels a).2.property
      rw [alphabet,body] at selected
      obtain ⟨eqZ,occupied,member,_⟩ := registered_selected_word_window installed U V Z cover named
        carried origins b G.origin index funded.2.2.2.1 δ B hB compare large i (cell a) path roomFit
        second third (label a) selected
      exact buyHere origins (ownerAt a) (index (cell a)) (label a) eqZ occupied member mixed)
    rcases kept with all | ⟨shape,raw⟩
    · let A₀ := R point
      let idle := purchased_inactive_word (owner point) metric (A₀.normal.row A₀.center)
        (A₀.packet.actualKernelCoordinates A₀.center (A₀.subset (Metric.mem_ball_self A₀.positive)))
      refine ⟨fun _ _ => idle,?_⟩
      intro baseWord maskAt
      have empty (a) (ha : many a) : False := (Nat.not_lt_of_ge ha) (Nat.lt_succ_of_le (all a))
      exact ⟨fun a ha => (empty a ha).elim,fun a ha => (empty a ha).elim,
        fun a ha => (empty a ha).elim,fun a ha => (empty a ha).elim,
        fun a ha => (empty a ha).elim,fun a ha => (empty a ha).elim,
        fun a ha => (empty a ha).elim,fun a ha => (empty a ha).elim⟩
    refine ⟨shape,?_⟩
    intro baseWord maskAt
    refine ⟨fun a ha => (raw a ha).1,fun a ha => (raw a ha).2.1,
      fun a ha => (raw a ha).2.2.2.2.2.2,fun a ha => (raw a ha).2.2.1,
      fun a ha => (raw a ha).2.2.2.1,fun a ha => (raw a ha).2.2.2.2.1,
      fun a ha => (raw a ha).2.2.2.2.2.1,?_⟩
    intro a ha z hz
    obtain ⟨geom,_,_,_,kind,_,samples⟩ := raw a ha
    have live : z ∈ G.body (cell a) := by rw [← samples]; exact hz.1
    have inBody : z ∈ physicalGridSourceBody atlas c s origins b (ownerAt a) (index (cell a)) := by
      rw [body] at live
      exact live
    have seen := (physicalGridSourceBody_spec atlas c s origins b (ownerAt a)
      (index (cell a)) small).2.1 inBody
    have native : maskAt a = physicalGridMask atlas c s origins b (ownerAt a) (index (cell a)) ∘
        ((installed.chart (ownerAt a)).symm : Model → M) := by
      funext y
      exact congrFun (mask (cell a)) ((installed.chart (ownerAt a)).symm y)
    rw [native]
    exact (baseWord a).observedGridPointTable installed origins b (index (cell a)) N funded.1
      (funded.2.2.2.2.1 _ kind) geom.openDomain geom.inChart z (geom.sample hz.1) inBody U V Z i
      (amounts.2 0) (amounts.2 1) (amounts.2 2) τ (primary _ kind _ z seen)
      (fun h₁ => previous h₁ _ kind _ z seen) (fun h₂ => last h₂ _ kind _ z seen)
  · unfold PurchasedMixedCarrierWindows
    intro depth₀ expBase origins elected V Z Cut _ G index letters a mixed cell o z rows
    obtain ⟨eqZ,occupied,member⟩ := letters a
    exact buyHere origins o (index cell) (mixedGridLabel G.labels a) eqZ occupied member mixed

#print axioms purchased_failed_mixed_sources

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
