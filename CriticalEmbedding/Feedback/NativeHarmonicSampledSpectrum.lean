import CriticalEmbedding.Feedback.NativeHarmonicSampledSecond
import CriticalEmbedding.Feedback.NativeHarmonicSampledReading

/-!
# The signed sampled field at the installed spectrum

Use the selected nonzero doubled letter itself. The buyer fixes
the chart and strain tariff before any physical site, box or owner
is supplied. A positive local solution then gives the actual signed
slot, retaining its owner jet bounds and both field supports.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Metric Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.Phase1
open scoped ContDiff Topology BigOperators Classical NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {L Idx S F M : Type*} {q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype Idx] [DecidableEq Idx] [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M
open Convergence.RegisteredGridSpectrum SpatialGridPriceBook

variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

/-- Buy the single-letter readings on their true material owners.
The chosen sign is realized by the two fields from the reading,
including the actual full velocity of that column. -/
theorem native_sampled_spectrum
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (stage : ℕ) (book : SpatialGridPriceBook) (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) :
    let m := samplingGrade stage
    let par := samplingAt (q:=q) j β basis atlas geometry book stage
    let g := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 0
    let tally := ((book.seed stage).primaryCount.loss:ℝ)*(par.β+par.η)
    ∃ strain : ℝ≥0, ∀ (packet bound err : ℝ≥0),
    let total := max (packet*bound) (strain*err)
    ∀ (site : Site), site.atlas = atlas → site.window = geometry.window →
      site.exponent = blockExponent stage+2*par.β →
    let h := site.amplitude
    let x := site.exponent
    let d₀ : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let clock : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    let due := (bound:ℝ)*h^(-((g+1:ℕ):ℝ)*par.η)*(h^(blockExponent stage+2*par.β))^(-3*(1:ℝ)/2)
    ∀ {Cells : Type*} [Fintype Cells] [DecidableEq Cells] (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
      (W : Weight) (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) W W W 0 Cells)
      (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W),
    W.weight.mean = 0 → (∀ i, W.label i = Finsupp.single (Sum.inl i.val) 1) →
    ∀ (origins : L → X) (mesh : Pos) (index : Cells → Fin n → ℤ) (a : Fin G.count),
    let live := site.withMaterialPhases phase wave
    let cell := mixedGridCell G.labels a
    let label := mixedGridLabel G.labels a
    let base := G.origin cell
    let mask := physicalGridMask site.atlas site.center site.scale origins mesh base (index cell)
    let center := nativeGridCenter (origins base) mesh (index cell)
    let region := (site.chart base).symm '' ball center (materialGridRadius n mesh)
    (G.partition cell : M → ℝ) = mask → G.body cell ⊆ (site.chart base).target →
    label.support.card ≤ 1 →
    ∃ slot : Fin W.weight.count,
    let l := (Sum.inl slot.val : ℕ⊕ℕ)
    let positive := Finsupp.single l (2:ℤ)
    l ∈ G.palette cell ∧ (label = positive ∨ label = -positive) ∧
    (∃ z ∈ G.body cell, ∃ y v, foldedIntegerSource (live.forcing W W W 0 base y v z) positive ≠ 0) ∧
    ∀ (owner : L) (O : Set X),
    let e := site.chart owner
    let φ := live.phase owner
    let widths := live.wavelength owner
    let ka := W.carriers φ widths
    let source := nativeHarmonicOwnerMask site owner mask
    let rows := quarticFoldedSourceRows j ka ka ka e e positive 0 source
    let carrier := materialIntegerPhase positive φ widths
    region ⊆ e.source → IsOpen O → O ⊆ e.target → e '' region ⊆ O → e.symm '' O ⊆ site.window owner →
    ∀ (U V : M → Y) (E₀ : X → ChartForm X) (loss charge : ℝ),
    ContMDiff IM IY ∞ U → ContMDiff IM IY ∞ V →
    tsupport U ∪ tsupport V ⊆ region ∩ site.window owner →
    tsupport U ∪ tsupport V ⊆ e.symm '' O →
    0 ≤ loss → charge*h^(-loss) ≤ h^((n:ℝ)*par.β+2)*(err:ℝ) → 0 ≤ charge →
    ContDiffOn ℝ ∞ E₀ O →
    (∀ z ∈ O, ∀ y v : X, quarticPacketComponent e y v
      (linearStrain (I:=IM) site.σ site.reference U) z -
      (carrier z * integerReturnPrincipal j rows y v z).re = E₀ z y v) →
    (∀ k ≤ g+3, ∀ y v : X, ForcingJet k clock O O
      (fun z => E₀ z y v) (charge*‖y‖*‖v‖)) →
    (∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (g+2) ((d₀:ℝ)^2) U ((packet:ℝ)*due) ∧
      NativePacketBound (site.chart b) z (g+2) ((d₀:ℝ)^2) V ((packet:ℝ)*due)) →
    (∀ (out : Weight) (col : Fin out.weight.count),
      let tab := WeightCarrierTable.integer out.weight out.label φ widths
      out.label col = positive → out.weight.realField col = U → out.weight.imagField col = V →
      ForcingJet (g+2) d₀ O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).1) due ∧
      ForcingJet (g+2) d₀ O O (fun z => (fullIntegerVelocityOperators tab e z (some col)).2) due) →
    nativeSampledSlot (q:=q) j β basis site phase wave stage book
      origins mesh index G a total bound ⟨1/80,by norm_num⟩ := by
  intro m par g tally
  let rates := fun i : Fin 3 => (MaterialGridKernelCosts.rates basis (book.inverse stage i)).buffered
  let costs := (book.seed stage).physicalAtlasPrices atlas geometry.window geometry.closed
    geometry.inside stage m
  obtain ⟨strain,buy⟩ := native_sampled_reading (q:=q) j β basis stage m rates costs
    (nativeGridCountRate L n) atlas geometry
  refine ⟨strain,?_⟩
  intro packet bound err total site same window exponent h x d₀ clock due Cells finite dec
    phase wave W G cover zero named origins mesh index a live cell label base mask center region
    partition inside single
  obtain ⟨slot,member,sign,occupied,orient⟩ := buy packet bound err site same window exponent
    phase wave W G cover zero named origins mesh index a partition inside single
  refine ⟨slot,member,sign,occupied,?_⟩
  intro owner O e φ widths ka source rows carrier valid op dom localised buffer U V E₀ loss
    charge su sv allowed carried lp discount nn smooth eq jet observed table
  obtain ⟨V',_,_,supported,paired,velocity⟩ := orient owner O valid op dom localised buffer
    U V E₀ loss charge su sv allowed carried lp discount nn smooth eq jet observed table
  delta nativeSampledSlot
  intro m₀ grade raw P amount growth decay movement c body
  have sameParameter : P = par := by
    subst atlas
    rcases geometry with ⟨window₀,closed₀,inside₀⟩
    change site.window = window₀ at window
    subst window₀
    rfl
  have sameAmount : amount = tally := by
    dsimp only [amount]
    rw [sameParameter]
  have slotOne : ((0:Fin 3).succ.val:ℝ) = 1 := by norm_num
  have move : movement = (total:ℝ)*h^(-(x/2+1/40-tally-1/80)-x) := by
    dsimp only [movement,growth]
    rw [slotOne,one_mul,mul_one,sameAmount]
  have error : decay = 2+1/8-((1:ℝ)+1)/2+tally+1/80 := by
    unfold decay
    rw [slotOne,sameAmount]
  let mode : QuarticModeField n M := ⟨U,V',su⟩
  refine ⟨mode,fun _ hz => (supported hz).1,?_,?_⟩
  · intro b z hz _
    rw [move,error]
    exact paired b z hz
  · intro _
    refine ⟨owner,blockExponent stage+2*par.β,Or.inr ?_,fun _ hz => (supported hz).2,?_⟩
    · rw [sameParameter]
    · intro out col sameLabel realField imagField
      rw [sameParameter]
      have delivered := velocity out col sameLabel realField imagField
      unfold registeredOwnerJets registeredOwnerAllowance
      simpa only [show (((0:Fin 3).val+1:ℕ):ℝ) = 1 by norm_num] using delivered

#print axioms native_sampled_spectrum

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
