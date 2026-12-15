import CriticalEmbedding.Feedback.NativeHarmonicSampledConjugate
import CriticalEmbedding.Feedback.NativeHarmonicSampledPacketPrice
import CriticalEmbedding.Feedback.NativeHarmonicSampledStrain

/-!
# The registered readings of the sampled quadratic pair

Select a positive doubled primary with its actual nonzero witness.
The selected sign controls the imaginary position, the complete
velocity table and both source quadratures. Use the original real
strain and the original physical mask on the same cell at either sign.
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

private theorem signed_packet {e : OpenPartialHomeomorph M X} {z : X} {g : ℕ}
    {d p width price : ℝ} {V V' : M → Y}
    (here : z ∈ e.target) (bound : NativePacketBound e z g d V p)
    (sign : V' = V ∨ V' = -V) (clock : d = width) (paid : p ≤ price) :
    NativePacketBound e z g width V' price := by
  have raw : NativePacketBound e z g d V' p := by
    rcases sign with pos | neg
    · rwa [pos]
    · rw [neg]
      exact bound.registered_neg here
  rw [← clock]
  exact ⟨raw.1.trans paid,fun k hk => (raw.2 k hk).trans paid⟩

private theorem increase_residual {f : X → ℝ} {z : X} {k : ℕ} {d p fee : ℝ}
    (jet : Nonempty (QuarticComponentJet f z k d p)) (paid : p ≤ fee) :
    Nonempty (QuarticComponentJet f z k d fee) := by
  obtain ⟨r⟩ := jet
  exact ⟨⟨r.window,r.isOpen,r.mem,r.reg,r.bound.trans paid⟩⟩

/-- Read the same original spectrum and the same nonzero witness at
both signs of a pure doubled label. The chart, count and inverse prices
are paid before the site, and even before the type of the stencil.
All observation charts use the actual registered width. -/
theorem native_sampled_reading
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (stage m : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (count : ℝ≥0) (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) :
    let par := nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      j β basis stage m R cost count
    let g := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 0
    let tally := (cost.primaryCount.loss:ℝ)*(par.β+par.η)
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
    let move := (total:ℝ)*h^(-(x/2+1/40-tally-1/80)-x)
    let error := (total:ℝ)*h^(2+1/8-((1:ℝ)+1)/2+tally+1/80)
    ∀ {Cells : Type*} [Fintype Cells] (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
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
    let sampledReadingHull := (site.chart base).symm '' closedBall center (materialGridRadius n mesh)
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
    ∃ V' : M → Y, ((label = positive ∧ V' = V) ∨ (label = -positive ∧ V' = -V)) ∧
    ContMDiff IM IY ∞ V' ∧ tsupport U ∪ tsupport V' ⊆ sampledReadingHull ∩ site.window owner ∧
    (∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (g+2) site.δ U move ∧
      NativePacketBound (site.chart b) z (g+2) site.δ V' move ∧
      ∀ k ≤ g, ∀ u v : X, Nonempty (QuarticComponentJet (fun y =>
        deriv (fun t : ℝ => quarticPacketComponent (site.chart b) u v
          (inducedMetric (I:=IM) (fun x => site.reference x + t • U x)) y) 0 / site.σ -
        (G.entry a b y u v + G.entry a b y v u)/2) z k site.δ (error*(‖u‖*‖v‖)))) ∧
    ∀ (out : Weight) (col : Fin out.weight.count),
      let tab := WeightCarrierTable.integer out.weight out.label φ widths
      let allowance := (bound:ℝ)*h^(-((g+1:ℕ):ℝ)*par.η)*site.δ^(-3*(1:ℝ)/2)
      out.label col = label → out.weight.realField col = U → out.weight.imagField col = V' →
      ∃ Ω : Set X, IsOpen Ω ∧ Ω ⊆ e.target ∧
      tsupport (out.weight.realField col) ∪ tsupport (out.weight.imagField col) ⊆ e.symm '' Ω ∧
      ForcingJet (g+2) d₀ Ω Ω (fun z => (fullIntegerVelocityOperators tab e z (some col)).1) allowance ∧
      ForcingJet (g+2) d₀ Ω Ω (fun z => (fullIntegerVelocityOperators tab e z (some col)).2) allowance := by
  intro par g tally
  obtain ⟨strain,transfer⟩ := native_sampled_strain (κ:=ℕ⊕ℕ) (S:=S) atlas geometry.window
    geometry.closed geometry.inside g
  refine ⟨strain,?_⟩
  intro packet bound err total site same win band h x d₀ clock due move error Cells finite
    phase wave W G cover zero named origins mesh index a live cell label base mask center region
    sampledReadingHull partition inside single
  obtain ⟨slot,member,sign,nonzero,orient⟩ :=
    native_sampled_selected_owner j G cover zero named a single inside
  refine ⟨slot,member,sign,nonzero,?_⟩
  intro owner O e φ widths ka source rows carrier valid op dom localised buffer U V E₀ loss
    charge su sv allowed carried lp discount nn smooth eq jet observed table
  obtain ⟨V',direction,sv',support,actual,reading⟩ :=
    orient owner source O op U V su sv E₀ eq (g+2) d₀ due table
  have width : site.δ = h^x := rfl
  obtain ⟨squared,paid,residual⟩ := native_sampled_packet_price
    (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) j β basis stage m R cost count
    packet bound strain err h x site.δ site.positive site.small band width loss charge lp nn discount
  have hδ : ((d₀:ℝ)^2) = site.δ := squared
  have retained : tsupport U ∪ tsupport V' ⊆ sampledReadingHull ∩ site.window owner := by
    rw [support]
    have includeBall : region ⊆ sampledReadingHull := image_mono ball_subset_closedBall
    exact fun _ hx => ⟨includeBall (allowed hx).1,(allowed hx).2⟩
  have one : tsupport U ⊆ e.symm '' O := fun _ hx => carried (Or.inl hx)
  have assigned := transfer site same win j phase wave W G a owner origins mesh (index cell)
    partition valid O op dom localised buffer U su one clock hδ charge E₀ nn smooth actual jet
  refine ⟨V',direction,sv',retained,?_,?_⟩
  · intro b z hz
    have ready : z ∈ (site.chart b).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    have signed : V' = V ∨ V' = -V := direction.imp And.right And.right
    obtain ⟨realPart,imagPart⟩ := observed b z hz
    refine ⟨signed_packet ready realPart (Or.inl rfl) hδ paid,
      signed_packet ready imagPart signed hδ paid,?_⟩
    intro k hk u v
    exact increase_residual (assigned b z hz k hk u v)
      (mul_le_mul_of_nonneg_right residual (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
  · intro out col tab allowance marked realPart imagPart
    have eqFee : allowance = due := by
      dsimp only [allowance,due]
      have exponent : x = blockExponent stage+2*par.β := band
      rw [width,exponent]
    have fits : tsupport (out.weight.realField col) ∪ tsupport (out.weight.imagField col) ⊆
        e.symm '' O := by
      rw [realPart,imagPart,support]
      exact carried
    refine ⟨O,op,dom,fits,?_⟩
    rw [eqFee]
    exact reading out col marked realPart imagPart

#print axioms native_sampled_reading

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
