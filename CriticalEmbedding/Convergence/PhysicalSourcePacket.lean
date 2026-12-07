import CriticalEmbedding.Convergence.PhysicalSourceRowGeometry
import CriticalEmbedding.Convergence.PhysicalIntegerUnitPrices
import CriticalEmbedding.Convergence.PhysicalPacketUnits

/-!
# Actual finite integer returns from a physical comparison

The source-row producer measures the comparison in native target units.
The global map used by the integer solver is therefore s⁻¹ Fbar, with
exactly that map on the chosen inverse chart. Its complete finite return
is restored to Fbar at slope s μ. The real and imaginary position fields,
their placements, supports, and all their fees are unchanged by restoring
the reference units.

The two prices precede the state, the widths, the determinant and the
forcing. The input consists of the actual source-row geometry and the
initial forcing table. Intermediate corrections are constructed by the
integer solver and are not supplied as hypotheses.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Correction.IntegerCarriers Endpoint Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- Rescaling the reference changes only the slope in the exact metric
equation. In particular this operation does not rescale the two global
fields or introduce a new support or derivative charge. -/
def PlacedIntegerMode.reference_rescale {G : M → Y} (hG : ContMDiff IM IY ∞ G)
    {e : OpenPartialHomeomorph M X} {Ω Z K : Set X} {μ w : ℝ} {grade : ℕ}
    {value velocity errorFee : ℝ} {carrier : X → ℂ}
    {principal transport : X → X → X → ℂ} {UR UI : X → Y}
    (packet : PlacedIntegerMode G e Ω Z K μ w grade value velocity errorFee
      carrier principal transport UR UI) (a : ℝ) :
    PlacedIntegerMode (a • G) e Ω Z K (a*μ) w grade value velocity errorFee
      carrier principal transport UR UI := by
  refine ⟨packet.mode,packet.realPlacement,packet.imagPlacement,packet.imagSmooth,
    packet.realSupport,packet.imagSupport,packet.sampled,packet.transportRegular,
    packet.transportBound,?_⟩
  intro z hz v u
  refine ⟨(packet.metric z hz v u).1,?_⟩
  intro γ
  have original := (packet.metric z hz v u).2
  change (carrier z)⁻¹ *
    ((deriv (fun t : ℝ ↦ quarticPacketComponent e v u
      (inducedMetric (I := IM) (fun x ↦ (a • G) x+t • packet.mode.realField x)) z) 0 : ℂ) +
      Complex.I*(deriv (fun t : ℝ ↦ quarticPacketComponent e v u
        (inducedMetric (I := IM) (fun x ↦ (a • G) x+t • packet.mode.imagField x)) z) 0 : ℂ)) = _
  rw [quartic_path_deriv_reference_smul G packet.mode.realField hG packet.mode.realSmooth a e v u z,
    quartic_path_deriv_reference_smul G packet.mode.imagField hG packet.imagSmooth a e v u z]
  push_cast
  calc
    _ = (a : ℂ)*((carrier z)⁻¹ *
        ((deriv (fun t : ℝ ↦ quarticPacketComponent e v u
          (inducedMetric (I := IM) (fun x ↦ G x+t • packet.mode.realField x)) z) 0 : ℂ) +
            Complex.I*(deriv (fun t : ℝ ↦ quarticPacketComponent e v u
              (inducedMetric (I := IM) (fun x ↦ G x+t • packet.mode.imagField x)) z) 0 : ℂ))) := by ring
    _ = _ := by rw [original]; ring

/-- Restore physical units in a placed packet over the globally normalized
reference. Its transport remains the same actual final LC term, whose
normalized metric identity was proved before this rescaling. -/
def PlacedIntegerMode.of_normalized_reference {F : M → Y} (hF : ContMDiff IM IY ∞ F)
    (s : {r : ℝ // 0 < r}) {e : OpenPartialHomeomorph M X} {Ω Z K : Set X}
    {μ w : ℝ} {grade : ℕ} {value velocity errorFee : ℝ} {carrier : X → ℂ}
    {principal transport : X → X → X → ℂ} {UR UI : X → Y}
    (packet : PlacedIntegerMode ((s : ℝ)⁻¹ • F) e Ω Z K μ w grade value velocity errorFee
      carrier principal transport UR UI) :
    PlacedIntegerMode F e Ω Z K ((s : ℝ)*μ) w grade value velocity errorFee
      carrier principal transport UR UI := by
  have nativeSmooth := contMDiff_const_rescale F hF (s : ℝ)⁻¹
  let restored := packet.reference_rescale nativeSmooth (s : ℝ)
  refine ⟨packet.mode,packet.realPlacement,packet.imagPlacement,packet.imagSmooth,
    packet.realSupport,packet.imagSupport,packet.sampled,packet.transportRegular,
    packet.transportBound,?_⟩
  intro z hz v u
  have metric := restored.metric z hz v u
  simpa only [physical_reference_restore s F] using metric

/-- The field itself does not change while the physical reference is
restored. This identity is used when the same field enters a later forcing. -/
theorem PlacedIntegerMode.reference_rescale_mode {G : M → Y} (hG : ContMDiff IM IY ∞ G)
    {e : OpenPartialHomeomorph M X} {Ω Z K : Set X} {μ w : ℝ} {grade : ℕ}
    {value velocity errorFee : ℝ} {carrier : X → ℂ}
    {principal transport : X → X → X → ℂ} {UR UI : X → Y}
    (packet : PlacedIntegerMode G e Ω Z K μ w grade value velocity errorFee
      carrier principal transport UR UI) (a : ℝ) :
    (packet.reference_rescale hG a).mode = packet.mode := rfl

theorem PlacedIntegerMode.of_normalized_reference_mode {F : M → Y}
    (hF : ContMDiff IM IY ∞ F) (s : {r : ℝ // 0 < r})
    {e : OpenPartialHomeomorph M X} {Ω Z K : Set X} {μ w : ℝ} {grade : ℕ}
    {value velocity errorFee : ℝ} {carrier : X → ℂ}
    {principal transport : X → X → X → ℂ} {UR UI : X → Y}
    (packet : PlacedIntegerMode ((s : ℝ)⁻¹ • F) e Ω Z K μ w grade value velocity errorFee
      carrier principal transport UR UI) :
    (packet.of_normalized_reference hF s).mode = packet.mode := rfl

/-- Existence choices for the price certificates do not change the actual
global fields. The placement identity fixes both fields even when the two
certificates use different reference units or different output orders. -/
theorem PlacedIntegerMode.same_fields {F G : M → Y} {e : OpenPartialHomeomorph M X}
    {Ω Z Z' K K' : Set X} {μ μ' w w' : ℝ} {grade grade' : ℕ}
    {value velocity errorFee value' velocity' errorFee' : ℝ}
    {carrier carrier' : X → ℂ} {principal transport principal' transport' : X → X → X → ℂ}
    {UR UI : X → Y}
    (packet : PlacedIntegerMode F e Ω Z K μ w grade value velocity errorFee
      carrier principal transport UR UI)
    (other : PlacedIntegerMode G e Ω Z' K' μ' w' grade' value' velocity' errorFee'
      carrier' principal' transport' UR UI) :
    packet.mode.realField = other.mode.realField ∧ packet.mode.imagField = other.mode.imagField :=
  ⟨packet.realPlacement.trans other.realPlacement.symm,packet.imagPlacement.trans other.imagPlacement.symm⟩

section Geometry
variable [T2Space M] {q : ℕ} {Word J S F : Type*}
  [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All geometric premises of the complete integer-word producer are read
from the same actual material row. The Riesz metric is fixed once in these
stress coordinates; it is not selected independently on each return. -/
theorem exists_sourceRow_integerPacket
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (grade depth : ℕ)
    (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ κ price : ℝ, 1 ≤ κ ∧ 0 ≤ price ∧
      let N := grade+3+depth
      ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
      ∀ (Ω Z : Set X), IsOpen Ω → Z ⊆ Ω →
      ∀ (m : Word →₀ ℤ) (φ : Word → X → ℝ) (wavelength : Word → ℝ) (w : ℝ),
      0 < w → w ≤ 1 → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
      (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
      (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
        ell^k*‖iteratedFDeriv ℝ (k+1) (φ l) x‖ ≤ P₁*Δ) →
      ∀ (Fstar : M → Y) (e : OpenPartialHomeomorph M X), ContMDiff IM IY ∞ Fstar →
      e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
      let G := Fstar ∘ (e.symm : X → M)
      ∀ (μ : ℝ) (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q), μ ≠ 0 →
      PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀ →
      let B := physicalMaterialShapeRow j μ G frame strength
      let H := fun _ : X ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
      ∀ (o : X) (chart : KernelAtlasChart B F o), Ω ⊆ chart.domain →
      let ξ := fun y : X ↦ ∑ l ∈ m.support, ((m l : ℝ)*(w/wavelength l)) • fderiv ℝ (φ l) y
      let mixed := fun y : X ↦ normedMixedStressPencil j (B y) (ξ y)
      let pencil := fun y : X ↦ coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
      (∀ y ∈ Ω, Δ ≤ |Matrix.det (fun i l ↦ pencil y (β l) (chart.inclusion y (u i)))|) →
      (∀ y ∈ Z, ∀ i, ‖chart.inclusion y (u i)‖ ≤ V) →
      ∀ K : Set X, IsCompact K → K ⊆ Ω →
      ∀ T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S), ∀ t : ℝ, 0 < t →
      IntegerReturnInput Ω Z K ell N t T →
      let sz := fun a : Fin (depth+1) ↦ (κ*(w/(ell*Δ)))^a.val*t
      let rows := integerReturnRows j w G B mixed T
      let C := fun a : Fin (depth+1) ↦ integerReturnCovectors B mixed (rows a.val)
      let carrier := fun y : X ↦ ∏ l ∈ m.support,
        Complex.exp (Complex.I*((φ l y/wavelength l : ℝ) : ℂ))^(m l)
      let position := fun a : Fin (depth+1) ↦
        let pq := integerCarrierEnvelopes j ξ H B frame strength G μ w (rows a.val)
        integerModulatedPositions carrier pq.1 pq.2
      let velocity := fun a : Fin (depth+1) ↦ integerReturnRawVelocity μ w Δ 1 price price (sz a)
      let last := Fin.last depth
      Nonempty (PlacedIntegerMode Fstar e Ω Z K μ w (grade+2) (∑ a, velocity a) (∑ a, velocity a)
        (integerReturnRawError w ell Δ price κ (sz last)) carrier (integerReturnPrincipal j T)
        (integerPacketLC Fstar e (C last).1 (C last).2)
        (∑ a, (position a).1) (∑ a, (position a).2)) := by
  obtain ⟨κ,price,hκ,hprice,buy⟩ := exists_combinedIntegerWord_of_geometry
    (ι := Word) (Nₘ := M) (k := q) j β u grade depth P₀ P₁ R₀ V R_B F₀ E₀ cG G₀
      hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  refine ⟨κ,price,hκ,hprice,?_⟩
  intro N ell Δ he hd h1 Ω Z hopen sample m φ wavelength w hw hw1 hwe fast weight phase first high
    Fstar e smooth hechart inside G μ frame strength hμ geometry B H o chart domain ξ mixed pencil
    determinant inclusion K compact support T t positive input
  exact buy ell Δ he hd h1 Ω Z hopen sample m φ wavelength w hw hw1 hwe fast weight phase first high
    Fstar e smooth hechart inside μ H B frame strength hμ geometry.immersion geometry.gram geometry.position
    (fun _ _ v hv ↦ real_inner_self_pos.mpr hv) geometry.onto geometry.reading geometry.normal
    geometry.components geometry.rows geometry.frameSmooth geometry.strengthSmooth o chart domain
    determinant inclusion geometry.inverse geometry.frameJets K compact support T t positive input

end Geometry

section PhysicalComparison
variable {ι : Type*} [Fintype ι]
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The comparison position is globally smooth on the manifold. This
uses the position member of the very same coupled smoothing pair. -/
theorem physicalSourceComparison_smooth (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (block : TransferBlock)
    (g : Reference.Draft.Metric n M) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (μ : ℝ) (p : State) :
    ContMDiff IM IY ∞ (physicalSourceComparison A s block g F μ p) := by
  let b := p.width*p.amplitude^block.ε
  let σ := (s : ℝ)*μ
  let D := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have position : (smoothedCorrectionPair block.grade ((s : ℝ)*b) A.part A.chart A.cutoff p.position D).1 =
      A.smoothMap c s block.grade b p.position := (A.smoothMap_eq_physical c s block.grade hb p.position).symm
  change ContMDiff IM IY ∞
    (installedPosition F (smoothedCorrectionPair block.grade ((s : ℝ)*b) A.part A.chart A.cutoff p.position D).1 σ)
  rw [position]
  exact smooth.add (contMDiff_const_rescale _ (A.smoothMap_contMDiff c s block.grade b p.smooth) σ)

/-- The local native reference is exactly the inverse-chart expression
of the globally normalized physical map, including the target origin. -/
theorem nativeReferenceMap_eq_normalized_global (A : BufferedScalarAtlas ι n M)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (F : M → Y) (i : ι) :
    nativeReferenceMap A c s F i = ((s : ℝ)⁻¹ • F) ∘ ((A.nativeCharts c s i).symm : X → M) := rfl

variable [T2Space M] {q : ℕ} {Word J S F : Type*}
  [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A complete return word on the actual physical state. The global
reference in its output is Fbar and its slope is s μ. No separate native
map, independently chosen displacement, or list of solved return packets
is an input. The terminal geometry producer supplies the single source
record at order grade+3+depth. -/
theorem exists_physicalSource_integerPacket (A : BufferedScalarAtlas ι n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (grade depth : ℕ)
    (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ κ price : ℝ, 1 ≤ κ ∧ 0 ≤ price ∧
      let N := grade+3+depth
      ∀ (c : ι → X) (s : {r : ℝ // 0 < r}) (block : TransferBlock)
        (g : Reference.Draft.Metric n M) (Fstar : M → Y), ContMDiff IM IY ∞ Fstar →
      ∀ (μ : ℝ) (p : State), μ ≠ 0 →
      let Fbar := physicalSourceComparison A s block g Fstar μ p
      let normalized := (s : ℝ)⁻¹ • Fbar
      ∀ (i : ι) (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
      let e := A.nativeCharts c s i
      let G := nativeReferenceMap A c s Fbar i
      ∀ (Ω Z : Set X), IsOpen Ω → Ω ⊆ A.observationSet c s i → Z ⊆ Ω →
      ∀ (m : Word →₀ ℤ) (φ : Word → X → ℝ) (wavelength : Word → ℝ) (w : ℝ),
      0 < w → w ≤ 1 → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) →
      (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
      (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
      (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
        ell^k*‖iteratedFDeriv ℝ (k+1) (φ l) x‖ ≤ P₁*Δ) →
      ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
      PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀ →
      let B := physicalMaterialShapeRow j μ G frame strength
      let H := fun _ : X ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
      ∀ (o : X) (chart : KernelAtlasChart B F o), Ω ⊆ chart.domain →
      let ξ := fun y : X ↦ ∑ l ∈ m.support, ((m l : ℝ)*(w/wavelength l)) • fderiv ℝ (φ l) y
      let mixed := fun y : X ↦ normedMixedStressPencil j (B y) (ξ y)
      let pencil := fun y : X ↦ coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
      (∀ y ∈ Ω, Δ ≤ |Matrix.det (fun a l ↦ pencil y (β l) (chart.inclusion y (u a)))|) →
      (∀ y ∈ Z, ∀ a, ‖chart.inclusion y (u a)‖ ≤ V) →
      ∀ K : Set X, IsCompact K → K ⊆ Ω →
      ∀ T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S), ∀ t : ℝ, 0 < t →
      IntegerReturnInput Ω Z K ell N t T →
      let sz := fun a : Fin (depth+1) ↦ (κ*(w/(ell*Δ)))^a.val*t
      let rows := integerReturnRows j w G B mixed T
      let C := fun a : Fin (depth+1) ↦ integerReturnCovectors B mixed (rows a.val)
      let carrier := fun y : X ↦ ∏ l ∈ m.support,
        Complex.exp (Complex.I*((φ l y/wavelength l : ℝ) : ℂ))^(m l)
      let position := fun a : Fin (depth+1) ↦
        let pq := integerCarrierEnvelopes j ξ H B frame strength G μ w (rows a.val)
        integerModulatedPositions carrier pq.1 pq.2
      let velocity := fun a : Fin (depth+1) ↦ integerReturnRawVelocity μ w Δ 1 price price (sz a)
      let last := Fin.last depth
      Nonempty (PlacedIntegerMode Fbar e Ω Z K ((s : ℝ)*μ) w (grade+2)
        (∑ a, velocity a) (∑ a, velocity a) (integerReturnRawError w ell Δ price κ (sz last))
        carrier (integerReturnPrincipal j T) (integerPacketLC normalized e (C last).1 (C last).2)
        (∑ a, (position a).1) (∑ a, (position a).2)) := by
  obtain ⟨κ,price,hκ,hprice,buy⟩ := exists_sourceRow_integerPacket
    (M := M) (q := q) (Word := Word) j β u grade depth P₀ P₁ R₀ V R_B F₀ E₀ cG G₀
      hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  refine ⟨κ,price,hκ,hprice,?_⟩
  intro N c s block g Fstar smooth μ p hμ Fbar normalized i ell Δ he hd h1 e G Ω Z hopen observed sample
    m φ wavelength w hw hw1 hwe fast weight phase first high frame strength geometry B H o chart domain
    ξ mixed pencil determinant inclusion K compact support T t positive input
  have smoothBar : ContMDiff IM IY ∞ Fbar := physicalSourceComparison_smooth A c s block g Fstar smooth μ p
  have smoothNative : ContMDiff IM IY ∞ normalized := contMDiff_const_rescale Fbar smoothBar (s : ℝ)⁻¹
  have chartMaximal : e ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
  have inside : Ω ⊆ e.target := fun _ hz ↦
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (observed hz)
  obtain ⟨packet⟩ := buy ell Δ he hd h1 Ω Z hopen sample m φ wavelength w hw hw1 hwe fast weight phase
    first high normalized e smoothNative chartMaximal inside μ frame strength hμ geometry o chart domain
    determinant inclusion K compact support T t positive input
  exact ⟨packet.of_normalized_reference smoothBar s⟩

end PhysicalComparison

#print axioms PlacedIntegerMode.reference_rescale
#print axioms exists_sourceRow_integerPacket
#print axioms physicalSourceComparison_smooth
#print axioms exists_physicalSource_integerPacket

end CriticalEmbedding.Convergence
end
