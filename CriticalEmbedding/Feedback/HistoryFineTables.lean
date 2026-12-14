import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Point tables on the common fine window

Every point is read on the actual native mask at the selected label.
The velocity order can differ from the order of the inverse row.
Only the earlier velocities needed by the stage are used.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

variable {n q : ℕ} {M L Cut : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  [Fintype Cut] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)
local notation "Word" => MixedIntegerWord Reg L S X n q
local notation "Weight" => MixedPhysicalWeight Reg n M

theorem history_fine_tables
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg L n M) (U V Z : Weight) (i : Fin 3)
    (G : RegisteredGridSpectrum site U V Z i Cut)
    (o : L → X) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask site.atlas site.center site.scale o mesh
      (G.origin t) (index t))
    (x : ℝ) (small : (mesh:ℝ) ≤ 1) (fits : Real.sqrt (site.amplitude^x) ≤ mesh)
    (shape : Cut → (Reg →₀ ℤ) → Word) (rates : MixedInverseRates) (rows : ℕ) :
    let base := mixedGridWord site G.labels G.origin shape
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    let cell := mixedGridCell G.labels
    let own := fun a => G.origin (cell a)
    let maskAt := fun (a : Fin G.count) (y : X) => G.partition (cell a) ((site.chart (own a)).symm y)
    (∀ a, keep a → rates.words tensor dual basis ({(base a).blank with seed := 1} : Word)
      (site.chart (own a)) site.G site.slope site.amplitude rows) →
    (∀ a, keep a → (base a).exponent = x) →
    (∀ a, keep a → (base a).samples = G.body (cell a)) →
    ∀ (N : ℕ) (primary second third : ForcingSeedRate) (τ : ℝ),
    let v : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let velocity := fun (Y : Weight) (fee : ForcingSeedRate) (stage : ℕ) =>
      ∀ b z, z ∈ site.obs b → site.observedVelocityWindow Y b N v fee τ stage z
    velocity U primary 0 → (1 ≤ i.val → velocity V second 1) → (2 ≤ i.val → velocity Z third 2) →
    ∀ a, keep a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
      Nonempty (MixedCellPointTables (base a) site U V Z i N (maskAt a)
        (ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N)) primary second third τ z) := by
  intro base keep cell own maskAt paid exponent samples N primary second third τ v velocity
    pa pb pc a ha z hz
  have geom := paid a ha
  have source : z ∈ G.body (cell a) := by
    rw [← samples a ha]
    exact hz.1
  rw [body] at source
  have seen := (physicalGridSourceBody_spec site.atlas site.center site.scale o mesh
    (own a) (index (cell a)) site.smallScale).2.1 source
  have native : maskAt a = physicalGridMask site.atlas site.center site.scale o mesh
      (own a) (index (cell a)) ∘ ((site.chart (own a)).symm : X → M) := by
    funext y
    exact congrFun (mask (cell a)) ((site.chart (own a)).symm y)
  have fit : Real.sqrt (site.amplitude^(base a).exponent) ≤ mesh := by
    rw [exponent a ha]
    exact fits
  rw [native]
  apply (base a).observedGridPointTable site o mesh (index (cell a)) N small fit
    geom.openDomain geom.inChart z (geom.sample hz.1) source U V Z i primary second third τ
  · simpa only [exponent a ha] using! pa _ _ seen
  · intro h
    simpa only [exponent a ha] using! pb h _ _ seen
  · intro h
    simpa only [exponent a ha] using! pc h _ _ seen

#print axioms history_fine_tables

end CriticalEmbedding.Feedback.PhysicalBand
