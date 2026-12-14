import CriticalEmbedding.Feedback.HistoryMixedSpectrum
import CriticalEmbedding.Feedback.HistoryMixedMesh
import CriticalEmbedding.Feedback.HistoryFineWords

/-! # Pay the mixed branch of the physical return

The receiver uses the exact block mesh, angular rates and determinant
bill bought before the failure state. Its Fourier palette comes from
the actual preceding fields. A single-label spectrum never requests
a mixed row. Every other occupied label gets the blank, support
and determinant used by the registered split solve.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

variable {n q stage : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)
local notation "Word" => MixedIntegerWord Reg L S X n q

theorem history_mixed_blanks
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)) (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M)
    (par : PhysicalFeedbackParameters n stage) (rates : MixedInverseRates)
    (kernel : MaterialGridKernelCosts) (stable : MaterialGridKernelCosts.rates basis rates = rates)
    (cost : NativeGridSeedCosts) {fee : ℝ} (one : 1 ≤ fee) :
    ∃ limit : Pos, ∀ site : MixedPhysicalSite Reg L n M,
      site.atlas = atlas → site.amplitude ≤ (limit:ℝ) →
      (∀ i, tsupport (site.atlas.part i) ⊆ site.window i) →
    let h := site.amplitude
    let e := blockExponent stage
    ∀ (origin : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (box : Finset (Fin n → ℤ))
      (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
        gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
      (U V Z : MixedPhysicalWeight Reg n M) (i : Fin 3) (cover : MixedPrimaryCover site U)
      (priorB : 1 ≤ i.val → site.uses V (site.forcing U U U 0))
      (priorC : 2 ≤ i.val → site.uses Z (site.forcing U V U 1)),
    2*fee ≤ (cost.det i:ℝ) →
    let G := historyMixedSpectrum site origin mesh box enough U V Z i cover priorB priorC
    let Cut := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let label := mixedGridLabel G.labels
    let cell := mixedGridCell G.labels
    let own := fun a => G.origin (cell a)
    ∀ {N high : ℕ}, N ≤ high →
    (∀ (o : L) (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) mesh idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
      let palette := fourierCellPrimaryPalette site U cover o (nativeGridPaletteWindow site origin mesh o idx)
      closedBall z (materialGridRadius n mesh) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet palette (i.val+2) mask (site.forcing U V Z i o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q:=q) site tensor dual basis rates kernel high o l z
        (materialGridRadius n mesh) (e+2*par.β) (materialCenterReserve h par.detLoss fee))) →
    (mesh:ℝ) ≤ 1 ∧ (∀ x : ℝ, x = e ∨ x = e+2*par.β → Real.sqrt (h^x) ≤ mesh) ∧
    ((∀ a, (label a).support.card ≤ 1) ∨
      ∃ shape : Cut → (Reg →₀ ℤ) → Word, ∀ a, 2 ≤ (label a).support.card →
        let W := mixedGridWord site G.labels G.origin shape a
        rates.buffered.words tensor dual basis ({W.blank with seed := 1} : Word)
          (site.chart (own a)) site.G site.slope h N ∧
        W.domain ∩ tsupport (fun y => G.partition (cell a) ((site.chart (own a)).symm y)) ⊆ W.outerBody ∧
        G.body (cell a) ⊆ W.domain ∧ (site.chart (own a)).symm '' W.outerBody ⊆ site.window (own a) ∧
        W.exponent = e+2*par.β ∧
        h^par.detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cell a)) := by
  let fraction := commonMaterialSpectralFraction (fun _ => kernel.spectralFraction tensor dual basis rates)
  let amount := commonMaterialDeterminantPrice cost.determinant
  obtain ⟨limit,price⟩ := history_mixed_mesh par ⟨atlas.radius,atlas.radius_pos⟩ fraction amount
  refine ⟨limit,?_⟩
  intro site same entered carry h e origin mesh width box enough U V Z i cover priorB priorC
    charged G Cut label cell own N high lower supply
  obtain ⟨small,collar,fits,size⟩ := price h site.positive entered mesh width
  have left : 2*materialGridRadius n mesh ≤ site.atlas.radius := by
    rw [same]
    exact collar
  refine ⟨small,fits,?_⟩
  have raw := history_mixed_spectrum site origin mesh box enough U V Z i cover priorB priorC
  have key := history_fine_words (q:=q) G tensor dual basis (fun _ => rates)
    (fun _ => kernel) cost par origin mesh (fun c => c.val.2)
    (fun c => (raw.2.2 c).2.1) (fun c => (raw.2.2 c).2.2.1) carry left size lower
  have bounds := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) one
  have floor := bounds.2.2.1.le.trans (mul_le_mul_of_nonneg_right charged bounds.1.le)
  have chosen := key (by
    intro a many seen
    have selected : label a ∈ G.labels (cell a) := (mixedGridIndex G.labels a).2.property
    refine ⟨_,bounds.2.1,floor,?_⟩
    exact supply (own a) (cell a).val.2 seen (label a) selected many)
  rcases chosen with single|⟨shape,paid⟩
  · exact Or.inl single
  · refine Or.inr ⟨shape,?_⟩
    intro a many
    have row := paid a many
    refine ⟨?_,row.2⟩
    have feeAt := row.1
    rw [stable] at feeAt
    exact feeAt

#print axioms history_mixed_blanks

end CriticalEmbedding.Feedback.PhysicalBand
