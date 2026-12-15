import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase

/-!
# Three fresh material purchases on the coarse Gaussian radius

The existing spacing bounds give upper limits on the observation and
spectral radii.  Select the radius of the coarse Gaussian receiver and
build the stencil and selected words on that radius.  Every mean,
determinant and primary component is read on the newly selected grid.
-/

noncomputable section
open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence

set_option quotPrecheck false
open Endpoint Installation Correction.Phase1 Smoothing

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
variable (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (cost : NativeGridSeedCosts)
local notation "frac" => commonMaterialSpectralFraction (fun i ↦ (kernel i).spectralFraction j β u (inverse i))
local notation "detPrice₀" => commonMaterialDeterminantPrice cost.determinant
local notation "kernelRates₀" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
variable (L : (MixedPhysicalSite κ «ι» n M)) {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → (E (criticalDim n))} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}
local notation "windows₀" => (⟨L.window,L.closed,L.inside⟩ : MixedPriceGeometry L.atlas)
variable (m : ℕ)
local notation "depth₀" => nativeGridFeedbackDepth n r
local notation "ord₀" => quarticFeedbackSourceOrder m depth₀
local notation "param₀" => pricedGridParameters (κ := κ) (q := q) j β u L.atlas windows₀ r m kernelRates₀ cost
local notation "limit₀" => commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost L.atlas windows₀ r m

/-- The actual coarse receiver radius. -/
def MixedPhysicalSite.nativeRadialMesh (r : ℕ) : Pos :=
  ⟨Real.sqrt (L.amplitude ^ blockExponent r), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos L.positive _)⟩

/-- On the common cap the coarse receiver fits both bands.  The determinant
and collar bounds descend through the radius inequality, while all three
selected purchases use the new mesh and its own stencil. -/
theorem PhysicalIterationStandard.native_radial_purchases
    (std : PhysicalIterationStandard L.atlas L.center L.scale L.smallScale B metric Fstar σ r p)
    (same : L.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : L.amplitude ≤ limit₀) :
    let P := param₀
    let b := L.nativeRadialMesh r
    (b:ℝ) ≤ 1 ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (L.amplitude^y) ≤ b) ∧
      ∀ (o : «ι» → X) (box : Finset (Fin n → ℤ)) (enough : ∀ c z, z ∈ tsupport (L.atlas.part c) →
        gridCardinalStencil (nativeChart (L.chart c) (o c) b z) ⊆ box),
        ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L o b box j β u (inverse i) (kernel i)
          (ord₀ i) (L.amplitude^P.detLoss) (cost.det i) enough := by
  intro P b
  let f := commonMaterialMeshFraction j β u inverse kernel cost L.atlas
  have limits := commonMaterialGridCap_spec (κ := κ) (q := q) j β u inverse kernel cost L.atlas windows₀ r m
  have meshCap : p.amplitude ≤ physicalFeedbackEntryCap r (f:ℝ)⁻¹ 1 := by
    rw [← same]
    exact cap.trans limits.2.2.1
  obtain ⟨pos,small,collar,bands,size⟩ := std.material_grid_spacing exp P frac detPrice₀ meshCap
  let upper : Pos := ⟨physicalGridSpacing p.amplitude p.width (B r).ε P.detLoss f,pos⟩
  have below : (b:ℝ) ≤ (upper:ℝ) := by
    change Real.sqrt (L.amplitude ^ blockExponent r) ≤ _
    rw [same]
    exact bands _ (Or.inl rfl)
  have radius : materialGridRadius n b ≤ materialGridRadius n upper :=
    mul_le_mul_of_nonneg_left below (add_nonneg (Real.sqrt_nonneg _) zero_le_one)
  have covered : 2 * materialGridRadius n b ≤ L.atlas.radius :=
    (mul_le_mul_of_nonneg_left radius (by norm_num : (0:ℝ) ≤ 2)).trans collar
  refine ⟨below.trans small,?_,?_⟩
  · intro y hy
    have bound : blockExponent r ≤ y := by
      rcases hy with eq | eq
      · exact eq.ge
      · rw [eq]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)
    have unit : L.amplitude ≤ 1 := same.trans_le p.small.le
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge L.positive unit bound)
  intro o box enough i U V Z stage primary x Δ palette selected rad floors material
  have right (c) (l : ↥(selected c)) : 0 < Δ c l := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos L.positive P.detLoss).trans_le (floors c l).2) (cost.det i).2
  have locality (c) (l : ↥(selected c)) : rad ≤ ((kernel i).spectralFraction j β u (inverse i):ℝ)*Δ c l := by
    have threshold : p.amplitude^P.detLoss ≤ (detPrice₀:ℝ)*Δ c l := by
      rw [← same]
      exact (floors c l).2.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice cost.determinant i) (right c l).le)
    exact (radius.trans (size (Δ c l) threshold)).trans (mul_le_mul_of_nonneg_right
      (commonMaterialSpectralFraction_le (fun k ↦ (kernel k).spectralFraction j β u (inverse k)) i) (right c l).le)
  exact exists_selected_material_grid_geometry L o b box enough j β u (inverse i) (kernel i) (ord₀ i) U V Z stage primary
    x Δ covered (fun c l ↦ ⟨right c l,(floors c l).1,locality c l⟩) material

section Paid
variable (base : MixedPhysicalSite κ «ι» n M)
local notation "gwin" => (⟨base.window,base.closed,base.inside⟩ : MixedPriceGeometry base.atlas)
local notation "gRaw" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "gP" => pricedGridParameters (κ := κ) (q := q) j β u base.atlas gwin r m gRaw cost

/-- Read the means, selected words and final source on exactly the finite
stencil of the coarse radial mesh.  The caller supplies no completed
purchases and no choice of mesh, and the chain retains the same primary. -/
theorem PhysicalIterationStandard.native_radial_paid
    (std : PhysicalIterationStandard base.atlas base.center base.scale base.smallScale B metric Fstar σ r p)
    (same : base.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : base.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost base.atlas gwin r m)
    (width : base.exponent = blockExponent r+2*(gP).β)
    (carry : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a) {out : ℕ} {K E₀ : ℝ}
    (read : ∃ (phase : κ → M → ℝ) (wave : κ → ℝ) (origin : «ι» → X),
      let b := base.nativeRadialMesh r
      let box := (exists_gridStencil_truncation base.atlas base.center base.scale origin b).choose
      MaterialFactoryRunReadings (q := q) j β u inverse kernel cost base phase wave r m origin b box out K E₀) :
    ∃ (phase : κ → M → ℝ) (wave : κ → ℝ),
      let L := base.withMaterialPhases phase wave
      let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β u r m (nativeGridFeedbackDepth n r)
        (fun i ↦ (gRaw i).buffered) (cost.physicalAtlasPrices base.atlas base.window base.closed base.inside r m)
        (nativeGridCountRate «ι» n) gP
      let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r)
      let fee := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β u L (gRaw i).buffered (rates i)
        (grade i) (nativeGridFeedbackDepth n r) (i.val+2) cost.primaryCount.coefficient
      ∃ (U : Weight) (second : PaidQuarticStage L (grade 0) U U U 0 (fee 0))
        (third : PaidQuarticStage L (grade 1) U second.output U 1 (fee 1))
        (_fourth : PaidQuarticStage L (grade 2) U second.output third.output 2 (fee 2)),
        third.output.weight.mean = 0 ∧ ∀ a z, z ∈ L.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight
          L.reference (L.chart a) z out (Real.sqrt base.amplitude) L.σ base.amplitude L.δ K E₀) := by
  obtain ⟨phase,wave,origin,U,cover,many,loss,velocity,zero,⟨data⟩,primary⟩ := read
  let mesh := base.nativeRadialMesh r
  let trunc := exists_gridStencil_truncation base.atlas base.center base.scale origin mesh
  let box := trunc.choose
  have stencil := trunc.choose_spec
  obtain ⟨small,fits,selected⟩ := PhysicalIterationStandard.native_radial_purchases
    (κ := κ) (q := q) j β u inverse kernel cost (base.withMaterialPhases phase wave) m std same exp cap
  obtain ⟨s,t,v,_,_,_,cubic,_,_,_,second,third,fourth,_,eqT,_⟩ :=
    data.exists_paid_history j β u inverse kernel cost base phase wave r m origin mesh box U cover
      stencil (selected origin box stencil) small fits width cap many loss carry velocity zero
  refine ⟨phase,wave,U,second,third,fourth,?_,primary⟩
  simpa only [eqT] using cubic

end Paid

#print axioms PhysicalIterationStandard.native_radial_purchases
#print axioms PhysicalIterationStandard.native_radial_paid

end CriticalEmbedding.Convergence
