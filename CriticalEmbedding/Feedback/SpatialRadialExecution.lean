import CriticalEmbedding.Feedback.SpatialRadialComponents

/-! Install the selected phases and wavelengths directly in the windows
of the original smoothed demand. The stage outputs keep their complete
prices at the grade of the upcoming block. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (win : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag win.window)

def radialWindows (center : idx → CriticalEmbedding.E n) (scale : Pos)
    (phase : Key → M → ℝ) (wave : Key → ℝ) : FeedbackMaterialWindows ag Key :=
  ⟨win,fun a i z ↦ phase i (((ag.nativeCharts center scale) a).symm z),fun _ ↦ wave⟩

/-- Every table entry concerns exactly the original iteration state,
including its old position, measured reference, smoothing and scale.
The witnesses use the same four fields as the three selected outputs. -/
theorem reached_radial_components
    (blocks : PhysicalTransferBlocks ag) (center : idx → CriticalEmbedding.E n)
    (scale : Pos) (small : (scale:ℝ) ≤ 1)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (Fstar : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1)
    (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M))
    (std : PhysicalIterationStandard ag center scale small blocks.block g Fstar ((scale:ℝ)*μ) r p)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (grade : (blocks.block (r+1)).grade = samplingGrade r)
    (carry : ∀ a, tsupport (ag.part a) ⊆ win.window a)
    (origin : idx → CriticalEmbedding.E n) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (plan : SpatialGridPriceBook) {Test : Type*} [Fintype Test] {orders : SamplingOrders}
    {loss : SamplingLosses Test} {price : SamplingPrices Test} {B : ℝ≥0}
    (paid : ChargedSamplingPrice (q:=q) j dual basis ag win collar orders loss r plan
      (price.forRadialMesh n r B))
    (tiny : p.amplitude ≤ fundedCap (q:=q) j dual basis ag win collar plan r) :
    let P := samplingAt (q:=q) j dual basis ag win plan r
    let windows := radialWindows ag win center scale phase wave
    let site := reachedMixedPhysicalSite ag blocks center scale small g Fstar smooth μ positive unit r P p windows
    let m := samplingGrade r
    let d := nativeGridFeedbackDepth n r
    let cost := plan.seed r
    let Q := cost.physicalAtlasPrices ag win.window win.closed win.inside r m
    let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let book := prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
      j dual basis m d R Q (nativeGridCountRate idx n)
    let mesh := site.nativeRadialMesh r
    let box := (exists_gridStencil_truncation ag center scale origin mesh).choose
    let table := spatialFeedbackPrices (q:=q) j dual basis ag win r m (plan.inverse r) cost
    let K : Fin 4 → ℝ≥0 := Fin.cases (plan.primaryK r) (fun i ↦ (table i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases (plan.primaryFee r) (fun i ↦ (table i).2.toNNReal)
    ∀ (primary : PrimaryFeedbackComponents site m (plan.primaryK r) (plan.primaryFee r))
      (cover : MixedPrimaryCover site primary.selected),
    primary.selected.weight.mean = 0 →
    cover.countRate ≤ cost.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), y = blockExponent r ∨ y = blockExponent r+2*P.β →
      ∀ a z, z ∈ site.obs a →
      let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      site.observedVelocityWindow primary.selected a (quarticFeedbackSourceOrder m d i)
        w (book.2 0) (P.β+P.η) 0 z) →
    CommonGridFourthSourceStages (q:=q) j dual basis (plan.inverse r) (plan.kernel r) cost
      site phase wave r m origin mesh box primary.selected cover →
    ∃ parts : FeedbackComponentWeights site (blocks.block (r+1)).grade K fee,
      parts.weights 0 = primary.selected.weight ∧ (parts.weights 2).mean = 0 ∧
      PricedQuarticWeights ag center scale small blocks.block g Fstar ((scale:ℝ)*μ) r P.β p
        K fee parts.weights := by
  intro P windows site m d cost Q R book mesh box table K fee primary cover zero many size velocity data
  have responses : ∃ parts : FeedbackComponentWeights site (blocks.block (r+1)).grade K fee,
      parts.weights 0 = primary.selected.weight ∧ (parts.weights 2).mean = 0 := by
    rw [grade]
    obtain ⟨_,s,t,v,_,_,_,cubic,_,_,_,parts,fields⟩ := radial_components_at_plan
      (q:=q) j dual basis site collar phase wave origin std rfl exp plan primary.selected cover
      primary rfl zero (price:=price) (B:=B) paid tiny rfl carry many size velocity data
    refine ⟨parts,?_⟩
    rw [fields]
    exact ⟨rfl,cubic⟩
  obtain ⟨parts,same,cubic⟩ := responses
  exact ⟨parts,same,cubic,reached_priced_quartic_weights_of_components ag blocks center scale small
    g Fstar smooth μ positive unit r P p K fee windows parts⟩

#print axioms radialWindows
#print axioms reached_radial_components

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
