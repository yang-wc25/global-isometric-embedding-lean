import CriticalEmbedding.Feedback.SpatialFamilyReserve

/-! Independently constructed families can have distinct wavelengths,
principal representations and packet prices. Select exactly one physical
reading at each signed label, keeping the mean from the same spectrum. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Test : Type*} [Fintype Test]

variable {M idx S F J : Type*} {n q : ℕ} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (win : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag win.window)
  {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test}
  {price : ℕ → SamplingPrices Test} {minimum : ℕ → ℝ} {raw : ℕ → Pos}
  {metric : Pos} {r : ℕ} {plan : SpatialGridPriceBook}

/-- Each packet keeps its own table. Both finite sums use the identical
partition of the active modes. -/
def selectFamilyTable {N : ℕ} {A : Type*}
    (tag : Fin N → A) (tables : A → QuarticComponentData n idx N)
    (value : idx → CriticalEmbedding.E n → ℝ)
    (error : idx → CriticalEmbedding.E n → ℕ → ℝ) :
    QuarticComponentData n idx N where
  wavelength := fun a ↦ (tables (tag a)).wavelength a
  carrier := fun b a ↦ (tables (tag a)).carrier b a
  principal := fun b a ↦ (tables (tag a)).principal b a
  meanValue := value
  meanError := error
  packetValue := fun b z a ↦ (tables (tag a)).packetValue b z a
  packetError := fun b z k a ↦ (tables (tag a)).packetError b z k a

theorem selected_family_bill {N : ℕ} {A : Type*} [DecidableEq A]
    (tag : Fin N → A) (tables : A → QuarticComponentData n idx N)
    (value : idx → CriticalEmbedding.E n → ℝ)
    (error : idx → CriticalEmbedding.E n → ℕ → ℝ)
    (L : MixedPhysicalSite Key idx n M) (i : Fin 4) (m : ℕ) (t : A)
    (paid : quarticModeBill L i m (tables t) (fun a ↦ tag a = t)) :
    quarticModeBill L i m (selectFamilyTable tag tables value error) (fun a ↦ tag a = t) := by
  intro b z hz
  let data := selectFamilyTable tag tables value error
  have position :
      (∑ a with tag a = t, data.packetValue b z a) =
        ∑ a with tag a = t, (tables t).packetValue b z a := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    exact congrArg (fun u ↦ (tables u).packetValue b z a) (Finset.mem_filter.mp ha).2
  have residual (k : ℕ) :
      (∑ a with tag a = t, data.packetError b z k a) =
        ∑ a with tag a = t, (tables t).packetError b z k a := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    exact congrArg (fun u ↦ (tables u).packetError b z k a) (Finset.mem_filter.mp ha).2
  constructor
  · rw [position]
    exact (paid b z hz).1
  · intro k hk
    rw [residual]
    exact (paid b z hz).2 k hk

#print axioms selectFamilyTable
#print axioms selected_family_bill

/-- The real and imaginary fields are selected together. Their support
is in the chosen closed cell and also in the closure of the actual
source for this index. Thus the next return uses this very response. -/
theorem SamplingEntry.selected_family_fields
    (site : MixedPhysicalSite Key idx n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3} {Cut A : Type*} [Fintype Cut]
    [Fintype A] [DecidableEq A]
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (request : SamplingPrices Test) (k : ℕ) (families : Fin 3 → ℕ)
    (covered : (request.forFamilies n r k (loss r) (raw r) metric families).CoveredBy (price r))
    (many : Fintype.card A ≤ families i)
    (tag : Fin G.count → A) (tables : A → QuarticComponentData n idx G.count) :
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let p := request.reserve n r k (raw r) metric
    let cost := sampledSeed site.atlas geometry r (loss r) p
    let R := fun l ↦ MaterialGridKernelCosts.rates basis (plan.inverse r l)
    let m := samplingGrade r
    let L := site.withMaterialPhases phase wave
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
    let amount := spatialFeedbackPrices (q:=q) j dual basis site.atlas geometry r m
      (plan.inverse r) (plan.seed r) i
    SamplingEntry (q:=q) j dual basis site.atlas geometry rim orders loss price minimum raw metric r plan →
    ∀ mean : MaterialGridMeanData (q:=q) j dual basis site phase wave r m R cost U V Z i,
    (∀ t, quarticModeBill L i.succ grade (tables t) (fun a ↦ tag a = t)) →
    (∀ a, G.reads (tables (tag a)) a ∧ ∃ field : QuarticModeField n M,
      (tables (tag a)).ModeReady L.chart L.obs L.reference L.σ L.δ grade a field ∧
      tsupport field.realField ∪ tsupport field.imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a)) ∧
      tsupport field.realField ∪ tsupport field.imagField ⊆
        closure (RegisteredGridSpectrum.localSourceSet site phase wave G a)) →
    ∃ modes : Fin G.count → QuarticModeField n M,
      let out : MixedPhysicalWeight Key n M :=
        ⟨QuarticWeight.fromComponents (fun a ↦ (tables (tag a)).wavelength a)
          (finiteNormalMean Finset.univ mean.summands) modes,mixedGridLabel G.labels⟩
      (∀ a, tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a))) ∧
      L.uses out (L.forcing U V Z i) ∧
      QuarticComponentSolve L.chart L.obs i.succ
        (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
        L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
        (amount.1.toNNReal:ℝ) (amount.2.toNNReal:ℝ) {out.weight} := by
  intro geometry p cost R m L grade amount entry mean priced actual
  choose modes ready placed support using fun a ↦ (actual a).2
  let data := selectFamilyTable tag tables mean.value mean.error
  have read (a : Fin G.count) : G.reads data a := (actual a).1
  have fixed (a : Fin G.count) :
      data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a (modes a) := ready a
  have paid (t : A) : quarticModeBill L i.succ grade data (fun a ↦ tag a = t) :=
    selected_family_bill tag tables mean.value mean.error L i.succ grade t (priced t)
  refine ⟨modes,placed,?_,?_⟩
  · exact RegisteredGridSpectrum.uses_of_local_source site phase wave G data.wavelength
      (finiteNormalMean Finset.univ mean.summands) modes support
  · exact SamplingEntry.family_solution (q:=q) j dual basis site rim phase wave G request k
      families covered many entry mean data modes tag read rfl rfl fixed paid

#print axioms SamplingEntry.selected_family_fields
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
end
