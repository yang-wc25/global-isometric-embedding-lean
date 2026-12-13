import CriticalEmbedding.Feedback.HarmonicRectangles
import CriticalEmbedding.Feedback.ReturnGeometry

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
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section RegisteredForwardGrid
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section SharpPrimaryJoin
open Set Filter Function Convergence Correction.IntegerCarriers
open scoped Topology Classical
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

section RegisteredReturnedFields
variable [DecidableEq L]
section RegisteredModePlacement

/-- The chart formula is for the original fields of P. It includes the
extension by zero off the source, independently for both quadratures. -/
def RegisteredCutoffMode (e : OpenPartialHomeomorph M X) (z : X) (r : ℝ)
    (P : QuarticModeField n M) : Prop :=
  ∃ (χ : X → ℝ) (A B : X → CriticalEmbedding.E (criticalDim n)),
    tsupport χ ⊆ Metric.ball z r ∧
    (∀ y ∈ e.target, P.realField (e.symm y) = χ y • A y ∧
      P.imagField (e.symm y) = χ y • B y) ∧
    ∀ x ∉ e.source, P.realField x = 0 ∧ P.imagField x = 0

/-- A compact visible ball controls the topological support across
the chart boundary as well as inside the chart. -/
theorem registered_cutoff_mode_support (e : OpenPartialHomeomorph M X)
    (z : X) (r : ℝ) (P : QuarticModeField n M)
    (target : Metric.closedBall z r ⊆ e.target)
    (formula : RegisteredCutoffMode e z r P) :
    tsupport P.realField ∪ tsupport P.imagField ⊆ e.symm '' Metric.closedBall z r := by
  obtain ⟨χ,A,B,cut,onChart,away⟩ := formula
  have compact : IsCompact (e.symm '' Metric.closedBall z r) :=
    (isCompact_closedBall z r).image_of_continuousOn (e.symm.continuousOn.mono target)
  have zero (x : M) (hx : x ∉ e.symm '' Metric.closedBall z r) :
      P.realField x = 0 ∧ P.imagField x = 0 := by
    by_cases seen : x ∈ e.source
    · have gone : e x ∉ tsupport χ := fun hit =>
        hx ⟨e x,Metric.ball_subset_closedBall (cut hit),e.left_inv seen⟩
      have eqs := onChart (e x) (e.map_source seen)
      rw [e.left_inv seen,image_eq_zero_of_notMem_tsupport gone,zero_smul,zero_smul] at eqs
      exact eqs
    · exact away x seen
  apply Set.union_subset
  · apply closure_minimal _ compact.isClosed
    intro x hx
    by_contra absent
    exact hx (zero x absent).1
  · apply closure_minimal _ compact.isClosed
    intro x hx
    by_contra absent
    exact hx (zero x absent).2

/-- The support of a paid mixed mode is contained in the partition
support. Its selected physical body puts that support in the same ball
as the harmonic cutoff. The two cases keep the given modes unchanged. -/
theorem registered_split_mode_windows (site : Site) {J : Type*} [Fintype J]
    {U V Z : Weight} {i : Fin 3} (G : RegisteredGridSpectrum site U V Z i J)
    (origins : L → X) (b : Pos) (cell : J → Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius)
    (sub : ∀ c, G.body c ⊆ physicalGridSourceBody site.atlas site.center site.scale
      origins b (G.origin c) (cell c))
    (modes : Fin G.count → QuarticModeField n M) :
    let e := fun c => site.chart (G.origin c)
    let center := fun c => nativeGridCenter (origins (G.origin c)) b (cell c)
    let radius := materialGridRadius n b
    let ball := fun c => Metric.closedBall (center c) radius
    let window := fun c => (e c).symm ''
      (nativeGridPaletteWindow site origins b (G.origin c) (cell c) ∪ ball c)
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := mixedGridCell G.labels a
      RegisteredCutoffMode (e c) (center c) radius (modes a)) →
    (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
        tsupport (G.partition (mixedGridCell G.labels a))) →
    (∀ a,
      let c := mixedGridCell G.labels a
      tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ (e c).symm '' ball c) ∧
    (∀ a, tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
      window (mixedGridCell G.labels a)) ∧
    ∀ a x,
      let c := mixedGridCell G.labels a
      G.partition c x = 0 → x ∉ (e c).symm '' ball c →
        (modes a).realField x = 0 ∧ (modes a).imagField x = 0 := by
  intro e center radius ball window single mixed
  have all (a : Fin G.count) :
      let c := mixedGridCell G.labels a
      tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ (e c).symm '' ball c := by
    intro c
    let o := G.origin c
    let src := physicalGridSourceBody site.atlas site.center site.scale origins b o (cell c)
    by_cases small : (mixedGridLabel G.labels a).support.card ≤ 1
    · have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c)
          (i.val+2) (G.body c) (site.forcing U V Z i o) :=
        (mixedGridIndex G.labels a).2.property
      obtain ⟨_,_,_,z,hz,_⟩ := selectedReturnWordSet_spec selected
      have live : src.Nonempty := ⟨z,sub c hz⟩
      have target : ball c ⊆ (e c).target := fun _ hx =>
        nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
          (physicalGrid_closedBall_observed site origins b o (cell c) live fits hx)
      exact registered_cutoff_mode_support (e c) (center c) radius (modes a) target (single a small)
    · have body : tsupport (G.partition c) ⊆ (e c).symm '' src := by
        apply closure_minimal _ (registered_physical_source_closed site origins b o (cell c))
        intro x hx
        obtain ⟨visible,hit⟩ := G.carries c x hx
        exact ⟨e c x,sub c hit,(e c).left_inv visible⟩
      apply (mixed a (by omega)).trans
      apply body.trans
      rintro _ ⟨y,hy,rfl⟩
      have palette := (nativeGridPaletteWindow_spec site origins b o (cell c)).2.2 hy
      have inBall := registered_palette_inside_material_ball site origins b o (cell c) palette
      exact ⟨y,Metric.ball_subset_closedBall inBall,rfl⟩
  refine ⟨all,?_,?_⟩
  · intro a
    apply (all a).trans
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,Or.inr hy,rfl⟩
  · intro a x c _ outside
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => outside (all a (Or.inl h))),
      image_eq_zero_of_notMem_tsupport (fun h => outside (all a (Or.inr h)))⟩

#print axioms registered_cutoff_mode_support
#print axioms registered_split_mode_windows
end RegisteredModePlacement

/-- Extend the same pair of local profiles across the chart boundary.
Both components use the full priced cutoff, with no support restriction
on the profiles before multiplication. -/
theorem registered_plateau_mode (site : Site) (o : L) (z : X) (r : ℝ)
    (target : Metric.ball z r ⊆ (site.chart o).target)
    (χ : X → ℝ) (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ)
    (sub : tsupport χ ⊆ Metric.ball z r)
    (raw : Bool → X → CriticalEmbedding.E (criticalDim n))
    (reg : ∀ a, ContDiffOn ℝ ∞ (raw a) (Metric.ball z r)) :
    let e := site.chart o
    ∃ V : QuarticModeField n M,
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ V.imagField ∧
      RegisteredCutoffMode e z r V ∧
      EqOn (V.realField ∘ (e.symm : X → M)) (fun y => χ y • raw false y) e.target ∧
      EqOn (V.imagField ∘ (e.symm : X → M)) (fun y => χ y • raw true y) e.target := by
  classical
  intro e
  let K := e.symm '' tsupport χ
  let localField := fun a y => χ y • raw a y
  let field := fun a => e.source.indicator (localField a ∘ (e : M → X))
  have tight : IsCompact (tsupport χ) := compact
  have bounded : IsClosed K :=
    (tight.image_of_continuousOn (e.symm.continuousOn.mono (sub.trans target))).isClosed
  have held (a) : tsupport (field a) ⊆ K := by
    apply closure_minimal _ bounded
    intro x hx
    by_cases seen : x ∈ e.source
    · have hit : e x ∈ tsupport χ := by
        apply subset_tsupport
        intro zero
        exact hx (by simp [field,seen,localField,zero])
      exact ⟨e x,hit,e.left_inv seen⟩
    · exact (hx (Set.indicator_of_notMem seen _)).elim
  have good (a) : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ (field a) := by
    apply contMDiff_of_tsupport
    intro x live
    obtain ⟨y,hy,rfl⟩ := held a live
    have seen := e.map_target (target (sub hy))
    have here : e (e.symm y) ∈ Metric.ball z r := by
      rw [e.right_inv (target (sub hy))]
      exact sub hy
    have atPoint : ContDiffAt ℝ ∞ (localField a) (e (e.symm y)) :=
      smooth.contDiffAt.smul ((reg a).contDiffAt (Metric.isOpen_ball.mem_nhds here))
    have chart : ContMDiffAt IM 𝓘(ℝ,X) ∞ (e : M → X) (e.symm y) :=
      contMDiffAt_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) seen
    apply (atPoint.contMDiffAt.comp (e.symm y) chart).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds seen] with p hp
    exact Set.indicator_of_mem hp _
  have read (a) : EqOn (field a ∘ (e.symm : X → M)) (localField a) e.target := by
    intro y hy
    simp only [field,Function.comp_apply,Set.indicator_of_mem (e.map_target hy),e.right_inv hy]
  refine ⟨⟨field false,field true,good false⟩,good true,?_,read false,read true⟩
  exact ⟨χ,raw false,raw true,sub,fun _ hy => ⟨read false hy,read true hy⟩,
    fun _ hx => ⟨Set.indicator_of_notMem hx _,Set.indicator_of_notMem hx _⟩⟩

/-- The cutoff keeps its normalized price at every finer width. -/
theorem registered_plateau_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {b d : Pos} {O Z : Set X}
    (op : IsOpen O) (incl : Z ⊆ O) (fit : (d:ℝ) ≤ (b:ℝ))
    {χ : X → ℝ} {f g : X → V} {C A : ℝ}
    (guardJet : ForcingJet N b Set.univ Set.univ χ C)
    (jet : ForcingJet N d O Z f A) (read : EqOn g (fun y => χ y • f y) O) :
    ForcingJet N d O Z g ((2:ℝ)^N*C*A) := by
  have paid := guardJet.change_width (v:=d) (le_refl N) (Set.subset_univ O) (Set.subset_univ Z)
  have ratio : (d:ℝ)/(b:ℝ) ≤ 1 := (div_le_one b.property).mpr fit
  have small : ForcingJet N d O Z χ C := by
    simpa only [max_eq_left ratio,one_pow,one_mul] using paid
  exact ForcingJet.congr op incl (ForcingJet.product op incl small jet) (fun y hy ↦ read hy)

#print axioms registered_plateau_mode
#print axioms registered_plateau_product

/-- A single numerical charge chosen before the cell. Both local
profiles give the same fields on the physical source, with all germs.
Their zero extensions are supported in the material ball. -/
theorem exists_registered_priced_slot (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    let e := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins b o idx
    let c := nativeGridCenter (origins o) b idx
    let r := materialGridRadius n b
    let O := Metric.ball c r
    cell.Nonempty → 2*r ≤ site.atlas.radius →
    ∀ (d : Pos) (Z : Set X), (d:ℝ) ≤ 2*(b:ℝ) → Z ⊆ O →
    ∀ (raw : Bool → X → CriticalEmbedding.E (criticalDim n)) (A : Bool → ℝ),
    (∀ a, ForcingJet N d O Z (raw a) (A a)) →
    ∃ V : QuarticModeField n M,
      RegisteredCutoffMode e c r V ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ e.symm '' Metric.closedBall c r ∧
      (∀ z ∈ cell, V.realField ∘ (e.symm : X → M) =ᶠ[𝓝 z] raw false ∧
        V.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 z] raw true) ∧
      ForcingJet N d O Z (V.realField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*A false) ∧
      ForcingJet N d O Z (V.imagField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*A true) := by
  obtain ⟨C,plateau⟩ := exists_registered_native_plateau_prices n N
  let B : ℝ≥0 := (2:ℝ≥0)^N*C
  refine ⟨B,?_⟩
  intro site origins b o idx e cell c r O live fits d Z db incl raw A jets
  obtain ⟨χ,smooth,cc,sub,flat,price⟩ := plateau site origins b o idx
  have priceD : ForcingJet N d Set.univ Set.univ χ (B:ℝ) := by
    apply (price.change_width (v:=d) (le_refl N) Subset.rfl Subset.rfl).increase
    have ratio : max 1 ((d:ℝ)/(b:ℝ)) ≤ 2 :=
      max_le (by norm_num) ((div_le_iff₀ b.property).mpr db)
    have cast : (B:ℝ) = (2:ℝ)^N*(C:ℝ) := by simp only [B,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
    rw [cast]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) ratio N) C.property
  have seen : Metric.closedBall c r ⊆ e.target := fun _ hx =>
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      (physicalGrid_closedBall_observed site origins b o idx live fits hx)
  have target : O ⊆ e.target := Metric.ball_subset_closedBall.trans seen
  obtain ⟨V,imag,formula,re,im⟩ := registered_plateau_mode site o c r target χ cc smooth sub
    raw (fun a => (jets a).smooth)
  refine ⟨V,formula,imag,registered_cutoff_mode_support e c r V seen formula,?_,
    registered_plateau_product Metric.isOpen_ball incl le_rfl priceD (jets false) (re.mono target),
    registered_plateau_product Metric.isOpen_ball incl le_rfl priceD (jets true) (im.mono target)⟩
  intro z hz
  have chart := e.open_target.mem_nhds (target (physicalGridSourceBody_ball site origins b o idx hz))
  constructor
  · filter_upwards [chart,flat z hz] with y hy one
    rw [re hy,show χ y = 1 from one,one_smul]
  · filter_upwards [chart,flat z hz] with y hy one
    rw [im hy,show χ y = 1 from one,one_smul]

#print axioms exists_registered_priced_slot

/-- The profile charge is computed on the given Schwartz field.
Only orders up to the requested order enter the charge. -/
theorem registered_schwartz_slot_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (O : Set X) (c : X) (d : Pos) (h : SchwartzMap X V) :
    ForcingJet N d O O (fun u ↦ h ((d:ℝ)⁻¹ • (u-c)))
      (∑ i ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ 0 i h) := by
  obtain ⟨A₀,j₀,p₀⟩ := registered_profile_at N 0 O c (0:X) d h
  refine ⟨j₀.smooth,j₀.budget.1,j₀.budget.2.1.trans ?_,?_⟩
  · simpa only [pow_zero,one_mul,mul_one] using p₀
  intro k hk x _
  let y := (d:ℝ)⁻¹ • (x-c)
  have here : x = c+(d:ℝ) • y := by
    simp only [y,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel
  obtain ⟨A,jet,pay⟩ := registered_profile_at N 0 O c y d h
  exact (jet.budget.2.2 k hk x (Set.mem_singleton_iff.mpr here)).trans
    (by simpa only [pow_zero,one_mul] using pay)

#print axioms registered_schwartz_slot_jet

/-- Place any pair of elected Schwartz profiles at the actual harmonic
width. Both positions are supported in the closed material ball. -/
theorem exists_registered_harmonic_slot (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    let e := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins b o idx
    let c := nativeGridCenter (origins o) b idx
    let r := materialGridRadius n b
    let O := Metric.ball c r
    cell.Nonempty → 2*r ≤ site.atlas.radius → (b:ℝ) ≤ 1 →
    ∀ (W : ℝ) (h : ℤ), 1 ≤ h → h ≤ 4 → 0 < W → Real.sqrt W ≤ 1/2 → Real.sqrt W ≤ (b:ℝ) →
    ∀ (y : X) (profile : Bool → SchwartzMap X (CriticalEmbedding.E (criticalDim n))),
    let fee := fun a => ∑ i ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ 0 i (profile a)
    ∃ (d : Pos) (V : QuarticModeField n M), (d:ℝ) = registeredHarmonicScale W h ∧
      RegisteredCutoffMode e c r V ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ e.symm '' Metric.closedBall c r ∧
      (∀ z ∈ cell, V.realField ∘ (e.symm : X → M) =ᶠ[𝓝 z]
          (fun u => profile false ((d:ℝ)⁻¹ • (u-y))) ∧
        V.imagField ∘ (e.symm : X → M) =ᶠ[𝓝 z]
          (fun u => profile true ((d:ℝ)⁻¹ • (u-y)))) ∧
      ForcingJet N d O O (V.realField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*fee false) ∧
      ForcingJet N d O O (V.imagField ∘ (e.symm : X → M)) ((2:ℝ)^N*C*fee true) := by
  obtain ⟨C,make⟩ := exists_registered_priced_slot (n:=n) (M:=M) (L:=L) N
  refine ⟨C,?_⟩
  intro site origins b o idx e cell c r O live fits small W h lo hi pos tiny fit y profile fee
  obtain ⟨dp,_,_,_,db,_,_,upper,_⟩ := registered_harmonic_scale lo hi pos tiny fit small
  let d : Pos := ⟨registeredHarmonicScale W h,dp⟩
  let raw := fun (a : Bool) (u : X) => profile a ((d:ℝ)⁻¹ • (u-y))
  obtain ⟨V,placed,smooth,supported,same,re,im⟩ := make site origins b o idx live fits
    d O (db.trans upper) Subset.rfl raw fee (fun a => registered_schwartz_slot_jet N O y d (profile a))
  exact ⟨d,V,rfl,placed,smooth,supported,same,re,im⟩

#print axioms exists_registered_harmonic_slot

section RegisteredSlotObservation
open Convergence.Smoothing Metric

@[reducible] private local instance registeredSlotFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredSlotFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The field jets are bought on the open ball. The closed-ball support
estimate alone would not justify evaluating those jets on the boundary. -/
theorem registered_slot_open_support (e : OpenPartialHomeomorph M X) (c : X) (r : ℝ)
    (V : QuarticModeField n M) (target : ball c r ⊆ e.target)
    (mode : RegisteredCutoffMode e c r V) :
    tsupport V.realField ∪ tsupport V.imagField ⊆ e.symm '' ball c r := by
  obtain ⟨χ,A,B,cut,read,away⟩ := mode
  have compact : IsCompact (tsupport χ) :=
    (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _)
      (cut.trans ball_subset_closedBall)
  have closed := (compact.image_of_continuousOn
    (e.symm.continuousOn.mono (cut.trans target))).isClosed
  have zero (x : M) (hx : x ∉ e.symm '' tsupport χ) : V.realField x = 0 ∧ V.imagField x = 0 := by
    by_cases seen : x ∈ e.source
    · have gone : e x ∉ tsupport χ := fun hit => hx ⟨e x,hit,e.left_inv seen⟩
      have eqs := read (e x) (e.map_source seen)
      rw [e.left_inv seen,image_eq_zero_of_notMem_tsupport gone,zero_smul,zero_smul] at eqs
      exact eqs
    exact away x seen
  suffices held : tsupport V.realField ∪ tsupport V.imagField ⊆ e.symm '' tsupport χ from
    held.trans (image_mono cut)
  apply Set.union_subset
  · refine closure_minimal ?_ closed
    intro x hx
    by_contra absent
    exact hx (zero x absent).1
  · refine closure_minimal ?_ closed
    intro x hx
    by_contra absent
    exact hx (zero x absent).2

private theorem registered_slot_native_bound {g : ℕ} {w : Pos} {Ω Z : Set X}
    {e : OpenPartialHomeomorph M X} {U : M → Y} {C δ : ℝ} {z : X}
    (jet : ForcingJet (g+1) w Ω Z (U ∘ (e.symm : X → M)) C)
    (hit : z ∈ Z) (target : z ∈ e.target) (small : (w : ℝ) ≤ 1) (hδ : 0 ≤ δ) :
    NativePacketBound e z g δ U ((max 1 (δ/(w:ℝ)))^g * (C/(w:ℝ))) := by
  have nn := jet.budget.2.1
  have wp := w.property
  have one : 1 ≤ max 1 (δ/(w:ℝ)) := le_max_left _ _
  constructor
  · have val := jet.budget.2.2 0 (Nat.zero_le _) z hit
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at val
    exact val.trans (((le_div_iff₀ wp).2 (mul_le_of_le_one_right nn small)).trans
      (le_mul_of_one_le_left (div_nonneg nn wp.le) (one_le_pow₀ one)))
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target target]
  have pay := jet.budget.2.2 (i+1) (Nat.add_le_add_right hi 1) z hit
  have cmp : (δ/(w:ℝ))^i ≤ (max 1 (δ/(w:ℝ)))^g :=
    (pow_le_pow_left₀ (div_nonneg hδ wp.le) (le_max_right _ _) i).trans
      (pow_le_pow_right₀ one hi)
  calc
    _ = (δ/(w:ℝ))^i * (((w:ℝ)^(i+1) *
        ‖iteratedFDeriv ℝ (i+1) (U ∘ (e.symm : X → M)) z‖)/(w:ℝ)) := by
          rw [div_pow,pow_succ]
          field_simp [wp.ne'] <;> ring
    _ ≤ _ := mul_le_mul cmp (div_le_div_of_nonneg_right pay wp.le)
      (by positivity) (pow_nonneg (zero_le_one.trans one) _)

/-- The same harmonic slot supplies the real and imaginary velocity tables.
Only the real strain defect in the solving chart is transported. The symbols
need agree through their real product on the observed germs. -/
theorem registered_slot_mode_ready (site : Site) (origins : L → X) (b : Pos)
    (o : L) (idx : Fin n → ℤ) (m : ℕ) (d v : Pos) (small : (d:ℝ) ≤ 1)
    {N : ℕ} («D» : QuarticComponentData n L N) (j : Fin N)
    (V : QuarticModeField n M) (imag : ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField)
    (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (σ : ℝ) (nonzero : σ ≠ 0)
    (wave : «D».wavelength j ≠ 0) (carrier : ∀ a y, «D».carrier a j y ≠ 0)
    (A B : ℝ) (C : ℕ → ℝ) (nn : ∀ k ≤ m, 0 ≤ C k)
    (principal : X → X → X → ℝ) (err : X → ChartForm X) :
    let e := site.chart o
    let cell := physicalGridSourceBody site.atlas site.center site.scale origins b o idx
    let c := nativeGridCenter (origins o) b idx
    let r := materialGridRadius n b
    let O := ball c r
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx) ∪
      (tsupport V.realField ∪ tsupport V.imagField)
    let T := site.atlas.integerPacketTransitionCost site.atlas.observationBody
      (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
    let price := fun P : ℝ => packetTransitionPrice T (m+2) *
      ((max 1 (site.δ/(d:ℝ)))^(m+2) * (P/(d:ℝ)))
    cell.Nonempty → 2*r ≤ site.atlas.radius → RegisteredCutoffMode e c r V →
    ForcingJet (m+3) d O O (V.realField ∘ (e.symm : X → M)) A →
    ForcingJet (m+3) d O O (V.imagField ∘ (e.symm : X → M)) B →
    ContDiffOn ℝ ∞ err O →
    (∀ x ∈ O, ∀ u t, quarticPacketComponent e u t (linearStrain (I:=IM) σ F V.realField) x -
      principal x u t = err x u t) →
    (∀ k ≤ m, ∀ u t : X, ForcingJet k v O O (fun x => err x u t) (C k * ‖u‖ * ‖t‖)) →
    (∀ a y, y ∈ (site.chart a).target → (site.chart a).symm y ∉ body →
      ∀ u t, «D».principal a j u t y = 0) →
    (∀ a, ∀ z ∈ site.obs a, 0 ≤ «D».packetValue a z j ∧ ∀ k ≤ m, 0 ≤ «D».packetError a z k j) →
    (∀ a, ∀ z ∈ site.obs a, (site.chart a).symm z ∈ body →
      price A ≤ «D».packetValue a z j ∧ ∀ k ≤ m, packetTransportPrice T k *
        (max 1 ((site.δ/(v:ℝ))^k) * C k) ≤ «D».packetError a z k j) →
    (∀ a, ∀ z ∈ site.obs a, (site.chart a).symm z ∈ body → ∀ u t, ∀ᶠ y in 𝓝 z,
      let f := (e : M → X) ∘ ((site.chart a).symm : X → M)
      («D».carrier a j y * «D».principal a j u t y).re =
        principal (f y) (fderiv ℝ f y u) (fderiv ℝ f y t)) →
    «D».ModeReady site.chart site.obs F σ site.δ m j V ∧
    ∀ a, ∀ z ∈ site.obs a, NativePacketBound (site.chart a) z (m+2) site.δ V.imagField
      (if (site.chart a).symm z ∈ tsupport V.imagField then price B else 0) := by
  intro e cell c r O body T price live fits mode re im regular defect source away sign fees symbols
  have obs (i : L) : site.obs i ⊆ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _
  have atlas (i : L) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have visible : O ⊆ site.obs o :=
    ball_subset_closedBall.trans (physicalGrid_closedBall_observed site origins b o idx live fits)
  have target : O ⊆ e.target := visible.trans (obs o)
  have held : body ⊆ e.symm '' O := by
    apply Set.union_subset
    · rw [← physicalGridSourceBody_inverse_image site origins b o idx]
      exact image_mono (physicalGridSourceBody_ball site origins b o idx)
    exact registered_slot_open_support e c r V target mode
  have inside (x : M) (hx : x ∈ body) :
      x ∈ e.source ∧ e x ∈ O ∧ x ∈ site.atlas.observationBody o := by
    obtain ⟨z,hz,rfl⟩ := held hx
    refine ⟨e.map_target (target hz),by rwa [e.right_inv (target hz)],?_⟩
    have raw : z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff o) (site.center o) site.scale) :=
      visible hz
    rw [nativeOuterCutoff_tsupport] at raw
    exact ⟨_,raw,rfl⟩
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have tiny : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have tr := site.atlas.integerPacketTransitionCost_spec site.atlas.observationBody
    (fun i => (site.atlas.compact_observationBody i).isClosed) site.atlas.observationBody_subset_source m
  have transfer (a : L) (z : X) (hz : z ∈ site.obs a) (mem : (site.chart a).symm z ∈ body) :
      ∀ p, 1 ≤ p → p ≤ m+3 → ‖iteratedFDeriv ℝ p ((e : M → X) ∘ (site.chart a).symm) z‖ ≤ T^p :=
    tr.2 site.center site.scale site.smallScale o a z hz (inside _ mem).2.2
  have velocity (a : L) (z : X) (hz : z ∈ site.obs a) (mem : (site.chart a).symm z ∈ body)
      (U : M → Y) (hU : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (P : ℝ)
      (jet : ForcingJet (m+3) d O O (U ∘ (e.symm : X → M)) P) :
      NativePacketBound (site.chart a) z (m+2) site.δ U (price P) := by
    have room := inside _ mem
    exact nativePacketBound_chart_transition e (site.chart a) (atlas o) (atlas a) U hU z
      (obs a hz) room.1 (m+2) site.δ pos.le tiny T _ tr.1 (transfer a z hz mem)
      (registered_slot_native_bound (g:=m+2) (e:=e) (U:=U) jet room.2.1 (target room.2.1) small pos.le)
  constructor
  · apply «D».modeReady_of_closed_body site.chart site.obs obs F σ site.δ m j V body
      ((isClosed_tsupport _).union ((isClosed_tsupport _).union (isClosed_tsupport _)))
      (fun _ hx => Or.inr (Or.inl hx)) (fun _ hx => Or.inr (Or.inr hx))
      (fun a y hy h => ⟨carrier a y,away a y hy h⟩) sign
    intro a z hz mem
    have cost := fees a z hz mem
    have native := velocity a z hz mem _ V.realSmooth A re
    refine ⟨⟨native.1.trans cost.1,fun i hi => (native.2 i hi).trans cost.1⟩,?_⟩
    intro k hk u t
    apply QuarticModeGerm.of_strain_defect V F smooth (site.chart a) u t z k σ site.δ
      («D».wavelength j) _ («D».carrier a j) («D».principal a j u t) nonzero wave (carrier a)
    let f := (e : M → X) ∘ ((site.chart a).symm : X → M)
    let U := (site.chart a).target ∩ ((site.chart a).symm : X → M) ⁻¹' e.source
    have openU : IsOpen U := (site.chart a).isOpen_inter_preimage_symm e.open_source
    have sf : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn (atlas o) (atlas a)
    have nb := _root_.mem_nhds_iff.mp (symbols a z hz mem u t)
    let S₀ := nb.choose
    have sub := nb.choose_spec.1
    have opened := nb.choose_spec.2.1
    have point := nb.choose_spec.2.2
    let P := (U ∩ f ⁻¹' O) ∩ S₀
    have op : IsOpen P := (sf.continuousOn.isOpen_inter_preimage openU isOpen_ball).inter opened
    have here : z ∈ P := ⟨⟨⟨obs a hz,(inside _ mem).1⟩,(inside _ mem).2.1⟩,point⟩
    have inc : P ⊆ U := fun _ hy => hy.1.1
    have maps : MapsTo f P O := fun _ hy => hy.1.2
    let pulled := fun y => (err (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)
    have reg := chartForm_pullback_contDiffOn (regular.comp (sf.mono inc) maps)
      (((contDiffOn_infty_iff_fderiv_of_isOpen openU).mp sf).2.mono inc)
    have eq : EqOn (fun y => quarticPacketComponent (site.chart a) u t
        (linearStrain (I:=IM) σ F V.realField) y - («D».carrier a j y * «D».principal a j u t y).re)
        (fun y => pulled y u t) P := by
      intro y hy
      have sym := sub hy.2
      change («D».carrier a j y * «D».principal a j u t y).re =
        principal (f y) (fderiv ℝ f y u) (fderiv ℝ f y t) at sym
      have cross := quarticPacketComponent_chart_transition e (site.chart a) (atlas o) (atlas a)
        (linearStrain (I:=IM) σ F V.realField) y u t (inc hy).1 (inc hy).2
      change quarticPacketComponent (site.chart a) u t (linearStrain (I:=IM) σ F V.realField) y =
        quarticPacketComponent e (fderiv ℝ f y u) (fderiv ℝ f y t)
          (linearStrain (I:=IM) σ F V.realField) (f y) at cross
      dsimp only
      rw [cross,sym]
      exact defect (f y) (maps hy) _ _
    refine ⟨P,op,here,?_,?_⟩
    · exact ((((reg.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr eq).of_le
        (by simp)) z here
    · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k here,iteratedFDerivWithin_of_isOpen k op here]
      have ratio : 0 ≤ max 1 ((site.δ/(v:ℝ))^k) := zero_le_one.trans (le_max_left _ _)
      refine (packetTransport_chart_jet isOpen_ball op f (sf.mono inc) maps err regular z here k
        site.δ T _ pos tiny (zero_le_one.trans tr.1) (mul_nonneg ratio (nn k hk))
        (fun p hp hi => transfer a z hz mem p hp (by omega)) ?_ u t).trans
        (mul_le_mul_of_nonneg_right (cost.2 k hk) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      intro q hq l s
      exact (packetTransport_width_conversion v.2 pos.le
        (mul_nonneg (mul_nonneg (nn k hk) (norm_nonneg l)) (norm_nonneg s)) hq
        ((source k hk l s).budget.2.2 q hq _ (maps here))).trans_eq (by ring)
  · intro a z hz
    by_cases hit : (site.chart a).symm z ∈ tsupport V.imagField
    · rw [if_pos hit]
      exact velocity a z hz (Or.inr (Or.inr hit)) _ imag B im
    rw [if_neg hit]
    exact nativePacketBound_off_support V.imagField (site.chart a) z (obs a hz) hit (m+2) site.δ

theorem registered_owner_mode_ready (site : Site) (o : L) (ρ : M → ℝ) (c : X) (r : ℝ) (m : ℕ) (d v : Pos) (small : (d:ℝ) ≤ 1)
    {N : ℕ} («D» : QuarticComponentData n L N) (j : Fin N)
    (V : QuarticModeField n M) (imag : ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField)
    (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (σ : ℝ) (nonzero : σ ≠ 0)
    (wave : «D».wavelength j ≠ 0) (carrier : ∀ a y, «D».carrier a j y ≠ 0)
    (A B : ℝ) (C : ℕ → ℝ) (nn : ∀ k ≤ m, 0 ≤ C k)
    (principal : X → X → X → ℝ) (err : X → ChartForm X) :
    let e := site.chart o
    let O := ball c r
    let body := tsupport ρ ∪
      (tsupport V.realField ∪ tsupport V.imagField)
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
    let price := fun P : ℝ => packetTransitionPrice T (m+2) *
      ((max 1 (site.δ/(d:ℝ)))^(m+2) * (P/(d:ℝ)))
    O ⊆ e.target → body ⊆ e.symm '' O → body ⊆ site.window o →
    ForcingJet (m+3) d O O (V.realField ∘ (e.symm : X → M)) A →
    ForcingJet (m+3) d O O (V.imagField ∘ (e.symm : X → M)) B →
    ContDiffOn ℝ ∞ err O →
    (∀ x ∈ O, ∀ u t, quarticPacketComponent e u t (linearStrain (I:=IM) σ F V.realField) x -
      principal x u t = err x u t) →
    (∀ k ≤ m, ∀ u t : X, ForcingJet k v O O (fun x => err x u t) (C k * ‖u‖ * ‖t‖)) →
    (∀ a y, y ∈ (site.chart a).target → (site.chart a).symm y ∉ body →
      ∀ u t, «D».principal a j u t y = 0) →
    (∀ a, ∀ z ∈ site.obs a, 0 ≤ «D».packetValue a z j ∧ ∀ k ≤ m, 0 ≤ «D».packetError a z k j) →
    (∀ a, ∀ z ∈ site.obs a, (site.chart a).symm z ∈ body →
      price A ≤ «D».packetValue a z j ∧ ∀ k ≤ m, packetTransportPrice T k *
        (max 1 ((site.δ/(v:ℝ))^k) * C k) ≤ «D».packetError a z k j) →
    (∀ a, ∀ z ∈ site.obs a, (site.chart a).symm z ∈ body → ∀ u t, ∀ᶠ y in 𝓝 z,
      let f := (e : M → X) ∘ ((site.chart a).symm : X → M)
      («D».carrier a j y * «D».principal a j u t y).re =
        principal (f y) (fderiv ℝ f y u) (fderiv ℝ f y t)) →
    «D».ModeReady site.chart site.obs F σ site.δ m j V ∧
    ∀ a, ∀ z ∈ site.obs a, NativePacketBound (site.chart a) z (m+2) site.δ V.imagField
      (if (site.chart a).symm z ∈ tsupport V.imagField then price B else 0) := by
  intro e O body T price target held window re im regular defect source away sign fees symbols
  have obs (i : L) : site.obs i ⊆ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _
  have atlas (i : L) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have inside (x : M) (hx : x ∈ body) :
      x ∈ e.source ∧ e x ∈ O ∧ x ∈ site.window o := by
    obtain ⟨z,hz,rfl⟩ := held hx
    exact ⟨e.map_target (target hz),by rwa [e.right_inv (target hz)],window hx⟩
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have tiny : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m
  have transfer (a : L) (z : X) (hz : z ∈ site.obs a) (mem : (site.chart a).symm z ∈ body) :
      ∀ p, 1 ≤ p → p ≤ m+3 → ‖iteratedFDeriv ℝ p ((e : M → X) ∘ (site.chart a).symm) z‖ ≤ T^p :=
    tr.2 site.center site.scale site.smallScale o a z hz (inside _ mem).2.2
  have velocity (a : L) (z : X) (hz : z ∈ site.obs a) (mem : (site.chart a).symm z ∈ body)
      (U : M → Y) (hU : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (P : ℝ)
      (jet : ForcingJet (m+3) d O O (U ∘ (e.symm : X → M)) P) :
      NativePacketBound (site.chart a) z (m+2) site.δ U (price P) := by
    have room := inside _ mem
    exact nativePacketBound_chart_transition e (site.chart a) (atlas o) (atlas a) U hU z
      (obs a hz) room.1 (m+2) site.δ pos.le tiny T _ tr.1 (transfer a z hz mem)
      (registered_slot_native_bound (g:=m+2) (e:=e) (U:=U) jet room.2.1 (target room.2.1) small pos.le)
  constructor
  · apply «D».modeReady_of_closed_body site.chart site.obs obs F σ site.δ m j V body
      ((isClosed_tsupport _).union ((isClosed_tsupport _).union (isClosed_tsupport _)))
      (fun _ hx => Or.inr (Or.inl hx)) (fun _ hx => Or.inr (Or.inr hx))
      (fun a y hy h => ⟨carrier a y,away a y hy h⟩) sign
    intro a z hz mem
    have cost := fees a z hz mem
    have native := velocity a z hz mem _ V.realSmooth A re
    refine ⟨⟨native.1.trans cost.1,fun i hi => (native.2 i hi).trans cost.1⟩,?_⟩
    intro k hk u t
    apply QuarticModeGerm.of_strain_defect V F smooth (site.chart a) u t z k σ site.δ
      («D».wavelength j) _ («D».carrier a j) («D».principal a j u t) nonzero wave (carrier a)
    let f := (e : M → X) ∘ ((site.chart a).symm : X → M)
    let U := (site.chart a).target ∩ ((site.chart a).symm : X → M) ⁻¹' e.source
    have openU : IsOpen U := (site.chart a).isOpen_inter_preimage_symm e.open_source
    have sf : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn (atlas o) (atlas a)
    have nb := _root_.mem_nhds_iff.mp (symbols a z hz mem u t)
    let S₀ := nb.choose
    have sub := nb.choose_spec.1
    have opened := nb.choose_spec.2.1
    have point := nb.choose_spec.2.2
    let P := (U ∩ f ⁻¹' O) ∩ S₀
    have op : IsOpen P := (sf.continuousOn.isOpen_inter_preimage openU isOpen_ball).inter opened
    have here : z ∈ P := ⟨⟨⟨obs a hz,(inside _ mem).1⟩,(inside _ mem).2.1⟩,point⟩
    have inc : P ⊆ U := fun _ hy => hy.1.1
    have maps : MapsTo f P O := fun _ hy => hy.1.2
    let pulled := fun y => (err (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)
    have reg := chartForm_pullback_contDiffOn (regular.comp (sf.mono inc) maps)
      (((contDiffOn_infty_iff_fderiv_of_isOpen openU).mp sf).2.mono inc)
    have eq : EqOn (fun y => quarticPacketComponent (site.chart a) u t
        (linearStrain (I:=IM) σ F V.realField) y - («D».carrier a j y * «D».principal a j u t y).re)
        (fun y => pulled y u t) P := by
      intro y hy
      have sym := sub hy.2
      change («D».carrier a j y * «D».principal a j u t y).re =
        principal (f y) (fderiv ℝ f y u) (fderiv ℝ f y t) at sym
      have cross := quarticPacketComponent_chart_transition e (site.chart a) (atlas o) (atlas a)
        (linearStrain (I:=IM) σ F V.realField) y u t (inc hy).1 (inc hy).2
      change quarticPacketComponent (site.chart a) u t (linearStrain (I:=IM) σ F V.realField) y =
        quarticPacketComponent e (fderiv ℝ f y u) (fderiv ℝ f y t)
          (linearStrain (I:=IM) σ F V.realField) (f y) at cross
      dsimp only
      rw [cross,sym]
      exact defect (f y) (maps hy) _ _
    refine ⟨P,op,here,?_,?_⟩
    · exact ((((reg.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr eq).of_le
        (by simp)) z here
    · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k here,iteratedFDerivWithin_of_isOpen k op here]
      have ratio : 0 ≤ max 1 ((site.δ/(v:ℝ))^k) := zero_le_one.trans (le_max_left _ _)
      refine (packetTransport_chart_jet isOpen_ball op f (sf.mono inc) maps err regular z here k
        site.δ T _ pos tiny (zero_le_one.trans tr.1) (mul_nonneg ratio (nn k hk))
        (fun p hp hi => transfer a z hz mem p hp (by omega)) ?_ u t).trans
        (mul_le_mul_of_nonneg_right (cost.2 k hk) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      intro q hq l s
      exact (packetTransport_width_conversion v.2 pos.le
        (mul_nonneg (mul_nonneg (nn k hk) (norm_nonneg l)) (norm_nonneg s)) hq
        ((source k hk l s).budget.2.2 q hq _ (maps here))).trans_eq (by ring)
  · intro a z hz
    by_cases hit : (site.chart a).symm z ∈ tsupport V.imagField
    · rw [if_pos hit]
      exact velocity a z hz (Or.inr (Or.inr hit)) _ imag B im
    rw [if_neg hit]
    exact nativePacketBound_off_support V.imagField (site.chart a) z (obs a hz) hit (m+2) site.δ

#print axioms registered_slot_open_support
#print axioms registered_slot_mode_ready
#print axioms registered_owner_mode_ready
end RegisteredSlotObservation


/-- Buy the plateau before selecting the scale, chart and cell.
The same scalar function provides the support and the normalized jets. -/
theorem exists_registered_grid_gate_chart_prices (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    2*materialGridRadius n b ≤ site.atlas.radius →
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
    let e := site.chart o
    ∃ θ : M → ℝ,
      (body.Nonempty → ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) ∧
        tsupport η ⊆ e.target ∧
        (∀ z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o idx,
          η =ᶠ[𝓝 z] fun _ ↦ 1) ∧ θ = e.source.indicator (η ∘ (e : M → X))) ∧
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x ∈ tsupport θ, body.Nonempty ∧ x ∈ e.symm ''
        Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) ∧
      (∀ χ : M → ℝ, tsupport (fun x ↦ θ x * χ x) ⊆ tsupport θ ∩ tsupport χ) ∧
      ForcingJet N b e.target e.target (θ ∘ (e.symm : X → M)) C := by
  classical
  obtain ⟨C,plateau⟩ := exists_registered_native_plateau_prices n N
  refine ⟨C,?_⟩
  intro site origins b o idx fits body e
  have product (θ χ : M → ℝ) :
      tsupport (fun x ↦ θ x * χ x) ⊆ tsupport θ ∩ tsupport χ := by
    apply subset_inter
    · apply closure_mono
      exact fun x hx hz ↦ hx (by simp [hz])
    · apply closure_mono
      exact fun x hx hz ↦ hx (by simp [hz])
  by_cases live : body.Nonempty
  · let c := nativeGridCenter (origins o) b idx
    let closed := Metric.closedBall c (materialGridRadius n b)
    have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty := by
      obtain ⟨x,hx⟩ := live
      exact ⟨e x,x,hx,rfl⟩
    obtain ⟨η,reg,cc,held,flat,prices⟩ := plateau site origins b o idx
    have inside : closed ⊆ e.target := fun _ hz ↦
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
        (physicalGrid_closedBall_observed site origins b o idx active fits hz)
    have compact : IsCompact (e.symm '' closed) :=
      (isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono inside)
    have buffer : closure (e.symm '' closed) ⊆ e.source := by
      rw [compact.isClosed.closure_eq]
      rintro _ ⟨z,hz,rfl⟩
      exact e.map_target (inside hz)
    have supported : tsupport η ⊆ closed := held.trans Metric.ball_subset_closedBall
    obtain ⟨smooth,supp,_,germ⟩ :=
      CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
        e (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
        η reg.contDiffOn supported buffer
    rw [compact.isClosed.closure_eq] at supp
    let θ := e.source.indicator (η ∘ (e : M → X))
    refine ⟨θ,fun _ ↦ ⟨η,reg,cc,held,supported.trans inside,flat,rfl⟩,smooth,?_,fun x hx ↦ ⟨live,supp hx⟩,product θ,?_⟩
    · intro x hx
      have src : x ∈ e.source := site.atlas.subordinate o
        (physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx)
      have member : e x ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o idx :=
        ⟨x,hx,rfl⟩
      have one := (flat (e x) member).comp_tendsto (e.continuousAt src)
      filter_upwards [e.open_source.mem_nhds src,one] with y hy he
      exact (Set.indicator_of_mem hy (η ∘ (e : M → X))).trans he
    · have restricted : ForcingJet N b e.target e.target η C :=
        ⟨prices.smooth.mono (Set.subset_univ _),prices.budget.1.mono (Set.subset_univ _),
          prices.budget.2.1,fun k hk y _ ↦ prices.budget.2.2 k hk y (Set.mem_univ _)⟩
      apply ForcingJet.congr e.open_target Subset.rfl restricted
      intro y hy
      exact (germ y hy).eq_of_nhds.symm
  · refine ⟨fun _ ↦ 0,fun h ↦ (live h).elim,contMDiff_const,fun x hx ↦ (live ⟨x,hx⟩).elim,?_,product _,?_⟩
    · intro x hx
      have zero : (fun _ : M ↦ (0:ℝ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by rfl
      exact ((notMem_tsupport_iff_eventuallyEq.mpr zero) hx).elim
    · exact (ForcingJet.const (N:=N) (ell:=b) (U:=e.target) (Z:=e.target) (0:ℝ)).increase
        (by simpa only [norm_zero] using C.property)

#print axioms exists_registered_grid_gate_chart_prices

theorem exists_registered_grid_gate_prices (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (site : Site) (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ),
    2*materialGridRadius n b ≤ site.atlas.radius →
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
    let e := site.chart o
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x ∈ tsupport θ, body.Nonempty ∧ x ∈ e.symm ''
        Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) ∧
      (∀ χ : M → ℝ, tsupport (fun x ↦ θ x * χ x) ⊆ tsupport θ ∩ tsupport χ) ∧
      ForcingJet N b e.target e.target (θ ∘ (e.symm : X → M)) C := by
  obtain ⟨C,build⟩ := exists_registered_grid_gate_chart_prices (n:=n) (L:=L) (M:=M) N
  refine ⟨C,?_⟩
  intro site origins b o idx fits body e
  obtain ⟨θ,_,rest⟩ := build site origins b o idx fits
  exact ⟨θ,rest⟩

#print axioms exists_registered_grid_gate_prices

section RegisteredSharedGate

/-- The support clause of the chosen grid gate already places its
entire support in the solving chart, including when the cell is empty. -/
theorem registered_grid_gate_source (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius) (θ : M → ℝ)
    (placed : ∀ x ∈ tsupport θ,
      (tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)).Nonempty ∧
      x ∈ (site.chart o).symm '' Metric.closedBall (nativeGridCenter (origins o) b idx)
        (materialGridRadius n b)) :
    tsupport θ ⊆ (site.chart o).source := by
  intro x hx
  obtain ⟨⟨p,hp⟩,y,hy,rfl⟩ := placed x hx
  have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty :=
    ⟨site.chart o p,p,hp,rfl⟩
  exact (site.chart o).map_target
    (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      (physicalGrid_closedBall_observed site origins b o idx active fits hy))

/-- Use a single previously chosen physical gate for both profiles.
The chart jets give smoothness on the support, and charge the very
same fields on the full chart target. -/
theorem registered_shared_gate_mode (site : Site) (o : L) {N : ℕ} {b d : Pos} {C : ℝ}
    (θ : M → ℝ) (inside : tsupport θ ⊆ (site.chart o).source)
    (fit : (d:ℝ) ≤ 2*(b:ℝ)) (raw : Bool → X → Y) (A : Bool → ℝ) :
    let e := site.chart o
    ForcingJet N b e.target e.target (θ ∘ (e.symm : X → M)) C →
    (∀ a, ForcingJet N d e.target e.target (raw a) (A a)) →
    ∃ V : QuarticModeField n M,
      (∀ x, V.realField x = θ x • raw false (e x) ∧
        V.imagField x = θ x • raw true (e x)) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ tsupport θ ∧
      EqOn (V.realField ∘ (e.symm : X → M)) (fun y ↦ θ (e.symm y) • raw false y) e.target ∧
      EqOn (V.imagField ∘ (e.symm : X → M)) (fun y ↦ θ (e.symm y) • raw true y) e.target ∧
      ForcingJet N d e.target e.target (V.realField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*A false) ∧
      ForcingJet N d e.target e.target (V.imagField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*A true) := by
  intro e gate jets
  let field := fun (a : Bool) (x : M) ↦ θ x • raw a (e x)
  have held (a : Bool) : tsupport (field a) ⊆ tsupport θ := by
    apply closure_mono
    intro x hx
    change θ x ≠ 0
    intro zero
    exact hx (by simp only [field,zero,zero_smul])
  have read (a : Bool) : EqOn (field a ∘ (e.symm : X → M))
      (fun y ↦ θ (e.symm y) • raw a y) e.target := by
    intro y hy
    simp only [Function.comp_apply,field,e.right_inv hy]
  have scaled : ForcingJet N d e.target e.target (θ ∘ (e.symm : X → M)) ((2:ℝ)^N*C) := by
    apply (gate.change_width (v:=d) (le_refl N) Subset.rfl Subset.rfl).increase
    have ratio : max 1 ((d:ℝ)/(b:ℝ)) ≤ 2 :=
      max_le (by norm_num) ((div_le_iff₀ b.property).mpr fit)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) ratio N) gate.budget.2.1
  have paid (a : Bool) : ForcingJet N d e.target e.target (field a ∘ (e.symm : X → M))
      ((2:ℝ)^N*((2:ℝ)^N*C)*A a) :=
    ForcingJet.congr e.open_target Subset.rfl
      (ForcingJet.product e.open_target Subset.rfl scaled (jets a)) (fun y hy ↦ read a hy)
  have good (a : Bool) : ContMDiff IM 𝓘(ℝ,Y) ∞ (field a) := by
    apply contMDiff_of_tsupport
    intro x hx
    have seen : x ∈ e.source := inside (held a hx)
    have chart : ContMDiffAt IM 𝓘(ℝ,X) ∞ (e : M → X) x :=
      contMDiffAt_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) seen
    have localSmooth := (paid a).smooth.contDiffAt (e.open_target.mem_nhds (e.map_source seen))
    apply (localSmooth.contMDiffAt.comp x chart).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds seen] with y hy
    simp only [Function.comp_apply,e.left_inv hy]
  exact ⟨⟨field false,field true,good false⟩,fun _ ↦ ⟨rfl,rfl⟩,good true,
    Set.union_subset (held false) (held true),read false,read true,paid false,paid true⟩

#print axioms registered_grid_gate_source
#print axioms registered_shared_gate_mode


/-- Both components use the gate chosen for the physical return count.
The charge measures each actual profile at the elected harmonic width. -/
theorem registered_shared_harmonic_slot (site : Site) (o : L) {N : ℕ} {b : Pos} {C : ℝ}
    (θ : M → ℝ) (inside : tsupport θ ⊆ (site.chart o).source)
    (body : Set M) (flat : ∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1)
    (gate : ForcingJet N b (site.chart o).target (site.chart o).target
      (θ ∘ ((site.chart o).symm : X → M)) C) (small : (b:ℝ) ≤ 1)
    {W : ℝ} {h : ℤ} (lo : 1 ≤ h) (hi : h ≤ 4) (pos : 0 < W)
    (tiny : Real.sqrt W ≤ 1/2) (fit : Real.sqrt W ≤ (b:ℝ))
    (y : X) (profile : Bool → SchwartzMap X Y) :
    let e := site.chart o
    let fee := fun a => ∑ i ∈ Finset.range (N+1), SchwartzMap.seminorm ℝ 0 i (profile a)
    ∃ (d : Pos) (V : QuarticModeField n M),
      let raw := fun (a : Bool) (x : M) ↦ profile a ((d:ℝ)⁻¹ • (e x-y))
      (d:ℝ) = registeredHarmonicScale W h ∧
      V.realField = (fun x => θ x • raw false x) ∧ V.imagField = (fun x => θ x • raw true x) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ V.imagField ∧
      tsupport V.realField ∪ tsupport V.imagField ⊆ tsupport θ ∧
      (∀ x ∈ body, V.realField =ᶠ[𝓝 x] raw false ∧ V.imagField =ᶠ[𝓝 x] raw true) ∧
      ForcingJet N d e.target e.target (V.realField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*fee false) ∧
      ForcingJet N d e.target e.target (V.imagField ∘ (e.symm : X → M))
        ((2:ℝ)^N*((2:ℝ)^N*C)*fee true) := by
  intro e fee
  obtain ⟨dp,_,_,_,db,_,_,upper,_⟩ := registered_harmonic_scale lo hi pos tiny fit small
  let d : Pos := ⟨registeredHarmonicScale W h,dp⟩
  let f := fun (a : Bool) (u : X) => profile a ((d:ℝ)⁻¹ • (u-y))
  obtain ⟨V,formula,imag,held,_,_,rea,ima⟩ :=
    registered_shared_gate_mode site o (d:=d) θ inside (db.trans upper) f fee gate
      (fun a => registered_schwartz_slot_jet N e.target y d (profile a))
  refine ⟨d,V,rfl,funext (fun x ↦ (formula x).1),funext (fun x ↦ (formula x).2),
    imag,held,?_,rea,ima⟩
  intro x hx
  constructor
  · filter_upwards [flat x hx] with z hz
    exact (formula z).1.trans (by simp only [hz,one_smul,f])
  · filter_upwards [flat x hx] with z hz
    exact (formula z).2.trans (by simp only [hz,one_smul,f])

#print axioms registered_shared_harmonic_slot

/-- Pull back even the boundary of the source support. In particular
the physical plateau of a partition mask applies to a source cut out
by that mask anywhere inside the solving window. -/
theorem registered_source_image_subset (e : OpenPartialHomeomorph M X)
    (mask : M → ℝ) (source : X → ℝ) (inside : tsupport source ⊆ e.target)
    (zero : ∀ y ∈ tsupport source, mask (e.symm y) = 0 → source y = 0) :
    e.symm '' tsupport source ⊆ tsupport mask := by
  rintro _ ⟨z,hz,rfl⟩
  by_contra off
  have dead := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto
    (e.continuousAt_symm (inside hz))
  have vanish : source =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [dead] with y h
    by_cases hy : y ∈ tsupport source
    · exact zero y hy h
    · exact image_eq_zero_of_notMem_tsupport hy
  exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hz

/-- Read support back through the chart, including zeros on the
boundary of the model cutoff. No compactness is needed this way. -/
theorem registered_gate_image_subset (e : OpenPartialHomeomorph M X)
    (θ : M → ℝ) (η : X → ℝ)
    (gate : θ = e.source.indicator (η ∘ (e : M → X)))
    (inside : tsupport η ⊆ e.target) :
    e.symm '' tsupport η ⊆ tsupport θ := by
  apply registered_source_image_subset e θ η inside
  intro z hz h
  rw [gate,Set.indicator_of_mem (e.map_target (inside hz)),Function.comp_apply,
    e.right_inv (inside hz)] at h
  exact h

/-- Store both original quadratures of the harmonic solver verbatim. -/
def registeredHarmonicMode (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U) :
    QuarticModeField n M := ⟨U,V,sU⟩

/-- Apply directly to either return with the solver's own cutoff η. -/
theorem registered_harmonic_mode_in_gate (site : Site) (o : L)
    (θ : M → ℝ) (η : X → ℝ)
    (gate : θ = (site.chart o).source.indicator (η ∘ (site.chart o : M → X)))
    (inside : tsupport η ⊆ (site.chart o).target)
    (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sV : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    (ku : tsupport U ⊆ (site.chart o).symm '' tsupport η)
    (kv : tsupport V ⊆ (site.chart o).symm '' tsupport η) :
    let W := registeredHarmonicMode U V sU
    W.realField = U ∧ W.imagField = V ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
      tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  exact ⟨rfl,rfl,sV,(Set.union_subset ku kv).trans
    (registered_gate_image_subset (site.chart o) θ η gate inside)⟩

private theorem registered_harmonic_cutoff_core (site : Site) (o : L)
    (θ : M → ℝ) (window : Set X) (source : X → ℝ) (cs : HasCompactSupport source)
    (core : ∀ z ∈ tsupport source, ∀ᶠ y in 𝓝 z,
      y ∈ window ∩ (site.chart o).target ∧ θ ((site.chart o).symm y) = 1) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ window ∩ (site.chart o).target ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U), ContMDiff IM 𝓘(ℝ,Y) ∞ V →
        tsupport U ⊆ (site.chart o).symm '' tsupport χ →
        tsupport V ⊆ (site.chart o).symm '' tsupport χ →
        let W := registeredHarmonicMode U V sU
        W.realField = (fun x ↦ θ x • U x) ∧ W.imagField = (fun x ↦ θ x • V x) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
        tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  let e := site.chart o
  let activeSet := {y : X | y ∈ window ∩ e.target ∧ θ (e.symm y) = 1}
  have inner : tsupport source ⊆ interior activeSet :=
    fun z hz ↦ mem_interior_iff_mem_nhds.mpr (core z hz)
  obtain ⟨χ,H,reg,cc,supp,_,opened,sub,one⟩ :=
    Smoothing.exists_buffer_cutoff (show IsCompact (tsupport source) from cs) isOpen_interior inner
  have held : tsupport χ ⊆ activeSet := supp.trans interior_subset
  refine ⟨χ,reg,cc,fun _ hz ↦ (held hz).1,
    fun _ hz ↦ one.eventuallyEq_of_mem (opened.mem_nhds (sub hz)),?_⟩
  intro U V sU sV ku kv
  have fixed : ∀ x ∈ e.symm '' tsupport χ, θ x = 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact (held hz).2
  have keep (f : M → Y) (kf : tsupport f ⊆ e.symm '' tsupport χ) :
      f = fun x ↦ θ x • f x := by
    funext x
    by_cases hx : x ∈ tsupport f
    · rw [fixed x (kf hx),one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]
  have small : e.symm '' tsupport χ ⊆ tsupport θ := by
    intro x hx
    exact subset_tsupport θ (show θ x ≠ 0 by rw [fixed x hx]; exact one_ne_zero)
  exact ⟨keep U ku,keep V kv,sV,(Set.union_subset ku kv).trans small⟩

/-- Choose the solver cutoff before either solve. Its support lies
where the common gate equals one, so the pure-slot amplitudes can be
the original solver fields themselves. -/
theorem exists_registered_harmonic_inner_gate (site : Site) (o : L)
    (θ : M → ℝ) (η : X → ℝ)
    (gate : θ = (site.chart o).source.indicator (η ∘ (site.chart o : M → X)))
    (window : Set X) (inside : tsupport η ⊆ window ∩ (site.chart o).target)
    (source : X → ℝ) (cs : HasCompactSupport source)
    (hnear : ∀ z ∈ tsupport source, η =ᶠ[𝓝 z] fun _ ↦ 1) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ window ∩ (site.chart o).target ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U), ContMDiff IM 𝓘(ℝ,Y) ∞ V →
        tsupport U ⊆ (site.chart o).symm '' tsupport χ →
        tsupport V ⊆ (site.chart o).symm '' tsupport χ →
        let W := registeredHarmonicMode U V sU
        W.realField = (fun x ↦ θ x • U x) ∧ W.imagField = (fun x ↦ θ x • V x) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
        tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  apply registered_harmonic_cutoff_core site o θ window source cs
  intro z hz
  filter_upwards [hnear z hz] with y hy
  have h : y ∈ window ∩ (site.chart o).target := inside (subset_tsupport η
    (show η y ≠ 0 by rw [show η y = 1 from hy]; exact one_ne_zero))
  refine ⟨h,?_⟩
  rw [gate,Set.indicator_of_mem ((site.chart o).map_target h.2),
    Function.comp_apply,(site.chart o).right_inv h.2]
  exact hy

/-- The already priced physical gate suffices even when its own
support extends past the chosen open solver window. -/
theorem exists_registered_harmonic_cutoff_of_physical_gate (site : Site) (o : L)
    (θ : M → ℝ) (window : Set X) (op : IsOpen window)
    (source : X → ℝ) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ window ∩ (site.chart o).target)
    (flat : ∀ z ∈ tsupport source, θ =ᶠ[𝓝 ((site.chart o).symm z)] fun _ ↦ 1) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ window ∩ (site.chart o).target ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ (U V : M → Y) (sU : ContMDiff IM 𝓘(ℝ,Y) ∞ U), ContMDiff IM 𝓘(ℝ,Y) ∞ V →
        tsupport U ⊆ (site.chart o).symm '' tsupport χ →
        tsupport V ⊆ (site.chart o).symm '' tsupport χ →
        let W := registeredHarmonicMode U V sU
        W.realField = (fun x ↦ θ x • U x) ∧ W.imagField = (fun x ↦ θ x • V x) ∧
        ContMDiff IM 𝓘(ℝ,Y) ∞ W.imagField ∧
        tsupport W.realField ∪ tsupport W.imagField ⊆ tsupport θ := by
  apply registered_harmonic_cutoff_core site o θ window source cs
  intro z hz
  have nearby := (flat z hz).comp_tendsto ((site.chart o).continuousAt_symm (sub hz).2)
  filter_upwards [(op.inter (site.chart o).open_target).mem_nhds (sub hz),nearby] with y hy hit
  exact ⟨hy,hit⟩

#print axioms registered_source_image_subset
#print axioms registered_gate_image_subset
#print axioms registered_harmonic_mode_in_gate
#print axioms exists_registered_harmonic_inner_gate
#print axioms exists_registered_harmonic_cutoff_of_physical_gate


end RegisteredSharedGate

section RegisteredGateSupports
variable {Cell : Type*} [Fintype Cell] {baseSite : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
  {U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M} {i : Fin 3}
local notation "ModeVector" => CriticalEmbedding.E (criticalDim n)

/-- Only pure slots have raw amplitudes. The modes are the actual two
quadratures used by the next spectrum. -/
structure RegisteredGatedModes (G : RegisteredGridSpectrum baseSite U V Z i Cell)
    (θ : Cell → M → ℝ) (p : Fin G.count → QuarticModeField n M) where
  A : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 → M → ModeVector
  B : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 → M → ModeVector
  single : ∀ a (h : (mixedGridLabel G.labels a).support.card ≤ 1), (p a).realField = (fun x => θ (mixedGridCell G.labels a) x • A a h x) ∧
    (p a).imagField = (fun x => θ (mixedGridCell G.labels a) x • B a h x)
  mixed : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
    tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
      tsupport (G.partition (mixedGridCell G.labels a))

variable {G : RegisteredGridSpectrum baseSite U V Z i Cell} {θ : Cell → M → ℝ}
    {p : Fin G.count → QuarticModeField n M}

def RegisteredGatedModes.extra (d : RegisteredGatedModes G θ p) (c : Cell) : Set M :=
  {x | ∃ (a : Fin G.count) (h : (mixedGridLabel G.labels a).support.card ≤ 1),
    mixedGridCell G.labels a = c ∧ x ∈ tsupport (d.A a h) ∪ tsupport (d.B a h)}

theorem RegisteredGatedModes.in_room (d : RegisteredGatedModes G θ p)
    (body extra : Cell → Set M) (sub : ∀ c, tsupport (G.partition c) ⊆ body c)
    (keep : ∀ c, d.extra c ⊆ extra c) :
    ∀ a,
      let c := mixedGridCell G.labels a
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        body c ∪ (tsupport (θ c) ∩ extra c) := by
  have hold (g : M → ℝ) (f : M → ModeVector) :
      tsupport (fun x => g x • f x) ⊆ tsupport g ∩ tsupport f := by
    apply subset_inter
    · apply closure_mono
      exact fun x hx hz => hx (by simp [hz])
    · apply closure_mono
      exact fun x hx hz => hx (by simp [hz])
  intro a c x hit
  by_cases h : (mixedGridLabel G.labels a).support.card ≤ 1
  · rw [(d.single a h).1,(d.single a h).2] at hit
    rcases hit with re | im
    · have t := hold (θ c) (d.A a h) re
      exact Or.inr ⟨t.1,keep c ⟨a,h,rfl,Or.inl t.2⟩⟩
    · have t := hold (θ c) (d.B a h) im
      exact Or.inr ⟨t.1,keep c ⟨a,h,rfl,Or.inr t.2⟩⟩
  · exact Or.inl (sub c (d.mixed a (by omega) hit))

/-- Choose the union after both outputs have been fixed. The original
joint receipt then applies to the resulting room at both returns. -/
theorem registered_fourth_count_of_gated_modes (baseSite : Site) (U : Weight)
    (cover : MixedPrimaryCover baseSite U) (chart : Cell → L)
    (part : SmoothPartitionOfUnity Cell IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (baseSite.chart (chart c)).source)
    (body window : Cell → Set M) (sub : ∀ c, tsupport (part c) ⊆ body c)
    (θ : Cell → M → ℝ) (price : ℝ)
    (joint : ∀ extra : Cell → Set M,
      let room := fun c => body c ∪ (tsupport (θ c) ∩ extra c)
      (∀ c, room c ⊆ window c) ∧ ∀ c,
        let B := returnSourceRegion room window (returnSourceRegion room window (room c))
        ((U.occupiedModes B).card:ℝ) ≤ price ∧ ((U.occupiedLetters B).card:ℝ) ≤ price) :
    ∀ (v : Fin (RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).count → ℝ) (P : QuarticMeanField n M)
      (p : Fin (RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).count → QuarticModeField n M), RegisteredGatedModes (RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside) θ p →
      ∀ (w : Fin (RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).count → ℝ) (Q : QuarticMeanField n M)
        (q : Fin (RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).count → QuarticModeField n M), RegisteredGatedModes (RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside) θ q →
        ∀ (slots : Finset (Fin (RegisteredGridSpectrum.fourthPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).count)) (cells : Finset Cell),
          (∀ a ∈ slots, mixedGridCell (RegisteredGridSpectrum.fourthPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) ((RegisteredGridSpectrum.thirdPriceGrid baseSite U ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).pricedReturn v P p) cover ((RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).labels a ∈ cells) →
          slots.card ≤ cells.card * (1+2*⌊price⌋₊)^4 ∧
          (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^4 := by
  intro v P p d₂ w Q q d₃ slots cells used
  let G₂ := RegisteredGridSpectrum.secondPriceGrid baseSite U cover chart part inside
  let V := G₂.pricedReturn v P p
  let G₃ := RegisteredGridSpectrum.thirdPriceGrid baseSite U V cover (G₂.hasLetterOrder v P p) chart part inside
  let Z := G₃.pricedReturn w Q q
  let G₄ := RegisteredGridSpectrum.fourthPriceGrid baseSite U V Z cover (G₂.hasLetterOrder v P p) (G₃.hasLetterOrder w Q q) chart part inside
  let extra := fun c => d₂.extra c ∪ d₃.extra c
  let room := fun c => body c ∪ (tsupport (θ c) ∩ extra c)
  obtain ⟨fits,caps⟩ := joint extra
  have left := d₂.in_room body extra sub (fun _ => Set.subset_union_left)
  have right := d₃.in_room body extra sub (fun _ => Set.subset_union_right)
  exact RegisteredGridSpectrum.fourth_count_of_placed_returns baseSite U cover chart part inside
    room window window (fun c => (sub c).trans Set.subset_union_left) price (fun c => (caps c).1)
    v P p (fun a => (left a).trans (fits (mixedGridCell G₂.labels a)))
    w Q q (fun a => (right a).trans (fits (mixedGridCell G₃.labels a)))
    slots cells used

#print axioms RegisteredGatedModes.in_room
#print axioms registered_fourth_count_of_gated_modes
end RegisteredGateSupports

end RegisteredReturnedFields

section RegisteredHarmonicGrid
open Convergence.Smoothing Metric
variable [DecidableEq L]

/-- One cutoff per physical cell, independently of the number and ownership of
its harmonics. It is flat on a neighborhood of the entire closed partition
support. An empty cell buys no additional room. -/
theorem registered_harmonic_grid_gate (site : Site)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius) :
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x ∈ tsupport θ, body.Nonempty ∧ x ∈ (site.chart o).symm ''
        Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) ∧
      (∀ χ : M → ℝ, tsupport (fun x ↦ θ x * χ x) ⊆ tsupport θ ∩ tsupport χ) := by
  intro body
  obtain ⟨_,all⟩ := exists_registered_grid_gate_prices (n:=n) (M:=M) (L:=L) 0
  obtain ⟨θ,smooth,flat,placed,product,_⟩ := all site origins b o idx fits
  exact ⟨θ,smooth,flat,placed,product⟩

/-- The original mask supplies an anchor even when both endpoints are
in the added collar. In particular one return still costs a single leg. -/
theorem registered_harmonic_grid_leg (site : Site)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → X) (b : Pos) (o : L) (idx : Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius) :
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
    let window := (site.chart o).symm '' (nativeGridPaletteWindow site origins b o idx ∪
      Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b))
    body.Nonempty → ∀ p ∈ window, ∀ y ∈ window,
      RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y := by
  intro body window active p hp y hy
  obtain ⟨x,hx⟩ := active
  have anchor : x ∈ (site.chart o).symm ''
      physicalGridSourceBody site.atlas site.center site.scale origins b o idx := by
    rw [physicalGridSourceBody_inverse_image site origins b o idx]
    exact hx
  obtain ⟨source,member⟩ := registered_physical_source_point site carry origins b o idx anchor
  have live : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty := by
    obtain ⟨z,hz,_⟩ := anchor
    exact ⟨z,hz⟩
  let c := nativeGridCenter (origins o) b idx
  let r₀ := ((n:ℝ)+1)*(b:ℝ)
  have lower : Real.sqrt (n:ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n,?_⟩
    rcases Nat.eq_zero_or_pos n with zero|positive
    · simp [zero]
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast positive
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sub_nonneg.mpr one)]
  have bound : ∀ q ∈ window, q ∈ (site.chart o).source ∧ dist (site.chart o q) c ≤ r₀ := by
    rintro _ ⟨z,hz,rfl⟩
    have obs : z ∈ (site.chart o).target := by
      rcases hz with palette | ball
      · exact palette.1
      · exact nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
          (physicalGrid_closedBall_observed site origins b o idx live fits ball)
    refine ⟨(site.chart o).map_target obs,?_⟩
    rw [(site.chart o).right_inv obs]
    rcases hz with palette | ball
    · exact original_charged_palette_center_radius site origins b o idx palette
    · exact (Metric.mem_closedBall.mp ball).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right lower 1) b.property.le)
  have back : dist c (site.chart o p) ≤ r₀ := by
    rw [dist_comm]
    exact (bound p hp).2
  have diam (q : M) (hq : dist (site.chart o q) c ≤ r₀) :
      dist (site.chart o q) (site.chart o p) ≤ (2*((n:ℝ)+1))*(b:ℝ) :=
    (dist_triangle _ c _).trans ((add_le_add hq back).trans (by unfold r₀; exact le_of_eq (by ring)))
  exact Or.inr ⟨o,x,source,(bound y hy).1,(bound p hp).1,
    diam x (original_charged_palette_center_radius site origins b o idx member),diam y (bound y hy).2⟩

/-- Take any collection of harmonic rooms, already unioned by cut. Intersect
it with the support of the shared grid cutoff, and adjoin the original
partition support. Even when this larger set is used for the source as well
as both returns, the same receipt bounds both counts. -/
theorem ReachedGaussianPartition.registered_harmonic_return_prices_with_chart (N : ℕ)
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    {U : Weight} {price : ℝ} {J : Type*} :
    let C := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ (B : Set M) (center : L → X),
      (∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) p) ≤
          (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) →
      ∃ K : ℕ, (K:ℝ) ≤ price ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K) →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    ∃ fee : ℝ≥0, ∀ (origins : L → X) (chart : J → L) (cell : J → Fin n → ℤ),
    let body := fun j => tsupport (physicalGridMask site.atlas site.center site.scale
      origins b (chart j) (cell j))
    ∃ θ : J → M → ℝ, (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ j)) ∧
      (∀ j, ∀ x ∈ body j, θ j =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ j (χ : M → ℝ), tsupport (fun x ↦ θ j x * χ x) ⊆ tsupport (θ j) ∩ tsupport χ) ∧
      (∀ j,
        let e := site.chart (chart j)
        ForcingJet N b e.target e.target (θ j ∘ (e.symm : X → M)) fee) ∧
      (∀ j, tsupport (θ j) ⊆ (site.chart (chart j)).source) ∧
      (∀ j, let e := site.chart (chart j)
            ((body j).Nonempty → ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (nativeGridCenter (origins (chart j)) b (cell j)) (materialGridRadius n b) ∧
        tsupport η ⊆ e.target ∧
        (∀ z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b (chart j) (cell j),
          η =ᶠ[𝓝 z] fun _ ↦ 1) ∧ θ j = e.source.indicator (η ∘ (e : M → X)))) ∧
      ∀ extra : J → Set M,
        let room := fun j => body j ∪ (tsupport (θ j) ∩ extra j)
        let window := fun j => (site.chart (chart j)).symm ''
          (nativeGridPaletteWindow site origins b (chart j) (cell j) ∪
           Metric.closedBall (nativeGridCenter (origins (chart j)) b (cell j)) (materialGridRadius n b))
        (∀ j, room j ⊆ window j) ∧
        ∀ j : J,
          let B := returnSourceRegion room window (returnSourceRegion room window (room j))
          ((U.occupiedModes B).card:ℝ) ≤ price ∧ ((U.occupiedLetters B).card:ℝ) ≤ price := by
  intro C b receipt carry
  obtain ⟨fee,all⟩ := exists_registered_grid_gate_chart_prices (n:=n) (M:=M) (L:=L) N
  refine ⟨fee,?_⟩
  intro origins chart cell body
  have fits : 2*materialGridRadius n b ≤ site.atlas.radius := paid.2.2.2.1
  choose θ model smooth flat placed product derivatives using
    fun j : J ↦ all site origins b (chart j) (cell j) fits
  have live : ∀ j, tsupport (θ j) ⊆ (site.chart (chart j)).source :=
    fun j ↦ registered_grid_gate_source site origins b (chart j) (cell j) fits (θ j) (placed j)
  refine ⟨θ,smooth,flat,product,derivatives,live,model,?_⟩
  intro extra room window
  have contained : ∀ j, ∀ p ∈ room j, (body j).Nonempty ∧ p ∈ window j := by
    intro j p hp
    rcases hp with orig | added
    · have image : p ∈ (site.chart (chart j)).symm ''
          physicalGridSourceBody site.atlas site.center site.scale origins b (chart j) (cell j) := by
        rw [physicalGridSourceBody_inverse_image site origins b (chart j) (cell j)]
        exact orig
      refine ⟨⟨p,orig⟩,?_⟩
      obtain ⟨z,hz,rfl⟩ := image
      exact ⟨z,Or.inl ((nativeGridPaletteWindow_spec site origins b (chart j) (cell j)).2.2 hz),rfl⟩
    · obtain ⟨live,z,hz,rfl⟩ := placed j p added.1
      exact ⟨live,z,Or.inr hz,rfl⟩
  have sub : ∀ j, room j ⊆ window j := fun j p hp ↦ (contained j p hp).2
  have leg : ∀ j, ∀ p ∈ room j, ∀ y ∈ window j,
      RegisteredMeshLeg site ((2*((n:ℝ)+1))*(b:ℝ)) p y := by
    intro j p hp
    obtain ⟨active,mem⟩ := contained j p hp
    exact registered_harmonic_grid_leg site carry origins b (chart j) (cell j) fits active p mem
  refine ⟨sub,?_⟩
  exact E₀.registered_two_return_prices (U:=U) (price:=price) (J:=J) R P paid w bumps hw wide fine step spacing receipt
    room window window (fun j p hp y hy => leg j p hp y (sub j hy)) leg leg

#print axioms registered_harmonic_grid_gate
#print axioms registered_harmonic_grid_leg
#print axioms ReachedGaussianPartition.registered_harmonic_return_prices_with_chart

theorem ReachedGaussianPartition.registered_harmonic_return_prices_with_jets (N : ℕ)
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    {U : Weight} {price : ℝ} {J : Type*} :
    let C := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ (B : Set M) (center : L → X),
      (∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) p) ≤
          (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) →
      ∃ K : ℕ, (K:ℝ) ≤ price ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K) →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    ∃ fee : ℝ≥0, ∀ (origins : L → X) (chart : J → L) (cell : J → Fin n → ℤ),
    let body := fun j => tsupport (physicalGridMask site.atlas site.center site.scale
      origins b (chart j) (cell j))
    ∃ θ : J → M → ℝ, (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ j)) ∧
      (∀ j, ∀ x ∈ body j, θ j =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ j (χ : M → ℝ), tsupport (fun x ↦ θ j x * χ x) ⊆ tsupport (θ j) ∩ tsupport χ) ∧
      (∀ j,
        let e := site.chart (chart j)
        ForcingJet N b e.target e.target (θ j ∘ (e.symm : X → M)) fee) ∧
      ∀ extra : J → Set M,
        let room := fun j => body j ∪ (tsupport (θ j) ∩ extra j)
        let window := fun j => (site.chart (chart j)).symm ''
          (nativeGridPaletteWindow site origins b (chart j) (cell j) ∪
           Metric.closedBall (nativeGridCenter (origins (chart j)) b (cell j)) (materialGridRadius n b))
        (∀ j, room j ⊆ window j) ∧
        ∀ j : J,
          let B := returnSourceRegion room window (returnSourceRegion room window (room j))
          ((U.occupiedModes B).card:ℝ) ≤ price ∧ ((U.occupiedLetters B).card:ℝ) ≤ price := by
  intro C b receipt carry
  obtain ⟨fee,build⟩ := E₀.registered_harmonic_return_prices_with_chart (J:=J) (U:=U) (price:=price)
    R N P paid w bumps hw wide fine step spacing receipt carry
  refine ⟨fee,?_⟩
  intro origins chart cell body
  obtain ⟨θ,smooth,flat,prod,derivatives,_,_,returns⟩ := build origins chart cell
  exact ⟨θ,smooth,flat,prod,derivatives,returns⟩

#print axioms ReachedGaussianPartition.registered_harmonic_return_prices_with_jets

theorem ReachedGaussianPartition.registered_harmonic_return_prices
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      P spectral detPrice site.amplitude site.positive)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hw : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (wide : ∀ i : ↥E₀.labels, 16*(w:ℝ) ≤ E₀.width i.val)
    (fine : site.exponent = blockExponent stage + 2*P.β)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    {U : Weight} {price : ℝ} {J : Type*} :
    let C := 3 * registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (∀ (B : Set M) (center : L → X),
      (∀ i : ↥E₀.labels, ∀ p ∈ B, p ∈ tsupport (E₀.amplitude R i) →
        dist (center (owner i.val)) (site.chart (owner i.val) p) ≤
          (step:ℝ)*((C:ℝ)*site.amplitude^(-(P.β+P.β)))) →
      ∃ K : ℕ, (K:ℝ) ≤ price ∧
        (U.occupiedModes B).card ≤ K ∧ (U.occupiedLetters B).card ≤ K) →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    ∀ (origins : L → X) (chart : J → L) (cell : J → Fin n → ℤ),
    let body := fun j => tsupport (physicalGridMask site.atlas site.center site.scale
      origins b (chart j) (cell j))
    ∃ θ : J → M → ℝ, (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ j)) ∧
      (∀ j, ∀ x ∈ body j, θ j =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ j (χ : M → ℝ), tsupport (fun x ↦ θ j x * χ x) ⊆ tsupport (θ j) ∩ tsupport χ) ∧
      ∀ extra : J → Set M,
        let room := fun j => body j ∪ (tsupport (θ j) ∩ extra j)
        let window := fun j => (site.chart (chart j)).symm ''
          (nativeGridPaletteWindow site origins b (chart j) (cell j) ∪
           Metric.closedBall (nativeGridCenter (origins (chart j)) b (cell j)) (materialGridRadius n b))
        (∀ j, room j ⊆ window j) ∧
        ∀ j : J,
          let B := returnSourceRegion room window (returnSourceRegion room window (room j))
          ((U.occupiedModes B).card:ℝ) ≤ price ∧ ((U.occupiedLetters B).card:ℝ) ≤ price := by
  intro C b receipt carry origins chart cell body
  obtain ⟨_,build⟩ := E₀.registered_harmonic_return_prices_with_jets (J:=J) (U:=U) (price:=price)
    R 0 P paid w bumps hw wide fine step spacing receipt carry
  obtain ⟨θ,smooth,flat,prod,_,returns⟩ := build origins chart cell
  exact ⟨θ,smooth,flat,prod,returns⟩

#print axioms ReachedGaussianPartition.registered_harmonic_return_prices

set_option maxHeartbeats 6400000
set_option maxRecDepth 10000

/-- A compact scalar carried by the grid chart, extended by zero in
the owner's coordinates. All derivatives use the same chart change. -/
private theorem registered_owner_scalar
    (e u : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (hu : u ∈ maximalAtlas IM ∞ M)
    (f : M → ℝ) (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f)
    (Z : Set X) (origin : ∀ x ∈ tsupport f, x ∈ e.source ∧ e x ∈ Z)
    (inside : tsupport f ⊆ u.source)
    {N : ℕ} {b : Pos} (small : (b:ℝ) ≤ 1) {C T : ℝ} (one : 1 ≤ T)
    (jet : ForcingJet N b e.target Z (f ∘ (e.symm : X → M)) C)
    (tr : ∀ z ∈ u.target, u.symm z ∈ tsupport f → ∀ k, 1 ≤ k → k ≤ N →
      ‖iteratedFDeriv ℝ k ((e : M → X) ∘ (u.symm : X → M)) z‖ ≤ T^k) :
    let F := u.target.indicator (f ∘ (u.symm : X → M))
    tsupport F ⊆ u '' tsupport f ∧ HasCompactSupport F ∧
      (∀ z ∈ u.target, F =ᶠ[𝓝 z] f ∘ (u.symm : X → M)) ∧
      ForcingJet N b univ univ F (((N.factorial:ℝ)*T^N)*C) := by
  classical
  intro F
  have compact : IsCompact (u '' tsupport f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn (u.continuousOn.mono inside)
  have germ (z : X) (hz : z ∈ u.target) : F =ᶠ[𝓝 z] f ∘ (u.symm : X → M) := by
    filter_upwards [u.open_target.mem_nhds hz] with y hy
    exact Set.indicator_of_mem hy _
  have sub : tsupport F ⊆ u '' tsupport f := by
    refine closure_minimal ?_ compact.isClosed
    intro z hz
    by_cases hit : z ∈ u.target
    · refine ⟨u.symm z,subset_tsupport f ?_,u.right_inv hit⟩
      change f (u.symm z) ≠ 0
      exact fun zero => hz ((germ z hit).eq_of_nhds.trans zero)
    exact (hz (Set.indicator_of_notMem hit _)).elim
  have visit {z : X} (hz : z ∈ tsupport F) : z ∈ u.target ∧ u.symm z ∈ tsupport f := by
    obtain ⟨x,hx,rfl⟩ := sub hz
    exact ⟨u.map_source (inside hx),by rwa [u.left_inv (inside hx)]⟩
  have reg : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases live : z ∈ tsupport F
    · have target := (visit live).1
      exact ((smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas hu target)).contDiffAt).congr_of_eventuallyEq
        (germ z target)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp live)
  have nn := jet.budget.2.1
  have tn : 0 ≤ T := zero_le_one.trans one
  have paid : 0 ≤ ((N.factorial:ℝ)*T^N)*C := by positivity
  refine ⟨sub,compact.of_isClosed_subset (isClosed_tsupport _) sub,germ,
    reg.contDiffOn,reg.contDiffOn.of_le (by simp),paid,?_⟩
  intro k hk z _
  by_cases live : z ∈ tsupport F
  swap
  · have dead : F =ᶠ[𝓝 z] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp live
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact paid
  obtain ⟨target,hx⟩ := visit live
  obtain ⟨atE,inZ⟩ := origin _ hx
  let R := (e : M → X) ∘ (u.symm : X → M)
  let O := u.target ∩ (u.symm : X → M) ⁻¹' e.source
  have op : IsOpen O := u.isOpen_inter_preimage_symm e.open_source
  have here : z ∈ O := ⟨target,atE⟩
  have maps : MapsTo R O e.target := fun _ h => e.map_source h.2
  have same : F =ᶠ[𝓝 z] (f ∘ (e.symm : X → M)) ∘ R := by
    filter_upwards [op.mem_nhds here,germ z target] with y hy equal
    exact equal.trans (by simp only [Function.comp_apply,R,e.left_inv hy.2])
  have bp : 0 < (b:ℝ)^k := pow_pos b.2 k
  have outer (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDerivWithin ℝ j (f ∘ (e.symm : X → M)) e.target (R z)‖ ≤ C/(b:ℝ)^k := by
    rw [iteratedFDerivWithin_of_isOpen j e.open_target (maps here)]
    apply (le_div_iff₀ bp).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one b.2.le small hj) (norm_nonneg _)).trans
      (jet.budget.2.2 j (hj.trans hk) (R z) inZ)
  have bound := norm_iteratedFDerivWithin_comp_le (n:=k) (s:=O) (t:=e.target)
    jet.smooth (maximalTransition_contDiffOn he hu) (by simp) e.open_target.uniqueDiffOn op.uniqueDiffOn
    maps here (C:=C/(b:ℝ)^k) («D»:=T) outer (fun j h1 hj => by
      rw [iteratedFDerivWithin_of_isOpen j op here]
      exact tr z target hx j h1 (hj.trans hk))
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds,← iteratedFDerivWithin_of_isOpen k op here]
  calc
    _ ≤ (b:ℝ)^k * ((k.factorial:ℝ) * (C/(b:ℝ)^k) * T^k) :=
      mul_le_mul_of_nonneg_left bound bp.le
    _ = ((k.factorial:ℝ)*T^k)*C := by field_simp [bp.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (by exact_mod_cast Nat.factorial_le hk) (pow_le_pow_right₀ one hk)
        (pow_nonneg tn _) (by positivity)) nn

/-- A contact with a single letter moves the whole open grid ball
into that letter's half-buffered room, even when the two charts differ. -/
theorem ReachedGaussianPartition.registered_owner_grid_window
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {spectral detPrice : Pos}
    (paid : OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive)
    (carry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
    (origins : L → X) (o : L) (idx : Fin n → ℤ) (i : ↥E₀.labels)
    (wide : 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ E₀.width i.val) :
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let e := site.chart o
    let a := owner i.val
    let u := site.chart a
    let W := e.symm '' ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx
    (tsupport mask ∩ tsupport (E₀.amplitude R i)).Nonempty →
    W ⊆ site.window a ∧ W ⊆ u.source ∧
    u '' W ⊆ closedBall (R i.val).center (E₀.width i.val) ∧
    u '' W ⊆ (R i.val).packet.window ∩ u.target := by
  intro b e a u W mask contact
  obtain ⟨p,hp,hm⟩ := contact
  rw [((E₀.amplitude_data R).1 i).2.2.1] at hm
  have initial := E₀.subordinate i hm
  have start : p ∈ u.source := initial.1
  have «near» : dist (u p) (R i.val).center < E₀.width i.val/2 := mem_ball.mp initial.2
  have inRoom (x : M) (hx : x ∈ u.source)
      (d : dist (u x) (R i.val).center ≤ E₀.width i.val) : x ∈ site.window a := by
    have seen := (E₀.buffer i.val).2 (mem_closedBall.mpr d)
    have win := (interior_subset ((R i.val).source (subset_closure seen.1))).2
    change u.symm (u x) ∈ site.window a at win
    rwa [u.left_inv hx] at win
  have pos := (E₀.buffer i.val).1
  have win := inRoom p start (by linarith only [«near»,pos])
  have body : tsupport mask ⊆ W := by
    unfold mask
    rw [← physicalGridSourceBody_inverse_image site origins b o idx]
    exact image_mono (physicalGridSourceBody_ball site origins b o idx)
  let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
  let A := cmp.choose_spec.2.choose
  let rad := (2*((n:ℝ)+1))*(b:ℝ)
  have nn : 0 ≤ A := zero_le_one.trans cmp.choose_spec.2.choose_spec.1
  have small {t : ℝ} (ht : t ≤ rad) : (site.scale:ℝ)*t ≤ cmp.choose :=
    (mul_le_mul_of_nonneg_left ht site.scale.2.le).trans
      ((mul_le_of_le_one_left (show 0 ≤ rad by have hb := b.2; unfold rad; positivity) site.smallScale).trans paid.2.1)
  have held (y : M) (hy : y ∈ W) :
      y ∈ u.source ∧ dist (u y) (R i.val).center ≤ E₀.width i.val := by
    have leg : RegisteredMeshLeg site rad p y :=
      registered_harmonic_grid_leg site carry origins b o idx paid.2.2.2.1 ⟨p,hp⟩ p
        ((image_mono (ball_subset_closedBall.trans subset_union_right)) (body hp)) y
        ((image_mono (ball_subset_closedBall.trans subset_union_right)) hy)
    rcases leg with rfl | ⟨q,x,hx,ys,ps,dx,dy⟩
    · exact ⟨start,by linarith only [«near»,pos]⟩
    obtain ⟨visible,shift⟩ := cmp.choose_spec.2.choose_spec.2 site.center site.scale
      q a p x y win hx ys ps (small dx) (small dy)
    have cost : A*rad ≤ 4*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128) :=
      paid.2.2.1
    have bound : dist (u y) (u p) ≤ 4*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128) :=
      shift.trans ((mul_le_mul_of_nonneg_left dy nn).trans cost)
    exact ⟨visible,(dist_triangle _ (u p) _).trans (by linarith only [«near»,bound,wide,pos])⟩
  refine ⟨fun y hy => inRoom y (held y hy).1 (held y hy).2, fun y hy => (held y hy).1,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact mem_closedBall.mpr (held y hy).2
  · rintro _ ⟨y,hy,rfl⟩
    have seen := (E₀.buffer i.val).2 (mem_closedBall.mpr (held y hy).2)
    exact ⟨(R i.val).subset seen.1,seen.2⟩

/-- One physical gate per grid cell, before choosing any letter. Both
the true grid mask and the gate extend smoothly by zero through every
contacting owner chart. The single atlas price is independent of the
cell, owner, harmonic band and number of letters. -/
theorem ReachedGaussianPartition.exists_registered_owner_grid_price (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    ∀ (origins : L → X) (o : L) (idx : Fin n → ℤ),
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let e := site.chart o
    let B := ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    let W := e.symm '' B
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧ (∀ x ∈ tsupport mask, θ =ᶠ[𝓝 x] fun _ => 1) ∧
    ∀ i : ↥E₀.labels, 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ E₀.width i.val →
    (tsupport mask ∩ tsupport (E₀.amplitude R i)).Nonempty →
    let u := site.chart (owner i.val)
    let O := u '' W
    let F := u.target.indicator (mask ∘ (u.symm : X → M))
    let χ := u.target.indicator (θ ∘ (u.symm : X → M))
    IsOpen O ∧ O ⊆ closedBall (R i.val).center (E₀.width i.val) ∧
    O ⊆ (R i.val).packet.window ∩ u.target ∧ u.symm '' O ⊆ W ∧
    tsupport F ⊆ u '' tsupport mask ∧ tsupport F ⊆ O ∧ tsupport χ ⊆ O ∧
    HasCompactSupport F ∧ HasCompactSupport χ ∧
    (∀ z ∈ u.target, F =ᶠ[𝓝 z] mask ∘ (u.symm : X → M) ∧ χ =ᶠ[𝓝 z] θ ∘ (u.symm : X → M)) ∧
    (∀ z ∈ u '' tsupport mask, χ =ᶠ[𝓝 z] fun _ => 1) ∧
    (fun z => χ z * F z) = F ∧
    ForcingJet N b univ univ F C ∧ ForcingJet N b univ univ χ C ∧
    ∀ («D» : ℝ) (f : X → ℝ), ForcingJet N b O O f «D» →
      ForcingJet N b O O (fun z => χ z * f z) ((2:ℝ)^N*C*«D») := by
  classical
  let cores := fun i => site.atlas.observationBody i ∪ site.window i
  have compact (i : L) : IsCompact (cores i) :=
    (site.atlas.compact_observationBody i).union (site.closed i).isCompact
  have inside (i : L) : cores i ⊆ (site.atlas.chart i).source :=
    union_subset (site.atlas.observationBody_subset_source i) (site.inside i)
  obtain ⟨T,one,tr⟩ := compact_material_native_transition_price site.atlas.chart
    site.atlas.smoothChart cores compact inside N
  obtain ⟨A,gate⟩ := exists_registered_grid_gate_chart_prices (n:=n) (M:=M) (L:=L) N
  obtain ⟨«D»,native⟩ := exists_physicalGridMask_prices site.atlas N
  let K := max (A:ℝ) («D»:ℝ)
  have nonneg : 0 ≤ K := A.2.trans (le_max_left _ _)
  have tn : 0 ≤ T := zero_le_one.trans one
  refine ⟨((N.factorial:ℝ)*T^N)*K,by positivity,?_⟩
  intro stage par spectral detPrice paid carry origins o idx b e B W mask
  have fits : 2*materialGridRadius n b ≤ site.atlas.radius := paid.2.2.2.1
  obtain ⟨θ,profile,sθ,flat,_,_,jet⟩ := gate site origins b o idx fits
  refine ⟨θ,sθ,flat,?_⟩
  intro i wide contact u O F χ
  obtain ⟨win,src,closed,subset⟩ :=
    E₀.registered_owner_grid_window R par paid carry origins o idx i wide contact
  obtain ⟨p,hp,_⟩ := contact
  have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty :=
    ⟨e p,p,hp,rfl⟩
  have obs : B ⊆ site.obs o := ball_subset_closedBall.trans
    (physicalGrid_closedBall_observed site origins b o idx active fits)
  have visible : site.obs o ⊆ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have target : B ⊆ e.target := obs.trans visible
  have openW : IsOpen W := e.symm.isOpen_image_of_subset_source isOpen_ball target
  have openO : IsOpen O := u.isOpen_image_of_subset_source openW src
  have back : u.symm '' O ⊆ W := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [u.left_inv (src hx)]
  have body : tsupport mask ⊆ W := by
    unfold mask
    rw [← physicalGridSourceBody_inverse_image site origins b o idx]
    exact image_mono (physicalGridSourceBody_ball site origins b o idx)
  have placed : tsupport θ ⊆ W := by
    obtain ⟨η,_,cc,held,atE,_,eq⟩ := profile ⟨p,hp⟩
    have ck : IsCompact (e.symm '' tsupport η) := (show IsCompact (tsupport η) from cc).image_of_continuousOn
      (e.symm.continuousOn.mono atE)
    refine Subset.trans (closure_minimal ?_ ck.isClosed) (image_mono held)
    intro x hx
    by_cases hit : x ∈ e.source
    · refine ⟨e x,subset_tsupport η ?_,e.left_inv hit⟩
      change η (e x) ≠ 0
      change θ x ≠ 0 at hx
      rwa [eq,Set.indicator_of_mem hit,Function.comp_apply] at hx
    exact (hx ((congrFun eq x).trans (Set.indicator_of_notMem hit _))).elim
  have origin (x : M) (hx : x ∈ W) :
      x ∈ e.source ∧ e x ∈ site.obs o ∧ x ∈ site.atlas.observationBody o := by
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨e.map_target (target hz),by rw [e.right_inv (target hz)]; exact obs hz,?_⟩
    have raw : z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff o) (site.center o) site.scale) := obs hz
    rw [nativeOuterCutoff_tsupport] at raw
    exact ⟨_,raw,rfl⟩
  have maximal (l : L) : site.chart l ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart l) _ _
  have buy (f : M → ℝ) (sf : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f) (hf : tsupport f ⊆ W)
      (bill : ForcingJet N b e.target (site.obs o) (f ∘ (e.symm : X → M)) K) :=
    registered_owner_scalar e u (maximal o) (maximal (owner i.val)) f sf (site.obs o)
      (fun x hx => ⟨(origin x (hf hx)).1,(origin x (hf hx)).2.1⟩) (hf.trans src)
      paid.1 one bill (fun z hz hz' k h1 hk =>
        tr o (owner i.val) (site.center o) (site.center (owner i.val)) site.scale site.smallScale
          k h1 hk z hz ⟨Or.inl (origin _ (hf hz')).2.2,Or.inr (win (hf hz'))⟩)
  have maskJet : ForcingJet N b e.target (site.obs o) (mask ∘ (e.symm : X → M)) «D» := by
    simpa only [div_self b.2.ne',max_self,one_pow,one_mul] using
      native site.center site.scale site.smallScale origins b paid.1 b o idx e.target (site.obs o)
        e.open_target (Subset.refl _) visible (Subset.refl _)
  have gateJet : ForcingJet N b e.target (site.obs o) (θ ∘ (e.symm : X → M)) A :=
    ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,fun k hk z hz => jet.budget.2.2 k hk z (visible hz)⟩
  obtain ⟨suppF,ccF,gF,jF⟩ := buy mask (physicalGridMask_smooth site.atlas site.center site.scale origins b o idx)
    body (maskJet.increase (le_max_right _ _))
  obtain ⟨suppχ,ccχ,gχ,jχ⟩ := buy θ sθ placed (gateJet.increase (le_max_left _ _))
  have plateau (z : X) (hz : z ∈ u '' tsupport mask) : χ =ᶠ[𝓝 z] fun _ => 1 := by
    obtain ⟨x,hx,rfl⟩ := hz
    have here := src (body hx)
    have seen := u.map_source here
    have member : u.symm (u x) ∈ tsupport mask := by rwa [u.left_inv here]
    exact (gχ _ seen).trans ((flat _ member).comp_tendsto (u.symm.continuousAt seen))
  refine ⟨openO,closed,subset,back,suppF,suppF.trans (image_mono body),suppχ.trans (image_mono placed),
    ccF,ccχ,fun z hz => ⟨gF z hz,gχ z hz⟩,plateau,?_,jF,jχ,?_⟩
  · funext z
    by_cases live : z ∈ tsupport F
    · have oneχ : χ z = 1 := (plateau z (suppF live)).eq_of_nhds
      simp only [oneχ,one_mul]
    simp only [image_eq_zero_of_notMem_tsupport live,mul_zero]
  intro price f hf
  have localJet : ForcingJet N b O O χ (((N.factorial:ℝ)*T^N)*K) := by
    simpa only [div_self b.2.ne',max_self,one_pow,one_mul] using
      jχ.change_width (v:=b) (le_refl N) (subset_univ O) (subset_univ O)
  exact ForcingJet.product openO (Subset.refl O) localJet hf

#print axioms ReachedGaussianPartition.registered_owner_grid_window
#print axioms ReachedGaussianPartition.exists_registered_owner_grid_price

/-- This price sees only the fixed atlas and observation windows,
together with the requested derivative order. -/
noncomputable def registeredOldCellJetPrice (atlas : BufferedScalarAtlas L n M)
    (geometry : MixedPriceGeometry atlas) (N : ℕ) : ℝ :=
  let cores := fun i => atlas.observationBody i ∪ geometry.window i
  let compact : ∀ i, IsCompact (cores i) := fun i =>
    (atlas.compact_observationBody i).union (geometry.closed i).isCompact
  let inside : ∀ i, cores i ⊆ (atlas.chart i).source := fun i =>
    union_subset (atlas.observationBody_subset_source i) (geometry.inside i)
  let T := (compact_material_native_transition_price atlas.chart
    atlas.smoothChart cores compact inside N).choose
  let A := (exists_registered_grid_gate_chart_prices (n:=n) (M:=M) (L:=L) N).choose
  let «D» := (exists_physicalGridMask_prices atlas N).choose
  ((N.factorial:ℝ)*T^N)*max (A:ℝ) («D»:ℝ)

#print axioms registeredOldCellJetPrice

/-- The original cutoff with its precomputed jet price exposed. -/
theorem ReachedGaussianPartition.exists_registered_owner_grid_price_fixed (N : ℕ) :
    ∃ C : ℝ, C = registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N ∧
    0 ≤ C ∧
    ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {spectral detPrice : Pos},
    OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩
      par spectral detPrice site.amplitude site.positive →
    (∀ o, tsupport (site.atlas.part o) ⊆ site.window o) →
    ∀ (origins : L → X) (o : L) (idx : Fin n → ℤ),
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let e := site.chart o
    let B := ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    let W := e.symm '' B
    let mask := physicalGridMask site.atlas site.center site.scale origins b o idx
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧ (∀ x ∈ tsupport mask, θ =ᶠ[𝓝 x] fun _ => 1) ∧
    ∀ i : ↥E₀.labels, 16*(33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
      ≤ E₀.width i.val →
    (tsupport mask ∩ tsupport (E₀.amplitude R i)).Nonempty →
    let u := site.chart (owner i.val)
    let O := u '' W
    let F := u.target.indicator (mask ∘ (u.symm : X → M))
    let χ := u.target.indicator (θ ∘ (u.symm : X → M))
    IsOpen O ∧ O ⊆ closedBall (R i.val).center (E₀.width i.val) ∧
    O ⊆ (R i.val).packet.window ∩ u.target ∧ u.symm '' O ⊆ W ∧
    tsupport F ⊆ u '' tsupport mask ∧ tsupport F ⊆ O ∧ tsupport χ ⊆ O ∧
    HasCompactSupport F ∧ HasCompactSupport χ ∧
    (∀ z ∈ u.target, F =ᶠ[𝓝 z] mask ∘ (u.symm : X → M) ∧ χ =ᶠ[𝓝 z] θ ∘ (u.symm : X → M)) ∧
    (∀ z ∈ u '' tsupport mask, χ =ᶠ[𝓝 z] fun _ => 1) ∧
    (fun z => χ z * F z) = F ∧
    ForcingJet N b univ univ F C ∧ ForcingJet N b univ univ χ C ∧
    ∀ («D» : ℝ) (f : X → ℝ), ForcingJet N b O O f «D» →
      ForcingJet N b O O (fun z => χ z * f z) ((2:ℝ)^N*C*«D») := by
  classical
  let cores := fun i => site.atlas.observationBody i ∪ site.window i
  have compact (i : L) : IsCompact (cores i) :=
    (site.atlas.compact_observationBody i).union (site.closed i).isCompact
  have inside (i : L) : cores i ⊆ (site.atlas.chart i).source :=
    union_subset (site.atlas.observationBody_subset_source i) (site.inside i)
  let estimate := compact_material_native_transition_price site.atlas.chart
    site.atlas.smoothChart cores compact inside N
  let T := estimate.choose
  have one : 1 ≤ T := estimate.choose_spec.1
  have tr := estimate.choose_spec.2
  let gates := exists_registered_grid_gate_chart_prices (n:=n) (M:=M) (L:=L) N
  let A := gates.choose
  have gate := gates.choose_spec
  let masks := exists_physicalGridMask_prices site.atlas N
  let «D» := masks.choose
  have native := masks.choose_spec
  let K := max (A:ℝ) («D»:ℝ)
  have nonneg : 0 ≤ K := A.2.trans (le_max_left _ _)
  have tn : 0 ≤ T := zero_le_one.trans one
  refine ⟨((N.factorial:ℝ)*T^N)*K,rfl,by positivity,?_⟩
  intro stage par spectral detPrice paid carry origins o idx b e B W mask
  have fits : 2*materialGridRadius n b ≤ site.atlas.radius := paid.2.2.2.1
  obtain ⟨θ,profile,sθ,flat,_,_,jet⟩ := gate site origins b o idx fits
  refine ⟨θ,sθ,flat,?_⟩
  intro i wide contact u O F χ
  obtain ⟨win,src,closed,subset⟩ :=
    E₀.registered_owner_grid_window R par paid carry origins o idx i wide contact
  obtain ⟨p,hp,_⟩ := contact
  have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty :=
    ⟨e p,p,hp,rfl⟩
  have obs : B ⊆ site.obs o := ball_subset_closedBall.trans
    (physicalGrid_closedBall_observed site origins b o idx active fits)
  have visible : site.obs o ⊆ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have target : B ⊆ e.target := obs.trans visible
  have openW : IsOpen W := e.symm.isOpen_image_of_subset_source isOpen_ball target
  have openO : IsOpen O := u.isOpen_image_of_subset_source openW src
  have back : u.symm '' O ⊆ W := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [u.left_inv (src hx)]
  have body : tsupport mask ⊆ W := by
    unfold mask
    rw [← physicalGridSourceBody_inverse_image site origins b o idx]
    exact image_mono (physicalGridSourceBody_ball site origins b o idx)
  have placed : tsupport θ ⊆ W := by
    obtain ⟨η,_,cc,held,atE,_,eq⟩ := profile ⟨p,hp⟩
    have ck : IsCompact (e.symm '' tsupport η) := (show IsCompact (tsupport η) from cc).image_of_continuousOn
      (e.symm.continuousOn.mono atE)
    refine Subset.trans (closure_minimal ?_ ck.isClosed) (image_mono held)
    intro x hx
    by_cases hit : x ∈ e.source
    · refine ⟨e x,subset_tsupport η ?_,e.left_inv hit⟩
      change η (e x) ≠ 0
      change θ x ≠ 0 at hx
      rwa [eq,Set.indicator_of_mem hit,Function.comp_apply] at hx
    exact (hx ((congrFun eq x).trans (Set.indicator_of_notMem hit _))).elim
  have origin (x : M) (hx : x ∈ W) :
      x ∈ e.source ∧ e x ∈ site.obs o ∧ x ∈ site.atlas.observationBody o := by
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨e.map_target (target hz),by rw [e.right_inv (target hz)]; exact obs hz,?_⟩
    have raw : z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff o) (site.center o) site.scale) := obs hz
    rw [nativeOuterCutoff_tsupport] at raw
    exact ⟨_,raw,rfl⟩
  have maximal (l : L) : site.chart l ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart l) _ _
  have buy (f : M → ℝ) (sf : ContMDiff IM 𝓘(ℝ,ℝ) ∞ f) (hf : tsupport f ⊆ W)
      (bill : ForcingJet N b e.target (site.obs o) (f ∘ (e.symm : X → M)) K) :=
    registered_owner_scalar e u (maximal o) (maximal (owner i.val)) f sf (site.obs o)
      (fun x hx => ⟨(origin x (hf hx)).1,(origin x (hf hx)).2.1⟩) (hf.trans src)
      paid.1 one bill (fun z hz hz' k h1 hk =>
        tr o (owner i.val) (site.center o) (site.center (owner i.val)) site.scale site.smallScale
          k h1 hk z hz ⟨Or.inl (origin _ (hf hz')).2.2,Or.inr (win (hf hz'))⟩)
  have maskJet : ForcingJet N b e.target (site.obs o) (mask ∘ (e.symm : X → M)) «D» := by
    simpa only [div_self b.2.ne',max_self,one_pow,one_mul] using
      native site.center site.scale site.smallScale origins b paid.1 b o idx e.target (site.obs o)
        e.open_target (Subset.refl _) visible (Subset.refl _)
  have gateJet : ForcingJet N b e.target (site.obs o) (θ ∘ (e.symm : X → M)) A :=
    ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,fun k hk z hz => jet.budget.2.2 k hk z (visible hz)⟩
  obtain ⟨suppF,ccF,gF,jF⟩ := buy mask (physicalGridMask_smooth site.atlas site.center site.scale origins b o idx)
    body (maskJet.increase (le_max_right _ _))
  obtain ⟨suppχ,ccχ,gχ,jχ⟩ := buy θ sθ placed (gateJet.increase (le_max_left _ _))
  have plateau (z : X) (hz : z ∈ u '' tsupport mask) : χ =ᶠ[𝓝 z] fun _ => 1 := by
    obtain ⟨x,hx,rfl⟩ := hz
    have here := src (body hx)
    have seen := u.map_source here
    have member : u.symm (u x) ∈ tsupport mask := by rwa [u.left_inv here]
    exact (gχ _ seen).trans ((flat _ member).comp_tendsto (u.symm.continuousAt seen))
  refine ⟨openO,closed,subset,back,suppF,suppF.trans (image_mono body),suppχ.trans (image_mono placed),
    ccF,ccχ,fun z hz => ⟨gF z hz,gχ z hz⟩,plateau,?_,jF,jχ,?_⟩
  · funext z
    by_cases live : z ∈ tsupport F
    · have oneχ : χ z = 1 := (plateau z (suppF live)).eq_of_nhds
      simp only [oneχ,one_mul]
    simp only [image_eq_zero_of_notMem_tsupport live,mul_zero]
  intro price f hf
  have localJet : ForcingJet N b O O χ (((N.factorial:ℝ)*T^N)*K) := by
    simpa only [div_self b.2.ne',max_self,one_pow,one_mul] using
      jχ.change_width (v:=b) (le_refl N) (subset_univ O) (subset_univ O)
  exact ForcingJet.product openO (Subset.refl O) localJet hf

#print axioms ReachedGaussianPartition.exists_registered_owner_grid_price_fixed

end RegisteredHarmonicGrid


end SharpPrimaryJoin

end RegisteredForwardGrid

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
