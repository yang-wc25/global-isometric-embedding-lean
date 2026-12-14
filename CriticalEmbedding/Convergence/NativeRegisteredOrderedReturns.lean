import CriticalEmbedding.Convergence.NativeRegisteredHarmonicWindows

/-!
# Ordered registered returns on a common physical grid

Fix the receiver mesh from the actual standard state. Every subsequent
spectrum uses the same finite partition. Its labels are recomputed on
the current fields and its velocities are read at the later order on
both bands. The cubic mean is the empty sum belonging to the actual
quadratic labels.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace RegisteredGridSpectrum

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [T2Space M] [DecidableEq «ι»] [CompactSpace M] [Fintype Cut] [DecidableEq Cut]

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  (r m : ℕ) (cost : NativeGridSeedCosts)
  (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)

local notation "live" => site.withMaterialPhases phase wave
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "depthₛ" => (nativeGridFeedbackDepth n r)
local notation "windowsₛ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "pricesₛ" => (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
local notation "countₛ" => (nativeGridCountRate «ι» n)
local notation "chosenRaw" => (fun t : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse t))
local notation "buf₀" => (fun t : Fin 3 ↦ (chosenRaw t).buffered)
local notation "par₀" => (pricedGridParameters (κ:=κ) (q:=q) j β basis site.atlas windowsₛ r m chosenRaw cost)
local notation "tau₀" => ((par₀).β+(par₀).η)
local notation "pbook₀" => (prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m depthₛ buf₀ pricesₛ countₛ)
local notation "prate₀" => (prepaidGridRates (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m depthₛ buf₀ pricesₛ countₛ par₀)
local notation "limit₀" => (commonMaterialGridCap (κ:=κ) (q:=q) j β basis inverse kernel cost site.atlas windowsₛ r m)
local notation "frac₀" => (commonMaterialSpectralFraction (fun t ↦ (kernel t).spectralFraction j β basis (inverse t)))
local notation "det₀" => (commonMaterialDeterminantPrice cost.determinant)
local notation "band₀" => (fun y : ℝ ↦ y = blockExponent r ∨ y = blockExponent r+2*(par₀).β)
local notation:max "root₀" y:arg =>
  (⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
local notation:max "order₀" i:arg => quarticFeedbackSourceOrder m depthₛ i
local notation:max "grade₀" i:arg => quarticFeedbackBase m depthₛ i

/-- Fix the coarse receiver width without dropping the determinant
reserve for any of the three stages. Its truncation is independent
of the fields to be selected on that same mesh. -/
theorem registered_receiver_mesh
    {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
    {Fstar : M → E (criticalDim n)} {σ : ℝ} {state : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r state)
    (same : site.amplitude = state.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ limit₀) :
    let mesh := root₀ (blockExponent r)
    (mesh:ℝ) ≤ 1 ∧ 2*materialGridRadius n mesh ≤ site.atlas.radius ∧
    (∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh) ∧
    (∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ) ∧
    ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) mesh z) ⊆ box,
    let part := physicalGridPartition site.atlas site.center site.scale o mesh box stencil
    (∀ x, (part.fintsupport x).card ≤ Fintype.card «ι»*2^n) ∧
    ∀ t, tsupport (part t) ⊆ (site.chart t.val.1).source := by
  intro mesh
  let f := commonMaterialMeshFraction j β basis inverse kernel cost site.atlas
  have caps := commonMaterialGridCap_spec (κ:=κ) (q:=q) j β basis
    inverse kernel cost site.atlas windowsₛ r m
  have early : state.amplitude ≤ physicalFeedbackEntryCap r (f:ℝ)⁻¹ 1 :=
    same.symm.trans_le (cap.trans caps.2.2.1)
  obtain ⟨pos,small,collar,bands,size⟩ := std.material_grid_spacing exp par₀ frac₀ det₀ early
  let old : Pos := ⟨physicalGridSpacing state.amplitude state.width (B r).ε (par₀).detLoss f,pos⟩
  have le : (mesh:ℝ) ≤ (old:ℝ) := by
    change Real.sqrt (site.amplitude^blockExponent r) ≤ _
    rw [same]
    exact bands _ (Or.inl rfl)
  have radius : materialGridRadius n mesh ≤ materialGridRadius n old :=
    mul_le_mul_of_nonneg_left le (add_nonneg (Real.sqrt_nonneg _) zero_le_one)
  refine ⟨le.trans small,(mul_le_mul_of_nonneg_left radius (by norm_num : (0:ℝ) ≤ 2)).trans collar,
    ?_,?_,?_⟩
  · intro y hy
    have order : blockExponent r ≤ y := by
      rcases hy with eq | eq
      · exact eq.ge
      · rw [eq]; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (par₀).beta_pos.le)
    exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge site.positive site.small order)
  · intro Δ floor
    rw [same] at floor
    exact radius.trans (size Δ floor)
  · intro o
    obtain ⟨box,stencil⟩ := exists_gridStencil_truncation site.atlas site.center site.scale o mesh
    have grid := physicalGridPartition_spec site.atlas site.center site.scale o mesh box stencil
    exact ⟨box,stencil,grid.2.2.1,fun t ↦ (grid.2.2.2 t).trans (site.atlas.subordinate t.val.1)⟩

variable (o : «ι» → CriticalEmbedding.E n) (mesh : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)

local notation:max "cellₕ" a:arg => mixedGridCell G.labels a
local notation:max "singleₕ" a:arg => ((mixedGridLabel G.labels a).support.card ≤ 1)
local notation:max "ballₕ" c:arg => nativeHarmonicBall site o mesh (G.origin c) (index c)
local notation:max "windowₕ" c:arg => nativeHarmonicWindow site o mesh (G.origin c) (index c)
local notation "lossₕ" => ((cost.primaryCount.loss:ℝ)*tau₀)
local notation "paidₕ" => (registeredHarmonicAtlasPrice site.atlas m depthₛ)

local notation:max "ownerPrice" material:arg =>
  (if material = true then returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depthₛ
    else paidₕ)

/-- The pointwise packet and strain measurements, before summing any
single-letter charges. Both fields are measured on the original ball. -/
def registeredPacketReadings (m : ℕ) (p : Fin G.count → QuarticModeField n M)
    (bound growth decay : ℝ) : Prop :=
  ∀ a, singleₕ a → ∀ d z, z ∈ site.obs d → (site.chart d).symm z ∈ ballₕ (cellₕ a) →
    let fee := bound*site.amplitude^(-growth-site.exponent*(i.succ.val:ℝ))
    NativePacketBound (site.chart d) z (m+2) site.δ (p a).realField fee ∧
    NativePacketBound (site.chart d) z (m+2) site.δ (p a).imagField fee ∧
    ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet (fun y ↦
      deriv (fun t : ℝ ↦ quarticPacketComponent (site.chart d) u v
        (inducedMetric (I:=IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 / site.σ -
      (G.entry a d y u v + G.entry a d y v u)/2)
        z k site.δ ((bound*site.amplitude^decay)*(‖u‖*‖v‖)))

/-- Read one specified incoming weight at both later scales. -/
def registeredLowerWindow (W : Weight) (slot k : Fin 3) : Prop :=
  ∀ a (y : ℝ), band₀ y → ∀ z ∈ site.obs a,
    (live).observedVelocityWindow W a (order₀ k) (root₀ y) ((pbook₀).2 slot) tau₀ slot.val z

/-- The only mixed input is the actual inverse problem on a selected
letter with at least two distinct indices. -/
def registeredMixedReadings : Prop :=
  ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
    let l := G.origin (cellₕ a)
    let center := nativeGridCenter (o l) mesh (index (cellₕ a))
    Metric.closedBall center (materialGridRadius n mesh) ⊆ site.obs l →
      ∃ x Δ : ℝ, band₀ x ∧ Δ ≤ 1 ∧ site.amplitude^(par₀).detLoss ≤ (cost.det i:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=q) (live) j β basis (inverse i) (kernel i)
          (order₀ i) l (mixedGridLabel G.labels a) center (materialGridRadius n mesh) x Δ)

local notation:max "windowAt" W:arg slot:arg k:arg =>
  registeredLowerWindow (q:=q) j β basis site phase wave r m cost inverse W slot k
local notation "rawMean" =>
  MaterialGridMeanData (q:=q) j β basis site phase wave r m chosenRaw cost U V Z i

/-- Select all slots of the next weight. The same data and modes
provide its original component solve and all its later velocity
windows. With `material = true`, the address of a carrier may differ
from the receiver chart. Its fields must lie in both the window of
that address and the actual ball of the receiving label. The
quartic stage has no later velocity observations. -/
theorem registered_ordered_return_on (material : Bool)
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (small : (mesh:ℝ) ≤ 1)
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (fits : ∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : mixedModeFitsFour (q:=q) j β basis (live) (buf₀ i) (prate₀ i)
      (grade₀ i) depthₛ i cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : windowAt U 0 i)
    (second : 1 ≤ i.val → windowAt V 1 i)
    (third : 2 ≤ i.val → windowAt Z 2 i)
    (normal : rawMean)
    (mixed : registeredMixedReadings (q:=q) j β basis site phase wave r m cost inverse kernel o mesh index G)
    (p : Fin G.count → QuarticModeField n M) (freq : Fin G.count → ℝ)
    (bound : ℝ≥0) (growth decay : ℝ)
    (strict : 0 < registeredHarmonicSlack i.succ site.exponent lossₕ growth decay)
    (tiny : site.amplitude ≤ registeredQuadraticCeiling
      (((nativeHarmonicMultiplicity «ι» n:ℝ)*8*(cost.primaryCount.coefficient:ℝ))*(bound:ℝ))
      (registeredHarmonicSlack i.succ site.exponent lossₕ growth decay))
    (placed : ∀ a, singleₕ a →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cellₕ a))
    (nonzero : ∀ a, singleₕ a → freq a ≠ 0)
    (packets : registeredPacketReadings site phase wave o mesh index G (grade₀ i) p bound growth decay)
    (owner : ℝ≥0)
    (prepaid : ∀ l : Fin 2, l.castSucc = i →
      (normal.count = 0 ∨ (cost.mean l).loss = 0) ∧ 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner) (par₀).η)
    (owners : i.val < 2 → ∀ a, singleₕ a →
      if material = true then ∃ (s : «ι») (x : ℝ), band₀ x ∧
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ site.window s ∧
        registeredOwnerJets site phase wave
          (⟨QuarticWeight.fromComponents freq (finiteNormalMean Finset.univ normal.summands) p,
            mixedGridLabel G.labels⟩ : Weight)
          a s (grade₀ i+2) (root₀ x)
          (registeredOwnerAllowance owner site.amplitude site.δ (par₀).η (grade₀ i) (i.val+1))
      else ∃ x : ℝ, band₀ x ∧
        registeredOwnerJets site phase wave
          (⟨QuarticWeight.fromComponents freq (finiteNormalMean Finset.univ normal.summands) p,
            mixedGridLabel G.labels⟩ : Weight)
          a (G.origin (cellₕ a)) (grade₀ i+2) (root₀ x)
          (registeredOwnerAllowance owner site.amplitude site.δ (par₀).η (grade₀ i) (i.val+1))) :
    ∃ (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M),
    let out := (⟨QuarticWeight.fromComponents data.wavelength
      (finiteNormalMean Finset.univ normal.summands) modes, mixedGridLabel G.labels⟩ : Weight)
    out.hasLetterOrder (i.val+2) ∧
    out.carriedByRooms (fun c ↦ windowₕ c) G.palette ∧
    Nonempty (out.Native site.chart site.obs (grade₀ i+2) site.δ) ∧
    QuarticComponentSolve (live).chart (live).obs i.succ
      (mixedLowerForcing (live).demand U.weight V.weight Z.weight i)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
      ((cost.meanMovement i:ℝ)+2) ((cost.meanError i:ℝ)+2) {out.weight} ∧
    ∀ l : Fin 2, l.castSucc = i → ∀ k, i < k → windowAt out l.succ k := by
  obtain ⟨harm,same,single,one,imag⟩ :=
    native_harmonic_observed_slots site o mesh phase wave G index body maskOn unique collar
      cover rooms cost.primaryCount.coefficient lossₕ many loss p freq (grade₀ i)
      bound growth decay bound.2 strict tiny placed nonzero packets
  obtain ⟨data,modes,chosen,stored⟩ := registered_selected_return (q:=q) j β basis site phase wave
    G r m cost harm p single one inverse kernel normal cover (Or.inr rooms) price cap width
      overlap o mesh index body maskOn carry collar size small fits
      (fun a y hy z hz ↦ ⟨primary a y hy z hz,fun t ↦ second t a y hy z hz,
        fun t ↦ third t a y hy z hz⟩) mixed
  have choice := chosen
  obtain ⟨_,_,_,_,_,order,located,_,native,component⟩ := choice
  refine ⟨data,modes,order,located (fun c ↦ windowₕ c) ?_ ?_,native imag,component,?_⟩
  · intro c
    rw [maskOn]
    exact native_harmonic_covers site o mesh (G.origin c) (index c)
  · intro a ha
    change tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windowₕ (cellₕ a)
    rw [native_harmonic_label_window site o mesh phase wave G index body a]
    exact placed a ha
  · rintro l rfl k earlier b y kind z hz
    obtain ⟨free,positive,entered⟩ := prepaid l rfl
    cases material
    · exact registered_window_of_owner (q:=q) j β basis l site phase wave
        G r m cost inverse cover normal data modes harm p o mesh index chosen stored
        overlap body maskOn unique collar rooms many loss placed owner entered half free positive
        k earlier y kind b z hz (by rw [same]; intro a ha; exact owners l.isLt a ha)
    · exact registered_window_of_material_owner (q:=q) j β basis l site phase wave
        G r m cost inverse cover normal data modes harm p o mesh index chosen stored
        overlap body maskOn unique collar rooms many loss placed site.window site.closed site.inside
        owner entered half free positive
        k earlier y kind b z hz (by rw [same]; intro a ha; exact owners l.isLt a ha)

theorem registered_ordered_return
    (body : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (maskOn : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (G.origin c) (index c))
    (unique : Injective (fun c ↦ (G.origin c,index c)))
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (small : (mesh:ℝ) ≤ 1)
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (fits : ∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ)
    (rooms : roomPaletteBound site phase wave G cover)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : mixedModeFitsFour (q:=q) j β basis (live) (buf₀ i) (prate₀ i)
      (grade₀ i) depthₛ i cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : windowAt U 0 i)
    (second : 1 ≤ i.val → windowAt V 1 i)
    (third : 2 ≤ i.val → windowAt Z 2 i)
    (normal : rawMean)
    (mixed : registeredMixedReadings (q:=q) j β basis site phase wave r m cost inverse kernel o mesh index G)
    (p : Fin G.count → QuarticModeField n M) (freq : Fin G.count → ℝ)
    (bound : ℝ≥0) (growth decay : ℝ)
    (strict : 0 < registeredHarmonicSlack i.succ site.exponent lossₕ growth decay)
    (tiny : site.amplitude ≤ registeredQuadraticCeiling
      (((nativeHarmonicMultiplicity «ι» n:ℝ)*8*(cost.primaryCount.coefficient:ℝ))*(bound:ℝ))
      (registeredHarmonicSlack i.succ site.exponent lossₕ growth decay))
    (placed : ∀ a, singleₕ a →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cellₕ a))
    (nonzero : ∀ a, singleₕ a → freq a ≠ 0)
    (packets : registeredPacketReadings site phase wave o mesh index G (grade₀ i) p bound growth decay)
    (owner : ℝ≥0)
    (prepaid : ∀ l : Fin 2, l.castSucc = i →
      (normal.count = 0 ∨ (cost.mean l).loss = 0) ∧ 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount (paidₕ*owner) (par₀).η)
    (owners : i.val < 2 → ∀ a, singleₕ a → ∃ x : ℝ, band₀ x ∧
      registeredOwnerJets site phase wave
        (⟨QuarticWeight.fromComponents freq (finiteNormalMean Finset.univ normal.summands) p,
          mixedGridLabel G.labels⟩ : Weight)
        a (G.origin (cellₕ a)) (grade₀ i+2) (root₀ x)
        (registeredOwnerAllowance owner site.amplitude site.δ (par₀).η (grade₀ i) (i.val+1))) :
    ∃ (data : QuarticComponentData n «ι» G.count) (modes : Fin G.count → QuarticModeField n M),
    let out := (⟨QuarticWeight.fromComponents data.wavelength
      (finiteNormalMean Finset.univ normal.summands) modes, mixedGridLabel G.labels⟩ : Weight)
    out.hasLetterOrder (i.val+2) ∧
    out.carriedByRooms (fun c ↦ windowₕ c) G.palette ∧
    Nonempty (out.Native site.chart site.obs (grade₀ i+2) site.δ) ∧
    QuarticComponentSolve (live).chart (live).obs i.succ
      (mixedLowerForcing (live).demand U.weight V.weight Z.weight i)
      site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
      ((cost.meanMovement i:ℝ)+2) ((cost.meanError i:ℝ)+2) {out.weight} ∧
    ∀ l : Fin 2, l.castSucc = i → ∀ k, i < k → windowAt out l.succ k := by
  exact registered_ordered_return_on (q:=q) j β basis site phase wave r m cost inverse kernel
    o mesh index G cover false body maskOn unique overlap carry small collar fits size rooms many loss
    price cap width half primary second third normal mixed p freq bound growth decay strict tiny
    placed nonzero packets owner prepaid owners

#print axioms registered_receiver_mesh
#print axioms registeredPacketReadings
#print axioms registeredLowerWindow
#print axioms registeredMixedReadings
#print axioms registered_ordered_return_on
#print axioms registered_ordered_return

/-- Prices for one of the three packet orders, fixed independently of
the placement or the tolerance of the reached visit. -/
def registeredPacketCap (idx : Type*) [Fintype idx] (n : ℕ)
    (palette : ForcingSeedRate) (bound : ℝ≥0) (gap : Pos) : ℝ :=
  registeredQuadraticCeiling
    (((nativeHarmonicMultiplicity idx n:ℝ)*8*(palette.coefficient:ℝ))*(bound:ℝ)) gap

theorem registered_packet_cap_pos (idx : Type*) [Fintype idx] (n : ℕ)
    (palette : ForcingSeedRate) (bound : ℝ≥0) (gap : Pos) :
    0 < registeredPacketCap idx n palette bound gap :=
  registered_quadratic_ceiling_pos _ _

local notation:max "growth₀" gap:arg => ((i.succ.val:ℝ)*site.exponent/2+1/40-lossₕ-(gap:ℝ))
local notation:max "decay₀" gap:arg => (2+1/8-((i.succ.val:ℝ)+1)/2+lossₕ+(gap:ℝ))

/-- The unsummed measurements for just the indicated spectrum: the
phase and inverse on each multi-letter word, the two local fields and
linear strain on each pure word, and only on the first two spectra
the jet pair in the owner chart. -/
def registeredReadingsOn (material : Bool) (normal : rawMean) (bound owner : ℝ≥0) (gap : Pos) : Prop :=
  registeredMixedReadings (q:=q) j β basis site phase wave r m cost inverse kernel o mesh index G ∧
  ∃ (p : Fin G.count → QuarticModeField n M) (freq : Fin G.count → ℝ),
    (∀ a, singleₕ a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ ballₕ (cellₕ a)) ∧
    (∀ a, singleₕ a → freq a ≠ 0) ∧
    registeredPacketReadings site phase wave o mesh index G (grade₀ i) p bound (growth₀ gap) (decay₀ gap) ∧
    (i.val < 2 → ∀ a, singleₕ a →
      if material = true then ∃ (s : «ι») (x : ℝ), band₀ x ∧
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ site.window s ∧
        registeredOwnerJets site phase wave
          (⟨QuarticWeight.fromComponents freq (finiteNormalMean Finset.univ normal.summands) p,
            mixedGridLabel G.labels⟩ : Weight)
          a s (grade₀ i+2) (root₀ x)
          (registeredOwnerAllowance owner site.amplitude site.δ (par₀).η (grade₀ i) (i.val+1))
      else ∃ x : ℝ, band₀ x ∧
        registeredOwnerJets site phase wave
          (⟨QuarticWeight.fromComponents freq (finiteNormalMean Finset.univ normal.summands) p,
            mixedGridLabel G.labels⟩ : Weight)
          a (G.origin (cellₕ a)) (grade₀ i+2) (root₀ x)
          (registeredOwnerAllowance owner site.amplitude site.δ (par₀).η (grade₀ i) (i.val+1)))

def registeredOrderedReadings (normal : rawMean) (bound owner : ℝ≥0) (gap : Pos) : Prop :=
  registeredReadingsOn (q:=q) j β basis site phase wave r m cost inverse kernel o mesh index G
    false normal bound owner gap

variable (chart : Cut → «ι»)
  (part : SmoothPartitionOfUnity Cut 𝓘(ℝ,CriticalEmbedding.E n) M univ)
  (inside : ∀ c, tsupport (part c) ⊆ (site.chart (chart c)).source)

local notation "masks" => (fun c ↦ tsupport (part c))
local notation "balls" => (fun c ↦ nativeHarmonicWindow site o mesh (chart c) (index c))
local notation:max "atStage" gamma:arg mean:arg bound:arg owner:arg gap:arg =>
  registeredOrderedReadings (q:=q) j β basis site phase wave r m cost inverse kernel
    o mesh index gamma mean bound owner gap
local notation:max "measuredAt" material:arg gamma:arg mean:arg bound:arg owner:arg gap:arg =>
  registeredReadingsOn (q:=q) j β basis site phase wave r m cost inverse kernel
    o mesh index gamma material mean bound owner gap
local notation:max "outAt" gamma:arg mean:arg values:arg fields:arg =>
  (⟨QuarticWeight.fromComponents (values).wavelength (finiteNormalMean Finset.univ (mean).summands)
    fields, mixedGridLabel (gamma).labels⟩ : Weight)
local notation:max "solution₀" st:arg p₀:arg p₁:arg p₂:arg out:arg =>
  (QuarticComponentSolve (live).chart (live).obs (st : Fin 3).succ
    (mixedLowerForcing (live).demand (p₀).weight (p₁).weight (p₂).weight st)
    site.reference m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ
    ((cost.meanMovement st:ℝ)+2) ((cost.meanError st:ℝ)+2) {(out).weight})


/-- The same room estimate for every spectrum whose actual predecessors
are carried by the displayed windows. No bound on the number of modes
in a larger return region is part of this estimate. -/
def registeredRoomPalettes (window : Cut → Set M) : Prop :=
  ∀ (W₂ W₃ : Weight) (t : Fin 3) (two : 1 ≤ t.val → W₂.hasLetterOrder 2)
    (three : 2 ≤ t.val → W₃.hasLetterOrder 3),
    (1 ≤ t.val → W₂.carriedByRooms window (fun c ↦ U.occupiedLetters (masks c))) →
    (2 ≤ t.val → W₃.carriedByRooms window
      (fun c ↦ U.occupiedLetters (masks c) ∪ W₂.occupiedLetters (masks c))) →
    roomPaletteBound site phase wave
      (on_rooms (live) U W₂ W₃ t cover.hasLetterOrder two three chart part inside) cover

private theorem registered_room_palettes_from_count
    (occupied : ∀ x : M,
      let B := returnSourceRegion masks masks {x}
      ((U.occupiedModes (returnSourceRegion masks balls (returnSourceRegion masks balls B))).card:ℝ) ≤
        cover.countRate*site.amplitude^(-(cover.loss:ℝ))) :
    registeredRoomPalettes site phase wave cover chart part inside balls := by
  intro W₂ W₃ t two three carried₂ carried₃
  let grid := on_rooms (live) U W₂ W₃ t cover.hasLetterOrder two three chart part inside
  have palette (c : Cut) : grid.palette c = occupiedFeedbackPalette U W₂ W₃ t (masks c) :=
    ((on_rooms_spec (live) U W₂ W₃ t cover.hasLetterOrder two three chart part inside).2.2 c).2
  exact roomPaletteBound_of_supports site phase wave grid cover masks balls balls
    carried₂ carried₃ (fun c ↦ (palette c).le) occupied

/-- A gate may include the entire open palette window even when its
corresponding mask vanishes. The actual returned support is contained
in the closed ball for a nonempty source and is empty otherwise. -/
def registeredWideWindow (a : «ι») (v : Fin n → ℤ) : Set M :=
  (site.chart a).symm '' (nativeGridPaletteWindow site o mesh a v ∪
    Metric.closedBall (nativeGridCenter (o a) mesh v) (materialGridRadius n mesh))

theorem registered_room_palettes_from_wide
    (large : registeredRoomPalettes site phase wave cover chart part inside
      (fun c ↦ registeredWideWindow site o mesh (chart c) (index c))) :
    registeredRoomPalettes site phase wave cover chart part inside balls := by
  have extend (W : Weight) (P : Cut → Finset κ) (carried : W.carriedByRooms balls P) :
      W.carriedByRooms (fun c ↦ registeredWideWindow site o mesh (chart c) (index c)) P := by
    intro a
    obtain ⟨c,letters,placed⟩ := carried a
    refine ⟨c,letters,placed.trans ?_⟩
    unfold nativeHarmonicWindow
    split
    · unfold nativeHarmonicBall registeredWideWindow
      exact Set.image_mono Set.subset_union_right
    · exact Set.empty_subset _
  intro W₂ W₃ t two three second third
  exact large W₂ W₃ t two three (fun h ↦ extend W₂ _ (second h)) (fun h ↦ extend W₃ _ (third h))

private theorem registered_room_return (material : Bool)
    (maskOn : ∀ c, (part c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (chart c) (index c))
    (unique : Injective (fun c ↦ (chart c,index c)))
    (overlap : ∀ x, (part.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (small : (mesh:ℝ) ≤ 1)
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (fits : ∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ)
    (palettes : registeredRoomPalettes site phase wave cover chart part inside balls)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (two : 1 ≤ i.val → V.hasLetterOrder 2)
    (three : 2 ≤ i.val → Z.hasLetterOrder 3)
    (second : 1 ≤ i.val → V.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)))
    (third : 2 ≤ i.val → Z.carriedByRooms balls
      (fun t ↦ U.occupiedLetters (masks t) ∪ V.occupiedLetters (masks t)))
    (firstWindow : 1 ≤ i.val → windowAt V 1 i)
    (nextWindow : 2 ≤ i.val → windowAt Z 2 i)
    (normal : rawMean) (bound owner : ℝ≥0) (gap : Pos)
    (tiny : site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount bound gap)
    (prepaid : ∀ l : Fin 2, l.castSucc = i →
      (normal.count = 0 ∨ (cost.mean l).loss = 0) ∧ 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner) (par₀).η) :
    let grid := on_rooms (live) U V Z i cover.hasLetterOrder two three chart part inside
    measuredAt material grid normal bound owner gap →
    ∃ (data : QuarticComponentData n «ι» grid.count) (fields : Fin grid.count → QuarticModeField n M),
    let out := outAt grid normal data fields
    out.hasLetterOrder (i.val+2) ∧
    out.carriedByRooms balls (fun t ↦ occupiedFeedbackPalette U V Z i (masks t)) ∧
    Nonempty (out.Native site.chart site.obs (grade₀ i+2) site.δ) ∧
    solution₀ i U V Z out ∧
    ∀ l : Fin 2, l.castSucc = i → ∀ k, i < k → windowAt out l.succ k := by
  intro grid measured
  obtain ⟨mixed,p,freq,placed,nonzero,packet,ownerJets⟩ := measured
  have bodies (c : Cut) : grid.body c =
      physicalGridSourceBody site.atlas site.center site.scale o mesh (grid.origin c) (index c) := by
    change (site.chart (chart c)) '' tsupport (part c : M → ℝ) = _
    rw [maskOn c]
    rfl
  have palette (c : Cut) : grid.palette c = occupiedFeedbackPalette U V Z i (masks c) :=
    ((on_rooms_spec (live) U V Z i cover.hasLetterOrder two three chart part inside).2.2 c).2
  have rooms := palettes V Z i two three second third
  have exactGap : registeredHarmonicSlack i.succ site.exponent lossₕ (growth₀ gap) (decay₀ gap) = (gap:ℝ) := by
    have left : (i.succ.val:ℝ)*site.exponent/2+1/40-lossₕ-(growth₀ gap) = (gap:ℝ) := by ring
    have right : ((i.succ.val:ℝ)+1)/2+(decay₀ gap)-lossₕ-(2+1/8) = (gap:ℝ) := by ring
    rw [registeredHarmonicSlack,left,right,min_self]
  obtain ⟨data,fields,order,carried,native,solve,windows⟩ :=
    registered_ordered_return_on (q:=q) j β basis site phase wave r m cost inverse kernel o mesh index grid
      cover material bodies maskOn unique overlap carry small collar fits size rooms many loss (price i)
      cap width half (primary i) firstWindow nextWindow normal mixed p freq bound (growth₀ gap) (decay₀ gap)
      (by rw [exactGap]; exact gap.property) (by rw [exactGap]; exact tiny)
      placed nonzero packet owner prepaid ownerJets
  refine ⟨data,fields,order,?_,native,solve,windows⟩
  intro a
  obtain ⟨c,labels,support⟩ := carried a
  refine ⟨c,?_,support⟩
  rw [← palette c]
  exact labels

local notation:max "meanAt" V₂:arg V₃:arg k:arg =>
  MaterialGridMeanData (q:=q) j β basis site phase wave r m chosenRaw cost U V₂ V₃ k

/-- The primary and first two observations are not reselected. Each new
local measurement obligation is made only on the actual predecessor.
In particular the cubic mean comes from the paid quadratic labels,
without prescribing the mean of an arbitrary later weight. -/
theorem registered_ordered_chain_by_rooms (material : Bool)
    (maskOn : ∀ c, (part c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (chart c) (index c))
    (unique : Injective (fun c ↦ (chart c,index c)))
    (overlap : ∀ x, (part.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (small : (mesh:ℝ) ≤ 1)
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (fits : ∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ)
    (palettes : registeredRoomPalettes site phase wave cover chart part inside balls)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (tiny : ∀ t : Fin 3, site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount (bound t) (gap t))
    (meanFree : (cost.mean 0).loss = 0)
    (prepaid : ∀ l : Fin 2, 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner l) (par₀).η)
    (zero : U.weight.mean = 0)
    (first : meanAt U U 0) :
    let G₂ := secondPriceGrid (live) U cover chart part inside
    measuredAt material G₂ first (bound 0) (owner 0) (gap 0) →
    ∃ (data₂ : QuarticComponentData n «ι» G₂.count) (modes₂ : Fin G₂.count → QuarticModeField n M),
    let W₂ := outAt G₂ first data₂ modes₂
    ∃ h₂ : W₂.hasLetterOrder 2,
    W₂.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)) ∧
    Nonempty (W₂.Native site.chart site.obs (grade₀ 0+2) site.δ) ∧
    solution₀ 0 U U U W₂ ∧
    (∀ k : Fin 3, 0 < k → windowAt W₂ 1 k) ∧
    ∃ next : meanAt W₂ U 1,
      next.count = 0 ∧ (∀ b z, next.value b z = 0) ∧ (∀ b z k, next.error b z k = 0) ∧
    let G₃ := thirdPriceGrid (live) U W₂ cover h₂ chart part inside
    measuredAt material G₃ next (bound 1) (owner 1) (gap 1) →
    ∃ (data₃ : QuarticComponentData n «ι» G₃.count) (modes₃ : Fin G₃.count → QuarticModeField n M),
    let W₃ := outAt G₃ next data₃ modes₃
    ∃ h₃ : W₃.hasLetterOrder 3,
    W₃.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t) ∪ W₂.occupiedLetters (masks t)) ∧
    Nonempty (W₃.Native site.chart site.obs (grade₀ 1+2) site.δ) ∧
    solution₀ 1 U W₂ U W₃ ∧
    windowAt W₃ 2 2 ∧
    let G₄ := fourthPriceGrid (live) U W₂ W₃ cover h₂ h₃ chart part inside
    ∀ last : meanAt W₂ W₃ 2,
    measuredAt material G₄ last (bound 2) 0 (gap 2) →
    ∃ (data₄ : QuarticComponentData n «ι» G₄.count) (modes₄ : Fin G₄.count → QuarticModeField n M),
    let W₄ := outAt G₄ last data₄ modes₄
    W₄.hasLetterOrder 4 ∧ Nonempty (W₄.Native site.chart site.obs (grade₀ 2+2) site.δ) ∧
    solution₀ 2 U W₂ W₃ W₄ := by
  intro G₂ measured₂
  have paid₂ (l : Fin 2) (eq : l.castSucc = 0) :
      (first.count = 0 ∨ (cost.mean l).loss = 0) ∧ 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner 0) (par₀).η := by
    have same : l = 0 := Fin.ext (congrArg Fin.val eq)
    subst l
    exact ⟨Or.inr meanFree,prepaid 0⟩
  obtain ⟨data₂,modes₂,h₂,support₂,native₂,solve₂,windows₂⟩ :=
    registered_room_return (q:=q) (i:=0) (V:=U) (Z:=U) j β basis site phase wave r m cost inverse kernel
      o mesh index cover chart part inside material maskOn unique overlap carry small collar fits size palettes
      many loss price cap width half primary (by intro t; omega) (by intro t; omega)
      (by intro t; omega) (by intro t; omega) (by intro t; omega) (by intro t; omega)
      first (bound 0) (owner 0) (gap 0) (tiny 0) paid₂ measured₂
  let W₂ := outAt G₂ first data₂ modes₂
  have carries₂ : W₂.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)) := by
    simpa [occupiedFeedbackPalette] using support₂
  have later₂ : ∀ k : Fin 3, 0 < k → windowAt W₂ 1 k := windows₂ 0 rfl
  obtain ⟨next,noMean,amounts,errors⟩ := registered_cubic_mean (q:=q) j β basis site phase wave
    r m cost inverse G₂ first data₂ modes₂ cover zero
  refine ⟨data₂,modes₂,h₂,carries₂,native₂,solve₂,later₂,next,noMean,amounts,errors,?_⟩
  intro G₃ measured₃
  have paid₃ (l : Fin 2) (eq : l.castSucc = 1) :
      (next.count = 0 ∨ (cost.mean l).loss = 0) ∧ 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner 1) (par₀).η := by
    have same : l = 1 := Fin.ext (congrArg Fin.val eq)
    subst l
    exact ⟨Or.inl noMean,prepaid 1⟩
  obtain ⟨data₃,modes₃,h₃,support₃,native₃,solve₃,windows₃⟩ :=
    registered_room_return (q:=q) (i:=1) (V:=W₂) (Z:=U) j β basis site phase wave r m cost inverse kernel
      o mesh index cover chart part inside material maskOn unique overlap carry small collar fits size palettes
      many loss price cap width half primary (fun _ ↦ h₂) (by intro t; omega)
      (fun _ ↦ carries₂) (by intro t; omega) (fun _ ↦ later₂ 1 (by decide)) (by intro t; omega)
      next (bound 1) (owner 1) (gap 1) (tiny 1) paid₃ measured₃
  let W₃ := outAt G₃ next data₃ modes₃
  have carries₃ : W₃.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t) ∪ W₂.occupiedLetters (masks t)) := by
    simpa [occupiedFeedbackPalette] using support₃
  have later₃ : windowAt W₃ 2 2 := windows₃ 1 rfl 2 (by decide)
  refine ⟨data₃,modes₃,h₃,carries₃,native₃,solve₃,later₃,?_⟩
  intro G₄ last measured₄
  obtain ⟨data₄,modes₄,h₄,_,native₄,solve₄,_⟩ :=
    registered_room_return (q:=q) (i:=2) (V:=W₂) (Z:=W₃) j β basis site phase wave r m cost inverse kernel
      o mesh index cover chart part inside material maskOn unique overlap carry small collar fits size palettes
      many loss price cap width half primary (fun _ ↦ h₂) (fun _ ↦ h₃)
      (fun _ ↦ carries₂) (fun _ ↦ carries₃) (fun _ ↦ later₂ 2 (by decide)) (fun _ ↦ later₃)
      last (bound 2) 0 (gap 2) (tiny 2) (by intro l eq; omega) measured₄
  exact ⟨data₄,modes₄,h₄,native₄,solve₄⟩

theorem registered_ordered_chain_on (material : Bool)
    (maskOn : ∀ c, (part c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (chart c) (index c))
    (unique : Injective (fun c ↦ (chart c,index c)))
    (overlap : ∀ x, (part.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (small : (mesh:ℝ) ≤ 1)
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (fits : ∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ)
    (occupied : ∀ x : M,
      let B := returnSourceRegion masks masks {x}
      ((U.occupiedModes (returnSourceRegion masks balls (returnSourceRegion masks balls B))).card:ℝ) ≤
        cover.countRate*site.amplitude^(-(cover.loss:ℝ)))
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (tiny : ∀ t : Fin 3, site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount (bound t) (gap t))
    (meanFree : (cost.mean 0).loss = 0)
    (prepaid : ∀ l : Fin 2, 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner l) (par₀).η)
    (zero : U.weight.mean = 0)
    (first : meanAt U U 0) :
    let G₂ := secondPriceGrid (live) U cover chart part inside
    measuredAt material G₂ first (bound 0) (owner 0) (gap 0) →
    ∃ (data₂ : QuarticComponentData n «ι» G₂.count) (modes₂ : Fin G₂.count → QuarticModeField n M),
    let W₂ := outAt G₂ first data₂ modes₂
    ∃ h₂ : W₂.hasLetterOrder 2,
    W₂.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)) ∧
    Nonempty (W₂.Native site.chart site.obs (grade₀ 0+2) site.δ) ∧
    solution₀ 0 U U U W₂ ∧
    (∀ k : Fin 3, 0 < k → windowAt W₂ 1 k) ∧
    ∃ next : meanAt W₂ U 1,
      next.count = 0 ∧ (∀ b z, next.value b z = 0) ∧ (∀ b z k, next.error b z k = 0) ∧
    let G₃ := thirdPriceGrid (live) U W₂ cover h₂ chart part inside
    measuredAt material G₃ next (bound 1) (owner 1) (gap 1) →
    ∃ (data₃ : QuarticComponentData n «ι» G₃.count) (modes₃ : Fin G₃.count → QuarticModeField n M),
    let W₃ := outAt G₃ next data₃ modes₃
    ∃ h₃ : W₃.hasLetterOrder 3,
    W₃.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t) ∪ W₂.occupiedLetters (masks t)) ∧
    Nonempty (W₃.Native site.chart site.obs (grade₀ 1+2) site.δ) ∧
    solution₀ 1 U W₂ U W₃ ∧
    windowAt W₃ 2 2 ∧
    let G₄ := fourthPriceGrid (live) U W₂ W₃ cover h₂ h₃ chart part inside
    ∀ last : meanAt W₂ W₃ 2,
    measuredAt material G₄ last (bound 2) 0 (gap 2) →
    ∃ (data₄ : QuarticComponentData n «ι» G₄.count) (modes₄ : Fin G₄.count → QuarticModeField n M),
    let W₄ := outAt G₄ last data₄ modes₄
    W₄.hasLetterOrder 4 ∧ Nonempty (W₄.Native site.chart site.obs (grade₀ 2+2) site.δ) ∧
    solution₀ 2 U W₂ W₃ W₄ := by
  exact registered_ordered_chain_by_rooms (q:=q) j β basis site phase wave r m cost inverse kernel
    o mesh index cover chart part inside material maskOn unique overlap carry small collar fits size
    (registered_room_palettes_from_count site phase wave o mesh index cover chart part inside occupied)
    many loss price cap width half primary bound owner gap tiny meanFree prepaid zero first

theorem registered_ordered_chain
    (maskOn : ∀ c, (part c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (chart c) (index c))
    (unique : Injective (fun c ↦ (chart c,index c)))
    (overlap : ∀ x, (part.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (small : (mesh:ℝ) ≤ 1)
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (fits : ∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ)
    (occupied : ∀ x : M,
      let B := returnSourceRegion masks masks {x}
      ((U.occupiedModes (returnSourceRegion masks balls (returnSourceRegion masks balls B))).card:ℝ) ≤
        cover.countRate*site.amplitude^(-(cover.loss:ℝ)))
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (tiny : ∀ t : Fin 3, site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount (bound t) (gap t))
    (meanFree : (cost.mean 0).loss = 0)
    (prepaid : ∀ l : Fin 2, 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount (paidₕ*owner l) (par₀).η)
    (zero : U.weight.mean = 0)
    (first : meanAt U U 0) :
    let G₂ := secondPriceGrid (live) U cover chart part inside
    atStage G₂ first (bound 0) (owner 0) (gap 0) →
    ∃ (data₂ : QuarticComponentData n «ι» G₂.count) (modes₂ : Fin G₂.count → QuarticModeField n M),
    let W₂ := outAt G₂ first data₂ modes₂
    ∃ h₂ : W₂.hasLetterOrder 2,
    W₂.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)) ∧
    Nonempty (W₂.Native site.chart site.obs (grade₀ 0+2) site.δ) ∧
    solution₀ 0 U U U W₂ ∧
    (∀ k : Fin 3, 0 < k → windowAt W₂ 1 k) ∧
    ∃ next : meanAt W₂ U 1,
      next.count = 0 ∧ (∀ b z, next.value b z = 0) ∧ (∀ b z k, next.error b z k = 0) ∧
    let G₃ := thirdPriceGrid (live) U W₂ cover h₂ chart part inside
    atStage G₃ next (bound 1) (owner 1) (gap 1) →
    ∃ (data₃ : QuarticComponentData n «ι» G₃.count) (modes₃ : Fin G₃.count → QuarticModeField n M),
    let W₃ := outAt G₃ next data₃ modes₃
    ∃ h₃ : W₃.hasLetterOrder 3,
    W₃.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t) ∪ W₂.occupiedLetters (masks t)) ∧
    Nonempty (W₃.Native site.chart site.obs (grade₀ 1+2) site.δ) ∧
    solution₀ 1 U W₂ U W₃ ∧
    windowAt W₃ 2 2 ∧
    let G₄ := fourthPriceGrid (live) U W₂ W₃ cover h₂ h₃ chart part inside
    ∀ last : meanAt W₂ W₃ 2,
    atStage G₄ last (bound 2) 0 (gap 2) →
    ∃ (data₄ : QuarticComponentData n «ι» G₄.count) (modes₄ : Fin G₄.count → QuarticModeField n M),
    let W₄ := outAt G₄ last data₄ modes₄
    W₄.hasLetterOrder 4 ∧ Nonempty (W₄.Native site.chart site.obs (grade₀ 2+2) site.δ) ∧
    solution₀ 2 U W₂ W₃ W₄ := by
  exact registered_ordered_chain_on (q:=q) j β basis site phase wave r m cost inverse kernel
    o mesh index cover chart part inside false maskOn unique overlap carry small collar fits size occupied
    many loss price cap width half primary bound owner gap tiny meanFree prepaid zero first

#print axioms registeredPacketCap
#print axioms registered_packet_cap_pos
#print axioms registeredReadingsOn
#print axioms registered_ordered_chain_on
#print axioms registeredOrderedReadings
#print axioms registered_ordered_chain

/-- If the three solves are jointly impossible, failure must appear
on an actual selected grid. This describes the two prefixes in the
case where the preceding local measurements are all available. -/
def registeredMissingReadingsOn (material : Bool) (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos) : Prop :=
  U.weight.mean = 0 → ∀ first : meanAt U U 0,
    let G₂ := secondPriceGrid (live) U cover chart part inside
    measuredAt material G₂ first (bound 0) (owner 0) (gap 0) →
    ∃ (data₂ : QuarticComponentData n «ι» G₂.count) (modes₂ : Fin G₂.count → QuarticModeField n M),
    let W₂ := outAt G₂ first data₂ modes₂
    ∃ h₂ : W₂.hasLetterOrder 2,
    W₂.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t)) ∧
    Nonempty (W₂.Native site.chart site.obs (grade₀ 0+2) site.δ) ∧
    solution₀ 0 U U U W₂ ∧
    (∀ k : Fin 3, 0 < k → windowAt W₂ 1 k) ∧
    ∃ next : meanAt W₂ U 1,
      next.count = 0 ∧ (∀ b z, next.value b z = 0) ∧ (∀ b z k, next.error b z k = 0) ∧
    let G₃ := thirdPriceGrid (live) U W₂ cover h₂ chart part inside
    measuredAt material G₃ next (bound 1) (owner 1) (gap 1) →
    ∃ (data₃ : QuarticComponentData n «ι» G₃.count) (modes₃ : Fin G₃.count → QuarticModeField n M),
    let W₃ := outAt G₃ next data₃ modes₃
    ∃ h₃ : W₃.hasLetterOrder 3,
    W₃.carriedByRooms balls (fun t ↦ U.occupiedLetters (masks t) ∪ W₂.occupiedLetters (masks t)) ∧
    Nonempty (W₃.Native site.chart site.obs (grade₀ 1+2) site.δ) ∧
    solution₀ 1 U W₂ U W₃ ∧
    windowAt W₃ 2 2 ∧
    let G₄ := fourthPriceGrid (live) U W₂ W₃ cover h₂ h₃ chart part inside
    ∀ last : meanAt W₂ W₃ 2,
    ¬ measuredAt material G₄ last (bound 2) 0 (gap 2)

def registeredMissingReadings (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos) : Prop :=
  registeredMissingReadingsOn (q:=q) j β basis site phase wave r m cost inverse kernel
    o mesh index cover chart part inside false bound owner gap

/-- The stencil retained on an unpaid visit, together with the precise
growth and readings still needed on that grid. The occupancy test uses
the expanded supports of the three successive return regions. -/
def registeredReceiverFailureOn (material : Bool) (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos) : Prop :=
  let d := root₀ (blockExponent r)
  (d:ℝ) ≤ 1 ∧ 2*materialGridRadius n d ≤ site.atlas.radius ∧
  (∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ d) ∧
  (∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n d ≤ (frac₀:ℝ)*Δ) ∧
  ∀ origins : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
    gridCardinalStencil (nativeChart (site.chart a) (origins a) d z) ⊆ box,
  let cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  let masksAt := physicalGridPartition site.atlas site.center site.scale origins d box stencil
  let room := fun t : ↥cuts ↦ tsupport (masksAt t)
  let outer := fun t : ↥cuts ↦ nativeHarmonicWindow site origins d t.val.1 t.val.2
  ∃ sub : ∀ t, tsupport (masksAt t) ⊆ (site.chart t.val.1).source,
    (∀ x, (masksAt.fintsupport x).card ≤ Fintype.card «ι»*2^n) ∧
    ((∀ x : M, let region := returnSourceRegion room room {x}
      ((U.occupiedModes (returnSourceRegion room outer (returnSourceRegion room outer region))).card:ℝ) ≤
        cover.countRate*site.amplitude^(-(cover.loss:ℝ))) →
      registeredMissingReadingsOn (q:=q) j β basis site phase wave r m cost inverse kernel
        origins d (fun t : ↥cuts ↦ t.val.2) cover (fun t ↦ t.val.1) masksAt sub material bound owner gap)

def registeredReceiverFailure (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos) : Prop :=
  registeredReceiverFailureOn (q:=q) j β basis site phase wave r m cost inverse kernel
    cover false bound owner gap


/-- All local obligations on the original supplied stencil. The window
may be the larger one retained by the producer of the primary weight. -/
def registeredAssignedFailure (material : Bool) (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0)
    (gap : Fin 3 → Pos) : Prop :=
  let d := root₀ (blockExponent r)
  ∀ (origins : «ι» → X) (box : Finset (Fin n → ℤ)) (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
    gridCardinalStencil (nativeChart (site.chart a) (origins a) d z) ⊆ box),
  let cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  let chosen := physicalGridPartition site.atlas site.center site.scale origins d box stencil
  ∀ sub : ∀ t, tsupport (chosen t) ⊆ (site.chart t.val.1).source,
    registeredRoomPalettes site phase wave cover (fun t : ↥cuts ↦ t.val.1) chosen sub
      (fun c ↦ registeredWideWindow site origins d c.val.1 c.val.2) →
    registeredMissingReadingsOn (q:=q) j β basis site phase wave r m cost inverse kernel
      origins d (fun t : ↥cuts ↦ t.val.2) cover (fun t ↦ t.val.1) chosen sub material bound owner gap

private theorem registered_missing_on_partition (material : Bool)
    (maskOn : ∀ c, (part c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale o mesh (chart c) (index c))
    (unique : Injective (fun c ↦ (chart c,index c)))
    (overlap : ∀ x, (part.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (small : (mesh:ℝ) ≤ 1)
    (collar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (fits : ∀ y, band₀ y → Real.sqrt (site.amplitude^y) ≤ mesh)
    (size : ∀ Δ : ℝ, site.amplitude^(par₀).detLoss ≤ (det₀:ℝ)*Δ → materialGridRadius n mesh ≤ (frac₀:ℝ)*Δ)
    (palettes : registeredRoomPalettes site phase wave cover chart part inside balls)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (tiny : ∀ t : Fin 3, site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount (bound t) (gap t))
    (meanFree : (cost.mean 0).loss = 0)
    (prepaid : ∀ l : Fin 2, 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner l) (par₀).η)
    (fails : ¬ ∃ V₂ V₃ V₄ : Weight,
      solution₀ 0 U U U V₂ ∧ solution₀ 1 U V₂ U V₃ ∧ solution₀ 2 U V₂ V₃ V₄) :
    registeredMissingReadingsOn (q:=q) j β basis site phase wave r m cost inverse kernel
      o mesh index cover chart part inside material bound owner gap := by
  unfold registeredMissingReadingsOn
  intro zero first G₂ measured₂
  obtain ⟨data₂,modes₂,h₂,placed₂,native₂,solve₂,windows₂,next,empty,values,errors,cubic⟩ :=
    registered_ordered_chain_by_rooms (q:=q) j β basis site phase wave r m cost inverse kernel
      o mesh index cover chart part inside material
      maskOn unique overlap carry small collar fits size palettes many loss price cap width half
      primary bound owner gap tiny meanFree prepaid zero first measured₂
  refine ⟨data₂,modes₂,h₂,placed₂,native₂,solve₂,windows₂,next,empty,values,errors,?_⟩
  intro G₃ measured₃
  obtain ⟨data₃,modes₃,h₃,placed₃,native₃,solve₃,window₃,quartic⟩ := cubic measured₃
  refine ⟨data₃,modes₃,h₃,placed₃,native₃,solve₃,window₃,?_⟩
  intro G₄ last measured₄
  obtain ⟨data₄,modes₄,_,_,solve₄⟩ := quartic last measured₄
  exact fails ⟨outAt G₂ first data₂ modes₂,outAt G₃ next data₃ modes₃,outAt G₄ last data₄ modes₄,
    solve₂,solve₃,solve₄⟩


/-- Keep the receiver mesh estimate while allowing the caller to
supply the very stencil used for its material primary. -/
theorem registered_receiver_failures (material : Bool)
    {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
    {Fstar : M → E (criticalDim n)} {σ : ℝ} {state : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r state)
    (same : site.amplitude = state.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (tiny : ∀ t : Fin 3, site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount (bound t) (gap t))
    (meanFree : (cost.mean 0).loss = 0)
    (prepaid : ∀ l : Fin 2, 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner l) (par₀).η)
    (fails : ¬ ∃ V₂ V₃ V₄ : Weight,
      solution₀ 0 U U U V₂ ∧ solution₀ 1 U V₂ U V₃ ∧ solution₀ 2 U V₂ V₃ V₄) :
    registeredAssignedFailure (q:=q) j β basis site phase wave r m cost inverse kernel cover material bound owner gap ∧
    registeredReceiverFailureOn (q:=q) j β basis site phase wave r m cost inverse kernel cover material bound owner gap := by
  obtain ⟨small,collar,fits,size,chooseGrid⟩ := registered_receiver_mesh (q:=q) j β basis site
    r m cost inverse kernel std same exp cap
  constructor
  · unfold registeredAssignedFailure
    intro d origins box stencil cuts chosen sub large
    have masksOn := (physicalGridPartition_spec site.atlas site.center site.scale origins d box stencil).1
    have overlap := (physicalGridPartition_spec site.atlas site.center site.scale origins d box stencil).2.2.1
    have unique : Injective (fun t : ↥cuts ↦ (t.val.1,t.val.2)) := fun _ _ h ↦ Subtype.ext h
    have palettes := registered_room_palettes_from_wide site phase wave origins d
      (fun t : ↥cuts ↦ t.val.2) cover (fun t ↦ t.val.1) chosen sub large
    exact registered_missing_on_partition (q:=q) j β basis site phase wave r m cost inverse kernel
      origins d (fun t : ↥cuts ↦ t.val.2) cover (fun t ↦ t.val.1) chosen sub material
      masksOn unique overlap carry small collar fits size palettes many loss price cap width half
      primary bound owner gap tiny meanFree prepaid fails
  unfold registeredReceiverFailureOn
  intro d
  refine ⟨small,collar,fits,size,?_⟩
  intro origins
  obtain ⟨box,stencil,overlap,sub⟩ := chooseGrid origins
  refine ⟨box,stencil,?_⟩
  intro cuts masksAt room outer
  refine ⟨sub,overlap,?_⟩
  intro occupied
  have masksOn := (physicalGridPartition_spec site.atlas site.center site.scale origins d box stencil).1
  have unique : Injective (fun t : ↥cuts ↦ (t.val.1,t.val.2)) := fun _ _ h ↦ Subtype.ext h
  have palettes := registered_room_palettes_from_count site phase wave origins d
    (fun t : ↥cuts ↦ t.val.2) cover (fun t ↦ t.val.1) masksAt sub occupied
  exact registered_missing_on_partition (q:=q) j β basis site phase wave r m cost inverse kernel
    origins d (fun t : ↥cuts ↦ t.val.2) cover (fun t ↦ t.val.1) masksAt sub material
    masksOn unique overlap carry small collar fits size palettes many loss price cap width half
    primary bound owner gap tiny meanFree prepaid fails

theorem registered_receiver_failure_on (material : Bool)
    {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
    {Fstar : M → E (criticalDim n)} {σ : ℝ} {state : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r state)
    (same : site.amplitude = state.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (tiny : ∀ t : Fin 3, site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount (bound t) (gap t))
    (meanFree : (cost.mean 0).loss = 0)
    (prepaid : ∀ l : Fin 2, 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount ((ownerPrice material)*owner l) (par₀).η)
    (fails : ¬ ∃ V₂ V₃ V₄ : Weight,
      solution₀ 0 U U U V₂ ∧ solution₀ 1 U V₂ U V₃ ∧ solution₀ 2 U V₂ V₃ V₄) :
    registeredReceiverFailureOn (q:=q) j β basis site phase wave r m cost inverse kernel cover material bound owner gap := by
  exact (registered_receiver_failures (q:=q) j β basis site phase wave r m cost inverse kernel cover
    material std same exp carry many loss price cap width half primary bound owner gap tiny meanFree prepaid fails).2

theorem registered_receiver_failure
    {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
    {Fstar : M → E (criticalDim n)} {σ : ℝ} {state : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r state)
    (same : site.amplitude = state.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (carry : ∀ u, tsupport (site.atlas.part u) ⊆ site.window u)
    (many : cover.countRate ≤ cost.primaryCount.coefficient) (loss : (cover.loss:ℝ) ≤ lossₕ)
    (price : ∀ t : Fin 3, mixedModeFitsFour (q:=q) j β basis (site.withMaterialPhases phase wave)
      (buf₀ t) (prate₀ t) (grade₀ t) depthₛ t cover.countRate cover.loss)
    (cap : site.amplitude ≤ limit₀)
    (width : site.exponent = blockExponent r + 2*(par₀).β)
    (half : site.amplitude^(par₀).η ≤ 1/2)
    (primary : ∀ k : Fin 3, windowAt U 0 k)
    (bound : Fin 3 → ℝ≥0) (owner : Fin 2 → ℝ≥0) (gap : Fin 3 → Pos)
    (tiny : ∀ t : Fin 3, site.amplitude ≤ registeredPacketCap «ι» n cost.primaryCount (bound t) (gap t))
    (meanFree : (cost.mean 0).loss = 0)
    (prepaid : ∀ l : Fin 2, 1 ≤ (cost.mean l).coefficient ∧
      site.amplitude ≤ registeredHarmonicCap «ι» n cost.primaryCount (paidₕ*owner l) (par₀).η)
    (fails : ¬ ∃ V₂ V₃ V₄ : Weight,
      solution₀ 0 U U U V₂ ∧ solution₀ 1 U V₂ U V₃ ∧ solution₀ 2 U V₂ V₃ V₄) :
    registeredReceiverFailure (q:=q) j β basis site phase wave r m cost inverse kernel cover bound owner gap := by
  exact registered_receiver_failure_on (q:=q) j β basis site phase wave r m cost inverse kernel cover
    false std same exp carry many loss price cap width half primary bound owner gap tiny meanFree prepaid fails

#print axioms registeredRoomPalettes
#print axioms registeredWideWindow
#print axioms registered_room_palettes_from_wide
#print axioms registered_ordered_chain_by_rooms
#print axioms registeredAssignedFailure
#print axioms registered_receiver_failures
#print axioms registeredMissingReadingsOn
#print axioms registeredReceiverFailureOn
#print axioms registered_receiver_failure_on
#print axioms registeredMissingReadings
#print axioms registeredReceiverFailure
#print axioms registered_receiver_failure

end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
