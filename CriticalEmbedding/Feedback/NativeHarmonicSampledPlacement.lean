import CriticalEmbedding.Feedback.ActualTerminalError

/-!
# Place the sampled stresses with a single forced row

The edge set is any finite type with a designated first member. In the
sampled owner it is a dependent sum over arrivals of different lengths.
The full folded row enters the first edge once. Only the sum of the
projected homogeneous responses is measured against that row.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport
open Installation Correction.Phase1 Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open Correction.IntegerCarriers GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem sampled_edge_sum (first : κ) (p full projected : ℂ)
    (u v : κ → ℝ) (signal : κ → ℂ)
    (read : ∀ i, (u i : ℂ)+Complex.I*(v i : ℂ) =
      (if i = first then p*(full-projected) else 0)+2*signal i) :
    ((∑ i, u i : ℝ) : ℂ)+Complex.I*((∑ i, v i : ℝ) : ℂ)-p*full =
      2*(∑ i, signal i)-p*projected := by
  rw [Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    funext read,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

private theorem sampled_sum_support {TargetSpace DomainSpace : Type*} [TopologicalSpace TargetSpace] [T2Space TargetSpace]
    [TopologicalSpace DomainSpace] {V : Type*} [AddCommMonoid V] (f : DomainSpace → TargetSpace) {K : Set DomainSpace}
    (compact : IsCompact K) (smooth : ContinuousOn f K)
    (U : κ → TargetSpace → V) (covered : ∀ i, tsupport (U i) ⊆ f '' K) :
    tsupport (∑ i, U i) ⊆ f '' K := by
  apply closure_minimal _ (compact.image_of_continuousOn smooth).isClosed
  intro x hx
  by_contra off
  apply hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun i _ =>
    image_eq_zero_of_notMem_tsupport (fun hit => off (covered i hit)))

variable {n qFrame : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E qFrame
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {t : ℝ // 0 < t}

/-- The observation domain can shrink without changing any of the
rows or prices on the paid physical set. -/
private theorem sampled_row_restriction
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q}
    {Ω Z O : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (sub : O ⊆ Ω) :
    PhysicalSourceRowGeometry j μ G frame strength O Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ :=
  { smooth := geo.smooth.mono sub
    immersion := fun x hx => geo.immersion x (sub hx)
    gram := geo.gram
    position := geo.position
    rowSmooth := geo.rowSmooth.mono sub
    onto := fun x hx => geo.onto x (sub hx)
    reading := fun x hx => geo.reading x (sub hx)
    normal := fun x hx => geo.normal x (sub hx)
    components := fun i => (geo.components i).mono sub
    rows := geo.rows
    frameSmooth := geo.frameSmooth.mono sub
    strengthSmooth := geo.strengthSmooth.mono sub
    inverse := geo.inverse
    frameJets := geo.frameJets }

/-- A family of actual registered representatives and the paid real
error tensor of its physical sum. The projection estimate is assumed
only for the whole signal, so cancellation across edges is retained. -/
theorem native_sampled_real_strain
    (first : κ) (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (e : OpenPartialHomeomorph M X) (chart : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) {μ : ℝ} (nonzero : μ ≠ 0)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X) (actual : X → ℂ)
    (A B : κ → SchwartzMap X ℂ) (a b : κ → SchwartzMap X (StrongDual ℝ X))
    (gate : κ → X → ℝ) (rows : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    {Ω Z O K : Set X} (op : IsOpen O) (sub : O ⊆ Ω) (inside : O ⊆ e.target)
    (compact : IsCompact K) (carried : K ⊆ O)
    (reg : ∀ i, ContDiff ℝ ∞ (gate i)) (closed : ∀ i, HasCompactSupport (gate i))
    (held : ∀ i, tsupport (gate i) ⊆ K)
    (phase : ContDiffOn ℝ ∞ actual O)
    (re : ContDiffOn ℝ ∞ rows.1 O) (im : ContDiffOn ℝ ∞ rows.2 O)
    (off : ∀ z ∈ O, z ∉ tsupport (gate first) → rows.1 z = 0 ∧ rows.2 z = 0)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord J : ℕ} {price : ℝ} (pn : 0 ≤ price) :
    let G := F ∘ (e.symm : X → M)
    let shape := physicalMaterialShapeRow j μ G frame strength
    let proj := fun z => metricKernelProjection met (shape z)
    let width : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let cov := fun i => ordinaryReturnCovectors c d β actual (A i) (B i) (a i) (b i)
    let once := fun (T : X → StrongDual ℝ S) (i : κ) => if i = first then T else 0
    let row := fun z v => (rows.1 z v : ℂ)+Complex.I*(rows.2 z v : ℂ)
    let signal := fun i z v =>
      (homogeneousStress j G (fun w => gate i w • (cov i w).1) z v : ℂ) +
        Complex.I*(homogeneousStress j G (fun w => gate i w • (cov i w).2) z v : ℂ)
    let bill := registeredTerminalReaderPrice j 1*price
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    (∀ v : S, ForcingJet J width O O
      (fun z => 2*(∑ i, signal i z (proj z v))-actual z*row z (proj z v)) (price*‖v‖)) →
    ∃ (U V : κ → M → Y) (err : X → ChartForm X),
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
      (∀ i, tsupport (U i) ⊆ e.symm '' tsupport (gate i)) ∧
      (∀ i, tsupport (V i) ⊆ e.symm '' tsupport (gate i)) ∧
      (∀ i, RegisteredSlotRepresentatives j met μ G frame strength e O
        (gate i) (cov i) actual (once rows.1 i) (once rows.2 i) (U i) (V i)) ∧
      tsupport (∑ i, U i) ⊆ e.symm '' K ∧ tsupport (∑ i, V i) ⊆ e.symm '' K ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, V i) ∧
      0 ≤ bill ∧ ContDiffOn ℝ ∞ err O ∧
      (∀ z ∈ O, ∀ u v : X,
        quarticPacketComponent e u v (linearStrain (I:=IM) μ F (∑ i, U i)) z -
          (actual z * integerReturnPrincipal j rows u v z).re = err z u v) ∧
      (∀ k ≤ J, ∀ u v : X, ForcingJet k width O O (fun z => err z u v) (bill*‖u‖*‖v‖)) ∧
      ForcingJet J width O O err bill := by
  intro G shape proj width cov once row signal bill geometry paid
  have geo := sampled_row_restriction geometry sub
  have regular (T : X → StrongDual ℝ S) (s : ContDiffOn ℝ ∞ T O) (i : κ) :
      ContDiffOn ℝ ∞ (once T i) O := by
    unfold once
    split
    · exact s
    · exact contDiffOn_const
  have outside (i : κ) (z : X) (hz : z ∈ O) (ho : z ∉ tsupport (gate i)) :
      once rows.1 i z = 0 ∧ once rows.2 i z = 0 := by
    by_cases eq : i = first
    · subst i
      simpa only [once,if_pos rfl] using off z hz ho
    · simp [once,eq]
  choose U V su sv ku kv rep read using fun (i : κ) =>
    registeredSlotCovectors_placed F smooth e chart j met positive nonzero c d β actual
      (A i) (B i) (a i) (b i) (gate i) (once rows.1 i) (once rows.2 i)
      frame strength op inside (closed i) ((held i).trans carried) Subset.rfl (outside i)
      phase (reg i).contDiffOn (regular _ re i) (regular _ im i) geo
  have terrain := e.symm.continuousOn.mono (carried.trans inside)
  have supportU := sampled_sum_support (e.symm : X → M) compact terrain U
    (fun i => (ku i).trans (Set.image_mono (held i)))
  have supportV := sampled_sum_support (e.symm : X → M) compact terrain V
    (fun i => (kv i).trans (Set.image_mono (held i)))
  have ur := finite_normal_mean_strain Finset.univ (fun i => ⟨U i,su i⟩) F μ
  have vr := finite_normal_mean_strain Finset.univ (fun i => ⟨V i,sv i⟩) F μ
  have receipt := registered_terminal_real_strain j e μ F (∑ i, U i) (∑ i, V i)
    op rows actual (J:=J) d zero_le_one pn
  suffices charge : 0 ≤ bill ∧ ∃ err : X → ChartForm X,
      ContDiffOn ℝ ∞ err O ∧
      (∀ z ∈ O, ∀ u v : X,
        quarticPacketComponent e u v (linearStrain (I:=IM) μ F (∑ i, U i)) z -
          (actual z * integerReturnPrincipal j rows u v z).re = err z u v) ∧
      (∀ k ≤ J, ∀ u v : X, ForcingJet k width O O (fun z => err z u v) (bill*‖u‖*‖v‖)) ∧
      ForcingJet J width O O err bill by
    obtain ⟨nb,err,regularity,estimates⟩ := charge
    exact ⟨U,V,err,su,sv,ku,kv,rep,supportU,supportV,ur.1,vr.1,nb,regularity,estimates⟩
  apply receipt
  intro u w v
  rw [one_mul]
  refine ForcingJet.congr op Subset.rfl (paid v) ?_
  intro z hz
  let strain := fun f => quarticPacketComponent e u w (linearStrain (I:=IM) μ F f) z
  have sumU : strain (∑ i, U i) = ∑ i, strain (U i) :=
    ur.2 (e.symm z) (inverseChartTangent e z u) (inverseChartTangent e z w)
  have sumV : strain (∑ i, V i) = ∑ i, strain (V i) :=
    vr.2 (e.symm z) (inverseChartTangent e z u) (inverseChartTangent e z w)
  change (strain (∑ i, U i) : ℂ)+Complex.I*(strain (∑ i, V i) : ℂ)-actual z*row z v = _
  rw [sumU,sumV]
  refine sampled_edge_sum first (actual z) (row z v) (row z (proj z v))
    (fun i => strain (U i)) (fun i => strain (V i)) (fun i => signal i z (proj z v)) ?_
  intro i
  refine (read i z hz u w).trans ?_
  change actual z*((((once rows.1 i z v-once rows.1 i z (proj z v)) : ℝ) : ℂ) +
    Complex.I*(((once rows.2 i z v-once rows.2 i z (proj z v)) : ℝ) : ℂ)) +
    2*signal i z (proj z v) = _
  by_cases eq : i = first
  · simp only [once,if_pos eq,row,Complex.ofReal_sub]
    ring
  · simp [once,eq]

#print axioms native_sampled_real_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
