import CriticalEmbedding.SignedPencils.P03.ExactColumnElection

/-! # The common fixed-energy spray on the native measured columns -/

noncomputable section

set_option quotPrecheck false
namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule MeasureTheory Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.Endpoint
open CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped BigOperators Classical ContDiff MeasureTheory InnerProductSpace
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

variable {«ι» E H M EY HY Y Mark : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]

variable {n : ℕ} {V Z : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

local notation "Idx" => Fin (Nat.choose (n+1) 2)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Raw" => RealChartSpace (finrank ℝ («ι» → Col N))


/-- Elect a single true fixed-energy rotation on the whole compact mark set.
The measured residual is formed directly from the exact first harmonic
readings. The second readings supply the raw normal directions. -/
theorem ae_original_spray_exact_columns_of_range {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (K : Set Mark) (hK : IsCompact K) (f : M → Eu N) («π» : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x)) (hπ : ContMDiff IY IM ∞ «π»)
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (hnA : ∀ y i u, A i y u∈normalSpace (I := IM) f («π» y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (slow : Mark → Y) (r : Mark → «ι» → Fin 2 → Eu 4)
    (angle : Mark → «ι» → Real.Angle) (riesz : «ι» → Real.Angle → Eu 4)
    (hvalue : ∀ a∈K, ∀ i, r a i 0=riesz i (angle a i))
    (hslow : ContinuousOn slow K) (hr : ∀ i k, ContinuousOn (fun z => r z i k) K)
    (hlin : ∀ z∈K, ∀ i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z∈K, ∀ i, χ i (slow z)=1)
    (hrank : ∀ z∈K, ∀ i, 3≤finrank ℝ (((A i (slow z)).codRestrict (normalSpace (I := IM) f («π» (slow z)))
      (hnA (slow z) i)).toLinearMap.range))

    (coord : ∀ z, normalSpace (I := IM) f («π» (slow z)) ≃L[ℝ] V) (basis : Basis (Fin n) ℝ Cov)
    (held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (frame : Mark → Z →L[ℝ] PencilStressCoordinates n)
    (href : ∀ a∈K, (frame a).range=(held a).ker)
    (β : Mark → «ι» → Cov) (mask : Mark → «ι» → ℝ) (hb : 1≤b)
    (hfee : ∀ a∈K, e+b≤(Finset.univ.filter fun i => mask a i≠0).card+1)
    (herase : ∀ a∈K, ∀ L : Finset «ι», L.card=e → (∀ i∈L, mask a i≠0) →
      span ℝ (heldCubicSquare (measuredHeldForms basis (held a)) (span ℝ (range (β a)))
        (measuredTerminalLabel (β a)) (mask a) '' (L : Set «ι»))=⊤)
    (hZ : finrank ℝ Z=n+(n-1)) (hV : finrank ℝ V=n-1) (hdm : finrank ℝ Mark≤n+1+n/20) (hl : l≤n/20)
    (U : Set Mark) (hU : IsOpen U) (hKU : K⊆U)
    (hJsm : ContDiffOn ℝ ∞ frame U) (hβ : ∀ i, ContDiffOn ℝ ∞ (fun a => β a i) U)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun a => mask a i) U) :
    let seed := fun y i => ((A i y).codRestrict (normalSpace (I := IM) f («π» y)) (hnA y i)).toLinearMap
    (∀ a∈K, Function.Surjective (CriticalEmbedding.Stress.Phase1.compression
      (V := fun _ : Y => PencilStressCoordinates n) slow held
      (fun z i => (mask z i • measuredSquareRow basis (β z i)).toLinearMap) seed angle riesz a)) →
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f «π» R χ A
    ∀ hΩ : ∀ q y i x, Ω q y i x∈normalSpace (I := IM) f («π» y),
    let G := fun (k : Fin 2) (w : Raw × Mark) i => coord w.2
      ⟨Ω (originalSprayRawDecode «ι» N w.1) (slow w.2) i (r w.2 i k),hΩ _ _ _ _⟩
    (∀ k, ContDiffOn ℝ ∞ (G k) (univ ×ˢ U)) →
    ∃ δ > (0 : ℝ), ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) δ → ∀ a∈K,
      measuredSignedPatchConclusion (measuredHeldForms basis (held a))
        (measuredHeldResidual basis (held a) ((exactColumnResidual basis (β a) (mask a) (G 0 (u,a))).toLinearMap.domRestrict (held a).ker))
        (β a) (mask a) n J b e l := by
  classical
  have hlarge := (Classical.choose_spec (absolute_measured_group_costs c hc) n hn J hJ).1
  have hinjf (a : Mark) (ha : a ∈ K) : Function.Injective (frame a) :=
    measured_frame_injective_of_range (n := n) (by omega) hZ (held a) (frame a) (href a ha)
  intro seed hseed Ω hΩ G hG
  have spec := referenceNormalSprayGlobalFamily_spec (I := IM) (IY := IY) f «π» R χ A hf hinj hπ hR hRs hχ hA
    hnA henergy (fun a : K => slow a) (fun a : K => r a) (fun a => hlin a a.property)
    (fun a => hplateau a a.property) (fun a => hrank a a.property)
  have hzero (y : Y) (i : «ι») : Ω 0 y i=A i y := spec.2.1 y i
  obtain ⟨_,ρ,hρ,hgraph⟩ := original_spray_graph_closed_ball (V := V) K hK f «π» R χ A hf hinj hπ
    hR hRs hχ hA hnA henergy slow r hslow hr hlin hplateau hrank
  let C := exactColumnCompression basis frame β mask (G 0)
  have detect (a : Mark) (ha : a∈K) := (original_spray_row_data_of_measured_erasure hb
    basis (held a) (frame a) (hinjf a ha) (href a ha) (β a) (mask a) (hfee a ha) (herase a ha)).1
  have hC₀ (a : Mark) (ha : a∈K) : Function.Surjective (C (0,a)) := by
    have eq (i : «ι») : G 0 (0,a) i=coord a (seed (slow a) i (riesz i (angle a i))) := by
      apply congrArg (coord a)
      apply Subtype.ext
      change Ω (originalSprayRawDecode «ι» N 0) (slow a) i (r a i 0)=A i (slow a) (riesz i (angle a i))
      rw [map_zero,hzero,hvalue a ha i]
    have hfun : (C (0,a) : Z → V) = ∑ i, ⇑((originalMaskedSquareRow basis (frame a) (β a) (mask a) i).smulRight (G 0 (0,a) i)) := by
      funext x; simp [C, exactColumnCompression]
    rw [hfun]
    simp_rw [eq]
    exact (phaseOne_masked_square_seed_iff slow held (fun _ => basis) β mask seed angle riesz a
      (frame a) (href a ha) (coord a).toLinearEquiv).mp (hseed a ha)
  obtain ⟨δ,hδ,he⟩ := ae_exact_columns_on_compact (b := b) (e := e) c hc hn hJ basis K U hK hU hKU held frame β mask
    hJsm hβ hmask href hinjf hZ hV hdm hl C (G 1)
    (exactColumnCompression_smooth basis frame β mask (G 0) U hJsm hβ hmask (hG 0)) (hG 1)
    hC₀ ρ hρ (fun q hq a ha B hB hp =>
      hgraph q hq a ha (coord a) Z (originalMaskedSquareRow basis (frame a) (β a) (mask a))
        (detect a ha) B hB hp)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with u hu
  intro hub a ha
  have h := hu hub a ha
  rw [← exactColumnResidual_on_held basis (held a) frame β mask (G 0) (u,a) (href a ha) (hinjf a ha)]
  exact h

/-- The compact spray election for a supplied injective frame. -/
theorem ae_original_spray_exact_columns {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (K : Set Mark) (hK : IsCompact K) (f : M → Eu N) («π» : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x)) (hπ : ContMDiff IY IM ∞ «π»)
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (hnA : ∀ y i u, A i y u∈normalSpace (I := IM) f («π» y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (slow : Mark → Y) (r : Mark → «ι» → Fin 2 → Eu 4)
    (angle : Mark → «ι» → Real.Angle) (riesz : «ι» → Real.Angle → Eu 4)
    (hvalue : ∀ a∈K, ∀ i, r a i 0=riesz i (angle a i))
    (hslow : ContinuousOn slow K) (hr : ∀ i k, ContinuousOn (fun z => r z i k) K)
    (hlin : ∀ z∈K, ∀ i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z∈K, ∀ i, χ i (slow z)=1)
    (hrank : ∀ z∈K, ∀ i, 3≤finrank ℝ (((A i (slow z)).codRestrict (normalSpace (I := IM) f («π» (slow z)))
      (hnA (slow z) i)).toLinearMap.range))

    (coord : ∀ z, normalSpace (I := IM) f («π» (slow z)) ≃L[ℝ] V) (basis : Basis (Fin n) ℝ Cov)
    (held : Mark → PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (frame : Mark → Z →L[ℝ] PencilStressCoordinates n)
    (href : ∀ a∈K, (frame a).range=(held a).ker) (hinjf : ∀ a∈K, Function.Injective (frame a))
    (β : Mark → «ι» → Cov) (mask : Mark → «ι» → ℝ) (hb : 1≤b)
    (hfee : ∀ a∈K, e+b≤(Finset.univ.filter fun i => mask a i≠0).card+1)
    (herase : ∀ a∈K, ∀ L : Finset «ι», L.card=e → (∀ i∈L, mask a i≠0) →
      span ℝ (heldCubicSquare (measuredHeldForms basis (held a)) (span ℝ (range (β a)))
        (measuredTerminalLabel (β a)) (mask a) '' (L : Set «ι»))=⊤)
    (hZ : finrank ℝ Z=n+(n-1)) (hV : finrank ℝ V=n-1) (hdm : finrank ℝ Mark≤n+1+n/20) (hl : l≤n/20)
    (U : Set Mark) (hU : IsOpen U) (hKU : K⊆U)
    (hJsm : ContDiffOn ℝ ∞ frame U) (hβ : ∀ i, ContDiffOn ℝ ∞ (fun a => β a i) U)
    (hmask : ∀ i, ContDiffOn ℝ ∞ (fun a => mask a i) U) :
    let seed := fun y i => ((A i y).codRestrict (normalSpace (I := IM) f («π» y)) (hnA y i)).toLinearMap
    (∀ a∈K, Function.Surjective (CriticalEmbedding.Stress.Phase1.compression
      (V := fun _ : Y => PencilStressCoordinates n) slow held
      (fun z i => (mask z i • measuredSquareRow basis (β z i)).toLinearMap) seed angle riesz a)) →
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f «π» R χ A
    ∀ hΩ : ∀ q y i x, Ω q y i x∈normalSpace (I := IM) f («π» y),
    let G := fun (k : Fin 2) (w : Raw × Mark) i => coord w.2
      ⟨Ω (originalSprayRawDecode «ι» N w.1) (slow w.2) i (r w.2 i k),hΩ _ _ _ _⟩
    (∀ k, ContDiffOn ℝ ∞ (G k) (univ ×ˢ U)) →
    ∃ δ > (0 : ℝ), ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) δ → ∀ a∈K,
      measuredSignedPatchConclusion (measuredHeldForms basis (held a))
        (measuredHeldResidual basis (held a) ((exactColumnResidual basis (β a) (mask a) (G 0 (u,a))).toLinearMap.domRestrict (held a).ker))
        (β a) (mask a) n J b e l :=
  ae_original_spray_exact_columns_of_range c hc hn hJ K hK f «π» R χ A hf hinj hπ hR hRs hχ hA
    hnA henergy slow r angle riesz hvalue hslow hr hlin hplateau hrank coord basis held frame href
    β mask hb hfee herase hZ hV hdm hl U hU hKU hJsm hβ hmask

end CriticalEmbedding.SignedPencils.P03
#print axioms CriticalEmbedding.SignedPencils.P03.ae_original_spray_exact_columns
