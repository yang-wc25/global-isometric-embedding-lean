import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # The fixed fine exponent survives selection

A common reference exponent is chosen before the angular tests.
Keep it through the material word receipt. The point tables can then
read every retained lower velocity on the exact fine window, without
extending a fine observation to a larger coarse window.
-/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  {L : MixedPhysicalSite κ «ι» n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
local notation "X" => E n
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Restrict the charged receiver to the actual inverse order before choosing
the kernel chart. Only selected mixed labels request a receiver. An all-pure
spectrum does not require an inhabitant of the type of geometric words. -/
theorem history_fine_words
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody L.atlas L.center L.scale o b (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask L.atlas L.center L.scale o b (G.origin t) (index t))
    (carry : ∀ u, tsupport (L.atlas.part u) ⊆ L.window u)
    (collar : 2*materialGridRadius n b ≤ L.atlas.radius)
    (size : ∀ Δ : ℝ, L.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*Δ →
      materialGridRadius n b ≤ (commonMaterialSpectralFraction
        (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)):ℝ)*Δ)
    {N high : ℕ} (lower : N ≤ high) :
    let key := mixedGridLabel G.labels
    let cut := mixedGridCell G.labels
    let many := fun a : Fin G.count ↦ 2 ≤ (key a).support.card
    let owner := fun a ↦ G.origin (cut a)
    let center := fun a ↦ nativeGridCenter (o (owner a)) b (index (cut a))
    (∀ a, many a → Metric.closedBall (center a) (materialGridRadius n b) ⊆ L.obs (owner a) →
      ∃ Δ : ℝ, Δ ≤ 1 ∧
        L.amplitude^P.detLoss ≤ (cost.det i:ℝ)*Δ ∧
        Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse i) (kernel i) high
          (owner a) (key a) (center a) (materialGridRadius n b) (blockExponent r + 2*P.β) Δ)) →
    (∀ a, (key a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (κ →₀ ℤ) → Word, ∀ a, many a →
      let W := mixedGridWord L G.labels G.origin geometry a
      (MaterialGridKernelCosts.rates basis (inverse i)).buffered.words j β basis
        ({W.blank with seed := 1} : Word) (L.chart (owner a)) L.G L.slope L.amplitude N ∧
      W.domain ∩ tsupport (fun y ↦ G.partition (cut a) ((L.chart (owner a)).symm y)) ⊆ W.outerBody ∧
      G.body (cut a) ⊆ W.domain ∧ (L.chart (owner a)).symm '' W.outerBody ⊆ L.window (owner a) ∧
      W.exponent = blockExponent r + 2*P.β ∧
      L.amplitude^P.detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cut a) := by
  classical
  intro key cut many owner center source
  by_cases existsMixed : ∃ a, many a
  · right
    obtain ⟨first,hfirst⟩ := existsMixed
    have get (a : Fin G.count) (ha : many a) :
        ∃ W : Word, ({W with
          source := owner a
          label := key a
          phase := L.phase (owner a)
          wavelength := L.wavelength (owner a)} : Word) = W ∧
          (MaterialGridKernelCosts.rates basis (inverse i)).buffered.words j β basis
            ({W.blank with seed := 1} : Word) (L.chart (owner a)) L.G L.slope L.amplitude N ∧
          W.domain ∩ tsupport (fun y ↦ G.partition (cut a) ((L.chart (owner a)).symm y)) ⊆ W.outerBody ∧
          G.body (cut a) ⊆ W.domain ∧ (L.chart (owner a)).symm '' W.outerBody ⊆ L.window (owner a) ∧
          W.exponent = blockExponent r + 2*P.β ∧
          L.amplitude^P.detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cut a) := by
      have selected : key a ∈ selectedReturnWordSet (G.palette (cut a)) (i.val+2)
          (G.body (cut a)) (L.forcing U V Z i (owner a)) := (mixedGridIndex G.labels a).2.property
      obtain ⟨_,_,mass,z,hz,_⟩ := selectedReturnWordSet_spec selected
      rw [body] at hz
      have seen := physicalGrid_closedBall_observed L o b (owner a) (index (cut a)) ⟨z,hz⟩ collar
      let x := blockExponent r + 2*P.β
      obtain ⟨Δ,unit,floor,⟨src⟩⟩ := source a ha seen
      have pos := pos_of_mul_pos_right ((Real.rpow_pos_of_pos L.positive _).trans_le floor) (cost.det i).2
      have fit := size Δ (floor.trans (mul_le_mul_of_nonneg_right
        (le_commonMaterialDeterminantPrice cost.determinant i) pos.le))
      let low : MaterialGridCarrierSource (q:=q) L j β basis (inverse i) (kernel i) N
          (owner a) (key a) (center a) (materialGridRadius n b) x Δ :=
        {src with
          phaseJets := fun k hk bound ↦ src.phaseJets k hk (bound.trans lower)
          material := src.material.lower lower}
      obtain ⟨W,receipt⟩ := exists_materialGridWordReceipt L j β basis (inverse i) (kernel i) N o b
        (owner a) (index (cut a)) (key a) x Δ pos unit
        (mass.trans (by exact_mod_cast (show i.val+2 ≤ 4 by omega)))
        (fit.trans (mul_le_mul_of_nonneg_right (commonMaterialSpectralFraction_le
          (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)) i) pos.le)) low
      refine ⟨W,receipt.registered,receipt.raw,?_,?_,?_,?_,?_,?_⟩
      · have masks : (fun y ↦ G.partition (cut a) ((L.chart (owner a)).symm y)) =
            physicalGridMask L.atlas L.center L.scale o b (owner a) (index (cut a)) ∘
              ((L.chart (owner a)).symm : X → M) := by
          funext y
          exact congrFun (mask (cut a)) _
        rw [masks]
        exact receipt.maskSupport
      · have sub := receipt.solving
        rw [receipt.samples] at sub
        rw [body]
        exact sub
      · rw [receipt.physicalSupport]
        exact (physicalGridMask_tsupport L.atlas L.center L.scale o b _ _).trans (carry _)
      · exact receipt.exponent
      · rw [receipt.determinant]
        exact cost.buffered_floor i floor
      · rw [body]
        exact receipt.samples
    let pick := fun a ha ↦ (get a ha).choose
    let tag := fun a ↦ (cut a,key a)
    let geometry := fun (t : Cut) (l : κ →₀ ℤ) ↦ if h : ∃ a, many a ∧ tag a = (t,l) then
      pick h.choose h.choose_spec.1 else pick first hfirst
    refine ⟨geometry,?_⟩
    intro a ha W
    have hit : ∃ u, many u ∧ tag u = (cut a,key a) := ⟨a,ha,rfl⟩
    have eq : hit.choose = a := mixedGridCell_label_injective G.labels hit.choose_spec.2
    have same : geometry (cut a) (key a) = pick a ha := by
      simp only [geometry,dif_pos hit]
      have equal : (⟨hit.choose,hit.choose_spec.1⟩ : {u // many u}) = ⟨a,ha⟩ := Subtype.ext eq
      exact congrArg (fun u : {u // many u} ↦ pick u.val u.property) equal
    obtain ⟨reg,raw,supp,inside,window,kind,floor,samples⟩ := (get a ha).choose_spec
    have installed : W = pick a ha := by
      change ({geometry (cut a) (key a) with
        source := owner a
        label := key a
        phase := L.phase (owner a)
        wavelength := L.wavelength (owner a)} : Word) = pick a ha
      rw [same]
      exact reg
    rw [installed]
    exact ⟨raw,supp,inside,window,kind,floor,samples⟩
  · left
    intro a
    exact Nat.le_of_not_gt (fun h ↦ existsMixed ⟨a,h⟩)

#print axioms history_fine_words

/-- Consume the selected cell's paid carrier at the installed mesh. The
reference, source geometry and sample body are the ones read by the next
split; no carrier at the smaller grid is substituted. -/
theorem history_fine_blanks_of_paid_carrier
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (stable : MaterialGridKernelCosts.rates basis (inverse i) = inverse i)
    (cost : NativeGridSeedCosts) {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (o : «ι» → X) (b : {t : ℝ // 0 < t}) (index : Cut → Fin n → ℤ)
    (body : ∀ t, G.body t = physicalGridSourceBody L.atlas L.center L.scale o b (G.origin t) (index t))
    (mask : ∀ t, (G.partition t : M → ℝ) = physicalGridMask L.atlas L.center L.scale o b (G.origin t) (index t))
    (carry : ∀ u, tsupport (L.atlas.part u) ⊆ L.window u)
    (collar : 2*materialGridRadius n b ≤ L.atlas.radius)
    (size : ∀ Δ : ℝ, L.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*Δ →
      materialGridRadius n b ≤ (commonMaterialSpectralFraction
        (fun k ↦ (kernel k).spectralFraction j β basis (inverse k)):ℝ)*Δ)
    {N high : ℕ} (lower : N ≤ high) {Δ : ℝ} (unit : Δ ≤ 1)
    (floor : L.amplitude^P.detLoss ≤ (cost.det i:ℝ)*Δ)
    (carrier : ∀ c : Cut,
      let z := nativeGridCenter (o (G.origin c)) b (index c)
      Metric.closedBall z (materialGridRadius n b) ⊆ L.obs (G.origin c) →
      ∀ l ∈ G.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q:=q) L j β basis (inverse i) (kernel i) high
        (G.origin c) l z (materialGridRadius n b) (blockExponent r + 2*P.β) Δ)) :
    let key := mixedGridLabel G.labels
    let cut := mixedGridCell G.labels
    let many := fun a : Fin G.count ↦ 2 ≤ (key a).support.card
    let owner := fun a ↦ G.origin (cut a)
    (∀ a, (key a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (κ →₀ ℤ) → Word, ∀ a, many a →
      let W := mixedGridWord L G.labels G.origin geometry a
      (inverse i).buffered.words j β basis
        ({W.blank with seed := 1} : Word) (L.chart (owner a)) L.G L.slope L.amplitude N ∧
      W.domain ∩ tsupport (fun y ↦ G.partition (cut a) ((L.chart (owner a)).symm y)) ⊆ W.outerBody ∧
      G.body (cut a) ⊆ W.domain ∧ (L.chart (owner a)).symm '' W.outerBody ⊆ L.window (owner a) ∧
      W.exponent = blockExponent r + 2*P.β ∧
      L.amplitude^P.detLoss ≤ (cost.buffered.det i:ℝ)*W.determinant ∧ W.samples = G.body (cut a) := by
  intro key cut many owner
  have purchased := history_fine_words (q:=q) G j β basis inverse kernel cost P
    o b index body mask carry collar size (N:=N) (high:=high) lower (by
      intro a ha seen
      have chosen : key a ∈ G.labels (cut a) := (mixedGridIndex G.labels a).2.property
      exact ⟨Δ,unit,floor,carrier (cut a) seen (key a) chosen ha⟩)
  rcases purchased with pure | ⟨shape,rows⟩
  · exact Or.inl pure
  · refine Or.inr ⟨shape,fun a ha => ?_⟩
    have paid := rows a ha
    exact ⟨by simpa only [stable] using paid.1,paid.2⟩

#print axioms history_fine_blanks_of_paid_carrier
end CriticalEmbedding.Convergence
