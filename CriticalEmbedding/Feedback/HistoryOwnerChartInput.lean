import CriticalEmbedding.Feedback.HistoryOwnerChartRows

/-! The physical grid mask in the actual chart of the retained letter.

The composition fee is fixed by the derivative order and the transition
bound. It does not select a new mask, chart, field, sampling set or width.
The resulting two stress rows retain the original cell and signed word.
-/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- One explicit fee pays every derivative through the original order. -/
def historyCompositionPrice (N : ℕ) (T : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), (k.factorial : ℝ)*T^k

theorem historyCompositionPrice_nonneg (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ historyCompositionPrice N T := by
  unfold historyCompositionPrice
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hT _))

/-- Compose at the same physical width. At order k the common unweighted
bound C/ell^k pays all lower source derivatives, and ell^k then cancels.
Thus the price has no inverse power of the mesh or the observation width. -/
theorem ForcingJet.history_comp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {ell : Pos} {U Ω Z : Set X} {f : X → V} {C T : ℝ}
    (openU : IsOpen U) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (R : X → X) (reg : ContDiffOn ℝ ∞ R Ω) (maps : MapsTo R Ω U)
    (one : (ell : ℝ) ≤ 1) (positive : 0 ≤ T)
    (transition : ∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N →
      ‖iteratedFDeriv ℝ k R z‖ ≤ T^k)
    (source : ForcingJet N ell U (R '' Z) f C) :
    ForcingJet N ell Ω Z (f ∘ R) (historyCompositionPrice N T*C) := by
  have smooth : ContDiffOn ℝ ∞ (f ∘ R) Ω := source.smooth.comp reg maps
  refine ⟨smooth,smooth.of_le (by simp),
    mul_nonneg (historyCompositionPrice_nonneg N positive) source.budget.2.1,?_⟩
  intro k hk z hz
  let P := C/(ell : ℝ)^k
  have pos : 0 < (ell : ℝ)^k := pow_pos ell.property k
  have outer (q : ℕ) (hq : q ≤ k) :
      ‖iteratedFDerivWithin ℝ q f U (R z)‖ ≤ P := by
    rw [iteratedFDerivWithin_of_isOpen q openU (maps (inside hz))]
    apply (le_div_iff₀ pos).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one ell.property.le one hq) (norm_nonneg _)).trans
        (source.budget.2.2 q (hq.trans hk) (R z) ⟨z,hz,rfl⟩)
  have compose : ‖iteratedFDeriv ℝ k (f ∘ R) z‖ ≤
      ((k.factorial : ℝ)*T^k)*P := by
    rw [← iteratedFDerivWithin_of_isOpen k openΩ (inside hz)]
    have bd := norm_iteratedFDerivWithin_comp_le source.smooth reg (n := k) (by simp)
      openU.uniqueDiffOn openΩ.uniqueDiffOn maps (inside hz) (C := P) («D» := T)
      (fun q hq => outer q hq) (fun q hq hqk => by
        rw [iteratedFDerivWithin_of_isOpen q openΩ (inside hz)]
        exact transition z hz q hq (hqk.trans hk))
    exact bd.trans_eq (by ring)
  have term : ((k.factorial : ℝ)*T^k) ≤ historyCompositionPrice N T :=
    Finset.single_le_sum
      (f := fun q : ℕ => (q.factorial : ℝ)*T^q)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg positive _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  calc
    (ell : ℝ)^k * ‖iteratedFDeriv ℝ k (f ∘ R) z‖ ≤
        (ell : ℝ)^k * (((k.factorial : ℝ)*T^k)*P) :=
      mul_le_mul_of_nonneg_left compose pos.le
    _ = ((k.factorial : ℝ)*T^k)*C := by dsimp only [P]; field_simp [pos.ne'] <;> ring
    _ ≤ historyCompositionPrice N T*C :=
      mul_le_mul_of_nonneg_right term source.budget.2.1

section Mask
variable {M κ idx : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [DecidableEq κ] [Fintype idx] [DecidableEq idx]
  (site : MixedPhysicalSite κ idx n M) (origins : idx → X) (mesh : Pos)
  (original owner : idx) (lattice : Fin n → ℤ)
local notation "ob" => site.chart original
local notation "own" => site.chart owner
local notation "raw" => physicalGridMask site.atlas site.center site.scale origins mesh original lattice
local notation "body" => physicalGridSourceBody site.atlas site.center site.scale origins mesh original lattice

/-- The original physical cutoff, read on the letter owner's overlap,
has an explicit early price and vanishes off the same pulled-back body. -/
theorem history_physical_owner_mask
    (N : ℕ) (ell : Pos) (small : (mesh : ℝ) ≤ 1) (fit : (ell : ℝ) ≤ mesh)
    (Ω Z : Set X) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (overlap : Ω ⊆ (own).target ∩ ((own).symm : X → M) ⁻¹' (ob).source)
    (T : ℝ) (positive : 0 ≤ T) :
    let R := (ob : M → X) ∘ ((own).symm : X → M)
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k) →
    ForcingJet N ell Ω Z (raw ∘ ((own).symm : X → M))
        (historyCompositionPrice N T*(carrierObservationCutoffPrice site.atlas N : ℝ)) ∧
      ∀ y ∈ Ω, y ∉ R ⁻¹' body → (raw ∘ ((own).symm : X → M)) y = 0 := by
  intro R transition
  have reg : ContDiffOn ℝ ∞ R Ω :=
    (maximalTransition_contDiffOn
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart original) _ _)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) _ _)).mono overlap
  have maps : MapsTo R Ω (ob).target := fun _ hy => (ob).map_source (overlap hy).2
  have native := normalMean_physical_mask_jets site origins mesh original lattice N ell
    small fit (ob).target (ob).open_target Subset.rfl
  have source : ForcingJet N ell (ob).target (R '' Z)
      (raw ∘ ((ob).symm : X → M)) (carrierObservationCutoffPrice site.atlas N) :=
    ⟨native.smooth,native.budget.1,native.budget.2.1,fun k hk z hz => by
      obtain ⟨y,hy,rfl⟩ := hz
      exact native.budget.2.2 k hk (R y) (maps (inside hy))⟩
  have same : EqOn (raw ∘ ((own).symm : X → M))
      ((raw ∘ ((ob).symm : X → M)) ∘ R) Ω := by
    intro y hy
    dsimp only [Function.comp_apply,R]
    rw [(ob).left_inv (overlap hy).2]
  have priced := ForcingJet.history_comp (ob).open_target openΩ inside R reg maps
    (fit.trans small) positive transition source
  refine ⟨ForcingJet.congr openΩ inside priced same,?_⟩
  intro y hy outside
  rw [same hy]
  exact (physicalGridMask_native_germ_off site origins mesh original lattice
    (maps hy) outside).eq_of_nhds

end Mask

section Input
variable {M κ idx Cut S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [DecidableEq κ] [Fintype idx] [DecidableEq idx] [Fintype Cut]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {U V W : MixedPhysicalWeight κ n M} {stage : Fin 3}
  (site : MixedPhysicalSite κ idx n M)
  (G : RegisteredGridSpectrum site U V W stage Cut)

private local instance ownerInputDualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ownerInputDualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
private local instance ownerInputFormNorm : NormedAddCommGroup (ChartForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ownerInputFormSpace : NormedSpace ℝ (ChartForm X) := inferInstance

/-- Build the actual two source rows in the independent solving chart.
The original physical mask supplies its own jets and zero set. The remaining
velocity tables and transition bounds are those of the same original data. -/
theorem RegisteredGridSpectrum.history_owner_word_input
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (owner : idx) (a : Fin G.count)
    (word : κ →₀ ℤ)
    (origins : idx → X) (mesh : Pos) (lattice : Fin n → ℤ)
    (physical : (G.partition (mixedGridCell G.labels a) : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origins mesh
        (G.origin (mixedGridCell G.labels a)) lattice)
    (N : ℕ) (ell : Pos) (small : (mesh : ℝ) ≤ 1) (fit : (ell : ℝ) ≤ mesh)
    (Ω Z : Set X) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (overlap : Ω ⊆ (site.chart owner).target ∩
      ((site.chart owner).symm : X → M) ⁻¹' (site.chart (G.origin (mixedGridCell G.labels a))).source)
    (p : Option (Fin U.weight.count) → ℝ) (q : Option (Fin V.weight.count) → ℝ)
    (r : Option (Fin W.weight.count) → ℝ) (T : ℝ) (positive : 0 ≤ T) :
    let original := G.origin (mixedGridCell G.labels a)
    let ob := site.chart original
    let own := site.chart owner
    let R := (ob : M → X) ∘ (own.symm : X → M)
    let body := R ⁻¹' physicalGridSourceBody site.atlas site.center site.scale
      origins mesh original lattice
    let ka := U.carriers (site.phase original) (site.wavelength original)
    let kb := V.carriers (site.phase original) (site.wavelength original)
    let kc := W.carriers (site.phase original) (site.wavelength original)
    let Q := quarticSourcePrice ka kb kc N p q r
    let P := historyCompositionPrice N T*(carrierObservationCutoffPrice site.atlas N : ℝ)
    let seed := (2 : ℝ)^N*P*(‖integerFeedbackStressRead tensor‖*
      (forcingTransitionPrice T N*(Q word stage+Q (-word) stage)))
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k) →
    FullVelocityJetTable
      (WeightCarrierTable.integer U.weight U.label (site.phase original) (site.wavelength original))
      ob N ell ob.target (R '' Z) p →
    (1 ≤ stage.val → FullVelocityJetTable
      (WeightCarrierTable.integer V.weight V.label (site.phase original) (site.wavelength original))
      ob N ell ob.target (R '' Z) q) →
    (2 ≤ stage.val → FullVelocityJetTable
      (WeightCarrierTable.integer W.weight W.label (site.phase original) (site.wavelength original))
      ob N ell ob.target (R '' Z) r) →
    IntegerReturnInput Ω Z body ell N seed
      (quarticFoldedSourceRows tensor ka kb kc own ob word stage
        (fun x => G.partition (mixedGridCell G.labels a) (own.symm x))) := by
  intro original ob own R body ka kb kc Q P seed transition first second third
  have cut := history_physical_owner_mask site origins mesh original owner lattice
    N ell small fit Ω Z openΩ inside overlap T positive
    (fun z hz k hk hN => transition z hz k hk (Nat.le_succ_of_le hN))
  let mask : X → ℝ := fun x => G.partition (mixedGridCell G.labels a) (own.symm x)
  have same : mask = physicalGridMask site.atlas site.center site.scale
      origins mesh original lattice ∘ (own.symm : X → M) := by
    funext x
    exact congrFun physical (own.symm x)
  have cutoff : ForcingJet N ell Ω Z mask P := by rw [same]; exact cut.1
  have off : ∀ y ∈ Ω, y ∉ body → mask y = 0 := by rw [same]; exact cut.2
  have reg : ContDiffOn ℝ ∞ R Ω :=
    (maximalTransition_contDiffOn
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart original) _ _)
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) _ _)).mono overlap
  have maps : MapsTo R Ω ob.target := fun _ hy => ob.map_source (overlap hy).2
  exact quarticFoldedSourceRows_input tensor ka kb kc own ob word stage mask
    N ell (fit.trans small) ob.target Ω Z body ob.open_target openΩ inside p q r T P
    positive cutoff off reg maps transition first second third

/-- The original signed grid label is the corresponding unchanged input. -/
theorem RegisteredGridSpectrum.history_owner_input
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (owner : idx) (a : Fin G.count)
    (origins : idx → X) (mesh : Pos) (lattice : Fin n → ℤ)
    (physical : (G.partition (mixedGridCell G.labels a) : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origins mesh
        (G.origin (mixedGridCell G.labels a)) lattice)
    (N : ℕ) (ell : Pos) (small : (mesh : ℝ) ≤ 1) (fit : (ell : ℝ) ≤ mesh)
    (Ω Z : Set X) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (overlap : Ω ⊆ (site.chart owner).target ∩
      ((site.chart owner).symm : X → M) ⁻¹' (site.chart (G.origin (mixedGridCell G.labels a))).source)
    (p : Option (Fin U.weight.count) → ℝ) (q : Option (Fin V.weight.count) → ℝ)
    (r : Option (Fin W.weight.count) → ℝ) (T : ℝ) (positive : 0 ≤ T) :
    let original := G.origin (mixedGridCell G.labels a)
    let ob := site.chart original
    let own := site.chart owner
    let R := (ob : M → X) ∘ (own.symm : X → M)
    let body := R ⁻¹' physicalGridSourceBody site.atlas site.center site.scale
      origins mesh original lattice
    let ka := U.carriers (site.phase original) (site.wavelength original)
    let kb := V.carriers (site.phase original) (site.wavelength original)
    let kc := W.carriers (site.phase original) (site.wavelength original)
    let Q := quarticSourcePrice ka kb kc N p q r
    let word := mixedGridLabel G.labels a
    let P := historyCompositionPrice N T*(carrierObservationCutoffPrice site.atlas N : ℝ)
    let seed := (2 : ℝ)^N*P*(‖integerFeedbackStressRead tensor‖*
      (forcingTransitionPrice T N*(Q word stage+Q (-word) stage)))
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k) →
    FullVelocityJetTable
      (WeightCarrierTable.integer U.weight U.label (site.phase original) (site.wavelength original))
      ob N ell ob.target (R '' Z) p →
    (1 ≤ stage.val → FullVelocityJetTable
      (WeightCarrierTable.integer V.weight V.label (site.phase original) (site.wavelength original))
      ob N ell ob.target (R '' Z) q) →
    (2 ≤ stage.val → FullVelocityJetTable
      (WeightCarrierTable.integer W.weight W.label (site.phase original) (site.wavelength original))
      ob N ell ob.target (R '' Z) r) →
    IntegerReturnInput Ω Z body ell N seed (G.historyOwnerRows tensor owner a) := by
  exact RegisteredGridSpectrum.history_owner_word_input site G tensor owner a
    (mixedGridLabel G.labels a) origins mesh lattice physical N ell small fit Ω Z
    openΩ inside overlap p q r T positive

end Input

end CriticalEmbedding.Convergence
