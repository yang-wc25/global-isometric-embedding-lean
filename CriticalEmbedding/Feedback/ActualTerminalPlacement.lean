import CriticalEmbedding.Feedback.ActualTerminalStrain

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

variable {n h depth : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S h F₁ chart σ₁} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Pos" => {s : ℝ // 0 < s}

private theorem terminal_forced_sum (p t k : ℂ) (f : Fin (depth+1+1) → ℂ)
    (g : Fin (depth+1) → ℂ) (initial : f 0 = k/2)
    (step : ∀ i, g i = (if i = 0 then p*(t-k) else 0) +
      2*(p*(f i.castSucc-f i.succ))) :
    (∑ i, g i) - p*t = -(2*(p*f (Fin.last (depth+1)))) := by
  have telescoped : (∑ i : Fin (depth+1), (f i.castSucc-f i.succ)) =
      f 0 - f (Fin.last (depth+1)) := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_sub_iff_add_eq_add.mpr
      ((Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f))
  rw [funext step,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,telescoped,initial]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

private theorem terminal_sum_support
    (e : OpenPartialHomeomorph M X) (gate : ℕ → X → ℝ)
    (compact : ∀ i, HasCompactSupport (gate i)) (held : ∀ i, tsupport (gate i) ⊆ e.target)
    (nested : ∀ i < depth+1, ∀ z ∈ tsupport (gate i), gate (i+1) z = 1)
    (U : Fin (depth+1) → M → Y)
    (placed : ∀ i, tsupport (U i) ⊆ e.symm '' tsupport (gate i.val)) :
    tsupport (∑ i, U i) ⊆ e.symm '' tsupport (gate depth) := by
  have mono (i k : ℕ) (hik : i ≤ k) (hk : k ≤ depth) :
      tsupport (gate i) ⊆ tsupport (gate k) := by
    induction k, hik using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ ih =>
      intro z hz
      apply subset_tsupport
      exact (nested k (by omega) z (ih (by omega) hz)).trans_ne one_ne_zero
  have cp : IsCompact (tsupport (gate depth)) := compact depth
  apply closure_minimal _ (cp.image_of_continuousOn
    (e.symm.continuousOn.mono (held depth))).isClosed
  intro x hx
  by_contra off
  apply hx
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
  exact fun bad => off (Set.image_mono (mono i.val depth (Nat.le_of_lt_succ i.isLt) le_rfl)
    (placed i bad))

private theorem terminal_edge
    (P : MaterialHaarRoom law body N₁ yc)
    (c : X) (center : c ∈ P.window) (d : Pos) (β : Fin 2 → StrongDual ℝ X)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    (gate : X → ℝ) (reg : ContDiff ℝ ∞ gate) (compact : HasCompactSupport gate)
    (held : tsupport gate ⊆ P.window ∩ chart.target)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (actual : X → ℂ) (R I : X → StrongDual ℝ S)
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cov := ordinaryReturnCovectors c d β actual A B a b
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ContDiffOn ℝ ∞ actual Ω → ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ I Ω →
    (∀ z ∈ Ω, z ∉ tsupport gate → R z = 0 ∧ I z = 0) →
    ∃ U V : M → Y,
      ContMDiff IM 𝓘(ℝ,Y) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport gate ∧ tsupport V ⊆ chart.symm '' tsupport gate ∧
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω gate
        cov actual R I U V ∧
      ∀ z ∈ Ω, ∀ u w : X,
        let v := N₁.stress.symm (symmetricSquareProduct X u w)
        let k := metricKernelProjection (N₁.metric z) (N₁.row z) v
        let strain := fun f => quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) z
        (strain U : ℂ) + Complex.I*(strain V : ℂ) =
          actual z * (((R z v - R z k : ℝ) : ℂ) + Complex.I*((I z v - I z k : ℝ) : ℂ)) +
          2*((homogeneousStress N₁.stress G (fun y => gate y • (cov y).1) z k : ℂ) +
            Complex.I*(homogeneousStress N₁.stress G (fun y => gate y • (cov y).2) z k : ℂ)) := by
  intro Ω G str cov metric geo phase realPart imagPart off
  have op : IsOpen Ω := P.openWindow.inter chart.open_target
  obtain ⟨U,V,su,sv,ku,kv,rep,read⟩ := registeredSlotCovectors_placed F₁ sF chart he
    N₁.stress (N₁.metric c) (N₁.positive c (P.inDomain center)) nonzero c d β actual
    A B a b gate R I N₁.frame str op inter_subset_right compact held Subset.rfl off
    phase reg.contDiffOn realPart imagPart geo
  refine ⟨U,V,su,sv,ku,kv,rep,?_⟩
  intro z hz u w v k strain
  have row := normalChart_physical_shape N₁ z (P.inDomain hz.1)
    (geo.smooth.contDiffAt (op.mem_nhds hz))
  simpa only [k,metric z hz,row] using read z hz u w

/-- Place just the original folded row on the first edge. Each later
edge contributes its two homogeneous columns. The link equalities use
the actual carrier and the entire source sequence, including the nonzero
initial half row. Both physical sums retain their chart representatives.
The final identity is simultaneous in all frozen kernel tests. -/
theorem MaterialHaarRoom.registered_actual_terminal_placement
    (P : MaterialHaarRoom law body N₁ yc)
    (c : X) (center : c ∈ P.window) (d : Pos) (β : Fin 2 → StrongDual ℝ X)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Y) ∞ F₁) (nonzero : σ₁ ≠ 0)
    (gate : ℕ → X → ℝ) (reg : ∀ i, ContDiff ℝ ∞ (gate i))
    (compact : ∀ i, HasCompactSupport (gate i))
    (held : ∀ i, tsupport (gate i) ⊆ P.window ∩ chart.target)
    (nested : ∀ i < depth+1, ∀ z ∈ tsupport (gate i), gate (i+1) z = 1)
    (src : Fin (depth+1+1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (A B : Fin (depth+1) → SchwartzMap X ℂ)
    (a b : Fin (depth+1) → SchwartzMap X (StrongDual ℝ X))
    (actual : X → ℂ) (R I : X → StrongDual ℝ S)
    {Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let G := F₁ ∘ (chart.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cov := fun i => ordinaryReturnCovectors c d β actual (A i) (B i) (a i) (b i)
    let first := fun (F : X → StrongDual ℝ S) (i : Fin (depth+1)) => if i = 0 then F else 0
    let row := fun z v => (R z v : ℂ) + Complex.I*(I z v : ℂ)
    let x := fun y : X => c+(d:ℝ) • y
    let proj := fun z => metricKernelProjection (N₁.metric z) (N₁.row z)
    let hom := fun (i : Fin (depth+1)) z k =>
      (homogeneousStress N₁.stress G (fun y => gate i.val y • (cov i y).1) z k : ℂ) +
        Complex.I*(homogeneousStress N₁.stress G (fun y => gate i.val y • (cov i y).2) z k : ℂ)
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ContDiffOn ℝ ∞ actual Ω → ContDiffOn ℝ ∞ R Ω → ContDiffOn ℝ ∞ I Ω →
    (∀ z ∈ Ω, z ∉ tsupport (gate 0) → R z = 0 ∧ I z = 0) →
    (∀ y (q : (N₁.row c).ker), src 0 y q = row (x y) (proj (x y) q.val)/2) →
    (∀ i y (q : (N₁.row c).ker), hom i (x y) (proj (x y) q.val) =
      actual (x y)*(src i.castSucc y q-src i.succ y q)) →
    ∃ U V : Fin (depth+1) → M → Y,
      (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U i)) ∧ (∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (V i)) ∧
      (∀ i, tsupport (U i) ⊆ chart.symm '' tsupport (gate i.val)) ∧
      (∀ i, tsupport (V i) ⊆ chart.symm '' tsupport (gate i.val)) ∧
      (∀ i, RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ₁ G N₁.frame str chart Ω
        (gate i.val) (cov i) actual (first R i) (first I i) (U i) (V i)) ∧
      tsupport (∑ i, U i) ⊆ chart.symm '' tsupport (gate depth) ∧
      tsupport (∑ i, V i) ⊆ chart.symm '' tsupport (gate depth) ∧
      ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, U i) ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ (∑ i, V i) ∧
      ∀ z ∈ Ω, ∀ u w : X,
        let v := N₁.stress.symm (symmetricSquareProduct X u w)
        let strain := fun f => quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) z
        ∀ q : (N₁.row c).ker, proj z q.val = proj z v →
          (strain (∑ i, U i) : ℂ) + Complex.I*(strain (∑ i, V i) : ℂ) - actual z * row z v =
            -(2*(actual z * src (Fin.last (depth+1)) ((d:ℝ)⁻¹ • (z-c)) q)) := by
  intro Ω G str cov first row x proj hom metric geo phase realPart imagPart off initial link
  have smooth (F : X → StrongDual ℝ S) (s : ContDiffOn ℝ ∞ F Ω) (i : Fin (depth+1)) :
      ContDiffOn ℝ ∞ (first F i) Ω := by
    unfold first
    split
    · exact s
    · exact contDiffOn_const
  have outside (i : Fin (depth+1)) (z : X) (hz : z ∈ Ω) (out : z ∉ tsupport (gate i.val)) :
      first R i z = 0 ∧ first I i z = 0 := by
    by_cases eq : i = 0
    · subst i
      exact off z hz out
    · simp [first,eq]
  choose U V su sv ku kv rep read using fun (i : Fin (depth+1)) =>
    terminal_edge P c center d β he sF nonzero (gate i.val) (reg _) (compact _) (held _)
      (A i) (B i) (a i) (b i) actual (first R i) (first I i) metric geo phase
      (smooth R realPart i) (smooth I imagPart i) (outside i)
  have target (i : ℕ) := (held i).trans inter_subset_right
  have ur := finite_normal_mean_strain Finset.univ (fun i => ⟨U i,su i⟩) F₁ σ₁
  have vr := finite_normal_mean_strain Finset.univ (fun i => ⟨V i,sv i⟩) F₁ σ₁
  refine ⟨U,V,su,sv,ku,kv,rep,terminal_sum_support chart gate compact target nested U ku,
    terminal_sum_support chart gate compact target nested V kv,ur.1,vr.1,?_⟩
  intro z hz u w v strain q matched
  have sumU : strain (∑ i, U i) = ∑ i, strain (U i) :=
    ur.2 (chart.symm z) (inverseChartTangent chart z u) (inverseChartTangent chart z w)
  have sumV : strain (∑ i, V i) = ∑ i, strain (V i) :=
    vr.2 (chart.symm z) (inverseChartTangent chart z u) (inverseChartTangent chart z w)
  rw [sumU,sumV,Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  let y := (d:ℝ)⁻¹ • (z-c)
  have back : x y = z := by
    unfold x y
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have start := initial y q
  rw [back,matched] at start
  refine terminal_forced_sum (actual z) (row z v) (row z (proj z v))
    (fun i => src i y q) (fun i => (strain (U i) : ℂ) + Complex.I*(strain (V i) : ℂ)) start ?_
  intro i
  have step := link i y q
  rw [back,matched] at step
  change (strain (U i) : ℂ) + Complex.I*(strain (V i) : ℂ) =
    (if i = 0 then actual z*(row z v-row z (proj z v)) else 0) +
      2*(actual z*(src i.castSucc y q-src i.succ y q))
  rw [← step]
  refine (read i z hz u w).trans ?_
  change actual z*(((first R i z v-first R i z (proj z v) : ℝ) : ℂ) +
    Complex.I*((first I i z v-first I i z (proj z v) : ℝ) : ℂ)) + 2*hom i z (proj z v) = _
  by_cases eq : i = 0
  · simp only [first,if_pos eq,row,Complex.ofReal_sub]
    ring
  · simp [first,eq]

#print axioms MaterialHaarRoom.registered_actual_terminal_placement

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
