import CriticalEmbedding.NewBatch09.ChartGramSeries
import CriticalEmbedding.NewBatch09.BilinearSeries
import CriticalEmbedding.Convergence.Smoothing.RealGramSmooth
import CriticalEmbedding.Endpoint.GradeControl
import GlobalEmbedding.Offline.ChartSeriesLimit

/-! The block quotas price the physical charts of one sequence of increments.
The resulting expansion evaluates the induced metric of its actual smooth limit. -/

noncomputable section
open Filter Set Manifold
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch09

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "IV" => 𝓘(ℝ, E N)

/-- Actual chart representatives have summable uniform derivative prices at each
order. The price for the same increment may depend on the derivative order. -/
def PricedChartJets {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (u : ℕ → X → H) (V : Set X) : Prop :=
  (∀ j, ContDiffOn ℝ ∞ (u j) V) ∧ ∀ k : ℕ, ∃ a : ℕ → ℝ, Summable a ∧ 0 ≤ a ∧
    ∀ j y, y ∈ V → ‖iteratedFDeriv ℝ k (u j) y‖ ≤ a j

/-- Choose the physical sub-buffer once. Both sets of prices come from the
actual initial map and increments, including their finite early operations. -/
theorem physicalChartPrices [IsManifold IM ∞ M] (F : M → E N) (hF : ContMDiff IM IV ∞ F)
    (U : ℕ → M → E N) (t : ℕ → ℝ) (ht : Summable t) (ht0 : 0 ≤ t) (x : M)
    {O : Set (E n)} (hO : IsOpen O) (hx : extChartAt IM x x ∈ O)
    (hu : ∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O)
    (hbounds : ∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j) :
    ∃ V : Set (E n), IsOpen V ∧ extChartAt IM x x ∈ V ∧ V ⊆ O ∧
      let u := fun j => U j ∘ (extChartAt IM x).symm
      PricedChartJets u V ∧ PricedChartJets (withReference (F ∘ (extChartAt IM x).symm) u) V := by
  let T := O ∩ (extChartAt IM x).target
  have hT : IsOpen T := hO.inter (isOpen_extChartAt_target x)
  obtain ⟨V, hV, hxV, hVT, hK⟩ := exists_open_between_and_isCompact_closure
    (K := {extChartAt IM x x}) isCompact_singleton hT
    (singleton_subset_iff.mpr ⟨hx, mem_extChartAt_target x⟩)
  have hKO : closure V ⊆ O := fun z hz => (hVT hz).1
  have hsub : V ⊆ O := subset_closure.trans hKO
  let u := fun j => U j ∘ (extChartAt IM x).symm
  let ref := F ∘ (extChartAt IM x).symm
  have href : ContDiffOn ℝ ∞ ref T :=
    ((hF.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).mono inter_subset_right
  have hrefPrice (k : ℕ) : ∃ c : ℝ, ∀ y ∈ closure V, ‖iteratedFDeriv ℝ k ref y‖ ≤ c := by
    apply hK.exists_bound_of_continuousOn
    intro y hy
    exact ((href.contDiffAt (hT.mem_nhds (hVT hy))).iteratedFDeriv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  choose c hprice using hrefPrice
  choose a ha ha0 hac using compactJetMajorant hO hK hKO u hu t ht ht0 hbounds
  let cost (k : ℕ) := withReference (max 0 (c k)) (a k)
  have hau (k : ℕ) : Summable (cost k) := (summable_nat_add_iff 1).mp (ha k)
  have hn (k : ℕ) : 0 ≤ cost k := by
    intro j
    cases j with
    | zero => exact le_max_left ..
    | succ j => exact ha0 k j
  have hreg (j : ℕ) : ContDiffOn ℝ ∞ (withReference ref u j) V := by
    cases j with
    | zero => exact href.mono (subset_closure.trans hVT)
    | succ j => exact (hu j).mono hsub
  have hcost (k j : ℕ) (y : E n) (hy : y ∈ V) :
      ‖iteratedFDeriv ℝ k (withReference ref u j) y‖ ≤ cost k j := by
    cases j with
    | zero => exact (hprice k y (subset_closure hy)).trans (le_max_right ..)
    | succ j => exact hac k j y (subset_closure hy)
  exact ⟨V, hV, hxV (mem_singleton _), hsub,
    ⟨fun j => (hu j).mono hsub, fun k => ⟨a k, ha k, ha0 k, fun j y hy => hac k j y (subset_closure hy)⟩⟩,
    ⟨hreg, fun k => ⟨cost k, hau k, hn k, hcost k⟩⟩⟩

/-- Every order of the full ordered Gram expansion converges on a single buffer
around each chart center, for the exact increments controlled by the finite blocks. -/
theorem finiteBlocks_chartGramSeries [IsManifold IM ∞ M] (F : M → E N) (hF : ContMDiff IM IV ∞ F)
    (U : ℕ → M → E N) (t quota : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (grade : ℕ → ℕ) (hgrade : Tendsto grade atTop atTop)
    (ht0 : 0 ≤ t) (hq : Summable quota) (hcover : ∀ j, ∃! r, j ∈ B r)
    (hblock : ∀ r, ∑ j ∈ B r, t j ≤ quota r)
    (hchart : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ grade r → ∀ j ∈ B r, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (x : M) : ∃ V : Set (E n), IsOpen V ∧ extChartAt IM x x ∈ V ∧
      ∀ v w : E n,
        let f := chartGramPair (fun j => U j ∘ (extChartAt IM x).symm) v w
        (ContDiffOn ℝ ∞ (fun y => ∑' p, f p y) V ∧ ∀ k : ℕ,
          TendstoUniformlyOn (fun (s : Finset (ℕ × ℕ)) =>
            iteratedFDerivWithin ℝ k (fun y => ∑ p ∈ s, f p y) V)
            (iteratedFDerivWithin ℝ k (fun y => ∑' p, f p y) V) atTop V) ∧
        ∀ row : ℕ → ℕ × ℕ, Function.Injective row →
          let u := withReference (F ∘ (extChartAt IM x).symm) (fun j => U j ∘ (extChartAt IM x).symm)
          let frow := fun j => chartGramPair u v w (row j)
          ContDiffOn ℝ ∞ (fun y => ∑' j, frow j y) V ∧ ∀ k : ℕ,
            TendstoUniformlyOn (fun l => iteratedFDerivWithin ℝ k
              (fun y => ∑ j ∈ Finset.range l, frow j y) V)
              (iteratedFDerivWithin ℝ k (fun y => ∑' j, frow j y) V) atTop V := by
  obtain ⟨ht, hc⟩ := Endpoint.chartControl_of_finiteBlocks U t quota B grade hgrade ht0 hq
    hcover hblock hchart
  obtain ⟨O, hO, hx, hu, hbounds⟩ := hc x
  obtain ⟨V, hV, hxV, _, hinc, haug⟩ := physicalChartPrices F hF U t ht ht0 x hO hx hu hbounds
  obtain ⟨huV, hpc⟩ := hinc
  obtain ⟨hreg, hbase⟩ := haug
  choose a ha ha0 hac using hpc
  choose cost hau hn hcost using hbase
  refine ⟨V, hV, hxV, ?_⟩
  intro v w
  constructor
  · apply smooth_orderedGramSeries hV _ huV v w
    exact orderedGramJetMajorant hV (Subset.rfl) _ huV v w a ha ha0 hac
  · intro row hinj
    exact smooth_gramSubseries hV _ hreg v w
      (orderedGramJetMajorant hV (Subset.rfl) _ hreg v w cost hau hn hcost) row hinj

/-- At an actual physical tangent vector the series of increment differentials
is absolutely convergent and has as sum the differential of the same series map. -/
theorem physicalDerivativeSeries (U : ℕ → M → E N) (t : ℕ → ℝ) (ht : Summable t)
    (x : M) {O : Set (E n)} (hO : IsOpen O) (hx : extChartAt IM x x ∈ O)
    (hu : ∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j)
    (v : TangentSpace IM x) :
    (Summable fun j => ‖mvfderiv IM (U j) x v‖) ∧
      (∑' j, mvfderiv IM (U j) x v) = mvfderiv IM (fun y => ∑' j, U j y) x v := by
  let f := fun j => U j ∘ (extChartAt IM x).symm
  let z := extChartAt IM x x
  let v' := tangentSpaceCastModel IM x v
  obtain ⟨hsumD, hd⟩ := chartDerivativeSeries hO f hu t ht hb hx
  have evalD (j : ℕ) : mvfderiv IM (U j) x v = fderiv ℝ (f j) z v' := by
    rw [GlobalEmbedding.Offline.mvfderiv_eq_fderivWithin_extChartAt hO hx (hu j),
      fderivWithin_of_mem_nhds (hO.mem_nhds hx)]
    rfl
  refine ⟨?_, ?_⟩
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hsumD.mul_right ‖v'‖)
    intro j
    rw [evalD]
    exact (fderiv ℝ (f j) z).le_opNorm v'
  · have hs := GlobalEmbedding.Offline.smooth_series_on_of_eventual_scaled_bound hO f t hu ht hb
    have hsmooth : ContDiffOn ℝ ∞ ((fun y => ∑' j, U j y) ∘ (extChartAt IM x).symm) O := hs.1
    rw [GlobalEmbedding.Offline.mvfderiv_eq_fderivWithin_extChartAt hO hx hsmooth,
      fderivWithin_of_mem_nhds (hO.mem_nhds hx)]
    change (∑' j, mvfderiv IM (U j) x v) = fderiv ℝ (fun y => ∑' j, f j y) z v'
    rw [hd]
    exact (tsum_congr evalD).trans (((ContinuousLinearMap.apply ℝ (E N) v').map_tsum hsumD.of_norm).symm)

/-- The four terms are the reference Gram, the two ordered linear series, and the
complete quadratic series on `ℕ × ℕ`. The smooth sum uses the original map and increments. -/
theorem actualSeries_inducedMetric_expansion (F : M → E N) (U : ℕ → M → E N)
    (t : ℕ → ℝ) (ht : Summable t) (hF : ContMDiff IM IV ∞ F)
    (hc : ∀ x : M, ∃ O : Set (E n), IsOpen O ∧ extChartAt IM x x ∈ O ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) O) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) O y‖ ≤ C * t j))
    (x : M) (v w : TangentSpace IM x) :
    GlobalEmbedding.Paper.inducedMetric (I := IM) (fun y => F y + ∑' j, U j y) x v w =
      GlobalEmbedding.Paper.inducedMetric (I := IM) F x v w +
        (∑' j, inner ℝ (mvfderiv IM F x v) (mvfderiv IM (U j) x w)) +
        (∑' j, inner ℝ (mvfderiv IM (U j) x v) (mvfderiv IM F x w)) +
        ∑' p : ℕ × ℕ, inner ℝ (mvfderiv IM (U p.1) x v) (mvfderiv IM (U p.2) x w) := by
  obtain ⟨O, hO, hx, hu, hb⟩ := hc x
  obtain ⟨ha, hva⟩ := physicalDerivativeSeries U t ht x hO hx hu hb v
  obtain ⟨hb', hwb⟩ := physicalDerivativeSeries U t ht x hO hx hu hb w
  let L := Convergence.Smoothing.nativeRealInner (E N)
  let a j := mvfderiv IM (U j) x v
  let b j := mvfderiv IM (U j) x w
  have hS := (GlobalEmbedding.Offline.smooth_tsum_and_tendsto_mvfderiv_of_eventual_chart_bound
    U t ht hc).2.1
  have hcross₁ := (L (mvfderiv IM F x v)).map_tsum hb'.of_norm
  have hcross₂ := (L.flip (mvfderiv IM F x w)).map_tsum ha.of_norm
  have hp := bilinear_tsum L a b ha hb'
  simp only [GlobalEmbedding.Offline.inducedMetric_apply_mvfderiv,
    mvfderiv_fun_add (hF.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)),
    _root_.add_apply, inner_add_left, inner_add_right]
  change _ = _ + (∑' j, L (mvfderiv IM F x v) (b j)) +
    (∑' j, L.flip (mvfderiv IM F x w) (a j)) + ∑' p : ℕ × ℕ, L (a p.1) (b p.2)
  rw [← hcross₁, ← hcross₂, hp]
  change _ = _ + inner ℝ _ (∑' j, b j) + inner ℝ (∑' j, a j) _ + inner ℝ (∑' j, a j) (∑' j, b j)
  rw [show (∑' j, a j) = _ from hva, show (∑' j, b j) = _ from hwb]
  abel

end CriticalEmbedding.NewBatch09
