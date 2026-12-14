import CriticalEmbedding.Feedback.HistoryObservedLetters
import CriticalEmbedding.Feedback.HistoryPhaseRegister
import CriticalEmbedding.Feedback.HistoryReferenceCoefficients

/-! # Registered physical returns on their actual observing ball

Use the retained injection to undo cancellation on the support only.
The old draw is read in the coordinates of each possible reference
letter. The law, layer, mesh and phase are all kept fixed.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
variable {n stage : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ⊕ℕ)

theorem history_selected_address
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ window i)
    (collar : MaterialPhaseCollar atlas window)
    (par : PhysicalFeedbackParameters n stage)
    {A ε fee value : ℝ} (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value) :
    let span := historyCenterSpan n A
    ∃ B : ℝ, 1 ≤ B ∧ ∃ T : ℝ, 1 ≤ T ∧ ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = window →
    base.amplitude ≤ (limit:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale:ℝ)*dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A*dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let ref := h^(e+2*par.β)
    let reach := h^(e/2-par.β)
    let u := 33*h^(e/2-e/640)/128
    ∀ (origins : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (o : L) (cell : Fin n → ℤ) (y : X),
      y ∈ physicalGridSourceBody base.atlas base.center base.scale origins mesh o cell →
    let z := nativeGridCenter (origins o) mesh cell
    let Z := closedBall z (materialGridRadius n mesh)
    let ob := base.chart o
    Z ⊆ base.obs o →
    ∀ {levels N : ℕ}, 0 < levels →
    ∀ (idx : Fin N → Fin levels) (owner : Fin N → L) (point center : Fin N → X)
      (letter : Fin N → Cov) (draw : Fin N → X → Cov)
      (tune : Reg → ℝ) (m : Fin N →₀ ℤ) (word : Reg →₀ ℤ),
    let grade := fun j => (idx j).val+1
    let level := historyPad grade 0
    let width := fun j => bandWidth par levels h (grade j)
    let chart := fun j => base.chart (owner j)
    let addr := historyRegister N
    let φ := fun k => (collar.affine base.center base.scale (historyPad owner o k)
      (historyPad letter 0 k) (historyPad (fun j => -(letter j (point j))) 0 k)).phase
    let site := base.withMaterialPhases φ tune
    m.embDomain addr = word → (∑ j ∈ m.support, |(m j:ℝ)|) ≤ 4 →
    (∀ j ∈ m.support, tune (addr j) = (width j)^2 ∧
      closedBall (center j) (8*u) ⊆ (chart j).target ∩ (chart j).symm ⁻¹' base.window (owner j) ∧
      point j ∈ closedBall (center j) (4*u) ∧ ob.symm y ∈ base.window (owner j) ∧
      ‖chart j (ob.symm y) - point j‖ ≤ width j*(2/h^par.β) ∧
      ∀ p ∈ closedBall (center j) (8*u), ‖draw j p‖ ≤ value ∧
        ‖letter j - draw j p‖ ≤ (fee/u)*dist (point j) p) →
    0 < u ∧ u ≤ 1 ∧ 2*materialGridRadius n mesh ≤ (collar.radius:ℝ) ∧
    (∑ k ∈ word.support, |(word k:ℝ)|) ≤ 4 ∧
    (∀ k ∈ word.support, level k ≤ levels ∧
      tune k = (bandWidth par levels h (level k))^2 ∧ ref ≤ tune k ∧
      ‖historyPad letter 0 k‖ ≤ value ∧ ob.symm y ∈ window (historyPad owner o k)) ∧
    ∀ a ∈ m.support,
    let own := chart a
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    let frozen := fun j =>
      let cross := ((chart j) : M → X) ∘ (own.symm : X → M)
      (draw j (cross (point a))).comp (fderiv ℝ cross (point a))
    let freq := historyPad frozen 0
    (∀ x ∈ Z, ob.symm x ∈ own.source ∧ ob.symm x ∈ base.window (owner a) ∧
      back x ∈ closedBall (center a) (8*u) ∧ dist (back x) (point a) ≤ span*reach) ∧
    ∀ k ∈ word.support,
      ‖freq k‖ ≤ value*B ∧ ‖(freq k).comp J‖ ≤ value*B*T ∧
      dist (fderiv ℝ (site.phase o k) z) ((freq k).comp J) ≤
        historyDriftFee A B T span fee value*(reach/u) := by
  intro span
  obtain ⟨B,bp,T,tp,limit,observe⟩ :=
    history_observed_letters atlas window closed inside carried collar par big ep fnn vn
  refine ⟨B,bp,T,tp,limit,?_⟩
  intro base same paid small compare h e ref reach u origins mesh wide o cell y hit z Z ob seen
    levels N positive idx owner point center letter draw tune m word grade level width chart addr φ site
    signed short active
  obtain ⟨support,_,mass⟩ := history_register_support m word signed
  have written (j) (hj : j ∈ m.support) : addr j ∈ word.support :=
    (support _).mpr ⟨j,hj,rfl⟩
  have high (j) : grade j ≤ levels := (idx j).isLt
  let d := fun j => (⟨width j,(band_range par positive base.positive base.small _ (high j)).1⟩ : Pos)
  obtain ⟨up,unit,diameter,readings⟩ := observe base same paid small compare origins mesh wide
    o cell y hit seen word (historyPad owner o) (historyPad point 0) (historyPad center 0)
    (historyPad d mesh) (historyPad letter 0) (historyPad (fun j => -(letter j (point j))) 0)
    (historyPad draw 0) (by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := (support k).mp hk
      simp only [history_pad_read]
      obtain ⟨_,room,inner,visit,nearby,price⟩ := active j hj
      exact ⟨(band_range par positive base.positive base.small _ (high j)).2.2.1.trans_eq wide.symm,
        room,inner,visit,by rw [dist_eq_norm]; exact nearby,price⟩)
  refine ⟨up,unit,diameter,mass.trans_le short,?_,?_⟩
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := (support k).mp hk
    simp only [level,history_pad_read]
    obtain ⟨wave,_,inner,visit,_,price⟩ := active j hj
    change 0 < u at up
    have atCenter := price (point j)
      (closedBall_subset_closedBall (by linarith only [up] : 4*u ≤ 8*u) inner)
    have equal : letter j = draw j (point j) := by
      have delta := atCenter.2
      rw [dist_self,mul_zero] at delta
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm delta (norm_nonneg _)))
    have top := history_wave_ratio par positive base.positive base.small (high j) le_rfl
    have fastest : ref = (bandWidth par levels h levels)^2 := by
      rw [(band_endpoints (h:=h) par positive).2,Real.sq_sqrt (Real.rpow_nonneg base.positive.le _)] <;> rfl
    exact ⟨high j,wave,fastest.trans_le (((div_le_one top.1).mp top.2.2.2).trans_eq wave.symm),
      equal.symm ▸ atCenter.1,by rw [← paid]; exact visit⟩
  · intro a ha own back J frozen freq
    have paidAt := readings (Sum.inl a.val) (written a ha)
    simp only [history_pad_read] at paidAt
    refine ⟨paidAt.1,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := (support k).mp hk
    have price := paidAt.2 (Sum.inl j.val) (written j hj)
    simp only [history_pad_read] at price
    change ‖freq (Sum.inl j.val)‖ ≤ _ ∧ _ ∧
      dist (fderiv ℝ (φ (Sum.inl j.val) ∘ (ob.symm : X → M)) z) _ ≤ _
    simp only [φ,freq,history_pad_read]
    exact price

#print axioms history_selected_address

end CriticalEmbedding.Feedback.PhysicalBand
