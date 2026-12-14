import CriticalEmbedding.Feedback.HistoryReturnPencil
import CriticalEmbedding.Feedback.HistoryObservedLetters
import CriticalEmbedding.Feedback.HistoryInstalledPhase
import CriticalEmbedding.Feedback.HistoryReferenceCoefficients

/-! # Frozen readings of every mixed word of an occupied cell

The directions, wavelengths and pencil use the actual retained nodes.
Use the common mesh only for the displacement estimate in the collar.
The derivative and the determinant refer to the same original draw.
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

theorem history_return_readings {J : Type*} [Fintype J] [DecidableEq J]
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
    let halo := ((A+1)*2)*h^(e/2-par.β)
    let ref := h^(e+2*par.β)
    let reach := h^(e/2-par.β)
    ∀ u : Pos, (u:ℝ) = 33*h^(e/2-e/640)/128 →
    ∀ {levels : ℕ}, 0 < levels → ∀ (family : Fin levels → PhysicalBand n M)
      (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
      (slot : ∀ t, Fin (family t).count ↪ Bank t),
    let Key := Σ t, Bank t
    let idx := historyRetainedIndex family slot
    let width := fun a : Key => bandWidth par levels h (a.1.val+1)
    let U := total family s
    ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix J J ℝ) (draw : Key → X → Cov),
    let zone := historyVisibleZone base.chart owner point active halo
    let chart := fun a => base.chart (owner a)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ a, closedBall (center a) (8*(u:ℝ)) ⊆ active a) →
    (∀ a, closedBall (center a) (8*(u:ℝ)) ⊆
      (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
    (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val+1))^2) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a:ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b:ℝ)*(ref/(width b)^2)
        (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b)^2 ∧
          h^(2*par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
        h^par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    let src := fun j => owner (idx j)
    let letter := fun j => draw (idx j) (point (idx j))
    let offset := fun j => -(letter j (point (idx j)))
    let φ := historyPad (fun j =>
      (collar.affine base.center base.scale (src j) (letter j) (offset j)).phase) 0
    let tune := historyPad (wave family) 1
    let site := base.withMaterialPhases φ tune
    (∀ j, let a := idx j
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4*(u:ℝ)) ∧
      ∀ p ∈ closedBall (center a) (8*(u:ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letter j - draw a p‖ ≤ (fee/(u:ℝ))*dist (point a) p) →
    ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3),
    ∀ (origins : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ (o : L) (cell : Fin n → ℤ),
    let ob := site.chart o
    let z := nativeGridCenter (origins o) mesh cell
    let ball₀ := closedBall z (materialGridRadius n mesh)
    let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
    let cut := physicalGridMask site.atlas site.center site.scale origins mesh o cell
    ∀ palette : Finset Reg,
    (∀ k ∈ palette, ∃ j : Fin (Fintype.card (Label family)), (Sum.inl j.val : Reg) = k ∧
      ∀ y ∈ tsupport cut, y ∈ site.window (src j) ∧
        ‖chart (idx j) y-point (idx j)‖ ≤ (mesh:ℝ)*(2/h^par.β)) →
    let level := historyPad (fun j => (idx j).1.val+1) 0
    ball₀ ⊆ site.obs o →
    ∀ l ∈ selectedReturnWordSet palette (i.val+2) mask (site.forcing U V Z i o),
      2 ≤ l.support.card →
      (u:ℝ) ≤ 1 ∧ 2*materialGridRadius n mesh ≤ (collar.radius:ℝ) ∧
      (∑ k ∈ l.support, |(l k:ℝ)|) ≤ 4 ∧
      (∀ k ∈ l.support, level k ≤ levels ∧
        tune k = (bandWidth par levels h (level k))^2 ∧ ref ≤ tune k ∧
        ‖historyPad letter 0 k‖ ≤ value ∧
        ∃ y ∈ ball₀, ob.symm y ∈ window (historyPad src o k)) ∧
      ∃ j, let a := idx j
      let own := chart a
      let back := (own : M → X) ∘ (ob.symm : X → M)
      let deriv := fderiv ℝ back z
      let frequency := historyPad (fun k => frozen a (idx k)) 0
      Sum.inl j.val ∈ l.support ∧
      h^par.detLoss < |(pencil a (materialSignedReading l ref tune frequency)).det| ∧
      (∀ x ∈ ball₀, ob.symm x ∈ own.source ∧ ob.symm x ∈ base.window (owner a) ∧
        back x ∈ closedBall (center a) (8*(u:ℝ)) ∧ dist (back x) (point a) ≤ span*reach) ∧
      ∀ k ∈ l.support,
        ‖frequency k‖ ≤ value*B ∧ ‖(frequency k).comp deriv‖ ≤ value*B*T ∧
        dist (fderiv ℝ (site.phase o k) z) ((frequency k).comp deriv) ≤
          historyDriftFee A B T span fee value*(reach/(u:ℝ)) := by
  intro span
  obtain ⟨B,bp,T,tp,first,observe⟩ :=
    history_observed_letters atlas window closed inside carried collar par big ep fnn vn
  obtain ⟨second,select⟩ := history_return_pencil (J:=J) (L:=L) (M:=M) par ep big
  refine ⟨B,bp,T,tp,⟨_,lt_min first.property second.property⟩,?_⟩
  intro base same paid small compare h e halo ref reach u scale levels positive family s
    Bank finite slot Key idx width U owner center point active pencil draw zone chart frozen
    room fits scheduled tests src letter offset φ tune site held V Z i
    origins mesh wide o cell ob z ball₀ mask cut palette address level seen l selected many
  subst atlas
  subst window
  let d := fun t : Fin levels => (⟨bandWidth par levels h (t.val+1),
    (band_range par positive base.positive base.small _ t.isLt).1⟩ : Pos)
  have registered := history_installed_phase base collar family s d scheduled
    src (fun j => point (idx j)) letter
  have preimage : ob.symm '' mask = tsupport cut :=
    physicalGridSourceBody_inverse_image site origins mesh o cell
  obtain ⟨y,hy,m,signed,mass,touch,a,ha,det⟩ :=
    select site (small.trans (min_le_right _ _)) compare u scale mesh wide family slot
      owner center point active pencil frozen room scheduled
      (fun j => ⟨(held j).1,(held j).2.1⟩) tests i o palette mask (site.forcing U V Z i o)
      (fun j => history_pad_read (wave family) 1 j) (by
        intro k hk
        obtain ⟨j,eq,place⟩ := address k hk
        refine ⟨j,eq,?_⟩
        intro v hv
        exact place _ (by rw [← preimage]; exact ⟨v,hv,rfl⟩)) l selected many
  obtain ⟨support,_,sum⟩ := history_register_support m l signed
  have written (j) (hj : j ∈ m.support) : Sum.inl j.val ∈ l.support :=
    (support _).mpr ⟨j,hj,rfl⟩
  let atPoint := fun j => point (idx j)
  let atCenter := fun j => center (idx j)
  let atDraw := fun j => draw (idx j)
  obtain ⟨_,size,diameter,readings⟩ :=
    observe base rfl rfl (small.trans (min_le_left _ _)) compare origins mesh wide o cell y hy seen
      l (historyPad src o) (historyPad atPoint 0) (historyPad atCenter 0) (fun _ => mesh)
      (historyPad letter 0) (historyPad offset 0) (historyPad atDraw 0) (by
        intro k hk
        obtain ⟨j,hj,rfl⟩ := (support k).mp hk
        simp only [history_pad_read]
        rw [← scale]
        exact ⟨le_rfl,fits _,(held j).2.1,(touch j hj).1,
          by rw [dist_eq_norm];exact (touch j hj).2,(held j).2.2⟩)
  rw [← scale] at size readings
  refine ⟨size,diameter,sum.trans_le mass,?_,a,?_⟩
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := (support k).mp hk
    simp only [level,history_pad_read]
    have high : (idx j).1.val+1 ≤ levels := (idx j).1.isLt
    have period : tune (Sum.inl j.val) = (width (idx j))^2 :=
      (history_pad_read (wave family) 1 j).trans (scheduled _ _)
    have top := history_wave_ratio par positive base.positive base.small high le_rfl
    have last : ref = (bandWidth par levels h levels)^2 := by
      rw [(band_endpoints (h:=h) par positive).2,Real.sq_sqrt (Real.rpow_nonneg base.positive.le _)] <;> rfl
    have bound := ((held j).2.2 (point (idx j))
      (closedBall_subset_closedBall (by linarith only [u.property] :
        4*(u:ℝ) ≤ 8*(u:ℝ)) (held j).2.1)).1
    exact ⟨high,period,last.trans_le (((div_le_one top.1).mp top.2.2.2).trans_eq period.symm),
      bound,y,ball_subset_closedBall (physicalGridSourceBody_ball site origins mesh o cell hy),
      (touch j hj).1⟩
  · have reading := readings (Sum.inl a.val) (written a ha)
    simp only [history_pad_read] at reading
    refine ⟨written a ha,det _ (fun j _ => history_pad_read _ _ j),reading.1,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := (support k).mp hk
    have charge := reading.2 (Sum.inl j.val) (written j hj)
    simp only [history_pad_read] at charge
    have affine : φ = _ := registered.2.1 o
    change ‖_‖ ≤ _ ∧ ‖_‖ ≤ _ ∧ dist (fderiv ℝ
      (((base.withMaterialPhases φ tune).phase o) (Sum.inl j.val)) z) _ ≤ _
    rw [affine]
    simp only [history_pad_read]
    exact charge

#print axioms history_return_readings

end CriticalEmbedding.Feedback.PhysicalBand
