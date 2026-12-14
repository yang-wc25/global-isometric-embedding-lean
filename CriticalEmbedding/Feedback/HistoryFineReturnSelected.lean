import CriticalEmbedding.Feedback.HistoryFineReturnClock
import CriticalEmbedding.Feedback.HistoryFineReturnDomain

/-! # Read an actual one-letter word in its selected affine chart

The frequency, period and owner index are the ones at the occupied
slot. Use ancestry to find a point on the actual mask in that slot,
then transport the entire receiving ball. Both the positive source
and the original signed label are retained.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
variable {n stage levels : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem history_fine_return_selected (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (ep : 0 < δ) (big : 1 ≤ A) (positive : 0 < levels) :
    ∃ limit : Pos,
    ∀ (base : MixedPhysicalSite Reg L n M) (collar : MaterialPhaseCollar base.atlas base.window),
    base.amplitude ≤ (limit:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale:ℝ)*dist (base.chart i y) (base.chart i p) ≤ δ →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A*dist (base.chart i y) (base.chart i p)) →
    (∀ i, tsupport (base.atlas.part i) ⊆ base.window i) →
    let h := base.amplitude
    let e := blockExponent stage
    let u := 33*h^(e/2-e/640)/128
    base.exponent = e+2*par.β → Real.sqrt (h^e) ≤ 1/2 →
    ∀ (origin : L → X) (mesh : Pos), (mesh:ℝ) = Real.sqrt (h^e) →
    2*materialGridRadius n mesh ≤ base.atlas.radius →
    ∀ (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ),
    (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val+1))^2) →
    let U := total family s
    let N := Fintype.card (Label family)
    ∀ (owner : Fin N → L) (center point : Fin N → X) (ξ : Fin N → StrongDual ℝ X),
    let offset := fun j => -(ξ j (point j))
    let φ := historyPad (fun j =>
      (collar.affine base.center base.scale (owner j) (ξ j) (offset j)).phase) 0
    let tune := historyPad (wave family) 1
    let site := base.withMaterialPhases φ tune
    let level := fun j => (read family j).1.val+1
    let width := fun j => bandWidth par levels h (level j)
    ∀ cover : MixedPrimaryCover site U, (∀ j, cover.primary j = Sum.inl j.val) →
    (∀ j, point j ∈ closedBall (center j) (4*u) ∧
      closedBall (center j) (8*u) ⊆ (site.chart (owner j)).target ∩
        (site.chart (owner j)).symm ⁻¹' site.window (owner j) ∧
      ∀ p ∈ (site.chart (cover.source j)).symm '' cover.body j,
        p ∈ site.window (owner j) ∧ ‖site.chart (owner j) p-point j‖ ≤ width j*(2/h^par.β)) →
    ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3),
    (1 ≤ i.val → site.uses V (site.forcing U U U 0)) →
    (2 ≤ i.val → site.uses Z (site.forcing U V U 1)) →
    ∀ (o : L) (m : Fin n → ℤ),
    let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o m
    let room := nativeGridPaletteWindow site origin mesh o m
    let ob := site.chart o
    let z := nativeGridCenter (origin o) mesh m
    let cell := ball z (materialGridRadius n mesh)
    ∀ word ∈ selectedReturnWordSet (fourierCellPrimaryPalette site U cover o room)
      (i.val+2) mask (site.forcing U V Z i o), word.support.card ≤ 1 →
    ∃ j : Fin N, ∃ a : ℤ,
      let l : Reg := Sum.inl j.val
      let own := site.chart (owner j)
      let Ω := integerModeSolveOverlap ob own cell
      let x := e+2*stepExponent par levels*(level j:ℝ)
      cover.primary j = l ∧ 1 ≤ a ∧ a ≤ (i.val:ℤ)+2 ∧ a ≤ 4 ∧
      (word = Finsupp.single l a ∨ word = -Finsupp.single l a) ∧
      (∃ y ∈ mask, ∃ v w, foldedIntegerSource (site.forcing U V Z i o v w y) (Finsupp.single l a) ≠ 0) ∧
      0 < width j ∧ width j ≤ mesh ∧ tune l = (width j)^2 ∧
      site.δ ≤ tune l ∧ tune l = h^x ∧
      IsOpen Ω ∧ Ω ⊆ own.target ∧ Ω ⊆ closedBall (center j) (8*u) ∧
      own.symm '' Ω = ob.symm '' cell ∧ own.symm '' Ω ⊆ site.window (owner j) ∧
      ob.symm '' mask ⊆ own.symm '' Ω ∧
      (∀ y ∈ own.symm '' Ω, ob y ∈ closedBall z (materialGridRadius n mesh)) ∧
      (∀ y ∈ Ω, site.phase (owner j) l =ᶠ[𝓝 y] fun x => ξ j (x-point j)) ∧
      ∃ v : Pos, (v:ℝ) = registeredHarmonicScale (tune l) a ∧
        (v:ℝ)^2 = 2*tune l/(a:ℝ) ∧ site.δ ≤ 2*(v:ℝ)^2 ∧
        (v:ℝ) ≤ min 1 (2*(mesh:ℝ)) ∧
        ∀ k : ℕ, max 1 ((site.δ / (v:ℝ)^2)^k) ≤ (2:ℝ)^k := by
  obtain ⟨limit,solve⟩ := history_fine_return_domain (M:=M) (L:=L) par ep big
  refine ⟨limit,?_⟩
  intro base collar small compare carried h e u scale tiny origin mesh wide size family s scheduled
    U N owner center point ξ offset φ tune site level width cover named held V Z i priorB priorC
    o m mask room ob z cell word selected one
  obtain ⟨j,_,name,_,dp,bound,period,lower,a,lo,hi,four,signed,present,
    v,clock,square,span,roomy,fee⟩ :=
    history_fine_return_clock par positive site scale tiny family s scheduled cover named
      V Z i o room mask word selected one
  refine ⟨j,a,?_⟩
  intro l own Ω x
  have visible := nativeGridPaletteWindow_spec site origin mesh o m
  obtain ⟨w,hw,all⟩ := selected_word_common_primary_point site U V Z i cover o
    (fourierCellPrimaryPalette site U cover o room) mask (visible.2.2.trans visible.2.1)
      priorB priorC word selected
  have used : l ∈ word.support := by
    apply Finsupp.mem_support_iff.mpr
    have nz : a ≠ 0 := by omega
    rcases signed with eq | eq <;> rw [eq] <;> simp [l,nz]
  obtain ⟨k,same,hk⟩ := all l used
  have sameIndex : k = j := Fin.ext (Sum.inl.inj ((named k).symm.trans same))
  subst k
  obtain ⟨core,source,body⟩ := held j
  obtain ⟨active,close⟩ := body _ hk
  have fits : width j ≤ (mesh:ℝ) := bound.trans_eq wide.symm
  obtain ⟨op,target,inside,real,resident,covers,region,germs⟩ :=
    solve base collar small compare carried origin mesh wide size o (owner j) m (point j)
      (center j) ⟨width j,dp⟩ (ξ j) fits core source
      ⟨w,hw,active,by rw [dist_eq_norm]; exact close⟩
  refine ⟨name,lo,hi,four,signed,present,dp,fits,period,lower,?_,op,target,inside,
    real,resident,covers,region,?_,v,clock,square,span,?_,fee⟩
  · exact period.trans (Real.sq_sqrt (Real.rpow_nonneg base.positive.le x))
  · intro y hy
    change φ (Sum.inl j.val) ∘ (own.symm : X → M) =ᶠ[𝓝 y] _
    unfold φ
    rw [history_pad_read]
    exact germs y hy
  · rw [wide]
    exact roomy

#print axioms history_fine_return_selected

end CriticalEmbedding.Feedback.PhysicalBand
