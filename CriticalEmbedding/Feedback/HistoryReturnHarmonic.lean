import CriticalEmbedding.Feedback.HistoryFineReturnClock
import CriticalEmbedding.Feedback.HistoryFineReturnDomain

/-! # The affine chart for a harmonic of an occupied spectrum

Use the charged address on the whole current mask. The mask point
may be separated from the original primary position by the two
previous support enlargements. The geometric estimate uses the
receiver mesh, while the phase and harmonic use the exact retained
layer width. -/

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

theorem history_return_harmonic (par : PhysicalFeedbackParameters n stage)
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
        (site.chart (owner j)).symm ⁻¹' site.window (owner j)) →
    ∀ (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3) (o : L) (m : Fin n → ℤ)
      (alphabet : Finset Reg),
    let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o m
    let cut := physicalGridMask site.atlas site.center site.scale origin mesh o m
    let ob := site.chart o
    let z := nativeGridCenter (origin o) mesh m
    let cell := ball z (materialGridRadius n mesh)
    (∀ l ∈ alphabet, ∃ j : Fin N, (Sum.inl j.val : Reg) = l ∧ ∀ y ∈ tsupport cut,
      y ∈ site.window (owner j) ∧ ‖site.chart (owner j) y-point j‖ ≤ (mesh:ℝ)*(2/h^par.β)) →
    ∀ word ∈ selectedReturnWordSet alphabet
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
      tsupport cut ⊆ own.symm '' Ω ∧
      (∀ y ∈ own.symm '' Ω, ob y ∈ closedBall z (materialGridRadius n mesh)) ∧
      (∀ y ∈ Ω, site.phase (owner j) l =ᶠ[𝓝 y] fun x => ξ j (x-point j)) ∧
      ∃ v : Pos, (v:ℝ) = registeredHarmonicScale (tune l) a ∧
        (v:ℝ)^2 = 2*tune l/(a:ℝ) ∧ site.δ ≤ 2*(v:ℝ)^2 ∧
        (v:ℝ) ≤ min 1 (2*(mesh:ℝ)) ∧
        ∀ k : ℕ, max 1 ((site.δ / (v:ℝ)^2)^k) ≤ (2:ℝ)^k := by
  obtain ⟨limit,solve⟩ := history_fine_return_domain (M:=M) (L:=L) par ep big
  refine ⟨limit,?_⟩
  intro base collar small compare carried h e u scale tiny origin mesh wide size family s scheduled
    U N owner center point ξ offset φ tune site level width cover named held V Z i
    o m alphabet mask cut ob z cell address word selected one
  rcases registered_selected_harmonic (grade:=i) selected with many |
    ⟨letter,inRoom,a,lo,hi,four,signed,present⟩
  · omega
  obtain ⟨j,rfl,walk⟩ := address letter inRoom
  refine ⟨j,a,?_⟩
  intro l own Ω x
  obtain ⟨core,source⟩ := held j
  have cap : level j ≤ levels := (read family j).1.isLt
  have period : tune l = (width j)^2 :=
    (history_pad_read (wave family) 1 j).trans (scheduled (read family j).1 (read family j).2)
  have range := band_range par positive base.positive base.small (level j) cap
  have front := history_wave_ratio par positive base.positive base.small cap le_rfl
  have last : site.δ = (bandWidth par levels h levels)^2 := by
    change base.amplitude^base.exponent = _
    rw [scale,(band_endpoints (h:=h) par positive).2,Real.sq_sqrt (Real.rpow_nonneg base.positive.le _)]
  have lower : site.δ ≤ tune l :=
    last.trans_le (((div_le_one front.1).mp front.2.2.2).trans_eq period.symm)
  have pos : 0 < tune l := front.1.trans_eq period.symm
  have sq : Real.sqrt (tune l) = width j := by rw [period,Real.sqrt_sq range.1.le]
  have fits : width j ≤ (mesh:ℝ) := range.2.2.1.trans_eq wide.symm
  obtain ⟨vp,square,span,_,roomy,_,_,_,fee⟩ :=
    registered_harmonic_scale lo four pos (sq.trans_le (range.2.2.1.trans tiny))
      (sq.trans_le fits) (wide.trans_le (tiny.trans (by norm_num)))
  have preimage : ob.symm '' mask = tsupport cut :=
    physicalGridSourceBody_inverse_image site origin mesh o m
  obtain ⟨op,target,inside,real,resident,covers,region,germs⟩ :=
    solve base collar small compare carried origin mesh wide size o (owner j) m (point j)
      (center j) mesh (ξ j) le_rfl core source (by
        obtain ⟨w,hw,_⟩ := present
        have hx : ob.symm w ∈ tsupport cut := by rw [← preimage];exact ⟨w,hw,rfl⟩
        obtain ⟨active,close⟩ := walk _ hx
        exact ⟨w,hw,active,by rw [dist_eq_norm];exact close⟩)
  refine ⟨named j,lo,hi,four,signed,present,range.1,fits,period,lower,?_,op,target,inside,
    real,resident,preimage.symm.trans_le covers,region,?_,⟨_,vp⟩,rfl,square,
    lower.trans span,roomy,fee _ (Real.rpow_nonneg site.positive.le _) lower⟩
  · exact period.trans (Real.sq_sqrt (Real.rpow_nonneg base.positive.le x))
  · intro y hy
    change φ (Sum.inl j.val) ∘ (own.symm : X → M) =ᶠ[𝓝 y] _
    unfold φ
    rw [history_pad_read]
    exact germs y hy

#print axioms history_return_harmonic

end CriticalEmbedding.Feedback.PhysicalBand
