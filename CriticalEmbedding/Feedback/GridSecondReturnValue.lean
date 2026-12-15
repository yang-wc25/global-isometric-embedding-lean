import CriticalEmbedding.Feedback.FailedGridSecondForcing
import CriticalEmbedding.Feedback.HistoryMixedSpectrum

/-!
# A heavy second row on the chosen physical cell

The table in row zero of the mixed spectrum is the negative Gram.
Read its constant coefficient separately from its complete folded sum.
Only the oscillatory alternative selects a nonzero word. Its entry is
nonzero at the original point and in the original diagonal direction.
-/

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Feedback.PhysicalBand

variable {n : ℕ} {M L : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)

section Read

variable {κ Cut : Type*} [DecidableEq κ] [Fintype Cut]
  {site : MixedPhysicalSite κ L n M} {U V Z : MixedPhysicalWeight κ n M}
  (G : RegisteredGridSpectrum site U V Z 0 Cut)
local notation "Row" => κ →₀ ℤ

private theorem second_table_gram
    (site : MixedPhysicalSite κ L n M) (U V Z : MixedPhysicalWeight κ n M) (j : L) (y v : X) :
    let e := site.chart j
    let θ := materialIntegerAngle (site.phase j) (site.wavelength j) y
    trigRealize θ (site.forcing U V Z 0 j v v y) =
      -‖mvfderiv IM U.weight.field (e.symm y) (inverseChartTangent e y v)‖^2 := by
  intro e θ
  let k := U.carriers (site.phase j) (site.wavelength j)
  change trigRealize (k.angle y) (-physicalGramCoefficients k k e y v v) = _
  rw [map_neg,physicalGramCoefficients_realize k k e y v v rfl,weightFourierPairing_eq]
  exact congrArg (fun r : ℝ ↦ -r)
    (real_inner_self_eq_norm_sq (mvfderiv IM U.weight.field (e.symm y) (inverseChartTangent e y v)))

private theorem second_phase (m : Row) (φ : κ → X → ℝ) (wave : κ → ℝ) (y : X) :
    Complex.exp ((materialIntegerAngle φ wave y m:ℂ)*Complex.I) = materialIntegerPhase m φ wave y := by
  change _ = ∏ l ∈ m.support, Complex.exp (Complex.I*((φ l y/wave l:ℝ):ℂ))^(m l)
  rw [congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ wave) y,
    mul_comm Complex.I] <;> rfl

/-- Exact local Fourier identity. The constant row occurs once and each
opposite pair of surviving frequencies has one representative. -/
theorem RegisteredGridSpectrum.second_cell_gram (c : Cut) (y v : X) (hy : y ∈ G.body c) :
    let j := G.origin c
    let e := site.chart j
    let row := site.forcing U V Z 0 j v v y
    -‖mvfderiv IM U.weight.field (e.symm y) (inverseChartTangent e y v)‖^2 =
      row.1 0 + ∑ m ∈ G.labels c,
        (materialIntegerPhase m (site.phase j) (site.wavelength j) y * foldedIntegerSource row m).re := by
  intro j e row
  have folded := trigRealize_selectedReturnWordSet (G.palette c) ((0 : Fin 3).val+2)
    (G.body c) (site.forcing U V Z 0 j) (G.support c)
    (materialIntegerAngle (site.phase j) (site.wavelength j) y) y hy v v
  simp only [second_phase] at folded
  exact (second_table_gram site U V Z j y v).symm.trans folded

/-- At the owner of the cell the transported vector is exactly the
input vector. No compatibility across different charts is needed. -/
theorem RegisteredGridSpectrum.selected_owner_entry (c : Cut) (y v : X)
    (target : y ∈ (site.chart (G.origin c)).target) (m : Row) (member : m ∈ G.labels c) :
    let j := G.origin c
    let row := site.forcing U V Z 0 j v v y
    ∃ a : Fin G.count, mixedGridCell G.labels a = c ∧ mixedGridLabel G.labels a = m ∧
      G.entry a j y v v = G.partition c ((site.chart j).symm y) *
        (materialIntegerPhase m (site.phase j) (site.wavelength j) y * foldedIntegerSource row m).re := by
  intro j row
  let e := site.chart j
  have localId : ((e : M → X) ∘ (e.symm : X → M)) =ᶠ[𝓝 y] id :=
    (show EqOn ((e : M → X) ∘ (e.symm : X → M)) id e.target
      from fun _ h ↦ e.right_inv h).eventuallyEq_of_mem (e.open_target.mem_nhds target)
  have same : fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y v = v := by
    rw [localId.fderiv_eq,fderiv_id] <;> rfl
  let a := (mixedGridIndex G.labels).symm ⟨c,⟨m,member⟩⟩
  have cell : mixedGridCell G.labels a = c := by
    change ((mixedGridIndex G.labels) ((mixedGridIndex G.labels).symm ⟨c,⟨m,member⟩⟩)).1 = c
    rw [Equiv.apply_symm_apply]
  have label : mixedGridLabel G.labels a = m := by
    change ((mixedGridIndex G.labels) ((mixedGridIndex G.labels).symm ⟨c,⟨m,member⟩⟩)).2.1 = m
    rw [Equiv.apply_symm_apply]
  refine ⟨a,cell,label,?_⟩
  simp only [RegisteredGridSpectrum.entry,cell,label]
  change G.partition c (e.symm y) * (materialIntegerPhase m (site.phase j)
    (site.wavelength j) (e (e.symm y)) * foldedIntegerSource (site.forcing U V Z 0 j
      (fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y v)
      (fderiv ℝ ((e : M → X) ∘ (e.symm : X → M)) y v) (e (e.symm y))) m).re = _
  rw [same,e.right_inv target]

/-- The large return may be entirely constant. In the other case keep
the total signed reading and identify a live entry without dividing by
the cardinality of a state-dependent list. -/
def GridSecondReturnAt (c : Cut) (y v : X) (B : ℝ) : Prop :=
  let j := G.origin c
  let w := G.partition c ((site.chart j).symm y)
  let row := site.forcing U V Z 0 j v v y
  let term := fun m ↦
    (materialIntegerPhase m (site.phase j) (site.wavelength j) y * foldedIntegerSource row m).re
  B/4 < |w * row.1 0| ∨
    (B/4 < |w * ∑ m ∈ G.labels c, term m| ∧
      ∃ m ∈ G.labels c, m ≠ 0 ∧ foldedIntegerSource row m ≠ 0 ∧
        ∃ a : Fin G.count, mixedGridCell G.labels a = c ∧ mixedGridLabel G.labels a = m ∧
          G.entry a j y v v = w * term m ∧ G.entry a j y v v ≠ 0)

private theorem signed_parts {w d r g B : ℝ} (eq : -g = d+r) (large : B/2 < w*g) :
    B/4 < |w*d| ∨ B/4 < |w*r| := by
  have tri := abs_add_le (w*d) (w*r)
  rw [← mul_add,← eq,mul_neg,abs_neg] at tri
  by_cases h : B/4 < |w*d|
  · exact Or.inl h
  exact Or.inr (by linarith only [large,le_abs_self (w*g),tri,le_of_not_gt h])

/-- Split the heavy Gram alternative on the very same registered cell. -/
theorem RegisteredGridSpectrum.second_return_of_gram (c : Cut) (y v : X)
    (hy : y ∈ G.body c) (target : y ∈ (site.chart (G.origin c)).target)
    {B : ℝ} (nonneg : 0 ≤ B)
    (heavy : let e := site.chart (G.origin c)
      B/2 < G.partition c (e.symm y) *
        ‖mvfderiv IM U.weight.field (e.symm y) (inverseChartTangent e y v)‖^2) :
    GridSecondReturnAt G c y v B := by
  unfold GridSecondReturnAt
  intro j w row term
  rcases signed_parts (w := w) (B := B) (G.second_cell_gram c y v hy) heavy with mean | loud
  · exact Or.inl mean
  refine Or.inr ⟨loud,?_⟩
  have nz : w * (∑ m ∈ G.labels c, term m) ≠ 0 :=
    abs_pos.mp (lt_of_le_of_lt (div_nonneg nonneg (by norm_num : (0:ℝ) ≤ 4)) loud)
  have find : ∃ m ∈ G.labels c, w * term m ≠ 0 := by
    by_contra none
    apply nz
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro m hm
    by_contra live
    exact none ⟨m,hm,live⟩
  obtain ⟨m,member,live⟩ := find
  obtain ⟨a,cell,label,read⟩ := G.selected_owner_entry c y v target m member
  have active : foldedIntegerSource row m ≠ 0 := by
    intro gone
    exact live (by simp only [term,gone,mul_zero,Complex.zero_re])
  have selected : m ∈ selectedReturnWordSet (G.palette c) ((0 : Fin 3).val+2)
      (G.body c) (site.forcing U V Z 0 j) := member
  refine ⟨m,member,(selectedReturnWordSet_spec selected).1,active,a,cell,label,read,?_⟩
  exact fun zero ↦ live (read.symm.trans zero)

/-- Accept a diagonal chosen before the field, including one pushed
forward from a prescribed Taylor direction. -/
theorem RegisteredGridSpectrum.second_return_of_direction (c : Cut) (y v : X)
    (hy : y ∈ G.body c) (target : y ∈ (site.chart (G.origin c)).target)
    {B : ℝ} (nonneg : 0 ≤ B) (pos : 0 < G.partition c ((site.chart (G.origin c)).symm y))
    (heavy : let e := site.chart (G.origin c)
      B < |G.partition c (e.symm y) * quarticPacketComponent e v v site.demand.val y|) :
    let e := site.chart (G.origin c)
    B/2 < |G.partition c (e.symm y) *
      quarticPacketComponent e v v (quarticSecondForcing site.demand U.weight) y| ∨
      GridSecondReturnAt G c y v B := by
  intro e
  rcases second_forcing_split_of_weighted_direction site.demand e y v pos heavy U.weight with rest | gram
  · exact Or.inl rest
  exact Or.inr (G.second_return_of_gram c y v hy target nonneg gram)

end Read

section History

variable [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "Reg" => (ℕ ⊕ ℕ)

/-- The actual history grid and its first nonlinear spectrum. The
cell and direction precede the entire primary draw and its cover. -/
theorem GridSecondForcingAt.history_second_return
    (site : MixedPhysicalSite Reg L n M) (i : L) (z : X)
    {B : ℝ} (nonneg : 0 ≤ B)
    (failed : GridSecondForcingAt site.atlas site.center site.scale site.demand i z B)
    (origin : L → X) (mesh : {s : ℝ // 0 < s}) (box : Finset (Fin n → ℤ))
    (enough : ∀ j x, x ∈ tsupport (site.atlas.part j) →
      gridCardinalStencil (nativeChart (site.chart j) (origin j) mesh x) ⊆ box) :
    let x := (site.chart i).symm z
    let N := (Fintype.card L * 2^n : ℕ)
    let under := B / (site.atlas.activeTaylorPrice^2 * (N:ℝ))
    let P := physicalGridPartition site.atlas site.center site.scale origin mesh box enough
    ∃ c : (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ))),
      let j := c.val.1
      let e := site.chart j
      let y := e x
      let w := P c x
      0 < w ∧ (∀ d, P d x ≤ w) ∧ 1 ≤ (N:ℝ) * w ∧ e.symm y = x ∧
      y ∈ physicalGridSourceBody site.atlas site.center site.scale origin mesh j c.val.2 ∧
      Metric.ball y site.atlas.radius ⊆ site.obs j ∧
      ∃ v : X, v ≠ 0 ∧ under * ‖v‖^2 < |w * quarticPacketComponent e v v site.demand.val y| ∧
        ∀ (U : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover site U),
          let G := historyMixedSpectrum site origin mesh box enough U U U 0 cover (by simp) (by simp)
          (under * ‖v‖^2)/2 < |w *
            quarticPacketComponent e v v (quarticSecondForcing site.demand U.weight) y| ∨
            GridSecondReturnAt G c y v (under * ‖v‖^2) := by
  intro x N under P
  obtain ⟨c,pos,mx,paid,window,same,body,ball,_,v,nz,loud,split⟩ := failed origin mesh box enough
  refine ⟨c,?_⟩
  intro j e y w
  refine ⟨pos,mx,paid,same,body,ball,v,nz,loud,?_⟩
  intro U cover G
  rcases split U.weight with rest | gram
  · exact Or.inl rest
  have rate : 0 ≤ under := div_nonneg nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have read : G.partition c (e.symm y) = w := congrArg (fun p ↦ P c p) same
  apply Or.inr
  apply G.second_return_of_gram c y v body (e.map_source window.1) (mul_nonneg rate (sq_nonneg ‖v‖))
  change (under * ‖v‖^2)/2 < G.partition c (e.symm y) *
    ‖mvfderiv IM U.weight.field (e.symm y) (inverseChartTangent e y v)‖^2
  rw [read]
  exact gram

end History

#print axioms RegisteredGridSpectrum.second_cell_gram
#print axioms GridSecondReturnAt
#print axioms RegisteredGridSpectrum.second_return_of_gram
#print axioms RegisteredGridSpectrum.second_return_of_direction
#print axioms GridSecondForcingAt.history_second_return
#print axioms RegisteredGridSpectrum.selected_owner_entry

end CriticalEmbedding.Convergence
end
