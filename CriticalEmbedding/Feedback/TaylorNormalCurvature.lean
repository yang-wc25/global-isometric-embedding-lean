import CriticalEmbedding.Feedback.TaylorNormalPairing

/-!
# Curvature forced by the purchased normal layer

The position budget comes from the zeroth jet of the actual in-image
displacement. Charge each slot only on its occupied support and sum at
the observation. Pairing with the second form then gives a strict
curvature bound at the original Taylor point.
-/

noncomputable section
open Set Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean

universe u w
variable {n : ℕ} {M : Type u} {idx : Type w} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {a : ℝ // 0 < a}

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem position_value {k N : ℕ} {width : Pos} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} (sheet : NormalMeanChart S k F e σ)
    (cost : SourcePrices sheet N width) (y : X) (hy : y ∈ sheet.domain)
    (ann : ∀ q ∈ (sheet.row y).ker, sheet.forcing y q = 0) :
    ‖sheet.position y‖ ≤ cost.positionPrice sheet := by
  let Fc := F ∘ (e.symm : X → M)
  let cols := fun (i : Fin k) (z : X) ↦ sheet.frame z (EuclideanSpace.single i 1)
  let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
  let move := inImageNormalDisplacement σ Fc cols (signedForm sheet)
  have budget : JetBudget (N+1) width sheet.domain sheet.domain move (cost.positionPrice sheet) :=
    inImage_frame_position_jetBudget σ Fc sheet.frame ident (signedForm sheet)
      sheet.openDomain (N+1) width cost.upper cost.lower cost.forcing cost.frame 1 cost.row
      cost.positive cost.shape (signedForm_smooth sheet) cost.classBound cost.rowJets
      cost.forcingJets cost.frameJets (id_strength_budget (k:=k) sheet.domain (N+1) width)
  have same : sheet.position y = move y :=
    position_eq_inImage sheet y hy ann
      (UniformPolar.injective_of_lower (normalRowEntryMap σ Fc cols y)
        cost.lower cost.positive (cost.classBound y hy).2)
  rw [same]
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
    (budget.2.2 0 (Nat.zero_le _) y hy)

variable [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M} {P : PhysicalBand n M} {N : ℕ} {width : {a : ℝ // 0 < a}} {fee : ℝ}

/-- A slot is charged using the chart and the row prices of its own book. -/
theorem LocalNormals.slot_value (book : LocalNormals S site P N width fee)
    (l : Fin P.normals) (x : M) :
    ‖(P.field l).field x‖ ≤ normalMeanOccupiedPrice
      ((site.chart (book.owner l)).symm '' (book.chart l).support) x
      ((normalMeanChartPrice site N:ℝ)*(book.source l).positionPrice (book.chart l)) := by
  classical
  let e := site.chart (book.owner l)
  let sheet := book.chart l
  let cost := book.source l
  change ‖(P.field l).field x‖ ≤ normalMeanOccupiedPrice (e.symm '' sheet.support) x
    ((normalMeanChartPrice site N:ℝ)*cost.positionPrice sheet)
  by_cases hit : x ∈ e.symm '' sheet.support
  · simp only [normalMeanOccupiedPrice,if_pos hit]
    obtain ⟨y,inside,same⟩ := hit
    have hy := sheet.buffered inside
    have placed : (P.field l).field x = sheet.position y := by
      rw [← same]
      exact (book.germ l y hy).self_of_nhds
    have paid := position_value sheet cost y hy (book.kernel l y hy)
    rw [placed]
    exact paid.trans ((one_mul (cost.positionPrice sheet)).symm.le.trans
      (mul_le_mul_of_nonneg_right (one_le_normalMeanChartPrice site N)
        ((norm_nonneg _).trans paid)))
  have off : x ∉ tsupport (P.field l).field := fun h ↦ hit (book.support l h)
  have vanish : (P.field l).field x = 0 := (notMem_tsupport_iff_eventuallyEq.mp off).self_of_nhds
  simp only [vanish,norm_zero,normalMeanOccupiedPrice,if_neg hit,le_rfl]

/-- Bound the sum of all the actual position norms before cancellation.
No factor for the number of slots is introduced. -/
theorem LocalNormals.layer_value (book : LocalNormals S site P N width fee)
    (i : idx) (z : X) (seen : z ∈ site.obs i) :
    let x := (site.chart i).symm z
    (∑ l, ‖(P.field l).field x‖) ≤ fee * site.δ^(-1:ℝ) ∧
      ‖P.normal.field x‖ ≤ fee * site.δ^(-1:ℝ) := by
  intro x
  have paid : (∑ l, ‖(P.field l).field x‖) ≤ fee * site.δ^(-1:ℝ) :=
    (Finset.sum_le_sum (s:=Finset.univ) fun l _ ↦ book.slot_value l x).trans
      (book.price i z seen)
  refine ⟨paid,?_⟩
  change ‖(∑ l, (P.field l).field) x‖ ≤ _
  rw [Finset.sum_apply]
  exact (norm_sum_le _ _).trans paid

private theorem multiply_price {t p a b c : ℝ} (tp : 0 < t) (ap : 0 < a)
    (cn : 0 ≤ c) (low : a < b*c) (high : b ≤ p * t^(-1:ℝ)) :
    0 < p ∧ t*a < p*c := by
  have strict : t*a < p*c := by
    calc
      _ < t*(b*c) := mul_lt_mul_of_pos_left low tp
      _ ≤ t*((p*t^(-1:ℝ))*c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right high cn) tp.le
      _ = p*c := by
        rw [Real.rpow_neg_one,← mul_assoc,← mul_assoc,mul_comm t p,mul_assoc p t,
          mul_inv_cancel₀ tp.ne',mul_one]
  exact ⟨pos_of_mul_pos_left ((mul_pos tp ap).trans strict) cn,strict⟩

variable {depth : ℕ} {family : Fin depth → PhysicalBand n M} {s : Fin depth → ℝ}
  {k : Fin depth} {l : Fin (family k).normals} {i : idx}
  {z v : CriticalEmbedding.E n}

/-- A negative Taylor layer forces positive spending at its original
slot and a quantitative lower bound on the very same physical array. -/
theorem NegativeTaylorLayer.curvature {L : ℝ}
    (negative : NegativeTaylorLayer site family s k l L (site.chart i) z v)
    (seen : z ∈ site.obs i) (pos : 0 < L)
    (books : ∀ j, Nonempty (LocalNormals S site (family j) N width fee))
    (book : LocalNormals S site (family k) N width fee) :
    let d := site.chart i
    let x := d.symm z
    let II := nativeSecondFormArray (site.G ∘ (d.symm : X → M)) z v v
    let room := (site.chart (book.owner l)).symm '' (book.chart l).support
    let toll := (normalMeanChartPrice site N:ℝ)*(book.source l).positionPrice (book.chart l)
    x ∈ room ∧ 0 < normalMeanOccupiedPrice room x toll ∧
      0 < fee ∧ site.δ * |site.slope| * (L/8) < fee * ‖II‖ := by
  intro d x II room toll
  obtain ⟨_,_,_,_,lower,_,_,moved,_⟩ := negative.pairing_bounds seen pos books book
  have paid : ‖(family k).normal.field x‖ ≤ fee * site.δ^(-1:ℝ) :=
    (book.layer_value i z seen).2
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have amount : 0 < |site.slope| * (L/8) :=
    mul_pos (abs_pos.mpr site.slope_ne) (div_pos pos (by norm_num))
  obtain ⟨fp,bound⟩ := multiply_price dp amount (norm_nonneg II) lower paid
  refine ⟨book.support l negative.1,(norm_pos_iff.mpr moved).trans_le (book.slot_value l x),fp,?_⟩
  rw [mul_assoc]
  exact bound

/-- Remove the original test-vector length by applying the two
operator norm bounds to the same observed Hessian. -/
theorem NegativeTaylorLayer.curvature_array {B : ℝ}
    (negative : NegativeTaylorLayer site family s k l (B*‖v‖^2) (site.chart i) z v)
    (seen : z ∈ site.obs i) (pos : 0 < B*‖v‖^2)
    (books : ∀ j, Nonempty (LocalNormals S site (family j) N width fee))
    (book : LocalNormals S site (family k) N width fee) :
    let d := site.chart i
    let array := nativeSecondFormArray (site.G ∘ (d.symm : X → M)) z
    0 < fee ∧ site.δ * |site.slope| * (B/8) < fee * ‖array‖ := by
  intro d array
  obtain ⟨_,_,fp,lower⟩ := negative.curvature seen pos books book
  have estimate : ‖array v v‖ ≤ ‖array‖*‖v‖*‖v‖ :=
    ((array v).le_opNorm v).trans (mul_le_mul_of_nonneg_right (array.le_opNorm v) (norm_nonneg _))
  refine ⟨fp,?_⟩
  by_contra! high
  have upper : fee * ‖array v v‖ ≤ site.δ * |site.slope| * ((B*‖v‖^2)/8) := by
    calc
      _ ≤ fee * (‖array‖*‖v‖*‖v‖) := mul_le_mul_of_nonneg_left estimate fp.le
      _ = (fee*‖array‖)*‖v‖^2 := by ring
      _ ≤ (site.δ*|site.slope|*(B/8))*‖v‖^2 :=
        mul_le_mul_of_nonneg_right high (sq_nonneg _)
      _ = _ := by ring
  exact (not_lt_of_ge upper) lower

#print axioms LocalNormals.slot_value
#print axioms LocalNormals.layer_value
#print axioms NegativeTaylorLayer.curvature
#print axioms NegativeTaylorLayer.curvature_array

end CriticalEmbedding.Feedback.PhysicalBand
end
