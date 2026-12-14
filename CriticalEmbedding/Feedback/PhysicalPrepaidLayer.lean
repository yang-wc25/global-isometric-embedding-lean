import CriticalEmbedding.Feedback.PhysicalKeptColumns
import CriticalEmbedding.Feedback.PhysicalLayerEntry
import CriticalEmbedding.Feedback.HistoryNormalPlan

/-! Prepay one schedule for the installed bands. After entry the
site may change the rooms, active lattice points and Hermite pairs.
Each pair is selected just once in the actual finite sum. -/

noncomputable section
open Set Function Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

namespace PhysicalSampleRoom
local notation "Y" => CriticalEmbedding.E (criticalDim n)
open CriticalEmbedding.Feedback.PhysicalBand
open IsManifold
variable {idx : Type*} [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M] {stage depth : ℕ}

universe uVisit uPoint uNormal

/-- The estimate and installed fields certified by a single numerical
entry, at every finer admissible site. The Hermite index universe is
common to the hypotheses and to the resulting grid. The same
pointwise record holds on the two measured fields at each global slot. -/
def EntryForRoomsWith
    (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n stage)
    (N₀ : ℕ) (grade sizes sheetLimit angleLimit : Fin depth → ℕ)
    (bill reach weightLimit error normal fee ratio : Fin depth → ℝ)
    (old : Fin depth → Pos) (limit : Pos) : Prop :=
    let quote := fun i => earlyLayerQuote atlas win (grade i) (bill i)
      (sizes i) (sheetLimit i) (angleLimit i) (reach i) (weightLimit i) (error i)
    ∀ site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M,
      site.atlas = atlas → site.window = win.window →
      site.exponent = blockExponent stage+2*par.β → site.amplitude ≤ (limit:ℝ) →
    let h := site.amplitude
    h ≤ 1 ∧ h^(blockExponent stage/4096) ≤ 1/2 ∧ ∀ t : Fin depth,
    h ≤ (old t:ℝ) ∧
    bandWidth par depth h (t.val+1) / bandWidth par depth h t.val ≤ ratio t ∧
    quote t * h^(3*blockExponent stage/8192) ≤ h^(blockExponent stage/4096) ∧
    let J := N₀+2
    let N := grade t
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let w := bandWidth par depth h t.val
    let u := 33 * h^(blockExponent stage/2-blockExponent stage/640) / 128
    ((d:ℝ) ≤ w ∧ w ≤ (v:ℝ) ∧ (v:ℝ) ≤ 1 ∧ (v:ℝ) ≤ u ∧
      (d:ℝ)*(2/h^par.β) ≤ u ∧ (d:ℝ)/h^par.β ≤ u ∧ (step:ℝ) ≤ d) ∧
    let size := sizes t
    let sheets := sheetLimit t
    let angles := angleLimit t
    let K := bill t
    let R := reach t
    let atom := weightLimit t
    ∀ {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
      {cnt : ℕ} (rooms : Fin cnt → PhysicalSampleRoom.{_,uPoint} n M)
      (P : Fin cnt → NormalPlan.{_,_,uNormal} S site T J v d)
      (order : ℕ) (radius C L α : ℝ),
    (∀ i, Injective (rooms i).code ∧ ∀ p : (rooms i).Point,
      ((rooms i).code p).1 < sheets ∧ ((rooms i).code p).2.1 < angles) →
    (∀ i, ∀ p : (rooms i).Point,
      let z := physicalLatticeSite (step:ℝ) ((rooms i).code p).2.2
      (rooms i).mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n*atom) ∧
      IsClosed ((rooms i).body p) ∧ (rooms i).body p ⊆ (P i).region ∧
      tsupport ((rooms i).positions.realPosition p) ⊆ (rooms i).body p ∧
      tsupport ((rooms i).positions.imagPosition p) ⊆ (rooms i).body p ∧
      ∀ x ∈ (rooms i).body p, ‖site.chart (P i).owner x - z‖ ≤ (d:ℝ)*(R/site.amplitude^par.β)) →
    (0 ≤ R) → (0 ≤ atom) →
    (∀ x, (∑ i, (P i).mask x) = 1) →
    (∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ size) →
    ∀ keep : (∀ i, (rooms i).Point → (M → Y) → (M → Y) → Prop),
    (∀ (i : Fin cnt) (p : (rooms i).Point), ∃ u v' : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v' ∧
      tsupport u ⊆ (rooms i).body p ∧ tsupport v' ⊆ (rooms i).body p ∧ keep i p u v' ∧
      ∀ (W A : QuarticWeight n M) (j : Fin W.count) (l : Fin A.count),
        W.realField j = (rooms i).positions.realPosition p →
        W.imagField j = (rooms i).positions.imagPosition p →
        A.realField l = u → A.imagField l = v' →
        SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=A) S par N order radius C L α K
          site d (P i).owner j l ((rooms i).body p)) →
    (∀ i, (earlyNormalChartPrice atlas win J:ℝ)*(P i).price ≤ |normal t| * h^(-par.η)) →
    (∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target) →
    (∀ i, ForcingJet N d (P i).chart.domain (P i).chart.support
      ((P i).nominal - (rooms i).reading (site.chart (P i).owner))
      (error t*h^(3*blockExponent stage/8192))) →
    ∃ U : GlobalSamplingPrimary (Fin (Count rooms)) n M,
      (∀ p : Fin (Count rooms), keep (room rooms p) (slot rooms p) (U.realPosition p) (U.imagPosition p)) ∧
      ∃ fields : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (fields i)) ∧
      let result := ((band rooms d).measured (weight rooms d U) id U.imagSmooth (charge rooms)).withNormals fields
      Nonempty (LocalNormals S site result J v (fee t)) ∧
      SolvedGrid.{uVisit,_,_,0} S par N order radius C L α (quote t) site T d result

/-- The limit, the room overlap bound and the full numerical quote
precede the site. Only the actual normal and local jet estimates are
used after it, on the same plan and the same measured positions. -/
theorem prepaid_realize_columns_with
    (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n stage)
    (N₀ : ℕ) (positive : 0 < depth) (angle : par.η < blockExponent stage/400000)
    (grade sizes sheetLimit angleLimit : Fin depth → ℕ)
    (bill reach weightLimit error normal fee ratio : Fin depth → ℝ)
    (feePositive : ∀ i, 0 < fee i) (ratioPositive : ∀ i, 0 < ratio i)
    (old : Fin depth → Pos) :
    ∃ limit : Pos, EntryForRoomsWith.{uVisit,uPoint,uNormal} atlas win par N₀ grade sizes sheetLimit angleLimit
      bill reach weightLimit error normal fee ratio old limit := by
  obtain ⟨limit,enter⟩ := prepaid_layer_entry atlas win par positive angle
    grade sizes sheetLimit angleLimit bill reach weightLimit error normal fee ratio
    feePositive ratioPositive old
  obtain ⟨collar,room⟩ := history_normal_entry par 2
  refine ⟨⟨min (limit:ℝ) (collar:ℝ),lt_min limit.property collar.property⟩,?_⟩
  unfold EntryForRoomsWith
  intro quote site sameAtlas sameWindow exponent small h
  have hp : 0 < h := site.positive
  have priorEntry : h ≤ (limit:ℝ) ∧ h ≤ (collar:ℝ) := le_min_iff.mp small
  obtain ⟨unit,half,each⟩ := enter h hp priorEntry.1
  obtain ⟨fits,travel⟩ := room h hp priorEntry.2
  refine ⟨unit,half,?_⟩
  intro t
  obtain ⟨prior,width,cost,hn,_,exactSite⟩ := each t
  obtain ⟨reserve,budget⟩ := exactSite site sameAtlas sameWindow rfl exponent
  refine ⟨prior,width,cost,?_⟩
  intro J N v d step w u
  have fine : (step:ℝ) ≤ d := mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one hp.le unit par.beta_pos.le)
  have high : w ≤ (v:ℝ) := (band_range par positive hp unit t.val t.isLt.le).2.2.1
  have one : (v:ℝ) ≤ 1 := Real.sqrt_le_one.mpr
    (Real.rpow_le_one hp.le unit (blockExponent_pos stage).le)
  have low : (d:ℝ) ≤ w := by
    change bandWidth par depth h (t.val+1) ≤ w
    rw [(band_step par positive hp unit t.val).2.2.2.2.2]
    exact mul_le_of_le_one_right (band_range par positive hp unit t.val t.isLt.le).1.le
      (Real.rpow_le_one hp.le unit (step_range par positive).1.le)
  have narrow : (d:ℝ)*(2/h^par.β) ≤ u := travel d (low.trans high)
  have tube : (d:ℝ)/h^par.β ≤ u := by
    rw [← mul_one (d:ℝ),mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (Real.rpow_nonneg hp.le _))
      d.property.le).trans narrow
  refine ⟨⟨low,high,one,fits,narrow,tube,fine⟩,?_⟩
  intro size sheets angles K R atom S _ _ _ T cnt rooms P order radius C L α
    names rows nr na partition overlap keep solve paid smooth approximate
  have short : (d:ℝ) ≤ 1 := low.trans (high.trans one)
  have cap := prepaid_room_normal P atlas win sameAtlas sameWindow
    (normal:=|normal t|) (H:=|normal t| * h^(-par.η)) (Real.rpow_pos_of_pos hp (-par.η)).le
    paid (by rw [abs_abs])
  exact realize_columns_with rooms P par N order radius C L α (quote t)
    size sheets angles step K R atom (|normal t| * h^(-par.η)) (fee t) (max 0 (error t))
    names rows fine short nr na partition overlap keep solve hn (le_max_left _ _) cap reserve smooth
    budget.le (fun i => early_layer_local_error (approximate i) le_rfl
      (Real.rpow_pos_of_pos hp _).le)

#print axioms prepaid_realize_columns_with

/-- The estimate and installed fields certified by a single numerical
entry, at every finer admissible site. The Hermite index universe is
common to the hypotheses and to the resulting grid. -/
def EntryForRooms
    (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n stage)
    (N₀ : ℕ) (grade sizes sheetLimit angleLimit : Fin depth → ℕ)
    (bill reach weightLimit error normal fee ratio : Fin depth → ℝ)
    (old : Fin depth → Pos) (limit : Pos) : Prop :=
    let quote := fun i => earlyLayerQuote atlas win (grade i) (bill i)
      (sizes i) (sheetLimit i) (angleLimit i) (reach i) (weightLimit i) (error i)
    ∀ site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M,
      site.atlas = atlas → site.window = win.window →
      site.exponent = blockExponent stage+2*par.β → site.amplitude ≤ (limit:ℝ) →
    let h := site.amplitude
    h ≤ 1 ∧ h^(blockExponent stage/4096) ≤ 1/2 ∧ ∀ t : Fin depth,
    h ≤ (old t:ℝ) ∧
    bandWidth par depth h (t.val+1) / bandWidth par depth h t.val ≤ ratio t ∧
    quote t * h^(3*blockExponent stage/8192) ≤ h^(blockExponent stage/4096) ∧
    let J := N₀+2
    let N := grade t
    let v : Pos := ⟨Real.sqrt (h^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d : Pos := ⟨bandWidth par depth h t.succ.val,
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let step : Pos := ⟨(d:ℝ)*h^par.β,mul_pos d.property (Real.rpow_pos_of_pos site.positive _)⟩
    let w := bandWidth par depth h t.val
    let u := 33 * h^(blockExponent stage/2-blockExponent stage/640) / 128
    ((d:ℝ) ≤ w ∧ w ≤ (v:ℝ) ∧ (v:ℝ) ≤ 1 ∧ (v:ℝ) ≤ u ∧
      (d:ℝ)*(2/h^par.β) ≤ u ∧ (d:ℝ)/h^par.β ≤ u ∧ (step:ℝ) ≤ d) ∧
    let size := sizes t
    let sheets := sheetLimit t
    let angles := angleLimit t
    let K := bill t
    let R := reach t
    let atom := weightLimit t
    ∀ {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
      {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
      {cnt : ℕ} (rooms : Fin cnt → PhysicalSampleRoom.{_,uPoint} n M)
      (P : Fin cnt → NormalPlan.{_,_,uNormal} S site T J v d)
      (order : ℕ) (radius C L α : ℝ),
    (∀ i, Injective (rooms i).code ∧ ∀ p : (rooms i).Point,
      ((rooms i).code p).1 < sheets ∧ ((rooms i).code p).2.1 < angles) →
    (∀ i, ∀ p : (rooms i).Point,
      let z := physicalLatticeSite (step:ℝ) ((rooms i).code p).2.2
      (rooms i).mass p ∈ Ioc (0:ℝ) (((step:ℝ)/d)^n*atom) ∧
      IsClosed ((rooms i).body p) ∧ (rooms i).body p ⊆ (P i).region ∧
      tsupport ((rooms i).positions.realPosition p) ⊆ (rooms i).body p ∧
      tsupport ((rooms i).positions.imagPosition p) ⊆ (rooms i).body p ∧
      ∀ x ∈ (rooms i).body p, ‖site.chart (P i).owner x - z‖ ≤ (d:ℝ)*(R/site.amplitude^par.β)) →
    (0 ≤ R) → (0 ≤ atom) →
    (∀ x, (∑ i, (P i).mask x) = 1) →
    (∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ size) →
    (∀ (i : Fin cnt) (p : (rooms i).Point), ∃ u v' : M → Y,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ u ∧ ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ v' ∧
      tsupport u ⊆ (rooms i).body p ∧ tsupport v' ⊆ (rooms i).body p ∧
      ∀ (W A : QuarticWeight n M) (j : Fin W.count) (l : Fin A.count),
        W.realField j = (rooms i).positions.realPosition p →
        W.imagField j = (rooms i).positions.imagPosition p →
        A.realField l = u → A.imagField l = v' →
        SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=A) S par N order radius C L α K
          site d (P i).owner j l ((rooms i).body p)) →
    (∀ i, (earlyNormalChartPrice atlas win J:ℝ)*(P i).price ≤ |normal t| * h^(-par.η)) →
    (∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target) →
    (∀ i, ForcingJet N d (P i).chart.domain (P i).chart.support
      ((P i).nominal - (rooms i).reading (site.chart (P i).owner))
      (error t*h^(3*blockExponent stage/8192))) →
    ∃ U : GlobalSamplingPrimary (Fin (Count rooms)) n M,
      ∃ fields : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (fields i)) ∧
      let result := ((band rooms d).measured (weight rooms d U) id U.imagSmooth (charge rooms)).withNormals fields
      Nonempty (LocalNormals S site result J v (fee t)) ∧
      SolvedGrid.{uVisit,_,_,0} S par N order radius C L α (quote t) site T d result

/-- The original assertion is obtained on the very same limit by
forgetting the record after the array has been installed. -/
theorem EntryForRoomsWith.forget
    {atlas : BufferedScalarAtlas idx n M} {win : MixedPriceGeometry atlas}
    {par : PhysicalFeedbackParameters n stage} {N₀ : ℕ}
    {grade sizes sheetLimit angleLimit : Fin depth → ℕ}
    {bill reach weightLimit error normal fee ratio : Fin depth → ℝ}
    {old : Fin depth → Pos} {limit : Pos}
    (applyRooms : EntryForRoomsWith.{uVisit,uPoint,uNormal} atlas win par N₀ grade sizes sheetLimit angleLimit
      bill reach weightLimit error normal fee ratio old limit) :
    EntryForRooms.{uVisit,uPoint,uNormal} atlas win par N₀ grade sizes sheetLimit angleLimit
      bill reach weightLimit error normal fee ratio old limit := by
  unfold EntryForRoomsWith at applyRooms
  unfold EntryForRooms
  intro quote site sameAtlas sameWindow exponent small h
  obtain ⟨unit,half,each⟩ := applyRooms site sameAtlas sameWindow exponent small
  refine ⟨unit,half,?_⟩
  intro t
  obtain ⟨prior,width,cost,dimensions,run⟩ := each t
  refine ⟨prior,width,cost,?_⟩
  intro J N v d step w u
  refine ⟨dimensions,?_⟩
  intro size sheets angles K R atom S _ _ _ T cnt rooms P order radius C L α
    names rows nr na partition overlap solve paid smooth approximate
  obtain ⟨U,_,rest⟩ := run rooms P order radius C L α names rows nr na partition overlap
    (fun _ _ _ _ => True) (fun i p => by
      obtain ⟨u₀,v₀,su,sv,tu,tv,column⟩ := solve i p
      exact ⟨u₀,v₀,su,sv,tu,tv,trivial,column⟩) paid smooth approximate
  exact ⟨U,rest⟩

#print axioms EntryForRoomsWith.forget

/-- The limit, the room overlap bound and the full numerical quote
precede the site. Only the actual normal and local jet estimates are
used after it, on the same plan and the same measured positions. -/
theorem prepaid_realize_columns
    (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (par : PhysicalFeedbackParameters n stage)
    (N₀ : ℕ) (positive : 0 < depth) (angle : par.η < blockExponent stage/400000)
    (grade sizes sheetLimit angleLimit : Fin depth → ℕ)
    (bill reach weightLimit error normal fee ratio : Fin depth → ℝ)
    (feePositive : ∀ i, 0 < fee i) (ratioPositive : ∀ i, 0 < ratio i)
    (old : Fin depth → Pos) :
    ∃ limit : Pos, EntryForRooms.{uVisit,uPoint,uNormal} atlas win par N₀ grade sizes sheetLimit angleLimit
      bill reach weightLimit error normal fee ratio old limit := by
  obtain ⟨limit,applyRooms⟩ := prepaid_realize_columns_with.{uVisit,uPoint,uNormal} atlas win par N₀ positive angle
    grade sizes sheetLimit angleLimit bill reach weightLimit error normal fee ratio
    feePositive ratioPositive old
  refine ⟨limit,?_⟩
  exact applyRooms.forget

#print axioms prepaid_realize_columns
end PhysicalSampleRoom
end CriticalEmbedding.Endpoint
