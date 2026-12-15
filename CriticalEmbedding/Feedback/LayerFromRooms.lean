import CriticalEmbedding.Feedback.NominalRooms

/-! The same occupied rooms supply the count, nominal mean, and
normal field for every solved layer. Only the Gaussian quadrature
error in its original coordinates is required per room. -/

noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets RealizedNormalMean
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]


open IsManifold CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Raw" => TensorSection (I:=IM) (M:=M)
variable [T2Space M] [CompactSpace M]


variable {site : MixedPhysicalSite (ℕ⊕ℕ) idx n M}
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M)}
  {J cnt : ℕ} {v d : {s:ℝ//0<s}}



variable [BoundarylessManifold 𝓘(ℝ,E n) M] {stage : ℕ}
universe uVisit

theorem weighted_gram_on (A : PhysicalBand n M) (W : QuarticWeight n M)
    (j : Fin A.count → Fin W.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (e : OpenPartialHomeomorph M X) (I : Finset (Fin A.count)) :
    chartTensorField e ((A.measured W j sw mass).gramOn I).val =
      fun z => ∑ i ∈ I, mass i • bandGram W (j i) e z := by
  rw [read_gram_on]
  funext z
  apply Finset.sum_congr rfl
  intro i _
  let atom : GlobalSamplingPrimary Unit n M :=
    ⟨fun _ => W.realField (j i),fun _ => W.imagField (j i),
      fun _ => W.realSmooth _,fun _ => sw i⟩
  exact atom.chartMean_reweight (fun _ => mass i) (fun _ => nn i) e () z

#print axioms weighted_gram_on


/-- The grid proof only reads the actual placed normal fields. In particular it
does not choose a second family when there are several price receipts. -/
theorem layer_from_placed_fields
    (P : Fin cnt → NormalPlan S site T J v d)
    (par : PhysicalFeedbackParameters n stage)
    (N order : ℕ) (radius C L α quote : ℝ)
    (A : PhysicalBand n M) (W U : QuarticWeight n M)
    (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (room : Fin A.count → Fin cnt) (sheet angle : Fin A.count → ℕ)
    (index : Fin A.count → Fin n → ℤ) (rooms sheets angles : ℕ)
    (D₀ : Fin A.count → Set M) (step : Pos) (K R atom E₀ : ℝ)
    (unique : Injective (fun i => (room i,sheet i,angle i,index i)))
    (ls : ∀ i, sheet i < sheets) (la : ∀ i, angle i < angles)
    (closed : ∀ i, IsClosed (D₀ i)) (inside : ∀ i, D₀ i ⊆ (P (room i)).region)
    (old : ∀ i, tsupport (W.realField (j i)) ⊆ D₀ i ∧ tsupport (W.imagField (j i)) ⊆ D₀ i)
    (live : ∀ i, tsupport (U.realField (l i)) ⊆ D₀ i ∧ tsupport (U.imagField (l i)) ⊆ D₀ i)
    (fine : (step:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (nr : 0 ≤ R) (na : 0 ≤ atom)
    (partition : ∀ x, (∑ i, (P i).mask x) = 1)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ rooms)
    (close : ∀ i, ∀ x ∈ D₀ i, ∀ k, |(site.chart (P (room i)).owner x -
        physicalLatticeSite (step:ℝ) (index i)) k| ≤ (d:ℝ)*(R/site.amplitude^par.β))
    (weights : ∀ i, mass i ≤ ((step:ℝ)/d)^n * atom)
    (columns : ∀ i, SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=U) S par N order radius C L α K
      site d (P (room i)).owner (j i) (l i) (D₀ i))
    (en : 0 ≤ E₀)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target) :
    let r := site.amplitude^(3*blockExponent stage/8192)
    let E₁ := (rooms:ℝ)*(forcingTransitionPrice (site.transition N) N * E₀)
    gridCoefficient n N K rooms sheets angles R atom E₁ (site.transition N) ≤ quote →
    (∀ i, let e := site.chart (P i).owner
      ForcingJet N d (P i).chart.domain (P i).chart.support
        ((P i).nominal - fun z => ∑ a : Fin A.count with room a = i,
            mass a • bandGram W (j a) e z) (E₀*r)) →
    ∀ fields : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (fields i)) →
      SolvedGrid.{uVisit,_,_,0} S par N order radius C L α quote site T d
        ((A.measured U l su mass).withNormals fields) := by
  intro r E₁ budget nominal fields data
  have cover (a : Fin A.count) :
      tsupport ((A.measured W j sw mass).primary.realPosition a) ⊆ (P (room a)).region ∧
      tsupport ((A.measured W j sw mass).primary.imagPosition a) ⊆ (P (room a)).region :=
    ⟨(tsupport_smul_subset_right (fun _ : M => Real.sqrt (mass a)) (W.realField (j a))).trans
        ((old a).1.trans (inside a)),
      (tsupport_smul_subset_right (fun _ : M => Real.sqrt (mass a)) (W.imagField (j a))).trans
        ((old a).2.trans (inside a))⟩
  have price := nominal_room_estimate P (A.measured W j sw mass) room fields data partition
    cover rooms overlap N small (E₀*r)
    (mul_nonneg en (Real.rpow_nonneg site.positive.le _)) smooth (by
      intro i
      dsimp only
      rw [weighted_gram_on A W j sw mass nn]
      exact nominal i)
  refine ⟨A.withNormals fields,W,U,j,l,sw,su,mass,nn,rfl,Fin cnt,inferInstance,room,
    sheet,angle,index,rooms,sheets,angles,fun i => (P i).owner,D₀,step,K,R,atom,E₁,
    unique,ls,la,closed,fun i => (inside i).trans (P (room i)).body,old,live,fine,nr,na,
    ?_,close,weights,columns,budget,?_⟩
  · intro x
    exact ⟨_,overlap x,fun i hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside i hx⟩⟩
  · have eq : (rooms:ℝ)*(forcingTransitionPrice (site.transition N) N * (E₀*r)) = E₁*r := by
      unfold E₁
      ring
    rw [eq] at price
    exact price

#print axioms layer_from_placed_fields

theorem layer_from_rooms
    (P : Fin cnt → NormalPlan S site T J v d)
    (par : PhysicalFeedbackParameters n stage)
    (N order : ℕ) (radius C L α quote : ℝ)
    (A : PhysicalBand n M) (W U : QuarticWeight n M)
    (j : Fin A.count → Fin W.count) (l : Fin A.count → Fin U.count)
    (sw : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField (j i)))
    (su : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (U.imagField (l i)))
    (mass : Fin A.count → ℝ) (nn : ∀ i, 0 ≤ mass i)
    (room : Fin A.count → Fin cnt) (sheet angle : Fin A.count → ℕ)
    (index : Fin A.count → Fin n → ℤ) (rooms sheets angles : ℕ)
    (D₀ : Fin A.count → Set M) (step : Pos) (K R atom H fee E₀ : ℝ)
    (unique : Injective (fun i => (room i,sheet i,angle i,index i)))
    (ls : ∀ i, sheet i < sheets) (la : ∀ i, angle i < angles)
    (closed : ∀ i, IsClosed (D₀ i)) (inside : ∀ i, D₀ i ⊆ (P (room i)).region)
    (old : ∀ i, tsupport (W.realField (j i)) ⊆ D₀ i ∧ tsupport (W.imagField (j i)) ⊆ D₀ i)
    (live : ∀ i, tsupport (U.realField (l i)) ⊆ D₀ i ∧ tsupport (U.imagField (l i)) ⊆ D₀ i)
    (fine : (step:ℝ) ≤ d) (small : (d:ℝ) ≤ 1) (nr : 0 ≤ R) (na : 0 ≤ atom)
    (partition : ∀ x, (∑ i, (P i).mask x) = 1)
    (overlap : ∀ x : M, (Finset.univ.filter fun i => x ∈ (P i).region).card ≤ rooms)
    (close : ∀ i, ∀ x ∈ D₀ i, ∀ k, |(site.chart (P (room i)).owner x -
        physicalLatticeSite (step:ℝ) (index i)) k| ≤ (d:ℝ)*(R/site.amplitude^par.β))
    (weights : ∀ i, mass i ≤ ((step:ℝ)/d)^n * atom)
    (columns : ∀ i, SolvedColumn.{_,_,_,uVisit} (W:=W) (T:=U) S par N order radius C L α K
      site d (P (room i)).owner (j i) (l i) (D₀ i))
    (hn : 0 ≤ H) (en : 0 ≤ E₀)
    (cap : ∀ i, (normalMeanChartPrice site J:ℝ)*(P i).price ≤ H)
    (reserve : (rooms:ℝ)*H ≤ fee * site.δ^(-1:ℝ))
    (smooth : ∀ i, ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) (site.chart i).target) :
    let r := site.amplitude^(3*blockExponent stage/8192)
    let E₁ := (rooms:ℝ)*(forcingTransitionPrice (site.transition N) N * E₀)
    gridCoefficient n N K rooms sheets angles R atom E₁ (site.transition N) ≤ quote →
    (∀ i, let e := site.chart (P i).owner
      ForcingJet N d (P i).chart.domain (P i).chart.support
        ((P i).nominal - fun z => ∑ a : Fin A.count with room a = i,
            mass a • bandGram W (j a) e z) (E₀*r)) →
    ∃ fields : Fin cnt → QuarticMeanField n M, (∀ i, RoomRead (P i) (fields i)) ∧
      let result := (A.measured U l su mass).withNormals fields
      Nonempty (LocalNormals S site result J v fee) ∧
      SolvedGrid.{uVisit,_,_,0} S par N order radius C L α quote site T d result := by
  intro r E₁ budget nominal
  obtain ⟨fields,data,normal⟩ := assemble_normal_plans P rooms H fee hn cap overlap reserve
  refine ⟨fields,data,?_⟩
  intro result
  refine ⟨normal _,?_⟩
  exact layer_from_placed_fields P par N order radius C L α quote A W U j l sw su
    mass nn room sheet angle index rooms sheets angles D₀ step K R atom E₀
    unique ls la closed inside old live fine small nr na partition overlap close weights
    columns en smooth budget nominal fields data

#print axioms layer_from_rooms

end PhysicalBand
end CriticalEmbedding.Feedback
