import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Installation.Bridges

noncomputable section
open Set Function Filter Manifold CriticalEmbedding.Installation
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section QuantitativeMaterialPartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n

open CriticalEmbedding.Convergence.Smoothing

/-- A packing constant is purchased on one fixed compact model ball.
It is independent of every later center, positive scale and finite
family of material labels. -/
theorem uniform_material_packing_price {X₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [FiniteDimensional ℝ X₀]
    (ratio : ℝ) :
    ∃ K : ℕ,0<K ∧ ∀ {κ : Type*} [Fintype κ]
      (points : κ→X₀) (center : X₀) (scale : ℝ),0<scale →
      (∀ i,dist (points i) center≤ratio*scale) →
      (∀ i j,i≠j→scale<dist (points i) (points j)) →
      Fintype.card κ≤K := by
  classical
  have cover : (Metric.closedBall (0:X₀) ratio)⊆
      ⋃ x:X₀,Metric.ball x (1/3:ℝ) := by
    intro x _
    exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨net,covered⟩ := (isCompact_closedBall (0:X₀) ratio).elim_finite_subcover
    (fun x:X₀=>Metric.ball x (1/3:ℝ)) (fun _=>Metric.isOpen_ball) cover
  refine ⟨net.card+1,Nat.succ_pos _,?_⟩
  intro κ _ points center scale hs bounded separated
  let unit := fun i:κ=>scale⁻¹ • (points i-center)
  have inBall (i:κ) : unit i∈Metric.closedBall (0:X₀) ratio := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖scale⁻¹ • (points i-center)‖≤ratio
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs]
    have paid := mul_le_mul_of_nonneg_left (bounded i) (inv_nonneg.mpr hs.le)
    rw [dist_eq_norm] at paid
    calc
      scale⁻¹*‖points i-center‖≤scale⁻¹*(ratio*scale) := paid
      _=ratio := by field_simp [hs.ne']
  have each (i:κ) : ∃ p∈net,dist (unit i) p<(1/3:ℝ) := by
    obtain ⟨p,hp,close⟩ := mem_iUnion₂.mp (covered (inBall i))
    exact ⟨p,hp,Metric.mem_ball.mp close⟩
  choose point member «near» using each
  let choosePoint : κ→↥net := fun i=>⟨point i,member i⟩
  have injective : Injective choosePoint := by
    intro i j eqn
    by_contra different
    have same : point i=point j := congrArg Subtype.val eqn
    have nearI : dist (unit i) (point j)<(1/3:ℝ) := by
      simpa only [same] using «near» i
    have close : dist (unit i) (unit j)<(2/3:ℝ) :=
      (dist_triangle (unit i) (point j) (unit j)).trans_lt (by
        rw [dist_comm (point j) (unit j)]
        linarith only [nearI,«near» j])
    have scaleEq : dist (unit i) (unit j)=dist (points i) (points j)/scale := by
      change dist (scale⁻¹ • (points i-center)) (scale⁻¹ • (points j-center))=_
      rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs]
      have sameDiff : (points i-center)-(points j-center)=points i-points j := by abel
      rw [sameDiff,dist_eq_norm,div_eq_inv_mul]
    rw [scaleEq] at close
    have far : (1:ℝ)<dist (points i) (points j)/scale :=
      (one_lt_div hs).2 (separated i j different)
    linarith
  have card : Fintype.card κ≤net.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective choosePoint injective
  exact card.trans (Nat.le_succ _)

/-- Within a finite cover, select a maximal separated family separately
in each original chart. Every discarded center remains within the
original separation scale of a retained center in the same chart. -/
theorem finite_material_separated_selection {P₀ L₀ X₀ : Type*}
    [PseudoMetricSpace X₀] (source : Finset P₀) (owner : P₀→L₀)
    (point : P₀→X₀) (scale : ℝ) (hs : 0≤scale) :
    ∃ selected : Finset P₀,selected⊆source ∧
      (∀ x∈selected,∀ y∈selected,x≠y → owner x=owner y→scale<dist (point x) (point y)) ∧
      ∀ x∈source,∃ y∈selected,owner y=owner x ∧ dist (point x) (point y)≤scale := by
  classical
  let separated := fun I:Finset P₀=>
    ∀ x∈I,∀ y∈I,x≠y → owner x=owner y→scale<dist (point x) (point y)
  let choices := source.powerset.filter separated
  have inhabited : choices.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    simp [separated]
  obtain ⟨I,hI,maximal⟩ := choices.exists_max_image Finset.card inhabited
  have member := Finset.mem_filter.mp hI
  have subset : I⊆source := Finset.mem_powerset.mp member.1
  have apart : separated I := member.2
  refine ⟨I,subset,apart,?_⟩
  intro x hx
  by_contra failure
  have out : x∉I := by
    intro hit
    exact failure ⟨x,hit,rfl,by simpa using hs⟩
  have far (y:P₀) (hy:y∈I) (same:owner y=owner x) :
      scale<dist (point x) (point y) := by
    apply lt_of_not_ge
    intro «near»
    exact failure ⟨y,hy,same,«near»⟩
  have enlarged : separated (insert x I) := by
    intro a ha c hc distinct same
    rcases Finset.mem_insert.mp ha with rfl|aI
    · rcases Finset.mem_insert.mp hc with rfl|hc
      · exact (distinct rfl).elim
      · exact far c hc same.symm
    · rcases Finset.mem_insert.mp hc with rfl|hc
      · simpa only [dist_comm] using far a aI same
      · exact apart a aI c hc distinct same
  have admissible : insert x I∈choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hx subset),enlarged⟩
  have bound := maximal (insert x I) admissible
  rw [Finset.card_insert_of_notMem out] at bound
  omega

/-- The finite physical cover retains the original chart of each
selected point. Separation is imposed before any smooth weight or
Gaussian table is chosen; no material radius is reduced. -/
theorem finite_separated_material_cover {L₀ : Type*}
    (charts : L₀→OpenPartialHomeomorph M Model) (owner : M→L₀)
    (point : M→Model) (target : ∀ x,point x∈(charts (owner x)).target)
    (material : ∀ x,(charts (owner x)).symm (point x)=x)
    (scale : ℝ) (hs : 0<scale) :
    ∃ I : Finset M,
      (∀ x∈I,∀ y∈I,x≠y → owner x=owner y→scale<dist (point x) (point y)) ∧
      ∀ p:M,∃ x∈I,p∈(charts (owner x)).source ∧
        dist ((charts (owner x)) p) (point x)<2*scale := by
  classical
  let B := fun x:M=>(charts (owner x)).source ∩
    (charts (owner x)) ⁻¹' Metric.ball (point x) scale
  have opened (x:M) : IsOpen (B x) :=
    (charts (owner x)).continuousOn.isOpen_inter_preimage
      (charts (owner x)).open_source Metric.isOpen_ball
  have covers : (univ:Set M)⊆⋃x,B x := by
    intro x _
    have src : x∈(charts (owner x)).source := by
      simpa only [material x] using (charts (owner x)).map_target (target x)
    have same : (charts (owner x)) x=point x :=
      (congrArg (fun p:M=>(charts (owner x)) p) (material x).symm).trans
        ((charts (owner x)).right_inv (target x))
    refine mem_iUnion.mpr ⟨x,src,?_⟩
    change (charts (owner x)) x∈Metric.ball (point x) scale
    rw [same]
    exact Metric.mem_ball_self hs
  obtain ⟨fine,cover⟩ := isCompact_univ.elim_finite_subcover B opened covers
  obtain ⟨I,_,apart,«near»⟩ :=
    finite_material_separated_selection fine owner point scale hs.le
  refine ⟨I,apart,?_⟩
  intro p
  obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp (cover (mem_univ p))
  obtain ⟨y,hy,same,distance⟩ := «near» x hx
  refine ⟨y,hy,?_,?_⟩
  · simpa only [same] using hp.1
  · rw [same]
    exact (dist_triangle ((charts (owner x)) p) (point x) (point y)).trans_lt
      (by have close:=Metric.mem_ball.mp hp.2; linarith)

/-- Only the local support multiplicity enters the derivative price of
a finite sum. Every derivative outside the original closed support is
zero, so the total number of material labels is irrelevant. -/
theorem weighted_jet_sum_overlap {X₀ Y₀ κ : Type*} [Fintype κ]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (field : κ→X₀→Y₀) {Ω B : Set X₀} (opened : IsOpen Ω)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (field i) Ω) (inside : B⊆Ω)
    (v : {s:ℝ // 0<s}) (J K : ℕ) {R : ℝ}
    (price : ∀ i,WeightedJetBound J v B (field i) R)
    (nonneg : 0≤R)
    (overlap : ∀ x∈B,(Finset.univ.filter (fun i:κ=>x∈tsupport (field i))).card≤K) :
    WeightedJetBound J v B (fun x=>∑ i,field i x) ((K:ℝ)*R) := by
  classical
  refine ⟨mul_nonneg (Nat.cast_nonneg _) nonneg,?_⟩
  intro k hk x hx
  have regular (i:κ) (_:i∈(Finset.univ:Finset κ)) : ContDiffAt ℝ k (field i) x :=
    ((smooth i).contDiffAt (opened.mem_nhds (inside hx))).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply regular]
  let live := Finset.univ.filter (fun i:κ=>x∈tsupport (field i))
  have zero (i:κ) (off:x∉tsupport (field i)) :
      iteratedFDeriv ℝ k (field i) x=0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h=>off ((tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=field i) k) h))
  have reduce : (∑ i,iteratedFDeriv ℝ k (field i) x)=
      ∑ i∈live,iteratedFDeriv ℝ k (field i) x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ off
    exact zero i (fun h=>off (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
  rw [reduce]
  calc
    (v:ℝ)^k*‖∑ i∈live,iteratedFDeriv ℝ k (field i) x‖≤
        (v:ℝ)^k*∑ i∈live,‖iteratedFDeriv ℝ k (field i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)
    _=∑ i∈live,(v:ℝ)^k*‖iteratedFDeriv ℝ k (field i) x‖ := by
      rw [Finset.mul_sum]
    _≤∑ _i∈live,R := Finset.sum_le_sum (fun i _=>(price i).2 k hk x hx)
    _=(live.card:ℝ)*R := by simp
    _≤(K:ℝ)*R := mul_le_mul_of_nonneg_right (by exact_mod_cast overlap x hx) nonneg

end QuantitativeMaterialPartition

#print axioms uniform_material_packing_price
#print axioms finite_material_separated_selection
#print axioms finite_separated_material_cover
#print axioms weighted_jet_sum_overlap

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
