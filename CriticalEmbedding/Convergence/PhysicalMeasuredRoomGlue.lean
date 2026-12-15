import CriticalEmbedding.Convergence.PhysicalMeasuredCompactObserver
import CriticalEmbedding.Feedback.FreshCenterOverlap
import CriticalEmbedding.Feedback.FreshRadialPhysical

/-! Subtract the full-space receiver inside its own chart, then and only
then charge the observer sum by the number of physically live rooms. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
namespace FreshRadialWindow
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Chart" => OpenPartialHomeomorph M X
local notation "Model₁" => 𝓘(ℝ,X)
local notation "Demand" => TensorSection (I := Model₁) (M := M)

/-- The first premise is the signed tail on the actual selected grid.
The second is the price of that very same uncut quadrature against the
true tensor; it is not an additional price for every lattice node. -/
theorem measured_thermal_cancellation {I : Type*} [Fintype I] {J : I → Type*}
    [∀ t, Fintype (J t)] (V : ∀ t, GlobalSamplingPrimary (J t) n M)
    (H : Demand) (gain : ℝ) (e : Chart) (u v : X)
    (mass : ∀ t, J t → ℝ) (raw : ∀ t, J t → X → ℝ)
    {m : ℕ} {w : Pos} {Ω : Set X} {x : X} {charge residual : ℝ}
    (op : IsOpen Ω) (hit : x ∈ Ω)
    (tail : ForcingJet m w Ω {x} (fun y =>
        ∑ t, ∑ i, gain*((V t).chartMean e i y u v - mass t i*raw t i y)) charge)
    (low : ForcingJet m w Ω {x} (fun y =>
        gain*((∑ t, ∑ i, mass t i*raw t i y)-chartTensorField e H y u v)) residual) :
    ForcingJet m w Ω {x} (fun y => measuredCompactError V H gain e y u v)
      (charge+residual) := by
  have inside := singleton_subset_iff.mpr hit
  apply ForcingJet.congr op inside (ForcingJet.add op inside tail low)
  intro z _
  simp only [measuredCompactError,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,← Finset.mul_sum,
    Finset.sum_sub_distrib,Pi.add_apply]
  ring
#print axioms measured_thermal_cancellation

variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M] {L : Type*} [Fintype L]

/-- The 4w source body and a w flight lie inside the 6w plateau of an
observer window. This controls all closed bodies at their own points,
without shrinking the disks to avoid boundary cases. -/
theorem compact_room_overlap {I : Type*} [Fintype I]
    (charts : L → Chart) (owner : I → L) (center : I → X) (w : Pos) (cap : ℕ)
    (K : I → Set M)
    (outer : ∀ i, Metric.closedBall (center i) (16*(w:ℝ)) ⊆ (charts (owner i)).target)
    (paid : ∀ x : M, (Finset.univ.filter (fun i : I =>
      x ∈ tsupport (materialPhysicalBump (charts (owner i)) (center i) w))).card ≤ cap)
    (flight : ∀ i p, p ∈ K i →
      ∃ z : X, dist z (center i) ≤ 4*(w:ℝ) ∧ dist (charts (owner i) p) z ≤ (w:ℝ))
    (live : ∀ i, K i ⊆ (charts (owner i)).source) (p : M) :
    (Finset.univ.filter (fun i => p ∈ K i)).card ≤ (Fintype.card L * freshObserverCount n)*cap := by
  refine (Finset.card_le_card ?_).trans (fresh_observer_overlap charts owner center w cap outer paid p)
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  obtain ⟨z,l,r⟩ := flight i p h
  have one := (fresh_observer_plateau _ _ z _ w (outer i) l r).2.eq_of_nhds
  change materialPhysicalBump (charts (owner i)) (center i) (freshObserverWidth w)
    ((charts (owner i)).symm ((charts (owner i)) p)) = 1 at one
  rw [(charts (owner i)).left_inv (live i h)] at one
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,?_⟩
  by_contra off
  exact one_ne_zero (one.symm.trans (image_eq_zero_of_notMem_tsupport off))
#print axioms compact_room_overlap

/-- The full observer fee is selected before any installation or
lattice. No price for the total number of owners occurs. In particular,
the untruncated receiver is not itself part of any support hypothesis. -/
theorem measured_room_rates (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ (j : L) (w : Pos), (w:ℝ) ≤ 1 →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (cap : ℕ)
      (K : I → Set M) (O : I → Set X) (gain tailFee lowFee : ℝ),
    let charts := A.nativeCharts c s
    let f := charts j
    let e := fun i => charts (owner i)
    let unit := EuclideanSpace.basisFun (Fin n) ℝ
    (∀ x : M, (Finset.univ.filter (fun i : I => x ∈ K i)).card ≤ cap) →
    (∀ i, IsClosed (K i)) → (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    0 ≤ tailFee → 0 ≤ lowFee →
    ∀ {P : I → Type*} [∀ i, Fintype (P i)]
      {J : ∀ i, P i → Type*} [∀ i t, Fintype (J i t)]
      (V : ∀ i t, GlobalSamplingPrimary (J i t) n M)
      (H : I → Demand) (mass : ∀ i t, J i t → ℝ)
      (raw : ∀ i t, J i t → Fin n → Fin n → X → ℝ),
    (∀ i t b, tsupport ((V i t).realPosition b) ⊆ K i ∧
      tsupport ((V i t).imagPosition b) ⊆ K i) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a b,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (unit a) (unit b)-mass i t k*raw i t k a b y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*((∑ t, ∑ k, mass i t k*raw i t k a b y)-
        chartTensorField (e i) (H i) y (unit a) (unit b))) lowFee) →
    ∀ z ∈ A.observationSet c s j, ∀ u v : X,
      ForcingJet m w f.target {z} (fun y => ∑ i, measuredCompactError (V i) (H i) gain f y u v)
        ((cap:ℝ)*
          (C*(tailFee+lowFee)*(‖u‖*‖v‖))) := by
  obtain ⟨C,hC,transfer⟩ := measured_compact_observer A body closed inside m
  refine ⟨C,hC,?_⟩
  intro c s hs j w hw I _ owner cap K O gain tailFee lowFee charts f e unit paid
    closedK bodyK op hp lp P _ J _ V H mass raw supp off charge z hz u v
  have hf : f ∈ maximalAtlas Model₁ ∞ M :=
    nativeChart_mem_maximalAtlas (A.smoothChart j) (c j) s
  have hz₀ : z ∈ f.target := nativeOuterCutoff_support_in_chart (A.supportCutoff j) _ _ hz
  have count := paid (f.symm z)
  let val := C*(tailFee+lowFee)*(‖u‖*‖v‖)
  have vp : 0 ≤ val := mul_nonneg (mul_nonneg hC (add_nonneg hp lp))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let field := fun i y => measuredCompactError (V i) (H i) gain f y u v
  let fee := fun i => if f.symm z ∈ K i then val else 0
  have each (i : I) : ForcingJet m w f.target {z} (field i) (fee i) := by
    have balance (p : M) (h : p ∈ K i) : e i p ∈ O i ∧ ∀ a b,
        ForcingJet m w (O i) {e i p} (fun y =>
          measuredCompactError (V i) (H i) gain (e i) y (unit a) (unit b)) (tailFee+lowFee) := by
      obtain ⟨hit,both⟩ := charge i p h
      refine ⟨hit,fun a b => ?_⟩
      exact measured_thermal_cancellation (V i) (H i) gain (e i) (unit a) (unit b) (mass i)
        (fun t k => raw i t k a b) (op i) hit (both a b).1 (both a b).2
    have transferred := transfer c s hs (owner i) j w hw (K i) (closedK i) (bodyK i)
      (V i) (H i) gain (O i) (tailFee+lowFee) (op i) (add_nonneg hp lp)
        (supp i) (off i) balance z hz u v
    dsimp only [fee]
    split_ifs with visit
    · exact transferred
    · have zero : field i =ᶠ[𝓝 z] (0 : X → ℝ) := by
        filter_upwards [measured_compact_off (V i) (H i) gain f hf (K i)
          (closedK i) (supp i) (off i) z hz₀ visit] with y hy
        exact congrArg (fun R : ChartForm X => R u v) hy
      refine ⟨transferred.smooth,transferred.budget.1,le_rfl,?_⟩
      intro k _ y hy
      rw [mem_singleton_iff] at hy
      subst y
      rw [((zero.iteratedFDeriv ℝ k).eq_of_nhds)]
      simp
  refine (ForcingJet.sum f.open_target (singleton_subset_iff.mpr hz₀) Finset.univ field fee
    (fun i _ => each i)).increase ?_
  dsimp only [fee]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) vp


#print axioms measured_room_rates

/-- Arbitrary flight, even when the receiving tensor extends beyond
its original 4w footprint: only the wider 12w overlap can be used. -/
theorem measured_room_observer (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ (j : L) (w : Pos), (w:ℝ) ≤ 1 →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X) (cap : ℕ)
      (K : I → Set M) (O : I → Set X) (gain tailFee lowFee : ℝ),
    let charts := A.nativeCharts c s
    let f := charts j
    let e := fun i => charts (owner i)
    let unit := EuclideanSpace.basisFun (Fin n) ℝ
    (∀ i, Metric.closedBall (center i) (16*(w:ℝ)) ⊆ (e i).target) →
    (∀ x : M, (Finset.univ.filter (fun i : I =>
      x ∈ tsupport (materialPhysicalBump (e i) (center i) w))).card ≤ cap) →
    (∀ i p, p ∈ K i → ∃ z : X, dist z (center i) ≤ 4*(w:ℝ) ∧ dist (e i p) z ≤ (w:ℝ)) →
    (∀ i, IsClosed (K i)) → (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    0 ≤ tailFee → 0 ≤ lowFee →
    ∀ {P : I → Type*} [∀ i, Fintype (P i)]
      {J : ∀ i, P i → Type*} [∀ i t, Fintype (J i t)]
      (V : ∀ i t, GlobalSamplingPrimary (J i t) n M)
      (H : I → Demand) (mass : ∀ i t, J i t → ℝ)
      (raw : ∀ i t, J i t → Fin n → Fin n → X → ℝ),
    (∀ i t b, tsupport ((V i t).realPosition b) ⊆ K i ∧
      tsupport ((V i t).imagPosition b) ⊆ K i) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a b,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (unit a) (unit b)-mass i t k*raw i t k a b y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*((∑ t, ∑ k, mass i t k*raw i t k a b y)-
        chartTensorField (e i) (H i) y (unit a) (unit b))) lowFee) →
    ∀ z ∈ A.observationSet c s j, ∀ u v : X,
      ForcingJet m w f.target {z} (fun y => ∑ i, measuredCompactError (V i) (H i) gain f y u v)
        (((Fintype.card L * freshObserverCount n * cap : ℕ) : ℝ)*
          (C*(tailFee+lowFee)*(‖u‖*‖v‖))) := by
  obtain ⟨C,hC,solve⟩ := measured_room_rates A body closed inside m
  refine ⟨C,hC,?_⟩
  intro c s hs j w hw I _ owner center cap K O gain tailFee lowFee charts f e unit outer paid
    flight closedK bodyK op hp lp P _ J _ V H mass raw supp off charge z hz u v
  have active : ∀ i, K i ⊆ (e i).source := fun i => (bodyK i).trans (inside (owner i))
  have count := compact_room_overlap charts owner center w cap K outer paid flight active
  exact solve c s hs j w hw owner _ K O gain tailFee lowFee count closedK bodyK op hp lp V H
    mass raw supp off charge z hz u v
#print axioms measured_room_observer
/-- Both physical supports are in the original *closed* mask.  The
same test also erases the aperture of a discarded center, rather than
relying on an equality of its sampled value with zero. -/
theorem selected_material_support {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {Θ J : Type*} (e : Chart) (mask : M → ℝ) (inside : tsupport mask ⊆ e.source)
    (Z : Θ → FixedGaussianMaterial site) (z : X) (r : ℝ)
    (names : ∀ θ, (Z θ).chart = e) (safe : ∀ θ, (Z θ).body ⊆ Metric.closedBall z r)
    (jac : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ) (j : J) :
    let α := freshRadialCenter (materialChartPart e mask) z r
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    tsupport (V.realPosition j) ⊆ tsupport mask ∧ tsupport (V.imagPosition j) ⊆ tsupport mask := by
  intro α V
  let B := freshRadialPhysical Z α (pick j)
  let g := Real.sqrt (weight j)
  let h := Real.sqrt (jac*(α^2*intensity (pick j)))
  obtain ⟨same,_,_,_,located,_⟩ :=
    freshRadialPhysical_safe Z (materialChartPart e mask) z r safe (pick j)
  have named : B.chart = e := (congrArg site.chart same).trans (names (pick j))
  have place : B.chart.symm '' B.body ⊆ tsupport mask := by
    rintro _ ⟨x,hx,rfl⟩
    have hit : x ∈ tsupport (materialChartPart e mask) := (located hx).2
    rw [materialChartPart_tsupport e mask inside] at hit
    obtain ⟨p,hp,rfl⟩ := hit
    rw [named,e.left_inv (inside hp)]
    exact hp
  have scale (F : M → E (criticalDim n)) (hf : tsupport F ⊆ B.chart.symm '' B.body) :
      tsupport (g • (h • F)) ⊆ tsupport mask :=
    (tsupport_smul_subset_right (fun _ : M => g) (h • F)).trans
      ((tsupport_smul_subset_right (fun _ : M => h) F).trans (hf.trans place))
  exact ⟨scale _ B.real_spec.2.1,scale _ B.imag_spec.2.1⟩
#print axioms selected_material_support

/-- Sharper case of the observer estimate: the same chart part governs
the selected center test, the body, and the two occurrences of the
angular mass. A physical support equality with the purchased bumps is
enough; no extra observer collar and no atlas-cardinality loss. -/
theorem selected_four_room_observer (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source)
    (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ (j : L) (w : Pos), (w:ℝ) ≤ 1 →
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X) (cap : ℕ)
      (mask : I → M → ℝ) (O : I → Set X) (gain tailFee lowFee : ℝ),
    let charts := A.nativeCharts c s
    let f := charts j
    let e := fun i => charts (owner i)
    let unit := EuclideanSpace.basisFun (Fin n) ℝ
    let K := fun i => tsupport (mask i)
    (∀ x : M, (Finset.univ.filter (fun i : I =>
      x ∈ tsupport (materialPhysicalBump (e i) (center i) w))).card ≤ cap) →
    (∀ i, K i = tsupport (materialPhysicalBump (e i) (center i) w)) →
    (∀ i, K i ⊆ body (owner i)) → (∀ i, IsOpen (O i)) →
    0 ≤ tailFee → 0 ≤ lowFee →
    ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {P : I → Type*} [∀ i, Fintype (P i)]
      {J : ∀ i, P i → Type*} [∀ i t, Fintype (J i t)] {Θ : I → Type*}
      (Z : ∀ i, P i → Θ i → FixedGaussianMaterial site)
      (z₀ : ∀ i, P i → X) (r jac : ℝ) (intensity : ∀ i, P i → Θ i → ℝ)
      (pick : ∀ i t, J i t → Θ i) (weight : ∀ i t, J i t → ℝ)
      (H : I → Demand) (raw : ∀ i t, J i t → Fin n → Fin n → X → ℝ),
    let α := fun i t => freshRadialCenter (materialChartPart (e i) (mask i)) (z₀ i t) r
    let mass := fun i t k => weight i t k * (jac * ((α i t)^2*intensity i t (pick i t k)))
    let V := fun i t => freshRadialSelected (freshRadialPhysical (Z i t) (α i t))
      jac (α i t) (intensity i t) (pick i t) (weight i t)
    (∀ i t θ, (Z i t θ).chart = e i) →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (z₀ i t) r) →
    (∀ i p, p ∉ K i → H i p = 0) →
    (∀ i p, p ∈ K i → e i p ∈ O i ∧ ∀ a b,
      ForcingJet m w (O i) {e i p} (fun y => ∑ t, ∑ k, gain*
        ((V i t).chartMean (e i) k y (unit a) (unit b)-mass i t k*raw i t k a b y)) tailFee ∧
      ForcingJet m w (O i) {e i p} (fun y => gain*((∑ t, ∑ k, mass i t k*raw i t k a b y)-
        chartTensorField (e i) (H i) y (unit a) (unit b))) lowFee) →
    ∀ z ∈ A.observationSet c s j, ∀ u v : X,
      ForcingJet m w f.target {z} (fun y => ∑ i, measuredCompactError (V i) (H i) gain f y u v)
        ((cap:ℝ)*(C*(tailFee+lowFee)*(‖u‖*‖v‖))) := by
  obtain ⟨C,hC,solve⟩ := measured_room_rates A body closed inside m
  refine ⟨C,hC,?_⟩
  intro c s hs j w hw I _ owner center cap mask O gain tailFee lowFee charts f e unit K
    paid same bodyK op hp lp site P _ J _ Θ Z z₀ r jac intensity pick weight H raw α mass V
    names safe off charge z hz u v
  have active : ∀ i, K i ⊆ (e i).source := fun i => (bodyK i).trans (inside (owner i))
  have count (x : M) : (Finset.univ.filter (fun i : I => x ∈ K i)).card ≤ cap := by
    refine (Finset.card_le_card ?_).trans (paid x)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(same i) ▸ (Finset.mem_filter.mp hi).2⟩
  refine solve c s hs j w hw owner cap K O gain tailFee lowFee count
    (fun i => isClosed_tsupport (mask i)) bodyK op hp lp V H mass raw ?_ off charge z hz u v
  intro i t k
  exact selected_material_support (e i) (mask i) (active i) (Z i t) (z₀ i t) r
    (names i t) (safe i t) jac (intensity i t) (pick i t) (weight i t) k
#print axioms selected_four_room_observer

end FreshRadialWindow
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
