import CriticalEmbedding.Feedback.HistoryFlightTrack

/-! Differentiation of the true physical amplitude under the offset
integral. The compact bound here is used only for integrability. Neither
an entry width nor a remainder price is selected by compactness. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

section Rows
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- On an open observation room an angle-independent compact mask allows
one majorant for every centre, for the sole purpose of differentiating. -/
theorem flight_compact_rows (f : X → X → V) (g : X × X → V) (sg : ContDiff ℝ ∞ g)
    (K O : Set X) (ck : IsCompact K) (co : IsCompact (closure O)) (op : IsOpen O)
    (actual : ∀ y, ∀ x ∈ O, f y x = K.indicator (fun t => g (x,t)) y)
    (m : ℕ) : Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ O volume f) := by
  let read (j : ℕ) (p : X × X) := iteratedFDeriv ℝ j (fun x => g (x,p.2)) p.1
  have sr (j : ℕ) : Continuous (read j) := by
    let L : ((X × X) [×j]→L[ℝ] V) →L[ℝ] (X [×j]→L[ℝ] V) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inl ℝ X X)
    have eq : read j = L ∘ iteratedFDeriv ℝ j g := by
      funext p
      let b : X × X := (0,p.2)
      have pt (x : X) : b+ContinuousLinearMap.inl ℝ X X x = (x,p.2) := by simp [b]
      have h := material_affine_slice_jet g sg b (ContinuousLinearMap.inl ℝ X X) p.1 j
      simp only [pt] at h
      exact h
    rw [eq]
    exact L.continuous.comp (sg.iteratedFDeriv_right (i:=j) (m:=∞) (by simp)).continuous
  choose cost priced using fun j => (co.prod ck).exists_bound_of_continuousOn (sr j).continuousOn
  have jets (j : ℕ) (x : X) (hx : x ∈ O) :
      (fun y => iteratedFDeriv ℝ j (f y) x) = K.indicator (fun y => read j (x,y)) := by
    funext y
    have germ : f y =ᶠ[𝓝 x] fun z => K.indicator (fun t => g (z,t)) y := by
      filter_upwards [op.mem_nhds hx] with z hz
      exact actual y z hz
    rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds]
    by_cases hy : y ∈ K
    · simp only [indicator_of_mem hy,read]
    · simp only [indicator_of_notMem hy]
      cases j with
      | zero => exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero,norm_zero])
      | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply]
  refine ⟨{
    openDomain := op
    regular := ae_of_all _ (fun y => ?_)
    measurable := ?_
    envelope := fun j => K.indicator (fun _ => |cost j|)
    nonnegative := ?_
    integrable := ?_
    bound := ?_ }⟩
  · by_cases hy : y ∈ K
    · apply (sg.comp (contDiff_id.prodMk (contDiff_const (c:=y)))).contDiffOn.congr
      intro x hx
      change f y x = g (x,y)
      rw [actual y x hx,indicator_of_mem hy]
    · apply (contDiff_const (c:=(0:V))).contDiffOn.congr
      intro x hx
      simpa only [indicator_of_notMem hy] using actual y x hx
  · intro j _ x hx
    rw [jets j x hx]
    exact (((sr j).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.indicator
      ck.measurableSet).aestronglyMeasurable
  · intro j _
    apply ae_of_all
    intro y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]; exact abs_nonneg _
    · rw [indicator_of_notMem hy]
  · intro j _
    exact (integrable_indicator_iff ck.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact ck)
  · intro j _
    apply ae_of_all
    intro y x hx
    rw [congrFun (jets j x hx) y]
    by_cases hy : y ∈ K
    · simp only [indicator_of_mem hy,one_pow,one_mul]
      exact (priced j (x,y) ⟨subset_closure hx,hy⟩).trans (le_abs_self _)
    · simp [hy]

#print axioms flight_compact_rows

end Rows
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}

namespace Coefficients

/-- All orders of differentiation for the very same physical amplitude
on an open neighbourhood of the closed observation support. No extra
state-dependent width threshold is required. -/
theorem physical_flight_rows (E₀ : G.Coefficients a t)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (w d : Pos) (cap : (d:ℝ) ≤ (G.plan a).cap)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (pos : 0 < G.radius a d) (flight : (d:ℝ)*(2/G.radius a d) ≤ (w:ℝ))
    (tube : E₀.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (c : X) (outer : closedBall c (16*(w:ℝ)) ⊆ «D».domain) (m : ℕ) :
    Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ (ball c (10*(w:ℝ))) volume
      (fun y x => ((G.mother pol a).atNativeCenter x).physicalAmplitude t y d)) := by
  let ρ := G.radius a d
  let O := ball c (10*(w:ℝ))
  let K := closedBall (0:X) (2/ρ)
  let run := fun p : X × X => E₀.cutAngularMean ρ (((d:ℝ),p.1-(d:ℝ) • p.2),p.2)
  have smooth : ContDiff ℝ ∞ (E₀.cutAngularMean ρ) := by
    letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
    letI := G.law₀_finite
    unfold cutAngularMean
    apply angularIntegral_smooth G.law₀ ((↑) : Kθ → P) continuous_subtype_val
    let M₀ := G.menu a
    let T₀ := (G.transport a).symm.toContinuousLinearMap.comp «D».ofNativeSlots
    apply T₀.contDiff.comp
    apply contDiff_pi.mpr
    intro j
    exact PolynomialMark.cutSlot_joint _ (weightedGaussianMark_smooth _ _ E₀.smoothDensity E₀.smooth)
      M₀.cutoff M₀.regularCutoff M₀.coordinate M₀.grade M₀.multi (fun _ => ρ) contDiff_const _ _
  have sr : ContDiff ℝ ∞ run := smooth.comp
    ((contDiff_const.prodMk (contDiff_fst.sub (contDiff_snd.const_smul (d:ℝ)))).prodMk contDiff_snd)
  have compact : IsCompact (closure O) :=
    (isCompact_closedBall c (10*(w:ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  refine flight_compact_rows _ run sr K O (isCompact_closedBall _ _) compact isOpen_ball ?_ m
  intro y x hx
  have reach := Metric.mem_ball.mp hx
  have inside : x ∈ «D».domain := outer (Metric.mem_closedBall.mpr (by linarith [w.property]))
  have seen := «D».inside inside
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
    have cost : ‖y‖ ≤ 2/ρ := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hy
    have shift : dist (x-(d:ℝ) • y) x ≤ (w:ℝ) := by
      rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
        Real.norm_eq_abs,abs_of_pos d.property]
      exact (mul_le_mul_of_nonneg_left cost d.property.le).trans flight
    have moved : x-(d:ℝ) • y ∈ «D».domain := outer (Metric.mem_closedBall.mpr
      ((dist_triangle _ x c).trans (by linarith only [shift,reach,w.property])))
    apply E₀.physicalAmplitude_eq_cut_slots (pol:=pol) ⟨d.property,cap⟩ x y seen
    rw [tube]
    exact moved
  · rw [indicator_of_notMem hy]
    have off : ρ • y ∉ tsupport (G.menu a).cutoff := by
      intro live
      have support : tsupport (G.menu a).cutoff = closedBall (0:X) 2 := by
        rw [cut]
        let χ : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
        exact χ.tsupport_eq
      rw [support,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at live
      apply hy
      rw [show K = closedBall (0:X) (2/ρ) from rfl,Metric.mem_closedBall,dist_zero_right]
      exact (le_div_iff₀' pos).mpr live
    exact E₀.flight_amplitude_off pol d cap y off seen

#print axioms physical_flight_rows
end Coefficients
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
