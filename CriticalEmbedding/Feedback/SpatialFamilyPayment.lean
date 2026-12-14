import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! The full physical mean plus one unit per disjoint family of modes.
The same finite set partitions both movement and comparison sums. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem pay_mode_families {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (tag : I → A) (f : I → ℝ) {t p k base : ℝ}
    (mean : t*p ≤ k*base) (paid : ∀ a, t*(∑ i with tag i = a, f i) ≤ base) :
    t*(p+∑ i, f i) ≤ (k+(Fintype.card A:ℝ))*base := by
  rw [mul_add,add_mul,← Finset.sum_fiberwise Finset.univ tag f,Finset.mul_sum]
  refine add_le_add mean ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ paid i)

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q:=q) j dual basis site phase wave r m raw cost U V Z i)

/-- The frequency, principal sum, mean and both quadratures are fixed.
Each family pays exactly its own two sums. -/
theorem RegisteredGridSpectrum.solve_paid_families {A : Type*} [Fintype A] [DecidableEq A]
    (data : QuarticComponentData n idx G.count) (modes : Fin G.count → QuarticModeField n M)
    (tag : Fin G.count → A) (read : ∀ a, G.reads data a)
    (value : data.meanValue = mean.value) (error : data.meanError = mean.error) :
    let L := site.withMaterialPhases phase wave
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
    let P := finiteNormalMean Finset.univ mean.summands
    (∀ a, data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a (modes a)) →
    (∀ t, quarticModeBill L i.succ grade data (fun a ↦ tag a = t)) →
    QuarticComponentSolve L.chart L.obs i.succ (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
      ((cost.meanMovement i:ℝ)+(Fintype.card A:ℝ)) ((cost.meanError i:ℝ)+(Fintype.card A:ℝ))
      {QuarticWeight.fromComponents data.wavelength P modes} := by
  intro L grade P ready paid
  have full := RegisteredGridSpectrum.physical_mean (q:=q) site phase wave G j dual basis r m raw
    cost mean data read value error
  refine quarticComponentSolve_retain_field (N:=grade) (W:=QuarticWeight.fromComponents data.wavelength P modes)
    (K:=(cost.meanMovement i:ℝ)+(Fintype.card A:ℝ)) (fee:=(cost.meanError i:ℝ)+(Fintype.card A:ℝ))
    ?_ (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) i)
    L.positive.le (Real.rpow_nonneg L.positive.le _) le_rfl le_rfl rfl
  refine ⟨G.count,data,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,full⟩,?_⟩
  · rintro W ⟨P',hp,V',hv,eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv a
    subst P' V'
    exact eq
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _),value]
    exact pay_mode_families tag (data.packetValue b z) (mean.paidPosition b z hz)
      (fun t ↦ (paid t b z hz).1)
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _),error]
    exact pay_mode_families tag (data.packetError b z k) (mean.paidError b z hz k hk)
      (fun t ↦ (paid t b z hz).2 k hk)
  · exact fun _ _ _ a ↦ ⟨modes a,rfl,ready a⟩

/-- The earlier two-family result with the 3-unit mean hypothesis
retains precisely its constants and its selected weight. -/
theorem RegisteredGridSpectrum.solve_paid_binary
    (data : QuarticComponentData n idx G.count) (modes : Fin G.count → QuarticModeField n M)
    (read : ∀ a, G.reads data a) (value : data.meanValue = mean.value) (error : data.meanError = mean.error)
    (movement : (cost.meanMovement i:ℝ) ≤ 3) (comparison : (cost.meanError i:ℝ) ≤ 3) :
    let L := site.withMaterialPhases phase wave
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
    let P := finiteNormalMean Finset.univ mean.summands
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a (modes a)) →
    (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a (modes a)) →
    quarticModeBill L i.succ grade data (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    quarticModeBill L i.succ grade data (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) →
    QuarticComponentSolve L.chart L.obs i.succ (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ 5 5
      {QuarticWeight.fromComponents data.wavelength P modes} := by
  intro L grade P single mixed one many
  let tag := fun a : Fin G.count ↦ decide ((mixedGridLabel G.labels a).support.card ≤ 1)
  have ready (a : Fin G.count) : data.ModeReady L.chart L.obs L.reference L.σ L.δ grade a (modes a) := by
    by_cases small : (mixedGridLabel G.labels a).support.card ≤ 1
    · exact single a small
    · exact mixed a (by omega)
  have paid (t : Bool) : quarticModeBill L i.succ grade data (fun a ↦ tag a = t) := by
    cases t with
    | true =>
      have eq : (Finset.univ.filter fun a ↦ tag a = true) =
          (Finset.univ.filter fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
        ext a
        simp only [Finset.mem_filter,tag,decide_eq_true_eq]
      intro b z hz
      rw [eq]
      exact one b z hz
    | false =>
      have eq : (Finset.univ.filter fun a ↦ tag a = false) =
          (Finset.univ.filter fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) := by
        ext a
        simp [tag] <;> omega
      intro b z hz
      rw [eq]
      exact many b z hz
  have full := RegisteredGridSpectrum.solve_paid_families (q:=q) site phase wave G j dual basis
    r m raw cost mean data modes tag read value error ready paid
  exact quarticComponentSolve_retain_field full le_rfl L.positive.le (Real.rpow_nonneg L.positive.le _)
    (by norm_num; linarith only [movement]) (by norm_num; linarith only [comparison]) rfl

#print axioms RegisteredGridSpectrum.solve_paid_families
#print axioms RegisteredGridSpectrum.solve_paid_binary

end CriticalEmbedding.Convergence
end
