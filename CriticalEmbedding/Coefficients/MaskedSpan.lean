import CriticalEmbedding.Coefficients.Continuation.AbsoluteScoreBudgets
import CriticalEmbedding.Coefficients.Continuation.CompletedMaskedScores
import CriticalEmbedding.Coefficients.Continuation.CoupledMaskedFloors
import CriticalEmbedding.Coefficients.Continuation.ManifoldSmallCoupling
import CriticalEmbedding.Coefficients.Continuation.PhysicalMaskedScores
import CriticalEmbedding.Incidence.ActualMasterRows
import CriticalEmbedding.Incidence.SiteCutoffs
import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Installation.CoefficientSphereRotation
import CriticalEmbedding.Stress.NamedRowDetection

/-! The score table of §4.5 uses the same material cutoffs as the installed
master rows. At a mark, discard the image of the active sites under their
actual target map. Every other master row is a nonzero diagonal multiple of
the old row. This transfers the spatial deletion test to the held kernel at
every pulse and angle. Compactness then purchases one floor and one interval
for all lists. -/

noncomputable section

open Set Manifold
open scoped BigOperators Classical Topology ContDiff

namespace CriticalEmbedding.Coefficients

open Continuation

variable {S M : Type*} [Fintype S] [TopologicalSpace M]

/-- A name outside the image of the active sites has exactly zero amplitude.
Repeated names and signed cutoffs are permitted. -/
theorem siteAmplitude_eq_zero_off_targets {q : ℕ}
    (target : S → Fin q) (χ : S → M → ℝ) (x : M) (j : Fin q)
    (hj : j ∉ (Incidence.activeSiteNames χ x).image target) :
    Incidence.siteAmplitude target χ j x = 0 := by
  classical
  unfold Incidence.siteAmplitude
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : target s = j
  · rw [if_pos h]
    by_contra hs
    apply hj
    apply Finset.mem_image.mpr
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_tsupport (χ s) hs⟩, h⟩
  · simp [h]

/-- The raw exclusion on the *spatial* baseline, before a detector, pulse
or angular realization is chosen. Its old and optional rows are both tested
on the same material form. -/
def RawDeletionExclusion {q : ℕ} {J V : Type*} [Zero V]
    (old : M → Fin q → V → ℝ) (optional : M → J → V → ℝ)
    (maxErased rawSize : ℕ) : Prop :=
  ∀ (x : M) (erased : Finset (Fin q)), erased.card ≤ maxErased →
    ∀ (s : Finset J), s.card = rawSize → ∀ v : V,
      (∀ j ∉ erased, old x j v = 0) → (∀ i ∈ s, optional x i v = 0) → v = 0

section MasterRows

variable {P J V : Type*} {q n k m : ℕ} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluate the actual installed master's tensor at the material form.
The pairing may depend on the material point (for example on the chart
frame). There is no choice of a new frame at the pulse or angle. -/
def masterHeldReading
    (foot : P → M) (target : S → Fin q) (χ : S → M → ℝ)
    (pair : M → Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (V →L[ℝ] ℝ))
    (old : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (receiver : Fin q → Fin 2) (diag : P → Fin q → ℝ) (δ : ℝ)
    (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harmonic : P → Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (z : P) (v : V) (j : Fin q) : ℝ :=
  pair (foot z) (Incidence.masterRows (old (foot z)) receiver (diag z)
    (fun i => Incidence.siteAmplitude target χ i (foot z)) δ code detector (harmonic z) j) v

/-- Transfer from arbitrary permitted spatial deletions to the kernel of
the actual marked master table. Only the nonzero pulse diagonal is
cancelled. There is no condition on a detector entry or an optional mask. -/
theorem detects_actual_master_kernel
    (foot : P → M) (target : S → Fin q) (χ : S → M → ℝ)
    (pair : M → Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (V →L[ℝ] ℝ))
    (old : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (optional : M → J → V →L[ℝ] ℝ)
    (receiver : Fin q → Fin 2) (diag : P → Fin q → ℝ)
    (hdiag : ∀ z j, diag z j ≠ 0) (δ : ℝ)
    (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harmonic : P → Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (maxErased rawSize : ℕ)
    (hsites : ∀ x, (Incidence.activeSiteNames χ x).card ≤ maxErased)
    (hraw : RawDeletionExclusion (fun x j v => pair x (old x j) v)
      (fun x i v => optional x i v) maxErased rawSize)
    (z : P) (v : V)
    (hv : ∀ j, masterHeldReading foot target χ pair old receiver diag δ
      code detector harmonic z v j = 0) (hne : v ≠ 0)
    (s : Finset J) (hs : s.card = rawSize) : ∃ i ∈ s, optional (foot z) i v ≠ 0 := by
  classical
  let erased := (Incidence.activeSiteNames χ (foot z)).image target
  have hcount : erased.card ≤ maxErased := Finset.card_image_le.trans (hsites (foot z))
  by_contra hall
  apply hne
  apply hraw (foot z) erased hcount s hs v
  · intro j hj
    have hz := siteAmplitude_eq_zero_off_targets target χ (foot z) j hj
    have heq : diag z j * pair (foot z) (old (foot z) j) v = 0 := by
      simpa [masterHeldReading, Incidence.masterRows, hz] using hv j
    exact (mul_eq_zero.mp heq).resolve_left (hdiag z j)
  · intro i hi
    exact Classical.byContradiction fun h => hall ⟨i, hi, h⟩

end MasterRows

section Scores

variable {P J V : Type*} {q n k m : ℕ} [TopologicalSpace P] [CompactSpace P]
  [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A single floor of the *coupled* operators on their actual kernels,
derived from the spatial raw test and the installed target map. The
coupled field is only identified with the explicit master table at zero;
the positive-coupling kernels and the masks are allowed to move. -/
theorem master_masked_floor_interval
    (foot : P → M) (target : S → Fin q) (χ : S → M → ℝ)
    (pair : M → Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (V →L[ℝ] ℝ))
    (old : M → Fin q → Matrix (Fin n) (Fin n) ℝ)
    (optional : M → J → V →L[ℝ] ℝ)
    (receiver : Fin q → Fin 2) (diag : P → Fin q → ℝ) (hdiag : ∀ z j, diag z j ≠ 0)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harmonic : P → Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (maxErased rawSize loss listSize : ℕ) (hbudget : rawSize + loss ≤ listSize)
    (hsites : ∀ x, (Incidence.activeSiteNames χ x).card ≤ maxErased)
    (hraw : RawDeletionExclusion (fun x j v => pair x (old x j) v)
      (fun x i v => optional x i v) maxErased rawSize)
    (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ))
    (B : ℝ × P → V →L[ℝ] (Fin q → ℝ)) (row : ℝ × P → J → V →L[ℝ] ℝ)
    (mask : ℝ × P → J → ℝ) (hB : ContinuousOn B (U ×ˢ univ))
    (hr : ∀ i, ContinuousOn (fun t => row t i) (U ×ˢ univ))
    (hm : ∀ i, ContinuousOn (fun t => mask t i) (U ×ˢ univ))
    (hmaster : ∀ z v j, B (0, z) v j = masterHeldReading foot target χ pair old
      receiver diag δ code detector harmonic z v j)
    (hoptional : ∀ z i, row (0, z) i = optional (foot z) i)
    (hloss : ∀ z, (Finset.univ.filter fun i => mask (0, z) i = 0).card ≤ loss) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, |ε| ≤ a →
      ε ∈ U ∧ ∀ s : Finset J, s.card = listSize → ∀ z : P, ∀ v : V,
        B (ε, z) v = 0 → κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (mask (ε, z) i * row (ε, z) i v) ^ 2 := by
  apply coupledMaskedListFloors U hU B row mask hB hr hm rawSize loss listSize hbudget hloss
  intro z v hv hne s hs
  obtain ⟨i, hi, h⟩ := detects_actual_master_kernel foot target χ pair old optional
    receiver diag hdiag δ code detector harmonic maxErased rawSize hsites hraw z v
    (fun j => (hmaster z v j).symm.trans (congrFun hv j)) hne s hs
  exact ⟨i, hi, by rwa [hoptional]⟩

end Scores

section Fiber

variable {J V F : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The named score on the actual held kernel, including its possibly zero
mask. This is the row fed to the compression, its tangent and the
second-mark completion. -/
def maskedRestriction (B : V →L[ℝ] F) (row : J → V →L[ℝ] ℝ) (mask : J → ℝ)
    (i : J) : Module.Dual ℝ B.toLinearMap.ker :=
  (mask i • row i).toLinearMap.domRestrict B.toLinearMap.ker

/-- Both of the stress transversality tests on one fiber use the very
same restricted rows and the very same lower bound. The active set can
depend on an angle or tangent direction without a continuity choice. -/
theorem masked_activation_and_completion (B : V →L[ℝ] F)
    (row : J → V →L[ℝ] ℝ) (mask : J → ℝ) (m : ℕ) (hm : m ≤ Fintype.card J)
    (κ : ℝ) (hκ : 0 < κ)
    (hf : ∀ t : Finset J, t.card = m → ∀ v : V, B v = 0 →
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ t, (mask i * row i v) ^ 2) :
    (∀ s : Finset J, m ≤ s.card →
      Submodule.span ℝ (Set.range fun i : s => maskedRestriction B row mask i.val) = ⊤) ∧
    ∀ s : Finset J, s.card ≤ m →
      CompletedListFloor (maskedRestriction B row mask) s m κ ∧
      Module.finrank ℝ B.toLinearMap.ker + s.card - m ≤
        Module.finrank ℝ (Stress.markedRowSpan (maskedRestriction B row mask) s) := by
  have hfixed (s : Finset J) (hs : s.card = m) (w : B.toLinearMap.ker) :
      κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (maskedRestriction B row mask i w) ^ 2 :=
    hf s hs w.val w.property
  constructor
  · intro s hs
    apply maskedScoresSpanKernelDual B row mask s κ hκ
    intro v hv
    exact squareSumFloor_on_active s (fun i => mask i * row i v) m hs _
      (fun t ht => hf t ht v hv)
  · intro s hs
    refine ⟨completedListFloorOfNamedGram _ s m hs hm κ hfixed, ?_⟩
    have he (a b c : ℕ) (hbc : b ≤ c) : a + b - c = a - (c - b) := by omega
    rw [he _ _ _ hs]
    exact Stress.second_mark_rank_of_named_gram (maskedRestriction B row mask) s m hs hm κ hκ hfixed

/-- Prescribe the marked compression derivative and the second harmonic
readout at once. The actual tangent returned by Stress generates an
installation rotation on each prescribed energy sphere at every time. -/
theorem masked_compression_rotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : V →L[ℝ] F) (row : J → V →L[ℝ] ℝ) (mask : J → ℝ)
    (m : ℕ) (hm : m ≤ Fintype.card J) (κ : ℝ) (hκ : 0 < κ)
    (hf : ∀ t : Finset J, t.card = m → ∀ v : V, B v = 0 →
      κ * ‖v‖ ^ 2 ≤ ∑ i ∈ t, (mask i * row i v) ^ 2)
    (A : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (r : J → Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hlin : ∀ i, LinearIndependent ℝ (r i)) (hrank : ∀ i, 3 ≤ Module.finrank ℝ (A i).range)
    (R : J → ℝ) (hR : ∀ i, 0 < R i)
    (henergy : ∀ i, (∑ a : Fin 4, ‖A i (EuclideanSpace.single a 1)‖ ^ 2) = (R i) ^ 2)
    (δC : B.toLinearMap.ker →ₗ[ℝ] E) (second : J → E) :
    ∃ T : J → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      (∀ w, (∑ i, maskedRestriction B row mask i w • T i (r i 0)) = δC w) ∧
      (∀ i, T i (r i 1) = second i) ∧
      ∀ i, Stress.coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) (T i) = 0 ∧
        ∀ t : ℝ, let a := Stress.fourEnergyColumns (A i)
                 let P := Stress.fourEnergyColumns (Stress.coefficientSpherePath (R i) (A i) (T i) t)
                 ‖P‖ = R i ∧ 0 < inner ℝ a P ∧
                   Installation.PulseRotation.rotation ((R i)⁻¹ • a) ((R i)⁻¹ • P) a = P := by
  have hfixed (s : Finset J) (hs : s.card = m) (w : B.toLinearMap.ker) :
      κ * ‖w‖ ^ 2 ≤ ∑ i ∈ s, (maskedRestriction B row mask i w) ^ 2 :=
    hf s hs w.val w.property
  obtain ⟨T, hr, hfirst, hsecond⟩ := Stress.exists_compression_tangent_of_named_list_floor
    (maskedRestriction B row mask) m hm κ hκ hfixed A r hlin hrank δC second
  refine ⟨T, hfirst, hsecond, ?_⟩
  intro i
  have hrad : Stress.coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (A i) (T i) = 0 := by
    simpa [Stress.coefficientRadial, EuclideanSpace.basisFun_apply] using hr i
  refine ⟨hrad, ?_⟩
  intro t
  have hhem := Installation.PulseRotation.fourEnergyColumns_coefficientSpherePath_mem_hemisphere
    (R i) (hR i) (A i) (T i) (henergy i) hrad t
  exact ⟨hhem.1, hhem.2,
    Installation.PulseRotation.rotation_fourEnergyColumns_coefficientSpherePath
      (R i) (hR i) (A i) (T i) (henergy i) hrad t⟩

end Fiber

section MeasuredJets

variable {X H M F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Preserve a previously purchased positive score interval while choosing the
measuring coupling. On the resulting single closed interval the inverse solves
the true measuring equation and its finite jets satisfy the installation bound
on a covering family of chart buffers, at every native radius at most one. -/
theorem measured_installation_window (r : ℕ) [IsManifold I r M]
    (L : M → F →L[ℝ] F) (b : M → F)
    (hL : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) r L) (hb : ContMDiff I 𝓘(ℝ, F) r b)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∃ (t : Finset M) (K : t → Set M) (δ C : ℝ), 0 < δ ∧ δ ≤ a ∧ 0 < C ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
      (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
      ∀ ε : ℝ, |ε| ≤ δ →
        (∀ x : M, couplingOperator L (ε, x) (couplingInverse L (ε, x) (b x)) = b x) ∧
        ∀ c : t, ∀ s : {u : ℝ // 0 < u}, (s : ℝ) ≤ 1 →
          let e := extChartAt I (c : M)
          let f := fun y => couplingInverse L (ε, e.symm y) (b (e.symm y))
          Installation.WeightedJetBound r s (e '' K c) f C ∧
          ∀ j ≤ r, ∀ x ∈ K c,
            ‖iteratedFDeriv ℝ j f (e x) - iteratedFDeriv ℝ j (b ∘ e.symm) (e x)‖ < η := by
  obtain ⟨t, K, a', C, ha', hC, hK, hchart, hcover, hsolve, hjets⟩ :=
    globalMeasuredFiniteJetAvailability (I := I) r L b hL hb η hη
  refine ⟨t, K, min a a', C, lt_min ha ha', min_le_left _ _, hC, hK, hchart, hcover, ?_⟩
  intro ε hε
  have hball : ε ∈ Metric.closedBall (0 : ℝ) a' := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using
      (hε.trans (min_le_right a a'))
  refine ⟨hsolve ε hball, ?_⟩
  intro c s hs
  constructor
  · refine ⟨hC.le, ?_⟩
    intro j hj y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hsp : (s : ℝ) ^ j ≤ 1 := pow_le_one₀ s.property.le hs
    exact (mul_le_of_le_one_left (norm_nonneg _) hsp).trans (hjets ε hball c j hj x hx).1
  · exact fun j hj x hx => (hjets ε hball c j hj x hx).2

end MeasuredJets

section MeasuredScores

variable {X H M D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The readout is applied to the material value and the material first
derivative of the very solution whose jets will be estimated. The mark
can also contain the pulse and torus coordinates. -/
def readMeasuredJet {P T : Type*} (foot : P → M)
    (read : ∀ z : P, D → (TangentSpace I (foot z) →L[ℝ] D) → T)
    (L : M → D →L[ℝ] D) (b : M → D) (p : ℝ × P) : T :=
  let f := fun x => couplingInverse L (p.1, x) (b x)
  read p.2 (f (foot p.2)) (mvfderiv I f (foot p.2))

theorem readMeasuredJet_zero {P T : Type*} (foot : P → M)
    (read : ∀ z : P, D → (TangentSpace I (foot z) →L[ℝ] D) → T)
    (L : M → D →L[ℝ] D) (b : M → D) (z : P) :
    readMeasuredJet foot read L b (0, z) = read z (b (foot z)) (mvfderiv I b (foot z)) := by
  simp [readMeasuredJet, couplingInverse, couplingOperator]

variable {P J V : Type*} {q n k m : ℕ} [TopologicalSpace P] [CompactSpace P]
  [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ D]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Common output of C05 on one measured graph. The coupled held table,
optional rows and masks are read from the same solved field and its first
derivative. The positive radius works simultaneously for every full list,
every second-mark completion, and all chart derivatives through the nominated
grade. The material compact buffers cover by their interiors. -/
theorem actual_measured_score_window
    (r : ℕ) [IsManifold I r M] (L : M → D →L[ℝ] D) (b : M → D)
    (hL : ContMDiff I 𝓘(ℝ, D →L[ℝ] D) r L) (hb : ContMDiff I 𝓘(ℝ, D) r b)
    (foot : P → M) (target : S → Fin q) (χ : S → M → ℝ)
    (pair : M → Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (V →L[ℝ] ℝ))
    (old : M → Fin q → Matrix (Fin n) (Fin n) ℝ) (optional : M → J → V →L[ℝ] ℝ)
    (receiver : Fin q → Fin 2) (diag : P → Fin q → ℝ) (hdiag : ∀ z j, diag z j ≠ 0)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harmonic : P → Fin 2 → Fin k → Matrix (Fin n) (Fin n) ℝ)
    (maxErased rawSize loss listSize : ℕ) (hbudget : rawSize + loss ≤ listSize)
    (hcount : listSize ≤ Fintype.card J)
    (hsites : ∀ x, (Incidence.activeSiteNames χ x).card ≤ maxErased)
    (hraw : RawDeletionExclusion (fun x j v => pair x (old x j) v)
      (fun x i v => optional x i v) maxErased rawSize)
    (held : ∀ z, D → (TangentSpace I (foot z) →L[ℝ] D) → (V →L[ℝ] (Fin q → ℝ)))
    (opt : ∀ z, D → (TangentSpace I (foot z) →L[ℝ] D) → J → V →L[ℝ] ℝ)
    (weight : ∀ z, D → (TangentSpace I (foot z) →L[ℝ] D) → J → ℝ)
    (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ))
    (hB : ContinuousOn (readMeasuredJet foot held L b) (U ×ˢ univ))
    (hr : ∀ i, ContinuousOn (fun p => readMeasuredJet foot opt L b p i) (U ×ˢ univ))
    (hm : ∀ i, ContinuousOn (fun p => readMeasuredJet foot weight L b p i) (U ×ˢ univ))
    (hheld : ∀ z v j, held z (b (foot z)) (mvfderiv I b (foot z)) v j =
      masterHeldReading foot target χ pair old receiver diag δ code detector harmonic z v j)
    (hopt : ∀ z i, opt z (b (foot z)) (mvfderiv I b (foot z)) i = optional (foot z) i)
    (hloss : ∀ z, (Finset.univ.filter fun i =>
      weight z (b (foot z)) (mvfderiv I b (foot z)) i = 0).card ≤ loss)
    (η : ℝ) (hη : 0 < η) :
    ∃ (t : Finset M) (K : t → Set M) (a C κ : ℝ), 0 < a ∧ 0 < C ∧ 0 < κ ∧
      (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
      (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
      ∀ ε : ℝ, |ε| ≤ a →
        let f := fun x => couplingInverse L (ε, x) (b x)
        ε ∈ U ∧ (∀ x, couplingOperator L (ε, x) (f x) = b x) ∧
        (∀ c : t, ∀ s : {u : ℝ // 0 < u}, (s : ℝ) ≤ 1 →
          let e := extChartAt I (c : M)
          Installation.WeightedJetBound r s (e '' K c) (f ∘ e.symm) C ∧
          ∀ j ≤ r, ∀ x ∈ K c,
            ‖iteratedFDeriv ℝ j (f ∘ e.symm) (e x) - iteratedFDeriv ℝ j (b ∘ e.symm) (e x)‖ < η) ∧
        ∀ z : P, let B := held z (f (foot z)) (mvfderiv I f (foot z))
                 let row := opt z (f (foot z)) (mvfderiv I f (foot z))
                 let mask := weight z (f (foot z)) (mvfderiv I f (foot z))
                 (∀ s : Finset J, s.card = listSize → ∀ v : V, B v = 0 →
                   κ * ‖v‖ ^ 2 ≤ ∑ i ∈ s, (mask i * row i v) ^ 2) ∧
                 (∀ s : Finset J, listSize ≤ s.card →
                   Submodule.span ℝ (Set.range fun i : s => maskedRestriction B row mask i.val) = ⊤) ∧
                 ∀ s : Finset J, s.card ≤ listSize →
                   CompletedListFloor (maskedRestriction B row mask) s listSize κ ∧
                   Module.finrank ℝ B.toLinearMap.ker + s.card - listSize ≤
                     Module.finrank ℝ (Stress.markedRowSpan (maskedRestriction B row mask) s) := by
  let B := readMeasuredJet foot held L b
  let row := readMeasuredJet foot opt L b
  let mask := readMeasuredJet foot weight L b
  obtain ⟨κ, hκ, a₀, ha₀, hscore⟩ := master_masked_floor_interval foot target χ pair old optional
    receiver diag hdiag δ code detector harmonic maxErased rawSize loss listSize hbudget hsites
    hraw U hU B row mask hB hr hm
    (by intro z v j; simpa only [B, readMeasuredJet_zero] using hheld z v j)
    (by intro z i; simpa only [row, readMeasuredJet_zero] using hopt z i)
    (by intro z; simpa only [mask, readMeasuredJet_zero] using hloss z)
  obtain ⟨t, K, a, C, ha, haa, hC, hK, hchart, hcover, hmeas⟩ :=
    measured_installation_window (I := I) r L b hL hb a₀ η ha₀ hη
  refine ⟨t, K, a, C, κ, ha, hC, hκ, hK, hchart, hcover, ?_⟩
  intro ε hε
  obtain ⟨heU, hfloor⟩ := hscore ε (hε.trans haa)
  obtain ⟨heq, hjets⟩ := hmeas ε hε
  refine ⟨heU, heq, hjets, ?_⟩
  intro z
  have atMark (s : Finset J) (hs : s.card = listSize) :=
    hfloor s hs z
  exact ⟨atMark, masked_activation_and_completion (B (ε, z)) (row (ε, z)) (mask (ε, z))
    listSize hcount κ hκ atMark⟩

end MeasuredScores

section RawProjectiveScores

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup F] [Module ℝ F]

/-- Coordinates of a projective witness are chosen only after the spatial
special table is fixed. No trivialization of its moving kernel is needed
for this pointwise step. -/
abbrev ScorePivotIndex (T : V →ₗ[ℝ] F) := Fin (Module.finrank ℝ T.ker)

def scorePivotCoordinate (T : V →ₗ[ℝ] F) (j : ScorePivotIndex T) : T.ker →ₗ[ℝ] ℝ :=
  (Module.finBasis ℝ T.ker).coord j

def scorePivotCenter (T : V →ₗ[ℝ] F) (j : ScorePivotIndex T) : T.ker :=
  Module.finBasis ℝ T.ker j

theorem scorePivotCoordinate_center (T : V →ₗ[ℝ] F) (j : ScorePivotIndex T) :
    scorePivotCoordinate T j (scorePivotCenter T j) = 1 := by
  simp [scorePivotCoordinate, scorePivotCenter, Module.Basis.coord_apply]

/-- Each normalized affine chart has exactly one fewer dimension than the
annihilator of the actual special rows. This includes the case of ambient
dimension zero, where there are no pivot indices. -/
theorem scorePivotDimension (T : V →ₗ[ℝ] F) (j : ScorePivotIndex T) :
    Module.finrank ℝ (scorePivotCoordinate T j).ker + 1 +
      Module.finrank ℝ T.range = Module.finrank ℝ V := by
  let c := scorePivotCoordinate T j
  have honto : Function.Surjective c := by
    intro y
    refine ⟨y • scorePivotCenter T j, ?_⟩
    rw [map_smul, show c (scorePivotCenter T j) = 1 from scorePivotCoordinate_center T j]
    simp
  have hdim := c.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr honto, finrank_top] at hdim
  have hone : Module.finrank ℝ ℝ = 1 := by simp
  have htotal := T.finrank_range_add_finrank_ker
  change Module.finrank ℝ c.ker + 1 + Module.finrank ℝ T.range = _
  omega

/-- Every nonzero special-kernel witness has a nonzero scalar multiple
lying on one of these finitely many affine slices. -/
theorem exists_normalized_score_witness (T : V →ₗ[ℝ] F) (v : T.ker) (hv : v ≠ 0) :
    ∃ (j : ScorePivotIndex T) (w : (scorePivotCoordinate T j).ker) (a : ℝ),
      a ≠ 0 ∧ scorePivotCenter T j + (w : T.ker) = a • v := by
  classical
  let b := Module.finBasis ℝ T.ker
  have hj : ∃ j : ScorePivotIndex T, scorePivotCoordinate T j v ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hv
    apply b.repr.injective
    ext i
    simpa [b, scorePivotCoordinate, Module.Basis.coord_apply] using hall i
  obtain ⟨j, hj⟩ := hj
  let a := (scorePivotCoordinate T j v)⁻¹
  let w := a • v - scorePivotCenter T j
  have hw : w ∈ (scorePivotCoordinate T j).ker := by
    change scorePivotCoordinate T j (a • v - scorePivotCenter T j) = 0
    rw [map_sub, map_smul, scorePivotCoordinate_center, smul_eq_mul]
    simp [a, hj]
  refine ⟨j, ⟨w, hw⟩, a, inv_ne_zero hj, ?_⟩
  change scorePivotCenter T j + (a • v - scorePivotCenter T j) = a • v
  abel

/-- The exact dimension comparison for the ordinary quadratic tests. The
rank loss, omissions and projectivization are all counted before comparing
with the dimension of the material host. -/
theorem raw_score_projective_dimension (T : V →ₗ[ℝ] F) (j : ScorePivotIndex T)
    (materialDim q special rawSize ordinary specialOmitted ordinaryOmitted rankLoss : ℕ)
    (hrank : special + rawSize ≤ Module.finrank ℝ T.range + specialOmitted + rankLoss)
    (hinventory : q ≤ ordinary + special + ordinaryOmitted)
    (hcost : materialDim + Module.finrank ℝ V + specialOmitted + ordinaryOmitted + rankLoss <
      q + rawSize + 1) :
    materialDim + Module.finrank ℝ (scorePivotCoordinate T j).ker < ordinary := by
  have hdim := scorePivotDimension T j
  omega

variable {J : Type*} {q : ℕ}

/-- The actual test operator before the independent ordinary scores are
imposed. Only the un-erased protected rows and the prescribed optional
labels are included. -/
def specialOptionalReadout (old : Fin q → V →ₗ[ℝ] ℝ) (optional : J → V →ₗ[ℝ] ℝ)
    (protectedNames erased : Finset (Fin q)) (s : Finset J) :
    V →ₗ[ℝ] (((protectedNames \ erased : Finset (Fin q)) → ℝ) × (s → ℝ)) :=
  (LinearMap.pi (fun i : (protectedNames \ erased : Finset (Fin q)) => old i.val)).prod
    (LinearMap.pi (fun i : s => optional i.val))

/-- It suffices for the independent ordinary scores to exclude the
normalized witnesses. Tested rows are functions on the original material
space. No auxiliary affine witness survives in the conclusion. -/
theorem rawDeletionExclusion_of_projective_ordinary {M : Type*}
    (old : M → Fin q → V →ₗ[ℝ] ℝ) (optional : M → J → V →ₗ[ℝ] ℝ)
    (protectedNames : Finset (Fin q)) (maxErased rawSize : ℕ)
    (hregular : ∀ (x : M) (erased : Finset (Fin q)), erased.card ≤ maxErased →
      ∀ (s : Finset J), s.card = rawSize →
        let T := specialOptionalReadout (old x) (optional x) protectedNames erased s
        ∀ (j : ScorePivotIndex T) (w : (scorePivotCoordinate T j).ker),
          ∃ i ∉ protectedNames, i ∉ erased ∧
            old x i ((scorePivotCenter T j + (w : T.ker) : T.ker) : V) ≠ 0) :
    RawDeletionExclusion (fun x i v => old x i v) (fun x i v => optional x i v)
      maxErased rawSize := by
  intro x erased he s hs v ho hp
  let T := specialOptionalReadout (old x) (optional x) protectedNames erased s
  have hker : v ∈ T.ker := by
    change T v = 0
    apply Prod.ext
    · funext i
      exact ho i.val (Finset.mem_sdiff.mp i.property).2
    · funext i
      exact hp i.val i.property
  by_contra hv
  let u : T.ker := ⟨v, hker⟩
  have hu : u ≠ 0 := fun eq => hv (congrArg Subtype.val eq)
  obtain ⟨j, w, a, _, hrep⟩ := exists_normalized_score_witness T u hu
  obtain ⟨i, _, hi, hne⟩ := hregular x erased he s hs j w
  apply hne
  rw [hrep]
  change old x i (a • v) = 0
  have hv0 : old x i v = 0 := ho i hi
  rw [map_smul, hv0, smul_zero]

end RawProjectiveScores

end CriticalEmbedding.Coefficients
