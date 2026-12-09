import CriticalEmbedding.Convergence.PhysicalCorrectionOrderBudget
import CriticalEmbedding.ThirdBatch09.TransportedShapeRowJets
import CriticalEmbedding.ThirdBatch09.RefinedSmoothedComparisonHessianJets
import CriticalEmbedding.NewBatch09.Normal.StrengthenedFrameShape

/-!
# Geometric prices at the integer carrier's actual source width

In the block window the native smoothing width is at most h^β. On a
sample with determinant floor Δ ≥ h^β this pays the positive derivative
of the phase and the extra power of width in the transported shape row.
The first array gives a squared Gram floor for the identical global Ghat.
Reference Hessian derivatives for the transported row require one order
more than the position/velocity input of the carrier.
-/

noncomputable section
open Function Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1 Smoothing

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n q : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The booked exponent window pays the phase and row gain against an
attained determinant reserve. All widths and β belong to the same step. -/
theorem physicalCarrier_width_le_reserve (r : ℕ) (B : TransferBlock) (p : State)
    (exp : B.ε = blockExponent r/2048) (β Δ : ℝ) (hβ : 2*β ≤ blockExponent r/4096)
    (reserve : p.amplitude^β ≤ Δ) : p.width*p.amplitude^B.ε ≤ Δ := by
  have βε : β ≤ B.ε := by rw [exp]; linarith only [hβ,blockExponent_pos r]
  exact ((mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le βε)).trans reserve

private theorem scaled_row_gain {d : ℕ} (hd : 1 ≤ d) {ell b Δ v K : ℝ}
    (hl : 0 ≤ ell) (hlb : ell ≤ b) (hlΔ : ell ≤ Δ) (hv : 0 ≤ v)
    (row : b^(d-1)*v ≤ K) : ell^d*v ≤ K*Δ := by
  have hb := hl.trans hlb
  have hK := (mul_nonneg (pow_nonneg hb _) hv).trans row
  calc
    _ = ell^((d-1)+1)*v := congrArg (fun j : ℕ ↦ ell^j*v) (by omega)
    _ = ell*(ell^(d-1)*v) := by rw [pow_succ]; ring
    _ ≤ ell*(b^(d-1)*v) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlb _) hv) hl
    _ ≤ ell*K := mul_le_mul_of_nonneg_left row hl
    _ ≤ K*Δ := (mul_le_mul_of_nonneg_right hlΔ hK).trans_eq (mul_comm _ _)

/-- A fixed finite covector family prices all its integer labels. The
actual affine phases are smooth on the active observation body and
satisfy the carrier's derivative estimate with its own factor Δ. -/
theorem CorrectionSourceObservation.carrier_phase_prices {A : BufferedScalarAtlas «ι» n M}
    {B : TransferBlock} {N : ℕ} (paid : CorrectionSourceObservation A B N) {τ : Type*} [Fintype τ]
    (label : τ →₀ ℤ) (chart : τ → «ι») (ξ : τ → X →L[ℝ] ℝ) (offset : τ → ℝ)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (i : «ι»)
    (Ω Z : Set X) (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ A.observationSet c s i)
    (active : ∀ z ∈ Ω, ∀ l ∈ label.support, chart l ∈ A.part.fintsupport ((A.nativeCharts c s i).symm z))
    (ell Δ : ℝ) (hell : 0 ≤ ell) (hell1 : ell ≤ 1) (window : ell ≤ Δ) :
    let ob := A.nativeCharts c s i
    let φ := fun l ↦ materialAffinePhase A c s (chart l) (ξ l) (offset l) ∘ (ob.symm : X → M)
    let K := ∑ l : τ, ‖ξ l‖
    let T := max 1 (B.transitionPrice : ℝ)
    (∀ l ∈ label.support, ContDiffOn ℝ ∞ (φ l) Ω) ∧
    (∀ z ∈ Z, ∀ l ∈ label.support, ‖fderiv ℝ (φ l) z‖ ≤ K*T) ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ N → ∀ z ∈ Z, ∀ l ∈ label.support,
      ell^d * ‖iteratedFDeriv ℝ (d+1) (φ l) z‖ ≤ (K*T^(N+1))*Δ := by
  classical
  intro ob φ K T
  have covector (l : τ) : ‖ξ l‖ ≤ K :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (ξ j)) (Finset.mem_univ l)
  have jet (z : X) (hz : z ∈ Ω) (l : τ) (hl : l ∈ label.support) :=
    paid.affine_phase_jets c s hs i z (hΩ hz) (chart l) (active z hz l hl) (ξ l) (offset l)
  refine ⟨fun l hl z hz ↦ (jet z hz l hl).1.contDiffWithinAt,?_,?_⟩
  · intro z hz l hl
    have one := ((jet z (hZ hz) l hl).2 1 le_rfl (by omega)).2
    rw [norm_iteratedFDeriv_one,pow_one] at one
    exact one.trans (mul_le_mul (covector l) (le_max_right _ _) B.transitionPrice.property
      ((norm_nonneg _).trans (covector l)))
  · intro d hd hN z hz l hl
    have j := ((jet z (hZ hz) l hl).2 (d+1) (by omega) (by omega)).2
    have t : (B.transitionPrice : ℝ)^(d+1) ≤ T^(N+1) :=
      (pow_le_pow_left₀ B.transitionPrice.property (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    have bound := j.trans (mul_le_mul (covector l) t (pow_nonneg B.transitionPrice.property _)
      ((norm_nonneg _).trans (covector l)))
    exact scaled_row_gain hd hell hell1 window (norm_nonneg _) (by simpa only [one_pow,one_mul] using bound)

/-- Read the global rescaled comparison in the very chart supplied to
the carrier. Its squared Gram floor and all consecutive position rows
are generated from the same physical smoothing pair. -/
theorem PhysicalCorrectionOrderAt.carrier_map_prices {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r N : ℕ} {p : State} (hα : 0 < α)
    (source : PhysicalCorrectionOrderAt A c s B g F μ L α ρ r N p) (i : «ι») (Ω Z : Set X)
    (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ A.observationSet c s i) (ell : ℝ) (hell : 0 ≤ ell)
    (window : ell ≤ p.width*p.amplitude^(B r).ε) :
    let b := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade b G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    let globalG := (s : ℝ)⁻¹ • Fbar
    let localG := globalG ∘ ((G.chart i).symm : X → M)
    ContDiffOn ℝ ∞ localG Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ localG z)) ∧
      (∀ z ∈ Z, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ localG z v‖^2) ∧
      ∀ j ≤ N, ∀ z ∈ Z, ell^j*‖iteratedFDeriv ℝ (j+1) localG z‖ ≤ max L 1 := by
  intro b σ «D» G Q Fbar globalG localG
  let centered := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
  have tables := source.native_source hs
  have smooth (z : X) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ localG z :=
    nativeReferenceMap_smooth A c s Fbar tables.1 i z (hΩ hz)
  have equal (z : X) (hz : z ∈ Ω) : fderiv ℝ centered z = fderiv ℝ localG z := by
    let k := (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i))
    have sub : centered = localG - fun _ ↦ k := by
      funext y
      change (s : ℝ)⁻¹ • (Fbar ((A.chart i).symm (c i+(s : ℝ) • y)) - Fbar ((A.chart i).symm (c i))) =
        (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i+(s : ℝ) • y)) - (s : ℝ)⁻¹ • Fbar ((A.chart i).symm (c i))
      rw [smul_sub]
    rw [sub]
    exact (((smooth z hz).differentiableAt (by simp)).hasFDerivAt.sub_const k).fderiv
  have floor (z : X) (hz : z ∈ Ω) (v : X) : α*‖v‖ ≤ ‖fderiv ℝ localG z v‖ := by
    rw [← equal z hz]
    exact (tables.2.2 i z (hΩ hz)).1.2 v
  have hb1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (B r).ε_pos.le)
  have he1 : ell ≤ 1 := window.trans hb1
  refine ⟨fun z hz ↦ (smooth z hz).contDiffWithinAt,?_,?_,?_⟩
  · intro z hz v w eq
    have vzero := floor z hz (v-w)
    rw [map_sub,eq,sub_self,norm_zero] at vzero
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    by_contra hne
    exact (not_lt_of_ge vzero) (mul_pos hα (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
  · intro z hz v
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg _)) (floor z (hZ hz) v) 2
  · intro j hj z hz
    have prices := source.global_comparison_jets hs i z (hΩ (hZ hz))
    by_cases low : j ≤ 1
    · exact ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hell he1)).trans
        (prices.2.1 (j+1) (by omega) (by omega))).trans (le_max_left _ _)
    · have hjet := prices.2.2 (j+1) (by omega) (by omega)
      have factor : ell^j ≤ b^(j-1) := (pow_le_pow_left₀ hell window _).trans
        (pow_le_pow_of_le_one (hell.trans window) hb1 (by omega))
      have order : j+1-2 = j-1 := by omega
      rw [order] at hjet
      exact ((mul_le_mul_of_nonneg_right factor (norm_nonneg _)).trans hjet).trans (le_max_right _ _)

/-- The first carrier of the previously booked source has the specialization
N = nextGrade + 3 of the same global comparison estimate. -/
theorem PhysicalCorrectionSourceAt.carrier_map_prices {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : {r : ℝ // 0 < r}} (hs : (s : ℝ) ≤ 1) {B : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {F : M → Y} {μ L α ρ : ℝ} {r : ℕ} {p : State} (hα : 0 < α)
    (source : PhysicalCorrectionSourceAt A c s B g F μ L α ρ r p) (i : «ι») (Ω Z : Set X)
    (hZ : Z ⊆ Ω) (hΩ : Ω ⊆ A.observationSet c s i) (ell : ℝ) (hell : 0 ≤ ell)
    (window : ell ≤ p.width*p.amplitude^(B r).ε) :
    let N := (B (r+1)).grade+3
    let b := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade b G.part G.chart G.cutoff p.position «D»
    let Fbar := installedPosition F Q.1 σ
    let globalG := (s : ℝ)⁻¹ • Fbar
    let localG := globalG ∘ ((G.chart i).symm : X → M)
    ContDiffOn ℝ ∞ localG Ω ∧ (∀ z ∈ Ω, Function.Injective (fderiv ℝ localG z)) ∧
      (∀ z ∈ Z, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ localG z v‖^2) ∧
      ∀ j ≤ N, ∀ z ∈ Z, ell^j*‖iteratedFDeriv ℝ (j+1) localG z‖ ≤ max L 1 :=
  PhysicalCorrectionOrderAt.carrier_map_prices (N := (B (r+1)).grade+3) hs hα
    source i Ω Z hZ hΩ ell hell window

/-- The extra raw derivative needed for the first block's normalized row
is elected with the initial graph. The displacement prices have exponent
j−1 at order j+2. The separately supplied two low terminal derivatives
are absolute, and the proof keeps the material scale of the installation. -/
theorem installed_carrier_reference_hessian (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F V : ℕ → M → Y) (slope : ℕ → ℝ) (t N : ℕ)
    (step : ∀ i < t, F (i+1) = F i + ((s : ℝ)*slope i) • V i)
    (raw : ContMDiff IM IY ∞ (F 0)) (smooth : ∀ i < t, ContMDiff IM IY ∞ (V i))
    (terminal : ContMDiff IM IY ∞ (F t)) (μ h₀ ε : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hp : 0 < h₀) (hhalf : h₀ ≤ 1/2) (hε : 0 < ε) (R : ℝ) (low : NativeReferenceSecondThird A c s R (F t))
    (rawRows : NativeSourcePositiveJets A (F 0) μ h₀ (N+2) s)
    (stage : ∀ i < t, ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j, 2 ≤ j → j ≤ N →
      (h₀^ε)^(j-1)*‖iteratedFDeriv ℝ (j+2) (V i ∘ ((A.nativeCharts c s a).symm : X → M)) z‖ ≤
        referenceJetStageQuarter t (slope i)) :
    ∀ b : ℝ, 0 ≤ b → b ≤ h₀^ε → ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j ≤ N,
      let f := nativePosition (F t ∘ ((A.chart a).symm : X → M)) (c a) s
      b^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian f) z‖ ≤ max R (1/2) := by
  intro b hb hwidth a z hz j hN f
  change b^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ f)) z‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  change b^(j-1)*‖iteratedFDeriv ℝ (j+2) f z‖ ≤ _
  by_cases small : j ≤ 1
  · have exponent : j-1 = 0 := by omega
    rw [exponent,pow_zero,one_mul]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (low a z hz).1.trans (le_max_left _ _)
    · exact (low a z hz).2.trans (le_max_left _ _)
  let u := h₀^ε
  have hu : 0 ≤ u := Real.rpow_nonneg hp.le _
  have unit : u ≤ 1 := Real.rpow_le_one hp.le (hhalf.trans (by norm_num)) hε.le
  have phy : c a+(s : ℝ) • z ∈ tsupport (A.cutoff a) := by
    change z ∈ tsupport (nativeOuterCutoff (A.cutoff a) (c a) s) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  have rawPrice : u^(j-1)*‖iteratedFDeriv ℝ (j+2) (nativeReferenceMap A c s (F 0) a) z‖ ≤ (h₀/2)*μ := by
    rw [nativeReferenceMap_eq_centered_jet A c s (F 0) raw a z hz (j+2) (by omega)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hu unit)).trans
      ((div_le_iff₀ hμ).mp (rawRows a (c a) s le_rfl z phy (j+2) (by omega) (by omega)))
  have total := installed_firstArray_jet_budget A c s F V slope t step raw smooth a z hz (j+1)
    (u^(j-1)) ((h₀/2)*μ) (pow_nonneg hu _) (fun i ↦ referenceJetStageQuarter t (slope i))
    rawPrice (fun i hi ↦ stage i hi a z hz j (by omega) hN)
  rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet A c s (F t) terminal a z hz (j+1+1)
    (by omega)] at total
  have quarter : (h₀/2)*μ ≤ 1/4 :=
    (mul_le_of_le_one_right (div_nonneg hp.le (by norm_num)) hμ1).trans (by linarith only [hhalf])
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hwidth _) (norm_nonneg _)).trans total).trans
    ((show (h₀/2)*μ + ∑ i ∈ Finset.range t, |slope i| * referenceJetStageQuarter t (slope i) ≤ 1/2 by
      linarith only [quarter,referenceJetStageQuarter_sum t slope]).trans (le_max_right _ _))

/-- After the first block, all the refined raw Hessian rows are priced on
the already attained reference itself. The zero- and first-order Hessian
rows continue to use its two absolute native bounds. -/
theorem exists_later_carrier_reference_hessian (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (R : ℝ)
    (low : NativeReferenceSecondThird A c s R F) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (h u : ℝ), 0 < h → h ≤ cap → 0 < u → u ≤ 1 →
      ∀ a, ∀ z ∈ A.observationSet c s a, ∀ j ≤ N,
        let f := nativePosition (F ∘ ((A.chart a).symm : X → M)) (c a) s
        (u*h^ε)^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian f) z‖ ≤ max R 1 := by
  obtain ⟨K,hK,cost⟩ := exists_fixed_source_weighted_table (A.observationSet c s)
    (fun a ↦ nativeOuterCutoff_hasCompactSupport (A.compactCutoff a) (c a) s)
    (nativeReferenceMap A c s F) (nativeReferenceMap_smooth A c s F smooth) 2 N
  have spec := cost ε 1 hε zero_lt_one
  refine ⟨fixedSourceThreshold K ε 1,spec.1,?_⟩
  intro h u hh ht hu hu1 a z hz j hj f
  change (u*h^ε)^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ f)) z‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  change (u*h^ε)^(j-1)*‖iteratedFDeriv ℝ (j+2) f z‖ ≤ _
  by_cases lo : j ≤ 1
  · rw [show j-1 = 0 by omega,pow_zero,one_mul]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (low a z hz).1.trans (le_max_left _ _)
    · exact (low a z hz).2.trans (le_max_left _ _)
  · have row := spec.2.2 h u hh ht hu hu1 1 a j (by omega) hj z hz
    rw [nativeReferenceMap_eq_centered_jet A c s F smooth a z hz (j+2) (by omega)] at row
    exact row.trans (le_max_right _ _)

/-- TB09 prices the Hessian of the actual divided change. The atlas buys
N+2 chart jets independently of the transfer block. The kernel order
and physical width of the two-component smoothing are unchanged. -/
theorem exists_actual_carrier_displacement_hessian (A : BufferedScalarAtlas «ι» n M) (m N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ρ : ℝ), 0 ≤ ρ → ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ b : ℝ), 0 < μ → 0 < b → b ≤ 1 → 2*b ≤ A.radius →
      ∀ (F W : M → Y) (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι») (Ω : Set X), IsOpen Ω →
        Ω ⊆ A.observationSet c s i →
        let Q := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W «D»
        let Fbar := installedPosition F Q.1 ((s : ℝ)*μ)
        let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
        let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
        let u := μ⁻¹ • (fbar-f)
        ∀ j ≤ N, ∀ z ∈ Ω, b^(j-1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) z‖ ≤ K*ρ := by
  obtain ⟨P,T,hP,hT,prices⟩ := A.exists_native_observation_prices (N+2)
  obtain ⟨K,hK,bound⟩ := ThirdBatch09.exists_smoothed_comparison_refined_hessian_jets (n := n) (M := M)
    m N (Fintype.card «ι») P T hP (zero_le_one.trans hT)
  refine ⟨K,hK,?_⟩
  intro ρ hρ c s hs μ b hμ hb hb1 hbuf F W hW low «D» i Ω hΩ body Q Fbar f fbar u
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  have table := (A.lowPosition_norm_le_iff c s W hW hρ).mp low
  have old (a : «ι») (j : ℕ) (hj : j ≤ 3) (z : X) (hz : z ∈ atlasTaylorWindow G.part G.chart a G.radius) :=
    table a j hj z (A.native_window_subset_cutoff c s hs a (subset_closure hz))
  have target : Ω ⊆ (G.chart i).target := body.trans (G.regular i).2.2
  have jets := bound ρ hρ s μ b A.radius hμ hb hb1 A.radius_pos hbuf «ι» G.part G.chart G.maximal G.subordinate
    G.cutoff (fun a ↦ (G.regular a).1) (fun a ↦ (G.regular a).2.1) (fun a ↦ (G.regular a).2.2)
    G.plateau F W hW old «D» (A.chart i) (A.smoothChart i) (c i) Ω hΩ target (fun _ _ ↦ Finset.card_le_univ _)
    (fun z hz a ha ↦ (prices c s hs i z (body hz) a ha).1)
    (fun z hz a ha ↦ (prices c s hs i z (body hz) a ha).2)
  let nativePair := smoothedCorrectionPair m b G.part G.chart G.cutoff W «D»
  have same : nativePair = Q := smoothedCorrectionPair_eq_physical A c s m hb W «D»
  intro j hj z hz
  have result := jets j hj z hz
  change b^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian (μ⁻¹ •
    (nativePosition (installedPosition F nativePair.1 ((s : ℝ)*μ) ∘ ((A.chart i).symm : X → M)) (c i) s - f))) z‖ ≤ K*ρ at result
  rwa [same] at result

/-- The observer uses the old real frame after the ambient polar map.
The same strength acts on its source and both complex components use
this single transported frame. -/
def carrierTransportedFrame {d : ℕ} (f fbar : X → E d) (frame : X → E q →L[ℝ] E d) (x : X) :
    E q →L[ℝ] E d :=
  (GlobalEmbedding.NormalPolar.actualPolarOperator (firstJetNormal (fderiv ℝ fbar x)).starProjection
    (firstJetNormal (fderiv ℝ f x)).starProjection).comp (frame x)

/-- Centering subtracts one constant vector. Even as total functions,
the tangent field, normal projection, projected Hessian, polar frame and
strengthened shape row are therefore those of the carrier's global map. -/
theorem carrier_native_rows_eq_global (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {r : ℝ // 0 < r}) (F Fbar : M → Y) (i : «ι») (μ : ℝ)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q) :
    let native := fun (H : M → Y) ↦ nativePosition (H ∘ ((A.chart i).symm : X → M)) (c i) s
    let chartMap := fun (H : M → Y) ↦ ((s : ℝ)⁻¹ • H) ∘ ((A.nativeCharts c s i).symm : X → M)
    let cols := fun (G : X → E q →L[ℝ] Y) (l : Fin q) x ↦ G x (strength x (EuclideanSpace.single l (1 : ℝ)))
    let old := carrierTransportedFrame (native F) (native Fbar) frame
    let actual := carrierTransportedFrame (chartMap F) (chartMap Fbar) frame
    old = actual ∧ ∀ l : Fin q, NewBatch09.normalizedNormalShapeRow μ (native Fbar) (cols old l) =
      NewBatch09.normalizedNormalShapeRow μ (chartMap Fbar) (cols actual l) := by
  intro native chartMap cols old actual
  have tangent (H : M → Y) : fderiv ℝ (native H) = fderiv ℝ (chartMap H) := by
    let k := (s : ℝ)⁻¹ • H ((A.chart i).symm (c i))
    have centered : native H = fun y ↦ chartMap H y-k := by
      funext y
      exact smul_sub ((s : ℝ)⁻¹) _ _
    rw [centered]
    funext y
    exact fderiv_sub_const k
  have fr : old = actual := by
    funext y
    simp only [old,actual,carrierTransportedFrame,tangent]
  refine ⟨fr,?_⟩
  intro l
  rw [fr]
  funext y
  simp only [NewBatch09.normalizedNormalShapeRow,nativeSecondFormArray,tangent]

/-- The pre-existing geometric inputs are the refined old column and
old normalized row tables. TB09 transports them to the actual new map.
The scalar calculation turns each b^(d−1) row into the ell^d row with
the determinant factor required by the physical integer carrier solve. -/
theorem exists_carrier_transported_row_price (N : ℕ) (B a Hf Hu : ℝ) (ha : 0 < a)
    (V Rold : Fin q → ℝ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ (b ell Δ μ : ℝ), 0 < b → b ≤ 1 → 0 ≤ ell → ell ≤ b → ell ≤ Δ →
      0 < μ → μ ≤ 1 → ∀ (Ω Z : Set X), IsOpen Ω → Z ⊆ Ω → ∀ (f fbar : X → Y),
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ u Ω →
      (∀ x ∈ Ω, fderiv ℝ f x ∈ firstJets B a) → (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ a/12) →
      ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
      let ν := fun (i : Fin q) x ↦ frame x (strength x (EuclideanSpace.single i (1 : ℝ)))
      (∀ i, ContDiffOn ℝ ∞ (ν i) Ω) → (∀ i, ∀ x ∈ Ω, ν i x ∈ firstJetNormal (fderiv ℝ f x)) →
      (∀ j ≤ N, ∀ x ∈ Ω, b^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian f) x‖ ≤ Hf ∧
         b^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) x‖ ≤ Hu) →
      (∀ i, ∀ j ≤ N, ∀ x ∈ Ω, b^(j-1)*‖iteratedFDeriv ℝ j (ν i) x‖ ≤ V i ∧
         b^(j-1)*‖iteratedFDeriv ℝ j (NewBatch09.normalizedNormalShapeRow μ f (ν i)) x‖ ≤ Rold i) →
      let newFrame := carrierTransportedFrame f fbar frame
      let row := fun (i : Fin q) ↦ NewBatch09.normalizedNormalShapeRow μ fbar
        (fun x ↦ newFrame x (strength x (EuclideanSpace.single i (1 : ℝ))))
      ∀ d : ℕ, 1 ≤ d → d ≤ N → ∀ x ∈ Z, (∑ i, ell^d*‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀*Δ := by
  classical
  choose K hK transport using fun k : ℕ ↦ ThirdBatch09.normalizedNormalShapeRow_transport_refined_jetBound
    (n := n) (N := criticalDim n) (k+1) (by omega) B a Hf Hu ha
  let Q := fun (k : ℕ) (i : Fin q) ↦ 2^(k+1)*K k*V i
  let cost := fun (k : ℕ) (i : Fin q) ↦ max 0 (Rold i+2^(k+1)*Q k i*Hf+2^(k+1)*(V i+Q k i)*Hu)
  let R₀ := ∑ k : Fin (N+1), ∑ i, cost k.val i
  have hcost k (i : Fin q) : 0 ≤ cost k i := le_max_left _ _
  have each (k : Fin (N+1)) : 0 ≤ ∑ i, cost k.val i := Finset.sum_nonneg (fun i _ ↦ hcost _ i)
  refine ⟨R₀,Finset.sum_nonneg (fun k _ ↦ each k),?_⟩
  intro b ell Δ μ hb hb1 hell heb heΔ hμ hμ1 Ω Z hΩ hZ f fbar u hf hu first small frame strength ν smooth normal hess old newFrame row
    d hd hN x hx
  have hΔ : 0 ≤ Δ := hell.trans heΔ
  have update : f+μ • u = fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have actual (i : Fin q) : row i =
      NewBatch09.normalizedNormalShapeRow μ (f+μ • u) (ShapeResponse.transportedColumn f u μ (ν i)) := by
    calc
      row i = NewBatch09.normalizedNormalShapeRow μ (f+μ • u)
          (fun y ↦ carrierTransportedFrame f (f+μ • u) frame y
            (strength y (EuclideanSpace.single i (1 : ℝ)))) :=
        congrArg (fun G : X → Y ↦ NewBatch09.normalizedNormalShapeRow μ G
          (fun y ↦ carrierTransportedFrame f G frame y
            (strength y (EuclideanSpace.single i (1 : ℝ))))) update.symm
      _ = _ := rfl
  have item (i : Fin q) : ell^(k+1)*‖iteratedFDeriv ℝ (k+1) (row i) x‖ ≤ cost k i*Δ := by
    rw [actual i]
    have applied := transport k (V i) (Rold i) b μ hb hb1 hμ hμ1 Ω hΩ f u (ν i)
      hf hu (contDiffOn_infty.mp (smooth i) (k+1)) first small (normal i)
      (fun j hj y hy ↦ ⟨(hess j (hj.trans hN) y hy).1,(hess j (hj.trans hN) y hy).2,
        (old i j (hj.trans hN) y hy).1,(old i j (hj.trans hN) y hy).2⟩) x (hZ hx)
    exact scaled_row_gain hd hell heb heΔ (norm_nonneg _) (applied.trans (le_max_right _ _))
  have paid : (∑ i, cost k i) ≤ R₀ := Finset.single_le_sum
    (f := fun j : Fin (N+1) ↦ ∑ i, cost j.val i) (fun j _ ↦ each j) (Finset.mem_univ ⟨k,by omega⟩)
  apply (Finset.sum_le_sum (fun i _ ↦ item i)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right paid hΔ

open Installation.NativeAccelerationJets

/-- The two raw Hessians supply the positive jets of both first arrays.
The old tangent lower bound supplies polar regularity. The actual whole
frame is transported by the same operator in every normal column. -/
theorem exists_carrier_transported_frame_price (N : ℕ) (B a Hf Hu : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F₀ E₀ : ℝ), 0 ≤ F₀ → 0 ≤ E₀ →
      ∀ (b μ : ℝ) (ell : {r : ℝ // 0 < r}), (ell : ℝ) ≤ b → b ≤ 1 → 0 < μ → μ ≤ 1 →
      ∀ (Ω : Set X), IsOpen Ω → ∀ (f fbar : X → Y),
      let u := μ⁻¹ • (fbar-f)
      ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ u Ω →
      (∀ x ∈ Ω, fderiv ℝ f x ∈ firstJets B a) → (∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ a/12) →
      (∀ j ≤ N, ∀ x ∈ Ω, b^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian f) x‖ ≤ Hf ∧
        b^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) x‖ ≤ Hu) →
      ∀ (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q),
      ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
      (∀ x ∈ Ω, ∀ v, frame x v ∈ firstJetNormal (fderiv ℝ f x)) →
      (∀ j ≤ N, ∀ x ∈ Ω, b^(j-1)*‖iteratedFDeriv ℝ j frame x‖ ≤ F₀ ∧
        b^(j-1)*‖iteratedFDeriv ℝ j strength x‖ ≤ E₀) →
      let updated := carrierTransportedFrame f fbar frame
      ContDiffOn ℝ ∞ updated Ω ∧ ContDiffOn ℝ ∞ strength Ω ∧
      ∀ j ≤ N, ∀ x ∈ Ω, (ell : ℝ)^j*‖iteratedFDeriv ℝ j updated x‖ ≤ F₀+2^N*K*F₀ ∧
        (ell : ℝ)^j*‖iteratedFDeriv ℝ j strength x‖ ≤ E₀ := by
  let C := max (max B Hf) (max (a/12) Hu)
  have ba : B ≤ C := (le_max_left _ _).trans (le_max_left ..)
  have fC : Hf ≤ C := (le_max_right _ _).trans (le_max_left ..)
  have sa : a/12 ≤ C := (le_max_left _ _).trans (le_max_right ..)
  have uC : Hu ≤ C := (le_max_right _ _).trans (le_max_right ..)
  have hC : 0 ≤ C := (show 0 ≤ a/12 by positivity).trans sa
  obtain ⟨K,hK,price⟩ := ThirdBatch09.exists_weighted_frameResponse_jets
    (n := n) (N := criticalDim n) N a C ha hC
  refine ⟨K,hK,?_⟩
  intro F₀ E₀ hF₀ hE₀ b μ ell heb hb1 hμ hμ1 Ω hΩ f fbar u hf hu first small hess
    frame strength hframe hstrength normal old updated
  have hb := ell.property.le.trans heb
  have weight (j k : ℕ) (hkj : k ≤ j) : (ell : ℝ)^j ≤ b^k :=
    (pow_le_pow_left₀ ell.property.le heb j).trans (pow_le_pow_of_le_one hb hb1 hkj)
  have firstBudget (g : X → Y) (H : ℝ) (hHC : H ≤ C)
      (zero : ∀ y ∈ Ω, ‖fderiv ℝ g y‖ ≤ C)
      (jets : ∀ j ≤ N, ∀ y ∈ Ω, b^(j-1)*‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian g) y‖ ≤ H) :
      WeightedJetBound (N+1) ell Ω (fderiv ℝ g) C := by
    refine ⟨hC,?_⟩
    intro j hj y hy
    cases j with
    | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using zero y hy
    | succ k =>
      have eq : ‖iteratedFDeriv ℝ (k+1) (fderiv ℝ g) y‖ =
          ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian g) y‖ := by
        simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv]
      rw [eq]
      exact ((mul_le_mul_of_nonneg_right (weight (k+1) (k-1) (by omega)) (norm_nonneg _)).trans
        (jets k (by omega) y hy)).trans hHC
  have bf := firstBudget f Hf fC (fun y hy ↦ (first y hy).1.trans ba)
    (fun j hj y hy ↦ (hess j hj y hy).1)
  have bu := firstBudget u Hu uC (fun y hy ↦ (small y hy).trans sa)
    (fun j hj y hy ↦ (hess j hj y hy).2)
  have df := hf.fderiv_of_isOpen hΩ (m := ∞) (by simp)
  have du := hu.fderiv_of_isOpen hΩ (m := ∞) (by simp)
  let op := NormalResponse.frameResponse (fderiv ℝ f) (fderiv ℝ u) μ
  have bop : JetBudget N ell Ω Ω op K := price ell μ hμ hμ1 Ω hΩ _ _ df du
    (fun y hy ↦ (first y hy).2) small bf bu
  have hop : ContDiffOn ℝ ∞ op Ω := by
    let data := fun x ↦ (fderiv ℝ f x, μ • fderiv ℝ u x)
    have hdata : ContDiffOn ℝ ∞ data Ω := df.prodMk (du.const_smul μ)
    have raw : ContDiffOn ℝ ∞ (UniformPolar.transportRemainder ∘ data) Ω := by
      intro x hx
      have bound : ‖μ • fderiv ℝ u x‖ ≤ a/6 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hμ]
        exact (mul_le_of_le_one_left (norm_nonneg _) hμ1).trans ((small x hx).trans (by linarith))
      exact (UniformPolar.contDiffAt_transportRemainder _ _ a ha (first x hx).2 bound).comp_contDiffWithinAt
        x (hdata x hx)
    exact raw.const_smul μ⁻¹
  have bframe : JetBudget N ell Ω Ω frame F₀ := by
    refine ⟨hframe.of_le (by simp),hF₀,?_⟩
    intro j hj x hx
    exact (mul_le_mul_of_nonneg_right (weight j (j-1) (by omega)) (norm_nonneg _)).trans
      (old j hj x hx).1
  let response := fun x ↦ (op x).comp (frame x)
  have bresponse : JetBudget N ell Ω Ω response (2^N*K*F₀) :=
    JetBudget.bilinear (f := op) (g := frame) hΩ Subset.rfl (ContinuousLinearMap.compL ℝ (E q) Y Y)
      (ContinuousLinearMap.norm_compL_le ℝ (E q) Y Y) bop bframe
  have smoothResponse : ContDiffOn ℝ ∞ response Ω := hop.clm_comp hframe
  have update : f+μ • u = fbar := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  have same : EqOn updated (frame+μ • response) Ω := by
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    let ν := fun y ↦ frame y v
    have hc := NormalColumns.actualColumnResponse_eventuallyEq f u ν μ x
      (Filter.mem_of_superset (hΩ.mem_nhds hx) (fun y hy ↦ normal y hy v))
    have ho := NormalResponse.actualNormalResponse_eventuallyEq f u μ Ω hΩ x hx
      (hf.of_le (by simp)) (hu.of_le (by simp))
    have column : NormalColumns.actualColumnResponse f u μ ν x = op x (ν x) :=
      hc.eq_of_nhds.trans (congrArg (fun L : Y →L[ℝ] Y ↦ L (ν x)) ho.eq_of_nhds)
    have value := congrFun (ShapeResponse.transportedColumn_eq f u hμ.ne' ν) x
    change ShapeResponse.transportedColumn f u μ ν x = ν x + μ • NormalColumns.actualColumnResponse f u μ ν x at value
    rw [column] at value
    have actual : updated x v = ShapeResponse.transportedColumn f u μ ν x :=
      congrArg (fun G : X → Y ↦ carrierTransportedFrame f G frame x v) update.symm
    exact actual.trans value
  have total : JetBudget N ell Ω Ω (frame+μ • response) (F₀+2^N*K*F₀) := by
    apply (JetBudget.add hΩ Subset.rfl bframe (JetBudget.const_smul hΩ Subset.rfl μ bresponse)).le
    rw [abs_of_pos hμ]
    exact add_le_add (le_refl F₀) (mul_le_of_le_one_left bresponse.2.1 hμ1)
  refine ⟨(hframe.add (smoothResponse.const_smul μ)).congr same,hstrength,?_⟩
  intro j hj x hx
  rw [((same.eventuallyEq_of_mem (hΩ.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
  exact ⟨total.2.2 j hj x hx,(mul_le_mul_of_nonneg_right (weight j (j-1) (by omega))
    (norm_nonneg _)).trans (old j hj x hx).2⟩

end CriticalEmbedding.Convergence
end

