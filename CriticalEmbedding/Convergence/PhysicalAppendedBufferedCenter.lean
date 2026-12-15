import CriticalEmbedding.Convergence.PhysicalAppendedBufferedPhases

/-! Purchase all phase tables before selecting the word.  Only a single
old native-window witness is needed per letter. No active conclusion
about the fourth partition follows from this construction. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Row" => Key →₀ ℤ
open Metric
open CriticalEmbedding.NewBatch09

/-- The price and the collar precede every clock, cell and registration. -/
def BufferedPhaseTable {A : BufferedScalarAtlas L n M} {window : L → Set M}
    (P : MaterialPhaseCollar A window) (N : ℕ) (T : ℝ) : Prop :=
  ∀ (c : L → X) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ (i : L) (label : Key →₀ ℤ) (o : X) (r : ℝ), 2*r ≤ P.radius →
      closedBall o r ⊆ A.observationSet c s i →
      ∀ (src : Key → L) (letter : Key → StrongDual ℝ X) (offset : Key → ℝ) (price : ℝ≥0),
      (∀ k ∈ label.support, ‖letter k‖ ≤ price) →
      (∀ k ∈ label.support, ∃ y ∈ closedBall o r, y ∈ A.observationSet c s i ∧
        (A.nativeCharts c s i).symm y ∈ window (src k)) →
      ∀ ell Δ : ℝ, 0 ≤ ell → ell ≤ 1 → ell ≤ Δ →
      let ob := A.nativeCharts c s i
      let phase := fun k ↦ (P.affine c s (src k) (letter k) (offset k)).phase ∘ (ob.symm : X → M)
      ∀ z ∈ closedBall o r, ∀ k ∈ label.support,
        fderiv ℝ (phase k) z = (letter k).comp
          (fderiv ℝ ((A.nativeCharts c s (src k) : M → X) ∘ (ob.symm : X → M)) z) ∧
        ‖fderiv ℝ (phase k) z‖ ≤ (price:ℝ)*T ∧ ‖iteratedFDeriv ℝ 2 (phase k) z‖ ≤ (price:ℝ)*T^2 ∧
        ∀ v, 1 ≤ v → v ≤ N → ell^v*‖iteratedFDeriv ℝ (v+1) (phase k) z‖ ≤ (price:ℝ)*T^(N+1)*Δ

theorem buffered_phase_price {A : BufferedScalarAtlas L n M} {window : L → Set M}
    (P : MaterialPhaseCollar A window) (N : ℕ) (N₁ : 1 ≤ N) :
    ∃ T : ℝ, 1 ≤ T ∧ BufferedPhaseTable P N T := by
  exact P.exists_word_phase_tables (κ:=Key) N N₁
#print axioms buffered_phase_price

section Carrier
variable {q : ℕ} {S F J : Type*}
  [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem buffered_covector_dist (a b : StrongDual ℝ X) :
    dist (Complex.ofRealCLM.comp a) (Complex.ofRealCLM.comp b) ≤ dist a b := by
  simp only [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    ← Complex.ofReal_sub,Complex.norm_real] using (a-b).le_opNorm x

/-- Feed the same representative sum directly to the carrier of this
cell. The determinant input is the true center test with this exact
kernel reading; no nearby determinant is substituted for it. -/
theorem buffered_material_center {I : Type*} [Fintype I] [DecidableEq I]
    (slots : I → ℕ) (site : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (P : MaterialPhaseCollar site.atlas site.window) (T : ℝ)
    (prepaid : BufferedPhaseTable P N T) (unit : (site.scale:ℝ) ≤ 1)
    (i : L) (label : Row) (o : X) (r exponent Δ : ℝ) (hr : 0 ≤ r)
    (domain : Set X) (op : IsOpen domain) (inside : closedBall o r ⊆ domain) (seen : closedBall o r ⊆ site.obs i)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (diam : 2*r ≤ P.radius)
    (src : Key → L) (letter : Key → StrongDual ℝ X) (offset : Key → ℝ) (price : ℝ≥0)
    (letterPaid : ∀ l ∈ label.support, ‖letter l‖ ≤ price)
    (witness : ∀ l ∈ label.support, ∃ z ∈ closedBall o r, (site.chart i).symm z ∈ site.window (src l))
    (germs : ∀ z ∈ closedBall o r, ∀ l ∈ label.support, site.phase i l =ᶠ[𝓝 z]
      materialAffinePhase site.atlas site.center site.scale (src l) (letter l) (offset l) ∘ ((site.chart i).symm : X → M))
    (smooth : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (site.phase i l) domain) :
    let t := T
    let w := site.amplitude^exponent
    let ell := Real.sqrt w
    let map := site.G ∘ ((site.chart i).symm : X → M)
    let row := physicalMaterialShapeRow j site.slope map frame strength o
    let ξ := ∑ a ∈ label.support, ((label a:ℝ)*(w/site.wavelength i a)) • fderiv ℝ (site.phase i a) o
    (price:ℝ)*t ≤ R.phase → (price:ℝ)*t^(N+1) ≤ R.phaseJet → (price:ℝ)*t^2 ≤ C.hessian →
    ell ≤ 1 → ell ≤ Δ → (∀ a ∈ label.support, w ≤ site.wavelength i a) →
    (∑ a ∈ label.support, |(label a:ℝ)|) ≤ 4 →
    ∀ (e : row.ker ≃ₗᵢ[ℝ] F) (addr : Key → Σ a, Fin (slots a))
      (clock : (Σ a, Fin (slots a)) → ℝ)
      (freq : (Σ a, Fin (slots a)) → StrongDual ℝ X)
      (err : ℝ),
    let m := label.mapDomain addr
    let ξ₀ := ∑ a ∈ m.support, ((m a:ℝ)*(w/clock a)) • freq a
    Set.InjOn addr label.support →
    (∀ a ∈ label.support, clock (addr a) = site.wavelength i a) →
    0 ≤ err → 4*err ≤ (C.spectralFraction j β u R:ℝ)*Δ →
    (∀ a ∈ label.support, dist (fderiv ℝ (site.phase i a) o) (freq (addr a)) ≤ err) →
    ‖Complex.ofRealCLM.comp ξ₀‖+1 ≤ C.angles →
    2*Δ ≤ |(Matrix.det (fun k l ↦ normedMixedStressPencil j row ξ₀ (β l) (e.symm (u k))))| →
    (∀ z ∈ closedBall o r, (∑ l : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map (physicalShapeColumns frame strength l)) z‖) ≤ C.rowSlope) →
    PhysicalSourceRowGeometry j site.slope map frame strength domain (closedBall o r) ell (Δ/2) N
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    ∃ source : MaterialGridCarrierSource (q := q) site j β u R C N i label o r exponent Δ,
      source.nominal = ξ₀ ∧ source.frame = frame ∧ source.strength = strength ∧
      source.domain = domain ∧ dist ξ ξ₀ ≤ (C.spectralFraction j β u R:ℝ)*Δ := by

  intro t w ell G row ξ p₁ p₂ p₃ small fits fast mass e addr clock freq err m ξ₀
    pin same nonneg budget variation seenAngles spectral slope shape
  have drift : dist ξ ξ₀ ≤ (C.spectralFraction j β u R:ℝ)*Δ :=
    (compressed_frequency_drift slots label (site.wavelength i) addr pin clock same
      (Real.rpow_pos_of_pos site.positive exponent) fast mass
      (fun l => fderiv ℝ (site.phase i l) o) freq err nonneg variation).2.trans budget
  have hit : ∀ l ∈ label.support, ∃ z ∈ closedBall o r, z ∈ site.obs i ∧
      (site.chart i).symm z ∈ site.window (src l) := by
    intro l hl
    obtain ⟨z,hz,h⟩ := witness l hl
    exact ⟨z,hz,seen hz,h⟩
  have table := prepaid site.center site.scale unit i label o r diam seen src letter offset
    price letterPaid hit ell Δ (Real.sqrt_nonneg w) small fits
  have reg (z : X) (hz : z ∈ closedBall o r) (l : Key) (hl : l ∈ label.support) :
      site.phase i l =ᶠ[𝓝 z]
        (P.affine site.center site.scale (src l) (letter l) (offset l)).phase ∘
        ((site.chart i).symm : X → M) :=
    (germs z hz l hl).trans
      (P.affine_germs_on_ball site.center site.scale unit i label o r diam src letter offset
        hit z hz l hl).2.symm
  have coord := materialGridCenterCarrier_eq site i label exponent o fast
    (fun l hl ↦ ((smooth l hl).contDiffAt (op.mem_nhds (inside (mem_closedBall_self hr)))).of_le (by simp))
  refine ⟨⟨domain,op,inside,frame,strength,e,ξ₀,seenAngles,?_,?_,fast,smooth,?_,?_,?_,slope,shape⟩,
    rfl,rfl,rfl,rfl,drift⟩
  · rw [coord]
    exact (buffered_covector_dist ξ ξ₀).trans drift
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact spectral
  · intro z hz l hl
    rw [(reg z hz l hl).fderiv_eq]
    exact (table z hz l hl).2.1.trans p₁
  · intro z hz l hl
    rw [((reg z hz l hl).iteratedFDeriv ℝ 2).eq_of_nhds]
    exact (table z hz l hl).2.2.1.trans p₃
  · intro k hk kN z hz l hl
    rw [((reg z hz l hl).iteratedFDeriv ℝ (k+1)).eq_of_nhds]
    exact ((table z hz l hl).2.2.2 k hk kN).trans
      (mul_le_mul_of_nonneg_right p₂ ((Real.sqrt_nonneg w).trans fits))
#print axioms buffered_material_center
end Carrier
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
