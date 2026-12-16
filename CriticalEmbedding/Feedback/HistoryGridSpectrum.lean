import CriticalEmbedding.Feedback.HistoryRowMotion
import CriticalEmbedding.Feedback.HistoryMeasuredWidth
import CriticalEmbedding.Feedback.HistoryObserverReading
import CriticalEmbedding.Feedback.HistoryCenterSpan

/-! # A paid determinant at the observed center

The fee does not depend on the exponent, the fraction of the
spectral reserve, the location, or any elected node. A single entry
serves every word of mass at most four. The row used by the geometry
and its actual chart comparison are inputs at the center. There is
no new choice of source row or signed reading.
-/

noncomputable section
open Set Function Module Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Installation Endpoint
open CriticalEmbedding.Feedback.PhysicalBand
variable {n stage : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X
local notation "Reg" => (ℕ⊕ℕ)

theorem history_grid_spectrum
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    {graph cap : ℝ} (hg : 1 ≤ graph) (cn : 0 ≤ cap) :
    ∃ fee : ℝ, 1 ≤ fee ∧
    ∀ (par : PhysicalFeedbackParameters n stage) {A row inverse fraction drift : ℝ},
    1 ≤ A → 0 ≤ row → 0 ≤ inverse → 0 < fraction →
    let span := historyCenterSpan n A
    ∃ limit : Pos, ∀ site : MixedPhysicalSite Reg L n M,
      site.atlas = atlas → site.window = window → site.amplitude ≤ (limit:ℝ) →
    let h := site.amplitude
    let reach := h^(blockExponent stage/2-par.β)
    let δ := materialCenterReserve h par.detLoss fee
    let reference := h^(blockExponent stage+2*par.β)
    ∀ u : Pos, (u:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 → (u:ℝ) ≤ 1 →
    0 < δ ∧ Real.sqrt reference ≤ (u:ℝ) ∧ Real.sqrt reference/(u:ℝ) ≤ δ/2 ∧
    Real.sqrt reference ≤ δ ∧ drift*(reach/(u:ℝ)) ≤ fraction*δ/4 ∧
    ∀ (i o : L) {k order : ℕ}
      (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (room : Set X) (c y z : X),
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    PurchasedNormalRowBounds N metric order room (128*(u:ℝ)) row inverse →
    closedBall c (8*(u:ℝ)) ⊆ room → room ⊆ N.domain →
    y ∈ closedBall c (4*(u:ℝ)) → z ∈ site.obs o → ob.symm z ∈ site.window i →
    back z ∈ closedBall c (8*(u:ℝ)) → dist (back z) y ≤ span*reach →
    ∀ grid : S →L[ℝ] CriticalEmbedding.E k,
    grid = (N.row (back z)).comp (historyStress tensor J) → Surjective grid →
    ∀ (word : Reg →₀ ℤ) (frozen : Reg → Cov),
    (∀ a ∈ word.support, reference ≤ site.wavelength o a) →
    (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4 → (∀ a ∈ word.support, ‖frozen a‖ ≤ cap) →
    let ξ := materialSignedReading word reference (site.wavelength o) frozen
    let freq := fun a => (frozen a).comp J
    let nominal := materialSignedReading word reference (site.wavelength o) freq
    ∀ (old : (N.row y).ker ≃ₗᵢ[ℝ] X) (tested : ℝ), h^par.detLoss < tested →
    tested ≤ graph*|(materialGridCenterMatrix tensor dual basis (N.row y) old ξ).det| →
    ∃ e : grid.ker ≃ₗᵢ[ℝ] X,
      h^par.detLoss ≤ fee*|Matrix.det (fun l j =>
        normedMixedStressPencil tensor grid nominal (dual j) (e.symm (basis l)))| := by
  obtain ⟨T,_,observe⟩ := history_observer_reading (Key:=Reg) atlas window closed inside
  obtain ⟨C,hC,P,hP,transfer⟩ := history_row_motion (M:=M) tensor dual basis T (4*cap)
  let fee := graph*P*(C+1)
  have one : 1 ≤ fee := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hg hP) (by linarith only [hC])
  refine ⟨fee,one,?_⟩
  intro par A row inverse fraction drift big rn kn fp span
  have pn : 0 ≤ span := by
    have ap := zero_lt_one.trans_le big
    unfold span historyCenterSpan
    positivity
  have dn : 0 ≤ max drift (fraction/2) := (half_pos fp).le.trans (le_max_right _ _)
  obtain ⟨_,limit,lp,_,charged⟩ := history_center_entry par hg hP hC fp dn
    (mul_nonneg kn (mul_nonneg rn pn))
  refine ⟨⟨limit,lp⟩,?_⟩
  intro site same aligned small h reach δ reference u width short
  obtain ⟨dp,ds,_,accuracy,cover⟩ := charged h site.positive small
  rw [←width] at accuracy
  obtain ⟨_,narrow,ratio,fits,err⟩ :=
    history_measured_width par site.positive site.small short fp ds accuracy
  refine ⟨dp,narrow,ratio,fits,err,?_⟩
  intro i o k order N metric room c y z ob own back J prices within domain lattice seen
    visit placed moved grid equal onto word frozen fastest mass bound ξ freq nominal old tested gap paid
  obtain ⟨target,src,forward,reverse,pricesAt⟩ := observe site same aligned o i z seen visit
  obtain ⟨norm,_,reading⟩ := pricesAt word reference frozen cap cn
    (Real.rpow_pos_of_pos site.positive _) fastest mass bound
  have up := u.property
  have y₀ : y ∈ closedBall c (8*(u:ℝ)) :=
    closedBall_subset_closedBall (by linarith only [up] : 4*(u:ℝ) ≤ 8*(u:ℝ)) lattice
  have cancel := (history_chart_differentials ob own
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _) z target src).1
  have motion : inverse*(row*‖back z-y‖) ≤ inverse*(row*span)*reach := by
    rw [←dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moved rn) kn).trans_eq ?_
    ring
  obtain ⟨fit,amount⟩ := cover _ motion
  obtain ⟨e,actual⟩ := transfer N metric room (128*(u:ℝ)) row inverse (by positivity)
    prices c (8*(u:ℝ)) within domain y y₀ (back z) placed J _ cancel forward reverse grid equal
    onto fit old ξ norm δ (amount tested _ gap paid)
  refine ⟨e,?_⟩
  have measured : 2*δ ≤ |(materialGridCenterMatrix tensor dual basis grid e nominal).det| := by
    rw [show nominal = ξ.comp J from reading.symm]
    exact actual
  rw [materialGridCenterMatrix_eq_intrinsic] at measured
  have loss : 0 ≤ par.detLoss := add_nonneg par.eta_pos.le
    (mul_nonneg (by positivity) par.beta_pos.le)
  have exactFee := (materialCenterReserve_spec site.positive site.small loss one).2.2.1
  refine exactFee.trans_le ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left measured (zero_le_one.trans one)

#print axioms history_grid_spectrum

/-- Use the calibrated aperture for visits and drift, but keep the original physical reference. -/
theorem history_grid_spectrum_at_aperture
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (atlas.chart i).source)
    {graph cap : ℝ} (hg : 1 ≤ graph) (cn : 0 ≤ cap) :
    ∃ fee : ℝ, 1 ≤ fee ∧
    ∀ (par aperture : PhysicalFeedbackParameters n stage),
    par.β ≤ aperture.β → aperture.detLoss = par.detLoss →
    ∀ {A row inverse fraction drift : ℝ},
    1 ≤ A → 0 ≤ row → 0 ≤ inverse → 0 < fraction →
    let span := historyCenterSpan n A
    ∃ limit : Pos, ∀ site : MixedPhysicalSite Reg L n M,
      site.atlas = atlas → site.window = window → site.amplitude ≤ (limit:ℝ) →
    let h := site.amplitude
    let reach := h^(blockExponent stage/2-aperture.β)
    let δ := materialCenterReserve h par.detLoss fee
    let reference := h^(blockExponent stage+2*par.β)
    ∀ u : Pos, (u:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 → (u:ℝ) ≤ 1 →
    0 < δ ∧ Real.sqrt reference ≤ (u:ℝ) ∧ Real.sqrt reference/(u:ℝ) ≤ δ/2 ∧
    Real.sqrt reference ≤ δ ∧ drift*(reach/(u:ℝ)) ≤ fraction*δ/4 ∧
    ∀ (i o : L) {k order : ℕ}
      (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
      (metric : S ≃L[ℝ] StrongDual ℝ S) (room : Set X) (c y z : X),
    let ob := site.chart o
    let own := site.chart i
    let back := (own : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    PurchasedNormalRowBounds N metric order room (128*(u:ℝ)) row inverse →
    closedBall c (8*(u:ℝ)) ⊆ room → room ⊆ N.domain →
    y ∈ closedBall c (4*(u:ℝ)) → z ∈ site.obs o → ob.symm z ∈ site.window i →
    back z ∈ closedBall c (8*(u:ℝ)) → dist (back z) y ≤ span*reach →
    ∀ grid : S →L[ℝ] CriticalEmbedding.E k,
    grid = (N.row (back z)).comp (historyStress tensor J) → Surjective grid →
    ∀ (word : Reg →₀ ℤ) (frozen : Reg → Cov),
    (∀ a ∈ word.support, reference ≤ site.wavelength o a) →
    (∑ a ∈ word.support, |(word a:ℝ)|) ≤ 4 → (∀ a ∈ word.support, ‖frozen a‖ ≤ cap) →
    let ξ := materialSignedReading word reference (site.wavelength o) frozen
    let freq := fun a => (frozen a).comp J
    let nominal := materialSignedReading word reference (site.wavelength o) freq
    ∀ (old : (N.row y).ker ≃ₗᵢ[ℝ] X) (tested : ℝ), h^par.detLoss < tested →
    tested ≤ graph*|(materialGridCenterMatrix tensor dual basis (N.row y) old ξ).det| →
    ∃ e : grid.ker ≃ₗᵢ[ℝ] X,
      h^par.detLoss ≤ fee*|Matrix.det (fun l j =>
        normedMixedStressPencil tensor grid nominal (dual j) (e.symm (basis l)))| := by
  obtain ⟨T,_,observe⟩ := history_observer_reading (Key:=Reg) atlas window closed inside
  obtain ⟨C,hC,P,hP,transfer⟩ := history_row_motion (M:=M) tensor dual basis T (4*cap)
  let fee := graph*P*(C+1)
  have one : 1 ≤ fee := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hg hP) (by linarith only [hC])
  refine ⟨fee,one,?_⟩
  intro par aperture pitch sameFloor A row inverse fraction drift big rn kn fp span
  have pn : 0 ≤ span := by
    have ap := zero_lt_one.trans_le big
    unfold span historyCenterSpan
    positivity
  have dn : 0 ≤ max drift (fraction/2) := (half_pos fp).le.trans (le_max_right _ _)
  obtain ⟨_,limit,lp,_,charged⟩ := history_center_entry aperture hg hP hC fp dn
    (mul_nonneg kn (mul_nonneg rn pn))
  refine ⟨⟨limit,lp⟩,?_⟩
  intro site same aligned small h reach δ reference u width short
  obtain ⟨dp,ds,_,accuracy₀,cover⟩ := charged h site.positive small
  have dp' : 0 < δ := by simpa only [δ,sameFloor] using dp
  have ds' : δ ≤ 1 := by simpa only [δ,sameFloor] using ds
  have accuracy : max drift (fraction/2)*(reach/(u:ℝ)) ≤ fraction*δ/4 := by
    rw [width]
    simpa only [reach,δ,sameFloor] using accuracy₀
  have reachLe : h^(blockExponent stage/2-par.β) ≤ reach := by
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    dsimp only [reach]
    linarith only [pitch]
  have enough : max drift (fraction/2)*(h^(blockExponent stage/2-par.β)/(u:ℝ)) ≤ fraction*δ/4 :=
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right reachLe u.property.le) dn).trans accuracy
  obtain ⟨_,narrow,ratio,fits,_⟩ :=
    history_measured_width par site.positive site.small short fp ds' enough
  have err : drift*(reach/(u:ℝ)) ≤ fraction*δ/4 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (div_nonneg (Real.rpow_nonneg site.positive.le _) u.property.le)).trans accuracy
  refine ⟨dp',narrow,ratio,fits,err,?_⟩
  intro i o k order N metric room c y z ob own back J prices within domain lattice seen
    visit placed moved grid equal onto word frozen fastest mass bound ξ freq nominal old tested gap paid
  obtain ⟨target,src,forward,reverse,pricesAt⟩ := observe site same aligned o i z seen visit
  obtain ⟨norm,_,reading⟩ := pricesAt word reference frozen cap cn
    (Real.rpow_pos_of_pos site.positive _) fastest mass bound
  have up := u.property
  have y₀ : y ∈ closedBall c (8*(u:ℝ)) :=
    closedBall_subset_closedBall (by linarith only [up] : 4*(u:ℝ) ≤ 8*(u:ℝ)) lattice
  have cancel := (history_chart_differentials ob own
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _) z target src).1
  have motion : inverse*(row*‖back z-y‖) ≤ inverse*(row*span)*reach := by
    rw [←dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left moved rn) kn).trans_eq ?_
    ring
  obtain ⟨fit,amount₀⟩ := cover _ motion
  have amount (registered original : ℝ) (hg₀ : h^par.detLoss < registered)
      (paid₀ : registered ≤ graph*original) :
      P*(C*(2*δ)+inverse*(row*‖back z-y‖)) ≤ original := by
    simpa only [δ,sameFloor] using amount₀ registered original
      (by simpa only [sameFloor] using hg₀) paid₀
  obtain ⟨e,actual⟩ := transfer N metric room (128*(u:ℝ)) row inverse (by positivity)
    prices c (8*(u:ℝ)) within domain y y₀ (back z) placed J _ cancel forward reverse grid equal
    onto fit old ξ norm δ (amount tested _ gap paid)
  refine ⟨e,?_⟩
  have measured : 2*δ ≤ |(materialGridCenterMatrix tensor dual basis grid e nominal).det| := by
    rw [show nominal = ξ.comp J from reading.symm]
    exact actual
  rw [materialGridCenterMatrix_eq_intrinsic] at measured
  have loss : 0 ≤ par.detLoss := add_nonneg par.eta_pos.le
    (mul_nonneg (by positivity) par.beta_pos.le)
  have exactFee := (materialCenterReserve_spec site.positive site.small loss one).2.2.1
  refine exactFee.trans_le ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left measured (zero_le_one.trans one)


#print axioms history_grid_spectrum_at_aperture

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
