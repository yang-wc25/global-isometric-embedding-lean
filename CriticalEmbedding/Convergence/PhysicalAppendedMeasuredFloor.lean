import CriticalEmbedding.Convergence.PhysicalAppendedGraphPrice
import CriticalEmbedding.Convergence.PhysicalAppendedCompressedTube
import CriticalEmbedding.Feedback.HistoryRowMotion

/-! Pull the paid determinant at the nominated fastest address into the selected
observer frame. Only a bound on the *product* of the inverse and row prices,
times the actual owner width, is allowed after choosing the small-scale gate. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch07.Sublevel
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] mixedMarkHaar
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open MeasuredCluster
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
variable {n h m N : ℕ} {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
variable {A : Type*} {S : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Yout" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)
variable {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}

namespace ReferenceOutputRoom.SamplingTemplate

variable {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {packet : A → S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {angular : A → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)
local notation "ProbeRaw" => (A × (Yout →L[ℝ] Yout)) ×
  ((S →L[ℝ] Yout) × (Model →L[ℝ] S →L[ℝ] Yout))
open Metric Convergence.FourthPolarization Installation.FiniteInstallationFamily
open CriticalEmbedding.Phase1 Installation IsManifold
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) Loc n M

private theorem measured_test_scale {graph row chart C l r V : ℝ}
    (gp : 0 < graph) (bill : l ≤ graph*V)
    (floor : (graph*(row*(chart*(2/C)+1)))*r ≤ l) :
    row*(chart*(2/C)+1)*r ≤ V := by
  apply le_of_mul_le_mul_left _ gp
  rw [← mul_assoc]
  exact floor.trans bill

/-- The graph at the actual row, the selected wave and the observer
kernel do not get reselected independently. The two test covectors are
identified by the same Jacobian that moves the physical row. -/
theorem measured_center_floor (k : T.centers) (paid : T.QuadraticWindows)
    (cp : ContinuousOn packet B)
    (β : Basis (Fin n) ℝ (StrongDual ℝ Model))
    (rows : Basis (Fin n) ℝ (T.nominatedShape k).ker)
    (normal : Basis (Fin n) ℝ (StrongDual ℝ Model))
    (atlas : BufferedScalarAtlas Loc n M)
    (C atlasBound cap rowRate : ℝ) (positive : 0 < C) (rn : 0 ≤ rowRate) :
    ∃ gain : ℝ, 0 < gain ∧
    ∀ stage : ℕ, ∀ K : ℝ, ∀ hk : 0 ≤ K,
    ∃ entry : Pos, ∀ site : Site, site.atlas = atlas → site.amplitude ≤ (entry:ℝ) →
    let a := site.amplitude
    let par := physicalSamplingParameters n stage K hk
    let slope := fourthExitSlope stage
    let exp₀ := blockExponent stage
    let wb := 33*a^(exp₀/2-exp₀/640)/128
    let d := Real.sqrt (a^(exp₀+2*slope))
    let Δ := ((a^(2*slope))^2*a^par.η)/C
    ∀ {m₀ : ℕ} {A₀ : Type*} {collar : PrefixChartCollars site.atlas m₀} {opens : A₀ → Set M}
      {rooms : FundedPolarChartCover site.atlas collar opens} (p : FourthOwners rooms)
      {I₀ : Type*} (owner : I₀ → Loc) (mask : I₀ → M → ℝ),
    (∀ l, tsupport (mask l) ⊆ (site.chart (owner l)).symm '' site.obs (owner l)) →
    ∀ (o : Loc → Model) (b : Pos), (b:ℝ) ≤ d → ∀ (a₀ : Loc) (q₀ : Fin n → ℤ),
    let B₀ := tsupport (physicalGridMask p.atlas site.center site.scale o b a₀ q₀)
    ∀ l, ∀ x ∈ B₀, x ∈ tsupport (mask l) →
         ∀ y ∈ B₀, y ∈ tsupport (mask l) →
    ∀ (center : Model) (cut : ℝ),
    (cut ≤ Real.sqrt (n:ℝ)*(Real.sqrt (a^exp₀)*(2/a^par.β)) ∨
      cut ≤ d*(2/(2*Real.sqrt (a^par.β)))) →
    site.chart (owner l) y ∈ Metric.closedBall center cut →
    let z := site.chart (owner l) x
    ∀ {order : ℕ} (N₀ : NormalMeanChart S h site.reference (site.chart (owner l)) site.σ)
      (room : Set Model) (t row inverse : ℝ), 0 < t →
    PurchasedNormalRowBounds N₀ metric order room t row inverse →
    (inverse*row)*wb ≤ rowRate →
    ∀ (o₀ : Model) (r : ℝ), closedBall o₀ r ⊆ room → room ⊆ N₀.domain →
    center ∈ closedBall o₀ r → z ∈ closedBall o₀ r →
    ∀ (A₁ K₁ : Model →L[ℝ] Model), A₁.comp K₁ = ContinuousLinearMap.id ℝ Model →
    ‖A₁‖ ≤ atlasBound → ‖K₁‖ ≤ atlasBound →
    ∀ grid : S →L[ℝ] Yout, grid = (N₀.row z).comp (historyStress j A₁) → Surjective grid →
    ∀ (old : (N₀.row center).ker ≃ₗᵢ[ℝ] Model) (ξ : StrongDual ℝ Model), ‖ξ‖ ≤ cap →
    ∀ τ : ℝ, τ ≤ ρ/2 →
    ∀ w ∈ nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
        (T.window k) τ, w.2.1 = N₀.row center →
    gain*a^(par.η+4*slope) ≤
      |(nativeRegisteredPencilMatrix j β
        (fun l₀ => rankQKernelGraph (T.nominatedShape k) w.2.1 (rows l₀)) ξ).det| →
    ∃ gridFrame : grid.ker ≃ₗᵢ[ℝ] Model, 2*Δ ≤
      |(Matrix.det (fun c d₀ ↦ normedMixedStressPencil j grid (ξ.comp A₁)
        (normal d₀) (gridFrame.symm (e c))))| := by
  obtain ⟨graph,paid₀,probe⟩ := T.probe_registered_frame k paid cp β rows normal e
  obtain ⟨chart,paid₁,move,paid₂,travel⟩ :=
    history_row_motion (M:=M) j normal e atlasBound cap
  have gp := zero_lt_one.trans_le paid₀
  have cp₀ := zero_lt_one.trans_le paid₁
  have mp := zero_lt_one.trans_le paid₂
  refine ⟨graph*(move*(chart*(2/C)+1)),by positivity,?_⟩
  intro stage K hk
  obtain ⟨entry,valid⟩ := mixed_registered_contact atlas stage K hk C rowRate 0 positive rn le_rfl
  refine ⟨entry,?_⟩
  intro site same early a par slope exp₀ wb d Δ m₀ A₀ collar opens rooms p I₀ owner mask
    spot o b mesh a₀ q₀ B₀ l x hx mx y hy my center cut cover reach z order N₀ room t
    row inverse tp price bound o₀ r inside domain pin hit A₁ K₁ cancel forward backward
    grid actual onto old ξ small τ radius w hw anchor floor
  have frame₀ := probe τ radius w hw
  rw [anchor] at frame₀ floor
  have lower : move*(chart*(2/C)+1)*a^(par.η+4*slope) ≤
      |(materialGridCenterMatrix j normal e (N₀.row center) old ξ).det| := by
    rw [history_center_matrix]
    exact measured_test_scale gp (frame₀ old ξ) floor
  have rate : (a^(2*slope))^2*a^par.η = a^(par.η+4*slope) :=
    (fourth_site_determinant_budget n stage K hk site.positive).1
  have paidCenter : move*(chart*(2/C)+1)*(a^(2*slope))^2*a^par.η ≤
      |(materialGridCenterMatrix j normal e (N₀.row center) old ξ).det| := by
    rw [mul_assoc (move*(chart*(2/C)+1)),rate]
    exact lower
  obtain ⟨fit,read⟩ := (valid site same early).2.2.2.2 p owner mask spot o b mesh a₀ q₀
    l x hx mx y hy my center cut cover reach inverse row chart move mp.le bound
    ξ ξ (by rw [sub_self,norm_zero,zero_mul])
  have charged := read j normal e (N₀.row center) old paidCenter
  rw [sub_self,norm_zero,add_zero] at charged
  obtain ⟨f₀,cost⟩ := travel N₀ metric room t row inverse tp price o₀ r inside domain
    center pin z hit A₁ K₁ cancel forward backward grid actual onto fit old ξ small Δ charged
  exact ⟨f₀,by rw [materialGridCenterMatrix_eq_intrinsic] at cost; exact cost⟩
#print axioms measured_center_floor

/-- Use the *short* nominated determinant supplied for a reduced mixed
word. The bound is tested on the chosen packet nodes, in the charts that
define the draw. The actual fresh owner contact, purchased row bounds,
graph identification and observer frame remain explicit hypotheses. -/
theorem selected_short_center (k : T.centers) (paid : T.QuadraticWindows)
    (cp : ContinuousOn packet B)
    (β : Basis (Fin n) ℝ (StrongDual ℝ Model))
    (rows : Basis (Fin n) ℝ (T.nominatedShape k).ker)
    (normal : Basis (Fin n) ℝ (StrongDual ℝ Model))
    (atlas : BufferedScalarAtlas Loc n M)
    (C atlasBound cap rowRate : ℝ) (positive : 0 < C) (rn : 0 ≤ rowRate) :
    ∃ minimumGain : ℝ, 0 < minimumGain ∧ ∀ gain : ℝ, minimumGain ≤ gain →
    ∀ stage : ℕ, ∀ K : ℝ, ∀ hk : 0 ≤ K,
    ∃ entry : Pos, ∀ site : Site, site.atlas = atlas → site.amplitude ≤ (entry:ℝ) →
    let a := site.amplitude
    let par := physicalSamplingParameters n stage K hk
    let slope := fourthExitSlope stage
    let exp₀ := blockExponent stage
    let wb := 33*a^(exp₀/2-exp₀/640)/128
    let d := Real.sqrt (a^(exp₀+2*slope))
    let Δ := ((a^(2*slope))^2*a^par.η)/C
    let fast := a^(exp₀+2*slope)
    ∀ {Old Extra Address : Type*} [DecidableEq Old] [DecidableEq Extra]
      (slots : Address → ℕ) (Θ : Address → Type*)
      [∀ i, MeasurableSpace (Θ i)] (law₀ : ∀ i, Measure (Θ i))
      (E₀ : Address → Type*) [∀ i, NormedAddCommGroup (E₀ i)]
      [∀ i, InnerProductSpace ℝ (E₀ i)] [∀ i, FiniteDimensional ℝ (E₀ i)]
      (moments : ∀ i, Θ i → E₀ i)
      (ticket : (Old ⊕ Extra) → Σ i, Fin (slots i))
      (Q : ∀ i, PositiveMomentRule (samplingProbability (law₀ i)) (moments i) (slots i))
      (pencil₀ : (Old ⊕ Extra) → StrongDual ℝ Model → Matrix (Fin n) (Fin n) ℝ)
      (owner₀ : (Old ⊕ Extra) → Loc) (point₀ : (Old ⊕ Extra) → Model)
      (drawField : ∀ b : Old ⊕ Extra, Θ (ticket b).1 → Model → StrongDual ℝ Model)
      (wave₀ : Old → ℝ) (word : (Old ⊕ Extra) →₀ ℤ),
    let chart₀ := fun b => site.chart (owner₀ b)
    let frozenOf := fun q b (θ : Θ (ticket b).1) =>
      let cross := ((chart₀ b) : M → Model) ∘ ((chart₀ q).symm : Model → M)
      (drawField b θ (cross (point₀ q))).comp (fderiv ℝ cross (point₀ q))
    let wave := Sum.elim wave₀ (fun _ : Extra => fast)
    let coeff := fun b => (word b:ℝ) * (fast/wave b)
    (∑ b ∈ word.support, |coeff b|) ≤ 4 →
    ∀ k₀ : Extra, Sum.inr k₀ ∈ word.support →
    let ξ := ∑ b ∈ word.support, coeff b •
      frozenOf (.inr k₀) b ((Q (ticket b).1).node (ticket b).2)
    gain*a^(par.η+4*slope) < |(pencil₀ (.inr k₀) ξ).det| →
    ∀ V : ℝ, 0 ≤ V → 4*V ≤ cap →
    (∀ b ∈ word.support, ‖frozenOf (.inr k₀) b ((Q (ticket b).1).node (ticket b).2)‖ ≤ V) →
    ∀ {m₀ : ℕ} {A₀ : Type*} {collar : PrefixChartCollars site.atlas m₀} {opens : A₀ → Set M}
      {rooms : FundedPolarChartCover site.atlas collar opens} (p : FourthOwners rooms)
      {I₀ : Type*} (owner : I₀ → Loc) (mask : I₀ → M → ℝ),
    (∀ l, tsupport (mask l) ⊆ (site.chart (owner l)).symm '' site.obs (owner l)) →
    ∀ (o : Loc → Model) (b : Pos), (b:ℝ) ≤ d → ∀ (a₀ : Loc) (q₀ : Fin n → ℤ),
    let B₀ := tsupport (physicalGridMask p.atlas site.center site.scale o b a₀ q₀)
    ∀ l, owner l = owner₀ (.inr k₀) → ∀ x ∈ B₀, x ∈ tsupport (mask l) →
         ∀ y ∈ B₀, y ∈ tsupport (mask l) →
    let center := point₀ (.inr k₀)
    ∀ cut : ℝ,
    (cut ≤ Real.sqrt (n:ℝ)*(Real.sqrt (a^exp₀)*(2/a^par.β)) ∨
      cut ≤ d*(2/(2*Real.sqrt (a^par.β)))) →
    site.chart (owner l) y ∈ Metric.closedBall center cut →
    let z := site.chart (owner l) x
    ∀ {order : ℕ} (N₀ : NormalMeanChart S h site.reference (site.chart (owner l)) site.σ)
      (room : Set Model) (t row inverse : ℝ), 0 < t →
    PurchasedNormalRowBounds N₀ metric order room t row inverse →
    (inverse*row)*wb ≤ rowRate →
    ∀ (o₀ : Model) (r : ℝ), closedBall o₀ r ⊆ room → room ⊆ N₀.domain →
    center ∈ closedBall o₀ r → z ∈ closedBall o₀ r →
    ∀ (A₁ K₁ : Model →L[ℝ] Model), A₁.comp K₁ = ContinuousLinearMap.id ℝ Model →
    ‖A₁‖ ≤ atlasBound → ‖K₁‖ ≤ atlasBound →
    ∀ grid : S →L[ℝ] Yout, grid = (N₀.row z).comp (historyStress j A₁) → Surjective grid →
    ∀ (old : (N₀.row center).ker ≃ₗᵢ[ℝ] Model),
    ∀ τ : ℝ, τ ≤ ρ/2 →
    ∀ w ∈ nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
        (T.window k) τ, w.2.1 = N₀.row center →
    pencil₀ (.inr k₀) ξ =
      nativeRegisteredPencilMatrix j β
        (fun l₀ => rankQKernelGraph (T.nominatedShape k) w.2.1 (rows l₀)) ξ →
    ∃ gridFrame : grid.ker ≃ₗᵢ[ℝ] Model, 2*Δ ≤
      |(Matrix.det (fun c d₀ ↦ normedMixedStressPencil j grid (ξ.comp A₁)
        (normal d₀) (gridFrame.symm (e c))))| := by
  obtain ⟨minimumGain,mp,issue⟩ :=
    T.measured_center_floor k paid cp β rows normal atlas C atlasBound cap rowRate positive rn
  refine ⟨minimumGain,mp,?_⟩
  intro gain enough stage K hk
  obtain ⟨entry,useFloor⟩ := issue stage K hk
  refine ⟨entry,?_⟩
  intro site same small a par slope exp₀ wb d Δ fast Old Extra Address _ _ slots Θ _ law₀ E₀ _ _ _ moments ticket Q
    pencil₀ owner₀ point₀ drawField wave₀ word chart₀ frozenOf wave coeff mass k₀ live ξ strict V vp cap₀ read
    m₀ A₀ collar opens rooms p I₀ owner mask spot o b mesh a₀ q₀ B₀
  intro l ownerEq x hx mx y hy my center cut support hit z order N₀ room t row inverse tp
    ready bounded o₀ r inside contain pin inRoom A₁ K₁ cancel fw bw grid actual onto
    old τ limit w hw onRow test
  have normed : ‖ξ‖ ≤ cap := by
    refine le_trans (norm_sum_le word.support (fun b => coeff b •
      frozenOf (.inr k₀) b ((Q (ticket b).1).node (ticket b).2))) ?_
    calc
      _ ≤ ∑ v ∈ word.support, |coeff v|*V := by
        refine Finset.sum_le_sum fun v hv => ?_
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (read v hv) (abs_nonneg _)
      _ = (∑ v ∈ word.support, |coeff v|)*V := (Finset.sum_mul _ _ _).symm
      _ ≤ cap := (mul_le_mul_of_nonneg_right mass vp).trans cap₀
  rw [test] at strict
  exact useFloor site same small p owner mask spot o b mesh a₀ q₀ l x hx mx y hy my
    center cut support hit N₀ room t row inverse tp ready bounded o₀ r inside contain pin inRoom
    A₁ K₁ cancel fw bw grid actual onto old ξ normed τ limit w hw onRow
    ((mul_le_mul_of_nonneg_right enough (Real.rpow_nonneg site.positive.le _)).trans strict.le)
#print axioms selected_short_center
end ReferenceOutputRoom.SamplingTemplate
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
