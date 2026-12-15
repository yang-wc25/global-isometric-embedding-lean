import CriticalEmbedding.Feedback.FourthHaloTransport
import CriticalEmbedding.Feedback.FourthShortCenter

/-! Signed finite renewal on one actual global tensor. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open Installation Installation.NativeAccelerationJets Continuation Endpoint Correction.Phase1 CriticalEmbedding.Phase1
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance freshScheduleDualXNorm {n : ℕ} : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance freshScheduleDualXSpace {n : ℕ} : NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ) := inferInstance
private local instance freshScheduleChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance freshScheduleChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) := inferInstance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {v : ℝ // 0 < v}
local notation "IM" => 𝓘(ℝ,X)
local notation "Answer" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "B₀" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

local notation "Model" => CriticalEmbedding.E n
local notation "Whole" => SymmetricTensorSection (I:=IM) (M:=M)
/-- Intrinsic response state. Only smooth symmetric tensor fields are used:
each actual renewal is fed back into the same material cover, with every
owner cutoff read from the same globally defined field. -/
abbrev HaloState (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] :=
  {T : SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n)) (M:=M) //
    ∀ d : OpenPartialHomeomorph M (CriticalEmbedding.E n),
      d ∈ maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField d T.val) d.target}

def HaloState.diff (T R : HaloState n M) : HaloState n M := by
  let Q : Whole := ⟨fun x ↦ T.val.val x - R.val.val x, by
    intro x
    constructor
    intro a b
    exact congrArg₂ (fun t r : ℝ ↦ t-r) ((T.val.property x).eq a b) ((R.val.property x).eq a b)⟩
  refine ⟨Q,fun d hd ↦ ((T.property d hd).sub (R.property d hd)).congr ?_⟩
  intro z _
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  rfl

theorem HaloState.read_diff (T R : HaloState n M)
    (d : OpenPartialHomeomorph M Model) (z : Model) :
    chartTensorField d (T.diff R).val.val z =
      chartTensorField d T.val.val z - chartTensorField d R.val.val z := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  rfl

/-- Global tensor addition on one and the same atlas. -/
def HaloState.assemble {I : Type*} [Fintype I] (H : I → HaloState n M) : HaloState n M := by
  let Q : Whole := ⟨fun x ↦ ∑ i, (H i).val.val x,by
    intro x
    constructor
    intro u v
    simp only [LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ ((H i).val.property x).eq u v)⟩
  refine ⟨Q,fun d hd ↦ ((ContDiffOn.sum (s:=Finset.univ)
    (fun i _ ↦ (H i).property _ hd))).congr ?_⟩
  intro z _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (∑ i,(H i).val.val (d.symm z)) (inverseChartTangent d z u)
    (inverseChartTangent d z v) = _
  simp only [LinearMap.sum_apply,ContinuousLinearMap.sum_apply] <;> rfl

theorem HaloState.read_assemble {I : Type*} [Fintype I] (H : I → HaloState n M)
    (d : OpenPartialHomeomorph M X) (x : X) :
    chartTensorField d (HaloState.assemble H).val.val x =
      ∑ i, chartTensorField d (H i).val.val x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (∑ i,(H i).val.val (d.symm x)) (inverseChartTangent d x u)
    (inverseChartTangent d x v) = _
  simp only [LinearMap.sum_apply,ContinuousLinearMap.sum_apply] <;> rfl

variable {κ L : Type*} [DecidableEq κ] [Fintype L]
local notation "Site" => MixedPhysicalSite κ L n M
local notation "State" => HaloState n M
local notation "Slot" => X → ChartForm X
local notation "Scalars" => Fin n → Fin n → X → ℝ

def HaloState.native (site : Site) (T : State) (i : L) : Slot :=
  chartTensorField (site.chart i) T.val.val

theorem HaloState.native_smooth (site : Site) (T : State) (i : L) :
    ContDiffOn ℝ ∞ (HaloState.native site T i) (site.chart i).target :=
  T.property _ (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) _ _)


/-- No additional seed smoothness or initial high-derivative hypothesis:
apply to the full-order component of the actual two receipts, taking
the wider square-root aperture as observation scale. -/
theorem halo_original_input (site : Site) (U V Z : MixedPhysicalWeight κ n M)
    (gain : ℝ) (positive : 0 < gain) (w : Pos) (m depth p : ℕ)
    (enough : p ≤ depth + 1) :
    let T := mixedFourthZeroTensor site U V Z
    (∀ i z, z ∈ site.obs i → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet (quarticFeedbackSourceOrder m depth 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart i) T.val) 1) →
    ∃ seed : State, seed.val = T ∧
      freshCenterJet site.obs (w:ℝ) (m + (p+1)+1) (HaloState.native site seed) (gain*1) := by
  intro T paid
  have observed (i : L) (z : X) (hz : z ∈ site.obs i) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet (quarticFeedbackSourceOrder m depth 2) w O {z}
          (chartTensorField (site.chart i) T.val) gain := by
    obtain ⟨O,op,hit,normalized⟩ := paid i z hz
    have sub : ({z} : Set X) ⊆ O := singleton_subset_iff.mpr hit
    have raw := ForcingJet.scale op sub gain normalized
    rw [abs_of_pos positive,mul_one] at raw
    refine ⟨O,op,hit,raw.congr op sub ?_⟩
    intro y _
    change chartTensorField (site.chart i) T.val y =
      gain • (gain⁻¹ • chartTensorField (site.chart i) T.val y)
    rw [smul_smul,mul_inv_cancel₀ positive.ne',one_smul]
  have regular (d : OpenPartialHomeomorph M X) (hd : d ∈ maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (chartTensorField d T.val) d.target := by
    have track : ∀ i z, z ∈ site.obs i → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ContDiffOn ℝ ∞ ((1:ℝ) • chartTensorField (site.chart i) T.val) O := by
      intro i z hz
      obtain ⟨O,op,hit,ticket⟩ := observed i z hz
      exact ⟨O,op,hit,by simpa only [one_smul] using ticket.smooth⟩
    simpa only [one_smul] using mixed_fourth_zero_tensor_regular site U V Z 1 track d hd
  refine ⟨⟨T,regular⟩,rfl,?_⟩
  rw [mul_one]
  intro i z hz k hk
  obtain ⟨O,op,hit,ticket⟩ := observed i z hz
  have ok : k ≤ quarticFeedbackSourceOrder m depth 2 := by
    rw [(quarticFeedbackSourceOrder_values m depth).2.2]
    omega
  exact ticket.budget.2.2 k ok z (mem_singleton _)

/-- The price condition is checked **before** using the selected
density. Outside this domain, which is never used by an actual iterate,
a fallback is merely used to totalize a function on the state type. -/
theorem halo_short_schedule (κ₀ : Type*) [DecidableEq κ₀]
    (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ l, IsClosed (body l)) (inside : ∀ l, body l ⊆ (A.chart l).source)
    (cap r m p : ℕ) (extra C : ℝ) (cn : 0 ≤ C)
    (order : 1/8+3*blockExponent r+blockExponent r/32+extra <
      (p:ℝ)*fourthExitSlope r) :
    ∃ old : Pos, ∀ (site : MixedPhysicalSite κ₀ L n M), site.atlas = A → site.window = body →
    site.amplitude ≤ (old:ℝ) →
    let a := site.amplitude
    let e := blockExponent r
    let w : Pos := ⟨Real.sqrt (a^e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := Real.sqrt (a^(e+2*fourthExitSlope r))
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let read := HaloState.native site
    let price := freshCenterJet site.obs (w:ℝ)
    let J := m+(p+1)
    ∀ {I : Type*} [Fintype I] (owner : I → L) (center : I → X) (b : Pos),
    (w:ℝ) ≤ 24*(b:ℝ) →
    (∀ i, Metric.closedBall (center i) (64*(b:ℝ)) ⊆
      interior ((site.chart (owner i)).target ∩ ((site.chart (owner i)).symm ⁻¹' site.window (owner i)))) →
    (∀ x : M, (Finset.univ.filter (fun i : I =>
      x ∈ tsupport (materialPhysicalBump (site.chart (owner i)) (center i) b))).card ≤ cap) →
    ∀ (B : ℝ), 0 ≤ B →
    let bill := gain*B
    let active := fun y : State ↦ price 1 (read y) (2*bill)
    let χ := fun i => materialPhysicalBump (site.chart (owner i)) (center i) (freshObserverWidth b)
    ∀ (seed : State) (room : ∀ y : State, active y → I → State)
      (F : ∀ y : State, active y → I → Scalars) (O : I → Set X),
      price (J+1) (read seed) bill →
      (∀ i, IsOpen (O i) ∧ O i ⊆ (site.chart (owner i)).target ∧
        Metric.closedBall (center i) (12*(b:ℝ)) ⊆ O i) →
      (∀ y hy i x, x ∉ tsupport (χ i) → (room y hy i).val.val x = 0) →
      (∀ y hy i z, z ∈ (site.chart (owner i)).target → ∀ u v,
        read (room y hy i) (owner i) z (B₀ u) (B₀ v) =
          materialChartPart (site.chart (owner i)) (χ i) z * F y hy i u v z) →
      (∀ k ≤ J, ∀ y hy, price (k+1) (read y) (2*bill) → ∀ i u v,
        ForcingJet k w (O i) (O i) (F y hy i u v) (C*(d/w)*(2*bill))) →
      (∀ k ≤ J, ∀ y hy z hz,
        price (k+1) (read y) (2*bill) → price (k+1) (read z) (2*bill) →
        ∀ c ≥ 0, price (k+1) (read y - read z) c → ∀ i u v,
          ForcingJet k w (O i) (O i) (F y hy i u v - F z hz i u v) (C*(d/w)*c)) →
      ∃ (y : State) (hy : active y), price (m+1) (read y) (2*bill) ∧
        ∀ (i : L) (δ : Pos), (δ:ℝ) ≤ (w:ℝ) → ∀ (ground sample : Slot) (cost : ℝ),
          let E₁ := read seed i - read y i + (ground - sample)
          ContDiffOn ℝ ∞ E₁ (site.chart i).target →
          ForcingJet m δ (site.chart i).target (site.obs i)
            (ground + read (HaloState.assemble (room y hy)) i - sample) cost →
          ForcingJet m δ (site.chart i).target (site.obs i) E₁ (a^(1/8+extra)*B+cost) := by
  obtain ⟨K,kp,release⟩ := halo_every_grade κ₀ A body closed inside cap (m+(p+1))
  obtain ⟨old,run⟩ := fourth_short_residual (n:=n) (L:=L) (Y:=State)
    (V:=ChartForm X) r m p extra (K*C) (mul_nonneg kp.le cn) order
  refine ⟨old,?_⟩
  intro site eqA eqBody below a e w d gain read price J I iI owner center b ratio source paid B bn
    bill active χ seed room F O initial buffer vanished slots direct lip
  have target (i : L) : site.obs i ⊆ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) _ _
  have pos : 0 < a := site.positive
  have bp : 0 ≤ bill := by unfold bill gain; positivity
  have wp : (w:ℝ) ≤ 1 := (Real.sqrt_le_sqrt
    (Real.rpow_le_one pos.le site.small (blockExponent_pos r).le)).trans_eq Real.sqrt_one
  have centerPrice (i : I) := halo_purchased_support site (owner i) (center i) b (source i)
  have active_of {y : State} {k : ℕ} (py : price (k+1) (read y) (2*bill)) : active y :=
    fun i x hx l hl ↦ py i x hx l (by omega)
  let solve := fun y : State ↦ if hy : active y then HaloState.assemble (room y hy) else seed
  let gap := fun y : State ↦ read (solve y)
  let renew := fun y : State ↦ seed.diff (solve y)
  have same (y : State) (hy : active y) : solve y = HaloState.assemble (room y hy) := dif_pos hy
  have registered (y : State) (i : L) :
      read (renew y) i = read seed i - gap y i := by
    funext x
    exact HaloState.read_diff seed (solve y) (site.chart i) x
  have smooth (y : State) (i : L) (x : X) (hx : x ∈ site.obs i) :
      ContDiffAt ℝ ∞ (read y i) x :=
    (HaloState.native_smooth site y i).contDiffAt ((site.chart i).open_target.mem_nhds (target i hx))
  have pay (k : ℕ) (hk : k ≤ J) (H : I → State) (raw : I → Scalars) (cost : ℝ) (cp : 0 ≤ cost)
      (zero : ∀ i x, x ∉ tsupport (χ i) → (H i).val.val x = 0)
      (compat : ∀ i z, z ∈ (site.chart (owner i)).target → ∀ u v,
        read (H i) (owner i) z (B₀ u) (B₀ v) =
          materialChartPart (site.chart (owner i)) (χ i) z * raw i u v z)
      (jets : ∀ i u v, ForcingJet k w (O i) (O i) (raw i u v) (C*(d/w)*cost)) :
      price k (read (HaloState.assemble H)) ((K*C)*(d/w)*cost) := by
    have sum := release k hk site eqA eqBody owner center b (fun i ↦ (centerPrice i).1) paid
      w wp ratio (fun i ↦ (H i).val) (C*(d/w)*cost)
      (mul_nonneg (mul_nonneg cn (div_nonneg (Real.sqrt_nonneg _) w.property.le)) cp)
      (fun i ↦ (centerPrice i).2) zero (fun i o ↦ HaloState.native_smooth site (H i) o)
      (fun i ↦ ⟨O i,(buffer i).1,(buffer i).2.1,(buffer i).2.2,fun u v ↦
        ⟨raw i u v,fun z hz ↦ compat i z hz u v,jets i u v⟩⟩)
    intro i x hx l hl
    have eq : read (HaloState.assemble H) i =
        (fun y ↦ ∑ r,chartTensorField (site.chart i) (H r).val.val y) := by
      funext y
      exact HaloState.read_assemble H (site.chart i) y
    rw [eq]
    exact ((sum i).2 l hl x hx).trans_eq (by ring)
  have one (k : ℕ) (hk : k ≤ J) (y : State) (py : price (k+1) (read y) (2*bill)) :
      price k (gap y) ((K*C)*(d/w)*(2*bill)) := by
    have hy := active_of py
    unfold gap
    rw [same y hy]
    exact pay k hk (room y hy) (F y hy) (2*bill) (mul_nonneg (by norm_num) bp) (vanished y hy) (slots y hy)
      (direct k hk y hy py)
  have two (k : ℕ) (hk : k ≤ J) (y z : State)
      (py : price (k+1) (read y) (2*bill)) (pz : price (k+1) (read z) (2*bill))
      (c : ℝ) (cp : 0 ≤ c) (diff : price (k+1) (read y - read z) c) :
      price k (gap y - gap z) ((K*C)*(d/w)*c) := by
    have hy := active_of py
    have hz := active_of pz
    let H := fun i ↦ (room y hy i).diff (room z hz i)
    let raw := fun i u v ↦ F y hy i u v - F z hz i u v
    have decomp : gap y - gap z = read (HaloState.assemble H) := by
      unfold gap
      rw [same y hy,same z hz]
      funext i x
      change chartTensorField (site.chart i) (HaloState.assemble (room y hy)).val.val x -
        chartTensorField (site.chart i) (HaloState.assemble (room z hz)).val.val x =
        chartTensorField (site.chart i) (HaloState.assemble H).val.val x
      rw [HaloState.read_assemble,HaloState.read_assemble,HaloState.read_assemble]
      simp only [H,HaloState.read_diff,Finset.sum_sub_distrib]
    rw [decomp]
    apply pay k hk H raw c cp
    · intro i x out
      change (room y hy i).val.val x - (room z hz i).val.val x = 0
      rw [vanished y hy i x out,vanished z hz i x out]
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      exact sub_zero (0:ℝ)
    · intro i p hp u v
      change read (room y hy i) (owner i) p (B₀ u) (B₀ v) -
        read (room z hz i) (owner i) p (B₀ u) (B₀ v) = _
      rw [slots y hy i p hp,slots z hz i p hp]
      change _ = _ * (F y hy i u v p - F z hz i u v p)
      exact (mul_sub _ _ _).symm
    exact lip k hk y hy z hz py pz c cp diff
  obtain ⟨ticket,last⟩ := run a ⟨pos,below⟩ B bn site.obs seed read gap renew
    (smooth seed) (fun y ↦ smooth (solve y))
    (fun y i _ _ ↦ Filter.EventuallyEq.of_eq (registered y i)) initial one two
  let y := renew^[p+1] seed
  have paidY : price (m+1) (read y) (2*bill) := ticket
  have real := active_of paidY
  refine ⟨y,real,paidY,?_⟩
  intro i δ le ground sample cost E₁ reg measured
  apply last i (site.chart i).target δ le ground sample cost (site.chart i).open_target (target i) reg
  change ForcingJet m δ (site.chart i).target (site.obs i) (ground + gap y i - sample) cost
  unfold gap
  rwa [same y real]

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
