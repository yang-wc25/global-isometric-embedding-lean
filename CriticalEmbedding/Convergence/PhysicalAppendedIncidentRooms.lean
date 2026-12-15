import CriticalEmbedding.Convergence.PhysicalAppendedJointPalette
import CriticalEmbedding.Feedback.FourthOwners

/-! The fourth mask and both incident alphabets share one atlas.
Only the original owner masks must be in their observation charts.
The finite covering number is independent of both widths. -/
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
open Convergence.FourthPolarization Installation.FiniteInstallationFamily

/-- Choose this threshold before selecting any observation point,
address, or state. It enforces the physical mesh bound even when
the observation derivative scale and the old bump width differ. -/
theorem fourth_early_mesh (stage : ℕ) (wb : Pos) :
    ∃ h₀ : Pos, ∀ a : ℝ, 0 < a → a ≤ 1 → a ≤ h₀ →
    let e := blockExponent stage + 2*fourthExitSlope stage
    let d := Real.sqrt (a^e)
    ∀ β : ℝ≥0, a^e = d^2 ∧ 0 < d ∧ d^2 ≤ d ∧ d ≤ wb ∧
      d ≤ d*(2/(2*Real.sqrt (a^(β:ℝ)))) := by
  let e := blockExponent stage + 2*fourthExitSlope stage
  have pos : 0 < e := by
    unfold e
    linarith only [blockExponent_pos stage,(fourthExitSlope_spec stage).1]
  have wp : 0 < (wb:ℝ)^2 := pow_pos wb.property _
  refine ⟨⟨((wb:ℝ)^2)^e⁻¹,Real.rpow_pos_of_pos wp _⟩,?_⟩
  intro a ap h1 hsmall e₀ d β
  have one : a^e ≤ (1:ℝ) := Real.rpow_le_one ap.le h1 pos.le
  have tiny : a^e ≤ (wb:ℝ)^2 := by
    refine (Real.rpow_le_rpow ap.le hsmall pos.le).trans_eq ?_
    change (((wb:ℝ)^2)^e⁻¹)^e = _
    rw [←Real.rpow_mul wp.le,inv_mul_cancel₀ pos.ne',Real.rpow_one]
  have db : d ≤ (wb:ℝ) := (Real.sqrt_le_sqrt tiny).trans_eq (Real.sqrt_sq wb.property.le)
  have d1 : d ≤ 1 := (Real.sqrt_le_sqrt one).trans_eq Real.sqrt_one
  have dp : 0 < d := Real.sqrt_pos.2 (Real.rpow_pos_of_pos ap _)
  have beta := Real.rpow_le_one ap.le h1 β.property
  have bp := Real.rpow_pos_of_pos ap (β:ℝ)
  have gap : Real.sqrt (a^(β:ℝ)) ≤ 1 := (Real.sqrt_le_sqrt beta).trans_eq Real.sqrt_one
  refine ⟨(Real.sq_sqrt (Real.rpow_nonneg ap.le _)).symm,dp,?_,db,?_⟩
  · rw [sq]
    exact mul_le_of_le_one_right dp.le d1
  · exact le_mul_of_one_le_right dp.le ((one_le_div (show 0 < 2*Real.sqrt (a^(β:ℝ)) by positivity)).mpr
      (by linarith only [gap]))
#print axioms fourth_early_mesh

/-- The number of charged room indices is obtained from the original
bump overlap by an atlas-dependent finite ball net.  The diameter
estimate applies also to two distinct masks with the same owner. -/
theorem fourth_incident_rooms (atlas : BufferedScalarAtlas L n M)
    (stage : ℕ) (wb : Pos) :
    ∃ (threshold : Pos) (size : ℝ≥0) (tiles : ℕ),
    ∀ (site : Site), site.atlas = atlas → site.amplitude ≤ threshold →
    ∀ {m : ℕ} {A : Type*} {collar : PrefixChartCollars site.atlas m} {opens : A → Set M}
      {rooms : FundedPolarChartCover site.atlas collar opens} (p : FourthOwners rooms)
      {I₀ : Type*} [Fintype I₀] (owner : I₀ → L) (mask : I₀ → M → ℝ)
      (center : I₀ → X) (cap : ℕ),
    (∀ i, tsupport (mask i) ⊆ tsupport (materialPhysicalBump
      (site.chart (owner i)) (center i) wb)) →
    (∀ i, tsupport (mask i) ⊆ (site.chart (owner i)).symm '' site.obs (owner i)) →
    (∀ i, Metric.closedBall (center i) (4*(wb:ℝ)) ⊆ (site.chart (owner i)).target) →
    (∀ x : M, (Finset.univ.filter (fun i : I₀ => x ∈ tsupport
      (materialPhysicalBump (site.chart (owner i)) (center i) wb))).card ≤ cap) →
    let d := Real.sqrt (site.amplitude^(blockExponent stage + 2*fourthExitSlope stage))
    ∀ (β : ℝ≥0) (b : Pos), (b:ℝ) ≤ d →
    ∀ (o : L → X) (i : L) (k : Fin n → ℤ),
    let B := tsupport (physicalGridMask p.atlas site.center site.scale o b i k)
    let rad := d*(2/(2*Real.sqrt (site.amplitude^(β:ℝ))))
    (Finset.univ.filter (fun j : I₀ => ∃ x ∈ B, x ∈ tsupport (mask j))).card ≤
        Fintype.card L * tiles * cap ∧
    (∀ j l, owner j = owner l →
      ∀ x ∈ B, x ∈ tsupport (mask j) → ∀ y ∈ B, y ∈ tsupport (mask l) →
        dist (site.chart (owner j) x) (site.chart (owner l) y) ≤ (size:ℝ)*d) ∧
    (∀ j, ∀ x ∈ B, x ∈ tsupport (mask j) → ∀ y ∈ B, y ∈ tsupport (mask j) →
        dist (site.chart (owner j) x) (site.chart (owner j) y) ≤ (size:ℝ)*rad) := by
  obtain ⟨threshold,step⟩ := fourth_early_mesh stage wb
  obtain ⟨D₀,pos,lip⟩ := FourthOwners.native_diameter atlas
  let size : ℝ≥0 := ⟨D₀ * (2*(Real.sqrt (n:ℝ)+1)),by positivity⟩
  obtain ⟨tiles,cover⟩ := joint_mask_cap (n:=n) (L:=L) (M:=M) (size:ℝ)
  refine ⟨threshold,size,tiles,?_⟩
  intro site eq small
  subst atlas
  intro m A collar opens rooms p I₀ _ owner mask center cap masks spot within₀ overlap
    d β b mesh o i k B rad
  obtain ⟨_,_,_,small₀,growth⟩ := step site.amplitude site.positive site.small small β
  have diameter : ∀ j l, owner j = owner l →
      ∀ x ∈ B, x ∈ tsupport (mask j) → ∀ y ∈ B, y ∈ tsupport (mask l) →
        dist (site.chart (owner j) x) (site.chart (owner l) y) ≤ (size:ℝ)*d := by
    intro j l same x hx mx y hy my
    let regions := tsupport (mask j) ∪ tsupport (mask l)
    let beacon := fun (_ : Unit) (q : M) => if q ∈ regions then (1:ℝ) else 0
    have beacon_eq : tsupport (beacon ()) = regions := by
      have support : Function.support (beacon ()) = regions := by
        ext q
        by_cases live : q ∈ regions <;> simp [Function.mem_support,beacon,live]
      change closure (Function.support (beacon ())) = regions
      rw [support]
      exact ((isClosed_tsupport _).union (isClosed_tsupport _)).closure_eq
    have localize : ∀ u, tsupport (beacon u) ⊆
        (site.chart (owner j)).symm '' site.obs (owner j) := by
      rintro ⟨⟩
      rw [beacon_eq]
      refine union_subset (spot j) ?_
      rw [same]
      exact spot l
    have lit₁ : x ∈ tsupport (beacon ()) := by rw [beacon_eq]; exact Or.inl mx
    have lit₂ : y ∈ tsupport (beacon ()) := by rw [beacon_eq]; exact Or.inr my
    have h := FourthOwners.live_diameter site p o b i k D₀ pos (lip site.center site.scale)
      beacon (fun _ => owner j) localize () x hx lit₁ y hy lit₂
    rw [← same]
    refine h.trans ?_
    calc
      _ = (size:ℝ)*(b:ℝ) := by
        change D₀ * (2*materialGridRadius n b) = (D₀ * (2*(Real.sqrt (n:ℝ)+1))) * (b:ℝ)
        unfold materialGridRadius
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mesh size.property
  refine ⟨cover site.chart owner mask center wb cap B masks within₀ overlap ?_,diameter,?_⟩
  · exact fun j l same x hx mx y hy my =>
      (diameter j l same x hx mx y hy my).trans (mul_le_mul_of_nonneg_left small₀ size.property)
  · exact fun j x hx mx y hy my =>
      (diameter j j rfl x hx mx y hy my).trans (mul_le_mul_of_nonneg_left growth size.property)
#print axioms fourth_incident_rooms

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
