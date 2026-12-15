import CriticalEmbedding.Feedback.FreshCenterIteration

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {n m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

/-- Specialize the linear reader common to both true selected
densities. Its price argument is precisely that of
material_sheet_weight_jets after fixing its template and slot. The
partition is charged only once, already squared. Only its support
needs to be contained in the selected room. -/
theorem fresh_center_reader (w : Pos₀) (U : Set X₀) (op : IsOpen U) (mass R : ℝ)
    (a f : X₀ → ℝ) (ρ : X₀ → (ℝ × V →L[ℝ] ℝ))
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (support : tsupport a ⊆ U)
    (square : WeightedJetBound (m+1) w U (fun z => a z ^ 2) mass)
    (quote : ∀ (base budget : ℝ) (g : X₀ → V), ContDiffOn ℝ ∞ g U →
      WeightedJetBound (m+1) w U g budget →
      WeightedJetBound (m+1) w U (fun z => ρ z (base,g z))
        ((2:ℝ)^(m+1)*R*max ‖base‖ budget))
    (C budget : ℝ) (read : X₀ → V) (smooth : ContDiffOn ℝ ∞ read U)
    (price : WeightedJetBound (m+1) w U read budget)
    (actual : EqOn f (fun z => ρ z (C,read z)) U) :
    ForcingJet (m+1) w univ univ (fun z => a z ^ 2 * f z)
      ((2:ℝ)^(m+1)*mass*((2:ℝ)^(m+1)*R*max ‖C‖ budget)) := by
  have charge := quote C budget read smooth price
  have sq : ForcingJet (m+1) w U U (fun z => a z ^ 2) mass :=
    ⟨(sa.pow 2).contDiffOn,(sa.pow 2).contDiffOn.of_le (by simp),square⟩
  have density : ForcingJet (m+1) w U U f ((2:ℝ)^(m+1)*R*max ‖C‖ budget) := by
    refine ⟨sf.contDiffOn,sf.contDiffOn.of_le (by simp),charge.1,?_⟩
    intro k hk z hz
    have localEq : f =ᶠ[𝓝 z] (fun u => ρ u (C,read u)) := by
      filter_upwards [op.mem_nhds hz] with v hv
      exact actual hv
    rw [(localEq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact charge.2 k hk z hz
  have paid := ForcingJet.product op Subset.rfl sq density
  have reg : ContDiff ℝ ∞ (fun z => a z ^ 2 * f z) := (sa.pow 2).mul sf
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),paid.budget.2.1,?_⟩
  intro k hk z _
  by_cases hz : z ∈ U
  · exact paid.budget.2.2 k hk z hz
  have inactive : (fun z => a z ^ 2 * f z) =ᶠ[𝓝 z] (0 : X₀ → ℝ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@support z) hz)] with y hy
    change a y = 0 at hy
    simp [hy]
  rw [(inactive.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact paid.budget.2.1

variable {Θ Z : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
  [SecondCountableTopology Θ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)

/-- The joint load for the Picard step. Both readings use the identical
offset, square partition, angular law, buffer, and physical material.
The signed difference is evaluated before taking any square roots.
The size of the two inputs and their common offset do not occur on
the right-hand side. -/
theorem fresh_center_difference (w : Pos₀) (U : Set X₀) (op : IsOpen U) (mass R : ℝ)
    (a f g : X₀ → ℝ) (ρ : X₀ → (ℝ × V →L[ℝ] ℝ))
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (support : tsupport a ⊆ U)
    (square : WeightedJetBound (m+1) w U (fun z => a z ^ 2) mass)
    (quote : ∀ (base budget : ℝ) (t : X₀ → V), ContDiffOn ℝ ∞ t U →
      WeightedJetBound (m+1) w U t budget →
      WeightedJetBound (m+1) w U (fun z => ρ z (base,t z))
        ((2:ℝ)^(m+1)*R*max ‖base‖ budget))
    (C B cost : ℝ) (y z : X₀ → V)
    (sy : ContDiffOn ℝ ∞ y U) (sz : ContDiffOn ℝ ∞ z U)
    (py : WeightedJetBound (m+1) w U y B) (pz : WeightedJetBound (m+1) w U z B)
    (delta : WeightedJetBound (m+1) w U (y-z) cost)
    (left : EqOn f (fun u => ρ u (C,y u)) U)
    (right : EqOn g (fun u => ρ u (C,z u)) U)
    {c A b d : ℝ} (cp : 0 < c) (an : 0 ≤ A) (bp : 0 < b) (dn : 0 ≤ d)
    (O : Set X₀) (oo : IsOpen O)
    (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → Z) (pt : Continuous point)
    (L : X₀ →L[ℝ] Z) (E : Jₜ → ℝ) :
    let P := freshCenterRow E L point (d/b) d
    let Q := freshCenterRow E L point 0 0
    let law := (volume : Measure X₀).prod ν
    let Dressed := fun t : X₀ → ℝ => freshCenterDressed E b (fun u => a u ^ 2*t u)
    let diff := fun t p => freshCenterRow (Dressed t) L point (d/b) d p -
      freshCenterRow (Dressed t) L point 0 0 p
    let defect := fun t x => ∫ p, diff t p x ∂law
    let band := (2:ℝ)^m * A * Real.exp (1+1/(2*c)) * (∫ Y : X₀, Real.exp (-(c/2)*‖Y‖^2)) * ν.real univ
    let K := band * ((2:ℝ)^(m+1)*mass) * ((2:ℝ)^(m+1)*R)
    (∀ x ∈ O, ∀ q Y, ContDiffAt ℝ ∞ E (((d/b,q),x),Y) ∧ ContDiffAt ℝ ∞ E (((0,q),x),Y)) →
    (∀ p : X₀ × Θ, let fee := A * Real.exp (-c*‖p.1‖^2)
      ForcingJet m w O O (P p) fee ∧ ForcingJet m w O O (P p - Q p) (fee*(d/(w:ℝ)))) →
    ∀ x ∈ O, ∀ k ≤ m,
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (defect f-defect g) x‖ ≤ K*(d/(w:ℝ))*cost := by
  intro P Q law Dressed diff defect band K sm pay
  have exact₀ : EqOn (f-g) (fun u => ρ u (0,(y-z) u)) U := by
    intro u hu
    simp only [Pi.sub_apply,left hu,right hu]
    rw [←map_sub,show ((C,y u):ℝ × V) - (C,z u) = (0,y u-z u) by
      apply Prod.ext
      · exact sub_self C
      · rfl]
  have a₀ := fresh_center_reader w U op mass R a f ρ sa sf support square quote C B y sy py left
  have b₀ := fresh_center_reader w U op mass R a g ρ sa sg support square quote C B z sz pz right
  have δ := fresh_center_reader w U op mass R a (f-g) ρ sa (sf.sub sg) support square quote
    0 cost (y-z) (sy.sub sz) delta exact₀
  rw [norm_zero,max_eq_right delta.1] at δ
  have integrable₁ : ∀ x ∈ O, Integrable (fun p => diff f p x) law :=
    (fresh_center_dressed cp an bp dn O oo ν point pt L E _ a₀ sm pay).1
  have integrable₂ : ∀ x ∈ O, Integrable (fun p => diff g p x) law :=
    (fresh_center_dressed cp an bp dn O oo ν point pt L E _ b₀ sm pay).1
  intro x hx k hk
  have hit : (defect f - defect g) =ᶠ[𝓝 x] defect (f-g) := by
    filter_upwards [oo.mem_nhds hx] with v hv
    change (∫ p, diff f p v ∂law) - (∫ p, diff g p v ∂law) = ∫ p, diff (f-g) p v ∂law
    rw [← integral_sub (integrable₁ v hv) (integrable₂ v hv)]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    simp only [diff,Dressed,freshCenterRow,freshCenterDressed,Pi.sub_apply]
    ring
  rw [(hit.iteratedFDeriv ℝ k).eq_of_nhds]
  apply ((fresh_center_dressed cp an bp dn O oo ν point pt L E _ δ sm pay).2 x hx k hk).trans_eq
  unfold K band
  ring

#print axioms fresh_center_reader
#print axioms fresh_center_difference
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
