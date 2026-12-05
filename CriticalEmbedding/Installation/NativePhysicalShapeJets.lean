import CriticalEmbedding.Installation.NativeShapeJetAssembly

/-! Uniform physical finite-grade shape update for one ordinary circle. -/
noncomputable section
open Set
open scoped Topology ContDiff
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeShapeJetIdentity CriticalEmbedding.Installation.NativeShapeJetAssembly
open CriticalEmbedding.Installation.NativeCircleProfilePrice CriticalEmbedding.Installation.NativeCircleTiltJets
open CriticalEmbedding.Installation.NativeTangentialLeakageJets CriticalEmbedding.Installation.NativePolarDifferenceJets
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativePhysicalRadialJets
open CriticalEmbedding.Installation.NativeRadialTensorJets CriticalEmbedding.Installation.PolarGap

namespace CriticalEmbedding.Installation.NativePhysicalShapeJets
variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Hess" => D →L[ℝ] D →L[ℝ] V
private local instance hessGroup : NormedAddCommGroup Hess := inferInstance
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance

/-- Actual two-slope-width shape cost. The previous fitted row and its
measured old error are induction data. All costs for the new stage are
produced from the fixed phase and the physical derivative budgets. -/
theorem exists_physical_shape_jets (J : ℕ) (φ : D → ℝ) {S Ω : Set D} (hS : IsCompact S)
    (hΩ : IsOpen Ω) (hsΩ : S ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) (b R : ℝ) (hb : 0<b) (hR : 0≤R) :
    ∃ K > 0, ∃ δ > 0, ∀ (L : ℝ), 0<L → ∀ (c : D) (s r : {t : ℝ // 0<t}), (s:ℝ)≤1 → (s:ℝ)≤r →
    L*(s:ℝ)≤δ → ∀ (O : Set D), IsOpen O → ∀ (F : D → V) (a : D → ℝ) (e p : D → V) (M : D → Hess) (eOld : ℝ),
    let point := fun y : D => c+(s:ℝ) • y
    (∀ y ∈ O, point y ∈ S) → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ a Ω → ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω →
    (∀ y ∈ O, ∀ v, b*‖v‖ ≤ ‖fderiv ℝ F (point y) v‖) →
    (∀ j ≤ J+2, ∀ y ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F (point y)‖ ≤ R) →
    WeightedJetBound (J+2) r (point '' O) a R → WeightedJetBound (J+2) r (point '' O) e R →
    WeightedJetBound (J+2) r (point '' O) p R →
    (∀ j ≤ J+1, ∀ y ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) φ (point y)‖ ≤ R) →
    JetBudget J nativeScale O O M R → JetBudget J nativeScale O O (oldRowError F c s L M) eOld →
    let θ := nativePhase φ c s
    let Z := circlePosition (a ∘ point) θ (e ∘ point) (p ∘ point) 1
    let purchase := radialPurchase (a ∘ point) θ (e ∘ point) (p ∘ point)
    JetBudget J nativeScale O O (shapeError F Z c s L (M+purchase)) (K*(eOld+(s:ℝ)/r+L*(s:ℝ))) := by
  obtain ⟨kZ,hZ0,unit⟩ := exists_unit_circle_jets (N:=N) (J+2) φ hS hΩ hsΩ hφ R hR
  obtain ⟨kR,hR0,rad⟩ := exists_physical_radial_tensor_bound (N:=N) J φ hS hΩ hsΩ hφ R hR
  obtain ⟨kL,hL0,dL,hdL,leak⟩ := exists_physical_circle_leakage_jets (N:=N) J φ hS hΩ hsΩ hφ b R hb hR
  let T := R+kZ
  have hT : 0<T := add_pos_of_nonneg_of_pos hR hZ0
  obtain ⟨kP,hP0,dP,hdP,polar⟩ := exists_projection_polar_difference_jets (n:=n) (N:=N) J b T hb hT.le
  obtain ⟨kN,hN0,normal⟩ := exists_new_normal_jets (n:=n) (N:=N) J b T hb hT.le
  let δ := min dL (min dP (min 1 ((b/6)/(T+1))))
  have hd : 0<δ := lt_min hdL (lt_min hdP (lt_min zero_lt_one (by positivity)))
  let kM := R+(kZ+kR)
  have hM0 : 0 ≤ kM := by dsimp only [kM]; positivity
  let B := (2:ℝ)^J
  have hB : 0<B := by positivity
  let K := kL+B*kN+B*kN*kR+B*kP*kM+1
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨K,hK,δ,hd,?_⟩
  intro L hL c s r hs hsr hscale O hO F a e p M eOld point hw hF ha he hp hl bf ba be bp bφ bm bold θ Z purchase
  let μ := L*(s:ℝ)
  let t := (s:ℝ)/(r:ℝ)
  have ht : 0≤t := div_nonneg s.property.le r.property.le
  have ht1 : t≤1 := (div_le_one r.property).mpr hsr
  have hμ : 0≤μ := mul_nonneg hL.le s.property.le
  have hd' := le_min_iff.mp hscale
  have hdp' := le_min_iff.mp hd'.2
  have hμ' := le_min_iff.mp hdp'.2
  have hsmall := (le_div_iff₀ (show 0<T+1 by linarith)).mp hμ'.2
  have hμb : μ*T≤b/2 := by change μ*(T+1)≤b/6 at hsmall; nlinarith
  have hwΩ : MapsTo point O Ω := fun y hy => hsΩ (hw _ hy)
  have hpt : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have hθ : ContDiffOn ℝ ∞ θ O := (hφ.comp hpt.contDiffOn hwΩ).const_smul ((s:ℝ)⁻¹)
  obtain ⟨hZ,bZ⟩ := unit c s r hs hsr O hO a e p hw ha he hp ba be bp
  let A := fderiv ℝ F ∘ point
  let W := fderiv ℝ Z
  have hW : ContDiffOn ℝ ∞ W O := hZ.fderiv_of_isOpen hO (by simp)
  have bW : WeightedJetBound (J+1) nativeScale O W T := by
    refine ⟨hT.le,?_⟩
    intro j hj x hx
    have hh := bZ.2 (j+1) (by omega) x hx
    simp only [one_pow,one_mul] at hh ⊢
    rw [show W = fderiv ℝ Z from rfl,norm_iteratedFDeriv_fderiv]
    exact hh.trans (le_add_of_nonneg_left hR)
  obtain ⟨hA,_,bA,_⟩ := old_physical_budgets (J+1) F c s r hsr O Ω hΩ T hT.le hF hwΩ
    (fun j hj y hy => (bf j hj y hy).trans (le_add_of_nonneg_right hZ0.le))
  have bPolar := polar μ hμ hdp'.1 O hO A W hA hW hl bA bW
  have bNormal := normal μ hμ hμ'.1 hμb O hO A W hA hW hl (truncate_budget (Nat.le_succ J) bA) (truncate_budget (Nat.le_succ J) bW)
  have bLeak := leak L hL c s r hs hsr hd'.1 O hO F a e p hw hF ha he hp hl
    (fun j hj => bf j (by omega)) (truncate_budget (Nat.le_succ _) ba) (truncate_budget (Nat.le_succ _) be)
    (truncate_budget (Nat.le_succ _) bp)
  have br := rad 1 c s r hs hsr O O hO Set.Subset.rfl a e p hw (ha.of_le (by simp)) (he.of_le (by simp))
    (hp.of_le (by simp)) ba be bp bφ
  rw [abs_one,one_mul] at br
  have br' := br.le (mul_le_of_le_one_right hR0.le ht1)
  have bpurch := purchase_jets J O hO (a ∘ point) θ (e ∘ point) (p ∘ point) kZ kR hZ bZ br'
  have fit := JetBudget.add hO Set.Subset.rfl bm bpurch
  have z := combine_shape_costs J F (a ∘ point) θ (e ∘ point) (p ∘ point) M c s L hL O Ω hO hΩ
    hwΩ (hF.of_le (by simp)) ((ha.comp hpt.contDiffOn hwΩ).of_le (by simp)) (hθ.of_le (by simp))
    ((he.comp hpt.contDiffOn hwΩ).of_le (by simp)) ((hp.comp hpt.contDiffOn hwΩ).of_le (by simp))
    (kL*t) kN eOld (kR*t) (kP*μ) kM bLeak bNormal bold br bPolar fit
  apply z.le
  have hE := bold.2.1
  change kL*t+B*kN*eOld+B*kN*(kR*t)+B*(kP*μ)*kM ≤ K*(eOld+t+μ)
  apply sub_nonneg.mp
  dsimp only [K]
  ring_nf
  positivity

end CriticalEmbedding.Installation.NativePhysicalShapeJets
