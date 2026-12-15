import CriticalEmbedding.Feedback.FreshBandCover
import CriticalEmbedding.Feedback.SlowSynthesis
import CriticalEmbedding.Feedback.SlowRepresentatives
import CriticalEmbedding.Feedback.GroundCarrier

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)

def broadHarmonicCost (J : ℕ) (freq : ℝ) :=
  let power := (max 1 (2*freq))^J
  let carrier := ‖Complex.ofRealCLM‖*power + (2:ℝ)^J*power*‖Complex.I‖
  (2:ℝ)^J*(‖Complex.reCLM‖ + ‖Complex.imCLM‖)*carrier

theorem broadHarmonicCost_nonneg (J : ℕ) (freq : ℝ) : 0 ≤ broadHarmonicCost J freq := by
  dsimp [broadHarmonicCost]
  positivity

/-- Recover the actual pair without dropping the double phase. The
weight on the resulting position is the *squared* registered width;
the same factor appears in the denominator of its clock. -/
theorem broad_owner_pair {J : ℕ} (d₀ : Pos₀) (small : (d₀:ℝ) ≤ 1)
    {O : Set X₀} (op : IsOpen O) (c : X₀) (ξ : StrongDual ℝ X₀)
    {freq speed : ℝ} (hf : ‖ξ‖ ≤ freq)
    (re im U V : X₀ → Y₀)
    (r : ForcingJet J d₀ O O re ((d₀:ℝ)^2*speed))
    (s : ForcingJet J d₀ O O im ((d₀:ℝ)^2*speed)) :
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    let δ₀ : Pos₀ := ⟨(d₀:ℝ)^2,sq_pos_of_pos d₀.property⟩
    (∀ x ∈ O, U x = (carrier x).re • re x + (-(carrier x).im) • im x ∧
      V x = (carrier x).im • re x + (carrier x).re • im x) →
    ForcingJet J δ₀ O O U ((d₀:ℝ)^2*(broadHarmonicCost J freq*speed)) ∧
    ForcingJet J δ₀ O O V ((d₀:ℝ)^2*(broadHarmonicCost J freq*speed)) := by
  intro φ wave carrier δ₀ pair
  have dp := d₀.property
  have fine : (δ₀:ℝ) ≤ d₀ := by
    change (d₀:ℝ)^2 ≤ (d₀:ℝ)
    nlinarith
  have narrow {f : X₀ → Y₀} (jet : ForcingJet J d₀ O O f ((d₀:ℝ)^2*speed)) :
      ForcingJet J δ₀ O O f ((d₀:ℝ)^2*speed) := by
    simpa only [max_eq_left ((div_le_one d₀.property).2 fine),one_pow,one_mul] using
      jet.change_width (v:=δ₀) (le_refl J) (Subset.refl O) (Subset.refl O)
  have clk : ((2:ℤ):ℝ)*(δ₀:ℝ) = 2*wave () := by norm_num [δ₀,wave]
  have smooth : ContDiffOn ℝ ∞ (φ ()) O :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have jet := ForcingJet.harmonic_affine_carrier () 2 (by norm_num) φ wave J δ₀ clk ξ c
    (Z:=O) smooth (fun _ _ => Filter.EventuallyEq.rfl)
  let b := (max 1 (2*freq))^J
  let H := ‖Complex.ofRealCLM‖*b + (2:ℝ)^J*b*‖Complex.I‖
  have paid : ForcingJet J δ₀ O O carrier H := by
    apply jet.increase
    have p : (max 1 ‖(2:ℝ) • ξ‖)^J ≤ b := by
      unfold b
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact pow_le_pow_left₀ (by positivity)
        (max_le_max le_rfl (mul_le_mul_of_nonneg_left hf (by norm_num))) J
    exact add_le_add (mul_le_mul_of_nonneg_left p (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by positivity)) (norm_nonneg _))
  have cosJet := ForcingJet.linear op Subset.rfl Complex.reCLM paid
  have sinJet := ForcingJet.linear op Subset.rfl Complex.imCLM paid
  constructor
  · have Q := ForcingJet.sub op Subset.rfl
      (ForcingJet.product op Subset.rfl cosJet (narrow r))
      (ForcingJet.product op Subset.rfl sinJet (narrow s))
    refine ForcingJet.congr op Subset.rfl (Q.increase (le_of_eq ?_)) ?_
    · dsimp only [H,b,broadHarmonicCost]; ring
    intro x hx
    change U x = (carrier x).re • re x - (carrier x).im • im x
    rw [(pair x hx).1,neg_smul,sub_eq_add_neg]
  · have Q := ForcingJet.add op Subset.rfl
      (ForcingJet.product op Subset.rfl sinJet (narrow r))
      (ForcingJet.product op Subset.rfl cosJet (narrow s))
    refine ForcingJet.congr op Subset.rfl (Q.increase (le_of_eq ?_)) ?_
    · dsimp only [H,b,broadHarmonicCost]; ring
    intro x hx
    exact (pair x hx).2

/-- The positional speed of a mark bought in the owner chart also
pays the very same mark in all observation charts. Inactive rows cost
zero, and the per-atom multiplier is kept separate from the inter-band
geometric scaling. -/
theorem broad_observed_pair (site : Site₀) (i : idx)
    (layer : PhysicalBand n M) (pt : Fin layer.count) (g : ℕ)
    (d₀ : Pos₀) (small : (d₀:ℝ) ≤ 1) (thin : site.δ ≤ (d₀:ℝ)^2)
    {O : Set X₀} (op : IsOpen O) (c : X₀) (ξ : StrongDual ℝ X₀)
    {freq speed : ℝ} (hf : ‖ξ‖ ≤ freq)
    (re im : X₀ → Y₀)
    (r : ForcingJet (g+1) d₀ O O re ((d₀:ℝ)^2*speed))
    (s : ForcingJet (g+1) d₀ O O im ((d₀:ℝ)^2*speed))
    (mass : ℝ) (body : Set M)
    (win : body ⊆ site.window i)
    (whereAt : ∀ p ∈ body,site.chart i p ∈ O)
    (rr : tsupport (layer.primary.realPosition pt) ⊆ body)
    (ii : tsupport (layer.primary.imagPosition pt) ⊆ body) :
    let e := site.chart i
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    (∀ x ∈ O,
      layer.primary.realPosition pt (e.symm x) =
        Real.sqrt mass • ((carrier x).re • re x + (-(carrier x).im) • im x) ∧
      layer.primary.imagPosition pt (e.symm x) =
        Real.sqrt mass • ((carrier x).im • re x + (carrier x).re • im x)) →
    let cost := packetTransitionPrice (site.transition (g-2)) g *
      (Real.sqrt mass * (broadHarmonicCost (g+1) freq * speed))
    ∀ b z, z ∈ site.obs b →
      let fee := if (site.chart b).symm z ∈ body then cost else 0
      NativePacketBound (site.chart b) z g site.δ (layer.primary.realPosition pt) fee ∧
      NativePacketBound (site.chart b) z g site.δ (layer.primary.imagPosition pt) fee := by
  classical
  intro e φ wave carrier placed cost
  let U := fun x => (carrier x).re • re x + (-(carrier x).im) • im x
  let V := fun x => (carrier x).im • re x + (carrier x).re • im x
  obtain ⟨left,right⟩ := broad_owner_pair d₀ small op c ξ hf re im U V r s
    (fun _ _ => ⟨rfl,rfl⟩)
  let δ₀ : Pos₀ := ⟨(d₀:ℝ)^2,sq_pos_of_pos d₀.property⟩
  have dp := d₀.property
  have tiny : (δ₀:ℝ) ≤ 1 := pow_le_one₀ dp.le small
  have pay (f : M → Y₀) (smooth : ContMDiff 𝓘(ℝ,X₀) 𝓘(ℝ,Y₀) ∞ f)
      (carried : tsupport f ⊆ body)
      (T : X₀ → Y₀)
      (repr : ∀ x ∈ O, f (e.symm x) = Real.sqrt mass • T x)
      (raw : ForcingJet (g+1) δ₀ O O T
        ((d₀:ℝ)^2*(broadHarmonicCost (g+1) freq*speed))) :
      ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z g site.δ f
          (if (site.chart b).symm z ∈ body then cost else 0) := by
    let amt := Real.sqrt mass * (broadHarmonicCost (g+1) freq*speed)
    have n : 0 ≤ amt := by
      apply le_of_mul_le_mul_left _ δ₀.property
      rw [mul_zero,show (δ₀:ℝ)*amt =
        Real.sqrt mass*((d₀:ℝ)^2*(broadHarmonicCost (g+1) freq*speed)) by
          dsimp only [amt,δ₀]; ring]
      exact mul_nonneg (Real.sqrt_nonneg _) raw.budget.2.1
    have jet : ForcingJet (g+1) δ₀ O O (f ∘ (e.symm : X₀ → M)) ((δ₀:ℝ)*amt) := by
      have gain := ForcingJet.scale op Subset.rfl (Real.sqrt mass) raw
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at gain
      refine ForcingJet.congr op Subset.rfl (gain.increase (le_of_eq ?_)) ?_
      · dsimp only [amt,δ₀];ring
      exact fun x hx => repr x hx
    have bank := site.harmonic_observed_native i smooth (carried.trans win)
      tiny jet (fun b z _ mem => whereAt _ (carried mem))
    intro b z hz
    have bound := bank b z hz
    have one : site.δ/(δ₀:ℝ) ≤ 1 := (div_le_one δ₀.property).mpr thin
    have eq : (max 1 (site.δ/(δ₀:ℝ)))^g * ((δ₀:ℝ)*amt/(δ₀:ℝ)) = amt := by
      rw [max_eq_left one,one_pow,one_mul,mul_div_cancel_left₀ _ δ₀.property.ne']
    dsimp only at bound
    rw [eq] at bound
    change NativePacketBound _ _ _ _ _ (if (site.chart b).symm z ∈ tsupport f then cost else 0) at bound
    have nonneg : 0 ≤ cost := by
      have T := (site.atlas.integerPacketTransitionCost_spec site.window site.closed
        site.inside (g-2)).1
      have nn : 0 ≤ packetTransitionPrice (site.transition (g-2)) g := by
        have T₀ : 0 ≤ site.transition (g-2) := zero_le_one.trans T
        unfold packetTransitionPrice; positivity
      exact mul_nonneg nn n
    have bigger : (if (site.chart b).symm z ∈ tsupport f then cost else 0) ≤
        (if (site.chart b).symm z ∈ body then cost else 0) := by
      split_ifs with a b
      · exact le_rfl
      · exact (b (carried a)).elim
      · exact nonneg
      · exact le_rfl
    exact ⟨bound.1.trans bigger,fun j hj => (bound.2 j hj).trans bigger⟩
  intro b z hz _
  exact ⟨pay _ (layer.primary.realSmooth pt) rr U (fun x hx => (placed x hx).1) left b z hz,
    pay _ (layer.primary.imagSmooth pt) ii V (fun x hx => (placed x hx).2) right b z hz⟩

#print axioms broad_owner_pair
#print axioms broad_observed_pair
end CriticalEmbedding.Feedback.PhysicalBand
