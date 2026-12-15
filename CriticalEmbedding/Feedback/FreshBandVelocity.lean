import CriticalEmbedding.Feedback.FreshBandMotion
import CriticalEmbedding.Convergence.PhysicalPrimaryVelocityTables

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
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
open CriticalEmbedding.Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "IM₀" => 𝓘(ℝ,X₀)
local notation "Pos₀" => {t:ℝ//0<t}

/-- The actual retained pair has clock d², although the signed
recursion operates at the doubled wavelength (d₀)²=2d². -/
theorem broad_velocity_phase (d:Pos₀) (z:X₀) (ξ:StrongDual ℝ X₀) (x:X₀) :
    let d₀:=registeredPrimaryWidth d
    let φ:=fun _:Unit=>fun y=>ξ (y-z)
    let wave:=fun _:Unit=>(d₀:ℝ)^2
    materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave x =
      Complex.exp (((GaussianPrimary.phase ξ z x/(d:ℝ)^2:ℝ):ℂ)*Complex.I) := by
  intro d₀ φ wave
  let lab : Unit →₀ ℤ := Finsupp.single () 2
  have sup : lab.support = {()} := by simp [lab]
  have eq : ξ (x-z)/(d₀:ℝ)^2 + ξ (x-z)/(d₀:ℝ)^2=GaussianPrimary.phase ξ z x/(d:ℝ)^2:=by
    rw [←add_div,←two_mul,show (d₀:ℝ)^2=2*(d:ℝ)^2 from registeredPrimaryWidth_sq d]
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)
  change (∏ l ∈ lab.support, Complex.exp (Complex.I*((φ l x/wave l:ℝ):ℂ))^(lab l)) = _
  rw [sup,Finset.prod_singleton]
  simp only [lab,Finsupp.single_eq_same]
  change Complex.exp (Complex.I*((ξ (x-z)/(d₀:ℝ)^2:ℝ):ℂ))^((↑(2:ℕ)):ℤ) = _
  rw [zpow_natCast,sq,←Complex.exp_add,←mul_add,←Complex.ofReal_add,eq,mul_comm Complex.I]

/-- Strip the retained harmonic at the original affine letter. This is
a derivative bound for the real and imaginary velocity operators, not
just a native bound on the underlying U positions. -/
theorem broad_native_velocity {W:QuarticWeight n M} (i:Fin W.count)
    (key:Key₀) (tab:WeightCarrierTable W) (φ:Key₀→X₀→ℝ) («λ₀»:Key₀→ℝ)
    (sameKey:tab.phase i=materialIntegerPhase (Finsupp.single key 1) φ «λ₀»)
    (e:OpenPartialHomeomorph M X₀) (he:e∈IsManifold.maximalAtlas IM₀ ∞ M)
    (hI:ContMDiff IM₀ 𝓘(ℝ,Y₀) ∞ (W.imagField i))
    (N:ℕ) (d:Pos₀) (small:(d:ℝ)≤1) (wave:«λ₀» key=(d:ℝ)^2)
    (U Z:Set X₀) (openU:IsOpen U) (inside:Z⊆U) (target:U⊆e.target)
    (center:X₀) (ξ:StrongDual ℝ X₀) (P S:X₀→Y₀) (ρ C:ℝ)
    (letter:EqOn (φ key) (GaussianPrimary.phase ξ center) U) :
    let d₀:=registeredPrimaryWidth d
    let T:=materialIntegerPhase (Finsupp.single () (2:ℤ)) (fun _:Unit=>fun x=>ξ (x-center))
      (fun _:Unit=>(d₀:ℝ)^2)
    (∀x∈U,W.realField i (e.symm x)=ρ • ((T x).re • P x + (-(T x).im) • S x) ∧
      W.imagField i (e.symm x)=ρ • ((T x).im • P x + (T x).re • S x)) →
    ForcingJet (N+1) d₀ U Z P ((d₀:ℝ)^2*C) →
    ForcingJet (N+1) d₀ U Z S ((d₀:ℝ)^2*C) →
    let fee:=|ρ| * (2*C)*(1+(2:ℝ)^N*‖ξ‖)
    ForcingJet N d U Z (fun y↦(fullIntegerVelocityOperators tab e y (some i)).1) fee ∧
    ForcingJet N d U Z (fun y↦(fullIntegerVelocityOperators tab e y (some i)).2) fee := by
  classical
  intro d₀ T placed re im fee
  have dclock:(d₀:ℝ)^2=2*(d:ℝ)^2:=registeredPrimaryWidth_sq d
  have fine:(d:ℝ)≤(d₀:ℝ):=by nlinarith only [dclock,d₀.property,sq_nonneg (d:ℝ)]
  have cn : 0≤2*C:=by
    have raw:=re.budget.2.1
    have hC:=nonneg_of_mul_nonneg_right raw (sq_pos_of_pos d₀.property)
    positivity
  have shift (f:X₀→Y₀) (paid:ForcingJet (N+1) d₀ U Z f ((d₀:ℝ)^2*C)) :
      ForcingJet (N+1) d U Z f ((d:ℝ)^2*(2*C)):=by
    have cmp:=paid.change_width (v:=d) (le_refl _) Subset.rfl Subset.rfl
    rw [max_eq_left ((div_le_one d₀.property).mpr fine),one_pow,one_mul,dclock,
      show (2:ℝ)*(d:ℝ)^2*C=(d:ℝ)^2*(2*C) by ring] at cmp
    exact cmp
  let m : Key₀ →₀ ℤ := Finsupp.single key 1
  let w:=(d:ℝ)^2
  have hw:0<w:=sq_pos_of_pos d.property
  have support:m.support={key}:=by simp [m]
  have mem (l:Key₀) (hl:l∈m.support) : l=key:=by simpa only [support,Finset.mem_singleton] using hl
  have phaseJet:=primary_affine_phase_jet N d U Z openU inside (φ key) ξ center letter
  have rp:=ForcingJet.scale openU inside ρ (shift P re)
  have ip:=ForcingJet.scale openU inside ρ (shift S im)
  have env := ForcingEnvelopePrices.of_slow_jets openU inside hw rp ip
  have carrier (y : X₀) (hy : y ∈ U) :
      tab.phase i y = Complex.exp (((GaussianPrimary.phase ξ center y / (d:ℝ)^2 : ℝ) : ℂ)*Complex.I) := by
    rw [sameKey]
    change (∏ l ∈ m.support, Complex.exp (Complex.I*((φ l y/«λ₀» l:ℝ):ℂ))^(m l)) = _
    simp only [support,Finset.prod_singleton,m,Finsupp.single_eq_same,zpow_one,wave,letter hy,mul_comm Complex.I]
  have both := fullIntegerVelocityOperators_of_envelope tab e he i hI m φ «λ₀» w hw sameKey
    (fun l hl ↦ by rw [mem l hl,wave])
    N d U Z openU inside target (ρ • P) (ρ • S) (fun _ ↦ ‖ξ‖) _ _ env
    (fun l hl ↦ by rw [mem l hl]; exact phaseJet.1)
    (fun l hl ↦ by rw [mem l hl]; exact phaseJet.2) (by
      intro y hy c
      filter_upwards [openU.mem_nhds hy] with x hx
      have eq:T x=tab.phase i x:=(broad_velocity_phase d center ξ x).trans (carrier x hx).symm
      rw [(placed x hx).1,(placed x hx).2,eq]
      change ((ρ*((tab.phase i x).re*(P x c)+ -(tab.phase i x).im*(S x c)):ℝ):ℂ)+
        Complex.I*((ρ*((tab.phase i x).im*(P x c)+(tab.phase i x).re*(S x c)):ℝ):ℂ)=
        tab.phase i x*(((ρ*P x c:ℝ):ℂ)+Complex.I*((ρ*S x c:ℝ):ℂ))
      apply Complex.ext <;> simp <;> ring)
  have freq : (∑ l ∈ m.support, |(m l:ℝ)*(w/«λ₀» l)| * ‖ξ‖) = ‖ξ‖ := by
    simp [support,m,wave,w,d.property.ne']
  have bound : (d:ℝ)⁻¹*(|ρ| * ((d:ℝ)^2*(2*C))) +
      (2:ℝ)^N*(∑ l ∈ m.support, |(m l:ℝ)*(w/«λ₀» l)| * ‖ξ‖)*(w⁻¹*(|ρ| * ((d:ℝ)^2*(2*C)))) ≤ fee := by
    rw [freq]
    have ec : w⁻¹*(|ρ| * ((d:ℝ)^2*(2*C))) = |ρ| * (2*C) := by dsimp [w]; field_simp [d.property.ne'] <;> ring
    have dc : (d:ℝ)⁻¹*(|ρ| * ((d:ℝ)^2*(2*C))) = (d:ℝ)*(|ρ| * (2*C)) := by field_simp [d.property.ne'] <;> ring
    rw [dc,ec]
    have lo := mul_le_of_le_one_left (mul_nonneg (abs_nonneg ρ) cn) small
    dsimp only [fee]
    linarith
  exact ⟨both.1.increase bound,both.2.increase bound⟩
#print axioms broad_velocity_phase
#print axioms broad_native_velocity
end CriticalEmbedding.Feedback.PhysicalBand
end
