import CriticalEmbedding.Feedback.FreshRadialAffineReader
import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4750000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "M₀" => CriticalEmbedding.E k
local notation "ColX" => Fin n → MvPolynomial (Fin n) ℂ
open Metric

open scoped MatrixOrder Matrix.Norms.Elementwise ComplexConjugate NNReal
open PhysicalSiteSampling OrdinaryRecursionMaterial
namespace FreshRadialWindow
local notation "unitJet" => (⟨1,one_pos⟩ : Pos)
local notation "SX" => (X →L[ℝ] X)
local notation "JX" => (X × SX)
local notation "JY" => (JX →L[ℝ] Y)

open MvPolynomial

/-- Changing only the width of the SAME resolved list shrinks each
graded cell. No spectral inversion is carried out at the narrower width. -/
private theorem entry_shrink (vs : List ColX) {b d : ℝ} (dp : 0 ≤ d) (db : d ≤ b)
    (bp : 0 < b) {f : ColX} (hf : f ∈ normalizeHistory (d:ℂ) vs) :
    ∃ g ∈ normalizeHistory (b:ℂ) vs, ∃ t ∈ Icc (0:ℝ) 1, f = (t:ℂ) • g := by
  induction vs with
  | nil => simp [normalizeHistory] at hf
  | cons v tail ih =>
    rcases List.mem_cons.mp hf with eq | later
    · subst f
      refine ⟨(b:ℂ)^tail.length • v,by simp [normalizeHistory], (d/b)^tail.length,
        ⟨pow_nonneg (div_nonneg dp bp.le) _,
          pow_le_one₀ (div_nonneg dp bp.le) ((div_le_one bp).mpr db)⟩,?_⟩
      rw [smul_smul,Complex.ofReal_pow,←mul_pow,←Complex.ofReal_mul,div_mul_cancel₀ _ bp.ne']
    · obtain ⟨g,mem,t,ht,h⟩ := ih later
      exact ⟨g,List.mem_cons_of_mem _ mem,t,ht,h⟩

private theorem entry_jet {J : ℕ} {y : X} {H : Matrix (Fin n) (Fin n) ℂ}
    (vs : List ColX) {b d F : ℝ} (dp : 0 ≤ d) (db : d ≤ b) (bp : 0 < b)
    (price : PrimaryColumnJets J 1 H y b vs F) :
    ∀ f ∈ normalizeHistory (d:ℂ) vs, ∀ i,
      SpatialObserverJet J y (fun x => eval (fun l => (x l:ℂ)) (f i)) F := by
  intro f hf i
  obtain ⟨g,mem,t,ht,rfl⟩ := entry_shrink vs dp db bp hf
  have base := (price g mem i).1
  have eq : (fun x : X => eval (fun l => (x l:ℂ)) (((t:ℂ) • g) i)) =
      t • (fun x : X => eval (fun l => (x l:ℂ)) (g i)) := by
    funext x
    rw [Pi.smul_apply,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,Pi.smul_apply,Complex.real_smul]
  rw [eq]
  exact (base.scale isOpen_univ (subset_univ _) t).increase
    (mul_le_of_le_one_left base.budget.2.1 (by rw [abs_of_nonneg ht.1]; exact ht.2))
private theorem at_one (vs : List ColX) : normalizeHistory ((1:ℝ):ℂ) vs = vs := by
  induction vs with
  | nil => rfl
  | cons _ _ h => rw [normalizeHistory,h,Complex.ofReal_one,one_pow,one_smul]

private theorem envelope_fee (V : X ≃L[ℝ] X) (J grade l : ℕ)
    (B A C c : ℝ) (hb : 0 ≤ B) (ha : 0 ≤ A) (vc : ‖V.toContinuousLinearMap‖ ≤ C) (y : X) :
    physicalAnnulusPrice V J 0 grade l 1 1 B c A (primaryOffset 0 1 y) ≤
      (2^J * B * ((max 1 C)^J * (l*((max 1 (Real.sqrt (2*(1:ℝ))))^J *
        (A * (max 1 (Real.sqrt 2 * C))^grade))))) * Real.exp (-c*‖y‖^2) := by
  have hc := (norm_nonneg _).trans vc
  unfold physicalAnnulusPrice coframeGrowth
  simp only [primaryOffset,sub_zero,inv_one,one_smul,one_pow,one_mul]
  calc
    _ ≤ (2:ℝ)^J*(B*Real.exp (-c*‖y‖^2)) *
        ((max 1 C)^J * (l*((max 1 (Real.sqrt (2*(1:ℝ))))^J *
          (A * (max 1 (Real.sqrt 2*C))^grade)))) := by
            gcongr <;> first | exact vc | positivity
    _ = _ := by ring

/-- Prepaid profile of a row-wise normalized (not prematurely truncated)
history. The test kernel may be chosen *before* the actual column list,
provided the columns are paid at width w≥d in the same coframe. -/
theorem registered_input {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set Z) (ck : IsCompact K) (H : Z → Matrix (Fin n) (Fin n) ℂ)
    (hs : ∀ p∈K, (H p).transpose=H p) (hp : ∀ p∈K, (phaseImaginaryWeight (H p)).PosDef)
    (sh : ∀ i j, ContDiffOn ℝ ∞ (fun q => H q i j) K)
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (J s : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ rate > (0:ℝ), ∃ fee ≥ (0:ℝ), ∀ q, ∀ hq : q ∈ K,
      ∀ (w d : Pos), (d:ℝ) ≤ w → ∀ ρ ∈ Icc (0:ℝ) 1, ∀ (y : X) (vs : List ColX), vs.length=s+1 →
      let V := physicalCoframe (H q) (hs q hq) (hp q hq)
      let obs := primaryNormalized 1 (V 0) 1 (V y)
      PrimaryColumnJets J 1 (whitenedHessian (H q)) obs w vs (A*(1+‖obs‖)^(3*s+1)) →
      let AB := finitePrimaryCovectorAmplitudes (H q) (hs q hq) (hp q hq) (fun _ => 1) ρ d vs
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • (χ (ρ • x) • AB.1 x))
        (fee * Real.exp (-rate*‖y‖^2)) ∧
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • (χ (ρ • x) • AB.2 x))
        (fee * Real.exp (-rate*‖y‖^2)) := by
  obtain ⟨_,_,_,_,_,fore,_,_,paid⟩ := native_compact_coframe_prices K K (Subset.refl _) ck H
    (fun _ => 0) sh continuousOn_const hs hp
  let grade := 3*s+1
  obtain ⟨rate,hr,B,hB,moment⟩ := exists_compact_primaryCarrier_moments K ck H
    (fun _ => 0) (fun i j => (sh i j).continuousOn) continuousOn_const hs hp J grade
  obtain ⟨cut,hcut,gate⟩ := exists_observation_cut_prices χ supp reg J
  let P := (2:ℝ)^J * B * ((max 1 fore)^J * (((s+1:ℕ):ℝ)*((max 1 (Real.sqrt (2*(1:ℝ))))^J *
    (A * (max 1 (Real.sqrt 2 * fore))^grade))))
  let F₀ := max (channelBasisPrice n false) (channelBasisPrice n true)
  have C₀ (i : Bool) : 0 ≤ channelBasisPrice n i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hF : 0 ≤ F₀ := (C₀ false).trans (le_max_left ..)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨rate,hr,2^J*cut*(F₀*P),by positivity,?_⟩
  intro q hq w d hd ρ hρ y list len₀ V obs cols AB
  let vs := normalizeHistory ((d:ℝ):ℂ) list
  let f := pulledPrimary (H q) (hs q hq) (hp q hq) 0 0 1 vs
  let Y₀ := primaryOffset 0 1 y
  have price : ForcingJet J unitJet univ {y}
      (primaryCarrier (H q) 0 0 1) ((1:ℝ)^0*(B*Real.exp (-rate*‖Y₀‖^2))/(1+‖Y₀‖)^grade) := by
    have smooth : ContDiffOn ℝ ∞ (primaryCarrier (H q) 0 0 1) univ :=
      (primaryCarrier_smooth (H q) 0 0 1).contDiffOn
    refine ⟨smooth,smooth.of_le (by simp),by positivity,?_⟩
    intro a ha x hx
    obtain rfl := mem_singleton_iff.mp hx
    rw [pow_zero,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact moment q hq 0 _ 1 1 one_pos le_rfl one_pos (by norm_num) a ha
  have entries := pulledPrimary_annular_component (H q) (hs q hq) (hp q hq) 0 0 y
    unitJet unitJet unitJet le_rfl le_rfl J 0 grade 1 B rate A zero_le_one hB.le hA vs
    (by
      intro f' hf' i
      change f' ∈ normalizeHistory ((1:ℝ):ℂ) vs at hf'
      rw [at_one] at hf'
      exact entry_jet list d.property.le hd w.property cols f' hf' i) price
  have len : vs.length = s+1 := (normalizeHistory_length ..).trans len₀
  have per (i : Fin n) : ForcingJet J unitJet univ {y} (fun x => f x i)
      (P * Real.exp (-rate*‖y‖^2)) := by
    apply (entries i).increase
    rw [len]
    exact envelope_fee V J grade (s+1) B A fore rate hB.le hA (paid q hq).2.1 y
  have mask : ForcingJet J unitJet univ {y} (fun x => χ (ρ • x)) cut := by
    have g : ForcingJet J unitJet univ {y} (observationCut χ 0 1 ρ) cut :=
      (gate 0 y unitJet unitJet le_rfl ρ hρ).1
    have eq : observationCut χ 0 1 ρ = fun x : X => χ (ρ • x) := by
      funext x
      simp only [observationCut,primaryOffset,inv_one,sub_zero,one_smul]
    rwa [eq] at g
  have buy (i : Bool) (a : X → X)
      (eq : (fun x => GaussianPrimary.envelope x • a x) = (fun x => χ (ρ • x) • covectorChannel i f x))
      (m : channelBasisPrice n i ≤ F₀) :
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • a x)
        (2^J * cut * (F₀*P) * Real.exp (-rate*‖y‖^2)) := by
    have both := (covectorChannel_jet i f J unitJet univ isOpen_univ y (mem_univ _) _ per).increase
      (mul_le_mul_of_nonneg_right m (mul_nonneg hP (Real.exp_pos _).le))
    have purchase := ForcingJet.product isOpen_univ (subset_univ _) mask both
    refine ForcingJet.congr isOpen_univ (subset_univ _) (purchase.increase (le_of_eq ?_)) ?_
    · ring
    intro x _
    exact congrFun eq x
  have eq := envelope_input (H q) (hs q hq) (hp q hq) (fun _ => 1) ρ d list
  have raw (v u : X → X) (h : (fun x => GaussianPrimary.envelope x • v x) =
      (fun x => (1:ℝ) • u x)) : (fun x => GaussianPrimary.envelope x • (χ (ρ • x) • v x)) =
      (fun x => χ (ρ • x) • u x) := by
    funext x
    rw [smul_comm (GaussianPrimary.envelope x),show GaussianPrimary.envelope x • v x =
      u x from (congrFun h x).trans (one_smul _ _)]
  exact ⟨buy false (fun x => χ (ρ • x) • AB.1 x) (raw AB.1 _ eq.1) (le_max_left ..),
    buy true (fun x => χ (ρ • x) • AB.2 x) (raw AB.2 _ eq.2) (le_max_right ..)⟩

private theorem outside_registered {J : ℕ} {C : ℝ} {χ : X → ℝ} {y : X}
    (hc : 0 ≤ C) (out : y ∉ tsupport χ)
    (g : X → Y) (sg : ContDiff ℝ ∞ (χ • g)) :
    ForcingJet J unitJet univ {y} (fun u => GaussianPrimary.envelope u • (χ • g) u) C := by
  let a := fun u => GaussianPrimary.envelope u • (χ • g) u
  have smooth : ContDiff ℝ ∞ a := GaussianPrimary.envelope_smooth.smul sg
  have zero : a =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds out] with u hu
    change GaussianPrimary.envelope u • (χ u • g u) = 0
    rw [image_eq_zero_of_notMem_tsupport (show u ∉ tsupport χ from hu),zero_smul,smul_zero]
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),hc,?_⟩
  intro k _ u hu
  have e : u=y := mem_singleton_iff.mp hu
  subst u
  change (1:ℝ)^k * ‖iteratedFDeriv ℝ k a y‖ ≤ C
  rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact hc

/-- Reuse the center book verbatim at every positive width. There is no
new late compactness argument on the installed normal bundle. -/
theorem registered_profiles {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Type*} [Fintype τ] (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K : Set Z) (ck : IsCompact K) (H : Z → Matrix (Fin n) (Fin n) ℂ)
    (hs : ∀ p∈K, (H p).transpose=H p) (hp : ∀ p∈K, (phaseImaginaryWeight (H p)).PosDef)
    (sh : ∀ i a, ContDiffOn ℝ ∞ (fun q => H q i a) K)
    (χ : X → ℝ) (supp : HasCompactSupport χ) (reg : ContDiff ℝ ∞ χ)
    (η : X → ℝ) (suppη : HasCompactSupport η) (regη : ContDiff ℝ ∞ η)
    (J s : ℕ) (A M₁ D₁ : ℝ) (hA : 0 ≤ A) (hm : 0 ≤ M₁) :
    ∃ rate > (0:ℝ), ∃ fee : ℝ≥0, ∀ q, ∀ hq : q ∈ K,
      ∀ (w d : Pos), (d:ℝ) ≤ w → (w:ℝ) ≤ 1 → ∀ ρ ∈ Icc (0:ℝ) 1,
      ∀ (vs : List ColX), vs.length=s+1 →
      ∀ (μ : ℝ) (G : X → Y) (frame : X → M₀ →L[ℝ] Y) (strength : X → M₀ →L[ℝ] M₀)
        (Ω U : Set X), IsOpen Ω → U ⊆ Ω →
      (∀ a, ForcingJet J w Ω U (fun x => nativeAmbientRows basis j μ G frame strength x a) M₁) →
      (∀ a i, ForcingJet J w Ω U (fun x => (w:ℝ)^2 *
        (homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x
          (nativeAmbientRows basis j μ G frame strength x a) +
         tangentialReceiver μ G x a i)) M₁) →
      ∀ (ξ : StrongDual ℝ X), ‖ContinuousLinearMap.smulRightL ℝ X X ξ‖ ≤ D₁ →
      ∀ {cell : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (i : L) (z : X)
        (R : PositiveForwardMaterial cell i j μ G frame strength (H q) (hs q hq) (hp q hq)
          ξ vs χ η ρ z d), R.placed.body ⊆ U →
      let V := physicalCoframe (H q) (hs q hq) (hp q hq)
      (∀ x ∈ R.placed.body, let obs := primaryNormalized 1 (V z) d (V x)
          PrimaryColumnJets (J+1) 1 (whitenedHessian (H q)) obs w vs (A*(1+‖obs‖)^(3*s+1))) →
      ∀ y : X,
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • R.placed.realShape x)
        ((fee:ℝ)*Real.exp (-rate*‖y‖^2)) ∧
      ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • R.placed.imagShape x)
        ((fee:ℝ)*Real.exp (-rate*‖y‖^2)) := by
  obtain ⟨rate,rp,B,bp,raw⟩ := registered_input K ck H hs hp sh χ supp reg (J+1) s A hA
  obtain ⟨P,pp,buy⟩ := affine_read_early (k:=k) (J:=J) basis j hm
  obtain ⟨Q,qp,cutoff⟩ := exists_observation_cut_prices η suppη regη J
  let bill := (2:ℝ)^J * Q * (2^J * P * ((3+|D₁|)*B))
  have pos : 0 ≤ bill := by unfold bill; positivity
  refine ⟨rate,rp,⟨bill,pos⟩,?_⟩
  intro q hq w d hd hw ρ hr vs len μ G frame str Ω U op sub row value ξ freq cell i z R live V columns y
  let term := bill*Real.exp (-rate*‖y‖^2)
  have ht : 0 ≤ term := mul_nonneg pos (Real.exp_pos _).le
  by_cases visible : y ∈ tsupport R.placed.cutoff
  · have active : z + (d:ℝ) • y ∈ R.placed.body := by
      refine ⟨y,visible,?_⟩
      rw [R.center,R.width]
    have read := buy μ G frame str w Ω U op sub row value
    have price := columns _ active
    have position : primaryNormalized 1 (V z) d (V (z+(d:ℝ) • y)) =
        primaryNormalized 1 (V 0) 1 (V y) := by
      simp only [primaryNormalized,primaryOffset,map_add,map_smul,map_zero,add_sub_cancel_left,
        sub_zero,inv_one,one_smul,inv_smul_smul₀ d.property.ne']
    dsimp only at price
    rw [position] at price
    have paid := raw q hq w d hd ρ hr y vs len price
    let AB := finitePrimaryCovectorAmplitudes (H q) (hs q hq) (hp q hq) (fun _ => 1) ρ d vs
    let a := fun x : X => χ (ρ • x) • AB.1 x
    let b := fun x : X => χ (ρ • x) • AB.2 x
    have ab := finitePrimaryCovectorAmplitudes_contDiff (H q) (hs q hq) (hp q hq)
      (fun _ => 1) contDiff_const ρ d vs
    have m : ContDiff ℝ ∞ (fun x : X => χ (ρ • x)) := reg.comp (contDiff_id.const_smul ρ)
    have head := signed_read j μ G frame str ξ z d a b (m.smul ab.1) (m.smul ab.2)
    let O := (fun x : X => z + (d:ℝ) • x) ⁻¹' Ω
    have oo : IsOpen O := op.preimage (show Continuous (fun x : X => z + (d:ℝ) • x) by fun_prop)
    have cover : ({y} : Set X) ⊆ O := singleton_subset_iff.mpr (sub (live active))
    have gate : ForcingJet J unitJet O {y} R.placed.cutoff Q := by
      have h : ForcingJet J unitJet univ {y} (observationCut η 0 1 ρ) Q :=
        (cutoff 0 y unitJet unitJet le_rfl ρ hr).1
      rw [R.cutoff]
      have eq : observationCut η 0 1 ρ = fun x => η (ρ • x) := by
        funext x
        simp only [observationCut,primaryOffset,inv_one,sub_zero,one_smul]
      rw [eq] at h
      exact ⟨h.smooth.mono (subset_univ _),(h.smooth.mono (subset_univ _)).of_le (by simp),h.budget.2⟩
    let t := B*Real.exp (-rate*‖y‖^2)
    have slot (u v : X → X) (sgn : ℝ) (hsgn : |sgn| ≤ 1)
        (pu : ForcingJet (J+1) unitJet univ {y} (damp u) t)
        (pv : ForcingJet (J+1) unitJet univ {y} (damp v) t)
        (f : X → Y) (sf : ContDiff ℝ ∞ (R.placed.cutoff • f))
        (link : ∀ x : X, GaussianPrimary.envelope x • f x =
          affine_read j μ G frame str (z + (d:ℝ) • x) (signed_jet ξ sgn d (damp u) (damp v) x)) :
        ForcingJet J unitJet univ {y} (fun x => GaussianPrimary.envelope x • (R.placed.cutoff • f) x) term := by
      have priced := signed_width_price (R:=affine_read j μ G frame str) (ξ:=ξ) op sub read
        ⟨d.property.le,hd⟩ hw (live active) (freq.trans (le_abs_self _)) pu pv hsgn
      have covered := ForcingJet.product oo cover gate priced
      have localJet : ForcingJet J unitJet O {y}
          (fun x => GaussianPrimary.envelope x • (R.placed.cutoff • f) x) term := by
        refine ForcingJet.congr oo cover (covered.increase (le_of_eq ?_)) ?_
        · dsimp only [term,bill,t]
          ring
        intro x _
        change GaussianPrimary.envelope x • (R.placed.cutoff x • f x) = _
        rw [smul_comm,link]
        rfl
      have smooth := (GaussianPrimary.envelope_smooth.smul sf).contDiffOn (s:=univ)
      exact ⟨smooth,smooth.of_le (by simp),localJet.budget.2⟩
    constructor
    · apply slot a b (-1) (by norm_num) paid.1 paid.2 R.placed.cosine R.placed.smooth_shapes.1
      intro x
      rw [R.cosine]
      exact (head x).1
    · apply slot b a 1 (by norm_num) paid.2 paid.1 R.placed.sine R.placed.smooth_shapes.2
      intro x
      rw [R.sine]
      exact (head x).2
  · exact ⟨outside_registered ht visible _ R.placed.smooth_shapes.1,
      outside_registered ht visible _ R.placed.smooth_shapes.2⟩

end FreshRadialWindow
#print axioms FreshRadialWindow.registered_input
#print axioms FreshRadialWindow.registered_profiles
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
