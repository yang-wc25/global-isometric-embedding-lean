import CriticalEmbedding.Installation.ActualMetricHistory
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import CriticalEmbedding.Installation.PulsePhysicalStage
import CriticalEmbedding.Installation.PulseNativeProfileJets
import CriticalEmbedding.Installation.PulseWindowAcceleration
import CriticalEmbedding.Installation.PulseNormalCharge
import CriticalEmbedding.Installation.TangentLift
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Installation.NativeShapeTransform
import CriticalEmbedding.Installation.SlowRadius
import CriticalEmbedding.NewBatch09.Normal.ProjectedNormalStrain

/-! # The metric price of the actual spare pulse

The physical acceleration, its twice primitive, its tangent companion and
its angularly averaged debit are evaluated on the same material fields.
Only old-width material derivatives enter the slow velocity price. -/
noncomputable section
open Filter Set Metric GlobalEmbedding.Paper
open scoped ContDiff Topology BigOperators InnerProductSpace
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion
open CriticalEmbedding.NewBatch09

namespace CriticalEmbedding.Installation.PulseStageMetricBudget
variable {n N m : ℕ}
local notation "D" => E n
local notation "V" => E N
local notation "Hess" => D →L[ℝ] D →L[ℝ] V
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
abbrev Scale := {r : ℝ // 0 < r}

private local instance diffNorm : NormedAddCommGroup (D →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
private local instance diffSpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance hessNorm : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance

private theorem budget_congr {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O S : Set D} {J : ℕ} (hO : IsOpen O) (hS : S ⊆ O) {f g : D → Y} {R : ℝ}
    (fg : EqOn f g O) (hg : JetBudget J nativeScale O S g R) : JetBudget J nativeScale O S f R := by
  refine ⟨hg.1.congr (fun _ hx => fg hx),hg.2.1,?_⟩
  intro j hj x hx
  rw [((fg.eventuallyEq_of_mem (hO.mem_nhds (hS hx))).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj x hx

private theorem pull_old {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {Ω O S : Set D} (c : D) (s r : Scale) (hsr : (s:ℝ) ≤ r)
    (hmap : MapsTo (fun y : D => c+(s:ℝ) • y) O Ω) (u : D → Y) (R : ℝ)
    (h : JetBudget J r Ω ((fun y : D => c+(s:ℝ) • y) '' S) u R) :
    JetBudget J nativeScale O S (fun y => u (c+(s:ℝ) • y)) R := by
  have affine : ContDiff ℝ J (fun y : D => c+(s:ℝ) • y) := contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨h.1.comp affine.contDiffOn hmap,h.2.1,?_⟩
  intro j hj y hy
  have ex := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling u c
    (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at ex
  simp only [nativeScale,one_pow,one_mul]
  rw [ex,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr j) (norm_nonneg _)).trans
    (h.2.2 j hj _ ⟨y,hy,rfl⟩)

private theorem mapped_price {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (hn : ‖L‖ ≤ 1)
    {J : ℕ} {O S : Set D} (hO : IsOpen O) (hS : S ⊆ O) {f : D → X} {R : ℝ}
    (h : JetBudget J nativeScale O S f R) : JetBudget J nativeScale O S (L ∘ f) R := by
  refine ⟨L.contDiff.comp_contDiffOn h.1,h.2.1,?_⟩
  intro j hj x hx
  have hj' : (j:ℕ∞ω) ≤ J := by exact_mod_cast hj
  have bd := L.norm_iteratedFDeriv_comp_left (h.1.contDiffAt (hO.mem_nhds (hS hx))) hj'
  exact (mul_le_mul_of_nonneg_left (bd.trans (mul_le_of_le_one_left (norm_nonneg _) hn))
    (pow_nonneg nativeScale.property.le _)).trans (h.2.2 j hj x hx)

private def pairFst : (D →L[ℝ] V × V) →L[ℝ] (D →L[ℝ] V) :=
  ContinuousLinearMap.compL ℝ D (V × V) V (ContinuousLinearMap.fst ℝ V V)

private def pairSnd : (D →L[ℝ] V × V) →L[ℝ] (D →L[ℝ] V) :=
  ContinuousLinearMap.compL ℝ D (V × V) V (ContinuousLinearMap.snd ℝ V V)

private theorem pairFst_norm : ‖pairFst (n:=n) (N:=N)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖(ContinuousLinearMap.fst ℝ V V).comp A‖ ≤ 1*‖A‖
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _))

private theorem pairSnd_norm : ‖pairSnd (n:=n) (N:=N)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖(ContinuousLinearMap.snd ℝ V V).comp A‖ ≤ 1*‖A‖
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le _ _ _) (norm_nonneg _))

/-- Physical old shape discrepancy in the common normalization L. -/
def oldError (F : D → V) (L : ℝ) (model : D → Hess) (x : D) : Hess :=
  L⁻¹ • nativeSecondFormArray F x - model x

def pulseAcceleration (p : D → V) (weights : Fin m → D → ℝ) (v : Fin m → D → V) (z : D × ℝ) : V :=
  PulseWindowAcceleration.acceleration (p z.1) (fun i => weights i z.1) (fun i => v i z.1) z.2

def debit (k : D × ℝ → V) (b ψ : D → ℝ) (x : D) : Form :=
  (b x^2 * energy (2*Real.pi) (fun θ => k (x,θ))) •
    (fderiv ℝ ψ x).smulRight (fderiv ℝ ψ x)

def metricIncrement (F F' : D → V) (c : D) (s : Scale) (y : D) : Form :=
  let x := c+(s:ℝ) • y
  nativeChartGramForm (fderiv ℝ F' x) - nativeChartGramForm (fderiv ℝ F x)

section JointPulseFields

open Set Metric PulseProfileBudget NativeAccelerationJets DonorGramJets

variable {jN jD : ℕ}
local notation "Xⱼ" => EuclideanSpace ℝ (Fin jN)
local notation "Vⱼ" => EuclideanSpace ℝ (Fin jD)

/-- The last material field is the actual dual tangent lift. -/
abbrev Materials («V» : Type) (m : ℕ) := PulseProfileBudget.Raw «V» m × «V»

def jointPosition {«V» : Type} [NormedAddCommGroup «V»] [InnerProductSpace ℝ «V»] {m : ℕ}
    (q : Materials «V» m × ℝ) : «V» × «V» :=
  let h := PulseProfileBudget.fields (q.1.1,q.2)
  (h.1,h.2 • q.1.2)

variable {X U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

def materialPart (f : U × ℝ → W) (u : X → U) (θ : X → ℝ) (x : X) : X →L[ℝ] W :=
  ((fderiv ℝ f (u x,θ x)).comp (ContinuousLinearMap.inl ℝ U ℝ)).comp (fderiv ℝ u x)

def angularPart (f : U × ℝ → W) (u : X → U) (θ : X → ℝ) (x : X) : X →L[ℝ] W :=
  (fderiv ℝ θ x).smulRight ((fderiv ℝ f (u x,θ x)) (0,1))

theorem jointPosition_smooth (m : ℕ) :
    ContDiff ℝ ∞ (jointPosition («V» := Vⱼ) (m := m)) := by
  have select : ContDiff ℝ ∞ (fun q : Materials Vⱼ m × ℝ => (q.1.1,q.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have h := (PulseProfileBudget.fields_smooth («V» := Vⱼ) (m := m)).comp select
  exact h.fst.prodMk (h.snd.smul (contDiff_snd.comp contDiff_fst))

theorem jointPosition_periodic (m : ℕ) (u : Materials Vⱼ m) :
    Function.Periodic (fun z => jointPosition (u,z)) (2*Real.pi) := by
  intro z
  exact congrArg (fun h : Vⱼ × ℝ => (h.1, h.2 • u.2))
    (PulseProfileBudget.fields_periodic u.1 z)

theorem jointDeriv_periodic (f : U × ℝ → W) (T : ℝ)
    (hp : ∀ u, Function.Periodic (fun z => f (u,z)) T) (u : U) :
    Function.Periodic (fun z => fderiv ℝ f (u,z)) T := by
  have trans : (fun q : U × ℝ => f (q+(0,T))) = f := by
    funext q
    rcases q with ⟨p,z⟩
    simpa only [Prod.mk_add_mk,add_zero] using hp p z
  intro z
  have eq := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (u,z)) ((0,T) : U × ℝ)
  rw [trans] at eq
  simpa only [Prod.mk_add_mk,add_zero] using eq.symm

theorem joint_chain_on (f : U × ℝ → W) (hf : ContDiff ℝ ∞ f)
    (u : X → U) (θ : X → ℝ) (O : Set X) (hO : IsOpen O)
    (hu : ContDiffOn ℝ ∞ u O) (hθ : ContDiffOn ℝ ∞ θ O) :
    EqOn (fderiv ℝ (fun x => f (u x,θ x))) (materialPart f u θ + angularPart f u θ) O := by
  intro x hx
  have hd := (((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).prodMk
    (((hθ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
  have comp := ((hf.differentiable (by simp) (u x,θ x)).hasFDerivAt.comp x hd).fderiv
  change fderiv ℝ (f ∘ fun z => (u z,θ z)) x = _
  rw [comp]
  ext v
  let L := fderiv ℝ f (u x,θ x)
  let du := fderiv ℝ u x v
  let dθ := fderiv ℝ θ x v
  change L (du,dθ) = L (du,0) + dθ • L (0,1)
  have split : (du,dθ) = (du,0) + dθ • ((0,1) : U × ℝ) := by
    ext <;> simp
  rw [split,map_add,map_smul]

theorem buy_joint_reading {m J : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Materials Vⱼ m × ℝ → Y) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ u, Function.Periodic (fun z => f (u,z)) (2*Real.pi))
    (ψ : Xⱼ → ℝ) (K Ω : Set Xⱼ) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (R : ℝ) :
    ∃ H > (0:ℝ), ∀ (c : Xⱼ) (s r : {z : ℝ // 0<z}) (O S : Set Xⱼ)
      (u : Xⱼ → Materials Vⱼ m), MapsTo (fun y => c+(s:ℝ) • y) O Ω →
      MapsTo (fun y => c+(s:ℝ) • y) S K → (s:ℝ)≤r → (r:ℝ)≤1 →
      ContDiffOn ℝ ∞ u Ω → WeightedJetBound (J+1) r ((fun y => c+(s:ℝ) • y) '' S) u R →
      JetBudget J nativeScale O S (fun y => f (u (c+(s:ℝ) • y),nativePhase ψ c s y)) H := by
  obtain ⟨H,hH,price⟩ := PeriodicNativeJets.exists_native_field_ceiling
    f hf (2*Real.pi) (by positivity) hp (closedBall 0 R) (isCompact_closedBall _ _)
    ψ hK hΩ hKΩ hψ J R
  refine ⟨H,hH,?_⟩
  intro c s r O S u hmap hobs hs hr hu bu
  let pt := fun y : Xⱼ => c+(s:ℝ) • y
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have hθ : ContDiffOn ℝ ∞ (nativePhase ψ c s) O :=
    ((hψ.comp aff.contDiffOn hmap).const_smul ((s:ℝ)⁻¹))
  have reg := hf.comp_contDiffOn ((hu.comp aff.contDiffOn hmap).prodMk hθ)
  refine ⟨reg.of_le (by simp),hH.le,?_⟩
  intro j hj y hy
  have buf (z : Xⱼ) (hz : z ∈ S) : pt z ∈ K ∧ u (pt z) ∈ closedBall 0 R := by
    refine ⟨hobs hz,?_⟩
    have val := bu.2 0 (Nat.zero_le _) (pt z) ⟨z,hz,rfl⟩
    simpa only [mem_closedBall,dist_zero_right,pow_zero,one_mul,norm_iteratedFDeriv_zero] using val
  have paid := price c s r (hs.trans hr) hs S u hu buf
    (fun k hk z hz => bu.2 k (by omega) _ ⟨z,hz,rfl⟩) 0 y hy j hj
  simpa only [nativeScale,one_pow,one_mul,zero_add] using paid

private theorem old_native_df_price {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : ℕ) (S O : Set Xⱼ) (hO : IsOpen O)
    (raw : Xⱼ → W) (c : Xⱼ) (s r : Scale) (hs : (s:ℝ)≤r) (R : ℝ)
    (hr : 0≤R) (hu : ContDiffOn ℝ ∞ (fun y => raw (c+(s:ℝ) • y)) O)
    (braw : WeightedJetBound (J+1) r ((fun y : Xⱼ => c+(s:ℝ) • y) '' S) raw R) :
    JetBudget J nativeScale O S (fderiv ℝ (fun y => raw (c+(s:ℝ) • y))) (((s:ℝ)/r)*R) := by
  have small := NativeCircleJets.previous_width_positiveJets J S raw c s r hs R hr
    (fun j hj y hy => braw.2 (j+1) (by omega) _ ⟨y,hy,rfl⟩)
  refine ⟨(hu.fderiv_of_isOpen hO (m:=∞) (by simp)).of_le (by simp),small.1,?_⟩
  intro j hj y hy
  simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using small.2 j hj y hy

theorem exists_joint_prices (J m : ℕ) (ψ : Xⱼ → ℝ) (K Ω : Set Xⱼ)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ H > (0:ℝ), ∀ (c : Xⱼ) (s r : {z : ℝ // 0<z}) (O S : Set Xⱼ)
      (raw : Xⱼ → Materials Vⱼ m), IsOpen O → S ⊆ O →
      MapsTo (fun y => c+(s:ℝ) • y) O Ω → MapsTo (fun y => c+(s:ℝ) • y) S K →
      (s:ℝ)≤r → (r:ℝ)≤1 → ContDiffOn ℝ ∞ raw Ω →
      WeightedJetBound (J+1) r ((fun y => c+(s:ℝ) • y) '' S) raw R →
      let u := raw ∘ fun y => c+(s:ℝ) • y
      let θ := nativePhase ψ c s
      let f := jointPosition («V» := Vⱼ) (m := m)
      JetBudget J nativeScale O S (fun y => f (u y,θ y)) H ∧
      JetBudget J nativeScale O S (materialPart f u θ) (H*((s:ℝ)/r)) ∧
      JetBudget J nativeScale O S (angularPart f u θ) H ∧
      EqOn (fderiv ℝ (fun y => f (u y,θ y))) (materialPart f u θ + angularPart f u θ) O := by
  classical
  let f := jointPosition («V» := Vⱼ) (m := m)
  let hfield := fun z : Materials Vⱼ m × ℝ =>
    (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (Materials Vⱼ m) ℝ)
  let vfield := fun z : Materials Vⱼ m × ℝ => (fderiv ℝ f z) (0,1)
  have hf : ContDiff ℝ ∞ f := jointPosition_smooth m
  have hdf := hf.fderiv_right (m := ∞) (by simp)
  have hh : ContDiff ℝ ∞ hfield := hdf.clm_comp contDiff_const
  have hv : ContDiff ℝ ∞ vfield := hdf.clm_apply contDiff_const
  have per := jointDeriv_periodic f (2*Real.pi) (jointPosition_periodic m)
  obtain ⟨Z,hZ,cZ⟩ := buy_joint_reading (J := J) f hf (jointPosition_periodic m) ψ K Ω hK hΩ hKΩ hψ R
  obtain ⟨A,hA,cA⟩ := buy_joint_reading (J := J) hfield hh
    (fun u z => congrArg (fun L : (Materials Vⱼ m × ℝ) →L[ℝ] (Vⱼ × Vⱼ) =>
      L.comp (ContinuousLinearMap.inl ℝ (Materials Vⱼ m) ℝ)) (per u z)) ψ K Ω hK hΩ hKΩ hψ R
  obtain ⟨B,hB,cB⟩ := buy_joint_reading (J := J) vfield hv
    (fun u z => congrArg (fun L : (Materials Vⱼ m × ℝ) →L[ℝ] (Vⱼ × Vⱼ) => L (0,1))
      (per u z)) ψ K Ω hK hΩ hKΩ hψ R
  obtain ⟨phaseCap,hD,cD⟩ := exists_nativePhase_positive_jet_ceiling ψ hK hΩ hKΩ hψ (J+1)
  let H₁ := (2:ℝ)^J * A * R
  let H₂ := (2:ℝ)^J * phaseCap^(J+1) * B
  have h₁ : 0 ≤ H₁ := by dsimp only [H₁]; positivity
  have d0 : 0 ≤ phaseCap := zero_le_one.trans hD
  have h₂ : 0 ≤ H₂ := by dsimp only [H₂]; positivity
  refine ⟨Z+H₁+H₂,by linarith,?_⟩
  intro c s r O S raw hO hS hmap hobs hs hr hraw braw
  let pt := fun y : Xⱼ => c+(s:ℝ) • y
  let u := raw ∘ pt
  let θ := nativePhase ψ c s
  let t := (s:ℝ)/(r:ℝ)
  have ht : 0 ≤ t := div_nonneg s.property.le r.property.le
  have aff : ContDiff ℝ ∞ pt := contDiff_const.add (contDiff_id.const_smul _)
  have hu : ContDiffOn ℝ ∞ u O := hraw.comp aff.contDiffOn hmap
  have hθ : ContDiffOn ℝ ∞ θ O := ((hψ.comp aff.contDiffOn hmap).const_smul ((s:ℝ)⁻¹))
  have du : JetBudget J nativeScale O S (fderiv ℝ u) (t*R) := by
    change JetBudget J nativeScale O S (fderiv ℝ (fun y => raw (c+(s:ℝ) • y))) (((s:ℝ)/r)*R)
    exact old_native_df_price J S O hO raw c s r hs R hR hu braw
  have dθ : JetBudget J nativeScale O S (fderiv ℝ θ) (phaseCap^(J+1)) := by
    refine ⟨(hθ.fderiv_of_isOpen hO (m:=∞) (by simp)).of_le (by simp),pow_nonneg d0 _,?_⟩
    intro j hj y hy
    have b := cD c s (hs.trans hr) y (hobs hy) (j+1) (by omega) (by omega)
    simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] using
      b.trans (pow_le_pow_right₀ hD (Nat.succ_le_succ hj))
  have hz := cZ c s r O S raw hmap hobs hs hr hraw braw
  have left := cA c s r O S raw hmap hobs hs hr hraw braw
  have right := cB c s r O S raw hmap hobs hs hr hraw braw
  have sm : JetBudget J nativeScale O S (materialPart f u θ) (2^J*A*(t*R)) :=
    JetBudget.bilinear hO hS (ContinuousLinearMap.compL ℝ Xⱼ (Materials Vⱼ m) (Vⱼ × Vⱼ))
      (ContinuousLinearMap.norm_compL_le ℝ Xⱼ (Materials Vⱼ m) (Vⱼ × Vⱼ)) left du
  have fa : JetBudget J nativeScale O S (angularPart f u θ) H₂ :=
    JetBudget.bilinear hO hS (ContinuousLinearMap.smulRightL ℝ Xⱼ (Vⱼ × Vⱼ))
      ContinuousLinearMap.norm_smulRightL_le dθ right
  refine ⟨hz.le (by linarith), sm.le ?_, fa.le (by linarith), joint_chain_on f hf u θ O hO hu hθ⟩
  calc
    (2:ℝ)^J*A*(t*R) = H₁*t := by dsimp only [H₁]; ring
    _ ≤ (Z+H₁+H₂)*t := mul_le_mul_of_nonneg_right (by linarith) ht

end JointPulseFields

private theorem material_jet_near {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : ℕ) (r : Scale) (Ω : Set D) (hΩ : IsOpen Ω) (x : D) (hxΩ : x∈Ω)
    (f : D → W) (hf : ContDiffOn ℝ ∞ f Ω) (T : ℝ)
    (hT : ∀ k ≤ J+1, (r:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ ≤ T) :
    ∀ᶠ y in 𝓝 x, ∀ k : Fin (J+2), (r:ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f y‖ ≤ T+1 := by
  apply Filter.eventually_all.mpr
  intro k
  have hcont : ContinuousAt (fun y => (r:ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f y‖) x :=
    continuousAt_const.mul (((hf.contDiffAt (hΩ.mem_nhds hxΩ)).continuousAt_iteratedFDeriv
      (k := k.val) (by simp)).norm)
  have hstrict : (r:ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f x‖ < T+1 := by
    have bound := hT k.val (by have := k.isLt; omega)
    linarith
  have nearStrict : ∀ᶠ y in 𝓝 x, (r:ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f y‖ < T+1 :=
    hcont (Iio_mem_nhds hstrict)
  exact nearStrict.mono fun _ hy => le_of_lt hy

private theorem material_lift_sample (J : ℕ) (Ω : Set D) (hΩ : IsOpen Ω)
    (A : D → D →L[ℝ] V) (ξ : D → StrongDual ℝ D) (B a R P C : ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hξ : ContDiffOn ℝ ∞ ξ Ω)
    (hel : ∀ y∈Ω, A y ∈ FirstJetClass.firstJets B a)
    (r : Scale) (x : D) (hxΩ : x∈Ω)
    (atA : ∀ k ≤ J+1, (r:ℝ)^k * ‖iteratedFDeriv ℝ k A x‖ ≤ R)
    (atξ : ∀ k ≤ J+1, (r:ℝ)^k * ‖iteratedFDeriv ℝ k ξ x‖ ≤ P)
    (purchase : ∀ (U : Set D), IsOpen U → ∀ (A' : D → D →L[ℝ] V) (ξ' : D → StrongDual ℝ D),
      ContDiffOn ℝ ∞ A' U → ContDiffOn ℝ ∞ ξ' U → (∀ y∈U, A' y ∈ FirstJetClass.firstJets B a) →
      ∀ ell : ℝ, 0<ell →
      (∀ k ≤ J+1, ∀ y∈U, ell^k * ‖iteratedFDeriv ℝ k A' y‖ ≤ R+1) →
      (∀ k ≤ J+1, ∀ y∈U, ell^k * ‖iteratedFDeriv ℝ k ξ' y‖ ≤ P+1) →
      ContDiffOn ℝ ∞ (fun y => dualTangentLift (A' y) (ξ' y)) U ∧
      ∀ k ≤ J+1, ∀ y∈U, ell^k * ‖iteratedFDeriv ℝ k (fun z => dualTangentLift (A' z) (ξ' z)) y‖ ≤ C)
    (j : ℕ) (hj : j ≤ J+1) :
    (r:ℝ)^j * ‖iteratedFDeriv ℝ j (fun y => dualTangentLift (A y) (ξ y)) x‖ ≤ C := by
  have nearA := material_jet_near J r Ω hΩ x hxΩ A hA R atA
  have nearξ := material_jet_near J r Ω hΩ x hxΩ ξ hξ P atξ
  let U := {y : D | y ∈ Ω ∧
    (∀ k : Fin (J+2), (r:ℝ)^k.val * ‖iteratedFDeriv ℝ k.val A y‖ ≤ R+1) ∧
    (∀ k : Fin (J+2), (r:ℝ)^k.val * ‖iteratedFDeriv ℝ k.val ξ y‖ ≤ P+1)}
  have hU : U ∈ 𝓝 x := by
    filter_upwards [hΩ.mem_nhds hxΩ, nearA, nearξ] with y hy hA' hξ'
    exact ⟨hy, hA', hξ'⟩
  have hxu : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  have lives : interior U ⊆ Ω := fun y hy => (interior_subset hy).1
  have bound := purchase (interior U) isOpen_interior A ξ
    (hA.mono lives) (hξ.mono lives) (fun y hy => hel y (lives hy)) r r.property
    (fun k hk y hy => (show y ∈ U from interior_subset hy).2.1 ⟨k, by omega⟩)
    (fun k hk y hy => (show y ∈ U from interior_subset hy).2.2 ⟨k, by omega⟩)
  exact bound.2 j hj x hxu

/-- The bound is chosen on the fixed compact material set. Enlarging the
finite list of sample bounds by one makes them available on a neighborhood
of each sample at the same physical width. -/
theorem exists_material_lift_price (J m : ℕ) (ψ : D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ M > (0:ℝ), ∀ (F : D → V) (raw : D → PulseProfileBudget.Raw V m) (c : D)
      (s r : Scale) (S : Set D), MapsTo (fun y : D => c+(s:ℝ) • y) S K →
      (r:ℝ) ≤ 1 → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+1) r ((fun y : D => c+(s:ℝ) • y) '' S) (fderiv ℝ F) R →
      WeightedJetBound (J+1) r ((fun y : D => c+(s:ℝ) • y) '' S) raw R →
      let mat := fun x => (raw x, TangentPrimitive.coefficient F (fderiv ℝ ψ) x)
      ContDiffOn ℝ ∞ mat Ω ∧
        WeightedJetBound (J+1) r ((fun y : D => c+(s:ℝ) • y) '' S) mat M := by
  classical
  let ξ := fderiv ℝ ψ
  have hξ : ContDiffOn ℝ ∞ ξ Ω := hψ.fderiv_of_isOpen hΩ (by simp)
  obtain ⟨bounds, positive_bounds, onCompact⟩ :=
    GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds hK hΩ hKΩ ξ hξ
  let P := ∑ j ∈ Finset.range (J+2), bounds j
  have hP : 0 ≤ P := Finset.sum_nonneg (fun j _ => positive_bounds j)
  have phase (j : ℕ) (hj : j ≤ J+1) (x : D) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j ξ x‖ ≤ P := by
    exact (onCompact j x hx).trans (Finset.single_le_sum (fun k _ => positive_bounds k)
      (show j ∈ Finset.range (J+2) by exact Finset.mem_range.mpr (by omega)))
  obtain ⟨C, hC, lift_bound⟩ :=
    exists_dualTangentLift_field_jet_bound («D» := D) (X := D) (Y := V)
      B a (R+1) (P+1) ha (by linarith) (by linarith) (J+1)
  let M := 1+max R C
  have hM : 0 < M := by
    dsimp only [M]
    linarith [le_max_left R C]
  refine ⟨M, hM, ?_⟩
  intro F raw c s r S hmap hr hF hraw hel bF braw mat
  let A := fderiv ℝ F
  let ℓ := TangentPrimitive.coefficient F ξ
  let sample := (fun y : D => c+(s:ℝ) • y) '' S
  have samples : sample ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmap hy
  have hA : ContDiffOn ℝ ∞ A Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have hℓ : ContDiffOn ℝ ∞ ℓ Ω := contDiffOn_dualTangentLift.comp (hA.prodMk hξ)
    (fun x hx => UniformPolar.injective_of_lower (A x) a ha (hel x hx).2)
  refine ⟨hraw.prodMk hℓ, hM.le, ?_⟩
  intro j hj x hx
  have hxK : x ∈ K := samples hx
  have hxΩ := hKΩ hxK
  have priced : (r:ℝ)^j * ‖iteratedFDeriv ℝ j ℓ x‖ ≤ C :=
    material_lift_sample J Ω hΩ (fderiv ℝ F) ξ B a R P C hA hξ hel r x hxΩ
      (fun k hk => bF.2 k hk x hx) (fun k hk =>
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.property.le hr)).trans (phase k hk x hxK))
      lift_bound j hj
  change (r:ℝ)^j * ‖iteratedFDeriv ℝ j (fun y => (raw y, ℓ y)) x‖ ≤ M
  rw [iteratedFDeriv_prodMk (hraw.contDiffAt (hΩ.mem_nhds hxΩ))
    (hℓ.contDiffAt (hΩ.mem_nhds hxΩ)) (by simp : (j:ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod, mul_max_of_nonneg _ _ (pow_nonneg r.property.le _)]
  exact (max_le_max (braw.2 j hj x hx) priced).trans (by dsimp only [M]; linarith)

private theorem acceleration_mem (L : Submodule ℝ V) (p : V) (w : Fin m → ℝ) (v : Fin m → V)
    (hp : p ∈ L) (hv : ∀ i, w i ≠ 0 → v i ∈ L) (θ : ℝ) :
    PulseWindowAcceleration.acceleration p w v θ ∈ L := by
  rw [← PulseRotationBudget.modelAcceleration_actual p w v θ]
  apply L.add_mem hp
  apply L.sum_mem
  intro i _
  apply L.add_mem (L.smul_mem _ hp)
  apply L.smul_mem
  by_cases hi : w i = 0
  · simp [hi]
  · exact L.smul_mem _ (hv i hi)

private theorem positions_actual (p : V) (weights : Fin m → ℝ) (v : Fin m → V) (b : ℝ)
    (lift : V) (θ : ℝ) :
    let k := PulseWindowAcceleration.acceleration p weights v
    jointPosition (((p,weights,(fun i => weights i • v i),b),lift),θ) =
      (b • twicePrimitive (2*Real.pi) k θ,tangentProfile (2*Real.pi) k b θ • lift) := by
  intro k
  unfold jointPosition
  rw [PulseProfileBudget.fields_actual]

theorem vertical_velocity (p : V) (weights : Fin m → ℝ) (v : Fin m → V) (b : ℝ)
    (lift : V) (θ : ℝ) (hω : ∑ i, weights i = 1) :
    let k := PulseWindowAcceleration.acceleration p weights v
    let z : Materials V m := ((p,weights,(fun i => weights i • v i),b),lift)
    fderiv ℝ jointPosition (z,θ) (0,1) =
      (b • periodicPrimitive (2*Real.pi) k θ,
        ((-b^2/2)*(speedSquare (2*Real.pi) k θ - energy (2*Real.pi) k)) • lift) := by
  intro k z
  have hk : Continuous k := (PulseWindowAcceleration.acceleration_smooth p weights v).continuous
  have hp := PulseWindowAcceleration.acceleration_periodic p weights v
  have hm := PulseWindowAcceleration.acceleration_mean_zero p weights v hω
  have hT : (2*Real.pi:ℝ) ≠ 0 := by positivity
  have hU := (twicePrimitive_hasDerivAt (2*Real.pi) hT k hk hp hm θ).const_smul b
  have hH := (tangentProfile_hasDerivAt (2*Real.pi) hT k hk hp b θ).smul_const lift
  have actual : (fun t : ℝ => jointPosition (z,t)) =
      fun t => (b • twicePrimitive (2*Real.pi) k t,tangentProfile (2*Real.pi) k b t • lift) :=
    funext (positions_actual p weights v b lift)
  have hvertical := ((jointPosition_smooth (jD:=N) m).differentiable (by simp) (z,θ)).hasFDerivAt.comp_hasDerivAt
    θ ((hasDerivAt_const θ z).prodMk (hasDerivAt_id θ))
  change HasDerivAt (fun t : ℝ => jointPosition (z,t)) _ θ at hvertical
  rw [actual] at hvertical
  exact hvertical.unique (hU.prodMk hH)

private theorem sym_payment (A : D →L[ℝ] V) (ξ : StrongDual ℝ D) (p : V) (weights : Fin m → ℝ)
    (v : Fin m → V) (b θ : ℝ) (B a : ℝ) (ha : 0<a)
    (hel : A ∈ FirstJetClass.firstJets B a) (hw : ∑ i, weights i = 1) (z w : D) :
    let k := PulseWindowAcceleration.acceleration p weights v
    let l := dualTangentLift A ξ
    let mat : Materials V m := ((p,weights,fun i=>weights i • v i,b),l)
    let t := fderiv ℝ jointPosition (mat,θ) (0,1)
    inner ℝ ((ξ z) • t.1) ((ξ w) • t.1) +
      inner ℝ (A z) ((ξ w) • t.2) + inner ℝ ((ξ z) • t.2) (A w) =
      b^2*energy (2*Real.pi) k*(ξ z)*(ξ w) := by
  intro k l mat t
  have hx := vertical_velocity p weights v b l θ hw
  have hl (u : D) : inner ℝ l (A u) = ξ u := dualTangentLift_pair hel ha ξ u
  have hr (u : D) : inner ℝ (A u) l = ξ u := (real_inner_comm _ _).trans (hl u)
  dsimp only [t]
  rw [hx]
  simp only [real_inner_smul_left,real_inner_smul_right,hl,hr,real_inner_self_eq_norm_sq,
    speedSquare]
  ring

private theorem old_charge (F : D → V) (model : D → Hess) (p : D → V) (weights : Fin m → D → ℝ)
    (v : Fin m → D → V) (b ψ : D → ℝ) (c : D) (s : Scale) (μ L : ℝ)
    {O Ω : Set D} (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hmap : MapsTo (fun y : D => c+(s:ℝ) • y) O Ω) (hf : ContDiffOn ℝ ∞ F Ω)
    (hμ : 0 < μ) (hL : 0 < L) (hslope : μ=L*(s:ℝ))
    (hn : ∀ y ∈ O, let x := c+(s:ℝ) • y
      p x ∈ PolarGap.firstJetNormal (fderiv ℝ F x) ∧
      ∀ i, weights i x ≠ 0 → v i x ∈ PolarGap.firstJetNormal (fderiv ℝ F x))
    (hm : ∀ y ∈ O, ∀ z w : D, let x := c+(s:ℝ) • y
      inner ℝ (model x z w) (p x) = 0 ∧ ∀ i, weights i x ≠ 0 → inner ℝ (model x z w) (v i x) = 0)
    (Z : D → V) (hZ : DifferentiableOn ℝ Z O)
    (hactual : ∀ y, let x := c+(s:ℝ) • y
      Z y = b x • twicePrimitive (2*Real.pi) (fun t => pulseAcceleration p weights v (x,t)) (nativePhase ψ c s y))
    (y : D) (hy : y ∈ O) (z w : D) :
    let P := nativePosition F c s
    let x := c+(s:ℝ) • y
    μ⁻¹*(inner ℝ (fderiv ℝ P y z) (fderiv ℝ Z y w) +
      inner ℝ (fderiv ℝ Z y z) (fderiv ℝ P y w)) =
      -2*normalHessianPair (Z y) (oldError F L model x) z w := by
  intro P x
  have liftMem (y : D) (M : Submodule ℝ V)
      (pp : p (c+(s:ℝ) • y) ∈ M)
      (vv : ∀ i, weights i (c+(s:ℝ) • y) ≠ 0 → v i (c+(s:ℝ) • y) ∈ M) : Z y ∈ M := by
    rw [hactual]
    exact M.smul_mem _ (PulseStage.profile_mem_submodule _ _ M
      (acceleration_mem M _ _ _ pp vv) _)
  have fd (y : D) (hy : y ∈ O) : ContDiffAt ℝ ∞ F (c+(s:ℝ) • y) :=
    hf.contDiffAt (hΩ.mem_nhds (hmap hy))
  have nativeF (y : D) (hy : y ∈ O) : fderiv ℝ P y = fderiv ℝ F (c+(s:ℝ) • y) :=
    fderiv_nativePosition F c s y ((fd y hy).differentiableAt (by simp))
  have hnorm (y : D) (hy : y ∈ O) : Z y ∈ PolarGap.firstJetNormal (fderiv ℝ P y) := by
    rw [nativeF y hy]
    exact liftMem y _ (hn y hy).1 (hn y hy).2
  have nreg : ContDiffAt ℝ 2 P y := by
    have aff : ContDiff ℝ ∞ (fun y : D => c+(s:ℝ) • y) := contDiff_const.add (contDiff_id.const_smul _)
    exact (((fd y hy).comp y aff.contDiffAt).sub contDiffAt_const).const_smul _ |>.of_le (by simp)
  have mix := NormalStrain.mixed_terms_hessian P Z y z w nreg
    ((hZ y hy).differentiableAt (hO.mem_nhds hy)) (Filter.eventually_of_mem (hO.mem_nhds hy) (fun z hz => hnorm z hz))
  let zeroRow : Submodule ℝ V := (innerSL ℝ (model x z w)).toLinearMap.ker
  have z0 : Z y ∈ zeroRow := liftMem y zeroRow (hm y hy z w).1 (hm y hy z w).2
  have neutral : inner ℝ (Z y) (model x z w) = 0 := (real_inner_comm _ _).trans z0
  have normPhys : Z y ∈ PolarGap.firstJetNormal (fderiv ℝ F x) := by
    have h := hnorm y hy
    rw [nativeF y hy] at h
    exact h
  have projected := congrArg (fun T : Form => T z w)
    (normalHessianPair_nativeSecondFormArray F x (Z y) normPhys)
  change inner ℝ (Z y) (nativeSecondFormArray F x z w) =
    inner ℝ (Z y) (fderiv ℝ (fderiv ℝ F) x z w) at projected
  rw [mix,native_hessian_apply F c s y z w ((fd y hy).of_le (by simp))]
  simp only [oldError,normalHessianPair_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_sub_right,real_inner_smul_right,neutral,sub_zero,
    projected,real_inner_smul_left]
  rw [real_inner_comm (fderiv ℝ (fderiv ℝ F) x z w) (Z y)]
  rw [hslope]
  field_simp [hL.ne',s.property.ne'] <;> ring

/-- Both slots use the same physical update, with its normal position and
its dual tangent companion. Only the three derivatives at this point are
used to expand the Gram polynomial. -/
private theorem physical_expansion (F p : D → V) (weights : Fin m → D → ℝ) (v : Fin m → D → V)
    (b ψ : D → ℝ) (c : D) (s : Scale) (μ : ℝ) (Z Y : D → V) (y z w : D)
    (actualZ : ∀ u, let x := c+(s:ℝ) • u
      Z u = b x • twicePrimitive (2*Real.pi) (fun t => pulseAcceleration p weights v (x,t))
        (nativePhase ψ c s u))
    (actualY : ∀ u, let x := c+(s:ℝ) • u
      Y u = tangentProfile (2*Real.pi) (fun t => pulseAcceleration p weights v (x,t))
        (b x) (nativePhase ψ c s u) • TangentPrimitive.coefficient F (fderiv ℝ ψ) x)
    (dP : DifferentiableAt ℝ (nativePosition F c s) y)
    (dZ : DifferentiableAt ℝ Z y) (dY : DifferentiableAt ℝ Y y) :
    let P := nativePosition F c s
    metricIncrement F
      (PulsePhysicalStage.physicalMap F (2*Real.pi) (pulseAcceleration p weights v) b ψ s μ)
      c s y z w =
      μ*(inner ℝ (fderiv ℝ P y z) (fderiv ℝ Z y w) +
        inner ℝ (fderiv ℝ Z y z) (fderiv ℝ P y w)) +
      μ^2*(inner ℝ (fderiv ℝ Z y z) (fderiv ℝ Z y w) +
        inner ℝ (fderiv ℝ P y z) (fderiv ℝ Y y w) + inner ℝ (fderiv ℝ Y y z) (fderiv ℝ P y w)) +
      μ^3*(inner ℝ (fderiv ℝ Z y z) (fderiv ℝ Y y w) +
        inner ℝ (fderiv ℝ Y y z) (fderiv ℝ Z y w)) +
      μ^4*inner ℝ (fderiv ℝ Y y z) (fderiv ℝ Y y w) := by
  intro P
  let T : ℝ := 2*Real.pi
  let k := pulseAcceleration p weights v
  let pt := fun u : D => c+(s:ℝ) • u
  let θ := nativePhase ψ c s
  let localK := fun t : D × ℝ => k (pt t.1,t.2)
  let localB := fun u => b (pt u)
  have hn : PulseStage.normalPosition T localK localB θ = Z :=
    funext (fun u => (actualZ u).symm)
  have ht : PulseMetric.tangentPosition P T localK localB θ = Y := by
    funext u
    change tangentProfile T (fun t => k (pt u,t)) (b (pt u)) (θ u) •
      TangentPrimitive.coefficient (nativePosition F c s) (fderiv ℝ (nativePhase ψ c s)) u = _
    rw [PulsePhysicalStage.dual_coefficient_matches]
    exact (actualY u).symm
  have whole : PulsePhysicalStage.localMap F T k b ψ c s μ = P+μ • Z+μ^2 • Y := by
    change P+μ • PulseStage.normalPosition T localK localB θ +
      μ^2 • PulseMetric.tangentPosition P T localK localB θ = _
    rw [hn, ht]
  have gram (G : D → V) (u : D) :
      NormalStrain.coordinateGram G u z w = inner ℝ (fderiv ℝ G u z) (fderiv ℝ G u w) :=
    (DonorGramJets.gramOperator_pair G u z w).symm.trans ((fderiv ℝ G u).adjoint_inner_right _ _)
  have same := PulsePhysicalStage.physical_gram_increment F T k b ψ c s μ y z w
  rw [whole] at same
  simp only [gram] at same
  change inner ℝ (fderiv ℝ (PulsePhysicalStage.physicalMap F T k b ψ s μ) (pt y) z)
      (fderiv ℝ (PulsePhysicalStage.physicalMap F T k b ψ s μ) (pt y) w) -
    inner ℝ (fderiv ℝ F (pt y) z) (fderiv ℝ F (pt y) w) = _
  rw [same]
  have deriv : fderiv ℝ (P+μ • Z+μ^2 • Y) y =
      (fderiv ℝ P y+μ • fderiv ℝ Z y)+μ^2 • fderiv ℝ Y y := by
    rw [fderiv_add (dP.add (dZ.const_smul μ)) (dY.const_smul _),
      fderiv_add dP (dZ.const_smul μ), fderiv_const_smul dZ, fderiv_const_smul dY]
  rw [deriv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The two companion terms and the leading Gram are evaluated at the same
angular velocity. The material terms keep both orders of the inner product. -/
private theorem collect_slot (μ : ℝ) (hμ : 0<μ) (diff fee old : ℝ)
    (A NZ WY SN FN SY FY : D →L[ℝ] V) (z w : D)
    (hN : NZ=SN+FN) (hY : WY=SY+FY)
    (hOld : μ⁻¹*(inner ℝ (A z) (NZ w)+inner ℝ (NZ z) (A w)) = -2*old)
    (hFast : inner ℝ (FN z) (FN w)+inner ℝ (A z) (FY w)+inner ℝ (FY z) (A w)=fee)
    (hDiff : diff=μ*(inner ℝ (A z) (NZ w)+inner ℝ (NZ z) (A w)) +
      μ^2*(inner ℝ (NZ z) (NZ w)+inner ℝ (A z) (WY w)+inner ℝ (WY z) (A w)) +
      μ^3*(inner ℝ (NZ z) (WY w)+inner ℝ (WY z) (NZ w))+μ^4*inner ℝ (WY z) (WY w)) :
    (μ^2)⁻¹*diff-fee =
      -2*old+(inner ℝ (A z) (SY w)+inner ℝ (SY z) (A w)) +
      (inner ℝ (FN z) (SN w)+inner ℝ (SN z) (FN w)+inner ℝ (SN z) (SN w)) +
      μ*(inner ℝ (NZ z) (WY w)+inner ℝ (WY z) (NZ w))+μ^2*inner ℝ (WY z) (WY w) := by
  calc
    _ = μ⁻¹*(inner ℝ (A z) (NZ w)+inner ℝ (NZ z) (A w)) +
        (inner ℝ (NZ z) (NZ w)+inner ℝ (A z) (WY w)+inner ℝ (WY z) (A w))-fee +
        μ*(inner ℝ (NZ z) (WY w)+inner ℝ (WY z) (NZ w))+μ^2*inner ℝ (WY z) (WY w) := by
      rw [hDiff]
      field_simp [hμ.ne'] <;> ring
    _ = _ := by
      rw [hOld,hN,hY]
      simp only [ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
      linarith only [hFast]

private def ord (A B : D → D →L[ℝ] V) : D → Form := fun y => orderedGram (A y) (B y)

private def paidTerms (μ : ℝ) (Z : D → V) (err : D → Hess)
    (A SN FN SY NZ WY : D → D →L[ℝ] V) : D → Form :=
  (-2:ℝ) • (fun y => normalHessianPair (Z y) (err y)) +
    (ord A SY + ord SY A) +
    (ord FN SN + ord SN FN + ord SN SN) +
    μ • (ord NZ WY + ord WY NZ) + μ^2 • ord WY WY

private def metricPrice (J : ℕ) (R H S₀ : ℝ) : ℝ :=
  1+2*(2:ℝ)^J*H*S₀+2*(2:ℝ)^J*R*H+15*(2:ℝ)^J*H^2

section PriceTensorTerms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem ordered_price {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {P Q : D → D →L[ℝ] V} {p q : ℝ}
    (bP : JetBudget J nativeScale O S P p) (bQ : JetBudget J nativeScale O S Q q) :
    JetBudget J nativeScale O S (ord P Q) ((2:ℝ)^J*p*q) :=
  JetBudget.bilinear (X := D) (A := D →L[ℝ] V) (B := D →L[ℝ] V) (G := Form) hO hSO
    (orderedGram (X := D) (H := V)) norm_orderedGram_le_one bP bQ

private theorem normal_price {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {Z : D → V} {err : D → Hess} {p q : ℝ}
    (bZ : JetBudget J nativeScale O S Z p) (bErr : JetBudget J nativeScale O S err q) :
    JetBudget J nativeScale O S (fun y => normalHessianPair (Z y) (err y)) ((2:ℝ)^J*p*q) :=
  JetBudget.bilinear (X := D) (A := V) (B := Hess) (G := Form) hO hSO
    (normalHessianPair : V →L[ℝ] Hess →L[ℝ] Form) norm_normalHessianPair_le_one bZ bErr

private theorem add_five_prices {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {J : ℕ} {O S : Set X}
    (hO : IsOpen O) (hSO : S ⊆ O) {f g k l m : X → Y} {a b c d e : ℝ}
    (hf : JetBudget J nativeScale O S f a) (hg : JetBudget J nativeScale O S g b)
    (hk : JetBudget J nativeScale O S k c) (hl : JetBudget J nativeScale O S l d)
    (hm : JetBudget J nativeScale O S m e) :
    JetBudget J nativeScale O S (f+g+k+l+m) (a+b+c+d+e) :=
  JetBudget.add hO hSO (JetBudget.add hO hSO
    (JetBudget.add hO hSO (JetBudget.add hO hSO hf hg) hk) hl) hm

private theorem price_sum_le (J : ℕ) (R H S₀ e t μ : ℝ)
    (hR : 0≤R) (hH : 0≤H) (hS₀ : 0≤S₀) (he : 0≤e) (ht : 0≤t) (hμ : 0≤μ) (hμ' : μ≤1) :
    let h := (2:ℝ)^J
    |(-2:ℝ)| *(h*H*(S₀*e)) + (h*R*(H*t)+h*(H*t)*R) +
      (h*H*(H*t)+h*(H*t)*H+h*H*(H*t)) + |μ| *(h*(2*H)*(2*H)+h*(2*H)*(2*H)) +
      |μ^2| *(h*(2*H)*(2*H)) ≤ metricPrice J R H S₀*(e+t+μ) := by
  intro h
  have hh : 0≤h := by dsimp [h]; positivity
  rw [abs_of_nonneg hμ, abs_of_nonneg (sq_nonneg μ), show |(-2:ℝ)| = 2 by norm_num]
  have hsq : μ^2 ≤ μ := by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hμ' hμ
  have small := mul_le_mul_of_nonneg_right hsq (show 0 ≤ h*(2*H)*(2*H) by positivity)
  calc
    _ ≤ 2*h*H*S₀*e + (2*h*R*H+3*h*H^2)*t + 12*h*H^2*μ := by
      linear_combination small
    _ ≤ metricPrice J R H S₀*(e+t+μ) := by
      change _ ≤ (1+2*h*H*S₀+2*h*R*H+15*h*H^2)*(e+t+μ)
      apply sub_nonneg.mp
      ring_nf
      positivity

private theorem terms_budget (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (R H S₀ e t μ : ℝ) (hR : 0≤R) (hH : 0≤H) (hS₀ : 0≤S₀) (he : 0≤e)
    (ht : 0≤t) (ht' : t≤1) (hμ : 0≤μ) (hμ' : μ≤1)
    (Z : D→V) (err : D→Hess) (A SN FN SY NZ WY : D→D→L[ℝ] V)
    (bZ : JetBudget J nativeScale O S Z H)
    (bErr : JetBudget J nativeScale O S err (S₀*e))
    (bA : JetBudget J nativeScale O S A R)
    (bSN : JetBudget J nativeScale O S SN (H*t))
    (bFN : JetBudget J nativeScale O S FN H)
    (bSY : JetBudget J nativeScale O S SY (H*t))
    (bNZ : JetBudget J nativeScale O S NZ (2*H))
    (bWY : JetBudget J nativeScale O S WY (2*H)) :
    JetBudget J nativeScale O S (paidTerms μ Z err A SN FN SY NZ WY)
      (metricPrice J R H S₀*(e+t+μ)) := by
  have bSN' : JetBudget J nativeScale O S SN H := bSN.le (mul_le_of_le_one_right hH ht')
  have normTerm := JetBudget.const_smul hO hSO (-2:ℝ) (normal_price hO hSO bZ bErr)
  have slow := JetBudget.add hO hSO (ordered_price hO hSO bA bSY) (ordered_price hO hSO bSY bA)
  have nn := JetBudget.add hO hSO (JetBudget.add hO hSO (ordered_price hO hSO bFN bSN)
    (ordered_price hO hSO bSN bFN)) (ordered_price hO hSO bSN' bSN)
  have mix := JetBudget.const_smul hO hSO μ (JetBudget.add hO hSO
    (ordered_price hO hSO bNZ bWY) (ordered_price hO hSO bWY bNZ))
  have square := JetBudget.const_smul hO hSO (μ^2) (ordered_price hO hSO bWY bWY)
  have allTerms := add_five_prices hO hSO normTerm slow nn mix square
  exact allTerms.le (price_sum_le J R H S₀ e t μ hR hH hS₀ he ht hμ hμ')

end PriceTensorTerms

section ProjectedPulseColumns

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem projected_one_column {W Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (L : W →L[ℝ] Z) (post : (D →L[ℝ] W) →L[ℝ] (D →L[ℝ] Z))
    (post_eq : ∀ T, post T = L.comp T) (hL : ‖L‖ ≤ 1) (hpost : ‖post‖ ≤ 1)
    (joint : D → W) (slow fast : D → D →L[ℝ] W) (H t : ℝ) (hH : 0 ≤ H) (ht : t ≤ 1)
    (reg : ContDiffOn ℝ ∞ joint O) (bJoint : JetBudget J nativeScale O S joint H)
    (bSlow : JetBudget J nativeScale O S slow (H*t)) (bFast : JetBudget J nativeScale O S fast H)
    (velocity : EqOn (fderiv ℝ joint) (slow+fast) O) :
    DifferentiableOn ℝ (L ∘ joint) O ∧
      EqOn (fderiv ℝ (L ∘ joint)) (post ∘ slow + post ∘ fast) O ∧
      JetBudget J nativeScale O S (L ∘ joint) H ∧
      JetBudget J nativeScale O S (post ∘ slow) (H*t) ∧
      JetBudget J nativeScale O S (post ∘ fast) H ∧
      JetBudget J nativeScale O S (fderiv ℝ (L ∘ joint)) (2*H) := by
  have eq : EqOn (fderiv ℝ (L ∘ joint)) (post ∘ slow + post ∘ fast) O := by
    intro y hy
    have hj := (reg.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    rw [fderiv_comp y L.differentiableAt hj,L.fderiv,velocity hy]
    change L.comp (slow y + fast y) = post (slow y) + post (fast y)
    rw [← post_eq,map_add]
  have bs := mapped_price post hpost hO hSO bSlow
  have bf := mapped_price post hpost hO hSO bFast
  have coarse : H*t+H ≤ 2*H := by linarith [mul_le_of_le_one_right hH ht]
  exact ⟨(L.contDiff.comp_contDiffOn reg).differentiableOn (by simp),eq,
    mapped_price L hL hO hSO bJoint,bs,bf,budget_congr hO hSO eq ((JetBudget.add hO hSO bs bf).le coarse)⟩

private theorem projected_joint_estimates (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (joint : D → V × V) (slow fast : D → D →L[ℝ] V × V) (H t : ℝ) (hH : 0 < H) (ht₁ : t ≤ 1)
    (rJoint : ContDiffOn ℝ ∞ joint O)
    (bJoint : JetBudget J nativeScale O S joint H)
    (bSlow : JetBudget J nativeScale O S slow (H*t))
    (bFast : JetBudget J nativeScale O S fast H)
    (velocity : EqOn (fderiv ℝ joint) (slow+fast) O) :
      let Z := (ContinuousLinearMap.fst ℝ V V) ∘ joint
      let Y := (ContinuousLinearMap.snd ℝ V V) ∘ joint
      let SN := pairFst ∘ slow
      let SY := pairSnd ∘ slow
      let FN := pairFst ∘ fast
      let FY := pairSnd ∘ fast
      let NZ := fderiv ℝ Z
      let WY := fderiv ℝ Y
      DifferentiableOn ℝ Z O ∧ DifferentiableOn ℝ Y O ∧
      EqOn NZ (SN+FN) O ∧ EqOn WY (SY+FY) O ∧
      JetBudget J nativeScale O S Z H ∧ JetBudget J nativeScale O S SN (H*t) ∧
      JetBudget J nativeScale O S SY (H*t) ∧ JetBudget J nativeScale O S FN H ∧
      JetBudget J nativeScale O S NZ (2*H) ∧ JetBudget J nativeScale O S WY (2*H) := by
  intro Z Y SN SY FN FY NZ WY
  obtain ⟨rZ,dz,bZ,bSN,bFN,bNZ⟩ := projected_one_column J O S hO hSO
    (ContinuousLinearMap.fst ℝ V V) (pairFst (n:=n) (N:=N)) (fun _ => rfl)
    (ContinuousLinearMap.norm_fst_le _ _ _) pairFst_norm joint slow fast H t
    hH.le ht₁ rJoint bJoint bSlow bFast velocity
  obtain ⟨rY,dy,_,bSY,_,bWY⟩ := projected_one_column J O S hO hSO
    (ContinuousLinearMap.snd ℝ V V) (pairSnd (n:=n) (N:=N)) (fun _ => rfl)
    (ContinuousLinearMap.norm_snd_le _ _ _) pairSnd_norm joint slow fast H t
    hH.le ht₁ rJoint bJoint bSlow bFast velocity
  exact ⟨rZ,rY,dz,dy,bZ,bSN,bSY,bFN,bNZ,bWY⟩

end ProjectedPulseColumns

private theorem physical_pulse_payment (F p : D → V) (weights : Fin m → D → ℝ)
    (v : Fin m → D → V) (b ψ : D → ℝ) (model : D → Hess) (c : D) (s : Scale)
    (L μ B a : ℝ) (O Ω : Set D) (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hmap : MapsTo (fun y : D => c+(s:ℝ) • y) O Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) (ha : 0<a) (hL : 0<L) (hμ : 0<μ) (hslope : μ=L*(s:ℝ))
    (reserve : ∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) :
      let point := fun y : D => c+(s:ℝ) • y
      let raw : D → PulseProfileBudget.Raw V m := fun x =>
        (p x,(fun i => weights i x),(fun i => weights i x • v i x),b x)
      let k := pulseAcceleration p weights v
      let next := PulsePhysicalStage.physicalMap F (2*Real.pi) k b ψ s μ
      (∀ y ∈ O, ∑ i, weights i (point y) = 1) →
      (∀ y ∈ O, let x := point y
        p x ∈ PolarGap.firstJetNormal (fderiv ℝ F x) ∧
        ∀ i, weights i x ≠ 0 → v i x ∈ PolarGap.firstJetNormal (fderiv ℝ F x)) →
      (∀ y ∈ O, ∀ z w : D, let x := point y
        inner ℝ (model x z w) (p x) = 0 ∧
        ∀ i, weights i x ≠ 0 → inner ℝ (model x z w) (v i x) = 0) →
      let mat := fun x => (raw x,TangentPrimitive.coefficient F (fderiv ℝ ψ) x)
      let u := mat ∘ point
      let θ := nativePhase ψ c s
      let joint := fun y => jointPosition (u y,θ y)
      let slow := materialPart jointPosition u θ
      let fast := angularPart jointPosition u θ
      let Z := (ContinuousLinearMap.fst ℝ V V) ∘ joint
      let Y := (ContinuousLinearMap.snd ℝ V V) ∘ joint
      let SN := pairFst ∘ slow
      let SY := pairSnd ∘ slow
      let FN := pairFst ∘ fast
      let FY := pairSnd ∘ fast
      let A := (fderiv ℝ F) ∘ point
      let NZ := fderiv ℝ Z
      let WY := fderiv ℝ Y
      let Erow := (oldError F L model) ∘ point
      let inc := metricIncrement F next c s
      let mean := (debit k b ψ) ∘ point
      DifferentiableOn ℝ Z O → DifferentiableOn ℝ Y O → EqOn NZ (SN+FN) O → EqOn WY (SY+FY) O →
      EqOn ((μ^2)⁻¹ • inc - mean) (paidTerms μ Z Erow A SN FN SY NZ WY) O := by
  intro point raw k next hsum hn hm mat u θ joint slow fast Z Y SN SY FN FY A NZ WY Erow inc mean
    rZ rY dz dy
  have aff : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul _)
  have actualZ (y : D) : Z y = b (point y) • twicePrimitive (2*Real.pi)
      (fun z => k (point y,z)) (θ y) :=
    congrArg Prod.fst (positions_actual (p (point y)) (fun i => weights i (point y))
      (fun i => v i (point y)) (b (point y)) (mat (point y)).2 (θ y))
  have actualY (y : D) : Y y = tangentProfile (2*Real.pi) (fun z => k (point y,z))
      (b (point y)) (θ y) • TangentPrimitive.coefficient F (fderiv ℝ ψ) (point y) :=
    congrArg Prod.snd (positions_actual (p (point y)) (fun i => weights i (point y))
      (fun i => v i (point y)) (b (point y)) (mat (point y)).2 (θ y))
  intro y hy
  apply ContinuousLinearMap.ext
  intro z
  apply ContinuousLinearMap.ext
  intro w
  let P := nativePosition F c s
  have reg := hF.contDiffAt (hΩ.mem_nhds (hmap hy))
  have dP : DifferentiableAt ℝ P y := by
    change DifferentiableAt ℝ (fun z : D => (s:ℝ)⁻¹ • (F (point z) - F c)) y
    have chain : DifferentiableAt ℝ (F ∘ point) y :=
      (reg.differentiableAt (by simp)).comp y (aff.differentiable (by simp) y)
    exact (chain.sub_const (F c)).const_smul ((s:ℝ)⁻¹)
  have dF : fderiv ℝ P y = A y := fderiv_nativePosition F c s y (reg.differentiableAt (by simp))
  have phase : fderiv ℝ θ y = fderiv ℝ ψ (point y) :=
    fderiv_nativePhase ψ c s y ((hψ.contDiffAt (hΩ.mem_nhds (hmap hy))).differentiableAt (by simp))
  have old := old_charge F model p weights v b ψ c s μ L hO hΩ hmap hF hμ hL hslope
    hn hm Z rZ actualZ y hy z w
  change μ⁻¹*(inner ℝ (fderiv ℝ P y z) (NZ y w) + inner ℝ (NZ y z) (fderiv ℝ P y w)) =
    -2*normalHessianPair (Z y) (Erow y) z w at old
  rw [dF] at old
  have fastDebit : inner ℝ (FN y z) (FN y w) +
      inner ℝ (A y z) (FY y w) + inner ℝ (FY y z) (A y w) = mean y z w := by
    let x := point y
    let vert := fderiv ℝ jointPosition (mat x, θ y) ((0,1):Materials V m × ℝ)
    change inner ℝ ((fderiv ℝ θ y z) • vert.1) ((fderiv ℝ θ y w) • vert.1) +
      inner ℝ (A y z) ((fderiv ℝ θ y w) • vert.2) +
      inner ℝ ((fderiv ℝ θ y z) • vert.2) (A y w) =
      b x^2*energy (2*Real.pi) (fun t => k (x,t)) * ((fderiv ℝ ψ x z)*(fderiv ℝ ψ x w))
    rw [phase]
    rw [← mul_assoc (b x^2*energy (2*Real.pi) (fun t => k (x,t)))]
    exact sym_payment (A y) (fderiv ℝ ψ x) (p x) (fun i => weights i x) (fun i => v i x)
      (b x) (θ y) B a ha (reserve x (hmap hy)) (hsum y hy) z w
  have exp := physical_expansion F p weights v b ψ c s μ Z Y y z w actualZ actualY
    dP ((rZ y hy).differentiableAt (hO.mem_nhds hy)) ((rY y hy).differentiableAt (hO.mem_nhds hy))
  change inc y z w =
    μ*(inner ℝ (fderiv ℝ P y z) (NZ y w)+inner ℝ (NZ y z) (fderiv ℝ P y w)) +
    μ^2*(inner ℝ (NZ y z) (NZ y w)+inner ℝ (fderiv ℝ P y z) (WY y w)+
      inner ℝ (WY y z) (fderiv ℝ P y w)) +
    μ^3*(inner ℝ (NZ y z) (WY y w)+inner ℝ (WY y z) (NZ y w))+
    μ^4*inner ℝ (WY y z) (WY y w) at exp
  rw [dF] at exp
  exact collect_slot μ hμ (inc y z w) (mean y z w)
    (normalHessianPair (Z y) (Erow y) z w) (A y) (NZ y) (WY y) (SN y) (FN y)
    (SY y) (FY y) z w (dz hy) (dy hy) old fastDebit exp

private theorem undivide_metric_price {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O) (μ C : ℝ) (hμ : 0<μ)
    (inc mean : D → W) (normalized : JetBudget J nativeScale O S ((μ^2)⁻¹ • inc - mean) C) :
    JetBudget J nativeScale O S (inc - μ^2 • mean) (μ^2*C) := by
  have priced := JetBudget.const_smul hO hSO (μ^2) normalized
  rw [abs_of_nonneg (sq_nonneg μ)] at priced
  refine budget_congr hO hSO ?_ priced
  intro y _
  change inc y - μ^2 • mean y = μ^2 • ((μ^2)⁻¹ • inc y - mean y)
  rw [smul_sub,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hμ.ne'),one_smul]

/-- Uniform original-width price of one physical spare pulse. The raw jet
table contains the weighted weak vectors. At a zero weight neither a jet
nor a choice of the unweighted weak direction enters the bound. -/
theorem exists_physical_pulse_metric_budget (J m : ℕ) (ψ : D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R E₀ : ℝ) (ha : 0<a) (hR : 0≤R) (hE : 0≤E₀) :
    ∃ C > (0:ℝ), ∀ (F p : D → V) (weights : Fin m → D → ℝ) (v : Fin m → D → V)
      (b : D → ℝ) (model : D → Hess) (c : D) (s r : Scale) (L μ e : ℝ) (O S : Set D),
      let point := fun y : D => c+(s:ℝ) • y
      let raw : D → PulseProfileBudget.Raw V m := fun x =>
        (p x,(fun i => weights i x),(fun i => weights i x • v i x),b x)
      let k := pulseAcceleration p weights v
      let next := PulsePhysicalStage.physicalMap F (2*Real.pi) k b ψ s μ
      IsOpen O → S ⊆ O → MapsTo point O Ω → MapsTo point S K →
      (s:ℝ)≤r → (r:ℝ)≤1 → 0<L → μ=L*(s:ℝ) → μ≤1 → 0≤e →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+1) r (point '' S) (fderiv ℝ F) R →
      WeightedJetBound (J+1) r (point '' S) raw R →
      JetBudget J r Ω (point '' S) (oldError F L model) (E₀*e) →
      (∀ y ∈ O, ∑ i, weights i (point y) = 1) →
      (∀ y ∈ O, let x := point y
        p x ∈ PolarGap.firstJetNormal (fderiv ℝ F x) ∧
        ∀ i, weights i x ≠ 0 → v i x ∈ PolarGap.firstJetNormal (fderiv ℝ F x)) →
      (∀ y ∈ O, ∀ z w : D, let x := point y
        inner ℝ (model x z w) (p x) = 0 ∧
        ∀ i, weights i x ≠ 0 → inner ℝ (model x z w) (v i x) = 0) →
      let inc := metricIncrement F next c s
      let mean := (debit k b ψ) ∘ point
      let cost := C*(e+(s:ℝ)/r+μ)
      JetBudget J nativeScale O S ((μ^2)⁻¹ • inc - mean) cost ∧
        JetBudget J nativeScale O S (inc - μ^2 • mean) (μ^2*cost) := by
  classical
  obtain ⟨M,hM,buyMat⟩ := exists_material_lift_price (n:=n) (N:=N)
    J m ψ K Ω hK hΩ hKΩ hψ B a R ha hR
  obtain ⟨H,hH,buyJoint⟩ := exists_joint_prices (jD:=N) J m ψ K Ω hK hΩ hKΩ hψ M hM.le
  refine ⟨metricPrice J R H E₀,by unfold metricPrice; positivity,?_⟩
  intro F p weights v b model c s r L μ e O S point raw k next hO hSO hmap hobs hsr hr₁ hL
    hslope hμ₁ he hF hraw reserve bdF bdRaw bErr hsum hn hm inc mean cost
  let t := (s:ℝ)/(r:ℝ)
  have ht : 0≤t := by exact div_nonneg s.property.le r.property.le
  have ht₁ : t≤1 := (div_le_one r.property).2 hsr
  have hμ : 0<μ := by rw [hslope]; exact mul_pos hL s.property
  let mat := fun x => (raw x,TangentPrimitive.coefficient F (fderiv ℝ ψ) x)
  let u := mat ∘ point
  let θ := nativePhase ψ c s
  let joint := fun y => jointPosition (u y,θ y)
  let slow := materialPart jointPosition u θ
  let fast := angularPart jointPosition u θ
  let Z := (ContinuousLinearMap.fst ℝ V V) ∘ joint
  let Y := (ContinuousLinearMap.snd ℝ V V) ∘ joint
  let SN := pairFst ∘ slow
  let SY := pairSnd ∘ slow
  let FN := pairFst ∘ fast
  let FY := pairSnd ∘ fast
  let A := (fderiv ℝ F) ∘ point
  let NZ := fderiv ℝ Z
  let WY := fderiv ℝ Y
  let Erow := (oldError F L model) ∘ point
  obtain ⟨rMat,bMat⟩ := buyMat F raw c s r S hobs hr₁ hF hraw reserve bdF bdRaw
  obtain ⟨bJoint,bSlow,bFast,velocity⟩ :=
    buyJoint c s r O S mat hO hSO hmap hobs hsr hr₁ rMat bMat
  have aff : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul _)
  have rθ : ContDiffOn ℝ ∞ θ O := (hψ.comp aff.contDiffOn hmap).const_smul _
  have rJoint : ContDiffOn ℝ ∞ joint O :=
    (jointPosition_smooth (jD:=N) m).comp_contDiffOn ((rMat.comp aff.contDiffOn hmap).prodMk rθ)
  obtain ⟨rZ,rY,dz,dy,bZ,bSN,bSY,bFN,bNZ,bWY⟩ :=
    projected_joint_estimates J O S hO hSO joint slow fast H t hH ht₁ rJoint bJoint bSlow bFast velocity
  have bA : JetBudget J nativeScale O S A R := by
    apply pull_old c s r hsr hmap
    have dfSmooth : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω :=
      hF.fderiv_of_isOpen hΩ (m:=∞) (by simp)
    exact ⟨dfSmooth.of_le (by simp),hR,fun j hj => bdF.2 j (by omega)⟩
  have bE := pull_old c s r hsr hmap (oldError F L model) (E₀*e) bErr
  have price := terms_budget J O S hO hSO R H E₀ e t μ hR hH.le hE he ht ht₁ hμ.le hμ₁
    Z Erow A SN FN SY NZ WY bZ bE bA bSN bFN bSY bNZ bWY
  have represented := physical_pulse_payment F p weights v b ψ model c s L μ B a O Ω
    hO hΩ hmap hF hψ ha hL hμ hslope reserve hsum hn hm rZ rY dz dy
  have normalized : JetBudget J nativeScale O S ((μ^2)⁻¹ • inc-mean) cost :=
    budget_congr hO hSO represented price
  exact ⟨normalized,undivide_metric_price (W:=Form) hO hSO μ cost hμ inc mean normalized⟩

section ActualPulseHistory

open Manifold CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing

variable {Mₕ : Type*} [TopologicalSpace Mₕ] [ChartedSpace (E n) Mₕ]
  [IsManifold 𝓘(ℝ,E n) ∞ Mₕ]

/-- Identify the two chart slots of the actual history using the coordinate
representatives of its maps and the actual debit. The local map identities
hold on the physical open set and hence identify both differentials. -/
private theorem actual_stage_coordinate_identity
    (F : ℕ → Mₕ → E (criticalDim n)) (H : ℕ → Phase1.CovariantTwoTensorField n Mₕ)
    (slope : ℕ → ℝ) (i : ℕ) (e : OpenPartialHomeomorph Mₕ (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ Mₕ)
    (old next : E n → E (criticalDim n)) (mean : E n → Form) (c : E n) (s : Scale)
    (μ : ℝ) (hμ : 0 < μ) (hSlope : slope i = μ) (Ω O : Set (E n))
    (hΩ : IsOpen Ω) (hchart : Ω ⊆ e.target)
    (hmap : MapsTo (fun y : E n => c+(s:ℝ) • y) O Ω)
    (hOld : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (F i))
    (hNew : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (F (i+1)))
    (gOld : EqOn (F i ∘ (e.symm : E n → Mₕ)) old Ω)
    (gNew : EqOn (F (i+1) ∘ (e.symm : E n → Mₕ)) next Ω)
    (hDebit : ∀ y ∈ O, ∀ v w : E n, chartTensorField e (fun x => (H i x).toLinearMap₁₂)
      (c+(s:ℝ) • y) v w = μ^2 * mean (c+(s:ℝ) • y) v w) :
    EqOn (fun y => chartTensorField e (ActualMetricHistory.stageError F H slope i) (c+(s:ℝ) • y))
      ((μ^2)⁻¹ • metricIncrement old next c s - mean ∘ fun y : E n => c+(s:ℝ) • y) O := by
  intro y hy
  let z := c+(s:ℝ) • y
  have hz : z ∈ Ω := hmap hy
  let de := inverseChartTangent e z
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have pair (G : Mₕ → E (criticalDim n)) (g : E n → E (criticalDim n))
      (hG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ G)
      (same : EqOn (G ∘ (e.symm : E n → Mₕ)) g Ω) :
      inducedMetric (I := 𝓘(ℝ,E n)) G (e.symm z) (de v) (de w) =
        inner ℝ (fderiv ℝ g z v) (fderiv ℝ g z w) := by
    have hd := (same.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
    simp only [← hd,fderiv_chart_repr_apply G e he (hchart hz)
      (hG.contMDiffAt.mdifferentiableAt (by simp))] <;> rfl
  have paid := hDebit y hy v w
  change H i (e.symm z) (de v) (de w) = μ^2 * mean z v w at paid
  change ((slope i)^2)⁻¹ *
    (inducedMetric (I:=𝓘(ℝ,E n)) (F (i+1)) (e.symm z) (de v) (de w) -
     inducedMetric (I:=𝓘(ℝ,E n)) (F i) (e.symm z) (de v) (de w) -
     H i (e.symm z) (de v) (de w)) =
    (μ^2)⁻¹ * (inner ℝ (fderiv ℝ next z v) (fderiv ℝ next z w) -
      inner ℝ (fderiv ℝ old z v) (fderiv ℝ old z w)) - mean z v w
  rw [hSlope,pair (F (i+1)) next hNew gNew,pair (F i) old hOld gOld,paid]
  rw [mul_sub,← mul_assoc (μ^2)⁻¹ (μ^2) (mean z v w),
    inv_mul_cancel₀ (pow_ne_zero 2 hμ.ne'),one_mul]

end ActualPulseHistory

open Bundle Manifold Convergence.Smoothing

/-- The same prepaid pulse estimate for two actual consecutive maps. The
physical representatives may agree with their chart maps on a smaller open
set containing this sampled window. The debit is tested in the two genuine
inverse-chart tangent directions. -/
theorem exists_actual_pulse_stage_metric_budget (J m : ℕ) (ψ : D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (B a R E₀ : ℝ) (ha : 0<a) (hR : 0≤R) (hE : 0≤E₀) :
    ∃ C > (0:ℝ), ∀ (F p : D → E (criticalDim n)) (weights : Fin m → D → ℝ) (v : Fin m → D → E (criticalDim n))
      (b : D → ℝ) (model : D → D →L[ℝ] D →L[ℝ] E (criticalDim n)) (c : D) (s r : Scale) (L μ e : ℝ) (O S : Set D),
      let point := fun y : D => c+(s:ℝ) • y
      let raw : D → PulseProfileBudget.Raw (E (criticalDim n)) m := fun x =>
        (p x,(fun i => weights i x),(fun i => weights i x • v i x),b x)
      let k := pulseAcceleration p weights v
      let next := PulsePhysicalStage.physicalMap F (2*Real.pi) k b ψ s μ
      IsOpen O → S ⊆ O → MapsTo point O Ω → MapsTo point S K →
      (s:ℝ)≤r → (r:ℝ)≤1 → 0<L → μ=L*(s:ℝ) → μ≤1 → 0≤e →
      ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x ∈ Ω, fderiv ℝ F x ∈ FirstJetClass.firstJets B a) →
      WeightedJetBound (J+1) r (point '' S) (fderiv ℝ F) R →
      WeightedJetBound (J+1) r (point '' S) raw R →
      JetBudget J r Ω (point '' S) (oldError F L model) (E₀*e) →
      (∀ y ∈ O, ∑ i, weights i (point y) = 1) →
      (∀ y ∈ O, let x := point y
        p x ∈ PolarGap.firstJetNormal (fderiv ℝ F x) ∧
        ∀ i, weights i x ≠ 0 → v i x ∈ PolarGap.firstJetNormal (fderiv ℝ F x)) →
      (∀ y ∈ O, ∀ z w : D, let x := point y
        inner ℝ (model x z w) (p x) = 0 ∧
        ∀ i, weights i x ≠ 0 → inner ℝ (model x z w) (v i x) = 0) →
      let inc := metricIncrement F next c s
      let mean := (debit k b ψ) ∘ point
      let cost := C*(e+(s:ℝ)/r+μ)
      ∀ (Mfd : Type*) [TopologicalSpace Mfd] [ChartedSpace D Mfd] [IsManifold 𝓘(ℝ,D) ∞ Mfd],
      ∀ (maps : ℕ → Mfd → E (criticalDim n)) (H : ℕ → Phase1.CovariantTwoTensorField n Mfd)
        (slope : ℕ → ℝ) (i : ℕ) (chart : OpenPartialHomeomorph Mfd D),
      chart ∈ IsManifold.maximalAtlas 𝓘(ℝ,D) ∞ Mfd → slope i = μ →
      ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E (criticalDim n)) ∞ (maps i) →
      ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E (criticalDim n)) ∞ (maps (i+1)) →
      ∀ U : Set D, IsOpen U → U ⊆ chart.target → MapsTo point O U →
      EqOn (maps i ∘ (chart.symm : D → Mfd)) F U →
      EqOn (maps (i+1) ∘ (chart.symm : D → Mfd)) next U →
      (∀ y ∈ O, ∀ z w : D, chartTensorField chart (fun x => (H i x).toLinearMap₁₂)
        (point y) z w = μ^2 * mean y z w) →
      JetBudget J nativeScale O S
        (fun y => chartTensorField chart (ActualMetricHistory.stageError maps H slope i) (point y)) cost ∧
      JetBudget J nativeScale O S (inc - μ^2 • mean) (μ^2*cost) := by
  obtain ⟨C,hC,pulse⟩ := exists_physical_pulse_metric_budget (N:=criticalDim n)
    J m ψ K Ω hK hΩ hKΩ hψ B a R E₀ ha hR hE
  refine ⟨C,hC,?_⟩
  intro F p weights v b model c s r L μ e O S point raw k next hO hSO hmap hobs hsr hr₁
    hL hslope hμ₁ he hF hraw reserve bdF bdRaw bErr hsum hn hm inc mean cost
    Mfd _ _ _ maps H slope i chart hatlas hsi hprev hnext U hU hchart hwin hOld hNew hdebit
  have paid := pulse F p weights v b model c s r L μ e O S hO hSO hmap hobs hsr hr₁
    hL hslope hμ₁ he hF hraw reserve bdF bdRaw bErr hsum hn hm
  have hμ : 0<μ := by rw [hslope]; exact mul_pos hL s.property
  have same := actual_stage_coordinate_identity maps H slope i chart hatlas F next
    (debit k b ψ) c s μ hμ hsi U O hU hchart hwin hprev hnext hOld hNew hdebit
  exact ⟨budget_congr hO hSO same paid.1,paid.2⟩

end CriticalEmbedding.Installation.PulseStageMetricBudget
