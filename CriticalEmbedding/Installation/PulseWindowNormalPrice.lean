import CriticalEmbedding.Installation.PulseJointMaterialJets
import CriticalEmbedding.Installation.PulseLocalMaterialCost

/-! Weighted physical data produce the full normal pulse acceleration
price. No separate regularity of a weak direction is needed at zeros of
its weight. The actual acceleration, angle and old material point are shared. -/
noncomputable section
open scoped ContDiff
namespace CriticalEmbedding.Installation.PulseWindowNormalPrice
open PulseProfileBudget PulseMaterialHessian PulseLocalMaterialCost PulseJointMaterialJets

variable {n N m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

theorem exists_window_normal_price (R D : ℝ) (hD : 0≤D) :
    ∃ C>0, ∀ (p : E→V) (w : Fin m → E→ℝ) (v : Fin m → E→V) (a φ : E→ℝ)
      (c : E) (s r : {t:ℝ // 0<t}) (_ : (s:ℝ)≤r) (y : E),
      let x := c+(s:ℝ) • y
      let raw := fun z => (p z,(fun i=>w i z),(fun i=>w i z • v i z),a z)
      let K := fun z : E×ℝ => PulseWindowAcceleration.acceleration (p z.1) (fun i=>w i z.1) (fun i=>v i z.1) z.2
      let θ := nativePhase φ c s
      let k := fderiv ℝ φ x
      let Z := PulseStage.normalPosition (2*Real.pi) (fun q => K (c+(s:ℝ) • q.1,q.2))
        (fun z => a (c+(s:ℝ) • z)) θ
      ContDiffAt ℝ ∞ raw x → (∀ j≤2, (r:ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ R) →
      (∑ i, w i x)=1 → ContDiffAt ℝ 2 φ x → ‖k‖≤D →
      (r:ℝ)*‖fderiv ℝ (fderiv ℝ φ) x‖≤D →
      ‖fderiv ℝ (fderiv ℝ Z) y-k.smulRight (k.smulRight (a x • K (x,θ y)))‖≤ (s:ℝ)/(r:ℝ)*C := by
  obtain ⟨H,hH,price⟩ := exists_joint_material_budget (n:=n) (N:=N) (m:=m) 2 R
  refine ⟨H*(1+3*D),by positivity,?_⟩
  intro p w v a φ c s r hsr y x raw K θ k Z hraw hb hsum hφ hk hd
  let δ := (s:ℝ)/(r:ℝ)
  let q := (δ • y,θ y)
  let pt := fun z : E×ℝ => c+(r:ℝ) • z.1
  let U := jointAtRadius (2*Real.pi) K a c r
  have he : pt q = x := by
    change c+(r:ℝ) • δ • y = c+(s:ℝ) • y
    rw [smul_smul,show (r:ℝ)*δ=(s:ℝ) by dsimp [δ]; field_simp [r.property.ne']]
  have hraw' : ContDiffAt ℝ ∞ raw (pt q) := he ▸ hraw
  have hb' (j : ℕ) (hj:j≤2) : (r:ℝ)^j * ‖iteratedFDeriv ℝ j raw (pt q)‖≤R := he ▸ hb j hj
  have hull := price p w v a c r q hraw' hb'
  have h1 := hull 1 (by norm_num)
  have h2 := hull 2 (by norm_num)
  have h1' : ‖fderiv ℝ U q‖≤H := by simpa only [norm_iteratedFDeriv_one] using h1
  have h2' : ‖fderiv ℝ (fderiv ℝ U) q‖≤H := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ U),norm_iteratedFDeriv_fderiv]
    exact h2
  have hpt : ContDiffAt ℝ ∞ pt q := contDiffAt_const.add (contDiffAt_fst.const_smul _)
  let input := fun z:E×ℝ => (raw (pt z),z.2)
  have hin : ContDiffAt ℝ ∞ input q := (hraw'.comp q hpt).prodMk contDiffAt_snd
  have idU : U = Prod.fst ∘ fields ∘ input := by
    funext z
    exact (congrArg Prod.fst (fields_actual (p (pt z)) (fun i=>w i (pt z)) (fun i=>v i (pt z))
      (a (pt z)) z.2)).symm
  have hU : ContDiffAt ℝ 2 U q := by
    rw [idU]
    exact (contDiffAt_fst.comp q (fields_smooth.contDiffAt.comp q hin)).of_le (by simp)
  exact local_normal_price (2*Real.pi) (by positivity) K a φ c s r hsr y H D hH.le hD hU
    (PulseWindowAcceleration.acceleration_smooth (p x) (fun i=>w i x) (fun i=>v i x)) hφ (PulseWindowAcceleration.acceleration_periodic (p x) (fun i=>w i x) (fun i=>v i x))
    (PulseWindowAcceleration.acceleration_mean_zero (p x) (fun i=>w i x) (fun i=>v i x) hsum) h1' h2' hk hd

end CriticalEmbedding.Installation.PulseWindowNormalPrice
