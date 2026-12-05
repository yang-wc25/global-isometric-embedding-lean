import CriticalEmbedding.Installation.PulseStageHessian
import CriticalEmbedding.Installation.PulsePhysicalStage

/-! Material derivatives of the actual normal pulse in the previous
material units. Each horizontal slot contributes one factor s/r. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace CriticalEmbedding.Installation.PulseMaterialHessian
open PulseJointHessian PulseAcceleration PulsePrimitive

variable {n N : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The joint profile uses previous material units and the unscaled angle. -/
def jointAtRadius (T : ℝ) (K : E × ℝ → V) (a : E → ℝ) (c : E)
    (r : {t : ℝ // 0<t}) (z : E × ℝ) : V :=
  weighted T K a (c+(r:ℝ) • z.1,z.2)

/-- The four slow terms are genuine derivatives of the joint primitive;
δ is the ratio of the current and previous material radii. -/
def slow (U : E × ℝ → V) (q : E × ℝ) (δ : ℝ) (k : E →L[ℝ] ℝ)
    (D2 : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : V :=
  δ^2 • second U q (v,0) (w,0) +
    (δ*k w) • second U q (v,0) (0,1) +
    (δ*k v) • second U q (0,1) (w,0) + D2 v w • fderiv ℝ U q (0,1)

private def block (δ : ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  (δ • ContinuousLinearMap.fst ℝ E ℝ).prod (ContinuousLinearMap.snd ℝ E ℝ)

private theorem block_chain (U : E×ℝ → V) (δ : ℝ) (z p q : E×ℝ)
    (hu : ContDiffAt ℝ 2 U (block δ z)) :
    second (U ∘ block δ) z p q = second U (block δ z) (block δ p) (block δ q) := by
  have h := second_comp U (block δ) z p q hu (block δ).contDiff.contDiffAt
  have d : fderiv ℝ (block (n:=n) δ) = fun _=>block δ := funext (fun _=>(block δ).fderiv)
  simpa [second,d] using h

theorem dilated_reading (U : E × ℝ → V) (θ : E → ℝ) (δ : ℝ) (y v w : E)
    (hu : ContDiffAt ℝ 2 U (δ • y,θ y)) (hθ : ContDiffAt ℝ 2 θ y) :
    second (fun z => U (δ • z,θ z)) y v w =
      (fderiv ℝ θ y v*fderiv ℝ θ y w) • second U (δ • y,θ y) (0,1) (0,1) +
      slow U (δ • y,θ y) δ (fderiv ℝ θ y) (fderiv ℝ (fderiv ℝ θ) y) v w := by
  let z := (y,θ y)
  let L := block (n:=n) δ
  have huL : ContDiffAt ℝ 2 U (L z) := hu
  have h := reading_second (U ∘ L) θ y v w (huL.comp z L.contDiff.contDiffAt) hθ
  have lin : fderiv ℝ (U ∘ L) z = (fderiv ℝ U (L z)).comp L := by
    rw [fderiv_comp z (huL.differentiableAt (by norm_num)) L.differentiableAt,L.fderiv]
  change second (fun y => U (δ • y,θ y)) y v w = _ at h
  unfold slowHessian at h
  change second (fun y => U (δ • y,θ y)) y v w = _ 
  have hh (p q : E×ℝ) : second (U ∘ L) z p q = second U (L z) (L p) (L q) := block_chain U δ z p q hu
  have hor (p : E) : L (p,0) = δ • (p,(0:ℝ)) := by ext <;> simp [L,block]
  have ver : L ((0:E),(1:ℝ)) = ((0:E),(1:ℝ)) := by ext <;> simp [L,block]
  change second (fun y => U (δ • y,θ y)) y v w =
    _ • second (U ∘ L) z (0,1) (0,1) + (_ + _ + _ + _ • fderiv ℝ (U ∘ L) z (0,1)) at h
  rw [hh,hh,hh,hh,lin] at h
  simp only [ContinuousLinearMap.comp_apply,hor,ver] at h
  rw [h]
  simp only [slow,second,map_smul,smul_apply,smul_smul]
  simp only [show L z = (δ • y,θ y) from rfl]
  congr 1
  module

private theorem native_phase_second (φ : E → ℝ) (c : E) (s : {t : ℝ // 0<t}) (y v w : E)
    (hφ : ContDiffAt ℝ 2 φ (c+(s:ℝ) • y)) :
    second (nativePhase φ c s) y v w = (s:ℝ) • second φ (c+(s:ℝ) • y) v w := by
  have h := congrArg (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ => B ![v,w])
    (iteratedFDeriv_nativePhase_succ φ c s 1 y hφ)
  simpa [second, iteratedFDeriv_two_apply] using h

/-- Pure angular acceleration of the true pulse with the exact material
ratio charged in all remaining slots. The physical acceleration is tested
at the same point and the full, uncentered phase. -/
theorem native_normal_second (T : ℝ) (hT : T ≠ 0) (K : E×ℝ → V) (hK : ContDiff ℝ ∞ K)
    (a φ : E → ℝ) (ha : ContDiff ℝ ∞ a) (c : E) (s r : {t : ℝ // 0<t}) (y v w : E)
    (hφ : ContDiffAt ℝ 2 φ (c+(s:ℝ) • y))
    (hp : Function.Periodic (fun t => K (c+(s:ℝ) • y,t)) T)
    (hm : periodMean T (fun t => K (c+(s:ℝ) • y,t)) = 0) :
    let δ := (s:ℝ)/(r:ℝ)
    let x := c+(s:ℝ) • y
    let θ := nativePhase φ c s
    let U := jointAtRadius T K a c r
    let k := fderiv ℝ φ x
    second (PulseStage.normalPosition T (fun q => K (c+(s:ℝ) • q.1,q.2))
      (fun z => a (c+(s:ℝ) • z)) θ) y v w =
      (a x * k v * k w) • K (x,θ y) +
      slow U (δ • y,θ y) δ k ((s:ℝ) • fderiv ℝ (fderiv ℝ φ) x) v w := by
  intro δ x θ U k
  have rs : (r:ℝ)*δ = s := by dsimp [δ]; field_simp [r.property.ne']
  have zoom (z : E) : c+(r:ℝ) • δ • z = c+(s:ℝ) • z := by rw [smul_smul,rs]
  have hg : ContDiff ℝ ∞ (fun q : E×ℝ => (c+(r:ℝ) • q.1,q.2)) :=
    (contDiff_const.add (contDiff_fst.const_smul _)).prodMk contDiff_snd
  have hw := weighted_contDiff T hT K hK a ha
  have hu : ContDiff ℝ ∞ U := hw.comp hg
  have ht : ContDiffAt ℝ 2 θ y := (hφ.comp y (contDiffAt_const.add (contDiffAt_id.const_smul _))).const_smul _
  have dθ : fderiv ℝ θ y = k := fderiv_nativePhase φ c s y (hφ.differentiableAt (by norm_num))
  have d2θ : fderiv ℝ (fderiv ℝ θ) y = (s:ℝ) • fderiv ℝ (fderiv ℝ φ) x := by
    ext z t
    exact native_phase_second φ c s y z t hφ
  have hh := dilated_reading U θ δ y v w ((hu.of_le (by simp)).contDiffAt) ht
  have he : (fun z => U (δ • z,θ z)) = PulseStage.normalPosition T
      (fun q => K (c+(s:ℝ) • q.1,q.2)) (fun z => a (c+(s:ℝ) • z)) θ := by
    funext z
    simp only [U,jointAtRadius,weighted,PulseStage.normalPosition,PulseStage.profile,zoom]
  have hv := vertical_second U (δ • y) (θ y) ((hu.of_le (by simp)).contDiffAt)
  have hp' : (fun t => U (δ • y,t)) = (fun t => weighted T K a (x,t)) := by
    funext t
    simp only [U,jointAtRadius,zoom,x]
  rw [hp'] at hv
  rw [← vertical_second (weighted T K a) x (θ y) ((hw.of_le (by simp)).contDiffAt),
    vertical_acceleration T hT K hK a ha x (θ y) hp hm] at hv
  rw [he,dθ,d2θ,hv,smul_smul,show k v*k w*a x = a x*k v*k w by ring] at hh
  exact hh

end CriticalEmbedding.Installation.PulseMaterialHessian
