import CriticalEmbedding.Installation.ParameterizedTangent
import CriticalEmbedding.Installation.PulseEnergy
import CriticalEmbedding.Installation.PulseTransport

/-! # The actual pulse position and its complete velocity Gram

Fixed paper TeX 2057–2063. The normal position uses the literal twice
periodic primitive of one jointly smooth acceleration. The slow slot
retains both the amplitude derivative and the material derivative of that
same primitive. No condition is placed on an artificial error field.
-/

noncomputable section
open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PulsePrimitive
open CriticalEmbedding.Installation.PulseCompanion

namespace CriticalEmbedding.Installation.PulseStage

variable {E : Type} {V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def profile (T : ℝ) (K : E × ℝ → V) (q : E × ℝ) : V :=
  twicePrimitive T (fun t => K (q.1,t)) q.2

def companion (T : ℝ) (K : E × ℝ → V) (a : E → ℝ) (q : E × ℝ) : ℝ :=
  tangentProfile T (fun t => K (q.1,t)) (a q.1) q.2

def normalPosition (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ) (x : E) : V :=
  a x • profile T K (x,θ x)

def slowVelocity (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ) (x v : E) : V :=
  a x • fderiv ℝ (profile T K) (x,θ x) (v,0) +
    fderiv ℝ a x v • profile T K (x,θ x)

def fastVelocity (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ) (x v : E) : V :=
  (a x*fderiv ℝ θ x v) • periodicPrimitive T (fun t => K (x,t)) (θ x)

def slowGram (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ) (x v w : E) : ℝ :=
  inner ℝ (fastVelocity T K a θ x v) (slowVelocity T K a θ x w) +
    inner ℝ (slowVelocity T K a θ x v) (fastVelocity T K a θ x w) +
    inner ℝ (slowVelocity T K a θ x v) (slowVelocity T K a θ x w)

/-- Both actual integral fields are jointly smooth on the ordinary model. -/
theorem profiles_contDiff [FiniteDimensional ℝ E] (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V)
    (hK : ContDiff ℝ ∞ K) (a : E → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (profile T K) ∧ ContDiff ℝ ∞ (companion T K a) := by
  have hto : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E × ℝ) ∞
      (fun q : E × ℝ => (q.1,q.2)) := contMDiff_fst.prodMk_space contMDiff_snd
  have hfrom : ContMDiff 𝓘(ℝ,E × ℝ) (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) ∞
      (fun q : E × ℝ => (q.1,q.2)) :=
    contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  have hk : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞ K :=
    hK.contMDiff.comp hto
  have hu := PulseParameter.twicePrimitive_joint_contMDiff T hT K hk
  have hh := PulseEnergy.tangentProfile_joint_contMDiff T hT K hk a ha.contMDiff
  exact ⟨(hu.comp hfrom).contDiff,(hh.comp hfrom).contDiff⟩

/-- Integration stays in the actual complete normal fibre; it does not
require a choice of any global frame. -/
theorem profile_mem_submodule (T : ℝ) (K : ℝ → V) (S : Submodule ℝ V)
    [CompleteSpace S] (hK : ∀ t, K t ∈ S) (θ : ℝ) :
    twicePrimitive T K θ ∈ S := by
  let k : ℝ → S := fun t => ⟨K t,hK t⟩
  have h := PulseTransport.twicePrimitive_isometry S.subtypeₗᵢ T k θ
  change twicePrimitive T K θ = _ at h
  rw [h]
  exact (twicePrimitive T k θ).property

/-- The vertical derivative is the true first periodic primitive. -/
theorem profile_vertical_derivative (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V)
    (x : E) (θ : ℝ) (hu : DifferentiableAt ℝ (profile T K) (x,θ))
    (hK : Continuous (fun t => K (x,t)))
    (hp : Function.Periodic (fun t => K (x,t)) T)
    (hm : periodMean T (fun t => K (x,t)) = 0) :
    fderiv ℝ (profile T K) (x,θ) (0,1) = periodicPrimitive T (fun t => K (x,t)) θ := by
  have hd := hu.hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_const θ x).prodMk (hasDerivAt_id θ))
  have ht := twicePrimitive_hasDerivAt T hT (fun t => K (x,t)) hK hp hm θ
  exact hd.unique ht

omit [CompleteSpace V] in
theorem normalPosition_differentiableAt (T : ℝ) (K : E × ℝ → V) (a θ : E → ℝ)
    (x : E) (hu : DifferentiableAt ℝ (profile T K) (x,θ x))
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x) :
    DifferentiableAt ℝ (normalPosition T K a θ) x := by
  have hc := hu.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hθ.hasFDerivAt)
  have hr : DifferentiableAt ℝ (fun y => profile T K (y,θ y)) x := hc.differentiableAt
  exact ha.smul hr

/-- The complete derivative keeps the material and angular variables distinct. -/
theorem normalPosition_fderiv (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V)
    (a θ : E → ℝ) (x v : E)
    (hu : DifferentiableAt ℝ (profile T K) (x,θ x))
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (hK : Continuous (fun t => K (x,t)))
    (hp : Function.Periodic (fun t => K (x,t)) T)
    (hm : periodMean T (fun t => K (x,t)) = 0) :
    fderiv ℝ (normalPosition T K a θ) x v =
      fastVelocity T K a θ x v + slowVelocity T K a θ x v := by
  have hc := hu.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hθ.hasFDerivAt)
  simp only [id_eq] at hc
  have hr : DifferentiableAt ℝ (fun y => profile T K (y,θ y)) x := hc.differentiableAt
  change fderiv ℝ (fun y => a y • profile T K (y,θ y)) x v = _
  have hdf : fderiv ℝ (fun y => profile T K (y,θ y)) x =
      (fderiv ℝ (profile T K) (x,θ x)).comp
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ θ x)) := hc.fderiv
  rw [fderiv_fun_smul ha hr,hdf]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  have hv : (v,fderiv ℝ θ x v) = (v,(0:ℝ)) +
      (fderiv ℝ θ x v) • ((0:E),(1:ℝ)) := by ext <;> simp
  rw [hv,map_add,map_smul,profile_vertical_derivative T hT K x (θ x) hu hK hp hm]
  simp only [smul_add,smul_smul,fastVelocity,slowVelocity]
  abel

/-- All ordered fast/slow products, including the whole slow self-product. -/
theorem normalPosition_gram (T : ℝ) (hT : T ≠ 0) (K : E × ℝ → V)
    (a θ : E → ℝ) (x v w : E)
    (hu : DifferentiableAt ℝ (profile T K) (x,θ x))
    (ha : DifferentiableAt ℝ a x) (hθ : DifferentiableAt ℝ θ x)
    (hK : Continuous (fun t => K (x,t)))
    (hp : Function.Periodic (fun t => K (x,t)) T)
    (hm : periodMean T (fun t => K (x,t)) = 0) :
    inner ℝ (fderiv ℝ (normalPosition T K a θ) x v)
      (fderiv ℝ (normalPosition T K a θ) x w) =
      (a x)^2*speedSquare T (fun t => K (x,t)) (θ x)*
        fderiv ℝ θ x v*fderiv ℝ θ x w + slowGram T K a θ x v w := by
  rw [normalPosition_fderiv T hT K a θ x v hu ha hθ hK hp hm,
    normalPosition_fderiv T hT K a θ x w hu ha hθ hK hp hm]
  simp only [inner_add_left,inner_add_right,slowGram]
  simp only [fastVelocity,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,speedSquare]
  ring

#print axioms profiles_contDiff
#print axioms profile_mem_submodule
#print axioms profile_vertical_derivative
#print axioms normalPosition_differentiableAt
#print axioms normalPosition_fderiv
#print axioms normalPosition_gram

end CriticalEmbedding.Installation.PulseStage
