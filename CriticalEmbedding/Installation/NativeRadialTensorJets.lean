import CriticalEmbedding.Installation.NativeAccelerationJets

/-! # True vector-valued radial Hessian error in all finite grades -/

noncomputable section
open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleAcceleration CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.Installation.NativeRadialTensorJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Hess" => D →L[ℝ] D →L[ℝ] V

private local instance firstNorm : NormedAddCommGroup (D →L[ℝ] V) := inferInstance
private local instance firstSpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance secondNorm : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance secondSpace : NormedSpace ℝ Hess := inferInstance

/-- The complete vector-valued radial Hessian residual of the same circle.
The angular covector is used in both independent tangent inputs. -/
def radialError (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (x : D) : Hess :=
  let k := fderiv ℝ θ x
  let B := (μ*a x) • primitiveCircle (θ x) (e x) (p x)
  fderiv ℝ (fderiv ℝ (circlePosition a θ e p μ)) x - k.smulRight (k.smulRight B)

theorem radialError_apply (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (x v w : D) :
    radialError a θ e p μ x v w = hessian (circlePosition a θ e p μ) x v w -
      (μ*a x*fderiv ℝ θ x v*fderiv ℝ θ x w) • primitiveCircle (θ x) (e x) (p x) := by
  simp only [radialError,sub_apply,ContinuousLinearMap.smulRight_apply,smul_apply,smul_smul]
  congr 2
  ring

theorem radialError_contDiffOn (J : ℕ) (O : Set D) (hO : IsOpen O) (a θ : D → ℝ) (e p : D → V)
    (μ : ℝ) (ha : ContDiffOn ℝ (J+2 : ℕ) a O) (hθ : ContDiffOn ℝ (J+2 : ℕ) θ O)
    (he : ContDiffOn ℝ (J+2 : ℕ) e O) (hp : ContDiffOn ℝ (J+2 : ℕ) p O) :
    ContDiffOn ℝ J (radialError a θ e p μ) O := by
  have hz : ContDiffOn ℝ (J+2 : ℕ) (circlePosition a θ e p μ) O :=
    (contDiffOn_const.mul ha).smul ((hθ.cos.smul he).add (hθ.sin.smul hp))
  have hd : ContDiffOn ℝ (J+1 : ℕ) (fderiv ℝ (circlePosition a θ e p μ)) O :=
    hz.fderiv_of_isOpen hO (by norm_num [Nat.cast_add,add_assoc])
  have hJ : (J : ℕ∞ω) ≤ (J+2 : ℕ) := by exact_mod_cast (show J ≤ J+2 by omega)
  have hK : ContDiffOn ℝ J (fderiv ℝ θ) O :=
    hθ.fderiv_of_isOpen hO (by exact_mod_cast (show J+1 ≤ J+2 by omega))
  have hb : ContDiffOn ℝ J (fun x => (μ*a x) • primitiveCircle (θ x) (e x) (p x)) O :=
    (contDiffOn_const.mul (ha.of_le hJ)).smul ((((hθ.of_le hJ).cos).smul (he.of_le hJ)).add
      (((hθ.of_le hJ).sin).smul (hp.of_le hJ)))
  have hinner := ((ContinuousLinearMap.smulRightL ℝ D V).contDiff.comp_contDiffOn hK).clm_apply hb
  exact (hd.fderiv_of_isOpen hO (by simp)).sub
    (((ContinuousLinearMap.smulRightL ℝ D (D →L[ℝ] V)).contDiff.comp_contDiffOn hK).clm_apply hinner)

/-- Unit vectors in the two inputs determine the spatial jet norm of the whole
bilinear map with vector output. No basis or dimension factor is needed. -/
theorem vector_tensor_jet_bound (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (f : D → Hess) (hf : ContDiffOn ℝ J f O) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ v w : D, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → WeightedJetBound J nativeScale S (fun x => f x v w) C) :
    WeightedJetBound J nativeScale S f C := by
  refine ⟨hC,?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hfx := (hf.contDiffAt (hO.mem_nhds (hSO hx))).of_le hj'
  simp only [one_pow,one_mul]
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro m
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  let L := (ContinuousLinearMap.apply ℝ V w).comp (ContinuousLinearMap.apply ℝ (D →L[ℝ] V) v)
  have h := congrArg (fun B => B m) (L.iteratedFDeriv_comp_left hfx le_rfl)
  change (iteratedFDeriv ℝ j (fun y => f y v w) x) m = (iteratedFDeriv ℝ j f x m) v w at h
  rw [← h]
  have hb : ‖iteratedFDeriv ℝ j (fun y => f y v w) x‖ ≤ C := by
    simpa [nativeScale] using (hc v w hv.le hw.le).2 j hj x hx
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (by positivity))

/-- The raw positive native derivatives of the two weighted columns and
all phase derivatives beyond the first carry t. Hence the entire residual
tensor costs |mu| t with a preassigned class constant. -/
theorem radialError_jets (J : ℕ) (R T : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∃ K > 0, ∀ (μ t : ℝ), 0 ≤ t → ∀ (O S : Set D), IsOpen O → S ⊆ O →
    ∀ (a θ : D → ℝ) (e p : D → V),
    ContDiffOn ℝ (J+2 : ℕ) a O → ContDiffOn ℝ (J+2 : ℕ) θ O →
    ContDiffOn ℝ (J+2 : ℕ) e O → ContDiffOn ℝ (J+2 : ℕ) p O →
    WeightedJetBound J nativeScale S (fun y => Real.cos (θ y)) R →
    WeightedJetBound J nativeScale S (fun y => Real.sin (θ y)) R →
    positiveJets J S θ R → (∀ j ≤ J, ∀ y ∈ S, ‖iteratedFDeriv ℝ (j+2) θ y‖ ≤ t*R) →
    let E := fun y => a y • e y
    let Q := fun y => a y • p y
    WeightedJetBound J nativeScale S E T → WeightedJetBound J nativeScale S Q T →
    positiveJets (J+1) S E (t*T) → positiveJets (J+1) S Q (t*T) →
    JetBudget J nativeScale O S (radialError a θ e p μ) (|μ| * K*t) := by
  let C := 3*((2:ℝ)^J)^2*R^2*T+2^J*R*T
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨1+2*C,by positivity,?_⟩
  intro μ t ht O S hO hSO a θ e p ha hθ he hp bcos bsin dθ ddθ E Q bE bQ dE dQ
  have hJ : (J : ℕ∞ω) ≤ (J+2 : ℕ) := by exact_mod_cast (show J ≤ J+2 by omega)
  have h2 : (2 : ℕ∞ω) ≤ (J+2 : ℕ) := by exact_mod_cast (show 2 ≤ J+2 by omega)
  have be : JetBudget J nativeScale O S E T := ⟨(ha.smul he).of_le hJ,bE⟩
  have bp : JetBudget J nativeScale O S Q T := ⟨(ha.smul hp).of_le hJ,bQ⟩
  have bc : JetBudget J nativeScale O S (Real.cos ∘ θ) R := ⟨(hθ.of_le hJ).cos,bcos⟩
  have bs : JetBudget J nativeScale O S (Real.sin ∘ θ) R := ⟨(hθ.of_le hJ).sin,bsin⟩
  have bn : JetBudget J nativeScale O S ((fun z => -Real.sin z) ∘ θ) R := by
    have h : ((fun z => -Real.sin z) ∘ θ) = (-1:ℝ) • (Real.sin ∘ θ) := by funext x; simp
    rw [h]
    exact JetBudget.le (JetBudget.const_smul hO hSO (-1:ℝ) bs) (by norm_num)
  have smooth := radialError_contDiffOn J O hO a θ e p μ ha hθ he hp
  refine ⟨smooth,vector_tensor_jet_bound J O S hO hSO _ smooth _ (by positivity) ?_⟩
  intro v w hv hw
  have left := angularSlow_jets J O S hO hSO Real.cos (fun z => -Real.sin z) θ E v w hv hw R T t ht
    bc bn hθ dθ ddθ (ha.smul he) be dE
  have right := angularSlow_jets J O S hO hSO Real.sin Real.cos θ Q v w hv hw R T t ht
    bs bc hθ dθ ddθ (ha.smul hp) bp dQ
  let slow := fun x => angularSlow Real.cos (fun z => -Real.sin z) θ E x v w +
    angularSlow Real.sin Real.cos θ Q x v w
  have sum : JetBudget J nativeScale O S slow (t*C+t*C) := JetBudget.add hO hSO left right
  have scaled := JetBudget.const_smul hO hSO (-μ) sum
  have fee : |-μ| * (t*C+t*C) ≤ |μ| * (1+2*C)*t := by
    rw [abs_neg]
    nlinarith [mul_nonneg (abs_nonneg μ) ht]
  have bound := (JetBudget.le scaled fee).2
  refine ⟨bound.1,?_⟩
  intro j hj x hx
  have eq : (fun y => radialError a θ e p μ y v w) =ᶠ[𝓝 x] (-μ) • slow := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy
    rw [radialError_apply,circle_hessian a θ e p μ O hO (ha.of_le h2) (hθ.of_le h2) (he.of_le h2) (hp.of_le h2) y v w hy]
    simp only [sub_sub_cancel_left,Pi.smul_apply,neg_smul]
    rfl
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact bound.2 j hj x hx

end CriticalEmbedding.Installation.NativeRadialTensorJets
