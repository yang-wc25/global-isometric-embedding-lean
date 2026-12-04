import CriticalEmbedding.Installation.NativeRadialTensorJets
import CriticalEmbedding.Installation.UniformPolar
import Smoothing.WeightedActualProjection

/-! The new normal projection kills its own tangent range. The resulting
factorization of the old tangential leakage preserves one full power of
the slope before any spatial derivative is taken. -/

noncomputable section
open scoped Topology ContDiff
open GlobalEmbedding.Paper GlobalEmbedding.Continuation
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.UniformPolar
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.Installation.NativeTangentialFactor

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

def tangentCoordinates (A : D →L[ℝ] V) : V →L[ℝ] D :=
  (A.adjoint.comp A).inverse.comp A.adjoint

def tiltOperator (A W : D →L[ℝ] V) (μ : ℝ) : V →L[ℝ] V :=
  (firstJetNormal (A+μ • W)).starProjection.comp (W.comp (tangentCoordinates A))

/-- Both projections here are those of the actual two frames. The raw
input may have arbitrary normal component. -/
theorem normal_of_old_tangent (A W : D →L[ℝ] V) (μ : ℝ) (z : V) (ha : Function.Injective A) :
    (firstJetNormal (A+μ • W)).starProjection ((LinearMap.range A.toLinearMap).starProjection z)
      = (-μ) • tiltOperator A W μ z := by
  let B := A+μ • W
  let u := tangentCoordinates A z
  have ht : (LinearMap.range A.toLinearMap).starProjection z = A u := by
    have h := congrArg (fun T : V →L[ℝ] V => T z) (normal_projection_gram_formula A ha).2.2.2
    change (LinearMap.range A.toLinearMap)ᗮ.starProjection z = z-A u at h
    rw [Submodule.starProjection_orthogonal_val] at h
    exact sub_right_injective h
  let P := (firstJetNormal B).starProjection
  have hz : P (B u) = 0 := by
    change (LinearMap.range B.toLinearMap)ᗮ.starProjection (B u) = 0
    have hm : B u ∈ LinearMap.range B.toLinearMap := ⟨u,rfl⟩
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr hm,sub_self]
  have hu : A u = B u - μ • W u := by simp [B]
  rw [ht,hu]
  change P (B u-μ • W u) = (-μ) • P (W u)
  rw [map_sub,map_smul,hz,zero_sub,neg_smul]

private theorem comp_jets {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {J : ℕ} {O : Set D} (hO : IsOpen O) {F : D → Y →L[ℝ] Z} {G : D → X →L[ℝ] Y} {P Q : ℝ}
    (hF : JetBudget J nativeScale O O F P) (hG : JetBudget J nativeScale O O G Q) :
    JetBudget J nativeScale O O (fun x => (F x).comp (G x)) (2^J*P*Q) :=
  JetBudget.bilinear hO Set.Subset.rfl (ContinuousLinearMap.compL ℝ X Y Z)
    (ContinuousLinearMap.norm_compL_le ℝ X Y Z) hF hG

/-- The price is fixed by numerical derivative and singular-value
reserves. The new reserve follows from the actual increment. -/
theorem exists_tilt_operator_jets (J : ℕ) (a M : ℝ) (ha : 0<a) (hM : 0≤M) :
    ∃ K > 0, ∀ (μ : ℝ), 0≤μ → μ≤1 → μ*M≤a/2 → ∀ (O : Set D), IsOpen O →
    ∀ (A W : D → D →L[ℝ] V), ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ W O →
    (∀ x ∈ O, ∀ v, a*‖v‖ ≤ ‖A x v‖) →
    WeightedJetBound J nativeScale O A M → WeightedJetBound J nativeScale O W M →
    JetBudget J nativeScale O O (fun x => tiltOperator (A x) (W x) μ) K := by
  let M' := M+M
  let c := (a/2)^2
  let U := slowInverseMajorant (a^2)⁻¹ (2^J*M^2) J
  let P := 1+2^J*(2^J*M'*slowInverseMajorant c⁻¹ (2^J*M'^2) J)*M'
  have hc : 0<c := sq_pos_of_pos (half_pos ha)
  have hm' : 0≤M' := add_nonneg hM hM
  have hu : 0≤U := slowInverseMajorant_nonneg (by positivity) (by positivity) _
  have hp : 0≤P := by
    have h := slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (show 0≤2^J*M'^2 by positivity) J
    dsimp only [P]
    positivity
  let K := 2^J*P*(2^J*M*(2^J*U*M))
  have hk : 0≤K := by dsimp only [K]; positivity
  refine ⟨K+1,by linarith,?_⟩
  intro μ hμ hμ1 hsmall O hO A W hA hW hl ba bw
  let B := A+μ • W
  have hsum : ContDiffOn ℝ ∞ B O := hA.add (hW.const_smul μ)
  have bu := JetBudget.const_smul hO Set.Subset.rfl μ (show JetBudget J nativeScale O O W M from
    ⟨hW.of_le (by simp),bw⟩)
  have bz := JetBudget.add hO Set.Subset.rfl (show JetBudget J nativeScale O O A M from
    ⟨hA.of_le (by simp),ba⟩) bu
  have bB : JetBudget J nativeScale O O B M' := bz.le (by
    rw [abs_of_nonneg hμ]
    exact add_le_add le_rfl (mul_le_of_le_one_left hM hμ1))
  have old x (hx : x∈O) (v : D) : a^2*‖v‖^2 ≤ ‖A x v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg _)) (hl x hx _) _
  have low x (hx : x∈O) (v : D) : c*‖v‖^2 ≤ ‖B x v‖^2 := by
    have h : ‖W x‖ ≤ M := by simpa only [one_pow,one_mul,norm_iteratedFDeriv_zero] using bw.2 0 (Nat.zero_le _) x hx
    have hz := perturbed_frame_lower (A x) (W x) a μ hμ (hl x hx)
      ((mul_le_mul_of_nonneg_left h hμ).trans hsmall) v
    change (a/2)^2*‖v‖^2 ≤ _
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (half_pos ha).le (norm_nonneg _)) hz _
  obtain ⟨hs,hsb⟩ := actual_normal_projection_slow_jets B O hO hsum J 1 c M' zero_lt_one hc hm' low bB.2.2
  obtain ⟨hi,hib⟩ := actual_gram_inverse_slow_jets A O hO hA J 1 (a^2) M zero_lt_one (sq_pos_of_pos ha) hM old ba.2
  let adj : (D →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] D) := ContinuousLinearMap.adjoint
  have hadj : ContDiffOn ℝ ∞ (fun x => (A x).adjoint) O :=
    adj.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hA
  have bi : JetBudget J nativeScale O O (fun x => ((A x).adjoint.comp (A x)).inverse) U :=
    ⟨hi.of_le (by simp),hu,hib⟩
  have badj : JetBudget J nativeScale O O (fun x => (A x).adjoint) M :=
    ⟨hadj.of_le (by simp),hM,actual_adjoint_slow_jets A J 1 M O ba.2⟩
  have bp : JetBudget J nativeScale O O (fun x => (firstJetNormal (B x)).starProjection) P :=
    ⟨hs.of_le (by simp),hp,hsb⟩
  have bW : JetBudget J nativeScale O O W M := ⟨hW.of_le (by simp),bw⟩
  exact (comp_jets hO bp (comp_jets hO bW (comp_jets hO bi badj))).le (by dsimp only [K]; linarith)

end CriticalEmbedding.Installation.NativeTangentialFactor
