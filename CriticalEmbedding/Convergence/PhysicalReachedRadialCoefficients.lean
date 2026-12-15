import CriticalEmbedding.Convergence.PhysicalReachedFrozenCoefficients

/-! One preselected rate for the measured columns, independent of marks,
the reached kernel and the width of the terminal radial sampling. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Convergence.ReachedNormal
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {n h:ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Out" => CriticalEmbedding.E h
variable {S:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

theorem priced_radial_coefficients
    (j:S≃ₗ[ℝ]SymmetricSquare Model) (basis:Basis (Fin n) ℝ Model)
    {r C₀:ℝ} (hr:0≤r) (nn:0≤C₀) :
    ∃ R B:ℝ,0≤R ∧ 0≤B ∧ ∀ (met:S≃L[ℝ]StrongDual ℝ S)
      (C:S→L[ℝ]Out) (dC:Model→L[ℝ]S→L[ℝ]Out) (u:StrongDual ℝ Model)
      (β:Fin 2→StrongDual ℝ Model) (Q:Fin 2→S) (α:ℝ),
      frozenRawCost met C dC u β Q ≤ C₀ → α∈Icc (1:ℝ) (1+r) →
      let ξ:=α • u
      let b:=(Real.sqrt (Real.sqrt (α^n))/α)/α
      let right:=fun i↦ b • β i
      let cols:=measuredColumns j met basis C dC ξ right
      let neg:=fun v:Fin n→C.ker→L[ℝ]ℂ ↦ fun i ↦ Complex.conjCLE.toContinuousLinearMap.comp (v i)
      (∀i,‖Q i‖≤C₀) ∧ ‖ξ‖≤R ∧ ‖right‖≤R ∧
        frozenCoefficient 2 cols.1 cols.2 + frozenCoefficient 2 (neg cols.1) (neg cols.2) ≤ B := by
  let R:=((1+r)+(1+r)^n)*C₀
  have one : (1:ℝ)≤1+r:=le_add_of_nonneg_right hr
  have cap : 1≤(1+r)+(1+r)^n:=one.trans (le_add_of_nonneg_right (by positivity))
  have hR : C₀≤R:=le_mul_of_one_le_left nn cap
  obtain ⟨B,hB,paid⟩:=uniform_frozen_coefficients j basis R
  refine ⟨R,B,nn.trans hR,hB,?_⟩
  intro met C dC u β Q α raw band ξ b right cols neg
  unfold frozenRawCost at raw
  have np:=norm_nonneg (metricRowRightInverse met C)
  have nu:=norm_nonneg u
  have nq:=norm_nonneg Q
  have nb:=norm_nonneg β
  have nd:=norm_nonneg dC
  have pu:‖u‖≤C₀:=by linarith only [raw,np,nq,nb,nd]
  have pq:‖Q‖≤C₀:=by linarith only [raw,np,nu,nb,nd]
  have pb:‖β‖≤C₀:=by linarith only [raw,np,nq,nu,nd]
  have pr:‖metricRowRightInverse met C‖≤R:=(show ‖metricRowRightInverse met C‖≤C₀ by
    linarith only [raw,nu,nq,nb,nd]).trans hR
  have pd:‖dC‖≤R:=(show ‖dC‖≤C₀ by linarith only [raw,np,nq,nb,nu]).trans hR
  have ap:0<α:=zero_lt_one.trans_le band.1
  have scale:‖α‖≤(1+r)+(1+r)^n:=by
    rw [Real.norm_eq_abs,abs_of_pos ap]
    exact band.2.trans (le_add_of_nonneg_right (by positivity))
  have root {z:ℝ} (hz:1≤z) : Real.sqrt z≤z:=by
    nlinarith only [Real.sq_sqrt (zero_le_one.trans hz),hz,sq_nonneg (Real.sqrt z-1)]
  have bp:0<b:=by unfold b; positivity
  have price : ‖b‖≤(1+r)+(1+r)^n:=by
    rw [Real.norm_eq_abs,abs_of_pos bp]
    have pw : 1≤α^n:=one_le_pow₀ band.1 _
    have rt : 1≤Real.sqrt (α^n):=by simpa using Real.sqrt_le_sqrt pw
    refine le_trans ?_ (le_add_of_nonneg_left (zero_le_one.trans one))
    refine le_trans ?_ (pow_le_pow_left₀ ap.le band.2 n)
    exact (div_le_self (by positivity) band.1).trans
      ((div_le_self (Real.sqrt_nonneg _) band.1).trans ((root rt).trans (root pw)))
  have x:‖ξ‖≤R:=(norm_smul_le α u).trans (mul_le_mul scale pu nu (zero_le_one.trans cap))
  have y:‖right‖≤R:=(norm_smul_le b β).trans (mul_le_mul price pb nb (zero_le_one.trans cap))
  exact ⟨fun i↦(norm_le_pi_norm Q i).trans pq,x,y,paid met C dC ξ right x y pd pr⟩

#print axioms priced_radial_coefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
