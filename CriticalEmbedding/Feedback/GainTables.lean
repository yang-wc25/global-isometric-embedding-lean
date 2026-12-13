import CriticalEmbedding.Feedback.GainSteps
import CriticalEmbedding.Feedback.PrimaryScale

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section RegisteredPhysicalSlotSolve
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances
open scoped TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]
section RegisteredKernelProjection
section RegisteredGainSteps
variable {Kg Ig : Type*} [NormedAddCommGroup Kg] [NormedSpace ℝ Kg]
  [FiniteDimensional ℝ Kg] [Fintype Ig]

/-- Bound the actual sum required by the projection inverse. Its common
factor, including the norm of back, is never divided out. -/
theorem registered_gain_basis_step (basis : Module.Basis Ig ℝ Kg)
    (amount next coeff : Ig → ℝ) (weight moment gain : ℝ)
    (ha : ∀ i, 0 ≤ amount i) (hw : 0 ≤ weight) (hm : 0 ≤ moment) (hg : 0 ≤ gain) :
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ Kg ℂ (basis.coord i).toContinuousLinearMap
    let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    (∀ i, next i ≤ coeff i*(moment*∑ k, ‖attach k‖*amount k)) →
    (∑ i, ‖read i‖*coeff i) ≤ gain →
    (∑ i, ‖read i‖*weight*next i) ≤ moment*(∑ i, ‖read i‖*weight*amount i)*gain := by
  intro attach read rows bound
  let cost := ∑ k, ‖attach k‖*amount k
  have nc : 0 ≤ cost := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (ha k)
  have price : cost ≤ ∑ k, ‖read k‖*amount k := Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (registered_gain_attach _) (ha k)
  calc
    _ ≤ ∑ i, ‖read i‖*weight*(coeff i*(moment*cost)) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (rows i) (by positivity)
    _ = (∑ i, ‖read i‖*coeff i)*(weight*(moment*cost)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ gain*(weight*(moment*∑ i, ‖read i‖*amount i)) :=
      mul_le_mul bound (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left price hm) hw)
        (by positivity) hg
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Reweight the entire table by the unused moments, so the recurrence
seen by the high-gain theorem has the original one-step factor. -/
theorem registered_gain_step_chain {J L : ℕ} {U Z : Set X} {d : Pos}
    (sub : Z ⊆ U)
    (small : (d:ℝ) ≤ 1) (basis : Module.Basis Ig ℝ Kg) (back : S →L[ℝ] Kg)
    (rem : Fin (L+1) → X → Kg →ₗ[ℝ] ℂ)
    (orders degree : Fin (L+1) → ℕ) (fee : Fin (L+1) → Ig → ℝ)
    (coeff : Fin L → Ig → ℝ) (R g B : ℝ) (one : 1 ≤ R) (hg : 0 ≤ g)
    (enough : ∀ a, J ≤ orders a)
    (fixed : ∀ a i, ForcingJet (orders a) ⟨1,one_pos⟩ U U (fun y => rem a y (basis i)) (fee a i)) :
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ Kg ℂ (basis.coord i).toContinuousLinearMap
    let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := fun f : Ig → ℝ => ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * 2)) * f i
    let M := ∑ a, degree a
    price (fee 0) ≤ B*g →
    (∀ a : Fin L, ∀ i, fee a.succ i ≤ coeff a i*
      (R^(degree a.castSucc)*(∑ k, ‖attach k‖*fee a.castSucc k))) →
    (∀ a, (∑ i, ‖read i‖*coeff a i) ≤ g) →
    ∃ paid : Fin (L+1) → Ig → ℝ,
      (∀ a i, ForcingJet J d U Z (fun y => rem a y (basis i)) (paid a i)) ∧
      price (paid 0) ≤ (R^M*B)*g ∧
      ∀ a : Fin L, price (paid a.succ) ≤ price (paid a.castSucc)*g := by
  intro attach read price M start step charge
  let tail := fun a : Fin (L+1) => ∑ k ∈ Finset.Ici a, degree k
  let paid := fun a i => R^(tail a)*fee a i
  have rp := zero_le_one.trans one
  have factor (a) : price (paid a) = R^(tail a)*price (fee a) := by
    dsimp only [price,paid]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨paid,?_,?_,?_⟩
  · intro a i
    have raw := (fixed a i).change_width (v:=d) (enough a) (Subset.refl U) sub
    have x : ForcingJet J d U Z (fun y => rem a y (basis i)) (fee a i) := by
      simpa only [div_one,max_eq_left small,one_pow,one_mul] using raw
    exact x.increase (le_mul_of_one_le_left x.budget.2.1 (one_le_pow₀ one))
  · have zero : Finset.Ici (0:Fin (L+1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_Ici,Finset.mem_univ,iff_true]
      omega
    have eq : tail 0 = M := by unfold tail M; rw [zero]
    rw [factor,eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left start (pow_nonneg rp _)
  intro a
  have split : tail a.castSucc = degree a.castSucc + tail a.succ := by
    have same : Finset.Ici a.castSucc = insert a.castSucc (Finset.Ici a.succ) := by
      ext k
      simp only [Finset.mem_Ici,Finset.mem_insert]
      omega
    unfold tail
    have outside : a.castSucc ∉ Finset.Ici a.succ := by rw [Finset.mem_Ici]; omega
    rw [same,Finset.sum_insert outside]
  have est := registered_gain_basis_step basis (fee a.castSucc) (fee a.succ) (coeff a)
    ((2:ℝ)^J*(‖back‖*2)) (R^(degree a.castSucc)) g
    (fun i => (fixed a.castSucc i).budget.2.1) (by positivity) (pow_nonneg rp _) hg
    (step a) (charge a)
  have unit (f : Ig → ℝ) :
      price f = ∑ i, ‖read i‖*((2:ℝ)^J*(‖back‖*2))*f i :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [factor,factor,split,pow_add,unit,unit]
  exact (mul_le_mul_of_nonneg_left est (pow_nonneg rp (tail a.succ))).trans_eq (by ring)

#print axioms registered_gain_basis_step
#print axioms registered_gain_step_chain

/-- Intersect an existing entrance threshold with a number chosen solely
from the fixed tariff and the desired allowance. No sample is used here. -/
def registeredGainCut (old err : Pos) (C : ℝ) : Pos :=
  ⟨min (old:ℝ) (((err:ℝ)/(1+|C|))^2),
    lt_min old.property (pow_pos (div_pos err.property (by positivity)) _)⟩

theorem registered_gain_cut_le (old err : Pos) (C : ℝ) :
    (registeredGainCut old err C : ℝ) ≤ old := min_le_left _ _

theorem registered_gain_absorb (old err : Pos) {C a loss : ℝ}
    (hp : 0 < a) (small : a ≤ 1) (room : loss ≤ 1/2)
    (entered : a ≤ (registeredGainCut old err C:ℝ)) :
    C * a^(-loss) * a^(3:ℝ) ≤ a^(2:ℝ)*(err:ℝ) := by
  have e : Real.sqrt a ≤ (err:ℝ)/(1+|C|) :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg err.property.le (by positivity),entered.trans (min_le_right _ _)⟩
  have pay : (1+|C|)*Real.sqrt a ≤ (err:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+|C|)).mp e
  have bound : C ≤ 1+|C| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have high : a^(-loss+3) ≤ a^(2:ℝ)*Real.sqrt a := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [room])
  rw [mul_assoc,← Real.rpow_add hp]
  apply (mul_le_mul bound high (Real.rpow_nonneg hp.le _) (by positivity)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left pay (Real.rpow_nonneg hp.le _)

theorem registered_gain_bill (J : ℕ) {P B R H C t : ℝ} (p : 0 ≤ P)
    (r : 0 ≤ R) (h₁ : 0 ≤ H) (c : 0 ≤ C) (one : 1 ≤ t) :
    doubleReturnResidualFee J P (t*B) R H C ≤ t*doubleReturnResidualFee J P B R H C := by
  let rest := (2:ℝ)^J * P * ((2:ℝ)^J * R * C) + 2 * ((2:ℝ)^J * H * C)
  have nn : 0 ≤ rest := by unfold rest; positivity
  have pos := le_mul_of_one_le_left nn one
  unfold doubleReturnResidualFee
  unfold rest at pos
  linarith only [pos]

/-- The moment exponent is accounted for once. The remaining coefficient
has no support-radius factor; the same cut works for every pair of slots. -/
theorem registered_gain_paid_slots
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (u v : X) (J m L₀ : ℕ)
    (old err : Pos) (a β loss ρ H₀ P B R H C κ D₀ K : ℝ)
    (hp : 0 < a) (small : a ≤ 1) (wide : 1 ≤ ρ) (nh : 0 ≤ H₀)
    (radius : ρ^m ≤ H₀^m*a^(-((m:ℝ)*β))) (reserved : (m:ℝ)*β+loss ≤ 1/2)
    (p : 0 ≤ P) (nb : 0 ≤ B) (r : 0 ≤ R) (hh : 0 ≤ H) (c : 0 ≤ C)
    (nk : 0 ≤ κ) (nd : 0 ≤ D₀) (nn : 0 ≤ K)
    (base : doubleReturnResidualFee J P B R H C * (κ*(4*D₀))^(L₀+1) ≤ K*a^(-loss)) :
    let fixed := ‖Complex.reCLM‖*H₀^m*K*‖normalMeanStressReader j‖
    let bill := doubleReturnResidualFee J P (ρ^m*B) R H C
    let q := j.symm (symmetricSquareProduct X u v)
    a ≤ (registeredGainCut old err fixed : ℝ) →
    ∀ {U Z : Set X} {d : Pos} {f : X → ℝ},
    ForcingJet J d U Z f (‖Complex.reCLM‖*(bill*(κ*(4*D₀))^(L₀+1)*a^(3:ℝ)*‖q‖)) →
    ForcingJet J d U Z f (a^(2:ℝ)*((err:ℝ)*‖u‖*‖v‖)) := by
  intro fixed bill q entered U Z d f jet
  let boost := (κ*(4*D₀))^(L₀+1)
  have np : 0 ≤ boost := by unfold boost; positivity
  have bp : 0 ≤ bill := by
    have pr := zero_le_one.trans wide
    dsimp only [bill,doubleReturnResidualFee]
    positivity
  have first : bill*boost ≤ (H₀^m*a^(-((m:ℝ)*β)))*(K*a^(-loss)) := by
    have low : 0 ≤ doubleReturnResidualFee J P B R H C * boost := by
      unfold doubleReturnResidualFee
      positivity
    apply (mul_le_mul_of_nonneg_right (registered_gain_bill (B:=B) J p r hh c
      (show 1 ≤ ρ^m from one_le_pow₀ wide)) np).trans
    rw [mul_assoc]
    exact mul_le_mul radius base low (by positivity)
  have second := registered_gain_absorb (C:=fixed) old err hp small reserved entered
  have qp : ‖q‖ ≤ ‖normalMeanStressReader j‖*‖u‖*‖v‖ :=
    Endpoint.charged_pivot_slot_bound j u v
  apply jet.increase
  calc
    _ ≤ ‖Complex.reCLM‖*(((H₀^m*a^(-((m:ℝ)*β)))*(K*a^(-loss)))*a^(3:ℝ)*
        (‖normalMeanStressReader j‖*‖u‖*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right first (Real.rpow_nonneg hp.le _)) qp
        (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = (fixed*a^(-((m:ℝ)*β+loss))*a^(3:ℝ))*‖u‖*‖v‖ := by
      rw [neg_add,Real.rpow_add hp]
      unfold fixed
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right second (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

#print axioms registered_gain_cut_le
#print axioms registered_gain_absorb
#print axioms registered_gain_bill
#print axioms registered_gain_paid_slots

/-- The four small parameters of the actual kernel estimate. The shift
is the drift of a fixed projected test on this ball, not its derivative
on the whole chart. -/
def registeredGainRatio (d width gate : Pos) (shift : ℝ) : ℝ :=
  max (max ((d:ℝ)/width) ((d:ℝ)/gate)) (max |shift| (d:ℝ))

def registeredGainRates (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (K C T cG G₀ : ℝ) : ℝ × ℝ :=
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let drift := (2:ℝ)^J*‖Complex.I*2‖*(‖Complex.ofRealCLM‖*((2:ℝ)^J*C*
    (‖ξ‖*((2:ℝ)^J*‖contractionKernelCovectorOperator j.toLinearMap‖))))
  let move := ‖Complex.ofRealCLM‖*registeredDisplacementCost j J C T H
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K)*(2:ℝ)^J)
  let grad := (2:ℝ)^J*registeredCutCost j β J C T
  ((1+(2:ℝ)^J*‖Complex.I‖)*(|drift| + |move|),|off| + |grad|)

set_option maxHeartbeats 4400000 in
theorem registered_gain_rates (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ price gap : ℝ)
    (angle : 0 ≤ price*(1+gap⁻¹)) :
    let cost := fun a b => registeredKernelFee j ξ β J d width gate K C T shift cG G₀ a price gap b
    let ratio := registeredGainRatio d width gate shift
    let rates := registeredGainRates j ξ β J K C T cG G₀
    0 ≤ ratio ∧ 0 ≤ rates.1 ∧ 0 ≤ rates.2 ∧
    max 0 (cost 1 0) ≤ rates.1*ratio ∧
    max 0 (cost 0 1) ≤ rates.2*ratio*(price*(1+gap⁻¹)) := by
  intro cost ratio rates
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let drift := (2:ℝ)^J*‖Complex.I*2‖*(‖Complex.ofRealCLM‖*((2:ℝ)^J*C*
    (‖ξ‖*((2:ℝ)^J*‖contractionKernelCovectorOperator j.toLinearMap‖))))
  let move := ‖Complex.ofRealCLM‖*registeredDisplacementCost j J C T H
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K)*(2:ℝ)^J)
  let grad := (2:ℝ)^J*registeredCutCost j β J C T
  let a := 1+(2:ℝ)^J*‖Complex.I‖
  let w := price*(1+gap⁻¹)
  have dn := d.property.le
  have hd : (d:ℝ) ≤ ratio := (le_max_right _ _).trans (le_max_right _ _)
  have hs : |shift| ≤ ratio := (le_max_left _ _).trans (le_max_right _ _)
  have nr := dn.trans hd
  have na : 0 ≤ a := by unfold a; positivity
  have cs : cost 1 0 = a*(drift*shift+move*(d:ℝ)) := by
    dsimp only [cost,registeredKernelFee,registeredComplementFee,a,drift,move,H]
    simp only [zero_mul,mul_zero,max_self,abs_of_pos d.property]
    ring
  have ct : cost 0 1 = max 0 (off*((d:ℝ)/width)*w) + max 0 (grad*((d:ℝ)/gate)*w) := by
    dsimp only [cost,registeredKernelFee,registeredComplementFee,w,off,grad]
    simp only [zero_mul,mul_zero,add_zero,one_mul]
    congr 2 <;> ring
  change 0 ≤ ratio ∧ 0 ≤ a*(|drift| + |move|) ∧ 0 ≤ |off| + |grad| ∧
    max 0 (cost 1 0) ≤ a*(|drift| + |move|)*ratio ∧
    max 0 (cost 0 1) ≤ (|off| + |grad|)*ratio*w
  have nw : 0 ≤ w := angle
  refine ⟨nr,by positivity,by positivity,?_,?_⟩
  · rw [cs,mul_assoc a,add_mul]
    apply max_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ na
    have sd := (le_abs_self (drift*shift)).trans_eq (abs_mul _ _)
    exact add_le_add (sd.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
      (mul_le_mul (le_abs_self _) hd dn (abs_nonneg _))
  have each (x y : ℝ) (ny : 0 ≤ y) (hy : y ≤ ratio) :
      max 0 (x*y*w) ≤ |x| * ratio*w :=
    max_le (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) hy ny (abs_nonneg _)) nw)
  rw [ct,add_mul,add_mul]
  apply max_le (by positivity)
  exact add_le_add
    (each off _ (div_nonneg dn width.property.le) ((le_max_left _ _).trans (le_max_left _ _)))
    (each grad _ (div_nonneg dn gate.property.le) ((le_max_right _ _).trans (le_max_left _ _)))

theorem registered_gain_step_rate (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ price gap : ℝ)
    (Ksec Kact a η W E «D» : ℝ) (hp : 0 < a) (small : a ≤ 1) (ne : 0 ≤ η)
    (ns : 0 ≤ Ksec) (nk : 0 ≤ Kact) (e : 0 ≤ E) (nd : 0 ≤ «D»)
    (angle : 0 ≤ price*(1+gap⁻¹)) (bound : price*(1+gap⁻¹) ≤ W*a^(-η)) :
    let cost := fun s b => registeredKernelFee j ξ β J d width gate K C T shift cG G₀ s price gap b
    let ratio := registeredGainRatio d width gate shift
    let rates := registeredGainRates j ξ β J K C T cG G₀
    let fixed := rates.1*(|(2:ℝ)|⁻¹*Ksec*
      («D»+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E
    registeredGainStep cost J Ksec Kact a η E «D» ≤ fixed*ratio*a^(-η) := by
  intro cost ratio rates fixed
  obtain ⟨nr,n₁,n₂,sec,scalar⟩ := registered_gain_rates j ξ β J d width gate K C T shift cG G₀ price gap angle
  let count := ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)
  have ncount : 0 ≤ count := by unfold count; positivity
  have one : 1 ≤ a^(-η) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small (neg_nonpos.mpr ne)
  have sectionBound : «D»+count*(Kact*a^(-η)*E) ≤ («D»+count*(Kact*E))*a^(-η) := by
    exact (add_le_add (le_mul_of_one_le_right nd one)
      (le_refl (count*(Kact*a^(-η)*E)))).trans_eq (by ring)
  have hi := mul_le_mul_of_nonneg_left sectionBound (show 0 ≤ |(2:ℝ)|⁻¹*Ksec by positivity)
  have source := scalar.trans (mul_le_mul_of_nonneg_left bound (mul_nonneg n₂ nr))
  have bottom : 0 ≤ |(2:ℝ)|⁻¹*Ksec * («D»+count*(Kact*a^(-η)*E)) := by positivity
  apply (add_le_add (mul_le_mul sec hi bottom (mul_nonneg n₁ nr))
    (mul_le_mul_of_nonneg_right source e)).trans_eq
  dsimp only [fixed,count,rates,ratio]
  ring

#print axioms registered_gain_rates
#print axioms registered_gain_step_rate

/-- The annular factor acts on the differentiated cutoff only. We may
therefore evaluate the old numerical rate at this effective width. This
does not change the cutoff or its support in the analytic estimate. -/
def registeredMomentGate (gate : Pos) (R : ℝ) (N : ℕ) (rp : 0 < R) : Pos :=
  ⟨(gate:ℝ)*R^N,mul_pos gate.property (pow_pos rp _)⟩

set_option maxHeartbeats 6400000 in
theorem registered_weighted_kernel_upper (R : ℝ) (N : ℕ) (rp : 0 < R)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ price gap : ℝ) :
    let g := registeredMomentGate gate R N rp
    let cost := fun a b => registeredKernelFee j ξ β J d width g K C T shift cG G₀ a price gap b
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      registeredWeightedKernelFee R N j ξ β J d width gate K C T shift cG G₀ a price gap b ≤
        max 0 (cost 1 0)*a + max 0 (cost 0 1)*b := by
  intro g cost a b na nb
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let comp := registeredComplementFee j ξ J d C T shift H
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
    (b*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*((d:ℝ)/width*(1+gap⁻¹))))
  let grad := fun v : Pos => b*((2:ℝ)^J*registeredCutCost j β J C T*price*((d:ℝ)/v*(1+gap⁻¹)))
  have gc : max 0 (grad gate)/R^N = max 0 (grad g) := by
    have hi : 0 ≤ (R^N)⁻¹ := inv_nonneg.mpr (pow_nonneg rp.le _)
    have eq : grad g = (R^N)⁻¹*grad gate := by
      dsimp only [grad,g,registeredMomentGate]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [eq,mul_max_of_nonneg _ _ hi,mul_zero,div_eq_mul_inv,mul_comm]
  have lin (t : ℝ) : comp t = comp 1*t := by
    dsimp only [comp,registeredComplementFee]
    ring
  have charge : cost 1 0 = comp 1+(2:ℝ)^J*comp 1 := by
    dsimp only [cost,registeredKernelFee,comp,H]
    simp only [zero_mul,mul_zero,max_self,zero_add,Complex.norm_I,mul_one]
  have limit : comp 1+comp 1 ≤ max 0 (cost 1 0) := by
    rcases le_total 0 (comp 1) with h | h
    · apply le_trans _ (le_max_right _ _)
      rw [charge]
      exact add_le_add le_rfl (le_mul_of_one_le_left h (one_le_pow₀ (by norm_num)))
    · exact (add_nonpos h h).trans (le_max_left _ _)
  have scalar : max 0 off + max 0 (grad g) = cost 0 1*b := by
    have decomp : cost 0 b = cost 1 0*0 + cost 0 1*b :=
      registered_gain_kernel_linear j ξ β J d width g K C T shift cG G₀ price gap 0 b nb
    change max 0 off + max 0 (grad g) + comp 0 + (2:ℝ)^J*‖Complex.I‖*comp 0 = _ at decomp
    simpa only [lin 0,mul_zero,add_zero,zero_add] using decomp
  change max 0 off + max 0 (grad gate)/R^N + comp a + comp a ≤ _
  rw [gc,scalar,lin a]
  exact (show cost 0 1*b+comp 1*a+comp 1*a = (comp 1+comp 1)*a+cost 0 1*b by ring).le.trans
    (add_le_add (mul_le_mul_of_nonneg_right limit na)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nb))

#print axioms registered_weighted_kernel_upper

/-- Anchor the subtraction at the actual centre c. This avoids any
unpriced difference between the projection at c and at the mask centre.
The same window and projection are used in both estimates. -/
theorem registered_primary_gate_projection {J : ℕ} {d w gate : Pos}
    {C : ℝ} {u c : X} {proj : X → S →L[ℝ] S}
    (paid : ForcingJet (J+1) w (ball u (2*(gate:ℝ))) (ball u (2*(gate:ℝ))) proj C)
    (inside : c ∈ ball u (2*(gate:ℝ))) (fits : (d:ℝ) ≤ gate)
    (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1) (q : S) (fixed : proj c q = q) :
    let U := ball u (2*(gate:ℝ))
    let ev := ContinuousLinearMap.apply ℝ S q
    let shift := ‖ev‖*(4*((gate:ℝ)/w)*C)
    ForcingJet J d U U (fun z => proj z q) (‖ev‖*C) ∧
      ForcingJet J d U U (fun z => proj z q-q) shift := by
  intro U ev shift
  obtain ⟨full,diff,_⟩ :=
    registered_projection_on_ball (d:=d) paid c c inside (narrow.trans small)
  simp only [max_eq_right narrow,div_self w.property.ne',max_self,one_pow,one_mul,
    sub_self,norm_zero,add_zero] at full diff
  have distance : dist u c < 2*(gate:ℝ) := by rw [dist_comm]; exact mem_ball.mp inside
  have bound : max ((2*(gate:ℝ)+dist u c)/(w:ℝ)) ((d:ℝ)/w) ≤ 4*((gate:ℝ)/w) := by
    rw [← mul_div_assoc]
    exact max_le (div_le_div_of_nonneg_right (by linarith only [distance]) w.property.le)
      (div_le_div_of_nonneg_right (by linarith only [fits,gate.property]) w.property.le)
  exact registered_projection_test isOpen_ball full
    (diff.increase (mul_le_mul_of_nonneg_right bound paid.budget.2.1)) q fixed

/-- Seven moments suppress the cutoff derivative. Neither the gate
radius nor the source radius is substituted for the projection width.
A constant fraction of the enlarged flat ball is sufficient. -/
theorem registered_primary_gate_ratio (d w gate : Pos) (a δ B ρ T : ℝ)
    (hp : 0 < a) (np : 0 < ρ) (nt : 0 ≤ T)
    (fits : (d:ℝ) ≤ gate) (small : (w:ℝ) ≤ 1)
    (width : (gate:ℝ) ≤ B*(w:ℝ)*a^(7*δ)) :
    let R := ρ*a^(-δ)
    let g := registeredMomentGate gate R 7 (mul_pos np (Real.rpow_pos_of_pos hp _))
    let L := max (max B (ρ^7)⁻¹) (max (4*T*B) B)
    registeredGainRatio d w g (T*(4*((gate:ℝ)/w))) ≤ L*a^(7*δ) := by
  intro R g L
  have ap := (Real.rpow_pos_of_pos hp (7*δ)).le
  have ratio : (gate:ℝ)/w ≤ B*a^(7*δ) :=
    (div_le_iff₀ w.property).mpr (width.trans_eq (by ring))
  have dw : (d:ℝ)/w ≤ B*a^(7*δ) :=
    (div_le_div_of_nonneg_right fits w.property.le).trans ratio
  have dd : (d:ℝ) ≤ B*a^(7*δ) :=
    ((le_div_iff₀ w.property).mpr (mul_le_of_le_one_right d.property.le small)).trans dw
  have norm : 0 ≤ (gate:ℝ)/w := div_nonneg gate.property.le w.property.le
  have dr : |T*(4*((gate:ℝ)/w))| ≤ (4*T*B)*a^(7*δ) := by
    rw [abs_of_nonneg (mul_nonneg nt (mul_nonneg (by norm_num) norm))]
    exact (show T*(4*((gate:ℝ)/w)) = (4*T)*((gate:ℝ)/w) by ring).le.trans
      ((mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ 4*T)).trans_eq (by ring))
  have dg : (d:ℝ)/g ≤ (ρ^7)⁻¹*a^(7*δ) := by
    apply (div_le_iff₀ g.property).mpr
    apply fits.trans_eq
    change (gate:ℝ) = (ρ^7)⁻¹*a^(7*δ)*((gate:ℝ)*(ρ*a^(-δ))^7)
    rw [mul_pow,← Real.rpow_mul_natCast hp.le,
      show -δ*((7:ℕ):ℝ) = -(7*δ) by norm_num <;> ring,Real.rpow_neg hp.le]
    have pp := Real.rpow_pos_of_pos hp (7*δ)
    field_simp <;> ring
  unfold registeredGainRatio L
  refine max_le (max_le (dw.trans ?_) (dg.trans ?_)) (max_le (dr.trans ?_) (dd.trans ?_))
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) ap
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) ap
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) ap
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) ap

#print axioms registered_primary_gate_projection
#print axioms registered_primary_gate_ratio

/-- A flat germ about the solving centre gives membership in the
actual cutoff window, even for an anchor chosen by another cell. -/
theorem registered_primary_projection_from_flat {J : ℕ} {d w gate : Pos}
    {C R : ℝ} {u c : X} {proj : X → S →L[ℝ] S} {θ : X → ℝ}
    (paid : ForcingJet (J+1) w (ball u (2*(gate:ℝ))) (ball u (2*(gate:ℝ))) proj C)
    (held : tsupport θ ⊆ ball u (2*(gate:ℝ)))
    (rp : 0 < R) (flat : ∀ y : X, ‖y‖ < R → θ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1)
    (fits : (d:ℝ) ≤ gate) (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1)
    (q : S) (fixed : proj c q = q) :
    let U := ball u (2*(gate:ℝ))
    let ev := ContinuousLinearMap.apply ℝ S q
    let T := ‖ev‖*C
    c ∈ U ∧ 0 ≤ T ∧
      ForcingJet J d U U (fun z => proj z q) T ∧
      ForcingJet J d U U (fun z => proj z q-q) (T*(4*((gate:ℝ)/w))) := by
  intro U ev T
  have eq : θ c = 1 := by
    simpa only [smul_zero,add_zero] using
      (flat 0 (by simpa only [norm_zero] using rp)).eq_of_nhds
  have inside : c ∈ U := held (subset_tsupport θ (ne_of_eq_of_ne eq one_ne_zero))
  have both := registered_primary_gate_projection paid inside fits narrow small q fixed
  refine ⟨inside,mul_nonneg (norm_nonneg _) paid.budget.2.1,both.1,?_⟩
  exact both.2.increase (show ‖ev‖*(4*((gate:ℝ)/w)*C) ≤ T*(4*((gate:ℝ)/w)) by
    unfold T
    exact le_of_eq (by ring))

#print axioms registered_primary_projection_from_flat

set_option maxHeartbeats 12000000 in
/-- The plateau radius controls the differentiated cutoff. The incoming
profile may already carry its own spatial moment and is charged once. -/
theorem registered_primary_gate_step_rate
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d w gate : Pos) (K C T cG G₀ price gap : ℝ)
    (Ksec Kact a η W E «D» δ B ρ : ℝ)
    (hp : 0 < a) (small : a ≤ 1) (ne : 0 ≤ η)
    (ns : 0 ≤ Ksec) (nk : 0 ≤ Kact) (e : 0 ≤ E) (nd : 0 ≤ «D»)
    (angle : 0 ≤ price*(1+gap⁻¹)) (bound : price*(1+gap⁻¹) ≤ W*a^(-η))
    (np : 0 < ρ) (nt : 0 ≤ T)
    (fits : (d:ℝ) ≤ gate) (short : (w:ℝ) ≤ 1)
    (width : (gate:ℝ) ≤ B*(w:ℝ)*a^(7*δ)) :
    let R := ρ*a^(-δ)
    let g := registeredMomentGate gate R 7 (mul_pos np (Real.rpow_pos_of_pos hp _))
    let shift := T*(4*((gate:ℝ)/w))
    let cost := fun s b => registeredKernelFee j ξ β J d w g K C T shift cG G₀ s price gap b
    let L₀ := max (max B (ρ^7)⁻¹) (max (4*T*B) B)
    let rates := registeredGainRates j ξ β J K C T cG G₀
    let fixed := rates.1*(|(2:ℝ)|⁻¹*Ksec*
      («D»+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E
    0 ≤ fixed*L₀ ∧
      registeredGainStep cost J Ksec Kact a η E «D» ≤ fixed*L₀*a^(-η)*a^(7*δ) := by
  intro R g shift cost L₀ rates fixed
  have smallRatio : registeredGainRatio d w g shift ≤ L₀*a^(7*δ) :=
    registered_primary_gate_ratio d w gate a δ B ρ T hp np nt fits short width
  have nw : 0 ≤ W := by
    by_contra! h
    exact (not_lt_of_ge (angle.trans bound))
      (mul_neg_of_neg_of_pos h (Real.rpow_pos_of_pos hp _))
  have nl : 0 ≤ L₀ := (inv_nonneg.mpr (pow_nonneg np.le 7)).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨_,n₁,n₂,_⟩ := registered_gain_rates j ξ β J d w g K C T shift cG G₀ price gap angle
  have nf : 0 ≤ fixed := by
    change 0 ≤ rates.1 at n₁
    change 0 ≤ rates.2 at n₂
    unfold fixed
    positivity
  refine ⟨mul_nonneg nf nl,?_⟩
  have rate := registered_gain_step_rate j ξ β J d w g K C T shift cG G₀ price gap
    Ksec Kact a η W E «D» hp small ne ns nk e nd angle bound
  exact rate.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left smallRatio nf) (Real.rpow_nonneg hp.le (-η))).trans_eq (by ring))

#print axioms registered_primary_gate_step_rate

/-- Split the N moments once between an exterior weight m and a
differentiated gate of order f. The two radii multiply back to R^N.
A distant centre can spend all N moments on the whole remainder. -/
theorem registered_fine_gate_ratio (d w gate : Pos) (a τ gain B ρ T shift : ℝ)
    (N m f : ℕ) (split : m+f = N)
    (hp : 0 < a) (small : a ≤ 1) (np : 0 < ρ) (nt : 0 ≤ T)
    (buy : gain ≤ (N:ℝ)*τ) (cost : (ρ^N)⁻¹ ≤ B)
    (fits : (d:ℝ) ≤ gate) (short : (w:ℝ) ≤ 1) :
    let R := ρ*a^(-τ)
    let g := registeredMomentGate gate R f (mul_pos np (Real.rpow_pos_of_pos hp _))
    let L := max (max B (ρ^N)⁻¹) (max (4*T*B) B)
    (gate:ℝ) ≤ B*(w:ℝ)*a^gain*R^m →
    |shift| ≤ 4*T*B*a^gain*R^m →
    registeredGainRatio d w g shift ≤ L*a^gain*R^m := by
  intro R g L width variation
  have rp : 0 < R := mul_pos np (Real.rpow_pos_of_pos hp _)
  have ap := (Real.rpow_pos_of_pos hp gain).le
  have cp : 0 ≤ (ρ^N)⁻¹ := inv_nonneg.mpr (pow_nonneg np.le _)
  have norm : (ρ^N)⁻¹*a^((N:ℝ)*τ)*R^N = 1 := by
    unfold R
    rw [mul_pow,← Real.rpow_mul_natCast hp.le,
      show -τ*(N:ℝ) = -((N:ℝ)*τ) by ring,Real.rpow_neg hp.le]
    have pp := Real.rpow_pos_of_pos hp ((N:ℝ)*τ)
    field_simp <;> ring
  have funded : 1 ≤ B*a^gain*R^N := by
    rw [← norm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul cost (Real.rpow_le_rpow_of_exponent_ge hp small buy)
        (Real.rpow_nonneg hp.le _) (cp.trans cost)) (pow_nonneg rp.le _)
  have dw : (d:ℝ)/w ≤ B*a^gain*R^m :=
    (div_le_iff₀ w.property).mpr (fits.trans (width.trans_eq (by ring)))
  have dd : (d:ℝ) ≤ B*a^gain*R^m :=
    ((le_div_iff₀ w.property).mpr (mul_le_of_le_one_right d.property.le short)).trans dw
  have dg : (d:ℝ)/g ≤ B*a^gain*R^m := by
    apply (div_le_iff₀ g.property).mpr
    apply fits.trans
    apply (le_mul_of_one_le_right gate.property.le funded).trans_eq
    change (gate:ℝ)*(B*a^gain*R^N) = B*a^gain*R^m*((gate:ℝ)*R^f)
    rw [← split,pow_add]
    ring
  have raise {x : ℝ} (hx : x ≤ L) : x*a^gain*R^m ≤ L*a^gain*R^m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx ap) (pow_nonneg rp.le _)
  have same : B ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have drift : 4*T*B ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  exact max_le (max_le (dw.trans (raise same)) (dg.trans (raise same)))
    (max_le (variation.trans (raise drift)) (dd.trans (raise same)))

#print axioms registered_fine_gate_ratio

/-- The actual width for the second harmonic is sqrt 2 times the
sampled width. Halving the fractional radius keeps the old support. -/
theorem registered_primary_actual_annulus {a τ ρ : ℝ} {w mesh : Pos}
    (hp : 0 < a) (tp : 0 < τ) (short : ρ ≤ 1)
    (fine : (w:ℝ) = (mesh:ℝ)*a^τ) (c : X) (θ : X → ℝ)
    (flat : ∀ y : X, c+(w:ℝ) • y ∈ tsupport θ →
      ‖y‖ < ρ*a^(-τ) → θ =ᶠ[𝓝 (c+(w:ℝ) • y)] fun _ => 1) :
    let d := registeredPrimaryWidth w
    let R := ρ/2*a^(-τ)
    0 < fixedSourceThreshold 2 τ 1 ∧
    (a ≤ fixedSourceThreshold 2 τ 1 → (d:ℝ) ≤ mesh) ∧
    (∀ y : X, c+(d:ℝ) • y ∈ tsupport θ →
      ‖y‖ < R → θ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1) ∧
    ((∀ y : X, c+(w:ℝ) • y ∈ tsupport θ → a^(-τ) ≤ ‖y‖) →
      ∀ y : X, c+(d:ℝ) • y ∈ tsupport θ → R ≤ ‖y‖) := by
  intro d R
  have gate := fixedSourceThreshold_spec (by norm_num : (0:ℝ) ≤ 2) tp one_pos
  have wider : (d:ℝ) ≤ 2*(w:ℝ) := by
    apply (sq_le_sq₀ d.property.le (mul_nonneg (by norm_num) w.property.le)).mp
    rw [show (d:ℝ)^2 = 2*(w:ℝ)^2 from registeredPrimaryWidth_sq w,mul_pow]
    nlinarith only [sq_nonneg (w:ℝ)]
  let b := (d:ℝ)/(w:ℝ)
  have two : b ≤ 2 := (div_le_iff₀ w.property).mpr wider
  have movedPoint (y : X) : c+(w:ℝ) • (b • y) = c+(d:ℝ) • y := by
    unfold b
    rw [smul_smul,mul_comm (w:ℝ),div_mul_cancel₀ _ w.property.ne']
  have bound (y : X) : ‖b • y‖ ≤ 2*‖y‖ := by
    have bp : 0 < b := div_pos d.property w.property
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos bp]
    exact mul_le_mul_of_nonneg_right two (norm_nonneg _)
  have scale : 2*R = ρ*a^(-τ) := by unfold R; ring
  refine ⟨gate.1,?_,?_,?_⟩
  · intro entry
    have thin := gate.2.2 a 1 hp entry one_pos le_rfl 1 le_rfl 2 (by norm_num) le_rfl
    simp only [one_mul,pow_one] at thin
    apply wider.trans
    rw [fine,mul_left_comm]
    exact mul_le_of_le_one_right mesh.property.le (by linarith only [thin])
  · intro y hy near
    have inside := flat (b • y) (by rwa [movedPoint])
      ((bound y).trans_lt ((mul_lt_mul_of_pos_left near (by norm_num : (0:ℝ) < 2)).trans_eq scale))
    rwa [movedPoint] at inside
  · intro far y hy
    have lower := far (b • y) (by rwa [movedPoint])
    have sub := mul_le_of_le_one_left (Real.rpow_nonneg hp.le (-τ)) short
    linarith only [scale,sub,lower,bound y]

#print axioms registered_primary_actual_annulus

/-- Spend all moments on the whole error in the far case or on the
differentiated cutoff in the near case. Both use a common price. -/
theorem registered_fine_old_cell_split {u c : X} {r a τ B ρ gain : ℝ} {d mesh w : Pos}
    (N : ℕ) (hp : 0 < a) (small : a ≤ 1) (np : 0 < ρ)
    (buy : gain ≤ (N:ℝ)*τ) (price : 4*(ρ^N)⁻¹ ≤ B)
    (inside : (mesh:ℝ) ≤ r) (short : r ≤ 4*(w:ℝ)) (fine : r ≤ B*(w:ℝ)*a^gain)
    (θ : X → ℝ) (far : c ∉ ball u (2*r) →
      ∀ y : X, c+(d:ℝ) • y ∈ tsupport θ → ρ*a^(-τ) ≤ ‖y‖) :
    let R := ρ*a^(-τ)
    let U := ball u (2*r)
    let drift := if c ∈ U then 4*(r/(w:ℝ)) else 2
    (ρ^N)⁻¹ ≤ B ∧
    ∃ m f : ℕ, m+f = N ∧
      (mesh:ℝ) ≤ B*(w:ℝ)*a^gain*R^m ∧
      (∀ T : ℝ, 0 ≤ T → |T*drift| ≤ 4*T*B*a^gain*R^m) ∧
      ∀ y : X, c+(d:ℝ) • y ∈ tsupport θ → R^m ≤ ‖y‖^m := by
  intro R U drift
  have rp := mesh.property.trans_le inside
  have nn : 0 ≤ (ρ^N)⁻¹ := inv_nonneg.mpr (pow_nonneg np.le _)
  refine ⟨(le_mul_of_one_le_left nn (by norm_num : (1:ℝ) ≤ 4)).trans price,?_⟩
  by_cases here : c ∈ U
  · refine ⟨0,N,Nat.zero_add N,by simpa only [pow_zero,mul_one] using inside.trans fine,?_,
      fun y hy => by simp⟩
    intro T nt
    have ratio : r/(w:ℝ) ≤ B*a^gain := (div_le_iff₀ w.property).mpr (fine.trans_eq (by ring))
    unfold drift
    have nonneg : 0 ≤ T*(4*(r/(w:ℝ))) :=
      mul_nonneg nt (mul_nonneg (by norm_num) (div_nonneg rp.le w.property.le))
    rw [if_pos here,pow_zero,mul_one,abs_of_nonneg nonneg]
    exact (show T*(4*(r/(w:ℝ))) = 4*T*(r/(w:ℝ)) by ring).le.trans
      ((mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ 4*T)).trans_eq (by ring))
  have pos : 0 < R := mul_pos np (Real.rpow_pos_of_pos hp _)
  have norm : 4*(ρ^N)⁻¹*a^((N:ℝ)*τ)*R^N = 4 := by
    unfold R
    rw [mul_pow,← Real.rpow_mul_natCast hp.le,
      show -τ*(N:ℝ) = -((N:ℝ)*τ) by ring,Real.rpow_neg hp.le]
    have pp := Real.rpow_pos_of_pos hp ((N:ℝ)*τ)
    field_simp <;> ring
  have enough : 4 ≤ B*a^gain*R^N :=
    norm.ge.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul price (Real.rpow_le_rpow_of_exponent_ge hp small buy)
        (Real.rpow_nonneg hp.le _) ((mul_nonneg (by norm_num) nn).trans price))
      (pow_nonneg pos.le _))
  refine ⟨N,0,Nat.add_zero N,?_,?_,?_⟩
  · exact (inside.trans short).trans
      ((mul_le_mul_of_nonneg_right enough w.property.le).trans_eq (by ring))
  · intro T nt
    unfold drift
    rw [if_neg here,abs_of_nonneg (by positivity)]
    exact (show T*2 ≤ 4*T*4 by linarith only [nt]).trans
      ((mul_le_mul_of_nonneg_left enough (by positivity : 0 ≤ 4*T)).trans_eq (by ring))
  · intro y hy
    exact pow_le_pow_left₀ pos.le (far here y hy) _

#print axioms registered_fine_old_cell_split

set_option maxHeartbeats 12000000 in
/-- The plateau radius controls the differentiated cutoff. The incoming
profile may already carry its own spatial moment and is charged once. -/
theorem registered_fine_gate_step_rate
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d w gate : Pos) (K C T cG G₀ price gap : ℝ)
    (Ksec Kact a η W E «D» gain B ρ τ shift : ℝ)
    (N m f : ℕ) (split : m+f = N)
    (hp : 0 < a) (small : a ≤ 1) (ne : 0 ≤ η)
    (ns : 0 ≤ Ksec) (nk : 0 ≤ Kact) (e : 0 ≤ E) (nd : 0 ≤ «D»)
    (angle : 0 ≤ price*(1+gap⁻¹)) (bound : price*(1+gap⁻¹) ≤ W*a^(-η))
    (np : 0 < ρ) (nt : 0 ≤ T)
    (fits : (d:ℝ) ≤ gate) (short : (w:ℝ) ≤ 1)
    (buy : gain ≤ (N:ℝ)*τ) (budget : (ρ^N)⁻¹ ≤ B)
    (width : (gate:ℝ) ≤ B*(w:ℝ)*a^gain*(ρ*a^(-τ))^m)
    (variation : |shift| ≤ 4*T*B*a^gain*(ρ*a^(-τ))^m) :
    let R := ρ*a^(-τ)
    let g := registeredMomentGate gate R f (mul_pos np (Real.rpow_pos_of_pos hp _))
    let cost := fun s b => registeredKernelFee j ξ β J d w g K C T shift cG G₀ s price gap b
    let L₀ := max (max B (ρ^N)⁻¹) (max (4*T*B) B)
    let rates := registeredGainRates j ξ β J K C T cG G₀
    let fixed := rates.1*(|(2:ℝ)|⁻¹*Ksec*
      («D»+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E
    0 ≤ fixed*L₀ ∧
      registeredGainStep cost J Ksec Kact a η E «D» ≤ fixed*L₀*a^(-η)*a^gain*R^m := by
  intro R g cost L₀ rates fixed
  have smallRatio : registeredGainRatio d w g shift ≤ L₀*a^gain*R^m :=
    registered_fine_gate_ratio d w gate a τ gain B ρ T shift N m f split hp small np nt
      buy budget fits short width variation
  have nw : 0 ≤ W := by
    by_contra! h
    exact (not_lt_of_ge (angle.trans bound))
      (mul_neg_of_neg_of_pos h (Real.rpow_pos_of_pos hp _))
  have nl : 0 ≤ L₀ := (inv_nonneg.mpr (pow_nonneg np.le N)).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨_,n₁,n₂,_⟩ := registered_gain_rates j ξ β J d w g K C T shift cG G₀ price gap angle
  have nf : 0 ≤ fixed := by
    change 0 ≤ rates.1 at n₁
    change 0 ≤ rates.2 at n₂
    unfold fixed
    positivity
  refine ⟨mul_nonneg nf nl,?_⟩
  have rate := registered_gain_step_rate j ξ β J d w g K C T shift cG G₀ price gap
    Ksec Kact a η W E «D» hp small ne ns nk e nd angle bound
  exact rate.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left smallRatio nf) (Real.rpow_nonneg hp.le (-η))).trans_eq (by ring))

#print axioms registered_fine_gate_step_rate

theorem registered_gain_order_floor (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (J k : ℕ) :
    J+k ≤ registeredGainOrder ids extra J k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let m := registeredGainOrder ids extra J k
    have mem : (0,m+1) ∈ registeredGainRequest ids extra m :=
      Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
    exact (Nat.succ_le_succ ih).trans (Finset.le_sup (f:=Prod.snd) mem)

/-- On a coarse mesh the separate derivative-of-cutoff bound cannot
provide decay by itself. This only tests the four-term majorant. -/
theorem registered_gain_coarse_ratio (d width mesh : Pos) (shift : ℝ)
    (coarse : (mesh:ℝ) ≤ d) :
    let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.property.trans_le (le_max_left _ _)⟩
    1 ≤ registeredGainRatio d width gate shift := by
  intro gate
  have same : (d:ℝ)/(gate:ℝ) = 1 := by
    change (d:ℝ)/max (d:ℝ) (mesh:ℝ) = 1
    rw [max_eq_left coarse,div_self d.property.ne']
  exact same.ge.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- This optional refinement has exactly the arity of the limit in
radial_return. The old threshold and all original parameter choices
are preserved. -/
def registeredGainLimit (limit : ℕ → ℝ → ℝ → ℝ → ℝ → Pos) (err : ℕ → Pos)
    (tariff : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℕ) (b i s j : ℝ) : Pos :=
  registeredGainCut (limit k b i s j) (err k) (tariff k b i s j)

theorem registered_gain_limit_le (limit cap : ℕ → ℝ → ℝ → ℝ → ℝ → Pos) (err : ℕ → Pos)
    (tariff : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (leLimit : ∀ k b i s j, (limit k b i s j:ℝ) ≤ cap k b i s j)
    (k : ℕ) (b i s j : ℝ) :
    (registeredGainLimit limit err tariff k b i s j:ℝ) ≤ cap k b i s j :=
  (registered_gain_cut_le _ _ _).trans (leLimit k b i s j)

#print axioms registered_gain_order_floor
#print axioms registered_gain_coarse_ratio
#print axioms registered_gain_limit_le

end RegisteredGainSteps

/-- Nested gates in the value variable.  All gates stay inside the original
owner mask, hence inside its original ball and observation cells. The common
derivative price is fixed before the choice of scale, chart or slot. -/
theorem registered_nested_slot_masks (N depth : ℕ) (C : ℝ) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ (mesh : Pos) (source χ : X → ℝ),
      ForcingJet N mesh univ univ χ C → ∀ {z : X} {r : ℝ}, tsupport χ ⊆ ball z r →
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) →
      ∃ θ : Fin (depth+1) → X → ℝ,
        (∀ i, ForcingJet N mesh univ univ (θ i) D₀ ∧ tsupport (θ i) ⊆ tsupport χ ∧
          HasCompactSupport (θ i) ∧ ∀ z ∈ tsupport source, θ i =ᶠ[𝓝 z] fun _ => 1) ∧
        ∀ i : Fin depth, ∀ z ∈ tsupport (θ i.castSucc), θ i.succ =ᶠ[𝓝 z] fun _ => 1 := by
  classical
  let b : Fin (depth+1) → ContDiffBump (1:ℝ) := fun i =>
    ⟨(2*(i.val:ℝ)+1)/(2*(depth:ℝ)+3),(2*(i.val:ℝ)+2)/(2*(depth:ℝ)+3),
      by positivity, by apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; linarith⟩
  have edge (i : Fin (depth+1)) : (b i).rOut < 1 := by
    change (2*(i.val:ℝ)+2)/(2*(depth:ℝ)+3) < 1
    rw [div_lt_one (by positivity)]
    have le : (i.val : ℝ) ≤ depth := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith only [le]
  have step (i : Fin depth) : (b i.castSucc).rOut < (b i.succ).rIn := by
    change (2*(i.val:ℝ)+2)/(2*(depth:ℝ)+3) < (2*((i.val+1:ℕ):ℝ)+1)/(2*(depth:ℝ)+3)
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    push_cast
    linarith
  have existsPrice (i : Fin (depth+1)) :
      ∃ fee₀ : ℝ, 0 ≤ fee₀ ∧ ∀ (mesh : Pos) (χ : X → ℝ), ForcingJet N mesh univ univ χ C →
        ForcingJet N mesh univ univ ((b i : ℝ → ℝ) ∘ χ) fee₀ := by
    let η := b i
    have compact : IsCompact (tsupport (η : ℝ → ℝ)) := η.hasCompactSupport
    have each (j : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ y ∈ tsupport (η : ℝ → ℝ), ‖iteratedFDeriv ℝ j (η : ℝ → ℝ) y‖ ≤ C₀ := by
      obtain ⟨K,hK,bound⟩ := (compact.image
        (η.contDiff.continuous_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp))).isBounded.exists_pos_norm_le
      exact ⟨K,hK.le,fun y hy => bound _ ⟨y,hy,rfl⟩⟩
    choose d hd bounds using each
    let F := ∑ k ∈ Finset.range (N+1), d k
    have nn : 0 ≤ F := Finset.sum_nonneg fun k _ => hd k
    have outer (z : ℝ) (k : ℕ) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k (η : ℝ → ℝ) z‖ ≤ F := by
      by_cases active : z ∈ tsupport (η : ℝ → ℝ)
      · exact (bounds k z active).trans
          (Finset.single_le_sum (fun l _ => hd l) (by simpa using hk : k ∈ Finset.range (N+1)))
      have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
      rw [eq.eq_of_nhds]
      change ‖iteratedFDeriv ℝ k (fun _ : ℝ => (0:ℝ)) z‖ ≤ F
      rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      exact nn
    obtain ⟨fee₀,nnD,buy⟩ := ForcingJet.exists_weighted_composition_price (n:=n) (η : ℝ → ℝ) N F C nn
    refine ⟨fee₀,nnD,?_⟩
    intro mesh χ cut
    exact buy mesh univ univ χ isOpen_univ Subset.rfl cut.smooth
      (η.contDiff.comp_contDiffOn cut.smooth) (fun j _ hj => cut.budget.2.2 j hj)
      (fun z _ => ⟨η.contDiff.contDiffAt,outer _⟩)
  choose price nn buy using existsPrice
  refine ⟨∑ i, price i,Finset.sum_nonneg fun i _ => nn i,?_⟩
  intro mesh source χ cut z₀ r buffered flat
  have compact : IsCompact (tsupport χ) := (isCompact_closedBall z₀ r).of_isClosed_subset
    (isClosed_tsupport _) (buffered.trans ball_subset_closedBall)
  let θ := fun i => (b i : ℝ → ℝ) ∘ χ
  have cont : Continuous χ := (contDiffOn_univ.mp cut.smooth).continuous
  have held (i : Fin (depth+1)) : tsupport (θ i) ⊆ χ ⁻¹' closedBall 1 (b i).rOut := by
    apply closure_minimal _ (isClosed_closedBall.preimage cont)
    intro z hz
    have hit := subset_tsupport (b i : ℝ → ℝ) (show b i (χ z) ≠ 0 from hz)
    rw [(b i).tsupport_eq] at hit
    exact hit
  have sub (i : Fin (depth+1)) : tsupport (θ i) ⊆ tsupport χ := by
    intro z hz
    by_contra away
    have hit : dist (χ z) 1 ≤ (b i).rOut := mem_closedBall.mp (held i hz)
    rw [image_eq_zero_of_notMem_tsupport away,dist_zero_left,norm_one] at hit
    exact (edge i).not_ge hit
  refine ⟨θ,?_,?_⟩
  · intro i
    refine ⟨(buy i mesh χ cut).increase
      (Finset.single_le_sum (f:=price) (fun a _ => nn a) (Finset.mem_univ i)),sub i,
      compact.of_isClosed_subset (isClosed_tsupport _) (sub i),?_⟩
    intro z hz
    exact ((b i).eventuallyEq_one_of_mem_ball (show χ z ∈ ball 1 (b i).rIn by
      rw [(flat z hz).eq_of_nhds]
      exact mem_ball_self (b i).rIn_pos)).comp_tendsto cont.continuousAt
  · intro i z hz
    have hit : χ z ∈ ball 1 (b i.succ).rIn :=
      mem_ball.mpr ((mem_closedBall.mp (held i.castSucc hz)).trans_lt (step i))
    exact ((b i.succ).eventuallyEq_one_of_mem_ball hit).comp_tendsto cont.continuousAt

#print axioms registered_nested_slot_masks

/-- A nested family on a prescribed quarter of the value interval.
Only the jet price and the two fixed choices of t enter the final cost. -/
theorem registered_nested_slot_bands (N depth : ℕ) (C t : ℝ) (lo : 0 ≤ t) (ht : t ≤ 3/4) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ (mesh : Pos) (χ : X → ℝ),
      ForcingJet N mesh univ univ χ C → ∀ {z : X} {r : ℝ}, tsupport χ ⊆ ball z r →
      ∃ θ : Fin (depth+1) → X → ℝ,
        (∀ i, ForcingJet N mesh univ univ (θ i) D₀ ∧ tsupport (θ i) ⊆ tsupport χ ∧
          HasCompactSupport (θ i) ∧
          (∀ z, dist (χ z) 1 ≤ t → θ i =ᶠ[𝓝 z] fun _ => 1) ∧
          ∀ z ∈ tsupport (θ i), dist (χ z) 1 < t+1/4) ∧
        ∀ i : Fin depth, ∀ z ∈ tsupport (θ i.castSucc), θ i.succ =ᶠ[𝓝 z] fun _ => 1 := by
  classical
  let b : Fin (depth+1) → ContDiffBump (1:ℝ) := fun i =>
    ⟨t+(2*(i.val:ℝ)+1)/(8*(depth:ℝ)+12),t+(2*(i.val:ℝ)+2)/(8*(depth:ℝ)+12),
      by positivity, by
        suffices (2*(i.val:ℝ)+1)/(8*(depth:ℝ)+12) < (2*(i.val:ℝ)+2)/(8*(depth:ℝ)+12)
            by linarith only [this]
        apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
        linarith⟩
  have base (i : Fin (depth+1)) : t < (b i).rIn := by
    change t < t+(2*(i.val:ℝ)+1)/(8*(depth:ℝ)+12)
    linarith only [show 0 < (2*(i.val:ℝ)+1)/(8*(depth:ℝ)+12) by positivity]
  have edge (i : Fin (depth+1)) : (b i).rOut < t+1/4 := by
    change t+(2*(i.val:ℝ)+2)/(8*(depth:ℝ)+12) < t+1/4
    suffices (2*(i.val:ℝ)+2)/(8*(depth:ℝ)+12) < 1/4 by linarith only [this]
    rw [div_lt_iff₀ (by positivity)]
    have le : (i.val : ℝ) ≤ depth := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith only [le]
  have step (i : Fin depth) : (b i.castSucc).rOut < (b i.succ).rIn := by
    change t+(2*(i.val:ℝ)+2)/(8*(depth:ℝ)+12) < t+(2*((i.val+1:ℕ):ℝ)+1)/(8*(depth:ℝ)+12)
    suffices (2*(i.val:ℝ)+2)/(8*(depth:ℝ)+12) < (2*((i.val+1:ℕ):ℝ)+1)/(8*(depth:ℝ)+12)
        by linarith only [this]
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    push_cast
    linarith
  have existsPrice (i : Fin (depth+1)) :
      ∃ fee₀ : ℝ, 0 ≤ fee₀ ∧ ∀ (mesh : Pos) (χ : X → ℝ), ForcingJet N mesh univ univ χ C →
        ForcingJet N mesh univ univ ((b i : ℝ → ℝ) ∘ χ) fee₀ := by
    let η := b i
    have compact : IsCompact (tsupport (η : ℝ → ℝ)) := η.hasCompactSupport
    have each (j : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ y ∈ tsupport (η : ℝ → ℝ), ‖iteratedFDeriv ℝ j (η : ℝ → ℝ) y‖ ≤ C₀ := by
      obtain ⟨K,hK,bound⟩ := (compact.image
        (η.contDiff.continuous_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp))).isBounded.exists_pos_norm_le
      exact ⟨K,hK.le,fun y hy => bound _ ⟨y,hy,rfl⟩⟩
    choose d hd bounds using each
    let F := ∑ k ∈ Finset.range (N+1), d k
    have nn : 0 ≤ F := Finset.sum_nonneg fun k _ => hd k
    have outer (z : ℝ) (k : ℕ) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k (η : ℝ → ℝ) z‖ ≤ F := by
      by_cases active : z ∈ tsupport (η : ℝ → ℝ)
      · exact (bounds k z active).trans
          (Finset.single_le_sum (fun l _ => hd l) (by simpa using hk : k ∈ Finset.range (N+1)))
      have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
      rw [eq.eq_of_nhds]
      change ‖iteratedFDeriv ℝ k (fun _ : ℝ => (0:ℝ)) z‖ ≤ F
      rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      exact nn
    obtain ⟨fee₀,nnD,buy⟩ := ForcingJet.exists_weighted_composition_price (n:=n) (η : ℝ → ℝ) N F C nn
    refine ⟨fee₀,nnD,?_⟩
    intro mesh χ cut
    exact buy mesh univ univ χ isOpen_univ Subset.rfl cut.smooth
      (η.contDiff.comp_contDiffOn cut.smooth) (fun j _ hj => cut.budget.2.2 j hj)
      (fun z _ => ⟨η.contDiff.contDiffAt,outer _⟩)
  choose price nn buy using existsPrice
  refine ⟨∑ i, price i,Finset.sum_nonneg fun i _ => nn i,?_⟩
  intro mesh χ cut z₀ r buffered
  have compact : IsCompact (tsupport χ) := (isCompact_closedBall z₀ r).of_isClosed_subset
    (isClosed_tsupport _) (buffered.trans ball_subset_closedBall)
  let θ := fun i => (b i : ℝ → ℝ) ∘ χ
  have cont : Continuous χ := (contDiffOn_univ.mp cut.smooth).continuous
  have held (i : Fin (depth+1)) : tsupport (θ i) ⊆ χ ⁻¹' closedBall 1 (b i).rOut := by
    apply closure_minimal _ (isClosed_closedBall.preimage cont)
    intro z hz
    have hit := subset_tsupport (b i : ℝ → ℝ) (show b i (χ z) ≠ 0 from hz)
    rw [(b i).tsupport_eq] at hit
    exact hit
  have sub (i : Fin (depth+1)) : tsupport (θ i) ⊆ tsupport χ := by
    intro z hz
    by_contra away
    have hit : dist (χ z) 1 ≤ (b i).rOut := mem_closedBall.mp (held i hz)
    rw [image_eq_zero_of_notMem_tsupport away,dist_zero_left,norm_one] at hit
    exact ((edge i).trans_le (show t+1/4 ≤ 1 by linarith only [ht])).not_ge hit
  refine ⟨θ,?_,?_⟩
  · intro i
    refine ⟨(buy i mesh χ cut).increase
      (Finset.single_le_sum (f:=price) (fun a _ => nn a) (Finset.mem_univ i)),sub i,
      compact.of_isClosed_subset (isClosed_tsupport _) (sub i),?_,?_⟩
    · intro z hz
      exact ((b i).eventuallyEq_one_of_mem_ball
        (show χ z ∈ ball 1 (b i).rIn from mem_ball.mpr (hz.trans_lt (base i)))).comp_tendsto
          cont.continuousAt
    · intro z hz
      exact (mem_closedBall.mp (held i hz)).trans_lt (edge i)
  · intro i z hz
    have hit : χ z ∈ ball 1 (b i.succ).rIn :=
      mem_ball.mpr ((mem_closedBall.mp (held i.castSucc hz)).trans_lt (step i))
    exact ((b i.succ).eventuallyEq_one_of_mem_ball hit).comp_tendsto cont.continuousAt

#print axioms registered_nested_slot_bands

set_option maxHeartbeats 2800000 in
/-- A center can lie on either side of the original plateau. The two
families are priced before seeing c. All their transitions avoid the
same ball about c and all their supports remain in the old cell. -/
theorem registered_nested_old_cell_gates (N depth : ℕ) (C : ℝ) (order : 1 ≤ N) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (mesh : Pos) (source χ : X → ℝ) (c : X),
      ForcingJet N mesh univ univ χ C → ∀ {z : X} {r : ℝ}, tsupport χ ⊆ ball z r →
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) →
      ∃ θ : ℕ → X → ℝ,
        (∀ i, ForcingJet N mesh univ univ (θ i) D₀ ∧ tsupport (θ i) ⊆ tsupport χ ∧
          HasCompactSupport (θ i) ∧ (∀ z ∈ tsupport source, θ i =ᶠ[𝓝 z] fun _ => 1) ∧
          (fun z => θ i z * source z) = source ∧
          ∀ z ∈ tsupport (θ i), dist z c < ρ*(mesh:ℝ) → θ i =ᶠ[𝓝 z] fun _ => 1) ∧
        (∀ i < depth, ∀ z ∈ tsupport (θ i), θ (i+1) =ᶠ[𝓝 z] fun _ => 1) ∧
        ∀ (d : Pos) (a β : ℝ), 0 < a → (d:ℝ) ≤ (mesh:ℝ)*a^β →
        ∀ (i : ℕ) (y : X), c+(d:ℝ) • y ∈ tsupport (θ i) →
          ‖y‖ < ρ*a^(-β) → θ i =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1 := by
  classical
  obtain ⟨F,nf,far⟩ := registered_nested_slot_bands (n:=n) N depth C 0 le_rfl (by norm_num)
  obtain ⟨G,ng,close⟩ := registered_nested_slot_bands (n:=n) N depth C (3/4) (by norm_num) le_rfl
  let B := 1+|C|
  have bn : 1 ≤ B := le_add_of_nonneg_right (abs_nonneg C)
  have bp : 0 < B := zero_lt_one.trans_le bn
  let ρ := 1/(4*B)
  have rp : 0 < ρ := by unfold ρ; positivity
  have rs : ρ ≤ 1 := by
    unfold ρ
    rw [div_le_one (by positivity)]
    linarith only [bn]
  refine ⟨max F G,nf.trans (le_max_left _ _),ρ,rp,rs,?_⟩
  intro mesh source χ c cut z₀ r buffered flat
  have lip (z : X) (hz : dist z c < ρ*(mesh:ℝ)) : dist (χ z) (χ c) < 1/4 := by
    have slope (p : X) : ‖fderiv ℝ χ p‖ ≤ B/(mesh:ℝ) := by
      apply (le_div_iff₀ mesh.property).mpr
      rw [mul_comm]
      have up : C ≤ B := (le_abs_self C).trans (le_add_of_nonneg_left zero_le_one)
      apply le_trans _ up
      simpa only [pow_one,norm_iteratedFDeriv_one] using cut.budget.2.2 1 order p (mem_univ _)
    have ub := (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => (contDiffOn_univ.mp cut.smooth).differentiable (by simp) p)
      (fun p _ => slope p) (mem_univ c) (mem_univ z)
    rw [← dist_eq_norm,← dist_eq_norm] at ub
    exact (ub.trans_lt (mul_lt_mul_of_pos_left hz (div_pos bp mesh.property))).trans_eq
      (by unfold ρ; field_simp [bp.ne',mesh.property.ne'] <;> ring)
  let t : ℝ := if dist (χ c) 1 ≤ 1/2 then 3/4 else 0
  have nt : 0 ≤ t := by unfold t; split <;> norm_num
  have both :
      ∃ θ : Fin (depth+1) → X → ℝ,
        (∀ i, ForcingJet N mesh univ univ (θ i) (max F G) ∧ tsupport (θ i) ⊆ tsupport χ ∧
          HasCompactSupport (θ i) ∧
          (∀ z, dist (χ z) 1 ≤ t → θ i =ᶠ[𝓝 z] fun _ => 1) ∧
          ∀ z ∈ tsupport (θ i), dist (χ z) 1 < t+1/4) ∧
        ∀ i : Fin depth, ∀ z ∈ tsupport (θ i.castSucc), θ i.succ =ᶠ[𝓝 z] fun _ => 1 := by
    by_cases choice : dist (χ c) 1 ≤ 1/2
    · rw [show t = 3/4 by exact if_pos choice]
      obtain ⟨θ,each,step⟩ := close mesh χ cut buffered
      exact ⟨θ,fun i => ⟨(each i).1.increase (le_max_right _ _),(each i).2⟩,step⟩
    · rw [show t = 0 by exact if_neg choice]
      obtain ⟨θ,each,step⟩ := far mesh χ cut buffered
      exact ⟨θ,fun i => ⟨(each i).1.increase (le_max_left _ _),(each i).2⟩,step⟩
  obtain ⟨θ,each,step⟩ := both
  let ix := fun i : ℕ => (⟨min i depth,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (depth+1))
  have plateau (i : ℕ) (z : X) (hz : z ∈ tsupport (θ (ix i))) (nearZ : dist z c < ρ*(mesh:ℝ)) :
      θ (ix i) =ᶠ[𝓝 z] fun _ => 1 := by
    apply (each (ix i)).2.2.2.1
    have touch := (each (ix i)).2.2.2.2 z hz
    have diff := lip z nearZ
    by_cases h : dist (χ c) 1 ≤ 1/2
    · rw [show t = 3/4 by exact if_pos h]
      linarith only [h,diff,dist_triangle (χ z) (χ c) 1]
    · rw [show t = 0 by exact if_neg h] at touch
      rw [dist_comm] at diff
      linarith only [h,diff,touch,dist_triangle (χ c) (χ z) 1]
  refine ⟨fun i => θ (ix i),?_,?_,?_⟩
  · intro i
    have one (z : X) (hz : z ∈ tsupport source) : θ (ix i) =ᶠ[𝓝 z] fun _ => 1 := by
      apply (each (ix i)).2.2.2.1
      rw [(flat z hz).eq_of_nhds,dist_self]
      exact nt
    obtain ⟨jet,sub,compact,_⟩ := each (ix i)
    refine ⟨jet,sub,compact,one,?_,plateau i⟩
    funext z
    by_cases h : source z = 0
    · rw [h,mul_zero]
    · rw [(one z (subset_tsupport source h)).eq_of_nhds,one_mul]
  · intro i hi
    have left : ix i = (⟨i,hi⟩ : Fin depth).castSucc := Fin.ext (min_eq_left hi.le)
    have right : ix (i+1) = (⟨i,hi⟩ : Fin depth).succ := Fin.ext (min_eq_left (Nat.succ_le_of_lt hi))
    change ∀ z ∈ tsupport (θ (ix i)), θ (ix (i+1)) =ᶠ[𝓝 z] fun _ => 1
    rw [left,right]
    exact step _
  · intro d a β hp narrow i y hy small
    apply plateau i _ hy
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos d.property]
    refine (mul_lt_mul_of_pos_left small d.property).trans_le ?_
    apply (mul_le_mul_of_nonneg_right narrow
      (mul_nonneg rp.le (Real.rpow_nonneg hp.le _))).trans_eq
    rw [Real.rpow_neg hp.le]
    field_simp [(Real.rpow_pos_of_pos hp β).ne'] <;> ring

#print axioms registered_nested_old_cell_gates

/-- Specialize the same gate sequence to the incoming fine width,
retaining its global jet on the old mesh for each requested grade. -/
theorem registered_nested_fine_owner_data (N depth : ℕ) (C : ℝ) (order : 1 ≤ N) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
        (a : ℝ) (hp : 0 < a) (source χ : X → ℝ) (c : X),
      let e := blockExponent stage
      let mesh : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let d : Pos := ⟨Real.sqrt (a^(e+2*par.β)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let R := ρ*a^(-par.β)
      ForcingJet N mesh univ univ χ C → ∀ {z : X} {r : ℝ}, tsupport χ ⊆ ball z r →
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) →
      0 < R ∧ ∃ θ : ℕ → X → ℝ,
        (∀ i, HasCompactSupport (θ i)) ∧ (∀ i, tsupport (θ i) ⊆ tsupport χ) ∧
        (∀ i, tsupport (θ i) ⊆ ball z r) ∧ (∀ i, ContDiff ℝ ∞ (θ i)) ∧
        (∀ J : ℕ → ℕ, (∀ i, J i+1 ≤ N) → ∀ i, ForcingJet (J i+1) mesh univ univ (θ i) D₀) ∧
        (∀ i, ∀ z ∈ tsupport source, θ i =ᶠ[𝓝 z] fun _ => 1) ∧
        (∀ i, (fun z => θ i z * source z) = source) ∧
        (∀ i < depth, ∀ z ∈ tsupport (θ i), θ (i+1) z = 1) ∧
        ∀ (i : ℕ) (y : X), c+(d:ℝ) • y ∈ tsupport (θ i) →
          ‖y‖ < R → θ i =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1 := by
  obtain ⟨D₀,nn,ρ,rp,rs,buy⟩ := registered_nested_old_cell_gates (n:=n) N depth C order
  refine ⟨D₀,nn,ρ,rp,rs,?_⟩
  intro stage par a hp source χ c e mesh d R cut z r held flat
  obtain ⟨θ,each,step,offset⟩ := buy mesh source χ c cut held flat
  have ratio : (d:ℝ) = (mesh:ℝ)*a^par.β := by
    change Real.sqrt (a^(e+2*par.β)) = Real.sqrt (a^e)*a^par.β
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp]
    congr 1
    ring
  refine ⟨mul_pos rp (Real.rpow_pos_of_pos hp _),θ,
    fun i => (each i).2.2.1,fun i => (each i).2.1,
    fun i => (each i).2.1.trans held,fun i => contDiffOn_univ.mp (each i).1.smooth,?_,
    fun i => (each i).2.2.2.1,fun i => (each i).2.2.2.2.1,
    fun i hi w hw => (step i hi w hw).eq_of_nhds,offset d a par.β hp ratio.le⟩
  intro J bounded i
  have jet := (each i).1
  exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
    fun l hl => jet.budget.2.2 l (hl.trans (bounded i))⟩

#print axioms registered_nested_fine_owner_data

/-- Contact is measured at the primary, even if the anchor chosen for
the solve is a different point of the cell.  A grid change of chart
introduces no extra support radius. -/
private theorem registeredOwnerContact (e : OpenPartialHomeomorph M X) (mask : M → ℝ)
    {B : Set X} {z c : X} {r ρ : ℝ} (inside : B ⊆ e.target) (reach : B ⊆ closedBall c ρ)
    (contact : (tsupport mask ∩ (e.symm '' B)).Nonempty)
    (held : tsupport (e.target.indicator (mask ∘ (e.symm : X → M))) ⊆ ball z r) :
    dist z c ≤ r + ρ := by
  obtain ⟨p,active,y,hy,rfl⟩ := contact
  have target := inside hy
  let f := e.target.indicator (mask ∘ (e.symm : X → M))
  have hit : y ∈ tsupport f := by
    by_contra off
    have vanish : f =ᶠ[𝓝 y] (fun _ : X => 0) := notMem_tsupport_iff_eventuallyEq.mp off
    have src := e.map_target target
    have tend : Tendsto e (𝓝 (e.symm y)) (𝓝 y) := by
      simpa only [e.right_inv target] using (e.continuousAt src).tendsto
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_ : e.symm y ∉ tsupport mask) active
    filter_upwards [e.open_source.mem_nhds src,vanish.comp_tendsto tend] with p hp hz
    change mask p = 0
    change f (e p) = 0 at hz
    simpa only [f,Set.indicator_of_mem (e.map_source hp),Function.comp_apply,e.left_inv hp] using hz
  exact (dist_triangle _ y _).trans (add_le_add
    ((dist_comm z y).trans_le (mem_ball.mp (held hit)).le) (mem_closedBall.mp (reach hy)))

/-- The anchor and the frozen lattice center are within the primary
reach plus one paid grid radius. The resulting k-th Schwartz weight
loses kβ, for either band, including the empty rectangle k = 0. -/
theorem registered_slot_moment_price
    (site : Site) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (e : OpenPartialHomeomorph M X) (mask : M → ℝ)
    {B : Set X} (inside : B ⊆ e.target) (contact : (tsupport mask ∩ (e.symm '' B)).Nonempty)
    (c z : X) :
    let h₀ := site.amplitude
    let mesh := Real.sqrt (h₀^(blockExponent stage))
    let d := Real.sqrt (h₀^x)
    let A := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let radius := 2*(A*((2*((n:ℝ)+1))*mesh))
    let R := max 1 ((radius+dist z c)/d)
    let H := 1+8*A*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    B ⊆ closedBall c (Real.sqrt (n:ℝ)*(d*(2/h₀^par.β))) →
    tsupport (e.target.indicator (mask ∘ (e.symm : X → M))) ⊆ ball z radius →
    dist z c ≤ radius+Real.sqrt (n:ℝ)*(d*(2/h₀^par.β)) ∧
    radius+dist z c ≤ H*d*h₀^(-par.β) ∧
    ∀ k : ℕ, R^k ≤ H^k*h₀^(-((k:ℝ)*par.β)) := by
  intro h₀ mesh d A radius R H reach held
  have «near» := registeredOwnerContact e mask inside reach contact held
  have hp : 0 < h₀ := site.positive
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have ha : 1 ≤ A := (original_charged_chart_displacement_near site.atlas
    ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose_spec.1
  have na := zero_le_one.trans ha
  have small : h₀^par.β ≤ 1 := Real.rpow_le_one hp.le site.small par.beta_pos.le
  have branch : mesh ≤ d*h₀^(-par.β) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    rcases band with lo|hi
    · have eq : d = mesh := by unfold d mesh; rw [lo]
      rw [eq]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) small
    · unfold d mesh
      rw [hi,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
        ← Real.rpow_mul hp.le,← Real.rpow_add hp]
      exact le_of_eq (by congr 1; ring)
  have sub : radius+dist z c ≤ H*d*h₀^(-par.β) := by
    have pos := Real.rpow_pos_of_pos hp (-par.β)
    calc
      _ ≤ radius+(radius+Real.sqrt (n:ℝ)*(d*(2/h₀^par.β))) := add_le_add le_rfl «near»
      _ = 8*A*((n:ℝ)+1)*mesh + 2*Real.sqrt (n:ℝ)*(d*h₀^(-par.β)) := by
        unfold radius
        rw [Real.rpow_neg hp.le,div_eq_mul_inv]
        ring
      _ ≤ 8*A*((n:ℝ)+1)*(d*h₀^(-par.β)) + 2*Real.sqrt (n:ℝ)*(d*h₀^(-par.β)) :=
        add_le_add (mul_le_mul_of_nonneg_left branch (by positivity)) le_rfl
      _ ≤ H*d*h₀^(-par.β) := by
        unfold H
        linarith only [mul_pos hd pos]
  refine ⟨«near»,sub,?_⟩
  have large : 1 ≤ H := by
    unfold H
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have loss : 1 ≤ h₀^(-par.β) := by
    rw [Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).mpr small
  have cap : R ≤ H*h₀^(-par.β) := by
    unfold R
    apply max_le (one_le_mul_of_one_le_of_one_le large loss)
    rw [div_le_iff₀ hd]
    exact sub.trans_eq (by ring)
  intro k
  apply (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) cap k).trans_eq
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,show -par.β*(k:ℝ) = -((k:ℝ)*par.β) by ring]

#print axioms registered_slot_moment_price

/-- Pay the moments of the entire finite chain at parameter election.
All of the older finite losses still fit their original allowance. -/
theorem registered_slot_moment_election (n stage : ℕ) :
    ∃ L : ℕ, 4 < ((L+1:ℕ):ℝ)*physicalFeedbackMargin stage ∧
      3 ≤ physicalFeedbackGain stage*((L+1:ℕ):ℝ) ∧
      ∀ {«ι» : Type*} (I : Finset «ι») (loss : «ι» → ℝ)
        (rect : Fin (L+1) → Finset (ℕ × ℕ)),
      let degree := fun j => (rect j).sup Prod.fst
      let K := ∑ j, degree j
      ∃ par : PhysicalFeedbackParameters n stage, ∀ i ∈ I,
        loss i*(par.β+par.η) ≤ 1/160 ∧
        loss i*(par.β+par.η)+(K:ℝ)*par.β ≤ 1/160 ∧
        ∀ h₀ R H : ℝ, 0 < h₀ → h₀ ≤ 1 → 0 ≤ H →
          (∀ k : ℕ, R^k ≤ H^k*h₀^(-((k:ℝ)*par.β))) →
          (∏ j, R^(degree j))*h₀^(-(loss i*(par.β+par.η))) ≤ H^K*h₀^(-(1:ℝ)/160) := by
  obtain ⟨L,depth,gain,elect⟩ := exists_physicalFeedback_parameters n stage
  refine ⟨L,depth,gain,?_⟩
  intro «ι» I loss rect degree K
  obtain ⟨par,paid⟩ := elect I (fun i => loss i+(K:ℝ))
  refine ⟨par,?_⟩
  intro i hi
  have price : (loss i+(K:ℝ))*(par.β+par.η) ≤ 1/160 := paid i hi
  have bound : loss i*(par.β+par.η)+(K:ℝ)*par.β ≤ 1/160 := by
    linarith only [price,mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K:ℝ)) par.eta_pos.le]
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le)).trans bound,
    bound,?_⟩
  intro h₀ R H hp small pos moment
  have chain (s : Finset (Fin (L+1))) : (∏ j ∈ s, R^(degree j)) = R^(∑ j ∈ s, degree j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,pow_add,ih]
  rw [chain]
  apply (mul_le_mul_of_nonneg_right (moment K) (Real.rpow_nonneg hp.le _)).trans
  rw [mul_assoc,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [bound])) (pow_nonneg pos _)

#print axioms registered_slot_moment_election

end RegisteredKernelProjection

end RegisteredPhysicalSlotSolve
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
