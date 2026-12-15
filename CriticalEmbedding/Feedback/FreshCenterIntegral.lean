import CriticalEmbedding.Feedback.FreshCenterSweep
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Module (Basis)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Matrix MatrixOrder ComplexOrder ComplexConjugate Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Endpoint.GaussianPrimary
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 3200000

variable {n : ℕ}
local notation "X₀" => E n
local notation "Y₀" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "coord" => EuclideanSpace.equiv I₀ ℝ
local notation "Pos₀" => {d : ℝ // 0<d}

section Scan
variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] [SecondCountableTopology Θ]
section Equation
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)

def freshCenterRow (E : Jₜ → ℝ) (U : X₀ →L[ℝ] Z)
    (point : Θ → Z) (h d : ℝ) (w : X₀ × Θ) (x : X₀) : ℝ :=
  E (((h,point w.2 + U x - U (d • w.1)),x),w.1)

/-- Differentiate the parameter row at its real shifted centre. The
choice of angular node and the integration offset are held fixed. -/
theorem fresh_center_row (E : Jₜ → ℝ) (U : X₀ →L[ℝ] Z) (point : Θ → Z)
    (pt : Continuous point) (h d : ℝ) (x : X₀) (k : ℕ)
    (smooth : ∀ z y, ContDiffAt ℝ ∞ E (((h,z),x),y)) :
    let f := freshCenterRow E U point h d
    (∀ w, ContDiffAt ℝ ∞ (f w) x) ∧
      Continuous (fun w => iteratedFDeriv ℝ k (f w) x) ∧
    ∀ w, iteratedFDeriv ℝ k (f w) x =
      iteratedFDeriv ℝ k (fun u => E (((h,point w.2+U x-U (d • w.1)+U u),x+u),w.1)) 0 := by
  intro f
  let lift := fun w : X₀ × Θ => (((h,point w.2 + U x - U (d • w.1)),x),w.1)
  have reg (w) : ContDiffAt ℝ ∞ E (lift w) := smooth _ _
  have shape (w) : iteratedFDeriv ℝ k (f w) x =
      iteratedFDeriv ℝ k (fun u => E (((h,point w.2+U x-U (d • w.1)+U u),x+u),w.1)) 0 := by
    have eq : (fun u => E (((h,point w.2+U x-U (d • w.1)+U u),x+u),w.1)) =
        fun u => f w (x+u) := by
      funext u
      unfold f freshCenterRow
      rw [map_add,sub_add_eq_add_sub,add_assoc]
    rw [eq,iteratedFDeriv_comp_add_left,add_zero]
  refine ⟨fun w => ?_,?_,shape⟩
  · exact (reg w).comp x (show ContDiffAt ℝ ∞ (fun z => (((h,point w.2+U z-U (d • w.1)),z),w.1)) x by fun_prop)
  let B := freshCenterTangent U
  let pull : (Jₜ [×k]→L[ℝ] ℝ) →L[ℝ] (X₀ [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => B)
  have ss (w) : iteratedFDeriv ℝ k (f w) x = pull (iteratedFDeriv ℝ k E (lift w)) :=
    (shape w).trans (fresh_center_movie U E _ x w.1 h k (reg w))
  have cc : Continuous lift := by unfold lift; fun_prop
  simp_rw [ss]
  exact pull.continuous.comp (continuous_iff_continuousAt.mpr fun w =>
    ((reg w).continuousAt_iteratedFDeriv (k:=k) (by simp)).comp cc.continuousAt)

end Equation

section Centered
variable {Z S τ M «ι» : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»] {k : ℕ}
local notation "N₀" => E k
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "P₀" => (ℝ × Z) × X₀

/-- Integrated defect, before fixing the amplitude ratio, with the
actual observer and centre differentiated together. The fee is per
unit angular mass. A product integral avoids any cardinality of a
chosen finite address set. -/
theorem fresh_center_integral (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀)
    (μ α : ℝ) (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀)) (b weight : Z → ℝ)
    (m «D» : ℕ) (K Ω : Set Z) (L O : Set X₀) (ck : IsCompact K) (cl : IsCompact L)
    (opΩ : IsOpen Ω) (op : IsOpen O) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : N₀,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pos : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω) (sf : ∀ f∈fs,SmoothColumnOn Ω f) (a l : I₀) :
    tsupport weight ⊆ K →
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» a l
    ∃ B ≥ (0:ℝ), ∀ (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → Z),
      Continuous point → ∀ (U : X₀ →L[ℝ] Z), ‖U‖ ≤ 1 →
      ∀ h ∈ Icc (0:ℝ) 1, ∀ b₀ ∈ Icc (0:ℝ) 1,
      let row := freshCenterRow E U point h (h*b₀)
      let zeroWidth := freshCenterRow E U point 0 0
      let law := (volume : Measure X₀).prod ν
      let gap := fun w => row w - zeroWidth w
      ∀ x ∈ interior L, ∀ k ≤ m,
        let F := fun z => ∫ w, gap w z ∂law
        iteratedFDeriv ℝ k F x = (∫ w, iteratedFDeriv ℝ k (gap w) x ∂law) ∧
        ‖iteratedFDeriv ℝ k F x‖ ≤ ν.real univ * B * h := by
  intro live E
  obtain ⟨smooth,c,cp,C,cn,estimate⟩ := fresh_center_sweep basis j μ α G frame strength H ξ fs b weight
    m «D» K Ω L O ck cl opΩ op ko lo phys imm hf ht normal sH sξ symm pos sb sw sf a l live
  let decay := fun Y : X₀ => Real.exp (-c*‖Y‖^2)
  let B := C * ∫ Y, decay Y
  have bpos : 0 ≤ B := mul_nonneg cn (integral_nonneg (fun _ => (Real.exp_pos _).le))
  refine ⟨B,bpos,?_⟩
  intro ν fin point pt U size h hh b₀ hb row zeroWidth law gap
  have paid (x) (hx : x∈interior L) (k : ℕ) (hk : k≤m) :
      (∀ w,ContDiffAt ℝ ∞ (gap w) x) ∧
      Continuous (fun w => iteratedFDeriv ℝ k (gap w) x) ∧
      ∀ w,‖iteratedFDeriv ℝ k (gap w) x‖ ≤ (C*h)*decay w.1 := by
    have xl : x∈L := interior_subset hx
    obtain ⟨sH₁,mH₁,zH₁⟩ := fresh_center_row E U point pt h (h*b₀) x k
      (fun z y => smooth z x xl h hh y)
    obtain ⟨sH₀,mH₀,zH₀⟩ := fresh_center_row E U point pt 0 0 x k
      (fun z y => smooth z x xl 0 ⟨le_rfl,zero_le_one⟩ y)
    have sub (w) : iteratedFDeriv ℝ k (gap w) x =
        iteratedFDeriv ℝ k (row w) x - iteratedFDeriv ℝ k (zeroWidth w) x :=
      iteratedFDeriv_sub_apply ((sH₁ w).of_le (by simp)) ((sH₀ w).of_le (by simp))
    refine ⟨fun w => (sH₁ w).sub (sH₀ w),?_,?_⟩
    · simp_rw [sub]
      exact mH₁.sub mH₀
    intro w
    rw [sub]
    unfold row zeroWidth
    rw [zH₁,zH₀,zero_smul,map_zero,sub_zero]
    exact estimate U size (point w.2 + U x) x w.1 xl h b₀ hh hb k hk
  have integrable : Integrable decay := integrable_floor_gaussian n cp
  have envelope : Integrable (fun w:X₀ × Θ => (C*h)*decay w.1) law :=
    (integrable.const_mul _).comp_fst ν
  have rows : MaterialIntegralRows m ⟨1,one_pos⟩ (interior L) law gap := {
    openDomain := isOpen_interior
    regular := ae_of_all _ fun w x hx => ((paid x hx 0 (Nat.zero_le _)).1 w).contDiffWithinAt
    measurable := fun k hk x hx => (paid x hx k hk).2.1.aestronglyMeasurable
    envelope := fun _ w => (C*h)*decay w.1
    integrable := fun _ _ => envelope
    nonnegative := fun _ _ => ae_of_all _ (fun w => mul_nonneg (mul_nonneg cn hh.1) (Real.exp_pos _).le)
    bound := fun k hk => ae_of_all _ fun w x hx => by
      simpa only [one_pow,one_mul] using (paid x hx k hk).2.2 w }
  intro x hx k hk F
  have eq := rows.integral_jet hk hx
  refine ⟨eq,?_⟩
  unfold F
  rw [eq]
  apply (norm_integral_le_of_norm_le envelope (ae_of_all _ (paid x hx k hk).2.2)).trans_eq
  change (∫ w:X₀ × Θ, (fun Y => (C*h)*decay Y) w.1 ∂(volume : Measure X₀).prod ν) = _
  rw [integral_fun_fst (μ := volume) (ν := ν) (fun Y : X₀ => (C*h)*decay Y),
    smul_eq_mul,integral_const_mul]
  unfold B
  ring

end Centered
end Scan
#print axioms fresh_center_integral
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
