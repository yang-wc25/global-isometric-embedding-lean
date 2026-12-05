import CriticalEmbedding.NewBatch06.PhysicalCompatibilityContinuation
import CriticalEmbedding.NewBatch06.PhysicalHessian

/-! The same continued physical compatibility root supplies the actual
smooth columns for one positive interpolating Hessian. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {E W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem contDiffAt_physicalColumns
    (M : E → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) {x : E}
    (hM : ∀ v : Fin 2, ContDiffAt ℝ ∞ (fun y => M y (b v)) x) :
    ContDiffAt ℝ ∞ (fun y => physicalRightColumns (M y) b) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have heq : (fun y => physicalRightColumns (M y) b i j) =
      (fun y => (M y (b 0) i j : ℂ) + (M y (b 1) i j : ℂ) * Complex.I) :=
    funext fun y => (Complex.re_add_im (physicalRightColumns (M y) b i j)).symm
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mp (contDiffAt_pi.mp (hM 0) i) j)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (contDiffAt_pi.mp (contDiffAt_pi.mp (hM 1) i) j)).mul contDiffAt_const)

omit [DecidableEq ι] in
private theorem contDiffAt_chartColumns
    (M : E → Matrix ι (Fin 2) ℂ) (g : E → ℂ) {x : E}
    (hM : ContDiffAt ℝ ∞ M x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => rightChartColumns (M y) (g y)) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  change ContDiffAt ℝ ∞ (fun y => M y i j + g y * conj (M y i j)) x
  have hij := contDiffAt_pi.mp (contDiffAt_pi.mp hM i) j
  exact hij.add (hg.mul (Complex.conjCLE.contDiff.contDiffAt.comp x hij))

omit [DecidableEq ι] in
private theorem phaseCompatibilityMatrix_zero_of_entry
    (U V : Matrix ι (Fin 2) ℂ) (h : phaseCompatibilityMatrix U V 0 1 = 0) :
    phaseCompatibilityMatrix U V = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [phaseCompatibilityMatrix, Matrix.mul_apply, mul_comm]
  · exact h
  · simpa [phaseCompatibilityMatrix, Matrix.mul_apply, mul_comm] using congrArg Neg.neg h
  · simp [phaseCompatibilityMatrix, Matrix.mul_apply, mul_comm]

/-- A given smooth root of the actual physical compatibility equation gives
one smooth positive Hessian on its very same chart columns. -/
theorem exists_smooth_hessian_along_physical_root
    (X F : E → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (x₀ : E) (g : E → ℂ)
    (hX : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (b v)) x)
    (hF : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (b v)) x)
    (hg₀ : g x₀ = 0) (hg : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ g x)
    (hroot : ∀ᶠ x in 𝓝 x₀, physicalCompatibilityCurve
      (physicalRightColumns (X x) b) (physicalRightColumns (F x) b) (g x) = 0)
    (hT : (phaseRowGram (physicalRightColumns (X x₀) b)
      (physicalRightColumns (F x₀) b)).PosDef) :
    ∃ H : E → Matrix ι ι ℂ,
      let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
      let V := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
      ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ V x ∧
        phaseCompatibilityMatrix (U x) (V x) = 0 ∧
        ContDiffAt ℝ ∞ H x ∧ (H x).transpose = H x ∧ H x * U x = V x ∧
        (phaseImaginaryWeight (H x)).PosDef := by
  let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
  let V := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
  have hU : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ U x := by
    filter_upwards [eventually_all.2 hX, hg] with x hXx hgx
    exact contDiffAt_chartColumns _ g (contDiffAt_physicalColumns X b hXx) hgx
  have hV : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ V x := by
    filter_upwards [eventually_all.2 hF, hg] with x hFx hgx
    exact contDiffAt_chartColumns _ g (contDiffAt_physicalColumns F b hFx) hgx
  have hzero : ∀ᶠ x in 𝓝 x₀, phaseCompatibilityMatrix (U x) (V x) = 0 :=
    hroot.mono fun x hx => phaseCompatibilityMatrix_zero_of_entry (U x) (V x) hx
  have hbase : (phaseRowGram (U x₀) (V x₀)).PosDef := by
    simpa [U, V, rightChartColumns, hg₀] using hT
  obtain ⟨H, hH⟩ := exists_smooth_physical_hessian U V x₀ hU hV hzero hbase
  refine ⟨H, ?_⟩
  filter_upwards [hU, hV, hzero, hH] with x hUx hVx hz hHx
  exact ⟨hUx, hVx, hz, hHx⟩

/-- Continue one simple physical root, retain its joint local uniqueness,
and produce a positive Hessian on those same smooth chart columns. -/
theorem exists_nearby_smooth_physical_root_and_hessian
    (X F : E → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (x₀ : E)
    (hX : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => X y (b v)) x)
    (hF : ∀ v : Fin 2, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => F y (b v)) x)
    (hroot : phaseCompatibilityMatrix
      (physicalRightColumns (X x₀) b) (physicalRightColumns (F x₀) b) 0 1 = 0)
    (him : (phaseRowGram (physicalRightColumns (X x₀) b)
      (physicalRightColumns (F x₀) b) 0 1).im ≠ 0)
    (hT : (phaseRowGram (physicalRightColumns (X x₀) b)
      (physicalRightColumns (F x₀) b)).PosDef) :
    ∃ g : E → ℂ, ∃ H : E → Matrix ι ι ℂ, g x₀ = 0 ∧
      (let U := fun x => rightChartColumns (physicalRightColumns (X x) b) (g x)
       let V := fun x => rightChartColumns (physicalRightColumns (F x) b) (g x)
       ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ g x ∧ ‖g x‖ < 1 ∧
         ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ V x ∧
         phaseCompatibilityMatrix (U x) (V x) = 0 ∧
         ContDiffAt ℝ ∞ H x ∧ (H x).transpose = H x ∧ H x * U x = V x ∧
         (phaseImaginaryWeight (H x)).PosDef) ∧
      ∀ᶠ w : E × ℂ in 𝓝 (x₀, 0), physicalCompatibilityCurve
        (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔
          g w.1 = w.2 := by
  obtain ⟨g, hg₀, hg, hz, hgraph⟩ :=
    exists_nearby_smooth_physical_compatibility_root X F b x₀ hX hF hroot him
  obtain ⟨H, hH⟩ := exists_smooth_hessian_along_physical_root X F b x₀ g hX hF hg₀ hg hz hT
  have hsmall : ∀ᶠ x in 𝓝 x₀, ‖g x‖ < 1 :=
    hg.self_of_nhds.continuousAt.norm.eventually (isOpen_Iio.mem_nhds (by simp [hg₀]))
  refine ⟨g, H, hg₀, ?_, hgraph⟩
  filter_upwards [hg, hsmall, hH] with x hgx hx hHx
  exact ⟨hgx, hx, hHx⟩

end CriticalEmbedding.NewBatch06
