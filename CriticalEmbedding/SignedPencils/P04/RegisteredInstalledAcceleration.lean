import CriticalEmbedding.SignedPencils.P04.RegisteredPolarSplitting

/-! # The genuine four-part acceleration in the common transported splitting

The terminal residual inclusion is constructed as an actual linear isometry
using the ordinary/pulse state's action on the full original normal. The
master uses its named axis under exactly that action. Their projections
are computed on the terminal Fourier data before any jet estimate.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Bundle Manifold Module Set GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Reference CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical BigOperators InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n p m k : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

/-- The actual weak placement accepted by the original terminal
installation; its isometry law follows from the common finite polar. -/
def registeredWeakPlacement (F : M → Eu p) (cols : InitialColumns M p m k)
    (state : State M p) (carries : Carries (n:=n) F state) (x : M) :
    initialRegisteredResidual (n:=n) F cols x →ₗᵢ[ℝ] Eu p where
  toLinearMap := (state.G x).toLinearMap.comp (initialRegisteredResidual (n:=n) F cols x).subtype
  norm_map' z := by
    change ‖state.G x z.val‖ = ‖z.val‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using carries.inner_eq x z.val z.val z.property.1 z.property.1

private theorem split_pure_pairings (F : M → Eu p) (cols : InitialColumns M p m k)
    (data : Recipe M m k) (valid : cols.Valid (n:=n) data F) (state : State M p) (carries : Carries (n:=n) F state)
    (x : M) :
    let H := fun i => state.read (initialRegisteredAxis cols i) x
    let Q := registeredWeakPlacement F cols state carries x
    (∀ i z, inner ℝ (H i) (Q z) = 0) ∧
    (∀ i h, inner ℝ (H i) (H h) = if i=h then 1 else 0) ∧
    (∀ z h, inner ℝ (Q z) (H h) = 0) ∧ ∀ z w, inner ℝ (Q z) (Q w) = inner ℝ z.val w.val := by
  intro H Q
  have weak (i) (z : initialRegisteredResidual (n:=n) F cols x) : inner ℝ (H i) (Q z) = 0 := by
    have hw := (registeredSplitMode_pairings F cols data valid state carries x z 0).1 i
    simpa [H,Q,registeredWeakPlacement,registeredSplitMode] using hw
  refine ⟨weak,?_,fun z h => (real_inner_comm _ _).trans (weak h z),?_⟩
  · intro i h
    have hm := (registeredSplitMode_pairings F cols data valid state carries x 0 (Pi.single h 1)).1 i
    simpa [registeredSplitMode,H,State.read,Pi.single_apply,ite_smul,eq_comm] using hm
  · intro z w
    exact Q.inner_map_map z w

variable {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg]
    {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)] [∀ x, CompleteSpace (Fib x)]

/-- The held projection is the sum of precisely the master entries
assigned to that axis. Each complementary projection is the full
four-harmonic residual pairing and contains no receiving master. -/
theorem registered_installed_acceleration_projections
    (F : M → Eu p) (cols : InitialColumns M p m k) (old : Recipe M m k) (valid : cols.Valid (n:=n) old F)
    (state : State M p) (carries : Carries (n:=n) F state) (point : Eu n → M)
    (includeWeak : (z : Eu n) → Fib z →ₗᵢ[ℝ] initialRegisteredResidual (n:=n) F cols (point z))
    (receive : Ax → Option (Fin m)) (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (center : Eu n) (scale : FiniteInstallationFamily.Scale) (y v u : Eu n) :
    let x := center+(scale:ℝ) • y
    let Q := fun z => (registeredWeakPlacement F cols state carries (point z)).comp (includeWeak z)
    let axis := fun a z => state.read (initialRegisteredAxis cols (receive a)) (point z)
    let A := installedAcceleration T data Q axis center scale y v u
    let master := fun a : TerminalMetricBudget.InstalledPacket.MasterEntry data =>
      let φ := T.read (T.masterRow (a.2.2.1,a.2.2.2))
      let ξ := fderiv ℝ φ x
      ξ v * ξ u * data.cutoff a.2.1 x * Real.cos (φ x / (scale:ℝ)) *
        (-(data.masterAmplitude * data.code a.1 a.2.2.1))
    let coefficient := fun l : ↥data.residual =>
      let φ := T.read (T.residualRow l)
      let ξ := fderiv ℝ φ x
      ξ v * ξ u * data.residualMask l x
    let wave := fun l : ↥data.residual =>
      let φ := T.read (T.residualRow l)
      trigWave Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel l x) (T.sinAccel l x)
        (fun a => (a : ℝ) * (φ x / (scale:ℝ)))
    (∀ i, inner ℝ (state.read (initialRegisteredAxis cols i) (point x)) A =
      ∑ a : TerminalMetricBudget.InstalledPacket.MasterEntry data, if i = receive a.1 then master a else 0) ∧
    ∀ z : initialRegisteredResidual (n:=n) F cols (point x),
      inner ℝ (state.G (point x) z.val) A =
        ∑ l : ↥data.residual, coefficient l * inner ℝ z.val ((includeWeak x (wave l)).val) := by
  intro x Q axis A master coefficient wave
  let H := fun i => state.read (initialRegisteredAxis cols i) (point x)
  let J := registeredWeakPlacement F cols state carries (point x)
  obtain ⟨hHQ,hHH,hQH,hQQ⟩ := split_pure_pairings F cols old valid state carries (point x)
  have actual : A = (∑ l : ↥data.residual, coefficient l • J (includeWeak x (wave l))) +
      ∑ a : TerminalMetricBudget.InstalledPacket.MasterEntry data, master a • H (receive a.1) := rfl
  constructor
  · intro i
    rw [actual]
    change inner ℝ (H i) _ = _
    simp only [inner_add_right,inner_sum,real_inner_smul_right]
    have W (l : ↥data.residual) : inner ℝ (H i) (J (includeWeak x (wave l))) = 0 := hHQ _ _
    simp only [W,mul_zero,Finset.sum_const_zero,zero_add]
    apply Finset.sum_congr rfl
    intro a _
    have M : inner ℝ (H i) (H (receive a.1)) = if i = receive a.1 then 1 else 0 := hHH _ _
    rw [M]
    by_cases hi : i=receive a.1 <;> simp [hi]
  · intro z
    rw [actual]
    change inner ℝ (J z) _ = _
    simp only [inner_add_right,inner_sum,real_inner_smul_right]
    have M (a : TerminalMetricBudget.InstalledPacket.MasterEntry data) : inner ℝ (J z) (H (receive a.1)) = 0 := hQH _ _
    simp only [M,mul_zero,Finset.sum_const_zero,add_zero]
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun a : ℝ => coefficient l * a) (hQQ z (includeWeak x (wave l)))

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_installed_acceleration_projections
