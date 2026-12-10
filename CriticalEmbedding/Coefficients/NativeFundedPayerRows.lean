import CriticalEmbedding.Endpoint.RealizedShapeHistory

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Manifold GlobalEmbedding.Paper Endpoint Installation Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget Convergence Convergence.Smoothing
open scoped ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private theorem recipe_window_of_field_eq {Reg Lab Donor Copy : Type*}
    {n d N q : ℕ} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    (w : Window Reg Lab Donor Copy n d N) (map : Eu n → Eu N)
    (f : OldFrame n N q) (payer : Donor → Fin q)
    (old : nativePosition map w.center w.scale = w.old)
    (phase : ∀ j, f.phase (payer j)=w.donorPhase j)
    (weight : ∀ j y, f.modelWeight w.C (payer j) y = w.donorStrength j y)
    (axis : ∀ j y, f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))=w.donorColumn j y) :
    recipeMaterialWindow w map f payer = w := by
  have ph : (fun j => f.phase (payer j)) = w.donorPhase := funext phase
  have wt : (fun j y => f.modelWeight w.C (payer j) y) = w.donorStrength :=
    funext fun j => funext (weight j)
  have col : (fun j y => f.frame y (EuclideanSpace.basisFun (Fin q) ℝ (payer j))) = w.donorColumn :=
    funext fun j => funext (axis j)
  change {w with old := nativePosition map w.center w.scale, donorPhase := _, donorStrength := _, donorColumn := _} = w
  rw [old,ph,wt,col]

/-- A strength recipe reads the actual final state, even after the target
is reindexed by an isometry. The ordinary axes are read from the original
bank, not chosen separately for each observation. -/
theorem funded_carried_payer_window {n m k N p q d : ℕ} {M Rest Reg Lab Copy : Type*}
    [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    [Fintype Lab] [Fintype Copy]
    (w : Window Reg Lab (Fin m) Copy n d p) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (inv : Eu n → M)
    (targetIso : Eu N ≃ₗᵢ[ℝ] Eu p) (F : M → Eu N)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,Eu n)) F x)
    (bank : InitialColumns M N m k) (same : recipeInitialColumns names F seed bank.weak = bank)
    (st : State M N) (carry : Carries (n:=n) F st) (accel : M → Eu N) :
    let data := strengthRecipe base χ w.C
    let physical := fun x => targetIso (st.F (inv x))
    let axes := fun y => targetIso.toLinearIsometry.comp (recipeCarriedAxes F seed st carry (inv (w.point y)))
    let frame := recipeTerminalFrame names data χ inv w.point axes (fun x => targetIso (accel x))
    nativePosition physical w.center w.scale = w.old →
    (∀ j, data.phase j ∘ inv = w.donorPhase j) →
    (∀ j y, data.amplitude j (inv (w.point y)) = w.donorStrength j y) →
    (∀ j y, targetIso (st.read (bank.measured j) (inv (w.point y))) = w.donorColumn j y) →
    recipeMaterialWindow w physical frame (fun j => names.symm (.inl j)) = w := by
  intro data physical axes frame old ph wt row
  have readout := recipeTerminalFrame_ordinary names base χ w.C inv w.point axes (fun x => targetIso (accel x))
  apply recipe_window_of_field_eq w physical frame (fun j => names.symm (.inl j)) old
  · intro j
    exact (readout j 0).2.1.trans (ph j)
  · intro j y
    exact (readout j y).2.2.trans (wt j y)
  · intro j y
    have measured := recipeCarriedAxes_measured names F seed bank.weak st carry j (inv (w.point y))
    rw [same] at measured
    exact (congrArg (fun v : Eu N => targetIso v) measured).trans (row j y)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
