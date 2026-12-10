import CriticalEmbedding.Endpoint.CompleteFramePrices
import CriticalEmbedding.Installation.FiniteInstallationFamily

/-! # The complete C51 recipe frame in the common packet splitting

Every output is taken from the same initial named frame and the final
ordinary/pulse state. The unused output columns belong to the initial
normal complement of all measured axes and the pulse axis.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Bundle Manifold Module Set Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Convergence CriticalEmbedding.Installation.NativeCircleJets
open scoped Classical BigOperators InnerProductSpace ContDiff Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M Rest : Type*} {n p m k q : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

/-- The spare is the last held unit of the pulse. -/
def initialRegisteredAxis (cols : InitialColumns M p m k) : Option (Fin m) → M → Eu p
  | none => cols.spare
  | some i => cols.measured i

/-- All residual directions, including arbitrary optional coefficient
columns, lie in this fiber before the common rotation and polar. -/
def initialRegisteredResidual (F : M → Eu p) (cols : InitialColumns M p m k) (x : M) : Submodule ℝ (Eu p) :=
  normalSpace (I := 𝓘(ℝ,Eu n)) F x ⊓
    (Submodule.span ℝ (Set.range (fun i : Option (Fin m) => initialRegisteredAxis cols i x)))ᗮ

/-- A held output is tested on its transported registered axis. A
complementary output uses the transported original weak normal. -/
def registeredSplitTest (F : M → Eu p) (cols : InitialColumns M p m k) (state : State M p) (x : M) :
    Option (Fin m) ⊕ initialRegisteredResidual (n:=n) F cols x → Eu p
  | .inl i => state.read (initialRegisteredAxis cols i) x
  | .inr s => state.G x s.val

/-- The residual test is the actual named seed column of the complete
frame. Orthogonality to the full held span follows from the single
initial isometry, including the pulse axis. -/
def registeredRecipeResidualTest (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x) (weak : Fin k → M → Eu p)
    (x : M) (u : Rest) : initialRegisteredResidual (n:=n) F (recipeInitialColumns names F seed weak) x := by
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let z := seed x (e (names.symm (.inr (.inr u))))
  let cols := recipeInitialColumns names F seed weak
  have pair {i : Fin q} (hi : i ≠ names.symm (.inr (.inr u))) :
      inner ℝ ((seed x (e i)).val) z.val = 0 :=
    ((seed x).inner_map_map (e i) (e (names.symm (.inr (.inr u))))).trans (e.orthonormal.inner_eq_zero hi)
  have old (h : Option (Fin m)) : inner ℝ (initialRegisteredAxis cols h x) z.val = 0 := by
    cases h with
    | none =>
      apply pair (i := names.symm (.inr (.inl ())))
      exact fun h => by simpa using congrArg names h
    | some a =>
      apply pair (i := names.symm (.inl a))
      exact fun h => by simpa using congrArg names h
  refine ⟨z.val,z.property,?_⟩
  let L := innerSL ℝ z.val
  have kill : Submodule.span ℝ (Set.range (fun i : Option (Fin m) => initialRegisteredAxis cols i x)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (real_inner_comm _ _).trans (old i)
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  exact (real_inner_comm _ _).trans (show inner ℝ z.val v = 0 from kill hv)

def registeredRecipeTest (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x) (weak : Fin k → M → Eu p)
    (x : M) (i : Fin q) : Option (Fin m) ⊕ initialRegisteredResidual (n:=n) F (recipeInitialColumns names F seed weak) x :=
  match names i with
  | .inl a => .inl (some a)
  | .inr (.inl _) => .inl none
  | .inr (.inr u) => .inr (registeredRecipeResidualTest names F seed weak x u)

/-- The equality for the full C51 reader columns, before taking any
particular chart or any of the master and residual modes. -/
theorem recipe_carried_axes_split (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x) (weak : Fin k → M → Eu p)
    (state : State M p) (carries : Carries (n:=n) F state) (x : M) (i : Fin q) :
    recipeCarriedAxes F seed state carries x (EuclideanSpace.basisFun (Fin q) ℝ i) =
      registeredSplitTest F (recipeInitialColumns names F seed weak) state x (registeredRecipeTest names F seed weak x i) := by
  obtain ⟨u,rfl⟩ := names.symm.surjective i
  rcases u with a | (⟨⟩ | a)
  · simpa only [registeredRecipeTest,Equiv.apply_symm_apply,registeredSplitTest,initialRegisteredAxis] using
      recipeCarriedAxes_measured names F seed weak state carries a x
  · simpa only [registeredRecipeTest,Equiv.apply_symm_apply,registeredSplitTest,initialRegisteredAxis,recipePulseIndex] using
      recipeCarriedAxes_pulse names F seed weak state carries x
  · simp only [registeredRecipeTest,Equiv.apply_symm_apply,registeredSplitTest] <;> rfl

/-- The physical recipe supplied to the terminal comparison uses the
post-pulse state of the original realization at every output. -/
theorem realized_recipe_frame_split (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x) (weak : Fin k → M → Eu p)
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (C : ℝ) (r : Fin m → FiniteInstallationFamily.Scale)
    (height : Fin m → ℝ) (s : FiniteInstallationFamily.Scale) (μ : ℝ) (inv : Eu n → M) (point : Eu n → Eu n) :
    let cols := recipeInitialColumns names F seed weak
    let data := strengthRecipe base χ C
    let states := realize (n:=n) data cols F r height s μ
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ h≤m, ProjectionDoor (n:=n) (states h).F (states (h+1)).F),
      let frame := realizedRecipeFrame names base χ C F seed weak r height s μ inv point valid doors
      ∀ y i, frame.frame y (EuclideanSpace.basisFun (Fin q) ℝ i) =
        registeredSplitTest F cols (states (m+1)) (inv (point y)) (registeredRecipeTest names F seed weak (inv (point y)) i) := by
  intro cols data states valid doors frame y i
  exact recipe_carried_axes_split names F seed weak (states (m+1))
    (realize_carries data cols F r height s μ valid doors (m+1)) (inv (point y)) i

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.recipe_carried_axes_split
#print axioms CriticalEmbedding.SignedPencils.P04.realized_recipe_frame_split
