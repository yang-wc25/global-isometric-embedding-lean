import CriticalEmbedding.SignedPencils.P04.RegisteredPacketModePlacement
import CriticalEmbedding.SignedPencils.P04.RegisteredRecipeFrame

/-! # The C51 realized reader and installed packet on one normal history

The source of every receiver and of every residual Fourier coefficient
is preserved through the complete finite recipe. No projection identity
or spatial derivative is supplied as an input.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Bundle Manifold Module Set Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Reference CriticalEmbedding.Coefficients
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Convergence CriticalEmbedding.Installation.NativeCircleJets
open scoped Classical BigOperators InnerProductSpace ContDiff Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M Rest Ord Res Ax Mode Site Reg Donor Copy S : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {n p m k q : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)] [∀ x, CompleteSpace (Fib x)]

theorem realized_recipe_packet_jet (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (F : M → Eu p)
    (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Eu n)) F x) (initialWeak : Fin k → M → Eu p)
    (base : Recipe M m k) (χ : Fin m → M → ℝ) (r : Fin m → FiniteInstallationFamily.Scale)
    (height : Fin m → ℝ) (s : FiniteInstallationFamily.Scale) (μ : ℝ) (inv : Eu n → M)
    (pay : Donor → Fin m) (receive : Ax → Option (Fin m)) (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n p p) :
    let cols := recipeInitialColumns names F seed initialWeak
    let old := strengthRecipe base χ w.C
    let states := realize (n:=n) old cols F r height s μ
    let post := states (m+1)
    ∀ (valid : cols.Valid (n:=n) old F) (doors : ∀ h≤m, ProjectionDoor (n:=n) (states h).F (states (h+1)).F)
      (includeWeak : (x : Eu n) → Fib x →ₗᵢ[ℝ] initialRegisteredResidual (n:=n) F cols (inv x)),
    let carries := realize_carries old cols F r height s μ valid doors (m+1)
    let frame := realizedRecipeFrame names base χ w.C F seed initialWeak r height s μ inv w.point valid doors
    let actual := recipeMaterialWindow w (post.F ∘ inv) frame (fun j => names.symm (.inl (pay j)))
    let Q := fun x => (registeredWeakPlacement F cols post carries (inv x)).comp (includeWeak x)
    let axis := fun a x => post.read (initialRegisteredAxis cols (receive a)) (inv x)
    w.main = TerminalMetricBudget.InstalledPacket.packet T data Q axis →
    ∀ (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (t : PencilStressCoordinates n) (i : Fin q)
      (y : Eu n),
      let x := (registeredStressCoordinates b j).symm t
      let trueRow := fun z => terminalTensorStressRead j (readTensor (frame.reader actual.C z)
        (packetAcceleration actual.main actual.center actual.scale z)) x i
      let weak := fun z (a : TerminalMetricBudget.InstalledPacket.Label data × Fin 2) => match a.1 with
        | .inl l => includeWeak (actual.point z) (registeredWeakFourierMode T data actual z l a.2)
        | .inr _ => 0
      let coeff := fun z (a : TerminalMetricBudget.InstalledPacket.Label data × Fin 2) => match a.1 with
        | .inl _ => (0 : Option (Fin m) → ℝ)
        | .inr u => Pi.single (receive u.1) (registeredMasterFourierMode T data actual z u a.2)
      let predicted := fun z => frame.gain actual.C i z * ∑ a : TerminalMetricBudget.InstalledPacket.Label data × Fin 2,
        registeredSplitCoefficient F cols (inv (actual.point z)) (weak z a) (coeff z a)
          (registeredRecipeTest names F seed initialWeak (inv (actual.point z)) i) *
            dotProduct (materialSquareRow ((terminalCovectorBasis b).equivFun
              (fderiv ℝ (actual.main.phase a.1) (actual.point z)))) t
      trueRow y = predicted y ∧ fderiv ℝ trueRow y = fderiv ℝ predicted y := by
  intro cols old states post valid doors includeWeak carries frame actual Q axis hp b j t i y x trueRow weak coeff predicted
  let point := fun z : Eu n => inv (actual.point z)
  let test := fun z => registeredRecipeTest names F seed initialWeak (point z)
  refine registered_split_packet_jet j actual frame b F cols old valid post carries point y weak coeff test ?_ ?_ t i
  · exact Filter.Eventually.of_forall fun z l => realized_recipe_frame_split names F seed initialWeak base χ w.C
      r height s μ inv w.point valid doors z l
  · refine Filter.Eventually.of_forall ?_
    intro z a
    rcases a with ⟨label,h⟩
    cases label with
    | inl l =>
      exact registered_common_packet_modes F cols old valid post carries inv
        includeWeak receive T data actual hp z (.inl l,h)
    | inr u =>
      exact registered_common_packet_modes F cols old valid post carries inv
        includeWeak receive T data actual hp z (.inr u,h)

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.realized_recipe_packet_jet
