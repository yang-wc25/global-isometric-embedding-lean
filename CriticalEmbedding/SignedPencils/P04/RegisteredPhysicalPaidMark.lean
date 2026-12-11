import CriticalEmbedding.SignedPencils.P04.RegisteredOriginalHeldTable

/-! # The paid material mark of the original carried pulse

The physical chart point and the terminal scale determine the slow torus
angle. Its pulse coordinate is the amplitude times the norm of the
actual pre-pulse acceleration. Every funded output uses the resulting
single mark, including all the ordinary outputs.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {pos : 0<n} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _

/-- The material point, the native D raw torus values divided by the
terminal radius, and the actual pulse strength give a paid mark. -/
def registeredPhysicalPaidMark (D : NativeInventory I M n pos) (raw : D.Inputs → M → ℝ)
    (x : M) (s : ℝ) {lo hi : ℝ} (pulse : Icc lo hi) : PaidMark n M lo hi :=
  (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x,pulse)

/-- The reference torus angle at the constructed mark is the physical
angle of the native scalar on every bank and either primary slot. -/
theorem registered_physical_mark_angle (D : NativeInventory I M n pos) (raw : D.Inputs → M → ℝ)
    {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (x : M) (s : ℝ) {lo hi : ℝ} (pulse : Icc lo hi)
    (a : Fin 2) (l : Fin (count n)) (h : Fin 2) :
    ((publicScalar (fundedTorusAxis n) z raw a l h x/s : ℝ) : Real.Angle) =
      publicAngle (fundedTorusAxis n) z.elementary a l h (registeredPhysicalPaidMark D raw x s pulse).2.1 :=
  (publicAngle_physical (fundedTorusAxis n) z raw a l h s x).symm

/-- At every one of the original vertical positions, the old scalar
coefficient of the carried frame is the D multiplier. The free D
coupling and the terminal scale have separate types and roles here. -/
theorem registered_physical_mark_pulse {X : Type*} {m k q p rest : ℕ}
    (D : NativeInventory I M n pos) (raw : D.Inputs → M → ℝ)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (data : Recipe X m k) (χ : Fin m → X → ℝ)
    (inv : Eu n → X) (material : X → M) (point : Eu n → Eu n) (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p)
    (accel : X → Eu p) (C ε s : ℝ) (y : Eu n) {lo hi : ℝ}
    (pulseRange : data.pulseAmplitude (inv (point y))*‖accel (inv (point y))‖ ∈ Icc lo hi) :
    let f := recipeTerminalFrame names data χ inv point axes accel
    let x := inv (point y)
    let mark := registeredPhysicalPaidMark D raw (material x) s (lo := lo) (hi := hi)
      ⟨data.pulseAmplitude x*‖accel x‖,pulseRange⟩
    mark.1 = material x ∧ ∀ i : Fin (m+1), let g := registeredFundedPosition names i
      (if f.kind g = .ordinary then (1:ℝ) else f.gain C g y * f.modelWeight C g y) =
        paidPulse (Fin.last m) (ε,mark) i := by
  intro f x mark
  refine ⟨rfl,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · have h := recipeTerminalFrame_pulse names data χ C inv point axes accel y
    dsimp only at h
    simp only [registeredFundedPosition, Fin.lastCases_last]
    change (if f.kind (recipePulseIndex names)=.ordinary then (1:ℝ) else
      f.gain C (recipePulseIndex names) y * f.modelWeight C (recipePulseIndex names) y) = _
    rw [h.1,h.2.2]
    simp [OldFrame.gain,h.1,paidPulse,pulseDiagonal,mark,registeredPhysicalPaidMark,x]
  · have ne : a.castSucc ≠ Fin.last m := fun eq => by
      have hv := congrArg Fin.val eq
      change a.val=m at hv
      exact (Nat.ne_of_lt a.isLt) hv
    simp [registeredFundedPosition,f,recipeTerminalFrame,recipeKind,paidPulse,pulseDiagonal,ne]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_physical_mark_pulse
#print axioms CriticalEmbedding.SignedPencils.P04.registered_physical_mark_angle
