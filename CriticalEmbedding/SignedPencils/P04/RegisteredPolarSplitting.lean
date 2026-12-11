import CriticalEmbedding.Installation.FiniteInstallationFamily
import CriticalEmbedding.SignedPencils.P04.RegisteredPacketRows

/-! # The held and residual Fourier projections under the actual finite polar

The initial measured columns and the spare are the held frame. The residual
fiber is their orthogonal complement inside the initial normal. Every stage
of the actual installation transports both summands by the same operator.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Bundle Manifold Module Set Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Coefficients CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open scoped Classical BigOperators InnerProductSpace ContDiff Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n p m k : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

/-- The spare is the last held unit of the pulse. -/
def initialRegisteredAxis (cols : InitialColumns M p m k) : Option (Fin m) → M → Eu p
  | none => cols.spare
  | some i => cols.measured i

/-- All residual directions, including arbitrary optional coefficient
columns, lie in this fiber before the common rotation and polar. -/
def initialRegisteredResidual (F : M → Eu p) (cols : InitialColumns M p m k) (x : M) : Submodule ℝ (Eu p) :=
  normalSpace (I := 𝓘(ℝ,Eu n)) F x ⊓
    (Submodule.span ℝ (Set.range (fun i : Option (Fin m) => initialRegisteredAxis cols i x)))ᗮ

private theorem initial_axis_mem (F : M → Eu p) (cols : InitialColumns M p m k) (data : Recipe M m k)
    (valid : cols.Valid (n := n) data F) (i : Option (Fin m)) (x : M) :
    initialRegisteredAxis cols i x ∈ normalSpace (I := 𝓘(ℝ,Eu n)) F x := by
  cases i with
  | none => exact valid.spare_mem x
  | some i => exact valid.measured_mem i x

private theorem initial_axis_pair (F : M → Eu p) (cols : InitialColumns M p m k) (data : Recipe M m k)
    (valid : cols.Valid (n := n) data F) (i h : Option (Fin m)) (x : M) :
    inner ℝ (initialRegisteredAxis cols i x) (initialRegisteredAxis cols h x) = if i=h then 1 else 0 := by
  cases i with
  | none =>
    cases h with
    | none => simpa only [initialRegisteredAxis,ite_true] using valid.spare_inner x
    | some h =>
      change inner ℝ (cols.spare x) (cols.measured h x) = 0
      exact (real_inner_comm _ _).trans (valid.measured_spare h x)
  | some i =>
    cases h with
    | none => simpa [initialRegisteredAxis] using valid.measured_spare i x
    | some h => simpa [initialRegisteredAxis] using valid.measured_inner i h x

private theorem initial_axis_residual {F : M → Eu p} {cols : InitialColumns M p m k} (x : M)
    (r : initialRegisteredResidual (n:=n) F cols x) (i : Option (Fin m)) :
    inner ℝ (initialRegisteredAxis cols i x) (r : Eu p) = 0 :=
  ((Submodule.mem_orthogonal _ _).mp r.property.2) _ (Submodule.subset_span ⟨i,rfl⟩)

/-- One harmonic vector, decomposed at its source and pushed by the
actual old-state transport after all ordinary and pulse steps. -/
def registeredSplitMode (F : M → Eu p) (cols : InitialColumns M p m k) (state : State M p) (x : M)
    (r : initialRegisteredResidual (n:=n) F cols x) (c : Option (Fin m) → ℝ) : Eu p :=
  state.G x ((r : Eu p) + ∑ i, c i • initialRegisteredAxis cols i x)

/-- Every held test reads only its own receiving coefficient. A test
in the complementary normal reads the original residual pairing. -/
theorem registeredSplitMode_pairings (F : M → Eu p) (cols : InitialColumns M p m k) (data : Recipe M m k)
    (valid : cols.Valid (n:=n) data F) (state : State M p) (carries : Carries (n:=n) F state)
    (x : M) (r : initialRegisteredResidual (n:=n) F cols x) (c : Option (Fin m) → ℝ) :
    (∀ i, inner ℝ (state.read (initialRegisteredAxis cols i) x) (registeredSplitMode F cols state x r c) = c i) ∧
    ∀ s : initialRegisteredResidual (n:=n) F cols x,
      inner ℝ (state.G x s.val) (registeredSplitMode F cols state x r c) = inner ℝ s.val r.val := by
  let v := (r : Eu p) + ∑ i, c i • initialRegisteredAxis cols i x
  let N := normalSpace (I := 𝓘(ℝ,Eu n)) F x
  have hv : v ∈ N := N.add_mem r.property.1 (Submodule.sum_mem N (fun i _ =>
    N.smul_mem (c i) (initial_axis_mem F cols data valid i x)))
  constructor
  · intro i
    change inner ℝ (state.G x (initialRegisteredAxis cols i x)) (state.G x v) = _
    rw [carries.inner_eq x _ _ (initial_axis_mem F cols data valid i x) hv]
    simp only [v,inner_add_right,inner_sum,real_inner_smul_right,initial_axis_residual x r i,
      initial_axis_pair F cols data valid,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,zero_add]
  · intro s
    change inner ℝ (state.G x s.val) (state.G x v) = _
    rw [carries.inner_eq x _ _ s.property.1 hv]
    have h (i) : inner ℝ s.val (initialRegisteredAxis cols i x) = 0 :=
      (real_inner_comm _ _).trans (initial_axis_residual x s i)
    simp [v,inner_add_right,inner_sum,real_inner_smul_right,h]

/-- No separately chosen isometry occurs in the two projections at the
true final finite history state. -/
theorem realized_registered_split_pairings (F : M → Eu p) (cols : InitialColumns M p m k)
    (data : Recipe M m k) (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (up : ℝ) (valid : cols.Valid (n := n) data F)
    (doors : ∀ j ≤ m, ProjectionDoor (n:=n) (realize (n:=n) data cols F r μ rp up j).F
      (realize (n:=n) data cols F r μ rp up (j+1)).F) (x : M)
    (weak : initialRegisteredResidual (n:=n) F cols x) (c : Option (Fin m) → ℝ) :
    let state := realize (n:=n) data cols F r μ rp up (m+1)
    (∀ i, inner ℝ (state.read (initialRegisteredAxis cols i) x) (registeredSplitMode F cols state x weak c) = c i) ∧
      ∀ s : initialRegisteredResidual (n:=n) F cols x,
        inner ℝ (state.G x s.val) (registeredSplitMode F cols state x weak c) = inner ℝ s.val weak.val := by
  intro state
  exact registeredSplitMode_pairings F cols data valid state (realize_carries data cols F r μ rp up valid doors (m+1)) x weak c

/-- A held output is tested on its transported registered axis. A
complementary output uses the transported original weak normal. -/
def registeredSplitTest (F : M → Eu p) (cols : InitialColumns M p m k) (state : State M p) (x : M) :
    Option (Fin m) ⊕ initialRegisteredResidual (n:=n) F cols x → Eu p
  | .inl i => state.read (initialRegisteredAxis cols i) x
  | .inr s => state.G x s.val

def registeredSplitCoefficient (F : M → Eu p) (cols : InitialColumns M p m k) (x : M)
    (weak : initialRegisteredResidual (n:=n) F cols x) (c : Option (Fin m) → ℝ) :
    Option (Fin m) ⊕ initialRegisteredResidual (n:=n) F cols x → ℝ
  | .inl i => c i
  | .inr s => inner ℝ s.val weak.val

variable {q d : ℕ} {Reg Lab Donor Copy S : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The two bindings refer only to ambient vectors: the actual frame
column and each of the two native harmonic vectors. They give the
complete coefficient, including its spatial derivative, on *every*
held and residual test, at the same observation and stress. -/
theorem registered_split_packet_jet (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (w : Window Reg Lab Donor Copy n d p) (f : OldFrame n p q) (b : Basis (Fin n) ℝ (Eu n))
    (F : M → Eu p) (cols : InitialColumns M p m k) (data : Recipe M m k)
    (valid : cols.Valid (n:=n) data F) (state : State M p) (carries : Carries (n:=n) F state)
    (point : Eu n → M) (y : Eu n)
    (weak : (z : Eu n) → Lab × Fin 2 → initialRegisteredResidual (n:=n) F cols (point z))
    (receive : Eu n → Lab × Fin 2 → Option (Fin m) → ℝ)
    (test : (z : Eu n) → Fin q → Option (Fin m) ⊕ initialRegisteredResidual (n:=n) F cols (point z))
    (frame : ∀ᶠ z in 𝓝 y, ∀ i, f.frame z (EuclideanSpace.basisFun (Fin q) ℝ i) =
      registeredSplitTest F cols state (point z) (test z i))
    (modes : ∀ᶠ z in 𝓝 y, ∀ a : Lab × Fin 2,
      registeredPacketMode w z a = registeredSplitMode F cols state (point z) (weak z a) (receive z a))
    (t : PencilStressCoordinates n) (i : Fin q) :
    let x := (registeredStressCoordinates b j).symm t
    let physical := fun z => terminalTensorStressRead j
      (readTensor (f.reader w.C z) (packetAcceleration w.main w.center w.scale z)) x i
    let model := fun z => f.gain w.C i z * ∑ a : Lab × Fin 2,
      registeredSplitCoefficient F cols (point z) (weak z a) (receive z a) (test z i) *
        dotProduct (materialSquareRow ((terminalCovectorBasis b).equivFun
          (fderiv ℝ (w.main.phase a.1) (w.point z)))) t
    physical y = model y ∧ fderiv ℝ physical y = fderiv ℝ model y := by
  intro x physical model
  have h : physical =ᶠ[𝓝 y] model := by
    filter_upwards [frame,modes] with z hframe hmodes
    change terminalTensorStressRead j _ ((registeredStressCoordinates b j).symm t) i = _
    rw [registered_packet_output]
    apply congrArg (fun s : ℝ => f.gain w.C i z * s)
    apply Finset.sum_congr rfl
    intro a _
    rw [hframe i,hmodes a]
    have pair := registeredSplitMode_pairings F cols data valid state carries (point z) (weak z a) (receive z a)
    cases ht : test z i with
    | inl u => rw [registeredSplitTest,registeredSplitCoefficient,pair.1 u]
    | inr u => rw [registeredSplitTest,registeredSplitCoefficient,pair.2 u]
  exact ⟨h.self_of_nhds,h.fderiv_eq⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredSplitMode_pairings
#print axioms CriticalEmbedding.SignedPencils.P04.realized_registered_split_pairings

#print axioms CriticalEmbedding.SignedPencils.P04.registered_split_packet_jet
