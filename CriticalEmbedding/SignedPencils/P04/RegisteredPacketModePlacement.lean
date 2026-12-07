import CriticalEmbedding.SignedPencils.P04.RegisteredInstalledAcceleration

/-! # Source placements of the two harmonics of the installed main packet

These identities concern the actual `Window.main` used in its shape
budget. The residual projector fixes both columns of the true weak
isometry. The master projector fixes its unit axis, and its second
harmonic has zero coefficient.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Matrix Bundle Manifold Module Set Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Reference CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical BigOperators InnerProductSpace ContDiff Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n p : ℕ} {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
    {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)] [∀ x, CompleteSpace (Fib x)]

/-- Each named residual coefficient is an element of its original
fiber before the single physical placement. -/
def registeredWeakFourierMode (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n p p)
    (y : Eu n) (l : ↥data.residual) (h : Fin 2) : Fib (w.point y) :=
  let x := w.point y
  let θ := (TerminalFourierData.harmonicOrder h : ℝ) * nativePhase (T.read (T.residualRow l)) w.center w.scale y
  data.residualMask l x • (Real.cos θ • T.cosAccel l x h + Real.sin θ • T.sinAccel l x h)

/-- Actual scalar received by the named master axis at one site and
harmonic, including its signed acceleration and cutoff. -/
def registeredMasterFourierMode (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n p p)
    (y : Eu n) (a : TerminalMetricBudget.InstalledPacket.MasterEntry data) (h : Fin 2) : ℝ :=
  let x := w.point y
  let θ := (TerminalFourierData.harmonicOrder h : ℝ) *
    nativePhase (T.read (T.masterRow (a.2.2.1,a.2.2.2))) w.center w.scale y
  if h=0 then data.cutoff a.2.1 x * (Real.cos θ * (-(data.masterAmplitude * data.code a.1 a.2.2.1))) else 0

/-- Literal packet equality supplied to the original shape producer
gives both mode identities on the unmodified window. -/
theorem registered_actual_fourier_modes (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n p p)
    (Q : (x : Eu n) → Fib x →ₗᵢ[ℝ] Eu p) (axis : Ax → Eu n → Eu p)
    (actual : w.main = TerminalMetricBudget.InstalledPacket.packet T data Q axis)
    (y : Eu n) (unit : ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) :
    (∀ l : ↥data.residual, ∀ h : Fin 2,
      registeredPacketMode w y (.inl l,h) = Q (w.point y) (registeredWeakFourierMode T data w y l h)) ∧
    ∀ a : TerminalMetricBudget.InstalledPacket.MasterEntry data, ∀ h : Fin 2,
      registeredPacketMode w y (.inr a,h) = registeredMasterFourierMode T data w y a h • axis a.1 (w.point y) := by
  let x := w.point y
  let P := TerminalMetricBudget.InstalledPacket.packet T data Q axis
  have hweak (l : ↥data.residual) : P.phase (.inl l) = T.read (T.residualRow l) := by
    funext z
    change T.read (T.residualRow l) z / 1 = _
    rw [div_one]
  have weakFix (l : ↥data.residual) (z : Fib x) : P.transport (.inl l) x (Q x z) = Q x z := by
    have hz := congrArg (fun L : Fib x →L[ℝ] Fib x => L z) (Q x).adjoint_comp_self
    change (Q x).toContinuousLinearMap.adjoint (Q x z) = z at hz
    change Q x ((Q x).toContinuousLinearMap.adjoint (Q x z)) = Q x z
    rw [hz]
  have hmaster (a : TerminalMetricBudget.InstalledPacket.MasterEntry data) :
      P.phase (.inr a) = T.read (T.masterRow (a.2.2.1,a.2.2.2)) := by
    funext z
    change T.read (T.masterRow (a.2.2.1,a.2.2.2)) z / 1 = _
    rw [div_one]
  have masterFix (a : TerminalMetricBudget.InstalledPacket.MasterEntry data) :
      P.transport (.inr a) x (axis a.1 x) = axis a.1 x := by
    change inner ℝ (axis a.1 x) (axis a.1 x) • axis a.1 x = _
    rw [real_inner_self_eq_norm_sq,unit a.1,one_pow,one_smul]
  constructor
  · intro l h
    unfold registeredPacketMode
    rw [actual]
    let θ := (TerminalFourierData.harmonicOrder h : ℝ) * nativePhase (P.phase (.inl l)) w.center w.scale y
    change data.residualMask l x •
      (Real.cos θ • P.transport (.inl l) x (Q x (T.cosAccel l x h)) +
       Real.sin θ • P.transport (.inl l) x (Q x (T.sinAccel l x h))) = _
    rw [weakFix,weakFix]
    simp only [registeredWeakFourierMode,θ,hweak,map_smul,map_add,x]
  · intro a h
    unfold registeredPacketMode
    rw [actual]
    let θ := (TerminalFourierData.harmonicOrder h : ℝ) * nativePhase (P.phase (.inr a)) w.center w.scale y
    let g := -(data.masterAmplitude * data.code a.1 a.2.2.1)
    change data.cutoff a.2.1 x •
      (Real.cos θ • P.transport (.inr a) x (if h=0 then g • axis a.1 x else 0) +
       Real.sin θ • P.transport (.inr a) x 0) = _
    by_cases h₀ : h=0
    · simp only [h₀,if_pos rfl,map_smul,masterFix,map_zero,smul_zero,add_zero,smul_smul,registeredMasterFourierMode]
      simp only [θ,h₀,hmaster,x,g]
    · simp only [if_neg h₀,map_zero,smul_zero,add_zero,registeredMasterFourierMode,zero_smul]

variable {M : Type*} {m k : ℕ} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

/-- On the packet made with the common polar, the full vector binding
needed by the sampled jet is a conclusion for every physical harmonic.
Only the ordinary/pulse history and the actual packet identity are used. -/
theorem registered_common_packet_modes (F : M → Eu p) (cols : InitialColumns M p m k)
    (old : Recipe M m k) (valid : cols.Valid (n:=n) old F) (state : State M p) (carries : Carries (n:=n) F state)
    (point : Eu n → M) (includeWeak : (x : Eu n) → Fib x →ₗᵢ[ℝ] initialRegisteredResidual (n:=n) F cols (point x))
    (receive : Ax → Option (Fin m)) (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (w : Window Reg (TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n p p) :
    let Q := fun x => (registeredWeakPlacement F cols state carries (point x)).comp (includeWeak x)
    let axis := fun a x => state.read (initialRegisteredAxis cols (receive a)) (point x)
    w.main = TerminalMetricBudget.InstalledPacket.packet T data Q axis →
    ∀ (z : Eu n) (a : TerminalMetricBudget.InstalledPacket.Label data × Fin 2),
      let x := w.point z
      let weak : initialRegisteredResidual (n:=n) F cols (point x) := match a.1 with
        | .inl l => includeWeak x (registeredWeakFourierMode T data w z l a.2)
        | .inr _ => 0
      let coeff : Option (Fin m) → ℝ := match a.1 with
        | .inl _ => 0
        | .inr u => Pi.single (receive u.1) (registeredMasterFourierMode T data w z u a.2)
      registeredPacketMode w z a = registeredSplitMode F cols state (point x) weak coeff := by
  intro Q axis actual z a
  have unit (i : ↥data.axes) : ‖axis i (w.point z)‖ = 1 := by
    let x := point (w.point z)
    let u := receive (i : Ax)
    have hh := (registeredSplitMode_pairings F cols old valid state carries x 0 (Pi.single u 1)).1 u
    have self : inner ℝ (axis i (w.point z)) (axis i (w.point z)) = 1 := by
      simpa [axis,x,u,registeredSplitMode,State.read,Pi.single_apply,ite_smul] using hh
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [one_pow,real_inner_self_eq_norm_sq] using self
  obtain ⟨weakEq,masterEq⟩ := registered_actual_fourier_modes T data w Q axis actual z unit
  rcases a with ⟨l,h⟩
  cases l with
  | inl l =>
    rw [weakEq l h]
    simp only [registeredSplitMode,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero] <;> rfl
  | inr a =>
    rw [masterEq a h]
    simp [registeredSplitMode,Pi.single_apply,ite_smul,axis,State.read]

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_actual_fourier_modes

#print axioms CriticalEmbedding.SignedPencils.P04.registered_common_packet_modes
