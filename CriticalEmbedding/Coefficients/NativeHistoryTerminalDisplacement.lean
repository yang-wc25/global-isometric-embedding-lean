import CriticalEmbedding.Endpoint.NativeFinalMaterialAssembly

/-! A terminal position price from the six aggregate prices of the
actual covered history. The window may change its old widths, its
individual slot prices, its center, and its signed payment plan. -/

noncomputable section

open Set Filter Function Bundle Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Installation Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget.InstalledPacket Installation.DonorGramJets
open Installation.NativeAccelerationJets Installation.NativeCircleJets
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private theorem history_slot_bill_le {L : Type*} [Fintype L] (H : L → ℝ)
    (hH : ∀ i, 0≤H i) (pr : PacketPrices L)
    (hm : ∀ i,0≤pr.mask i) (ht : ∀ i,0≤pr.transport i) (ha : ∀ i,0≤pr.accel i)
    (bound : ℝ) (covered : pr.total≤bound) :
    terminalSlotBill H pr ≤ (∑ i,H i)*bound := by
  classical
  have one (i : L) : 0≤pr.mask i*pr.transport i*pr.accel i :=
    mul_nonneg (mul_nonneg (hm i) (ht i)) (ha i)
  have cap (i : L) : H i ≤ ∑ j,H j :=
    Finset.single_le_sum (fun j _ => hH j) (Finset.mem_univ i)
  calc
    terminalSlotBill H pr ≤ ∑ i,(∑ j,H j)*(pr.mask i*pr.transport i*pr.accel i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hH i) (hm i)) (ht i)) (ha i))]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (cap i) (one i)
    _ = (∑ i,H i)*pr.total := by simp only [PacketPrices.total,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left covered (Finset.sum_nonneg (fun i _ => hH i))

variable {n d N : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- At a fixed material chart the three prices depend on its phases,
its initial event charge, and its covered history. In particular their
sum precedes the choice of the actual slope and terminal radius. -/
theorem history_terminal_profile_prices (φ : Lab → Eu n → ℝ)
    (ψ : MainPacket.Event Lab d → Eu n → ℝ) (init : MainPacket.Event Lab d → ℝ)
    (K U : Set (Eu n)) (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (hφ : ∀ i,ContDiffOn ℝ ∞ (φ i) U) (hψ : ∀ o,ContDiffOn ℝ ∞ (ψ o) U)
    (hist : HistoryPrices) :
    ∃ m s t : ℝ, 0≤m ∧ 0≤s ∧ 0≤t ∧
      ∀ (w : Window Reg Lab Donor Copy n d N) (J : ℕ),
        w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K U init → hist.Covers w →
        JetBudget 1 nativeScale w.domain w.observations (w.main.position w.center w.scale) m ∧
        JetBudget 1 nativeScale w.domain w.observations (packetPosition Finset.univ w.b w.donorColumn) s ∧
        JetBudget 1 nativeScale w.domain w.observations (w.tangent.position w.center w.scale) t := by
  classical
  obtain ⟨H,hH,main⟩ := terminal_profile_slot_bill (Reg := Reg) (d := d) (N := N)
    φ K U compact opened inside hφ
  obtain ⟨P,_,strong⟩ := terminal_profile_strong_bill (Reg := Reg) (Donor := Donor) (Copy := Copy)
    (N := N) ψ init K U compact opened inside hψ
  obtain ⟨T,hT,tangent⟩ := terminal_profile_slot_bill (Reg := Reg) (d := n) (N := N)
    ψ K U compact opened inside hψ
  refine ⟨(∑ i,H i)*(hist.main:ℝ),terminalStrongBill P (hist.columnPositive:ℝ) Copy,
    (∑ i,T i)*(hist.tangent:ℝ),
    mul_nonneg (Finset.sum_nonneg (fun i _ => (hH i).le)) hist.main.property,
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)),
    mul_nonneg (Finset.sum_nonneg (fun i _ => (hT i).le)) hist.tangent.property,?_⟩
  intro w J phase event valid covered
  have m := main w.main w.mainPrices w.center w.scale w.t w.domain w.observations J phase
    valid.openDomain valid.observed valid.material valid.compactMaterial valid.scale_le valid.t_le valid.regularMain
  have t := tangent w.tangent w.tangentPrices w.center w.scale w.t w.domain w.observations J
    (show w.tangent.phase=ψ from event) valid.openDomain valid.observed valid.material valid.compactMaterial
    valid.scale_le valid.t_le valid.regularTangent
  exact ⟨m.le (history_slot_bill_le H (fun i => (hH i).le) w.mainPrices
    (fun i => (valid.regularMain.masks i).2.1) (fun i => (valid.regularMain.transports i).2.1)
    (fun i => (valid.regularMain.accelerations i).2.1) _ covered.1),
    strong hist.columnPositive w J event valid covered.2.2.2.1,
    t.le (history_slot_bill_le T (fun i => (hT i).le) w.tangentPrices
      (fun i => (valid.regularTangent.masks i).2.1) (fun i => (valid.regularTangent.transports i).2.1)
      (fun i => (valid.regularTangent.accelerations i).2.1) _ covered.2.1)⟩

/-- In the original unrescaled coordinates the radius multiplies the
value, and the slope alone multiplies the differential. The result
applies to every map having the actual paid displacement on the window. -/
theorem history_terminal_displacement {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    (φ : Lab → Eu n → ℝ) (ψ : MainPacket.Event Lab d → Eu n → ℝ)
    (init : MainPacket.Event Lab d → ℝ) (K U : Set (Eu n))
    (compact : IsCompact K) (opened : IsOpen U) (inside : K⊆U)
    (hφ : ∀ i,ContDiffOn ℝ ∞ (φ i) U) (hψ : ∀ o,ContDiffOn ℝ ∞ (ψ o) U)
    (hist : HistoryPrices) (e : OpenPartialHomeomorph M (Eu n)) :
    ∃ F≥(0:ℝ), ∀ (w : Window Reg Lab Donor Copy n d N) (J : ℕ) (move : M → Eu N),
      w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K U init → hist.Covers w →
      (∀ y∈w.domain, move (e.symm (w.point y))=(w.scale:ℝ) • w.Z y) →
      ∀ y∈w.observations,
        ‖move (e.symm (w.point y))‖ ≤ (w.scale:ℝ)*(w.μ*F) ∧
        ‖fderiv ℝ (move ∘ (e.symm : Eu n → M)) (w.point y)‖ ≤ w.μ*F := by
  obtain ⟨m,s,t,hm,hs,ht,profiles⟩ :=
    history_terminal_profile_prices (Reg := Reg) (Donor := Donor) (Copy := Copy) (N := N)
      φ ψ init K U compact opened inside hφ hψ hist
  refine ⟨m+s+t,by positivity,?_⟩
  intro w J move phase event valid covered read
  obtain ⟨main,strong,tangent⟩ := profiles w J phase event valid covered
  exact (terminalDisplacement_low_order m s t move w e valid.openDomain valid.observed valid.C_ge
    valid.μ_pos.le valid.μ_le main strong tangent read).2

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
