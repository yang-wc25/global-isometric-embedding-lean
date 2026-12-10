import CriticalEmbedding.Coefficients.NativePreterminalGramElection

/-! Restriction of the same realized graph, transported chart, raw
tensor, and funded terminal window to the lower metric order. No state
or width is recomputed when the position order is higher. -/

noncomputable section

open Set Function Manifold Bundle GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.NativeAccelerationJets Installation.DonorGramJets
  Installation.FiniteInstallationFamily Installation.FiniteStageMetricBudget
  Installation.TerminalMetricBudget Convergence Convergence.Smoothing

private theorem paid_order_jet {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J K : ℕ} {s : FiniteInstallationFamily.Scale} {O S : Set (CriticalEmbedding.E n)}
    {f : CriticalEmbedding.E n → Y} {B : ℝ} (h : JetBudget K s O S f B)
    (order : J≤K) : JetBudget J s O S f B :=
  ⟨h.1.of_le (by exact_mod_cast order),h.2.1,fun j hj y hy => h.2.2 j (hj.trans order) y hy⟩

private theorem paid_order_bound {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J K : ℕ} {s : FiniteInstallationFamily.Scale} {S : Set (CriticalEmbedding.E n)}
    {f : CriticalEmbedding.E n → Y} {B : ℝ} (h : WeightedJetBound K s S f B)
    (order : J≤K) : WeightedJetBound J s S f B :=
  ⟨h.1,fun j hj y hy => h.2 j (hj.trans order) y hy⟩

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {«ι» : Type*} [Fintype «ι»]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

theorem PrefixChartReadings.lower_order {data : Recipe M m k} {bank : InitialColumns M N m k}
    {F : M → CriticalEmbedding.E N} {e : OpenPartialHomeomorph M X} {O : Set X}
    {J K : ℕ} {width : Fin m → FiniteInstallationFamily.Scale} {pulse : FiniteInstallationFamily.Scale} {slopes : Fin m → ℝ} {pSlope L B a C cap : ℝ}
    (paid : PrefixChartReadings data bank F e O K width pulse slopes pSlope L B a C cap) (le : J≤K) :
    PrefixChartReadings data bank F e O J width pulse slopes pSlope L B a C cap where
  before := paid.before
  after := paid.after
  old_smooth := paid.old_smooth
  post_smooth := paid.post_smooth
  shape := paid_order_jet paid.shape (Nat.add_le_add_right le 1)
  first_bound := paid_order_bound paid.first_bound (Nat.add_le_add_right le 2)
  derivative_gap := paid.derivative_gap
  floor := paid.floor
  materials := fun j => ⟨(paid.materials j).1,paid_order_bound (paid.materials j).2.1 (Nat.add_le_add_right le 1),
    (paid.materials j).2.2⟩

theorem NativePrefixPayment.lower_order {atlas : BufferedScalarAtlas «ι» n M}
    {U : PrefixChartCollars atlas m} {data : Recipe M m k} {bank : InitialColumns M (criticalDim n) m k}
    {F : M → Target} {J K : ℕ} {t : Fin (m+1) → ℝ} {τ target A : ℝ} {base : FiniteInstallationFamily.Scale}
    {width : Fin m → FiniteInstallationFamily.Scale} {p e : FiniteInstallationFamily.Scale}
    (paid : NativePrefixPayment U data bank F K t τ target A base width p e) (le : J≤K) :
    NativePrefixPayment U data bank F J t τ target A base width p e where
  ordinary_width := paid.ordinary_width
  pulse_width := paid.pulse_width
  terminal_width := paid.terminal_width
  terminal_to_pulse := paid.terminal_to_pulse
  ordinary_nesting := paid.ordinary_nesting
  pulse_nesting := paid.pulse_nesting
  terminal_below_pulse := paid.terminal_below_pulse
  terminal_below_base := paid.terminal_below_base
  smooth_immersed := paid.smooth_immersed
  doors := paid.doors
  carries := paid.carries
  prefix_gram := fun i => paid_order_jet (paid.prefix_gram i) le
  chart_readings := by
    obtain ⟨B,a,ha,C,hC,cap,read⟩ := paid.chart_readings
    exact ⟨B,a,ha,C,hC,cap,fun i => ⟨(read i).1,(read i).2.lower_order le⟩⟩

theorem original_table_lower_order {atlas : BufferedScalarAtlas «ι» n M} {g : Reference.Draft.Metric n M}
    {H : Phase1.CovariantTwoTensorField n M} {u : M → CriticalEmbedding.E (2*n-1)}
    {μ h r : ℝ} {J K : ℕ} (paid : RawHorizontalNativeTables atlas g H u μ h K r) (le : J≤K) :
    RawHorizontalNativeTables atlas g H u μ h J r :=
  ⟨fun i c s small y hy j hj => paid.tensor i c s small y hy j (hj.trans le),
   fun i c s small y hy j low hj => paid.horizontal i c s small y hy j low (hj.trans le)⟩

theorem original_window_lower_order {Reg Tag Donor Copy : Type*}
    [Fintype Tag] [Fintype Donor] [Fintype Copy] {d : ℕ} {J K : ℕ}
    {w : Window Reg Tag Donor Copy n d N} {S O : Set X} {v : MainPacket.Event Tag d → ℝ}
    (paid : w.Valid K S O v) (le : J≤K) : w.Valid J S O v :=
  Window.Valid.restrict paid le (Set.Subset.rfl : w.observations⊆w.observations)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
