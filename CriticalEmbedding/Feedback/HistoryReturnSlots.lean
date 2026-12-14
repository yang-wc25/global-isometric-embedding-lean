import CriticalEmbedding.Feedback.HistoryReturnOrientation
import CriticalEmbedding.Feedback.HistoryReturnWindows

/-! # Retain the observed carrier and both measured fields on the actual support

All letters are read in their own charts. The real error is restricted
to the observation target before constructing the complex transport.
Only the prices vanish outside the closed supports.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [DecidableEq Cut] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  {L : MixedPhysicalSite κ «ι» n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum L U V Z i Cut)
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "cell" => mixedGridCell G.labels
local notation "lab" => mixedGridLabel G.labels
local notation "Index" => Fin G.count

def historySlotData {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (owner : Index → «ι») (domain : Index → Set X)
    (freq : Index → ℝ) (velocity error : ℝ) : QuarticComponentData n «ι» G.count where
  wavelength := freq
  carrier := fun b a => observedIntegerCarrier (L.chart (owner a)) (L.chart b) (domain a)
    (materialIntegerPhase (lab a) (L.phase (owner a)) (L.wavelength (owner a)))
  principal := fun b a => observedIntegerPrincipal (L.chart (owner a)) (L.chart b) (domain a)
    (integerReturnPrincipal tensor (G.historyOrientedRows tensor (owner a) a (lab a)))
  meanValue := fun _ _ => 0
  packetValue := fun _ _ _ => velocity
  meanError := fun _ _ _ => 0
  packetError := fun _ _ _ _ => error

private theorem restrict_real_error {f g : X → ℝ} {z : X} {k : ℕ} {δ fee : ℝ}
    (U : Set X) (op : IsOpen U) (here : z ∈ U)
    (same : EqOn f g U)
    (paid : Nonempty (QuarticComponentJet g z k δ fee)) :
    Nonempty (QuarticComponentJet f z k δ fee) := by
  obtain ⟨jet⟩ := paid
  let O := jet.window ∩ U
  have opened : IsOpen O := jet.isOpen.inter op
  have hit : z ∈ O := ⟨jet.mem,here⟩
  have eq : EqOn f g O := same.mono Set.inter_subset_right
  refine ⟨⟨O,opened,hit,?_,?_⟩⟩
  · exact (jet.reg.mono (show O ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
      (fun _ hy => eq hy) hit
  · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k hit]
    exact jet.restrict_bound opened hit

theorem history_return_slots
    (data : QuarticComponentData n «ι» G.count)
    (p : Index → QuarticModeField n M) (m : ℕ)
    (W : Cut → Set M) (closed : ∀ c, IsClosed (W c))
    (mask : ∀ c, tsupport (G.partition c) ⊆ W c)
    (held : ∀ a, (lab a).support.card ≤ 1 →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (cell a))
    (positive : ∀ a, (lab a).support.card ≤ 1 → data.wavelength a ≠ 0)
    (symbol : ∀ a, (lab a).support.card ≤ 1 →
      (∀ b z, ‖data.carrier b a z‖ = 1) ∧ G.reads data a)
    (paid : ∀ a, (lab a).support.card ≤ 1 → ∀ b z, z ∈ L.obs b →
      (L.chart b).symm z ∈ W (cell a) →
      NativePacketBound (L.chart b) z (m+2) L.δ (p a).realField (data.packetValue b z a) ∧
      NativePacketBound (L.chart b) z (m+2) L.δ (p a).imagField (data.packetValue b z a) ∧
      ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet (fun y =>
        deriv (fun t : ℝ => quarticPacketComponent (L.chart b) u v
          (inducedMetric (I:=IM) (fun x => L.reference x+t • (p a).realField x)) y) 0 / L.σ -
        (G.entry a b y u v+G.entry a b y v u)/2)
        z k L.δ (data.packetError b z k a*(‖u‖*‖v‖)))) :
    let harm := G.windowPrices data W
    (∀ a, (lab a).support.card ≤ 1 → G.reads harm a ∧
      harm.ModeReady L.chart L.obs L.reference L.σ L.δ m a (p a)) ∧
    (∀ a, (lab a).support.card ≤ 1 → ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ (p a).imagField (harm.packetValue b z a)) := by
  intro harm
  constructor
  · intro a ha
    obtain ⟨unit,read⟩ := symbol a ha
    have nz (b : «ι») (y : X) : data.carrier b a y ≠ 0 :=
      norm_ne_zero_iff.mp ((unit b y).trans_ne one_ne_zero)
    refine ⟨(G.reads_windowPrices data W a).mpr read,?_⟩
    refine G.modeReady_windowPrices data W a (p a) m (closed _) (mask _)
      (fun _ h => held a ha (Or.inl h)) (positive a ha) (fun b y _ => nz b y) read ?_
    intro b z hz hit
    obtain ⟨move,_,jets⟩ := paid a ha b z hz hit
    refine ⟨move,?_⟩
    intro k hk u v
    have target : z ∈ (L.chart b).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    have slope : L.σ ≠ 0 := mul_ne_zero L.scale.property.ne' L.slope_ne
    refine QuarticModeGerm.of_registered_real_error (p a) L.reference (L.chart b) u v z k
      L.σ L.δ (data.wavelength a) _ (data.carrier b a) (data.principal b a u v)
      slope (positive a ha) target (fun y _ => nz b y) ?_
    refine restrict_real_error _ (L.chart b).open_target target ?_ (jets k hk u v)
    intro y hy
    exact congrArg (fun t : ℝ =>
      deriv (fun w : ℝ => quarticPacketComponent (L.chart b) u v
        (inducedMetric (I:=IM) (fun x => L.reference x+w • (p a).realField x)) y) 0 / L.σ - t)
      (read b y hy u v)
  · intro a ha b z hz
    by_cases hit : (L.chart b).symm z ∈ W (cell a)
    · simpa only [harm,RegisteredGridSpectrum.windowPrices,if_pos hit] using
        (paid a ha b z hz hit).2.1
    have target : z ∈ (L.chart b).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    simp only [harm,RegisteredGridSpectrum.windowPrices,if_neg hit]
    exact nativePacketBound_off_support (p a).imagField _ _ target
      (fun h => hit (held a ha (Or.inr h))) _ _

#print axioms historySlotData
#print axioms history_return_slots

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
