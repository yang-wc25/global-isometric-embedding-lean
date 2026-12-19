import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport
import CriticalEmbedding.Coefficients.NativeInvoiceEventBounds
import CriticalEmbedding.Convergence.PhysicalTerminalFrameStrength
import CriticalEmbedding.Endpoint.RealizedShapeHistory
import CriticalEmbedding.Endpoint.CarriedTerminalPacket

/-!
# The old frame and the transported terminal packet

Order-zero column estimates suffice for the two smooth operator fields.
Both the terminal frame and the full carried packet change by the same
finite coordinate isometry, so the tensor readout agrees as a function.
-/

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Installation.NativeAccelerationJets Installation.PolarGap
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.Endpoint
open HistoryCoordinates
open scoped ContDiff Topology NNReal InnerProductSpace

/-- Reading a unit basis and bounded ordinary cutoffs gives the two
order-zero material estimates, using only the supplied smoothness and pointwise bounds. -/
theorem old_frame_strength_smooth_of_columns
    {n p q : ℕ} (fr : OldFrame n p q) {O : Set (CriticalEmbedding.E n)}
    (hO : IsOpen O) {C : ℝ} (hC : 1 ≤ C)
    (axisSmooth : ∀ r, ContDiffOn ℝ ∞
      (fun x => fr.frame x (EuclideanSpace.single r (1:ℝ))) O)
    (cutSmooth : ∀ r, fr.kind r = .ordinary → ContDiffOn ℝ ∞ (fr.cutoff r) O)
    (cutRange : ∀ r x, x ∈ O → fr.kind r = .ordinary →
      0 ≤ fr.cutoff r x ∧ fr.cutoff r x ≤ 1) :
    ContDiffOn ℝ ∞ (fun x => (fr.frame x).toContinuousLinearMap) O ∧
    ContDiffOn ℝ ∞ (terminalHeldStrength fr C) O := by
  have zeroJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : CriticalEmbedding.E n → E} (sm : ContDiffOn ℝ ∞ g O)
      (bound : ∀ x ∈ O, ‖g x‖ ≤ 1) :
      JetBudget 0 DonorGramJets.nativeScale O O g 1 := by
    refine ⟨sm.of_le (by simp),zero_le_one,?_⟩
    intro d hd x hx
    have hd₀ : d = 0 := by omega
    subst d
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using bound x hx
  have raw0 : TerminalOldOperatorMaterials 0 O O fr (fun _ => 1) (fun _ => 1) := {
    basisSmooth := axisSmooth
    basisJet := fun r => zeroJet (g:=fun x => fr.frame x (EuclideanSpace.single r (1:ℝ)))
      (axisSmooth r) (fun x _ => by
      rw [(fr.frame x).norm_map]
      have unit : ‖EuclideanSpace.single r (1:ℝ)‖ = 1 := by
        simpa only [EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one r
      exact unit.le)
    cutoffSmooth := cutSmooth
    cutoffJet := fun r hr => zeroJet (g:=fr.cutoff r) (cutSmooth r hr) (fun x hx => by
      obtain ⟨lo,hi⟩ := cutRange r x hx hr
      simpa only [Real.norm_eq_abs,abs_of_nonneg lo] using hi) }
  exact ⟨(raw0.unweighted hO Subset.rfl).1,(raw0.held hO Subset.rfl hC).1⟩

#print axioms old_frame_strength_smooth_of_columns

/-- The paid and endpoint formulas use the same weak inclusion and the
same named axes for every physical label. -/
theorem native_funded_packet_agrees
    {n N m : ℕ} {Reg Ord Res Ax Mode Site : Type*} [Fintype Reg]
    {W : CriticalEmbedding.E n → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (CriticalEmbedding.E n))
    (L : ∀ x, WithLp 2 (CriticalEmbedding.E (m+1) × W x) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (receive : Ax → Fin (m+1)) :
    fundedCarriedMainPacket T data L receive =
      CriticalEmbedding.Endpoint.carriedMainPacket T data L receive := rfl

#print axioms native_funded_packet_agrees

/-- A finite-index transport acts on both the old frame and the actual
packet before the reader is applied. The equality is of whole functions. -/
theorem native_room_recipe_index
    {n₁ m₁ k₁ q₁ a₁ b₁ : ℕ} {M₁ Rest₁ Reg Res Ord Mode Site₁ : Type*}
    [Fintype Reg] {W : CriticalEmbedding.E n₁ → Type*}
    [∀ x,NormedAddCommGroup (W x)] [∀ x,InnerProductSpace ℝ (W x)] [∀ x,CompleteSpace (W x)]
    (h : a₁=b₁) (names₁ : Fin q₁≃Fin m₁⊕(Unit⊕Rest₁))
    (data₁ : Recipe M₁ m₁ k₁) (cutoff : Fin m₁→M₁→ℝ)
    (inv : CriticalEmbedding.E n₁→M₁) (point : CriticalEmbedding.E n₁→CriticalEmbedding.E n₁)
    (axes : CriticalEmbedding.E n₁→CriticalEmbedding.E q₁→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (pulse : M₁→CriticalEmbedding.E a₁)
    (T : TerminalFourierData Reg Res Mode (CriticalEmbedding.E n₁) W)
    (H : SlowDebit.FourPartData Ord Res (Fin (m₁+1)) Mode Site₁ (CriticalEmbedding.E n₁))
    (L : ∀ x,WithLp 2 (CriticalEmbedding.E (m₁+1)×W x)→ₗᵢ[ℝ] CriticalEmbedding.E a₁)
    (strength₁ : ℝ) (center : CriticalEmbedding.E n₁) (scale : Installation.FiniteInstallationFamily.Scale) :
    let J₀ := blockIndexIsometry h
    let F := recipeTerminalFrame names₁ data₁ cutoff inv point axes pulse
    let F' := recipeTerminalFrame names₁ data₁ cutoff inv point
      (fun y => J₀.toLinearIsometry.comp (axes y)) (fun x => J₀ (pulse x))
    let packet := fundedCarriedMainPacket T H L id
    let packet' := fundedCarriedMainPacket T H (fun x => J₀.toLinearIsometry.comp (L x)) id
    (fun y => F'.model strength₁ point y+
      readTensor (F'.reader strength₁ y) (packetAcceleration packet' center scale y)) =
      (fun y => F.model strength₁ point y+
        readTensor (F.reader strength₁ y) (packetAcceleration packet center scale y)) := by
  subst b₁
  rfl

#print axioms native_room_recipe_index

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
