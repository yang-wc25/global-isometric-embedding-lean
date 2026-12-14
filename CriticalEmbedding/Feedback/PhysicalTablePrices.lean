import CriticalEmbedding.Feedback.PhysicalTableDemand
import CriticalEmbedding.Feedback.HistoryFineReturnLedger

/-! The same material table serves the early, installed, and two successive
return prices. Both numerical return increases may be chosen after the
common amplitude gate, because their effects on that gate are exactly zero. -/

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
open Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {n q : ℕ} {M Idx : Type*} [Fintype Idx] [DecidableEq Idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (atlas : BufferedScalarAtlas Idx n M) (win : MixedPriceGeometry atlas)
local notation "Pos" => {v : ℝ // 0 < v}

theorem physical_table_final_prices
    (stage m : ℕ) (request : ℕ → Finset (ℕ × ℕ)) (seed : NativeGridSeedCosts)
    (zero : (seed.mean 0).loss = 0)
    (early : Fin 3 → MixedInverseRates) (dim : ℕ) (exponent : Pos) :
    let dimension := fun _ : Unit => dim
    let power := fun _ : Unit => exponent
    let initial := physicalFullDepthSeed n stage m seed
    let prior := calibratedSpatialMomentGaussianSeedCosts initial atlas win stage m 1 1
      dimension power 1 1 1 1
    let original := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas win stage m early prior
    let p := physicalTableRequest request original m
    ∀ (overhead material : ℕ), overhead + p ≤ material →
    ∀ (rates : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos) (rooms nodes : ℕ)
      (src pos vel mass intensity shape freq : ℝ≥0) (fraction : Pos),
    let paid := physicalPaidBook atlas win stage m initial det dimension power rooms nodes
      src pos vel mass intensity shape freq
    let compact := compactPhysicalBook paid
    let price := fun cost => pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis
      atlas win stage m rates cost fraction
    ∃ gate : Pos, (gate:ℝ) < 1 ∧ (gate:ℝ) ≤ price paid ∧ (gate:ℝ) ≤ price compact ∧
    (∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) → (paid.meanMovement 0:ℝ) * h^(1/40:ℝ) ≤ 3) ∧
    ∀ second third : ℝ≥0,
    let middle := historyFineReturnBook compact 0 second
    let final := historyFineReturnBook middle 1 third
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas win stage m rates final
    let depth := (refinement_depth stage).choose
    let positive := (refinement_depth stage).choose_spec.1
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc
    let moment := (stencil_order original positive).choose
    let grade := selectedMaterialGrade request actual N moment (fun _ : Fin depth => moment)
    price middle = price compact ∧ price final = price middle ∧
    (gate:ℝ) ≤ price middle ∧ (gate:ℝ) ≤ price final ∧
    actual = original ∧ (stencil_order actual positive).choose = moment ∧
    physicalTableRequest request actual m = p ∧ grade 0+1 ≤ material ∧
    (final.mean 0).loss = 0 ∧
    (physicalFullDepthLoss n stage m:ℝ≥0) ≤ (final.mean 1).loss ∧
    final.primary.loss = final.primaryCount.loss +
      (quarticFeedbackOrder m (nativeGridFeedbackDepth n stage) : ℝ≥0) ∧
    (final.mean 0).coefficient = (compact.mean 0).coefficient + second ∧
    (final.mean 1).coefficient = (seed.mean 1).coefficient + third := by
  intro dimension power initial prior original p overhead material booked rates det rooms nodes
    src pos vel mass intensity shape freq fraction paid compact price
  have free : (initial.mean 0).loss = 0 := by
    rw [(physical_full_depth_seed n stage m seed).1]
    exact zero
  have fixed := physical_rate_parameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas win stage m
    initial free dimension power early rates det rooms nodes src pos vel mass intensity shape freq
  obtain ⟨same,gate,whole,reduced,small,movement⟩ :=
    physical_compact_installation_gate (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas win stage m rates
      paid fraction
  obtain ⟨start,primary,last,coefficient,_⟩ :=
    physical_full_depth_paid_losses atlas win stage m seed det dimension power rooms nodes
      src pos vel mass intensity shape freq
  refine ⟨gate,small,whole,reduced,movement,?_⟩
  intro second third middle final actual depth positive N moment grade
  have a := history_fine_return_parameters (q:=q) tensor dual basis atlas win stage m rates
    compact 0 second
  have b := history_fine_return_parameters (q:=q) tensor dual basis atlas win stage m rates
    middle 1 third
  have pa : price middle = price compact := a.2.2.2.1 fraction
  have pb : price final = price middle := b.2.2.2.1 fraction
  have onA : (gate:ℝ) ≤ price middle := reduced.trans_eq pa.symm
  have eq : actual = original := b.1.trans (a.1.trans (same.trans fixed))
  have losses (t : Fin 2) : (final.mean t).loss = (compact.mean t).loss :=
    (b.2.2.2.2 t).1.trans (a.2.2.2.2 t).1
  have one : (compact.mean 1).coefficient = (seed.mean 1).coefficient := coefficient
  have fit := (physical_table_orders request original m).2.2 overhead material booked
  refine ⟨pa,pb,onA,onA.trans_eq pb.symm,eq,?_,?_,?_,(losses 0).trans start,
    last.trans_eq (losses 1).symm,primary,?_,?_⟩
  · exact congrArg (fun P => (stencil_order P positive).choose) eq
  · exact congrArg (fun P => physicalTableRequest request P m) eq
  · dsimp only [grade]
    rw [eq]
    exact fit.2.1
  · simp [final,middle,historyFineReturnBook]
  · simp [final,middle,historyFineReturnBook,one]

#print axioms physical_table_final_prices
end CriticalEmbedding.Feedback.PhysicalBand
