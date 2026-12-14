import CriticalEmbedding.Feedback.PurchasedMovingSections
import CriticalEmbedding.Endpoint.PrimaryGaussianTransport

/-!
# Real and complex coefficients on a measured offset chart

The phase and direction coefficients use only positive derivatives
of the projection. The connection additionally needs its value. Each
scalar price keeps the actual frozen covectors and kernel vector.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation CriticalEmbedding.Phase1
private abbrev transportRateMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev transportRateMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev transportRateMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] transportRateMapNorm transportRateMapSeminorm transportRateMapSpace

private abbrev transportRateMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev transportRateMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := transportRateMapNorm A B
  infer_instance

attribute [local instance 2300] transportRateMapOpNorm transportRateMapTopology


variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

open Endpoint CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]

open Endpoint.PrimaryGaussianTransport

/-- The same normal row pays the value of the kernel projection and
the sharper slope estimates for every frozen readout. -/
theorem exists_purchased_transport_projection
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (J : ℕ) (rowCost inverseCost : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (chart : NormalMeanChart S q F e σ), chart.metric = (fun _ ↦ met) →
    ∀ (Z : Set Model), Z ⊆ chart.domain →
    ∀ (t : Pos), (t:ℝ) ≤ 1 →
    (∀ x ∈ Z, FullMetricRowJetPrice met (J+513) inverseCost (chart.row x)) →
    WeightedJetBound J t Z (fderiv ℝ chart.row) rowCost →
      let proj := fun y ↦ metricKernelProjection (chart.metric y) (chart.row y)
      ForcingJet J t chart.domain Z proj fee ∧
      ∀ L : (S →L[ℝ] S) →L[ℝ] ℂ,
      ∀ k, 1 ≤ k → k ≤ J+1 → ∀ y ∈ Z,
        (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k (L ∘ proj) y‖ ≤ ‖L‖*fee := by
  obtain ⟨p,_,slope⟩ := exists_purchased_moving_sections (n:=n) (q:=q) (M:=M)
    met positive J rowCost inverseCost
  obtain ⟨v,nn,full⟩ := exists_metricKernelProjection_field_jet_price (n:=n)
    (W:=Column) met positive inverseCost rowCost J
  refine ⟨max v p,nn.trans (le_max_left _ _),?_⟩
  intro F e σ chart fixed Z inside t unit bounds weighted
  have rates := (slope chart fixed Z inside t unit bounds weighted).2.2.2.1
  rw [fixed] at rates ⊢
  intro proj
  have paid : ForcingJet J t chart.domain Z proj v := by
    apply full t chart.domain Z chart.row chart.openDomain inside chart.onto chart.rowSmooth
    · intro k hk hi y hy
      cases k with
      | zero => omega
      | succ j =>
        have debit := weighted.2 j (by omega) y hy
        rw [norm_iteratedFDeriv_fderiv] at debit
        rw [pow_succ',mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg t.property.le _) (norm_nonneg _))
          unit).trans debit
    · intro x hx
      refine ⟨metricRowRightInverse met (chart.row x),?_,(bounds x hx).2.2.1⟩
      apply ContinuousLinearMap.ext
      intro a
      exact (bounds x hx).2.1 a
  refine ⟨paid.increase (le_max_left _ _),?_⟩
  intro L k hk hi y hy
  have reg : ContDiffAt ℝ k proj y :=
    (paid.smooth.contDiffAt (chart.openDomain.mem_nhds (inside hy))).of_le (by simp)
  rw [L.iteratedFDeriv_comp_left reg le_rfl]
  calc
    _ ≤ (t:ℝ)^(k-1)*(‖L‖*‖iteratedFDeriv ℝ k proj y‖) :=
      mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) (pow_nonneg t.property.le _)
    _ = ‖L‖*((t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k proj y‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((rates k hk hi y hy).trans (le_max_right _ _)) (norm_nonneg _)

/-- The input kernel vector and angular covectors are frozen.
The stress map in the domain of this readout still moves. -/
def transportStressRead (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (ξ : StrongDual ℝ Model) (β : Fin 2 → StrongDual ℝ Model)
    (Q : S) (sign : ℝ) : (S →L[ℝ] S) →L[ℝ] ℂ :=
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S Q
  let read := fun a : Fin 2 ↦ Complex.ofRealCLM.comp ((mixedStressCovector j ξ (β a)).comp ev)
  read 0 + (Complex.I*(sign:ℂ)) • read 1

theorem transportStressRead_apply (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (ξ : StrongDual ℝ Model) (β : Fin 2 → StrongDual ℝ Model)
    (Q : S) (sign : ℝ) (P : S →L[ℝ] S) :
    transportStressRead j ξ β Q sign P =
      (mixedStressCovector j ξ (β 0) (P Q):ℂ) +
        Complex.I*(sign:ℂ)*(mixedStressCovector j ξ (β 1) (P Q):ℂ) := rfl

/-- Retain both actual Riesz representatives of the angular pair. -/
def transportConnectionCharge (J : ℕ) (cost fee : ℝ)
    (β : Fin 2 → StrongDual ℝ Model) (Q : S) (sign : ℝ) : ℝ :=
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S Q
  let dual := (InnerProductSpace.toDual ℝ Model).symm
  let amount := fun a : Fin 2 ↦ (2:ℝ)^J*(cost*‖dual (β a)‖)*(‖ev‖*fee)
  let imag : ℝ →L[ℝ] ℂ := (Complex.I*(sign:ℂ)) • Complex.ofRealCLM
  ‖Complex.ofRealCLM‖*amount 0 + ‖imag‖*amount 1

/-- Evaluate the full Christoffel contribution on the moving kernel
vector. Neither input of the product is frozen at the packet center. -/
theorem transport_connection_jet (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (G : Model → Target) (J : ℕ) (t : Pos) (cost fee : ℝ)
    (Ω Z : Set Model) (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (P : Model → S →L[ℝ] S) (paid : ForcingJet J t Ω Z P fee)
    (connection : ∀ a : Model, ForcingJet J t Ω Z
      (homogeneousStress j G (fun _ ↦ a)) ((cost/(t:ℝ))*‖a‖))
    (β : Fin 2 → StrongDual ℝ Model) (Q : S) (sign : ℝ) :
    let stress := fun (a : Fin 2) x ↦
      homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm (β a)) x (P x Q)
    ForcingJet J t Ω Z (fun x ↦ (stress 0 x:ℂ) + Complex.I*(sign:ℂ)*(stress 1 x:ℂ))
      (transportConnectionCharge J cost fee β Q sign / (t:ℝ)) := by
  intro stress
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S Q
  let dual := (InnerProductSpace.toDual ℝ Model).symm
  let amount := fun a : Fin 2 ↦ (2:ℝ)^J*((cost/(t:ℝ))*‖dual (β a)‖)*(‖ev‖*fee)
  let imag : ℝ →L[ℝ] ℂ := (Complex.I*(sign:ℂ)) • Complex.ofRealCLM
  have field := ForcingJet.linear op inside ev paid
  have measured (a : Fin 2) : ForcingJet J t Ω Z (stress a) (amount a) :=
    ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (StrongDual ℝ S))
      ContinuousLinearMap.norm_id_le (connection (dual (β a))) field
  have joined := ForcingJet.add op inside (ForcingJet.linear op inside Complex.ofRealCLM (measured 0))
    (ForcingJet.linear op inside imag (measured 1))
  refine joined.increase ?_
  dsimp only [amount,transportConnectionCharge,ev,dual,imag]
  exact le_of_eq (by ring)

#print axioms exists_purchased_transport_projection
#print axioms transportStressRead_apply
#print axioms transport_connection_jet
end CriticalEmbedding.Convergence
end
