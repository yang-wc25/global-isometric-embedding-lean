import CriticalEmbedding.Feedback.PurchasedTransportJets
import CriticalEmbedding.Feedback.LocalTransportRemainder

/-!
# The signed transport remainder with its moving projection

The projection seen by the phase, the spatial derivatives, and the
connection is the same function. The two frozen angular covectors,
frequency, kernel vector, and sign are the entries of one packet.
Only the line segment in the charged part of the chart is used.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation CriticalEmbedding.Phase1
private abbrev offsetPaidMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev offsetPaidMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev offsetPaidMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] offsetPaidMapNorm offsetPaidMapSeminorm offsetPaidMapSpace

private abbrev offsetPaidMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev offsetPaidMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := offsetPaidMapNorm A B
  infer_instance

attribute [local instance 2300] offsetPaidMapOpNorm offsetPaidMapTopology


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

local notation "Axis" => (fun i : Fin n ↦ EuclideanSpace.single i (1:ℝ))

/-- Payment for the phase slope, the directional slopes, and the
actual scalar connection. Retain the original kernel test vector. -/
def signedTransportCost (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (J : ℕ) (cost fee : ℝ) (ξ : StrongDual ℝ Model)
    (β : Fin 2 → StrongDual ℝ Model) (Q : S) (sign : ℝ) : ℝ :=
  let read := fun η ↦ transportStressRead j η β Q sign
  max ((‖read ξ‖ + ∑ i : Fin n, ‖read (EuclideanSpace.proj i)‖)*fee)
    (transportConnectionCharge J cost fee β Q sign)

/-- The moving projection retains its value in the connection,
while the other two entries require only the sharper positive jets. -/
theorem transport_remainder_from_paid_projection
    (j : S ≃ₗ[ℝ] SymmetricSquare Model) (G : Model → Target)
    (J : ℕ) (high : 1 ≤ J) (t : Pos) (unit : (t:ℝ) ≤ 1)
    (cost fee : ℝ) (nn : 0 ≤ fee)
    (Ω Z : Set Model) (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (P : Model → S →L[ℝ] S) (paid : ForcingJet J t Ω Z P fee)
    (slope : ∀ L : (S →L[ℝ] S) →L[ℝ] ℂ,
      ∀ k, 1 ≤ k → k ≤ J+1 → ∀ y ∈ Z,
        (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k (L ∘ P) y‖ ≤ ‖L‖*fee)
    (connection : ∀ a : Model, ForcingJet J t Ω Z
      (homogeneousStress j G (fun _ ↦ a)) ((cost/(t:ℝ))*‖a‖))
    (ξ : StrongDual ℝ Model) (β : Fin 2 → StrongDual ℝ Model) (Q : S)
    (sign m : ℝ) (f : SchwartzMap Model ℂ) (z v : Model) (d : Pos) (fit : (d:ℝ) ≤ t)
    (segmentPaid : segment ℝ z (z+(d:ℝ) • v) ⊆ Z) :
    let read := fun η ↦ transportStressRead j η β Q sign
    let A := read ξ ∘ P
    let dir := fun i : Fin n ↦ read (EuclideanSpace.proj i) ∘ P
    let stress := fun (a : Fin 2) x ↦
      homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm (β a)) x (P x Q)
    let Γ := fun x ↦ (stress 0 x:ℂ) + Complex.I*(sign:ℂ)*(stress 1 x:ℂ)
    let K := signedTransportCost j J cost fee ξ β Q sign
    ∀ k ≤ J, ∀ l ≤ J,
    (1+‖v‖)^k*‖iteratedFDeriv ℝ l (fun w ↦
      let x := z+(d:ℝ) • w
      let symbol := ((d:ℝ)⁻¹)^2 • (A x - A z - (d:ℝ) • fderiv ℝ A z w)
      let field := fun i ↦ (d:ℝ)⁻¹ • (dir i x - dir i z)
      ((d:ℝ):ℂ)*(Complex.I*(m:ℂ)*symbol*f w +
        (∑ i, field i*fderiv ℝ (f : Model → ℂ) w (Axis i)) + Γ x*f w)) v‖ ≤
      ((d:ℝ)/t)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^l*K*
        (2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ Model ℂ)) f) := by
  intro read A dir stress Γ K
  let total := ∑ i : Fin n, ‖read (EuclideanSpace.proj i)‖
  have paidTotal : (‖read ξ‖ + total)*fee ≤ K := le_max_left _ _
  have phase : ‖read ξ‖*fee ≤ K := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (show 0 ≤ total from Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    nn).trans paidTotal
  have nonneg := (mul_nonneg (norm_nonneg (read ξ)) nn).trans phase
  have direction (a : Fin n) : ‖read (EuclideanSpace.proj a)‖*fee ≤ K := by
    have one : ‖read (EuclideanSpace.proj a)‖ ≤ total :=
      Finset.single_le_sum (f:=fun i : Fin n ↦ ‖read (EuclideanSpace.proj i)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    exact (mul_le_mul_of_nonneg_right (one.trans (le_add_of_nonneg_left (norm_nonneg _)))
      nn).trans paidTotal
  have gamma : ForcingJet J t Ω Z Γ (K/(t:ℝ)) :=
    (transport_connection_jet j G J t cost fee Ω Z op inside P paid connection β Q sign).increase
      (div_le_div_of_nonneg_right (le_max_right _ _) t.property.le)
  have motion (η : StrongDual ℝ Model) : ContDiffOn ℝ ∞ (read η ∘ P) Ω :=
    (read η).contDiff.comp_contDiffOn paid.smooth
  refine local_transport_remainder z v t d fit unit J K m nonneg A dir Γ f op
    (motion ξ) (fun i ↦ motion (EuclideanSpace.proj i)) (segmentPaid.trans inside) ?_ ?_ ?_
  · intro i hi hi' y hy
    exact (slope (read ξ) i hi (by omega) y (segmentPaid hy)).trans phase
  · intro a i hi hi' y hy
    exact (slope (read (EuclideanSpace.proj a)) i hi (by omega) y (segmentPaid hy)).trans
      (direction a)
  · exact ⟨gamma.smooth,gamma.budget.1,gamma.budget.2.1,
      fun k hk y hy ↦ gamma.budget.2.2 k hk y (segmentPaid hy)⟩

/-- Choose the projection price before the rooms and the observer's
segment. Both signs and all the actual offset parameters can be read
with one price. This also permits an arbitrary test in the row kernel. -/
theorem exists_purchased_transport_remainder
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (J : ℕ) (high : 1 ≤ J) (rowCost inverseCost : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
      (chart : NormalMeanChart S q F e σ), chart.metric = (fun _ ↦ met) →
    ∀ (Z : Set Model), Z ⊆ chart.domain →
    ∀ (t : Pos), (t:ℝ) ≤ 1 →
    (∀ x ∈ Z, FullMetricRowJetPrice met (J+513) inverseCost (chart.row x)) →
    WeightedJetBound J t Z (fderiv ℝ chart.row) rowCost →
    let j := chart.stress
    let G := F ∘ (e.symm : Model → M)
    let P := fun x ↦ metricKernelProjection (chart.metric x) (chart.row x)
    ∀ (cost : ℝ),
    (∀ a : Model, ForcingJet J t chart.domain Z
      (homogeneousStress j G (fun _ ↦ a)) ((cost/(t:ℝ))*‖a‖)) →
    ∀ (ξ : StrongDual ℝ Model) (β : Fin 2 → StrongDual ℝ Model) (Q : S)
    (sign m : ℝ) (f : SchwartzMap Model ℂ) (z v : Model) (d : Pos) (fit : (d:ℝ) ≤ t)
    (segmentPaid : segment ℝ z (z+(d:ℝ) • v) ⊆ Z),
    let read := fun η ↦ transportStressRead j η β Q sign
    let A := read ξ ∘ P
    let dir := fun i : Fin n ↦ read (EuclideanSpace.proj i) ∘ P
    let stress := fun (a : Fin 2) x ↦
      homogeneousStress j G (fun _ ↦ (InnerProductSpace.toDual ℝ Model).symm (β a)) x (P x Q)
    let Γ := fun x ↦ (stress 0 x:ℂ) + Complex.I*(sign:ℂ)*(stress 1 x:ℂ)
    let K := signedTransportCost j J cost fee ξ β Q sign
    ∀ k ≤ J, ∀ l ≤ J,
    (1+‖v‖)^k*‖iteratedFDeriv ℝ l (fun w ↦
      let x := z+(d:ℝ) • w
      let symbol := ((d:ℝ)⁻¹)^2 • (A x - A z - (d:ℝ) • fderiv ℝ A z w)
      let field := fun i ↦ (d:ℝ)⁻¹ • (dir i x - dir i z)
      ((d:ℝ):ℂ)*(Complex.I*(m:ℂ)*symbol*f w +
        (∑ i, field i*fderiv ℝ (f : Model → ℂ) w (Axis i)) + Γ x*f w)) v‖ ≤
      ((d:ℝ)/t)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^l*K*
        (2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ Model ℂ)) f) := by
  obtain ⟨fee,nn,buy⟩ := exists_purchased_transport_projection (n:=n) (q:=q) (M:=M)
    met positive J rowCost inverseCost
  refine ⟨fee,nn,?_⟩
  intro F e σ chart fixed Z inside t unit bounds weighted j G P cost connection
  obtain ⟨paid,slope⟩ := buy chart fixed Z inside t unit bounds weighted
  exact transport_remainder_from_paid_projection j G J high t unit cost fee nn
    chart.domain Z chart.openDomain inside P paid slope connection

#print axioms transport_remainder_from_paid_projection
#print axioms exists_purchased_transport_remainder
end CriticalEmbedding.Convergence
end
