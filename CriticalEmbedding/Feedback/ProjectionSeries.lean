import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Endpoint
open scoped BigOperators Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- Truncate the inverse on the moving projected space, keeping the
fixed projection for the last step back to the frozen test space. -/
def registeredProjectionSeries («D» : S →L[ℝ] S) (v : S) : ℕ → S
  | 0 => v
  | j+1 => v + «D» (registeredProjectionSeries «D» v j)

private theorem registeredProjectionSeries_succ (A : S →L[ℝ] S) (v : S) (j : ℕ) :
    registeredProjectionSeries A v (j+1) = v + A (registeredProjectionSeries A v j) := rfl

private theorem registered_projection_difference («D» : S →L[ℝ] S) (v : S) (j : ℕ) :
    registeredProjectionSeries «D» v (j+1) - registeredProjectionSeries «D» v j =
      (⇑«D»)^[j+1] v := by
  induction j with
  | zero => simp [registeredProjectionSeries]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, map_sub]
    rw [registeredProjectionSeries_succ «D» v (j+1)]
    conv_lhs => rhs; rw [registeredProjectionSeries_succ «D» v j]
    abel

theorem registered_projection_error (A B : S →L[ℝ] S)
    (idem : ∀ x, A (A x) = A x) (v : S) (j : ℕ) :
    A (B (registeredProjectionSeries (A-B) v j)) - A v =
      -A ((⇑(A-B))^[j+1] v) := by
  rw [← registered_projection_difference,registeredProjectionSeries_succ (A-B) v j,
    ContinuousLinearMap.sub_apply,map_sub,map_add,map_sub,idem]
  abel

private theorem registered_apply_jet {J : ℕ} {d : Pos} {U Z : Set X} (op : IsOpen U)
    (sub : Z ⊆ U) {A : X → S →L[ℝ] S} {v : X → S} {C T : ℝ}
    (left : ForcingJet J d U Z A C) (right : ForcingJet J d U Z v T) :
    ForcingJet J d U Z (fun y ↦ A y (v y)) ((2:ℝ)^J*C*T) :=
  ForcingJet.bilinear (V := S →L[ℝ] S) (P := S) (Q := S) op sub
    (ContinuousLinearMap.id ℝ (S →L[ℝ] S))
    (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := S →L[ℝ] S)) left right

/-- Each extra projection correction gains one full factor from the
variation, without increasing the derivative order of the source. -/
theorem ForcingJet.registered_projection_series {J : ℕ} {d : Pos} {U Z : Set X}
    (op : IsOpen U) (sub : Z ⊆ U) (A : X → S →L[ℝ] S) (B : S →L[ℝ] S)
    (idem : ∀ y ∈ U, ∀ v, A y (A y v) = A y v) {C Δ : ℝ}
    (proj : ForcingJet J d U Z A C) (diff : ForcingJet J d U Z (fun y ↦ A y-B) Δ)
    (small : (2:ℝ)^J*Δ ≤ 1/2) (v : S) (j : ℕ) :
    let series := fun y ↦ registeredProjectionSeries (A y-B) v j
    ForcingJet J d U Z series (2*‖v‖) ∧
    ForcingJet J d U Z (fun y ↦ A y (B (series y))-A y v)
      ((2:ℝ)^J*C*((2:ℝ)^J*Δ)^(j+1)*‖v‖) := by
  intro series
  have steps (k : ℕ) :
      ForcingJet J d U Z (fun y ↦ (⇑(A y-B))^[k] v) (((2:ℝ)^J*Δ)^k*‖v‖) := by
    induction k with
    | zero => simpa using (ForcingJet.const (N := J) (ell := d) (U := U) (Z := Z) v)
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      simpa only [Function.iterate_succ_apply'] using registered_apply_jet op sub diff ih
  constructor
  · dsimp only [series]
    induction j with
    | zero =>
      exact (ForcingJet.const v).increase (by linarith only [norm_nonneg v])
    | succ j ih =>
      apply (ForcingJet.add op sub (ForcingJet.const v)
        (registered_apply_jet op sub diff ih)).increase
      linarith only [mul_le_mul_of_nonneg_right small (norm_nonneg v)]
  · rw [mul_assoc]
    exact ForcingJet.congr op sub (ForcingJet.neg op sub
      (registered_apply_jet op sub proj (steps (j+1)))) (fun y hy ↦
        registered_projection_error (A y) B (idem y hy) v j)

/-- Summing all pure returns leaves only the final frozen-kernel error,
the projected source drift and the drift of the total homogeneous row.
Each use of the complementary solve is on the same frozen test. -/
theorem registered_harmonic_telescope {L : ℕ}
    (A B : S →L[ℝ] S) (idem : ∀ x, A (A x) = A x) (v : S) (j : ℕ)
    (p : ℂ) (row : S →ₗ[ℝ] ℂ) (hom : Fin (L+1) → S →ₗ[ℝ] ℂ)
    (input rem : Fin (L+1) → S → ℂ)
    (initial : ∀ u, input 0 u = row (A (B u)) / 2)
    (solved : ∀ i u, hom i (A (B u)) = p * (input i u + rem i u))
    (feedback : ∀ i : Fin L, ∀ u, input i.succ u = -rem i.castSucc u) :
    let q := registeredProjectionSeries (A-B) v j
    let drift := -A ((⇑(A-B))^[j+1] v)
    p * (row v - row (A v)) + 2 * (∑ i, hom i (A v)) - p * row v =
      2*p*rem (Fin.last L) q + p*row drift - 2*(∑ i, hom i drift) := by
  intro q drift
  have delta : A (B q) - A v = drift := registered_projection_error A B idem v j
  have combined : ∑ i, hom i (A (B q)) = p * (row (A (B q))/2 + rem (Fin.last L) q) := by
    simp_rw [solved]
    rw [← Finset.mul_sum]
    have eq := integerReturn_telescope 1 (fun i ↦ input i q) (fun i ↦ rem i q)
      (fun i ↦ by simpa only [one_mul] using feedback i q)
    simpa only [one_mul,initial] using congrArg (p * ·) eq
  have total : ∑ i, hom i drift = p * (row (A (B q))/2 + rem (Fin.last L) q) -
      ∑ i, hom i (A v) := by
    rw [← delta, ← combined, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ map_sub _ _ _)
  rw [total,← delta,map_sub]
  ring

#print axioms ForcingJet.registered_projection_series
#print axioms registered_harmonic_telescope
end CriticalEmbedding.Convergence
end
