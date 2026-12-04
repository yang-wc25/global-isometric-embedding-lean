import CriticalEmbedding.Installation.NativeCircleStage

noncomputable section

open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Reference CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NormalStrain

local notation "D" => EuclideanSpace ℝ (Fin 1)
local notation "V" => EuclideanSpace ℝ (Fin 3)

-- Every signed amplitude on an old flat graph with constant normal frame
-- purchases exactly its rank-one square. The covector is allowed to vanish.
example (L : D →L[ℝ] V) (k : D →L[ℝ] ℝ) (e p : V) (μ : ℝ) (x v w : D)
    (hee : inner ℝ e e = 1) (hpp : inner ℝ p p = 1) (hep : inner ℝ e p = 0)
    (hne : e ∈ (LinearMap.range L.toLinearMap)ᗮ) (hnp : p ∈ (LinearMap.range L.toLinearMap)ᗮ) :
    let Z := circlePosition (fun _ : D => 1) k (fun _ => e) (fun _ => p) μ
    coordinateGram ((L : D → V)+Z) x v w - coordinateGram L x v w = μ^2*k v*k w := by
  intro Z
  have h := purchased_square_identity (L : D → V) (fun _ : D => 1) k (fun _ => e) (fun _ => p)
    μ x v w L.contDiff.contDiffAt (differentiableAt_const _) k.differentiableAt
    (differentiableAt_const _) (differentiableAt_const _) hee hpp hep
    (Filter.Eventually.of_forall (fun y => by simpa only [L.fderiv] using And.intro hne hnp))
  have hflat : fderiv ℝ (L : D → V) = fun _ => L := funext (fun _ => L.fderiv)
  have hH : oldProjected L x v w = 0 := by simp [oldProjected, hflat]
  have hS (u : D) : remainder (fun _ : D => 1) k (fun _ => e) (fun _ => p) x u = 0 := by
    simp [remainder, primitiveRemainder, mvfderiv_const]
  dsimp only at h
  simp only [hH, inner_zero_left, mul_zero, add_zero, hS, sub_self, one_pow, mul_one,
    k.fderiv] at h
  exact sub_eq_zero.mp h

-- A stationary material angle still retains the changing amplitude in the
-- physical, positive-width velocity. There is no divide-by-covector step.
example (k : D →L[ℝ] ℝ) (e p : V) (x v c : D) (s : {t : ℝ // 0<t}) (μ : ℝ) :
    let a := fun y => k (c+(s:ℝ) • y)
    let θ := nativePhase (fun _ : D => 0) c s
    fderiv ℝ (circlePosition a θ (fun _ => e) (fun _ => p) μ) x v =
      (-μ) • remainder a θ (fun _ => e) (fun _ => p) x v := by
  intro a θ
  have h := velocity_at_native_phase (fun _ : D => 0) k (fun _ => e) (fun _ => p) c s μ x v
    k.differentiableAt (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
  simpa [a, θ] using h

-- At native width 1/2 and previous width 2, the physical hypotheses
-- give precisely coefficient 19 and ratio 1/4 on the same actual Gram.
example (P : D → V) (w φ : D → ℝ) (e p : D → V) (μ old : ℝ) (ho : 0 ≤ old)
    (x v u : D) (hv : ‖v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hP : ContDiffAt ℝ 2 P x) :
    let s : {r : ℝ // 0 < r} := ⟨1/2, by norm_num⟩
    let z := (s:ℝ) • x
    let Z := circlePosition (fun y => w ((s:ℝ) • y)) (nativePhase φ 0 s)
      (fun y => e ((s:ℝ) • y)) (fun y => p ((s:ℝ) • y)) μ
    DifferentiableAt ℝ w z → DifferentiableAt ℝ φ z → DifferentiableAt ℝ e z → DifferentiableAt ℝ p z →
    inner ℝ (e z) (e z) = 1 → inner ℝ (p z) (p z) = 1 → inner ℝ (e z) (p z) = 0 →
    (∀ᶠ y in 𝓝 x, e ((s:ℝ) • y) ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ ∧
      p ((s:ℝ) • y) ∈ (LinearMap.range (fderiv ℝ P y).toLinearMap)ᗮ) →
    |w z| ≤ 1 → ‖fderiv ℝ φ z‖ ≤ 1 → 2*‖fderiv ℝ w z‖ ≤ 1 →
    2*‖fderiv ℝ e z‖ ≤ 1 → 2*‖fderiv ℝ p z‖ ≤ 1 →
    |inner ℝ (oldProjected P x v u) (e z)| ≤ |μ| * old →
    |inner ℝ (oldProjected P x v u) (p z)| ≤ |μ| * old →
    |coordinateGram (P+Z) x v u - coordinateGram P x v u -
      μ^2*(w z)^2*fderiv ℝ φ z v*fderiv ℝ φ z u| ≤ μ^2*19*(old+1/4) := by
  intro s z Z
  have h := physical_circle_metric_bound P w φ e p μ 1 old 2 (by norm_num) ho (by norm_num)
    0 s (by norm_num [s]) x v u hv hu hP
  dsimp only at h
  simpa only [Function.comp_def, zero_add, s, z, Z, show (4*(1:ℝ)+2*1^2*(1+2*1^2)+(1+2*1^2)^2)=19 by norm_num,
    show (1/2:ℝ)/2=1/4 by norm_num] using h

#print axioms CriticalEmbedding.Installation.NativeCircleStage.circlePosition
#print axioms CriticalEmbedding.Installation.NativeCircleStage.principal
#print axioms CriticalEmbedding.Installation.NativeCircleStage.remainder
#print axioms CriticalEmbedding.Installation.NativeCircleStage.circle_velocity
#print axioms CriticalEmbedding.Installation.NativeCircleStage.velocity_at_native_phase
#print axioms CriticalEmbedding.Installation.NativeCircleStage.oldProjected
#print axioms CriticalEmbedding.Installation.NativeCircleStage.purchased_square_identity
#print axioms CriticalEmbedding.Installation.NativeCircleStage.circle_metric_error_bound
#print axioms CriticalEmbedding.Installation.NativeCircleStage.previous_scale_pullback_derivative
#print axioms CriticalEmbedding.Installation.NativeCircleStage.physical_circle_metric_bound
