# Fixed first-packet interfaces

Namespace: `CriticalEmbedding.ThirdBatch01`. This is an interface reference, not an additional Lean module or a proof by assumption. The original local stage-one boundaries are in README.md and Issue #1 comment 7460519624. These are the public heads verified by the first packet; each theorem requires its actual producer body and dependencies.

## MovingRegisterRestriction.lean

```lean
variable {K M N : Type*} [Field K] [Fintype M] [Fintype N]

def registerFormPullback (A : Matrix M N K) : Matrix M M K →ₗ[K] Matrix N N K :=
  (mulRightLinearMap N K A).comp (mulLeftLinearMap M K A.transpose)

/-- All restrictions and rank tests use the same selected columns of the register. -/
def RegisterRestrictionAt (A : Matrix M N K) {r : ℕ} (i : Fin r ↪ M) (j : Fin r ↪ N) : Prop :=
  let P := A.submatrix i j
  let C := A.submatrix id j
  let B := P⁻¹ * A.submatrix i id
  ∃ (L : Matrix (Fin r) M K) (R : Matrix N (Fin r) K),
    A = C * B ∧ L * C = 1 ∧ B * R = 1 ∧
    (∀ Q : Matrix M M K,
      registerFormPullback C Q = (registerFormPullback A Q).submatrix j j ∧
      (registerFormPullback A Q).rank = (registerFormPullback C Q).rank) ∧
    (∀ D : Matrix (Fin r) (Fin r) K, registerFormPullback C (registerFormPullback L D) = D) ∧
    (∀ D : Matrix (Fin r) (Fin r) K, D.IsSymm → (registerFormPullback L D).IsSymm) ∧
    (∀ k : ℕ, registerFormPullback C ''
        {Q : Matrix M M K | Q.IsSymm ∧ (registerFormPullback A Q).rank ≤ k} =
      {D : Matrix (Fin r) (Fin r) K | D.IsSymm ∧ D.rank ≤ k})
```

```lean
theorem registerRestrictionAtPivot (A : Matrix M N K) {r : ℕ} (i : Fin r ↪ M)
    (j : Fin r ↪ N) (hpiv : (A.submatrix i j).det ≠ 0) (hr : A.rank ≤ r) :
    RegisterRestrictionAt A i j
```

```lean
theorem existsRegisterRestriction (A : Matrix M N K) :
    ∃ (i : Fin A.rank ↪ M) (j : Fin A.rank ↪ N),
      (A.submatrix i j).det ≠ 0 ∧ RegisterRestrictionAt A i j
```

## ParametricRootSeparation.lean

```lean
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
```

```lean
theorem exists_uniform_vertical_chord_lower (f : P × E → F) (p : P) (x : E)
    (hf : ContDiffAt ℝ 1 f (p, x))
    (hi : Function.Injective (fderiv ℝ (fun y : E ↦ f (p, y)) x)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 x,
      ∀ a ∈ U, ∀ y ∈ V, ∀ z ∈ V, c * ‖y - z‖ ≤ ‖f (a, y) - f (a, z)‖
```

```lean
theorem not_injective_vertical_fderiv_of_coalescing_collisions
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (f : P × E → F) (p : P) (x : E) (hf : ContDiffAt ℝ 1 f (p, x))
    (a : ι → P) (y z : ι → E) (ha : Tendsto a l (𝓝 p))
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hsep : ∀ᶠ i in l, y i ≠ z i)
    (heq : ∀ᶠ i in l, f (a i, y i) = f (a i, z i)) :
    ¬ Function.Injective (fderiv ℝ (fun v : E ↦ f (p, v)) x)
```
