# Actual installed speed: original window 6

Source: fixed `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX
1923–1924 (actual weak reading), 1954 (continued speed floors),
2213–2216 (the installed multiplier and isometric normal transport),
2551–2552 (the ordinary physical speed).

The actual speed is `J (A e)`. An unweighted positive Gram for `e` does
not imply a lower bound after a possibly degenerate multiplier `A`.
The source instead preserves the weak component. The new local file
`P03/PhysicalSpeedFloor.lean` will prove the following exact edges.

1. For an actual continuous linear map `π : N →L[ℝ] E` with `‖π‖ ≤ 1`,
   actual `A : N →L[ℝ] N` with `∀ v, π (A v) = π v`, and actual linear
   isometry `J : N →ₗᵢ[ℝ] T`, prove
   `∀ e, ‖π e‖ ≤ ‖J (A e)‖`. A true orthogonal projection supplies the
   contraction bound from Mathlib's `norm_orthogonalProjectionOnto_apply_le`.
2. For the same held `W`, onto measurement `C`, direction `u`, and
   `b : rightAt W C u`, the original reading equations
   `∀ q, ⟪π e, C q⟫ = q u b` identify `π e` with the existing actual
   `weakNormal W C hC u b` by surjectivity and Riesz uniqueness.
   This yields its norm as a lower bound for this same installed speed.
3. Independence of the projected family implies independence of the
   actual family `i ↦ J (A (e i))`, without injectivity of `A` on all of
   `N`. For finite families the true installed Gram is positive definite.

The fixed Mathlib SHA is `56a005855ea17e0b0958f73ec801ae140b0a1679`
(Apache 2.0). Existing `WeakNormalGram` and `WeakNormalFamily` remain
unchanged. A bounded search of current source declarations found no
existing installed-speed comparison to duplicate. Actual installation
must still produce `A`, `J`, the same projection and its preservation
equation; compact menus must still produce one uniform numerical floor.
This local adapter supplies neither those witnesses nor Theorem 1.

The public DAG and interfaces remain unfrozen. This is an owned-path
dependency refinement only, with no new endpoint assumption.
