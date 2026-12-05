# Independent review of the central slice and uniform physical window

## Equality on the central slice

The input g,H is a specified root candidate and Hessian on the central real parameter line. Near t the unshifted central position and covector matrices agree with X₀C(s),F₀C(s) for the original two-column plane C(s). The central physical chart on those matrices has only the zero root at every s in a two-sided neighborhood of t. The specified H is symmetric, has positive semidefinite imaginary weight, and interpolates the actual shifted columns for the same g.

Symmetric interpolation of these columns gives vanishing of their symplectic matrix. Its upper-right entry states precisely that g(s) is a chart root. Uniqueness then gives g(s)=0 throughout the neighborhood and identifies both shifted columns with the central plane columns. The earlier physical ratio theorem applies to the same H on this neighborhood. Consequently the weighted actual ratio and the original plane ratio have equal germs and equal ordinary derivatives at t. This proof uses the supplied H and two-sided central data, so it requires neither continuity of g,H nor a new solution of the chart equation.

## A common bracket for nearby parameters

For the joint family (p,s), the base hypotheses give the four smooth right-vector evaluations, a two-sided match to the original central plane, a simple compatible mark, the positive central Gram, an original derivative floor μ>0 on [l,r] and the target q+√2 at t₀. The theorem obtains one g and H for the family. Restricting their interpolation and positivity conditions along s↦(p₀,s) gives the central ratio germ and derivative for these same functions.

Joint spectral regularity applies locally to the actual Hessian-weighted columns. Around the base point the partial derivative in the real time coordinate is strictly greater than μ/2. A product neighborhood accommodates all times on a smaller interval around the original t₀. The inner-bracket theorem chooses the same endpoints L,R and a positive margin η on the central plane. Continuity of the two endpoint values then preserves both strict margins for nearby p, with L,R,η and q fixed.

On [L,R], for every such p, the returned quantities use the same root, Hessian and weighted physical operator. The ratio is jointly smooth at every displayed mark and its signed time derivative exceeds μ/2 there. The positive and negative formulas belong to the spectrum of this operator. Each p has a unique interior time u giving q+√2. The distance from s to u is at most the absolute ratio residual divided by μ/2. The theorem asserts uniqueness separately for each p; identifying u with the original t₀ applies on the central slice.

## Production compilation

| Source | Public theorems | Strict receipt |
| --- | ---: | --- |
| PhysicalRootSlice | 1 | [Exit 0, 2.391 seconds](logs/attempts/20261205T191252.533654Z-PhysicalRootSlice.log) |
| PhysicalRootWindow | 1 | [Exit 0, 3.285 seconds](logs/attempts/20261205T193924.629819Z-PhysicalRootWindow.log) |

## Independent kernel audit

| Source | SHA-256 before and after verification |
| --- | --- |
| PhysicalRootSlice | `f7e1be66f3adad3b6113dda4ade4f298567a24b8f2652ac5fb4aba6c8c06369b` |
| PhysicalRootWindow | `6175d0a2ed2f927b098fd1c384cdc7d8662ebf2f8a13560c96ecde100abb1882` |
| PhysicalRootWindowChecks | `c44d4b274c8fb34a87c2d432c700c9c9951a1162e7c93e5257e49c333161e600` |

The three current source hashes agree with the initial and final values in the verification record. The toolchain version command, explicit Lake target, default Lake build and fresh strict compile each exited 0. Their elapsed times were 0.064, 9.424, 1.922 and 2.024 seconds. The strict run began at 19:50:29.529043 UTC on December 5, 2026. The verification record has SHA-256 `2354a2e76e8df95a6451d7c5cd204807f598988b87bc14b8e91ca31b4f41de26`. [Four-command verification record](logs/20261205T194525.190212Z-physical-root-window-prepublication/result.json)

The two production theorem names agree with both the two printed signatures and the two individual transitive axiom reports. Each theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`. The three Lean sources contain zero uses of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe` in code. The strict log has SHA-256 `9295693102a7f7443303e12f0a330f4d1c0734dbc3f4497ee6ed15dd231154fa`. [The two signatures and their axiom reports](logs/20261205T194525.190212Z-physical-root-window-prepublication/strict-axioms.log)
