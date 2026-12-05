# Independent review of the elected chart on a smaller closed interval

## Keeping the given center

Suppose l<t<r, a property P holds near t, and f′≥μ>0 throughout [l,r]. Choose a closed interval [L,R] contained in P and in (l,r), with t in its interior. The derivative bound gives f(t)−f(L)≥μ(t−L) and f(R)−f(t)≥μ(R−t). Half the smaller of these two positive lower bounds supplies a common strict margin. The value being bracketed is f(t) at the original t.

For the physical ratio, first produce one smooth local Hessian and the equality of the actual and plane ratio germs at the given t. Equality on a neighborhood of t implies that, near t, every point s also has a neighborhood on which the functions agree. The smaller interval is chosen inside both this set of s and the neighborhood of valid Hessian and spectrum data. In particular its two endpoints also satisfy equality on their own ambient neighborhoods. This justifies equality of ordinary derivatives on the entire closed interval and transfers the positive derivative floor μ to the actual ratio.

The given center t already has the target value q+√2 for the plane ratio and hence for the actual ratio. The inverse estimate theorem initially returns a center t′ on the smaller interval. Its uniqueness on [L,R] and the equation at the original t give t=t′. This retains the same t in the actual ratio equation, endpoint margins, uniqueness statement and estimate |s−t|≤|actual(s)−(q+√2)|/μ.

## The physical right chart

The final theorem starts with two real-linear physical table maps X,F, given real right vectors b₁,b₂, the original rank-nine condition, an independent evaluation of the three readings and an arbitrary positive outer radius. It calls the physical right election once. The chosen right vectors are b₁ and d with d=±b₂, and both the original and signed pairs are linearly independent. The election determines the common left frame a,c₀,c₁, the outer interval, the target q+√2 and its center t. The given upper bound on the outer radius is retained after shrinking.

The theorem on the actual spectral window is called once on this elected data. It produces the Hessian H, inner endpoints L,R and one positive endpoint margin. At fixed real τ in [L,R], U,V are the actual position and covector columns evaluated at b₁,d after restriction to a,c₀+τc₁. The equality between right complexification before and after the real left restriction identifies these columns with X′P(τ),F′P(τ). Thus H(τ)U=V and the displayed positive and negative spectral values come from the weighted physical pair for this same H and same positions.

The plane ratio has the strict lower derivative bound μ=1/√D, where D is the selected plane determinant at c₀. The public conclusion records the weak bound μ≤actual′, equality of the two ratio values and the inverse estimate. The chart derivative −4τ is instead taken in the complex right variable z, with τ fixed. Its uniqueness assertion concerns the root z=0 in that affine chart. All these statements concern the same inner interval and the same signed right mark.

## Production compilation

| Source | Public theorems | Strict receipt |
| --- | ---: | --- |
| InnerSpectralBracket | 1 | [Exit 0, 2.031 seconds](logs/attempts/20261205T182412.942587Z-InnerSpectralBracket.log) |
| PhysicalSpectralWindow | 1 | [Exit 0, 2.478 seconds](logs/attempts/20261205T182909.160924Z-PhysicalSpectralWindow.log) |
| ElectedPhysicalSpectralChart | 1 | [Exit 0, 3.128 seconds](logs/attempts/20261205T183929.783041Z-ElectedPhysicalSpectralChart.log) |

## Independent kernel audit

| Source | SHA-256 before and after verification |
| --- | --- |
| InnerSpectralBracket | `69002b897e827048edd25a1d1cbca0fb5e8a8bd6e2cb9db7cac2d1facb38e7a1` |
| PhysicalSpectralWindow | `506b8a3c4871ad15d155b20c4c774557fc6e7bd1f173576b0ee938f22dbaeac2` |
| ElectedPhysicalSpectralChart | `2261ab7ca4c1cdae151a8b0f10250dea41bbbb280ff39ed55a80e8bd201bcf6d` |
| ElectedSpectralChartChecks | `55f9629cf04e1cf84cac2bcd2092a5d7c28ecb8f9c62a86d5d3e2382e8d35665` |

All four current source hashes agree with the pre-build and post-build values. The toolchain version command, explicit Lake target, default Lake build and fresh strict compile each exited 0, in 0.065, 11.616, 1.821 and 1.972 seconds respectively. The strict run began at 18:51:10.729790 UTC on December 5, 2026. The verification record has SHA-256 `315bf6353bb5c7a62765dc1d53d7bc41ce87e63bfc08afed4232079d81b6818e`. [Four-command verification record](logs/20261205T184655.714641Z-elected-spectral-chart-prepublication/result.json)

The three public theorem names in the sources agree exactly with both the three printed signatures and the three transitive axiom reports. Every reported axiom set is exactly `propext`, `Classical.choice` and `Quot.sound`. The four Lean files contain zero uses of `sorry`, `admit`, `sorryAx`, explicit `axiom` declarations or `unsafe` in code. The strict log has SHA-256 `825a77d63b7d1c7b71656c1eb556ea8e2542446626a5f3823d8422c03decb99f`. [Three signatures and their axiom reports](logs/20261205T184655.714641Z-elected-spectral-chart-prepublication/strict-axioms.log)
