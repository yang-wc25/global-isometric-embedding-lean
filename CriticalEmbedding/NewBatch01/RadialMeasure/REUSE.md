# Mathematical contract and actual dependencies

Fix an affine angular chart σ with its smooth local ambient readout Ψ,
a positive Gram form G, and the given projective equivalence e. Write
ξ(z)=e(1,σ(z)), ν(z)=G(ξ(z))^(−1/2) ξ(z) and χ(t,z)=tν(z). The actual
readout Λ recovers the radius with the positive square root and the
angular coordinates with the projective ratio followed by Ψ.

For every compact I ⊆ (0,∞) and compact K in the finite-dimensional
angular space Z, the local readout gives a left inverse on I × K and
hence injectivity on that guard. At each point the derivative splits
and is injective. The proof uses
`mixedStress_gram_radial_immersion_at` on this very chart. It admits
empty I or K and also a zero-dimensional angular space.

For any additive Haar measure μ on ℝ × Z, apply B07
`exists_compact_immersed_hausdorff_measure_bounds` to χ, Λ and the same
compact product. The pushforward of μ restricted to I × K and the
Hausdorff measure restricted to χ(I × K) bound each other up to positive
finite constants. The Hausdorff exponent uses finrank ℝ (ℝ × Z), which
equals one plus finrank ℝ Z. Each comparison factor can depend on the
chart, the guard and μ.

The theorem uses source-germ regularity at K and image-germ regularity
at χ(I × K). Compactness of the guard is enough to invoke B07's
comparison directly. The conclusion concerns fixed-material model Haar
measure on the full radial and angular parameter space.
