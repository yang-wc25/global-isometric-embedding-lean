# The actual positive radial chart

The map is literally `χ(t,z) = t • ν(z)`, where
`ξ(z) = e (1, σ z)` and `ν(z) = (sqrt (G (ξ z)))⁻¹ • ξ z`.
The ambient readout is literally
`Λ(ζ) = (sqrt (G ζ), Ψ ((e.symm ζ).1⁻¹ • (e.symm ζ).2))`.
AH11's existing Gram-unit identities give the norm, original mixed-stress
kernel and arbitrary quadratic readings. There is no new physical pencil
or independent normalized chart.

At a positive radius and an angular point with the supplied smooth germs,
the same maps are smooth, `Λ ∘ χ` equals the identity as a germ, and the
chain rule gives the actual split derivative on `ℝ × Z`. Injectivity is
then a consequence of that splitting. The proof uses Mathlib's square-root,
inverse, scalar multiplication, composition and germ derivative APIs.
It does not require finite-dimensionality or nontriviality of `Z`.

Positivity of the radius is required by this readout: square root of the
squared radius returns its absolute value. At zero the angular directions
collapse. No negative-radius or zero-radius immersion is inferred. The
ambient quadratic value is exactly `r²`, and every quadratic test scales
by `r² / G (ξ z)` from the original unnormalized chart.

The registered AH22 consumer applies B07's existing compact immersed
Hausdorff comparison to this very map. Its model dimension is the full
`finrank ℝ (ℝ × Z)`, including the radius. The generic B07 producer and the
original physical sampling law remain under their existing ownership.
