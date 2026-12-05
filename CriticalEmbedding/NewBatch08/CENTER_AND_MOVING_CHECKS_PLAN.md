# Independent consumers of the center integral and moving cutoff estimates

Issue #1 comment 7444280209 records two separate producer modules. Each consumer module will print the transitive axioms and request the explicit signature of every public declaration in its own producer. Every mathematical test will be an anonymous Lean example.

## ContinuousCenterEnvelopeChecks

1. Take the actual Euclidean space on `Fin 0`, any Haar measure, any translated observer and width 3. Apply the normalized integral theorem at degree 1. Show that the normalizing factor is 1 and the integral equals the real mass of the singleton space. No probability normalization is assumed.
2. In the real line take any Haar measure, center x and strictly positive width d. Use the actual integrand `3 * (packetWeight d x p ^ 2)⁻¹`. It equals 3 at its center. Obtain its integrability and the normalized Bochner norm estimate from the integral-norm theorem and compute the exact scaled value by linearity and the scalar mass theorem. This retains the spatial dilation and rules out a zero-integrand or zero-dimensional-only test.

## ForcingSupportedCutoffJetsChecks

1. Take the real line for the material variable, the identity immersion, constant covector dt, zero forcing, cutoff χ(t)=t, and row B=id with a positive metric H. Fix stress coordinates j₀ and let j(t) map q to exp(t) j₀(q). Evaluate on q=j₀⁻¹(1⊙1). The material curve of the actual cutoff commutators reads exp(t), hence has derivative 1 at zero. Freezing the chart at j₀ gives the constant reading 1 and derivative zero. The test uses a local cutoff germ and the actual reconstructed row. Global sign or compact support of χ is not a hypothesis of this estimate.
2. Specialize the moving budget to grade zero and zero forcing, retaining the order-one input for χ and the positive width r. Extract the scalar norm estimate at a selected point with the explicit cap ‖K₀‖ AR AJ Ac (Aχ/r). This exercises the numeric endpoint and its scale in addition to the chart derivative example.

The center integration test uses a single spatial Haar law. Angular averaging, exchanging derivatives and integrals, and a physical frame or Gram inverse budget each require their own input. The two source checks run separately after their actual producer passes.
